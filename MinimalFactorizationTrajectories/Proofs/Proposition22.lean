/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import MinimalFactorizationTrajectories.Trajectories
public import MinimalFactorizationTrajectories.Laws
public import MinimalFactorizationTrajectories.Duality
public import BGW.Spine.ShapeExplorationLimit

/-!
# Proof of Proposition 2.2

Helper module of the proof node; the statement is in `MinimalFactorizationTrajectories.Statements`.
The main result `proposition_2_2_proof` proves that `F ↦ edgeTree F 1` is a bijection from
`Factorization n` onto `pointedELabelledTrees n` (`prop:Mos`).
-/

@[expose] public section

open BGW BGW.Combinatorics BGW.Combinatorics.NonCrossing BGW.LocallyFinite BGW.Spine
  MinimalFactorizationTrajectories

namespace MinimalFactorizationTrajectories.Proofs.Proposition22

variable {n : ℕ}


lemma present_append_singleton (T : Tree) (u : Address) (j : ℕ) :
    Present T (u ++ [j]) ↔ Present T u ∧ 1 ≤ j ∧ j ≤ T.val u := by
  induction u generalizing T with
  | nil => simp [Present, degree]
  | cons a u ih =>
      rw [List.cons_append, Present, ih (T := child T a)]
      simp only [Present, child_offspring, degree]
      constructor
      · rintro ⟨ha, hda, hu, hj1, hjn⟩
        exact ⟨⟨ha, hda, hu⟩, hj1, hjn⟩
      · rintro ⟨⟨ha, hda, hu⟩, hj1, hjn⟩
        exact ⟨ha, hda, hu, hj1, hjn⟩

lemma addressStep_some_isSome {n : ℕ} (F : Factorization n) (v : Fin n)
    (p : Option (Fin n)) (j : ℕ) :
    (addressStep F (some (v, p)) j).isSome ↔
      1 ≤ j ∧ j ≤ (childList F v p).length := by
  unfold addressStep
  by_cases hj : j = 0
  · subst j
    simp
  · simp only [hj, ↓reduceIte, Option.isSome_map]
    have hiff : ((childList F v p)[j - 1]?).isSome ↔ j - 1 < (childList F v p).length := by
      by_cases h : j - 1 < (childList F v p).length
      · rw [List.getElem?_eq_getElem h]
        simp [h]
      · rw [List.getElem?_eq_none (by omega)]
        simp [h]
    rw [hiff]
    omega

lemma mem_childList {n : ℕ} (F : Factorization n) {v w : Fin n} {p : Option (Fin n)} :
    w ∈ childList F v p ↔ (factorizationGraph F).Adj v w ∧ some w ≠ p := by
  classical
  unfold childList
  rw [Finset.mem_sort]
  simp

lemma childList_nodup {n : ℕ} (F : Factorization n) (v : Fin n) (p : Option (Fin n)) :
    (childList F v p).Nodup := by
  classical
  unfold childList
  exact Finset.sort_nodup _ _

noncomputable def childIndex {n : ℕ} (F : Factorization n) (v : Fin n)
    (p : Option (Fin n)) (w : Fin n) : ℕ :=
  (childList F v p).idxOf w + 1

lemma addressStep_childIndex {n : ℕ} (F : Factorization n) {v w : Fin n}
    {p : Option (Fin n)} (hw : w ∈ childList F v p) :
    addressStep F (some (v, p)) (childIndex F v p w) = some (w, some v) := by
  unfold childIndex addressStep
  have hpos : (childList F v p).idxOf w < (childList F v p).length :=
    List.idxOf_lt_length_iff.mpr hw
  have hne : (childList F v p).idxOf w + 1 ≠ 0 := by omega
  simp only [hne, ↓reduceIte, Nat.add_sub_cancel]
  rw [List.getElem?_idxOf hw]
  rfl

lemma vertexAt_append_singleton {n : ℕ} (F : Factorization n) (u : Address) (j : ℕ) :
    vertexAt F (u ++ [j]) = addressStep F (vertexAt F u) j := by
  simp [vertexAt, List.foldl_append]

lemma vertexAt_cons_eq_childIndex {n : ℕ} (F : Factorization n) {u : Address} {j : ℕ}
    {v : Fin n} {p : Option (Fin n)} (h : vertexAt F (u ++ [j]) = some (v, p)) :
    ∃ v' p', vertexAt F u = some (v', p') ∧ p = some v' ∧
      j = childIndex F v' p' v ∧ v ∈ childList F v' p' := by
  rw [vertexAt_append_singleton] at h
  cases hv : vertexAt F u with
  | none => simp [hv, addressStep] at h
  | some vp =>
      obtain ⟨v', p'⟩ := vp
      simp only [hv, addressStep] at h
      by_cases hj : j = 0
      · simp [hj] at h
      · simp only [hj, ↓reduceIte, Option.map_eq_some_iff] at h
        obtain ⟨w, hw, hpair⟩ := h
        have hwv : w = v := congrArg Prod.fst hpair
        have hp : p = some v' := (congrArg Prod.snd hpair).symm
        rw [hwv] at hw
        have hmem : v ∈ childList F v' p' := List.mem_of_getElem? hw
        refine ⟨v', p', rfl, hp, ?_, hmem⟩
        unfold childIndex
        have hlt : j - 1 < (childList F v' p').length := by
          rw [List.getElem?_eq_some_iff] at hw
          exact hw.1
        have hlt2 : (childList F v' p').idxOf v < (childList F v' p').length :=
          List.idxOf_lt_length_iff.mpr hmem
        have hget2 : (childList F v' p')[(childList F v' p').idxOf v]? = some v :=
          List.getElem?_idxOf hmem
        have heq : j - 1 = (childList F v' p').idxOf v :=
          (List.Nodup.getElem?_inj hlt (childList_nodup F v' p')).mp (hw.trans hget2.symm)
        omega

noncomputable def walkFinalParent {n : ℕ} (F : Factorization n) :
    {s v : Fin n} → Option (Fin n) → SimpleGraph.Walk (factorizationGraph F) s v → Option (Fin n)
  | _, _, par, .nil => par
  | s, _, _, .cons _ q => walkFinalParent F (some s) q

lemma walkFinalParent_cons_eq_penultimate {n : ℕ} (F : Factorization n) {s t v : Fin n}
    (par : Option (Fin n)) (h : (factorizationGraph F).Adj s t)
    (q : SimpleGraph.Walk (factorizationGraph F) t v) :
    walkFinalParent F par (SimpleGraph.Walk.cons h q) =
      some (SimpleGraph.Walk.cons h q).penultimate := by
  induction q generalizing s par with
  | nil => rfl
  | cons h₂ q ih =>
      change walkFinalParent F (some s) (SimpleGraph.Walk.cons h₂ q) =
        some (SimpleGraph.Walk.cons h (SimpleGraph.Walk.cons h₂ q)).penultimate
      rw [SimpleGraph.Walk.penultimate_cons_cons]
      exact ih (par := some s) h₂

noncomputable def addressAlong {n : ℕ} (F : Factorization n) :
    {s v : Fin n} → (par : Option (Fin n)) →
      SimpleGraph.Walk (factorizationGraph F) s v → Address
  | _, _, _, .nil => []
  | s, _, par, .cons (v := t) _ q =>
      childIndex F s par t :: addressAlong F (some s) q

lemma addressAlong_concat {n : ℕ} (F : Factorization n) {s t v : Fin n}
    (par : Option (Fin n)) (q : SimpleGraph.Walk (factorizationGraph F) s t)
    (h : (factorizationGraph F).Adj t v) :
    addressAlong F par (q.concat h) =
      addressAlong F par q ++ [childIndex F t (walkFinalParent F par q) v] := by
  induction q generalizing par with
  | nil =>
      simp [SimpleGraph.Walk.concat_nil, addressAlong, walkFinalParent]
  | @cons s t₀ t h₀ q ih =>
      rw [SimpleGraph.Walk.concat_cons]
      simp only [addressAlong, List.cons_append]
      change childIndex F s par t₀ :: addressAlong F (some s) (q.concat h) =
        childIndex F s par t₀ :: (addressAlong F (some s) q ++
          [childIndex F t (walkFinalParent F (some s) q) v])
      rw [ih (some s)]

lemma fold_addressAlong_eq {n : ℕ} (F : Factorization n) {s v : Fin n}
    (p : SimpleGraph.Walk (factorizationGraph F) s v) (hp : p.IsPath)
    (par : Option (Fin n))
    (hpar : par = none ∨ ∃ s0, par = some s0 ∧ s0 ∉ p.support) :
    (addressAlong F par p).foldl (addressStep F) (some (s, par)) =
      some (v, walkFinalParent F par p) := by
  induction p generalizing par with
  | nil => rfl
  | @cons s t v h q ih =>
      obtain ⟨hq, hs⟩ := (SimpleGraph.Walk.cons_isPath_iff h q).mp hp
      have htmem : t ∈ (SimpleGraph.Walk.cons h q).support := by
        simp [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.start_mem_support]
      have hw : t ∈ childList F s par := by
        rw [mem_childList]
        refine ⟨h, ?_⟩
        rcases hpar with rfl | ⟨s0, rfl, hs0⟩
        · simp
        · intro heq
          have : t = s0 := Option.some.inj heq
          exact hs0 (this ▸ htmem)
      have hstep := addressStep_childIndex F hw
      have hpar' : some s = none ∨ ∃ s0, some s = some s0 ∧ s0 ∉ q.support :=
        Or.inr ⟨s, rfl, hs⟩
      have hfold := ih hq (some s) hpar'
      simpa only [addressAlong, List.foldl_cons, hstep, walkFinalParent] using hfold

lemma card_parts_finRotate_of_pos {n : ℕ} (hn : 1 ≤ n) :
    (cyclePartition (finRotate n)).parts.card = 1 := by
  classical
  by_cases hn2 : 2 ≤ n
  · have hcyc : (finRotate n).IsCycle := isCycle_finRotate_of_le hn2
    have hpart (i : Fin n) : (cyclePartition (finRotate n)).part i = Finset.univ := by
      ext j
      simp only [mem_cyclePartition_part_iff, Finset.mem_univ, iff_true]
      apply hcyc.sameCycle <;>
        apply Equiv.Perm.mem_support.mp <;>
        rw [support_finRotate_of_le hn2] <;> exact Finset.mem_univ _
    have hmem : (Finset.univ : Finset (Fin n)) ∈ (cyclePartition (finRotate n)).parts := by
      let i : Fin n := ⟨0, by omega⟩
      have hm := (cyclePartition (finRotate n)).part_mem.mpr (Finset.mem_univ i)
      simpa only [hpart] using hm
    rw [show (cyclePartition (finRotate n)).parts = {Finset.univ} by
      apply Finset.eq_singleton_iff_unique_mem.mpr
      refine ⟨hmem, fun B hB => ?_⟩
      obtain ⟨i, hi⟩ := (cyclePartition (finRotate n)).nonempty_of_mem_parts hB
      exact ((cyclePartition (finRotate n)).part_eq_of_mem hB hi).symm.trans (hpart i),
      Finset.card_singleton]
  · have hn1 : n = 1 := by omega
    subst n
    have hrot : finRotate 1 = (1 : Equiv.Perm (Fin 1)) := Subsingleton.elim _ _
    rw [hrot]
    have hpart (i : Fin 1) : (cyclePartition (1 : Equiv.Perm (Fin 1))).part i = Finset.univ := by
      ext j
      simp only [mem_cyclePartition_part_iff, Equiv.Perm.sameCycle_one, Finset.mem_univ,
        iff_true]
      exact Subsingleton.elim i j
    have hmem : (Finset.univ : Finset (Fin 1)) ∈ (cyclePartition (1 : Equiv.Perm (Fin 1))).parts := by
      let i : Fin 1 := ⟨0, by omega⟩
      have hm := (cyclePartition (1 : Equiv.Perm (Fin 1))).part_mem.mpr (Finset.mem_univ i)
      simpa only [hpart] using hm
    rw [show (cyclePartition (1 : Equiv.Perm (Fin 1))).parts = {Finset.univ} by
      apply Finset.eq_singleton_iff_unique_mem.mpr
      refine ⟨hmem, fun B hB => ?_⟩
      obtain ⟨i, hi⟩ := (cyclePartition (1 : Equiv.Perm (Fin 1))).nonempty_of_mem_parts hB
      exact ((cyclePartition (1 : Equiv.Perm (Fin 1))).part_eq_of_mem hB hi).symm.trans (hpart i),
      Finset.card_singleton]

lemma word_length {n : ℕ} (hn : 1 ≤ n) (F : Factorization n) :
    F.1.1.length = n - 1 := by
  rw [F.1.2, card_parts_finRotate_of_pos hn]

lemma transposition_getElem {n : ℕ} (hn : 1 ≤ n) (F : Factorization n) {j : ℕ}
    (hj1 : 1 ≤ j) (hjn : j ≤ n - 1) :
    transposition F j = F.1.1[j - 1]'(by have := word_length hn F; omega) := by
  simp only [transposition, show j ≠ 0 by omega, ↓reduceIte]
  have hj : j - 1 < F.1.1.length := by have := word_length hn F; omega
  exact (List.getD_eq_getElem _ _ hj).trans (by simp)

lemma transposition_isSwap {n : ℕ} (hn : 1 ≤ n) (F : Factorization n) {j : ℕ}
    (hj1 : 1 ≤ j) (hjn : j ≤ n - 1) :
    (transposition F j).IsSwap := by
  rw [transposition_getElem hn F hj1 hjn]
  exact F.2.1 _ (List.getElem_mem _)

lemma transpositionGraph_isTree {n : ℕ} (hn : 1 ≤ n) (F : Factorization n) :
    (factorizationGraph F).IsTree := by
  classical
  by_cases hn2 : 2 ≤ n
  · let e := Classical.choice
      (nonempty_sigmaMinimalFactorizationEquiv_orderedTranspositionTree (k := n) hn2)
    let f : (σ : {σ : Equiv.Perm (Fin n) // σ.cycleType = {n}}) ×
        MinimalFactorization (σ : Equiv.Perm (Fin n)) :=
      ⟨⟨finRotate n, cycleType_finRotate_of_le hn2⟩, F⟩
    have hword : (e.1 f).1.1 = F.1.1 := e.2 f
    have htree : (BGW.Combinatorics.transpositionGraph (e.1 f).1.1).IsTree := (e.1 f).2.2
    rw [hword] at htree
    exact htree
  · have hn1 : n = 1 := by omega
    subst n
    exact SimpleGraph.IsTree.of_subsingleton

noncomputable def rootPoint {n : ℕ} (hn : 1 ≤ n) : Fin n := ⟨0, by omega⟩

noncomputable def uniquePath {n : ℕ} (hn : 1 ≤ n) (F : Factorization n) (v : Fin n) :
    (factorizationGraph F).Walk (rootPoint hn) v :=
  Classical.choose ((transpositionGraph_isTree hn F).existsUnique_path (rootPoint hn) v)

lemma uniquePath_isPath {n : ℕ} (hn : 1 ≤ n) (F : Factorization n) (v : Fin n) :
    (uniquePath hn F v).IsPath :=
  (Classical.choose_spec
    ((transpositionGraph_isTree hn F).existsUnique_path (rootPoint hn) v)).1

lemma eq_uniquePath {n : ℕ} (hn : 1 ≤ n) (F : Factorization n) {v : Fin n}
    (p : (factorizationGraph F).Walk (rootPoint hn) v) (hp : p.IsPath) :
    p = uniquePath hn F v :=
  (Classical.choose_spec
    ((transpositionGraph_isTree hn F).existsUnique_path (rootPoint hn) v)).2 p hp

noncomputable def addrOf {n : ℕ} (hn : 1 ≤ n) (F : Factorization n) (v : Fin n) : Address :=
  addressAlong F none (uniquePath hn F v)

lemma vertexAt_root {n : ℕ} (hn : 1 ≤ n) (F : Factorization n) :
    vertexAt F [] = some (rootPoint hn, none) := by
  have hn0 : 0 < n := by omega
  simp [vertexAt, rootPoint, hn0]

lemma vertexAt_addrOf {n : ℕ} (hn : 1 ≤ n) (F : Factorization n) (v : Fin n) :
    vertexAt F (addrOf hn F v) =
      some (v, walkFinalParent F none (uniquePath hn F v)) := by
  have h := fold_addressAlong_eq F (uniquePath hn F v) (uniquePath_isPath hn F v) none (Or.inl rfl)
  rw [addrOf, vertexAt]
  have hn0 : 0 < n := by omega
  simp only [hn0, ↓reduceDIte, rootPoint]
  exact h


lemma walkFinalParent_of_not_nil {n : ℕ} (F : Factorization n) {s v : Fin n}
    (p : SimpleGraph.Walk (factorizationGraph F) s v) (par : Option (Fin n))
    (hp : ¬ p.Nil) :
    walkFinalParent F par p = some p.penultimate := by
  cases p with
  | nil => exact (hp SimpleGraph.Walk.Nil.nil).elim
  | cons h q => exact walkFinalParent_cons_eq_penultimate F par h q

lemma concat_not_nil {V : Type*} {G : SimpleGraph V} {s t v : V}
    (q : G.Walk s t) (h : G.Adj t v) : ¬ (q.concat h).Nil := by
  cases q with
  | nil => exact SimpleGraph.Walk.not_nil_cons
  | cons h0 q2 => rw [SimpleGraph.Walk.concat_cons]; exact SimpleGraph.Walk.not_nil_cons

lemma uniquePath_root {n : ℕ} (hn : 1 ≤ n) (F : Factorization n) :
    uniquePath hn F (rootPoint hn) = SimpleGraph.Walk.nil :=
  (eq_uniquePath hn F SimpleGraph.Walk.nil SimpleGraph.Walk.IsPath.nil).symm

lemma eq_addrOf_of_vertexAt {n : ℕ} (hn : 1 ≤ n) (F : Factorization n) :
    ∀ (u : Address) {v : Fin n} {p : Option (Fin n)},
      vertexAt F u = some (v, p) →
      u = addrOf hn F v ∧ p = walkFinalParent F none (uniquePath hn F v) := by
  intro u
  induction u using List.reverseRecOn with
  | nil =>
      intro v p h
      rw [vertexAt_root hn F] at h
      injection h with h1
      have hv : v = rootPoint hn := (congrArg Prod.fst h1).symm
      have hp : p = none := (congrArg Prod.snd h1).symm
      rw [hv, hp]
      simp [addrOf, addressAlong, walkFinalParent, uniquePath_root hn F]
  | append_singleton u j ih =>
      intro v p h
      obtain ⟨v', p', h', hp, hj_eq, hmem⟩ := vertexAt_cons_eq_childIndex F h
      obtain ⟨hu_eq, hp'_eq⟩ := ih h'
      have hadj : (factorizationGraph F).Adj v' v := (mem_childList F).mp hmem |>.1
      have hv_notmem : v ∉ (uniquePath hn F v').support := by
        intro hv
        cases hq' : uniquePath hn F v' with
        | nil =>
            have hv_root : v = rootPoint hn := by simpa [hq'] using hv
            exact hadj.ne hv_root.symm
        | cons h0 q2 =>
            have hpath' : (SimpleGraph.Walk.cons h0 q2).IsPath := by
              simpa [hq'] using uniquePath_isPath hn F v'
            have hv' : v ∈ (SimpleGraph.Walk.cons h0 q2).support := by simpa [hq'] using hv
            have hpen : v = (SimpleGraph.Walk.cons h0 q2).penultimate :=
              (transpositionGraph_isTree hn F).isAcyclic.eq_penultimate_of_adj_end
                hpath' hadj hv'
            have hp'v : p' = some v := by
              rw [hp'_eq, hq']
              rw [walkFinalParent_cons_eq_penultimate F none h0 q2, hpen]
            exact (mem_childList F).mp hmem |>.2 hp'v.symm
      have hq'_path : (uniquePath hn F v').IsPath := uniquePath_isPath hn F v'
      have hconcat_path : ((uniquePath hn F v').concat hadj).IsPath :=
        hq'_path.concat hv_notmem hadj
      have hq_eq : (uniquePath hn F v').concat hadj = uniquePath hn F v :=
        eq_uniquePath hn F _ hconcat_path
      have haddr_concat : addressAlong F none ((uniquePath hn F v').concat hadj) =
          addressAlong F none (uniquePath hn F v') ++
            [childIndex F v' (walkFinalParent F none (uniquePath hn F v')) v] :=
        addressAlong_concat F none _ hadj
      have hu_addr : u = addressAlong F none (uniquePath hn F v') := by
        simpa [addrOf] using hu_eq
      have hfinal : walkFinalParent F none ((uniquePath hn F v').concat hadj) = some v' := by
        rw [walkFinalParent_of_not_nil F _ none (concat_not_nil _ hadj),
          SimpleGraph.Walk.penultimate_concat]
      constructor
      · calc
          u ++ [j] = addressAlong F none (uniquePath hn F v') ++
              [childIndex F v' (walkFinalParent F none (uniquePath hn F v')) v] := by
                rw [hu_addr, hj_eq, hp'_eq]
          _ = addressAlong F none ((uniquePath hn F v').concat hadj) := haddr_concat.symm
          _ = addressAlong F none (uniquePath hn F v) := by rw [hq_eq]
          _ = addrOf hn F v := rfl
      · rw [← hq_eq]
        exact hp.trans hfinal.symm


noncomputable def sym2Swap {k : ℕ} : Sym2 (Fin k) → Equiv.Perm (Fin k) :=
  Sym2.lift ⟨fun a b => Equiv.swap a b, fun a b => Equiv.swap_comm a b⟩

@[simp] lemma sym2Swap_mk {k : ℕ} (a b : Fin k) :
    sym2Swap s(a, b) = Equiv.swap a b := rfl

lemma eq_pair_of_swap_eq {k : ℕ} {a b c d : Fin k} (hab : a ≠ b)
    (h : Equiv.swap a b = Equiv.swap c d) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  have hb : Equiv.swap c d a = b := by
    rw [← h, Equiv.swap_apply_left]
  rw [Equiv.swap_apply_def] at hb
  split_ifs at hb with hac had
  · exact Or.inl ⟨hac, hb.symm⟩
  · exact Or.inr ⟨had, hb.symm⟩
  · exact (hab hb).elim

lemma sym2Swap_injOn_edgeSet {k : ℕ} (G : SimpleGraph (Fin k)) :
    Set.InjOn sym2Swap G.edgeSet := by
  intro e he f hf heq
  induction e using Sym2.ind with
  | _ a b =>
    induction f using Sym2.ind with
    | _ c d =>
      have hab : a ≠ b := ((SimpleGraph.mem_edgeSet G).mp he).ne
      have hswap : Equiv.swap a b = Equiv.swap c d := by
        simpa using heq
      rcases eq_pair_of_swap_eq hab hswap with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact Sym2.eq_swap

lemma word_nodup {n : ℕ} (hn : 1 ≤ n) (F : Factorization n) : F.1.1.Nodup := by
  classical
  let G := factorizationGraph F
  have htree : G.IsTree := transpositionGraph_isTree hn F
  have hcard : G.edgeFinset.card = F.1.1.length := by
    have h : G.edgeFinset.card + 1 = n := by
      have := htree.card_edgeFinset
      simpa [G] using this
    rw [word_length hn F]
    omega
  have hsub : G.edgeFinset.image sym2Swap ⊆ F.1.1.toFinset := by
    intro τ hτ
    rw [Finset.mem_image] at hτ
    obtain ⟨e, he, rfl⟩ := hτ
    induction e using Sym2.ind with
    | _ a b =>
      have hadj : G.Adj a b := by
        have hmem : s(a, b) ∈ G.edgeSet := by
          simpa [SimpleGraph.mem_edgeFinset] using he
        exact (SimpleGraph.mem_edgeSet G).mp hmem
      have hadj' : (BGW.Combinatorics.transpositionGraph F.1.1).Adj a b := by
        simpa [G, factorizationGraph] using hadj
      exact List.mem_toFinset.mpr ((BGW.Combinatorics.adj_transpositionGraph_iff F.1.1 a b).mp hadj').2
  have hle : G.edgeFinset.card ≤ F.1.1.toFinset.card := by
    rw [← Finset.card_image_of_injOn (fun e he f hf h =>
      sym2Swap_injOn_edgeSet G ((SimpleGraph.mem_edgeFinset).mp he)
        ((SimpleGraph.mem_edgeFinset).mp hf) h)]
    exact Finset.card_le_card hsub
  have heq : F.1.1.toFinset.card = F.1.1.length :=
    le_antisymm (List.toFinset_card_le _) (by rw [← hcard]; exact hle)
  exact List.nodup_iff_length_dedup_eq.mpr (by simpa [List.card_toFinset] using heq)

lemma transposition_inj_on_times {n : ℕ} (hn : 1 ≤ n) (F : Factorization n) {j k : ℕ}
    (hj1 : 1 ≤ j) (hjn : j ≤ n - 1) (hk1 : 1 ≤ k) (hkn : k ≤ n - 1)
    (h : transposition F j = transposition F k) : j = k := by
  rw [transposition_getElem hn F hj1 hjn, transposition_getElem hn F hk1 hkn] at h
  have hlen := word_length hn F
  have hj : j - 1 < F.1.1.length := by omega
  have hk : k - 1 < F.1.1.length := by omega
  have := (List.Nodup.getElem_inj_iff (word_nodup hn F) (hi := hj) (hj := hk)).mp h
  omega

lemma edgeTime_eq_of_transposition {n : ℕ} (hn : 1 ≤ n) (F : Factorization n)
    {a b : Fin n} {j : ℕ} (hj1 : 1 ≤ j) (hjn : j ≤ n - 1)
    (h : transposition F j = Equiv.swap a b) : edgeTime F a b = j := by
  classical
  unfold edgeTime
  have hset : {t : ℕ | 1 ≤ t ∧ t ≤ n - 1 ∧ transposition F t = Equiv.swap a b} = {j} := by
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨ht1, htn, ht⟩
      exact transposition_inj_on_times hn F ht1 htn hj1 hjn (ht.trans h.symm)
    · rintro rfl
      exact ⟨hj1, hjn, h⟩
  rw [hset]
  simp

lemma exists_transposition_of_adj {n : ℕ} (hn : 1 ≤ n) (F : Factorization n)
    {a b : Fin n} (h : (factorizationGraph F).Adj a b) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ n - 1 ∧ transposition F j = Equiv.swap a b ∧
      edgeTime F a b = j := by
  have hmem : Equiv.swap a b ∈ F.1.1 := by
    have := (BGW.Combinatorics.adj_transpositionGraph_iff F.1.1 a b).mp h
    exact this.2
  obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hmem
  have hlen := word_length hn F
  let j := i + 1
  have hj1 : 1 ≤ j := by omega
  have hjn : j ≤ n - 1 := by omega
  have htr : transposition F j = Equiv.swap a b := by
    rw [transposition_getElem hn F hj1 hjn]
    simpa [j] using hget
  exact ⟨j, hj1, hjn, htr, edgeTime_eq_of_transposition hn F hj1 hjn htr⟩


lemma present_iff_vertexAt {n : ℕ} (hn : 1 ≤ n) (F : Factorization n) (u : Address) :
    Present (realizationTree F) u ↔ (vertexAt F u).isSome := by
  induction u using List.reverseRecOn with
  | nil =>
      have hn0 : 0 < n := by omega
      simp [vertexAt, realizationTree, hn0]
  | append_singleton u j ih =>
      rw [present_append_singleton]
      have hstep : vertexAt F (u ++ [j]) = addressStep F (vertexAt F u) j := by
        simp [vertexAt, List.foldl_append]
      rw [hstep, ih]
      cases hv : vertexAt F u with
      | none => simp [realizationTree, realizationOffspring, hv, addressStep]
      | some vp =>
          obtain ⟨v, p⟩ := vp
          simp [realizationTree, realizationOffspring, hv, addressStep_some_isSome]

lemma present_addrOf {n : ℕ} (hn : 1 ≤ n) (F : Factorization n) (v : Fin n) :
    Present (realizationTree F) (addrOf hn F v) := by
  rw [present_iff_vertexAt hn F, vertexAt_addrOf]
  rfl

lemma present_iff_exists_addrOf {n : ℕ} (hn : 1 ≤ n) (F : Factorization n)
    (u : Address) :
    Present (realizationTree F) u ↔ ∃ v : Fin n, u = addrOf hn F v := by
  constructor
  · intro hu
    rw [present_iff_vertexAt hn F] at hu
    cases hv : vertexAt F u with
    | none => simp [hv] at hu
    | some vp =>
        obtain ⟨v, p⟩ := vp
        refine ⟨v, ?_⟩
        exact (eq_addrOf_of_vertexAt hn F u hv).1
  · rintro ⟨v, rfl⟩
    exact present_addrOf hn F v

lemma addrOf_injective {n : ℕ} (hn : 1 ≤ n) (F : Factorization n) :
    Function.Injective (addrOf hn F) := by
  intro v1 v2 h
  have h1 := vertexAt_addrOf hn F v1
  have h2 := vertexAt_addrOf hn F v2
  rw [h] at h1
  have heq : some (v1, walkFinalParent F none (uniquePath hn F v1)) =
      some (v2, walkFinalParent F none (uniquePath hn F v2)) := h1.symm.trans h2
  exact congrArg Prod.fst (Option.some.inj heq)

lemma finiteVertices_realization {n : ℕ} (hn : 1 ≤ n) (F : Factorization n) :
    FiniteVertices (realizationTree F) := by
  unfold FiniteVertices
  have hset : {u : Address | Present (realizationTree F) u} = Set.range (addrOf hn F) := by
    ext u
    simp only [Set.mem_ofPred_eq, Set.mem_range]
    exact (present_iff_exists_addrOf hn F u).trans
      ⟨fun ⟨v, hv⟩ => ⟨v, hv.symm⟩, fun ⟨v, hv⟩ => ⟨v, hv.symm⟩⟩
  rw [hset]
  exact Set.finite_range _

lemma vertexCount_realization {n : ℕ} (hn : 1 ≤ n) (F : Factorization n) :
    vertexCount (realizationTree F) = n := by
  unfold vertexCount
  have hset : {u : Address | Present (realizationTree F) u} = Set.range (addrOf hn F) := by
    ext u
    simp only [Set.mem_ofPred_eq, Set.mem_range]
    exact (present_iff_exists_addrOf hn F u).trans
      ⟨fun ⟨v, hv⟩ => ⟨v, hv.symm⟩, fun ⟨v, hv⟩ => ⟨v, hv.symm⟩⟩
  rw [hset, Set.ncard_range_of_injective (addrOf_injective hn F)]
  simp

lemma walkFinalParent_uniquePath_eq_some {n : ℕ} (hn : 1 ≤ n) (F : Factorization n)
    {v : Fin n} (hv : v ≠ rootPoint hn) :
    ∃ p : Fin n, walkFinalParent F none (uniquePath hn F v) = some p := by
  cases hq : uniquePath hn F v with
  | nil => exact (hv rfl).elim
  | cons h0 q2 =>
      exact ⟨(SimpleGraph.Walk.cons h0 q2).penultimate,
        walkFinalParent_cons_eq_penultimate F none h0 q2⟩

lemma addrOf_eq_nil_iff {n : ℕ} (hn : 1 ≤ n) (F : Factorization n) (v : Fin n) :
    addrOf hn F v = [] ↔ v = rootPoint hn := by
  constructor
  · intro h
    by_contra hv
    obtain ⟨p, hp⟩ := walkFinalParent_uniquePath_eq_some hn F hv
    have hva := vertexAt_addrOf hn F v
    rw [h, vertexAt_root hn F, hp] at hva
    have hpair : (rootPoint hn, (none : Option (Fin n))) = (v, some p) := Option.some.inj hva
    exact nomatch (Prod.mk.inj hpair).2
  · rintro rfl
    simp [addrOf, uniquePath_root hn F, addressAlong]

lemma mark_eq_time_of_nonroot {n : ℕ} (F : Factorization n) {u : Address}
    {v : Fin n} {p : Option (Fin n)}
    (h : vertexAt F u = some (v, p)) (hune : u ≠ []) :
    ∃ p0 : Fin n, p = some p0 ∧ (factorizationGraph F).Adj p0 v ∧
      realizationMarks F 1 u = (edgeTime F p0 v : ℝ) := by
  rcases List.eq_nil_or_concat u with hnil | ⟨u', j, rfl⟩
  · exact (hune hnil).elim
  · rw [List.concat_eq_append] at h ⊢
    obtain ⟨v', p', h', hp, hj_eq, hmem⟩ := vertexAt_cons_eq_childIndex F h
    refine ⟨v', hp, (mem_childList F).mp hmem |>.1, ?_⟩
    simp [realizationMarks, h, hp]

lemma realizationMarks_mapsTo {n : ℕ} (hn : 1 ≤ n) (F : Factorization n) :
    Set.MapsTo (realizationMarks F 1) {u | u ≠ [] ∧ Present (realizationTree F) u}
      {r : ℝ | ∃ j : ℕ, 1 ≤ j ∧ j ≤ n - 1 ∧ r = j} := by
  intro u hu
  obtain ⟨hune, hpres⟩ := hu
  have hsome : (vertexAt F u).isSome := (present_iff_vertexAt hn F u).mp hpres
  cases hv : vertexAt F u with
  | none => simp [hv] at hsome
  | some vp =>
      obtain ⟨v, p⟩ := vp
      obtain ⟨p0, hp, hadj, hmark⟩ := mark_eq_time_of_nonroot F hv hune
      obtain ⟨j, hj1, hjn, htrans, htime⟩ := exists_transposition_of_adj hn F hadj
      exact ⟨j, hj1, hjn, by rw [hmark, htime]⟩

lemma realizationMarks_injOn {n : ℕ} (hn : 1 ≤ n) (F : Factorization n) :
    Set.InjOn (realizationMarks F 1) {u | u ≠ [] ∧ Present (realizationTree F) u} := by
  intro u1 hu1 u2 hu2 hmark
  obtain ⟨hune1, hpres1⟩ := hu1
  obtain ⟨hune2, hpres2⟩ := hu2
  have hsome1 : (vertexAt F u1).isSome := (present_iff_vertexAt hn F u1).mp hpres1
  have hsome2 : (vertexAt F u2).isSome := (present_iff_vertexAt hn F u2).mp hpres2
  cases hv1 : vertexAt F u1 with
  | none => simp [hv1] at hsome1
  | some vp1 =>
      obtain ⟨v1, p1⟩ := vp1
      cases hv2 : vertexAt F u2 with
      | none => simp [hv2] at hsome2
      | some vp2 =>
          obtain ⟨v2, p2⟩ := vp2
          obtain ⟨hu1_eq, hp1_eq⟩ := eq_addrOf_of_vertexAt hn F u1 hv1
          obtain ⟨hu2_eq, hp2_eq⟩ := eq_addrOf_of_vertexAt hn F u2 hv2
          obtain ⟨p10, hp1, hadj1, hmark1⟩ := mark_eq_time_of_nonroot F hv1 hune1
          obtain ⟨p20, hp2, hadj2, hmark2⟩ := mark_eq_time_of_nonroot F hv2 hune2
          obtain ⟨j1, hj11, hj1n, htrans1, htime1⟩ := exists_transposition_of_adj hn F hadj1
          obtain ⟨j2, hj21, hj2n, htrans2, htime2⟩ := exists_transposition_of_adj hn F hadj2
          have hmark_eq : (j1 : ℝ) = (j2 : ℝ) := by
            rw [← htime1, ← htime2, ← hmark1, ← hmark2]
            exact hmark
          have hj12 : j1 = j2 := Nat.cast_injective hmark_eq
          have hswap : Equiv.swap p10 v1 = Equiv.swap p20 v2 := by
            rw [← htrans1, ← htrans2, hj12]
          have hpair := eq_pair_of_swap_eq hadj1.ne hswap
          rcases hpair with ⟨hp_eq, hv_eq⟩ | ⟨hpv1, hpv2⟩
          · rw [hu1_eq, hu2_eq, hv_eq]
          · -- reversed orientation: v2 is parent of v1 and v1 parent of v2
            exfalso
            -- decompose u1 = u1' ++ [j1] and u2 = u2' ++ [j2]
            rcases List.eq_nil_or_concat u1 with hnil | ⟨u1', k1, hu1_cons⟩
            · exact (hune1 hnil).elim
            rcases List.eq_nil_or_concat u2 with hnil | ⟨u2', k2, hu2_cons⟩
            · exact (hune2 hnil).elim
            have hu1' : u1 = u1' ++ [k1] := by simpa [List.concat_eq_append] using hu1_cons
            have hu2' : u2 = u2' ++ [k2] := by simpa [List.concat_eq_append] using hu2_cons
            have hv1_adj : vertexAt F (u1' ++ [k1]) = some (v1, p1) := by
              rw [← hu1']; exact hv1
            have hv2_adj : vertexAt F (u2' ++ [k2]) = some (v2, p2) := by
              rw [← hu2']; exact hv2
            obtain ⟨v1', p1', h1', hp1', _, _⟩ := vertexAt_cons_eq_childIndex F hv1_adj
            obtain ⟨v2', p2', h2', hp2', _, _⟩ := vertexAt_cons_eq_childIndex F hv2_adj
            have hp10_v1' : p10 = v1' := Option.some.inj (hp1.symm.trans hp1')
            have hp20_v2' : p20 = v2' := Option.some.inj (hp2.symm.trans hp2')
            have hu1'eq : u1' = addrOf hn F v2 := by
              rw [(eq_addrOf_of_vertexAt hn F u1' h1').1, ← hp10_v1', hpv1]
            have hu2'eq : u2' = addrOf hn F v1 := by
              rw [(eq_addrOf_of_vertexAt hn F u2' h2').1, ← hp20_v2', hpv2]
            have hlen1 : (addrOf hn F v1).length = (addrOf hn F v2).length + 1 := by
              rw [← hu1_eq, hu1', List.length_append, hu1'eq]
              simp
            have hlen2 : (addrOf hn F v2).length = (addrOf hn F v1).length + 1 := by
              rw [← hu2_eq, hu2', List.length_append, hu2'eq]
              simp
            omega


lemma edgeLabelSet_eq_image (n : ℕ) :
    {r : ℝ | ∃ j : ℕ, 1 ≤ j ∧ j ≤ n - 1 ∧ r = j} =
      ((Finset.Icc 1 (n - 1)).image (fun j : ℕ => (j : ℝ)) : Finset ℝ) := by
  ext r
  simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_image, Finset.mem_Icc]
  constructor
  · rintro ⟨j, h1, h2, rfl⟩
    exact ⟨j, ⟨h1, h2⟩, rfl⟩
  · rintro ⟨j, ⟨h1, h2⟩, rfl⟩
    exact ⟨j, h1, h2, rfl⟩

lemma ncard_edgeLabelSet {n : ℕ} (hn : 1 ≤ n) :
    ({r : ℝ | ∃ j : ℕ, 1 ≤ j ∧ j ≤ n - 1 ∧ r = j}).ncard = n - 1 := by
  classical
  rw [edgeLabelSet_eq_image n, Set.ncard_coe_finset]
  rw [Finset.card_image_of_injective]
  · rw [Nat.card_Icc]
    omega
  · intro a b h
    exact Nat.cast_injective h

lemma ncard_nonroot_present {n : ℕ} (hn : 1 ≤ n) (F : Factorization n) :
    ({u : Address | u ≠ [] ∧ Present (realizationTree F) u}).ncard = n - 1 := by
  have hD : {u : Address | u ≠ [] ∧ Present (realizationTree F) u} =
      {u : Address | Present (realizationTree F) u} \ {[]} := by
    ext u
    simp [and_comm]
  have hcard := vertexCount_realization hn F
  unfold vertexCount at hcard
  rw [hD, Set.ncard_sdiff_singleton_of_mem (present_nil (realizationTree F)), hcard]

/-- The edge marks of `realization F 1` biject the non-root vertices onto `{1, …, n - 1}`. -/
lemma realizationMarks_bijOn {n : ℕ} (hn : 1 ≤ n) (F : Factorization n) :
    Set.BijOn (realizationMarks F 1) {u | u ≠ [] ∧ Present (realizationTree F) u}
      {r : ℝ | ∃ j : ℕ, 1 ≤ j ∧ j ≤ n - 1 ∧ r = j} := by
  classical
  have hmaps := realizationMarks_mapsTo hn F
  have hinj := realizationMarks_injOn hn F
  let D : Set Address := {u | u ≠ [] ∧ Present (realizationTree F) u}
  let R : Set ℝ := {r | ∃ j : ℕ, 1 ≤ j ∧ j ≤ n - 1 ∧ r = j}
  have hcardD : D.ncard = n - 1 := by simpa [D] using ncard_nonroot_present hn F
  have hcardR : R.ncard = n - 1 := by simpa [R] using ncard_edgeLabelSet hn
  have hfinR : R.Finite := by
    have hset : R = ((Finset.Icc 1 (n - 1)).image (fun j : ℕ => (j : ℝ)) : Finset ℝ) := by
      simpa [R] using edgeLabelSet_eq_image n
    rw [hset]
    exact Finset.finite_toSet _
  refine ⟨hmaps, hinj, ?_⟩
  have hsub_image : realizationMarks F 1 '' D ⊆ R := by
    rintro y ⟨u, hu, rfl⟩
    exact hmaps hu
  have hcard_image : (realizationMarks F 1 '' D).ncard = D.ncard := hinj.ncard_image
  have heq : realizationMarks F 1 '' D = R := by
    apply Set.eq_of_subset_of_ncard_le hsub_image ?_ hfinR
    rw [hcard_image, hcardD, hcardR]
  intro y hy
  have hy' : y ∈ realizationMarks F 1 '' D := by rwa [heq]
  obtain ⟨u, hu, rfl⟩ := hy'
  exact ⟨u, hu, rfl⟩


lemma IsRootedTreeIso.symm_aux {T S : Tree}
    {f : {u : Address // Present T u} ≃ {u : Address // Present S u}}
    (hf : IsRootedTreeIso f) : IsRootedTreeIso f.symm := by
  refine ⟨?_, ?_⟩
  · rw [← hf.1]
    exact f.symm_apply_apply _
  · intro u v
    have h := (hf.2 (f.symm u) (f.symm v)).symm
    simpa using h

noncomputable def pointedGraphHom {T S : Tree}
    (f : {u : Address // Present T u} ≃ {u : Address // Present S u})
    (hf : IsRootedTreeIso f) :
    pointedParentGraph T →g pointedParentGraph S where
  toFun := f
  map_rel' := by
    intro u v huv
    unfold pointedParentGraph at huv ⊢
    rw [SimpleGraph.fromRel_adj] at huv ⊢
    rcases huv with ⟨hne, hadj⟩
    refine ⟨fun h => hne (f.injective h), ?_⟩
    rcases hadj with h | h
    · exact Or.inl ((hf.2 u v).mp h)
    · exact Or.inr ((hf.2 v u).mp h)

lemma pointedGraphHom_apply {T S : Tree}
    (f : {u : Address // Present T u} ≃ {u : Address // Present S u})
    (hf : IsRootedTreeIso f) (u : {u : Address // Present T u}) :
    pointedGraphHom f hf u = f u := rfl

lemma TreeAdjacent.length_le {T : Tree} {u v : Address} (h : TreeAdjacent T u v) :
    u.length ≤ v.length + 1 ∧ v.length ≤ u.length + 1 := by
  unfold TreeAdjacent at h
  rcases h with ⟨_, _, h⟩
  rcases h with ⟨hne, hd⟩ | ⟨hne, hd⟩
  · rw [← hd]
    constructor
    · simp [List.length_dropLast]; omega
    · simp [List.length_dropLast]; omega
  · rw [← hd]
    constructor
    · simp [List.length_dropLast]; omega
    · simp [List.length_dropLast]; omega

lemma parentWalk_length {T : Tree} (u : Address) (hu : Present T u) :
    ∃ p : (pointedParentGraph T).Walk ⟨[], present_nil T⟩ ⟨u, hu⟩, p.length = u.length := by
  induction u using List.reverseRecOn with
  | nil =>
      exact ⟨SimpleGraph.Walk.nil, rfl⟩
  | append_singleton u j ih =>
      have hu_split := (present_append_singleton T u j).mp hu
      obtain ⟨hu', _, _⟩ := hu_split
      obtain ⟨p, hp⟩ := ih hu'
      have huv : u ++ [j] ≠ [] := by simp
      have hpar : PointedParentAdjacent T (u ++ [j]) u := by
        simp only [PointedParentAdjacent, TreeAdjacent]
        exact ⟨hu, hu', Or.inl ⟨huv, by simp⟩⟩
      have hadj : (pointedParentGraph T).Adj ⟨u, hu'⟩ ⟨u ++ [j], hu⟩ := by
        unfold pointedParentGraph
        rw [SimpleGraph.fromRel_adj]
        refine ⟨?_, Or.inr hpar⟩
        intro heq
        have hlen := congrArg (fun x : {x : Address // Present T x} => x.1.length) heq
        simp at hlen
      refine ⟨p.concat hadj, ?_⟩
      rw [SimpleGraph.Walk.length_concat, hp]
      simp

lemma walk_length_le_length {T : Tree} {v w : {u : Address // Present T u}}
    (p : (pointedParentGraph T).Walk v w) :
    w.1.length ≤ v.1.length + p.length := by
  induction p with
  | nil => simp
  | @cons v w z h p ih =>
      have hstep : w.1.length ≤ v.1.length + 1 := by
        unfold pointedParentGraph at h
        rw [SimpleGraph.fromRel_adj] at h
        rcases h.2 with hv | hw
        · have := (TreeAdjacent.length_le (T := T) hv).2
          exact this
        · have := (TreeAdjacent.length_le (T := T) hw).1
          exact this
      rw [SimpleGraph.Walk.length_cons]
      omega

lemma pointedParentGraph_connected (T : Tree) :
    (pointedParentGraph T).Connected := by
  refine @SimpleGraph.Connected.mk _ _ ?_ ⟨⟨[], present_nil T⟩⟩
  intro u v
  obtain ⟨p, _⟩ := parentWalk_length u.1 u.2
  obtain ⟨q, _⟩ := parentWalk_length v.1 v.2
  exact p.reachable.symm.trans q.reachable

lemma dist_eq_length {T : Tree} (u : Address) (hu : Present T u) :
    (pointedParentGraph T).dist ⟨[], present_nil T⟩ ⟨u, hu⟩ = u.length := by
  obtain ⟨p, hp⟩ := parentWalk_length u hu
  apply le_antisymm
  · rw [← hp]
    exact SimpleGraph.dist_le p
  · obtain ⟨q, hq⟩ := (pointedParentGraph_connected T).exists_walk_length_eq_dist
      ⟨[], present_nil T⟩ ⟨u, hu⟩
    have hle := walk_length_le_length q
    rw [hq] at hle
    simpa using hle


lemma rootedIso_dist {T S : Tree}
    {f : {u : Address // Present T u} ≃ {u : Address // Present S u}}
    (hf : IsRootedTreeIso f) (u v : {u : Address // Present T u}) :
    (pointedParentGraph T).dist u v =
      (pointedParentGraph S).dist (f u) (f v) := by
  have hf' : IsRootedTreeIso f.symm := IsRootedTreeIso.symm_aux hf
  let hom : pointedParentGraph T →g pointedParentGraph S := pointedGraphHom f hf
  let hom' : pointedParentGraph S →g pointedParentGraph T := pointedGraphHom f.symm hf'
  apply le_antisymm
  · obtain ⟨q, hq⟩ :=
      (pointedParentGraph_connected S).exists_walk_length_eq_dist (f u) (f v)
    have h := SimpleGraph.dist_le (q.map hom')
    rw [SimpleGraph.Walk.length_map, hq] at h
    simpa [hom', pointedGraphHom] using h
  · obtain ⟨p, hp⟩ := (pointedParentGraph_connected T).exists_walk_length_eq_dist u v
    have h := SimpleGraph.dist_le (p.map hom)
    rw [SimpleGraph.Walk.length_map, hp] at h
    exact h

lemma rootedIso_length {T S : Tree}
    {f : {u : Address // Present T u} ≃ {u : Address // Present S u}}
    (hf : IsRootedTreeIso f) (u : {u : Address // Present T u}) :
    (f u).1.length = u.1.length := by
  calc
    (f u).1.length = (pointedParentGraph S).dist ⟨[], present_nil S⟩ (f u) :=
      (dist_eq_length (f u).1 (f u).2).symm
    _ = (pointedParentGraph S).dist (f ⟨[], present_nil T⟩) (f u) := by rw [hf.1]
    _ = (pointedParentGraph T).dist ⟨[], present_nil T⟩ u :=
      (rootedIso_dist hf ⟨[], present_nil T⟩ u).symm
    _ = u.1.length := dist_eq_length u.1 u.2

lemma rootedIso_child_addr {T S : Tree}
    {f : {u : Address // Present T u} ≃ {u : Address // Present S u}}
    (hf : IsRootedTreeIso f) {u' : Address} (hu' : Present T u') {j : ℕ}
    (huj : Present T (u' ++ [j])) :
    ∃ k : ℕ, (f ⟨u' ++ [j], huj⟩).1 = (f ⟨u', hu'⟩).1 ++ [k] := by
  have hadjT : TreeAdjacent T u' (u' ++ [j]) := by
    refine ⟨hu', huj, Or.inr ⟨by simp, by simp⟩⟩
  have hadjS : TreeAdjacent S (f ⟨u', hu'⟩).1 (f ⟨u' ++ [j], huj⟩).1 :=
    (hf.2 ⟨u', hu'⟩ ⟨u' ++ [j], huj⟩).mp hadjT
  have hlen := rootedIso_length hf ⟨u' ++ [j], huj⟩
  have hlen' := rootedIso_length hf ⟨u', hu'⟩
  simp only [List.length_append, List.length_singleton] at hlen
  simp at hlen'
  unfold TreeAdjacent at hadjS
  rcases hadjS with ⟨hw, hw', hdisj⟩
  rcases hdisj with ⟨hne1, hd1⟩ | ⟨hne2, hd2⟩
  · exfalso
    have hlen_drop := congrArg List.length hd1
    rw [List.length_dropLast] at hlen_drop
    rw [hlen', hlen] at hlen_drop
    omega
  · refine ⟨(f ⟨u' ++ [j], huj⟩).1.getLast hne2, ?_⟩
    have := List.dropLast_append_getLast hne2
    rw [hd2] at this
    exact this.symm

noncomputable def vertexEquiv {n : ℕ} (hn : 1 ≤ n) (F : Factorization n) :
    Fin n ≃ {u : Address // Present (realizationTree F) u} where
  toFun v := ⟨addrOf hn F v, present_addrOf hn F v⟩
  invFun u := Classical.choose ((present_iff_exists_addrOf hn F u.1).mp u.2)
  left_inv v := by
    have h := Classical.choose_spec ((present_iff_exists_addrOf hn F (addrOf hn F v)).mp
      (present_addrOf hn F v))
    exact (addrOf_injective hn F h).symm
  right_inv u := by
    have h := Classical.choose_spec ((present_iff_exists_addrOf hn F u.1).mp u.2)
    exact Subtype.ext h.symm

lemma vertexEquiv_apply {n : ℕ} (hn : 1 ≤ n) (F : Factorization n) (v : Fin n) :
    (vertexEquiv hn F v).1 = addrOf hn F v := rfl

lemma vertexEquiv_root {n : ℕ} (hn : 1 ≤ n) (F : Factorization n) :
    vertexEquiv hn F (rootPoint hn) = ⟨[], present_nil (realizationTree F)⟩ := by
  apply Subtype.ext
  simp [vertexEquiv, addrOf, uniquePath_root hn F, addressAlong]

lemma swap_conj {k : ℕ} (π : Equiv.Perm (Fin k)) (a b : Fin k) :
    π * Equiv.swap a b * π⁻¹ = Equiv.swap (π a) (π b) := by
  rw [← Equiv.symm_trans_swap_trans a b π]
  ext x
  simp only [Equiv.Perm.mul_apply, Equiv.trans_apply, Equiv.swap_apply_def]
  by_cases h1 : π.symm x = a
  · have hx : x = π a := by
      have := congrArg π h1
      simpa using this
    simp [hx]
  · by_cases h2 : π.symm x = b
    · have hx : x = π b := by
        have := congrArg π h2
        simpa using this
      simp [hx]
    · have hx1 : x ≠ π a := by
        intro h
        apply h1
        rw [h]
        simp
      have hx2 : x ≠ π b := by
        intro h
        apply h2
        rw [h]
        simp
      simp [h1, h2]


lemma addrOf_nonroot_data {n : ℕ} (hn : 1 ≤ n) (F : Factorization n) {v : Fin n}
    (hv : v ≠ rootPoint hn) :
    ∃ (u' : Address) (v' : Fin n) (p' : Option (Fin n)) (j : ℕ),
      u' = addrOf hn F v' ∧ addrOf hn F v = u' ++ [j] ∧
        vertexAt F u' = some (v', p') ∧ (factorizationGraph F).Adj v' v ∧
        walkFinalParent F none (uniquePath hn F v) = some v' ∧
        realizationMarks F 1 (addrOf hn F v) = (edgeTime F v' v : ℝ) := by
  have hu_ne : addrOf hn F v ≠ [] := by
    intro h
    exact hv ((addrOf_eq_nil_iff hn F v).mp h)
  rcases List.eq_nil_or_concat (addrOf hn F v) with hnil | ⟨u', j, hconcat⟩
  · exact (hu_ne hnil).elim
  · have hu_eq : addrOf hn F v = u' ++ [j] := by simpa [List.concat_eq_append] using hconcat
    have hva : vertexAt F (u' ++ [j]) = some (v, walkFinalParent F none (uniquePath hn F v)) := by
      rw [← hu_eq]
      exact vertexAt_addrOf hn F v
    obtain ⟨v', p', h', hp, hj, hmem⟩ := vertexAt_cons_eq_childIndex F hva
    have hu'_eq : u' = addrOf hn F v' := (eq_addrOf_of_vertexAt hn F u' h').1
    have hp_eq : walkFinalParent F none (uniquePath hn F v) = some v' := hp
    refine ⟨u', v', p', j, hu'_eq, hu_eq, h', (mem_childList F).mp hmem |>.1, hp_eq, ?_⟩
    have hmark : realizationMarks F 1 (u' ++ [j]) = (edgeTime F v' v : ℝ) := by
      simp [realizationMarks, hva, hp]
    rw [hu_eq]
    exact hmark

noncomputable def permOfIso {n : ℕ} (hn : 1 ≤ n) (F G : Factorization n)
    (f : {u : Address // Present (realizationTree F) u} ≃
      {u : Address // Present (realizationTree G) u}) : Equiv.Perm (Fin n) :=
  (vertexEquiv hn F).trans (f.trans (vertexEquiv hn G).symm)

lemma addrOf_permOfIso {n : ℕ} (hn : 1 ≤ n) (F G : Factorization n)
    (f : {u : Address // Present (realizationTree F) u} ≃
      {u : Address // Present (realizationTree G) u}) (v : Fin n) :
    addrOf hn G (permOfIso hn F G f v) = (f (vertexEquiv hn F v)).1 := by
  have h := (vertexEquiv hn G).apply_symm_apply (f (vertexEquiv hn F v))
  exact congrArg Subtype.val h

lemma permOfIso_root {n : ℕ} (hn : 1 ≤ n) (F G : Factorization n)
    (f : {u : Address // Present (realizationTree F) u} ≃
      {u : Address // Present (realizationTree G) u})
    (hf : IsRootedTreeIso f) :
    permOfIso hn F G f (rootPoint hn) = rootPoint hn := by
  apply (vertexEquiv hn G).injective
  simp only [permOfIso, Equiv.trans_apply]
  rw [vertexEquiv_root hn F, hf.1, (vertexEquiv hn G).apply_symm_apply, vertexEquiv_root hn G]


lemma transposition_eq_conj_of_iso {n : ℕ} (hn : 1 ≤ n) (F G : Factorization n)
    (f : {u : Address // Present (realizationTree F) u} ≃
      {u : Address // Present (realizationTree G) u})
    (hf : IsRootedTreeIso f)
    (hmarks : ∀ (u : Address) (hu : Present (realizationTree F) u), u ≠ [] →
      realizationMarks F 1 u = realizationMarks G 1 (f ⟨u, hu⟩).1)
    {j : ℕ} (hj1 : 1 ≤ j) (hjn : j ≤ n - 1) :
    transposition G j = permOfIso hn F G f * transposition F j * (permOfIso hn F G f)⁻¹ := by
  classical
  let π := permOfIso hn F G f
  have hR : (j : ℝ) ∈ {r : ℝ | ∃ j' : ℕ, 1 ≤ j' ∧ j' ≤ n - 1 ∧ r = j'} :=
    ⟨j, hj1, hjn, rfl⟩
  have hmem : (j : ℝ) ∈ realizationMarks F 1 ''
      {u : Address | u ≠ [] ∧ Present (realizationTree F) u} :=
    (realizationMarks_bijOn hn F).2.2 hR
  obtain ⟨uF, huF, hmark_uF⟩ := hmem
  obtain ⟨v, hv_eq⟩ := (present_iff_exists_addrOf hn F uF).mp huF.2
  have hv_ne : v ≠ rootPoint hn := by
    intro hroot
    apply huF.1
    rw [hv_eq, hroot]
    simp [addrOf, uniquePath_root hn F, addressAlong]
  obtain ⟨u', v', p', k, hu'_eq, haddr_eq, hvertex', hadjF, hp_final', hmark_data⟩ :=
    addrOf_nonroot_data hn F hv_ne
  have hmarkF_data : realizationMarks F 1 uF = (edgeTime F v' v : ℝ) := by
    rw [hv_eq]
    exact hmark_data
  have htimeF : edgeTime F v' v = j := by
    apply Nat.cast_injective (R := ℝ)
    rw [← hmarkF_data]
    exact hmark_uF
  have hu'_present : Present (realizationTree F) u' := by
    rw [hu'_eq]
    exact present_addrOf hn F v'
  have huF_present : Present (realizationTree F) (u' ++ [k]) := by
    rw [← haddr_eq, ← hv_eq]
    exact huF.2
  obtain ⟨l, hl⟩ := rootedIso_child_addr hf hu'_present huF_present
  let uG' : Address := (f ⟨u', hu'_present⟩).1
  let uG : Address := (f ⟨uF, huF.2⟩).1
  have hsub : (⟨u' ++ [k], huF_present⟩ :
      {u : Address // Present (realizationTree F) u}) = ⟨uF, huF.2⟩ := by
    apply Subtype.ext
    change u' ++ [k] = uF
    rw [← haddr_eq]
    exact hv_eq.symm
  have huG_eq : uG = uG' ++ [l] := by
    have h := congrArg (fun x => (f x).1) hsub
    rw [hl] at h
    exact h.symm
  have huG_addr : addrOf hn G (π v) = uG := by
    rw [show π v = permOfIso hn F G f v from rfl, addrOf_permOfIso hn F G f v]
    have hqu : vertexEquiv hn F v = ⟨uF, huF.2⟩ := by
      apply Subtype.ext
      exact hv_eq.symm
    rw [hqu]
  have huG'_addr : addrOf hn G (π v') = uG' := by
    rw [show π v' = permOfIso hn F G f v' from rfl, addrOf_permOfIso hn F G f v']
    have hqu' : vertexEquiv hn F v' = ⟨u', hu'_present⟩ := by
      apply Subtype.ext
      exact hu'_eq.symm
    rw [hqu']
  have hvG : vertexAt G (uG' ++ [l]) =
      some (π v, walkFinalParent G none (uniquePath hn G (π v))) := by
    rw [← huG_eq, ← huG_addr]
    exact vertexAt_addrOf hn G (π v)
  obtain ⟨vG', pG', hvertexG', hpG', hl_idx, hmemG⟩ := vertexAt_cons_eq_childIndex G hvG
  have hvertexG'_addr : vertexAt G uG' =
      some (π v', walkFinalParent G none (uniquePath hn G (π v'))) := by
    rw [← huG'_addr]
    exact vertexAt_addrOf hn G (π v')
  have hvG'_eq : vG' = π v' := by
    rw [hvertexG'_addr] at hvertexG'
    exact (congrArg Prod.fst (Option.some.inj hvertexG')).symm
  have hadjG : (factorizationGraph G).Adj (π v') (π v) := by
    have hmemG' : π v ∈ childList G (π v') pG' := by simpa [hvG'_eq] using hmemG
    exact (mem_childList G).mp hmemG' |>.1
  have hvG_parent : vertexAt G (uG' ++ [l]) = some (π v, some (π v')) := by
    rw [hvG, hpG', hvG'_eq]
  obtain ⟨p0G, hp0G, _, hmarkG_data⟩ :=
    mark_eq_time_of_nonroot G hvG_parent (by simp)
  have hp0G_eq : p0G = π v' := (Option.some.inj hp0G).symm
  have hmarkG : realizationMarks G 1 uG = (edgeTime G (π v') (π v) : ℝ) := by
    rw [huG_eq, ← hp0G_eq]
    exact hmarkG_data
  have htimeG : edgeTime G (π v') (π v) = j := by
    apply Nat.cast_injective (R := ℝ)
    rw [← hmarkG, ← hmarks uF huF.2 huF.1]
    exact hmark_uF
  obtain ⟨jF, _, _, htrF, htimeF'⟩ := exists_transposition_of_adj hn F hadjF
  have hjF_eq : jF = j := by rw [← htimeF', htimeF]
  have htrF_j : transposition F j = Equiv.swap v' v := by
    rw [← hjF_eq]
    exact htrF
  obtain ⟨jG, _, _, htrG, htimeG'⟩ := exists_transposition_of_adj hn G hadjG
  have hjG_eq : jG = j := by rw [← htimeG', htimeG]
  have htrG_j : transposition G j = Equiv.swap (π v') (π v) := by
    rw [← hjG_eq]
    exact htrG
  rw [htrG_j, ← swap_conj π v' v, ← htrF_j]


lemma list_prod_map_conj {α : Type*} (π : Equiv.Perm α) (l : List (Equiv.Perm α)) :
    (l.map (fun τ => π * τ * π⁻¹)).prod = π * l.prod * π⁻¹ := by
  induction l with
  | nil => simp
  | cons τ l ih =>
      simp only [List.map_cons, List.prod_cons, ih]
      group

lemma word_eq_map_conj {n : ℕ} (hn : 1 ≤ n) (F G : Factorization n)
    (π : Equiv.Perm (Fin n))
    (hconj : ∀ j : ℕ, 1 ≤ j → j ≤ n - 1 →
      transposition G j = π * transposition F j * π⁻¹) :
    G.1.1 = F.1.1.map (fun τ => π * τ * π⁻¹) := by
  apply List.ext_getElem
  · rw [List.length_map, word_length hn G, word_length hn F]
  · intro i hiG hiF
    have hlenF := word_length hn F
    have hlenG := word_length hn G
    have hGi : G.1.1[i] = transposition G (i + 1) := by
      simpa using (transposition_getElem hn G (j := i + 1) (by omega) (by omega)).symm
    have hFi : F.1.1[i] = transposition F (i + 1) := by
      simpa using (transposition_getElem hn F (j := i + 1) (by omega) (by omega)).symm
    rw [List.getElem_map, hGi, hconj (i + 1) (by omega) (by omega), hFi]

lemma prod_eq_conj {n : ℕ} (hn : 1 ≤ n) (F G : Factorization n)
    (π : Equiv.Perm (Fin n))
    (hconj : ∀ j : ℕ, 1 ≤ j → j ≤ n - 1 →
      transposition G j = π * transposition F j * π⁻¹) :
    G.1.1.reverse.prod = π * F.1.1.reverse.prod * π⁻¹ := by
  have hword := word_eq_map_conj hn F G π hconj
  have hmap : G.1.1.reverse = F.1.1.reverse.map (fun τ => π * τ * π⁻¹) := by
    rw [hword, List.map_reverse]
  rw [hmap, list_prod_map_conj]

lemma eq_one_of_commute_finRotate {n : ℕ} (hn : 1 ≤ n) (π : Equiv.Perm (Fin n))
    (hfix : π (rootPoint hn) = rootPoint hn)
    (hcomm : ∀ x : Fin n, π (finRotate n x) = finRotate n (π x)) : π = 1 := by
  apply Equiv.ext
  intro x
  by_cases hn1 : n = 1
  · subst n
    exact Subsingleton.elim (π x) ((1 : Equiv.Perm (Fin 1)) x)
  · have hn2 : 2 ≤ n := by omega
    by_cases hx : x = rootPoint hn
    · subst hx
      simpa using hfix
    · have hc := isCycle_finRotate_of_le hn2
      have hroot_mem : rootPoint hn ∈ (finRotate n).support := by
        rw [support_finRotate_of_le hn2]
        exact Finset.mem_univ _
      have hx_mem : x ∈ (finRotate n).support := by
        rw [support_finRotate_of_le hn2]
        exact Finset.mem_univ _
      have hroot_ne : finRotate n (rootPoint hn) ≠ rootPoint hn :=
        Equiv.Perm.mem_support.mp hroot_mem
      have hx_ne : finRotate n x ≠ x := Equiv.Perm.mem_support.mp hx_mem
      obtain ⟨k, hk⟩ := hc.exists_pow_eq hroot_ne hx_ne
      have hpow : ∀ k : ℕ, π ((finRotate n ^ k) (rootPoint hn)) =
          (finRotate n ^ k) (π (rootPoint hn)) := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
            simp only [pow_succ', Equiv.Perm.mul_apply, hcomm, ih]
      have hx' : π x = x := by
        calc
          π x = π ((finRotate n ^ k) (rootPoint hn)) := by rw [hk]
          _ = (finRotate n ^ k) (π (rootPoint hn)) := hpow k
          _ = (finRotate n ^ k) (rootPoint hn) := by rw [hfix]
          _ = x := hk
      simpa using hx'


/-- Injectivity of `F ↦ edgeTree F 1`: a pointed tree shape determines the factorization. -/
lemma edgeTree_injective {n : ℕ} (hn : 1 ≤ n) :
    Set.InjOn (fun F : Factorization n => edgeTree F 1) Set.univ := by
  intro F _ G _ h
  have hiso : PointedMarkedIso (realization F 1) (realization G 1) :=
    (pointedShape_eq_iff (realization F 1) (realization G 1)).mp h
  obtain ⟨f, hfroot, hfmarks⟩ := hiso
  let π := permOfIso hn F G f
  have hconj : ∀ j : ℕ, 1 ≤ j → j ≤ n - 1 →
      transposition G j = π * transposition F j * π⁻¹ :=
    fun j hj1 hjn => transposition_eq_conj_of_iso hn F G f hfroot hfmarks hj1 hjn
  have hprod := prod_eq_conj hn F G π hconj
  have hrot : finRotate n = π * finRotate n * π⁻¹ := by
    calc
      finRotate n = G.1.1.reverse.prod := G.2.2.symm
      _ = π * F.1.1.reverse.prod * π⁻¹ := hprod
      _ = π * finRotate n * π⁻¹ := by rw [F.2.2]
  have hfix : π (rootPoint hn) = rootPoint hn := permOfIso_root hn F G f hfroot
  have hcomm : ∀ x : Fin n, π (finRotate n x) = finRotate n (π x) := by
    intro x
    have hx := congrArg (fun σ : Equiv.Perm (Fin n) => σ (π x)) hrot
    simpa [Equiv.Perm.mul_apply] using hx.symm
  have hπ_one : π = 1 := eq_one_of_commute_finRotate hn π hfix hcomm
  have htrans_eq : ∀ j : ℕ, 1 ≤ j → j ≤ n - 1 →
      transposition G j = transposition F j := by
    intro j hj1 hjn
    have h:= hconj j hj1 hjn
    rw [hπ_one] at h
    simpa using h
  have hword : G.1.1 = F.1.1 := by
    apply List.ext_getElem
    · rw [word_length hn G, word_length hn F]
    · intro i hiG hiF
      have hlenG := word_length hn G
      have hlenF := word_length hn F
      have hi_n : i < n - 1 := by omega
      have hGi : G.1.1[i] = transposition G (i + 1) := by
        simpa using (transposition_getElem hn G (j := i + 1) (by omega) (by omega)).symm
      have hFi : F.1.1[i] = transposition F (i + 1) := by
        simpa using (transposition_getElem hn F (j := i + 1) (by omega) (by omega)).symm
      rw [hGi, htrans_eq (i + 1) (by omega) (by omega), hFi]
  apply Subtype.ext
  apply List.Vector.toList_injective
  exact hword.symm


lemma TreeAdjacent.symm_aux {T : Tree} {u v : Address} (h : TreeAdjacent T u v) :
    TreeAdjacent T v u := by
  unfold TreeAdjacent at h ⊢
  rcases h with ⟨hu, hv, hd⟩
  refine ⟨hv, hu, ?_⟩
  rcases hd with hd | hd
  · exact Or.inr hd
  · exact Or.inl hd

lemma pointedParentGraph_adj_iff {T : Tree} {u v : Address}
    (hu : Present T u) (hv : Present T v) :
    (pointedParentGraph T).Adj ⟨u, hu⟩ ⟨v, hv⟩ ↔ u ≠ v ∧ TreeAdjacent T u v := by
  unfold pointedParentGraph
  rw [SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨hne, h⟩
    refine ⟨fun he => hne (Subtype.ext he), ?_⟩
    rcases h with h | h
    · exact h
    · exact TreeAdjacent.symm_aux h
  · rintro ⟨hne, h⟩
    exact ⟨fun he => hne (congrArg Subtype.val he), Or.inl h⟩

lemma uniquePath_not_nil_of_ne_root {n : ℕ} (hn : 1 ≤ n) (F : Factorization n)
    {v : Fin n} (hv : v ≠ rootPoint hn) : ¬ (uniquePath hn F v).Nil :=
  SimpleGraph.Walk.not_nil_of_ne hv.symm

lemma walkFinalParent_uniquePath_eq_penultimate {n : ℕ} (hn : 1 ≤ n)
    (F : Factorization n) {v : Fin n} (hv : v ≠ rootPoint hn) :
    walkFinalParent F none (uniquePath hn F v) = some (uniquePath hn F v).penultimate :=
  walkFinalParent_of_not_nil F _ none (uniquePath_not_nil_of_ne_root hn F hv)

lemma treeAdjacent_addrOf_of_penultimate {n : ℕ} (hn : 1 ≤ n) (F : Factorization n)
    {a b : Fin n} (hb : b ≠ rootPoint hn)
    (hpen : a = (uniquePath hn F b).penultimate) :
    TreeAdjacent (realizationTree F) (addrOf hn F a) (addrOf hn F b) := by
  obtain ⟨u', v', p', k, hu'_eq, haddr_eq, hvertex', hadj', hp_final', hmark'⟩ :=
    addrOf_nonroot_data hn F hb
  have hparent : v' = a := by
    rw [hpen]
    have h1 := walkFinalParent_uniquePath_eq_penultimate hn F hb
    exact Option.some.inj (hp_final'.symm.trans h1)
  have hba : addrOf hn F b = addrOf hn F a ++ [k] := by
    rw [haddr_eq, hu'_eq, hparent]
  refine ⟨present_addrOf hn F a, present_addrOf hn F b, Or.inr ⟨?_, ?_⟩⟩
  · rw [hba]
    simp
  · rw [hba]
    simp

lemma adj_of_dropLast_addrOf_eq {n : ℕ} (hn : 1 ≤ n) (F : Factorization n)
    {a b : Fin n} (hne : a ≠ b) (hd : (addrOf hn F a).dropLast = addrOf hn F b) :
    (factorizationGraph F).Adj b a := by
  have ha_ne_nil : addrOf hn F a ≠ [] := by
    intro hnil
    have hb_nil : addrOf hn F b = [] := by rw [← hd, hnil]; rfl
    have ha_root : a = rootPoint hn := (addrOf_eq_nil_iff hn F a).mp hnil
    have hb_root : b = rootPoint hn := (addrOf_eq_nil_iff hn F b).mp hb_nil
    exact hne (ha_root.trans hb_root.symm)
  let k := (addrOf hn F a).getLast ha_ne_nil
  have hk : addrOf hn F a = addrOf hn F b ++ [k] := by
    have h := List.dropLast_append_getLast ha_ne_nil
    rw [hd] at h
    exact h.symm
  have hv : vertexAt F (addrOf hn F b ++ [k]) =
      some (a, walkFinalParent F none (uniquePath hn F a)) := by
    rw [← hk]
    exact vertexAt_addrOf hn F a
  obtain ⟨v', p', h', hp, hj, hmem⟩ := vertexAt_cons_eq_childIndex F hv
  have hv'b : v' = b := by
    have h1 := vertexAt_addrOf hn F b
    rw [h'] at h1
    exact congrArg Prod.fst (Option.some.inj h1)
  have hmem' : a ∈ childList F b p' := by simpa [hv'b] using hmem
  exact (mem_childList F).mp hmem' |>.1

lemma pointedParentGraph_vertexEquiv_adj {n : ℕ} (hn : 1 ≤ n)
    (F : Factorization n) (a b : Fin n) :
    (pointedParentGraph (realizationTree F)).Adj (vertexEquiv hn F a) (vertexEquiv hn F b) ↔
      (factorizationGraph F).Adj a b := by
  have hpa : Present (realizationTree F) (addrOf hn F a) := present_addrOf hn F a
  have hpb : Present (realizationTree F) (addrOf hn F b) := present_addrOf hn F b
  change (pointedParentGraph (realizationTree F)).Adj ⟨addrOf hn F a, hpa⟩
    ⟨addrOf hn F b, hpb⟩ ↔ (factorizationGraph F).Adj a b
  rw [pointedParentGraph_adj_iff (T := realizationTree F) hpa hpb]
  constructor
  · rintro ⟨hne_addr, hta⟩
    have hne : a ≠ b := by
      intro hab
      apply hne_addr
      subst hab
      rfl
    rcases hta with ⟨_, _, hdisj⟩
    rcases hdisj with ⟨_, hd⟩ | ⟨_, hd⟩
    · exact (adj_of_dropLast_addrOf_eq hn F hne hd).symm
    · exact adj_of_dropLast_addrOf_eq hn F hne.symm hd
  · intro hadj
    have hne : addrOf hn F a ≠ addrOf hn F b := by
      intro h
      exact hadj.ne (addrOf_injective hn F h)
    refine ⟨hne, ?_⟩
    by_cases ha_mem : a ∈ (uniquePath hn F b).support
    · have hb_ne : b ≠ rootPoint hn := by
        intro hroot
        have ha_root : a = rootPoint hn := by
          have h1 := ha_mem
          rw [hroot, uniquePath_root hn F] at h1
          simpa using h1
        exact hadj.ne (ha_root.trans hroot.symm)
      have hpen : a = (uniquePath hn F b).penultimate :=
        (transpositionGraph_isTree hn F).isAcyclic.eq_penultimate_of_adj_end
          (uniquePath_isPath hn F b) hadj.symm ha_mem
      exact treeAdjacent_addrOf_of_penultimate hn F hb_ne hpen
    · have hb_mem : b ∈ (uniquePath hn F a).support := by
        by_contra hb_not
        have hpath : ((uniquePath hn F a).concat hadj).IsPath :=
          (uniquePath_isPath hn F a).concat hb_not hadj
        have hqeq : (uniquePath hn F a).concat hadj = uniquePath hn F b :=
          eq_uniquePath hn F _ hpath
        have ha_supp : a ∈ ((uniquePath hn F a).concat hadj).support := by
          rw [SimpleGraph.Walk.support_concat]
          exact List.mem_append.mpr
            (Or.inl (SimpleGraph.Walk.end_mem_support (uniquePath hn F a)))
        rw [hqeq] at ha_supp
        exact ha_mem ha_supp
      have ha_ne : a ≠ rootPoint hn := by
        intro hroot
        have hb_root : b = rootPoint hn := by
          have h1 := hb_mem
          rw [hroot, uniquePath_root hn F] at h1
          simpa using h1
        exact hadj.ne (hroot.trans hb_root.symm)
      have hpen : b = (uniquePath hn F a).penultimate :=
        (transpositionGraph_isTree hn F).isAcyclic.eq_penultimate_of_adj_end
          (uniquePath_isPath hn F a) hadj hb_mem
      exact TreeAdjacent.symm_aux (treeAdjacent_addrOf_of_penultimate hn F ha_ne hpen)


lemma card_present_finite {T : Tree} (hfin : {u : Address | Present T u}.Finite) :
    @Fintype.card {u : Address // Present T u} hfin.fintype = vertexCount T := by
  unfold vertexCount
  rw [Set.ncard_eq_toFinset_card _ hfin]
  exact (@Set.toFinset_card Address {u : Address | Present T u} hfin.fintype).symm

noncomputable def markIndex {n : ℕ} {x : EdgeMarkedTree ℝ}
    (hbij : Set.BijOn x.2 {u | u ≠ [] ∧ Present x.1 u}
      {r : ℝ | ∃ j : ℕ, 1 ≤ j ∧ j ≤ n - 1 ∧ r = j})
    (u : Address) (hu : Present x.1 u) (hune : u ≠ []) : ℕ :=
  Classical.choose (show ∃ j : ℕ, 1 ≤ j ∧ j ≤ n - 1 ∧ x.2 u = (j : ℝ) from
    hbij.1 (x := u) ⟨hune, hu⟩)

lemma markIndex_spec {n : ℕ} {x : EdgeMarkedTree ℝ}
    (hbij : Set.BijOn x.2 {u | u ≠ [] ∧ Present x.1 u}
      {r : ℝ | ∃ j : ℕ, 1 ≤ j ∧ j ≤ n - 1 ∧ r = j})
    (u : Address) (hu : Present x.1 u) (hune : u ≠ []) :
    1 ≤ markIndex hbij u hu hune ∧ markIndex hbij u hu hune ≤ n - 1 ∧
      x.2 u = (markIndex hbij u hu hune : ℝ) :=
  Classical.choose_spec (show ∃ j : ℕ, 1 ≤ j ∧ j ≤ n - 1 ∧ x.2 u = (j : ℝ) from
    hbij.1 (x := u) ⟨hune, hu⟩)

noncomputable def vertexLabel {n : ℕ} (hn : 1 ≤ n) {x : EdgeMarkedTree ℝ}
    (hbij : Set.BijOn x.2 {u | u ≠ [] ∧ Present x.1 u}
      {r : ℝ | ∃ j : ℕ, 1 ≤ j ∧ j ≤ n - 1 ∧ r = j})
    (u : {u : Address // Present x.1 u}) : Fin n :=
  if h : u.1 = [] then rootPoint hn
  else ⟨markIndex hbij u.1 u.2 h, by
    have := (markIndex_spec hbij u.1 u.2 h).2.1
    omega⟩

lemma vertexLabel_of_nil {n : ℕ} (hn : 1 ≤ n) {x : EdgeMarkedTree ℝ}
    (hbij : Set.BijOn x.2 {u | u ≠ [] ∧ Present x.1 u}
      {r : ℝ | ∃ j : ℕ, 1 ≤ j ∧ j ≤ n - 1 ∧ r = j})
    (u : {u : Address // Present x.1 u}) (h : u.1 = []) :
    vertexLabel hn hbij u = rootPoint hn := by
  simp [vertexLabel, h]

lemma vertexLabel_of_ne_nil {n : ℕ} (hn : 1 ≤ n) {x : EdgeMarkedTree ℝ}
    (hbij : Set.BijOn x.2 {u | u ≠ [] ∧ Present x.1 u}
      {r : ℝ | ∃ j : ℕ, 1 ≤ j ∧ j ≤ n - 1 ∧ r = j})
    (u : {u : Address // Present x.1 u}) (h : u.1 ≠ []) :
    (vertexLabel hn hbij u).val = markIndex hbij u.1 u.2 h := by
  simp [vertexLabel, h]

lemma vertexLabel_injective {n : ℕ} (hn : 1 ≤ n) {x : EdgeMarkedTree ℝ}
    (hbij : Set.BijOn x.2 {u | u ≠ [] ∧ Present x.1 u}
      {r : ℝ | ∃ j : ℕ, 1 ≤ j ∧ j ≤ n - 1 ∧ r = j}) :
    Function.Injective (vertexLabel hn hbij) := by
  intro u v h
  by_cases hu : u.1 = []
  · by_cases hv : v.1 = []
    · exact Subtype.ext (hu.trans hv.symm)
    · have h1 : (0 : ℕ) = markIndex hbij v.1 v.2 hv := by
        simpa [vertexLabel, hu, hv, rootPoint] using congrArg Fin.val h
      have := (markIndex_spec hbij v.1 v.2 hv).1
      omega
  · by_cases hv : v.1 = []
    · have h1 : markIndex hbij u.1 u.2 hu = 0 := by
        simpa [vertexLabel, hu, hv, rootPoint] using congrArg Fin.val h
      have := (markIndex_spec hbij u.1 u.2 hu).1
      omega
    · have hm : markIndex hbij u.1 u.2 hu = markIndex hbij v.1 v.2 hv := by
        have h1 := congrArg Fin.val h
        simpa [vertexLabel, hu, hv] using h1
      have hx : x.2 u.1 = x.2 v.1 := by
        rw [(markIndex_spec hbij u.1 u.2 hu).2.2,
          (markIndex_spec hbij v.1 v.2 hv).2.2, hm]
      exact Subtype.ext (hbij.2.1 ⟨hu, u.2⟩ ⟨hv, v.2⟩ hx)

noncomputable def labelEquiv {n : ℕ} (hn : 1 ≤ n) {x : EdgeMarkedTree ℝ}
    (hxfin : FiniteVertices x.1) (hxcount : vertexCount x.1 = n)
    (hbij : Set.BijOn x.2 {u | u ≠ [] ∧ Present x.1 u}
      {r : ℝ | ∃ j : ℕ, 1 ≤ j ∧ j ≤ n - 1 ∧ r = j}) :
    {u : Address // Present x.1 u} ≃ Fin n := by
  have hfin : {u : Address | Present x.1 u}.Finite := by simpa [FiniteVertices] using hxfin
  have hinj := vertexLabel_injective hn hbij
  have hbijfun : @Function.Bijective _ _ (vertexLabel hn hbij) := by
    rw [@Fintype.bijective_iff_injective_and_card _ _ hfin.fintype _ (vertexLabel hn hbij)]
    refine ⟨hinj, ?_⟩
    change @Fintype.card {u : Address // Present x.1 u} hfin.fintype = Fintype.card (Fin n)
    rw [card_present_finite hfin, hxcount, Fintype.card_fin]
  exact Equiv.ofBijective (vertexLabel hn hbij) hbijfun

lemma labelEquiv_root {n : ℕ} (hn : 1 ≤ n) {x : EdgeMarkedTree ℝ}
    (hxfin : FiniteVertices x.1) (hxcount : vertexCount x.1 = n)
    (hbij : Set.BijOn x.2 {u | u ≠ [] ∧ Present x.1 u}
      {r : ℝ | ∃ j : ℕ, 1 ≤ j ∧ j ≤ n - 1 ∧ r = j}) :
    labelEquiv hn hxfin hxcount hbij ⟨[], present_nil x.1⟩ = rootPoint hn := by
  unfold labelEquiv
  exact vertexLabel_of_nil hn hbij ⟨[], present_nil x.1⟩ rfl


lemma present_dropLast {T : Tree} {u : Address} (hu : Present T u) (hne : u ≠ []) :
    Present T u.dropLast := by
  have h := List.dropLast_append_getLast hne
  rw [← h] at hu
  exact (present_append_singleton T u.dropLast (u.getLast hne)).mp hu |>.1

lemma fintype_card_set {α : Type*} (s : Set α) (hs : s.Finite) :
    @Fintype.card {x : α // x ∈ s} hs.fintype = s.ncard := by
  rw [Set.ncard_eq_toFinset_card _ hs]
  exact (@Set.toFinset_card α s hs.fintype).symm

noncomputable def parentEdge {T : Tree} (u : {u : Address // Present T u ∧ u ≠ []}) :
    (pointedParentGraph T).edgeSet :=
  let u0 : {x : Address // Present T x} := ⟨u.1, u.2.1⟩
  let u1 : {x : Address // Present T x} := ⟨u.1.dropLast, present_dropLast u.2.1 u.2.2⟩
  ⟨s(u1, u0), by
    rw [SimpleGraph.mem_edgeSet]
    have hne : u1 ≠ u0 := by
      intro h
      have hval := congrArg Subtype.val h
      have hlen := congrArg List.length hval
      rw [List.length_dropLast] at hlen
      dsimp [u0] at hlen
      have hpos : 0 < u.1.length := List.length_pos_iff.mpr u.2.2
      omega
    unfold pointedParentGraph
    rw [SimpleGraph.fromRel_adj]
    refine ⟨hne, Or.inl ?_⟩
    unfold PointedParentAdjacent TreeAdjacent
    exact ⟨present_dropLast u.2.1 u.2.2, u.2.1, Or.inr ⟨u.2.2, rfl⟩⟩⟩

lemma parentEdge_injective {T : Tree} : Function.Injective (@parentEdge T) := by
  intro u v h
  have hval : s((⟨u.1.dropLast, present_dropLast u.2.1 u.2.2⟩ : {x : Address // Present T x}),
      (⟨u.1, u.2.1⟩ : {x : Address // Present T x})) =
    s((⟨v.1.dropLast, present_dropLast v.2.1 v.2.2⟩ : {x : Address // Present T x}),
      (⟨v.1, v.2.1⟩ : {x : Address // Present T x})) := congrArg Subtype.val h
  have hsub := Sym2.eq_iff.mp hval
  rcases hsub with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Subtype.ext (congrArg (fun x : {x : Address // Present T x} => x.1) h2)
  · exfalso
    have hu := congrArg Subtype.val h1
    have hv := congrArg Subtype.val h2
    have hlen1 := congrArg List.length hu
    have hlen2 := congrArg List.length hv
    simp only [List.length_dropLast] at hlen1 hlen2
    have hupos : 0 < u.1.length := List.length_pos_iff.mpr u.2.2
    have hvpos : 0 < v.1.length := List.length_pos_iff.mpr v.2.2
    omega

lemma parentEdge_surjective {T : Tree} :
    Function.Surjective (@parentEdge T) := by
  intro e
  obtain ⟨e, he⟩ := e
  induction e using Sym2.ind with
  | _ a b =>
    have hadj : (pointedParentGraph T).Adj a b :=
      (SimpleGraph.mem_edgeSet (pointedParentGraph T)).mp he
    unfold pointedParentGraph at hadj
    rw [SimpleGraph.fromRel_adj] at hadj
    rcases hadj.2 with h | h
    · unfold PointedParentAdjacent TreeAdjacent at h
      rcases h with ⟨_, _, hdisj⟩
      rcases hdisj with ⟨hne_a, hd⟩ | ⟨hne_b, hd⟩
      · refine ⟨⟨a.1, a.2, hne_a⟩, ?_⟩
        apply Subtype.ext
        change s((⟨a.1.dropLast, present_dropLast a.2 hne_a⟩ :
          {x // Present T x}), a) = s(a, b)
        have hu1 : (⟨a.1.dropLast, present_dropLast a.2 hne_a⟩ :
            {x // Present T x}) = b := Subtype.ext hd
        rw [hu1]
        exact Sym2.eq_swap
      · refine ⟨⟨b.1, b.2, hne_b⟩, ?_⟩
        apply Subtype.ext
        change s((⟨b.1.dropLast, present_dropLast b.2 hne_b⟩ :
          {x // Present T x}), b) = s(a, b)
        have hu1 : (⟨b.1.dropLast, present_dropLast b.2 hne_b⟩ :
            {x // Present T x}) = a := Subtype.ext hd
        rw [hu1]
    · unfold PointedParentAdjacent TreeAdjacent at h
      rcases h with ⟨_, _, hdisj⟩
      rcases hdisj with ⟨hne_b, hd⟩ | ⟨hne_a, hd⟩
      · refine ⟨⟨b.1, b.2, hne_b⟩, ?_⟩
        apply Subtype.ext
        change s((⟨b.1.dropLast, present_dropLast b.2 hne_b⟩ :
          {x // Present T x}), b) = s(a, b)
        have hu1 : (⟨b.1.dropLast, present_dropLast b.2 hne_b⟩ :
            {x // Present T x}) = a := Subtype.ext hd
        rw [hu1]
      · refine ⟨⟨a.1, a.2, hne_a⟩, ?_⟩
        apply Subtype.ext
        change s((⟨a.1.dropLast, present_dropLast a.2 hne_a⟩ :
          {x // Present T x}), a) = s(a, b)
        have hu1 : (⟨a.1.dropLast, present_dropLast a.2 hne_a⟩ :
            {x // Present T x}) = b := Subtype.ext hd
        rw [hu1]
        exact Sym2.eq_swap


set_option linter.style.haveILetI false in
lemma pointedParentGraph_isTree {T : Tree} (hfin : {u : Address | Present T u}.Finite) :
    (pointedParentGraph T).IsTree := by
  classical
  letI : Fintype {u : Address // Present T u} := hfin.fintype
  have hfinD : {u : Address | Present T u ∧ u ≠ []}.Finite :=
    hfin.subset (fun u hu => hu.1)
  letI : Fintype {u : Address // Present T u ∧ u ≠ []} := hfinD.fintype
  letI : Fintype ↑(pointedParentGraph T).edgeSet := Fintype.ofFinite _
  have hbij : Function.Bijective (@parentEdge T) :=
    ⟨parentEdge_injective, parentEdge_surjective⟩
  have hcardD : Fintype.card {u : Address // Present T u ∧ u ≠ []} =
      Fintype.card ↑(pointedParentGraph T).edgeSet :=
    Fintype.card_congr (Equiv.ofBijective (@parentEdge T) hbij)
  have hD_ncard : {u : Address | Present T u ∧ u ≠ []}.ncard = vertexCount T - 1 := by
    have hset : {u : Address | Present T u ∧ u ≠ []} =
        {u : Address | Present T u} \ {[]} := by
      ext u
      simp [and_comm]
    rw [hset, Set.ncard_sdiff_singleton_of_mem (present_nil T)]
    rfl
  have hD_card : @Fintype.card {u : Address // Present T u ∧ u ≠ []} hfinD.fintype =
      {u : Address | Present T u ∧ u ≠ []}.ncard := by
    simpa only [Set.mem_ofPred_eq] using
      fintype_card_set {u : Address | Present T u ∧ u ≠ []} hfinD
  have hcardD' : Fintype.card {u : Address // Present T u ∧ u ≠ []} = vertexCount T - 1 := by
    rw [hD_card, hD_ncard]
  have hcardV : Fintype.card {u : Address // Present T u} = vertexCount T :=
    card_present_finite hfin
  have hcardEdge : Fintype.card ↑(pointedParentGraph T).edgeSet = vertexCount T - 1 := by
    rw [← hcardD, hcardD']
  have hvpos : 0 < vertexCount T :=
    (Set.ncard_pos hfin).mpr ⟨[], present_nil T⟩
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨pointedParentGraph_connected T, ?_⟩
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hcardEdge, hcardV]
  omega


noncomputable def markVertex {n : ℕ} (hn : 1 ≤ n) {x : EdgeMarkedTree ℝ}
    (hxfin : FiniteVertices x.1) (hxcount : vertexCount x.1 = n)
    (hbij : Set.BijOn x.2 {u | u ≠ [] ∧ Present x.1 u}
      {r : ℝ | ∃ j : ℕ, 1 ≤ j ∧ j ≤ n - 1 ∧ r = j}) (i : Fin (n - 1)) :
    {u : Address // Present x.1 u} :=
  (labelEquiv hn hxfin hxcount hbij).symm ⟨i.val + 1, by have := i.isLt; omega⟩

lemma markVertex_label {n : ℕ} (hn : 1 ≤ n) {x : EdgeMarkedTree ℝ}
    (hxfin : FiniteVertices x.1) (hxcount : vertexCount x.1 = n)
    (hbij : Set.BijOn x.2 {u | u ≠ [] ∧ Present x.1 u}
      {r : ℝ | ∃ j : ℕ, 1 ≤ j ∧ j ≤ n - 1 ∧ r = j}) (i : Fin (n - 1)) :
    labelEquiv hn hxfin hxcount hbij (markVertex hn hxfin hxcount hbij i) =
      ⟨i.val + 1, by have := i.isLt; omega⟩ := by
  unfold markVertex
  exact (labelEquiv hn hxfin hxcount hbij).apply_symm_apply _

lemma markVertex_ne_nil {n : ℕ} (hn : 1 ≤ n) {x : EdgeMarkedTree ℝ}
    (hxfin : FiniteVertices x.1) (hxcount : vertexCount x.1 = n)
    (hbij : Set.BijOn x.2 {u | u ≠ [] ∧ Present x.1 u}
      {r : ℝ | ∃ j : ℕ, 1 ≤ j ∧ j ≤ n - 1 ∧ r = j}) (i : Fin (n - 1)) :
    (markVertex hn hxfin hxcount hbij i).1 ≠ [] := by
  intro hnil
  have hu : markVertex hn hxfin hxcount hbij i = ⟨[], present_nil x.1⟩ := Subtype.ext hnil
  have h1 := congrArg Fin.val (markVertex_label hn hxfin hxcount hbij i)
  rw [hu, labelEquiv_root hn hxfin hxcount hbij] at h1
  simp [rootPoint] at h1

lemma markVertex_mark {n : ℕ} (hn : 1 ≤ n) {x : EdgeMarkedTree ℝ}
    (hxfin : FiniteVertices x.1) (hxcount : vertexCount x.1 = n)
    (hbij : Set.BijOn x.2 {u | u ≠ [] ∧ Present x.1 u}
      {r : ℝ | ∃ j : ℕ, 1 ≤ j ∧ j ≤ n - 1 ∧ r = j}) (i : Fin (n - 1)) :
    x.2 (markVertex hn hxfin hxcount hbij i).1 = ((i.val + 1 : ℕ) : ℝ) := by
  have h1 : (labelEquiv hn hxfin hxcount hbij
      (markVertex hn hxfin hxcount hbij i)).val =
      markIndex hbij (markVertex hn hxfin hxcount hbij i).1
        (markVertex hn hxfin hxcount hbij i).2
        (markVertex_ne_nil hn hxfin hxcount hbij i) := by
    unfold labelEquiv
    exact vertexLabel_of_ne_nil hn hbij _ (markVertex_ne_nil hn hxfin hxcount hbij i)
  rw [markVertex_label hn hxfin hxcount hbij i] at h1
  have hs := (markIndex_spec hbij (markVertex hn hxfin hxcount hbij i).1
    (markVertex hn hxfin hxcount hbij i).2
    (markVertex_ne_nil hn hxfin hxcount hbij i)).2.2
  rw [← h1] at hs
  exact hs

noncomputable def parentVertex {n : ℕ} (hn : 1 ≤ n) {x : EdgeMarkedTree ℝ}
    (hxfin : FiniteVertices x.1) (hxcount : vertexCount x.1 = n)
    (hbij : Set.BijOn x.2 {u | u ≠ [] ∧ Present x.1 u}
      {r : ℝ | ∃ j : ℕ, 1 ≤ j ∧ j ≤ n - 1 ∧ r = j}) (i : Fin (n - 1)) :
    {u : Address // Present x.1 u} :=
  ⟨(markVertex hn hxfin hxcount hbij i).1.dropLast,
    present_dropLast (markVertex hn hxfin hxcount hbij i).2
      (markVertex_ne_nil hn hxfin hxcount hbij i)⟩

lemma parentVertex_ne_markVertex {n : ℕ} (hn : 1 ≤ n) {x : EdgeMarkedTree ℝ}
    (hxfin : FiniteVertices x.1) (hxcount : vertexCount x.1 = n)
    (hbij : Set.BijOn x.2 {u | u ≠ [] ∧ Present x.1 u}
      {r : ℝ | ∃ j : ℕ, 1 ≤ j ∧ j ≤ n - 1 ∧ r = j}) (i : Fin (n - 1)) :
    parentVertex hn hxfin hxcount hbij i ≠ markVertex hn hxfin hxcount hbij i := by
  intro h
  have hval := congrArg (fun u : {u : Address // Present x.1 u} => u.1) h
  have hlen := congrArg List.length hval
  change (markVertex hn hxfin hxcount hbij i).1.dropLast.length =
    (markVertex hn hxfin hxcount hbij i).1.length at hlen
  rw [List.length_dropLast] at hlen
  have hpos : 0 < (markVertex hn hxfin hxcount hbij i).1.length :=
    List.length_pos_iff.mpr (markVertex_ne_nil hn hxfin hxcount hbij i)
  omega

noncomputable def edgeSwap {n : ℕ} (hn : 1 ≤ n) {x : EdgeMarkedTree ℝ}
    (hxfin : FiniteVertices x.1) (hxcount : vertexCount x.1 = n)
    (hbij : Set.BijOn x.2 {u | u ≠ [] ∧ Present x.1 u}
      {r : ℝ | ∃ j : ℕ, 1 ≤ j ∧ j ≤ n - 1 ∧ r = j}) (i : Fin (n - 1)) :
    Equiv.Perm (Fin n) :=
  Equiv.swap (labelEquiv hn hxfin hxcount hbij (parentVertex hn hxfin hxcount hbij i))
    (labelEquiv hn hxfin hxcount hbij (markVertex hn hxfin hxcount hbij i))

noncomputable def wordList {n : ℕ} (hn : 1 ≤ n) {x : EdgeMarkedTree ℝ}
    (hxfin : FiniteVertices x.1) (hxcount : vertexCount x.1 = n)
    (hbij : Set.BijOn x.2 {u | u ≠ [] ∧ Present x.1 u}
      {r : ℝ | ∃ j : ℕ, 1 ≤ j ∧ j ≤ n - 1 ∧ r = j}) : List (Equiv.Perm (Fin n)) :=
  List.ofFn (fun i : Fin (n - 1) => edgeSwap hn hxfin hxcount hbij i)

lemma wordList_length {n : ℕ} (hn : 1 ≤ n) {x : EdgeMarkedTree ℝ}
    (hxfin : FiniteVertices x.1) (hxcount : vertexCount x.1 = n)
    (hbij : Set.BijOn x.2 {u | u ≠ [] ∧ Present x.1 u}
      {r : ℝ | ∃ j : ℕ, 1 ≤ j ∧ j ≤ n - 1 ∧ r = j}) :
    (wordList hn hxfin hxcount hbij).length = n - 1 := by
  simp [wordList]

lemma edgeSwap_isSwap {n : ℕ} (hn : 1 ≤ n) {x : EdgeMarkedTree ℝ}
    (hxfin : FiniteVertices x.1) (hxcount : vertexCount x.1 = n)
    (hbij : Set.BijOn x.2 {u | u ≠ [] ∧ Present x.1 u}
      {r : ℝ | ∃ j : ℕ, 1 ≤ j ∧ j ≤ n - 1 ∧ r = j}) (i : Fin (n - 1)) :
    (edgeSwap hn hxfin hxcount hbij i).IsSwap := by
  refine ⟨_, _, ?_, rfl⟩
  intro h
  exact parentVertex_ne_markVertex hn hxfin hxcount hbij i
    ((labelEquiv hn hxfin hxcount hbij).injective h)

lemma parent_child_treeAdjacent {n : ℕ} (hn : 1 ≤ n) {x : EdgeMarkedTree ℝ}
    (hxfin : FiniteVertices x.1) (hxcount : vertexCount x.1 = n)
    (hbij : Set.BijOn x.2 {u | u ≠ [] ∧ Present x.1 u}
      {r : ℝ | ∃ j : ℕ, 1 ≤ j ∧ j ≤ n - 1 ∧ r = j}) (i : Fin (n - 1)) :
    TreeAdjacent x.1 (parentVertex hn hxfin hxcount hbij i).1
      (markVertex hn hxfin hxcount hbij i).1 := by
  refine ⟨(parentVertex hn hxfin hxcount hbij i).2,
    (markVertex hn hxfin hxcount hbij i).2, Or.inr ⟨?_, rfl⟩⟩
  exact markVertex_ne_nil hn hxfin hxcount hbij i

lemma swap_mem_wordList_iff {n : ℕ} (hn : 1 ≤ n) {x : EdgeMarkedTree ℝ}
    (hxfin : FiniteVertices x.1) (hxcount : vertexCount x.1 = n)
    (hbij : Set.BijOn x.2 {u | u ≠ [] ∧ Present x.1 u}
      {r : ℝ | ∃ j : ℕ, 1 ≤ j ∧ j ≤ n - 1 ∧ r = j}) (a b : Fin n) :
    Equiv.swap a b ∈ wordList hn hxfin hxcount hbij ↔
      TreeAdjacent x.1 ((labelEquiv hn hxfin hxcount hbij).symm a).1
        ((labelEquiv hn hxfin hxcount hbij).symm b).1 := by
  let e := labelEquiv hn hxfin hxcount hbij
  constructor
  · intro hmem
    simp only [wordList, List.mem_ofFn] at hmem
    obtain ⟨i, hi⟩ := hmem
    have hA_ne_B : e (parentVertex hn hxfin hxcount hbij i) ≠
        e (markVertex hn hxfin hxcount hbij i) := by
      intro heq
      exact parentVertex_ne_markVertex hn hxfin hxcount hbij i (e.injective heq)
    have hpair := eq_pair_of_swap_eq hA_ne_B hi
    rcases hpair with ⟨hA, hB⟩ | ⟨hA, hB⟩
    · have hsa : e.symm a = parentVertex hn hxfin hxcount hbij i := by
        rw [← hA]; exact e.symm_apply_apply _
      have hsb : e.symm b = markVertex hn hxfin hxcount hbij i := by
        rw [← hB]; exact e.symm_apply_apply _
      rw [hsa, hsb]
      exact parent_child_treeAdjacent hn hxfin hxcount hbij i
    · have hsa : e.symm a = markVertex hn hxfin hxcount hbij i := by
        rw [← hB]; exact e.symm_apply_apply _
      have hsb : e.symm b = parentVertex hn hxfin hxcount hbij i := by
        rw [← hA]; exact e.symm_apply_apply _
      rw [hsa, hsb]
      exact TreeAdjacent.symm_aux (parent_child_treeAdjacent hn hxfin hxcount hbij i)
  · intro hta
    set u : {u : Address // Present x.1 u} := e.symm a with hu_def
    set v : {u : Address // Present x.1 u} := e.symm b with hv_def
    change TreeAdjacent x.1 u.1 v.1 at hta
    unfold TreeAdjacent at hta
    rcases hta with ⟨hu, hv, hdisj⟩
    have hue : e u = a := by rw [hu_def]; exact e.apply_symm_apply a
    have hve : e v = b := by rw [hv_def]; exact e.apply_symm_apply b
    have key : ∀ (u v : {u : Address // Present x.1 u}), v.1 ≠ [] → u.1 = v.1.dropLast →
        ∃ i : Fin (n - 1), edgeSwap hn hxfin hxcount hbij i = Equiv.swap (e u) (e v) := by
      intro u v hvne hd
      have hk_ne : (e v).val ≠ 0 := by
        intro h0
        have hroot_eq : e v = rootPoint hn := by
          apply Fin.ext
          simp [rootPoint, h0]
        have hvroot : v = ⟨[], present_nil x.1⟩ := by
          apply e.injective
          rw [hroot_eq, labelEquiv_root hn hxfin hxcount hbij]
        exact hvne (congrArg Subtype.val hvroot)
      have hkpos : 1 ≤ (e v).val := Nat.one_le_iff_ne_zero.mpr hk_ne
      have hklt : (e v).val < n := (e v).isLt
      let i : Fin (n - 1) := ⟨(e v).val - 1, by omega⟩
      have hi1 : i.val + 1 = (e v).val := by dsimp [i]; omega
      have hmark : markVertex hn hxfin hxcount hbij i = v := by
        apply e.injective
        rw [markVertex_label hn hxfin hxcount hbij i]
        apply Fin.ext
        exact hi1
      have hparent : parentVertex hn hxfin hxcount hbij i = u := by
        apply Subtype.ext
        change (markVertex hn hxfin hxcount hbij i).1.dropLast = u.1
        have hmark_val : (markVertex hn hxfin hxcount hbij i).1 = v.1 :=
          congrArg Subtype.val hmark
        rw [hmark_val]
        exact hd.symm
      refine ⟨i, ?_⟩
      unfold edgeSwap
      rw [hparent, hmark]
    rcases hdisj with ⟨hne_u, hd⟩ | ⟨hne_v, hd⟩
    · obtain ⟨i, hi⟩ := key v u hne_u hd.symm
      rw [hue, hve] at hi
      have hi' : edgeSwap hn hxfin hxcount hbij i = Equiv.swap a b := by
        rw [hi, Equiv.swap_comm]
      simp only [wordList, List.mem_ofFn]
      exact ⟨i, hi'⟩
    · obtain ⟨i, hi⟩ := key u v hne_v hd.symm
      rw [hue, hve] at hi
      simp only [wordList, List.mem_ofFn]
      exact ⟨i, hi⟩

lemma transpositionGraph_wordList_eq {n : ℕ} (hn : 1 ≤ n) {x : EdgeMarkedTree ℝ}
    (hxfin : FiniteVertices x.1) (hxcount : vertexCount x.1 = n)
    (hbij : Set.BijOn x.2 {u | u ≠ [] ∧ Present x.1 u}
      {r : ℝ | ∃ j : ℕ, 1 ≤ j ∧ j ≤ n - 1 ∧ r = j}) :
    BGW.Combinatorics.transpositionGraph (wordList hn hxfin hxcount hbij) =
      SimpleGraph.comap (labelEquiv hn hxfin hxcount hbij).symm (pointedParentGraph x.1) := by
  ext a b
  rw [BGW.Combinatorics.adj_transpositionGraph_iff]
  rw [SimpleGraph.comap_adj]
  have ha : Present x.1 ((labelEquiv hn hxfin hxcount hbij).symm a).1 :=
    ((labelEquiv hn hxfin hxcount hbij).symm a).2
  have hb : Present x.1 ((labelEquiv hn hxfin hxcount hbij).symm b).1 :=
    ((labelEquiv hn hxfin hxcount hbij).symm b).2
  rw [pointedParentGraph_adj_iff (T := x.1) ha hb]
  constructor
  · rintro ⟨hne, hmem⟩
    refine ⟨fun h => hne ((labelEquiv hn hxfin hxcount hbij).symm.injective (Subtype.ext h)),
      (swap_mem_wordList_iff hn hxfin hxcount hbij a b).mp hmem⟩
  · rintro ⟨hne, hta⟩
    refine ⟨fun h => hne (by rw [h]),
      (swap_mem_wordList_iff hn hxfin hxcount hbij a b).mpr hta⟩


lemma wordList_graph_isTree {n : ℕ} (hn : 1 ≤ n) {x : EdgeMarkedTree ℝ}
    (hxfin : FiniteVertices x.1) (hxcount : vertexCount x.1 = n)
    (hbij : Set.BijOn x.2 {u | u ≠ [] ∧ Present x.1 u}
      {r : ℝ | ∃ j : ℕ, 1 ≤ j ∧ j ≤ n - 1 ∧ r = j}) :
    (BGW.Combinatorics.transpositionGraph (wordList hn hxfin hxcount hbij)).IsTree := by
  have hfin : {u : Address | Present x.1 u}.Finite := by simpa [FiniteVertices] using hxfin
  have htreeX : (pointedParentGraph x.1).IsTree := pointedParentGraph_isTree hfin
  rw [transpositionGraph_wordList_eq hn hxfin hxcount hbij]
  exact (SimpleGraph.Iso.isTree_iff
    (SimpleGraph.Iso.comap (labelEquiv hn hxfin hxcount hbij).symm
      (pointedParentGraph x.1))).mpr htreeX

lemma transpositionGraph_map_conj {n : ℕ} (l : List (Equiv.Perm (Fin n)))
    (π : Equiv.Perm (Fin n)) :
    BGW.Combinatorics.transpositionGraph (l.map (fun τ => π * τ * π⁻¹)) =
      SimpleGraph.comap (π⁻¹ : Equiv.Perm (Fin n))
        (BGW.Combinatorics.transpositionGraph l) := by
  ext a b
  rw [BGW.Combinatorics.adj_transpositionGraph_iff, SimpleGraph.comap_adj,
    BGW.Combinatorics.adj_transpositionGraph_iff]
  constructor
  · rintro ⟨hne, hmem⟩
    rw [List.mem_map] at hmem
    obtain ⟨τ, hτ, hτeq⟩ := hmem
    have hconj := congrArg (fun σ : Equiv.Perm (Fin n) => π⁻¹ * σ * π) hτeq
    have hL : π⁻¹ * (π * τ * π⁻¹) * π = τ := by group
    have hR : π⁻¹ * Equiv.swap a b * π = Equiv.swap (π⁻¹ a) (π⁻¹ b) := by
      simpa using swap_conj (π⁻¹) a b
    rw [hL, hR] at hconj
    refine ⟨fun h => hne (π⁻¹.injective h), ?_⟩
    rw [← hconj]
    exact hτ
  · rintro ⟨hne, hmem⟩
    refine ⟨fun h => hne (by rw [h]), ?_⟩
    rw [List.mem_map]
    refine ⟨Equiv.swap (π⁻¹ a) (π⁻¹ b), hmem, ?_⟩
    simpa using swap_conj π (π⁻¹ a) (π⁻¹ b)


lemma isSwap_conj {n : ℕ} (π : Equiv.Perm (Fin n)) {τ : Equiv.Perm (Fin n)}
    (h : τ.IsSwap) : (π * τ * π⁻¹).IsSwap := by
  obtain ⟨a, b, hab, hτ⟩ := h
  refine ⟨π a, π b, fun h => hab (π.injective h), ?_⟩
  rw [hτ, swap_conj]

noncomputable def orderedTree {n : ℕ} (hn : 1 ≤ n) {x : EdgeMarkedTree ℝ}
    (hxfin : FiniteVertices x.1) (hxcount : vertexCount x.1 = n)
    (hbij : Set.BijOn x.2 {u | u ≠ [] ∧ Present x.1 u}
      {r : ℝ | ∃ j : ℕ, 1 ≤ j ∧ j ≤ n - 1 ∧ r = j}) :
    OrderedTranspositionTree n :=
  ⟨⟨wordList hn hxfin hxcount hbij, by rw [wordList_length hn hxfin hxcount hbij]⟩,
    by
      intro τ hτ
      simp only [wordList, List.mem_ofFn] at hτ
      obtain ⟨i, rfl⟩ := hτ
      exact edgeSwap_isSwap hn hxfin hxcount hbij i,
    wordList_graph_isTree hn hxfin hxcount hbij⟩

lemma exists_sigma_factorization_of_orderedTree {n : ℕ} (hn2 : 2 ≤ n)
    (t : OrderedTranspositionTree n) :
    ∃ (σ : Equiv.Perm (Fin n)) (F0 : MinimalFactorization σ),
      σ.cycleType = {n} ∧ F0.1.1 = t.1.1 := by
  let e := Classical.choice
    (nonempty_sigmaMinimalFactorizationEquiv_orderedTranspositionTree (k := n) hn2)
  obtain ⟨f0, hf0⟩ := e.1.surjective t
  rcases f0 with ⟨⟨σ, hσ⟩, F0⟩
  have hword : t.1.1 = F0.1.1 := by
    have h := e.2 ⟨⟨σ, hσ⟩, F0⟩
    rw [hf0] at h
    exact h
  exact ⟨σ, F0, hσ, hword.symm⟩

lemma exists_conj_finRotate_fixing_root {n : ℕ} (hn : 1 ≤ n) (hn2 : 2 ≤ n)
    (σ : Equiv.Perm (Fin n)) (hσ : σ.cycleType = {n}) :
    ∃ π : Equiv.Perm (Fin n), π (rootPoint hn) = rootPoint hn ∧
      π * σ * π⁻¹ = finRotate n := by
  classical
  have hσcycle : σ.IsCycle := by
    apply Equiv.Perm.card_cycleType_eq_one.mp
    rw [hσ]
    simp
  have hc : (finRotate n).IsCycle := isCycle_finRotate_of_le hn2
  have hsuppσ : σ.support.card = n := by
    have h := hσcycle.cycleType
    rw [hσ] at h
    exact (Multiset.singleton_inj.mp h).symm
  have hsuppc : (finRotate n).support.card = n := by
    rw [support_finRotate_of_le hn2, Finset.card_univ, Fintype.card_fin]
  have hconj : IsConj σ (finRotate n) :=
    hσcycle.isConj hc (hsuppσ.trans hsuppc.symm)
  obtain ⟨c, hc_eq⟩ := isConj_iff.mp hconj
  have hroot_mem : rootPoint hn ∈ (finRotate n).support := by
    rw [support_finRotate_of_le hn2]
    exact Finset.mem_univ _
  have hroot_ne : finRotate n (rootPoint hn) ≠ rootPoint hn :=
    Equiv.Perm.mem_support.mp hroot_mem
  have hcroot_mem : c (rootPoint hn) ∈ (finRotate n).support := by
    rw [support_finRotate_of_le hn2]
    exact Finset.mem_univ _
  have hcroot_ne : finRotate n (c (rootPoint hn)) ≠ c (rootPoint hn) :=
    Equiv.Perm.mem_support.mp hcroot_mem
  obtain ⟨k, hk⟩ := hc.exists_pow_eq hcroot_ne hroot_ne
  refine ⟨(finRotate n) ^ k * c, ?_, ?_⟩
  · simp [Equiv.Perm.mul_apply, hk]
  · calc
      (finRotate n) ^ k * c * σ * ((finRotate n) ^ k * c)⁻¹
          = (finRotate n) ^ k * (c * σ * c⁻¹) * ((finRotate n) ^ k)⁻¹ := by group
      _ = (finRotate n) ^ k * finRotate n * ((finRotate n) ^ k)⁻¹ := by rw [hc_eq]
      _ = finRotate n := by group

noncomputable def conjFactorization {n : ℕ} (hn : 1 ≤ n) {σ : Equiv.Perm (Fin n)}
    (F0 : MinimalFactorization σ) (π : Equiv.Perm (Fin n))
    (hlen0 : F0.1.1.length = n - 1) (hπ : π * σ * π⁻¹ = finRotate n) :
    Factorization n :=
  let w := F0.1.1.map (fun τ => π * τ * π⁻¹)
  have hlen : w.length = n - 1 := by simp [w, hlen0]
  have hswaps : ∀ τ ∈ w, τ.IsSwap := by
    intro τ hτ
    rw [List.mem_map] at hτ
    obtain ⟨τ0, hτ0, rfl⟩ := hτ
    exact isSwap_conj π (F0.2.1 τ0 hτ0)
  have hprod : w.reverse.prod = finRotate n := by
    have hmap : w.reverse = F0.1.1.reverse.map (fun τ => π * τ * π⁻¹) := by
      simp [w, List.map_reverse]
    rw [hmap, list_prod_map_conj, F0.2.2, hπ]
  have hlen' : w.length = n - (cyclePartition (finRotate n)).parts.card := by
    rw [card_parts_finRotate_of_pos hn]
    exact hlen
  ⟨⟨w, hlen'⟩, hswaps, hprod⟩


lemma TreeAdjacent.ne {T : Tree} {u v : Address} (h : TreeAdjacent T u v) : u ≠ v := by
  intro huv
  subst v
  rcases h with ⟨_, _, hdisj⟩
  rcases hdisj with ⟨hne, hd⟩ | ⟨hne, hd⟩
  · have hlen := congrArg List.length hd
    rw [List.length_dropLast] at hlen
    have hpos : 0 < u.length := List.length_pos_iff.mpr hne
    omega
  · have hlen := congrArg List.length hd
    rw [List.length_dropLast] at hlen
    have hpos : 0 < u.length := List.length_pos_iff.mpr hne
    omega

lemma rootedIso_parent_address {T S : Tree}
    {f : {u : Address // Present T u} ≃ {u : Address // Present S u}}
    (hf : IsRootedTreeIso f) {u' : Address} (hu' : Present T u') {j : ℕ}
    (huj : Present T (u' ++ [j])) :
    (f ⟨u' ++ [j], huj⟩).1.dropLast = (f ⟨u', hu'⟩).1 := by
  have hadjT : TreeAdjacent T u' (u' ++ [j]) :=
    ⟨hu', huj, Or.inr ⟨by simp, by simp⟩⟩
  have hadjS : TreeAdjacent S (f ⟨u', hu'⟩).1 (f ⟨u' ++ [j], huj⟩).1 :=
    (hf.2 ⟨u', hu'⟩ ⟨u' ++ [j], huj⟩).mp hadjT
  have hlen := rootedIso_length hf ⟨u' ++ [j], huj⟩
  have hlen' := rootedIso_length hf ⟨u', hu'⟩
  simp only [List.length_append, List.length_singleton] at hlen
  simp at hlen'
  unfold TreeAdjacent at hadjS
  rcases hadjS with ⟨hw, hw', hdisj⟩
  rcases hdisj with ⟨hne1, hd1⟩ | ⟨hne2, hd2⟩
  · exfalso
    have hlen_drop := congrArg List.length hd1
    rw [List.length_dropLast] at hlen_drop
    rw [hlen', hlen] at hlen_drop
    omega
  · exact hd2

noncomputable def treeIsoToX {n : ℕ} (hn : 1 ≤ n) (F : Factorization n)
    {x : EdgeMarkedTree ℝ} (hxfin : FiniteVertices x.1) (hxcount : vertexCount x.1 = n)
    (hbij : Set.BijOn x.2 {u | u ≠ [] ∧ Present x.1 u}
      {r : ℝ | ∃ j : ℕ, 1 ≤ j ∧ j ≤ n - 1 ∧ r = j})
    (π : Equiv.Perm (Fin n)) :
    {u : Address // Present (realizationTree F) u} ≃
      {u : Address // Present x.1 u} :=
  (vertexEquiv hn F).symm.trans
    (π.symm.trans (labelEquiv hn hxfin hxcount hbij).symm)

lemma treeIsoToX_root {n : ℕ} (hn : 1 ≤ n) (F : Factorization n)
    {x : EdgeMarkedTree ℝ} (hxfin : FiniteVertices x.1) (hxcount : vertexCount x.1 = n)
    (hbij : Set.BijOn x.2 {u | u ≠ [] ∧ Present x.1 u}
      {r : ℝ | ∃ j : ℕ, 1 ≤ j ∧ j ≤ n - 1 ∧ r = j})
    (π : Equiv.Perm (Fin n)) (hπfix : π (rootPoint hn) = rootPoint hn) :
    treeIsoToX hn F hxfin hxcount hbij π ⟨[], present_nil (realizationTree F)⟩ =
      ⟨[], present_nil x.1⟩ := by
  apply Subtype.ext
  change ((labelEquiv hn hxfin hxcount hbij).symm
    (π.symm ((vertexEquiv hn F).symm ⟨[], present_nil (realizationTree F)⟩))).1 = []
  have h1 : (vertexEquiv hn F).symm ⟨[], present_nil (realizationTree F)⟩ = rootPoint hn := by
    rw [← vertexEquiv_root hn F]
    exact (vertexEquiv hn F).symm_apply_apply _
  have h2 : π.symm (rootPoint hn) = rootPoint hn := by
    apply π.injective
    simp [hπfix]
  have h3 : (labelEquiv hn hxfin hxcount hbij).symm (rootPoint hn) = ⟨[], present_nil x.1⟩ := by
    rw [← labelEquiv_root hn hxfin hxcount hbij]
    exact (labelEquiv hn hxfin hxcount hbij).symm_apply_apply _
  rw [h1, h2, h3]

lemma factorizationGraph_conj_eq {n : ℕ} (hn : 1 ≤ n) {x : EdgeMarkedTree ℝ}
    (hxfin : FiniteVertices x.1) (hxcount : vertexCount x.1 = n)
    (hbij : Set.BijOn x.2 {u | u ≠ [] ∧ Present x.1 u}
      {r : ℝ | ∃ j : ℕ, 1 ≤ j ∧ j ≤ n - 1 ∧ r = j})
    (F : Factorization n) (π : Equiv.Perm (Fin n))
    (hword : F.1.1 = (wordList hn hxfin hxcount hbij).map (fun τ => π * τ * π⁻¹)) :
    factorizationGraph F =
      SimpleGraph.comap (π⁻¹ : Equiv.Perm (Fin n))
        (SimpleGraph.comap (labelEquiv hn hxfin hxcount hbij).symm
          (pointedParentGraph x.1)) := by
  unfold factorizationGraph
  rw [hword, transpositionGraph_map_conj, transpositionGraph_wordList_eq]

lemma treeIsoToX_adj {n : ℕ} (hn : 1 ≤ n) (F : Factorization n)
    {x : EdgeMarkedTree ℝ} (hxfin : FiniteVertices x.1) (hxcount : vertexCount x.1 = n)
    (hbij : Set.BijOn x.2 {u | u ≠ [] ∧ Present x.1 u}
      {r : ℝ | ∃ j : ℕ, 1 ≤ j ∧ j ≤ n - 1 ∧ r = j})
    (π : Equiv.Perm (Fin n))
    (hword : F.1.1 = (wordList hn hxfin hxcount hbij).map (fun τ => π * τ * π⁻¹))
    (u v : {u : Address // Present (realizationTree F) u}) :
    TreeAdjacent (realizationTree F) u.1 v.1 ↔
      TreeAdjacent x.1
        (treeIsoToX hn F hxfin hxcount hbij π u).1
        (treeIsoToX hn F hxfin hxcount hbij π v).1 := by
  let f := treeIsoToX hn F hxfin hxcount hbij π
  let i := (vertexEquiv hn F).symm u
  let j := (vertexEquiv hn F).symm v
  have hu : vertexEquiv hn F i = u := (vertexEquiv hn F).apply_symm_apply u
  have hv : vertexEquiv hn F j = v := (vertexEquiv hn F).apply_symm_apply v
  have hAdjF : (pointedParentGraph (realizationTree F)).Adj u v ↔
      (factorizationGraph F).Adj i j := by
    rw [← hu, ← hv]
    exact pointedParentGraph_vertexEquiv_adj hn F i j
  have hAdjX : (pointedParentGraph x.1).Adj (f u) (f v) ↔
      (factorizationGraph F).Adj i j := by
    have hgraph := factorizationGraph_conj_eq hn hxfin hxcount hbij F π hword
    rw [hgraph, SimpleGraph.comap_adj, SimpleGraph.comap_adj]
    rfl
  have hAdj : (pointedParentGraph (realizationTree F)).Adj u v ↔
      (pointedParentGraph x.1).Adj (f u) (f v) := hAdjF.trans hAdjX.symm
  have hpa : Present (realizationTree F) u.1 := u.2
  have hpb : Present (realizationTree F) v.1 := v.2
  have hfa : Present x.1 (f u).1 := (f u).2
  have hfb : Present x.1 (f v).1 := (f v).2
  have hAdj' : (u.1 ≠ v.1 ∧ TreeAdjacent (realizationTree F) u.1 v.1) ↔
      ((f u).1 ≠ (f v).1 ∧ TreeAdjacent x.1 (f u).1 (f v).1) := by
    rw [← pointedParentGraph_adj_iff (T := realizationTree F) hpa hpb,
        ← pointedParentGraph_adj_iff (T := x.1) hfa hfb]
    exact hAdj
  constructor
  · intro hta
    exact (hAdj'.mp ⟨TreeAdjacent.ne hta, hta⟩).2
  · intro hta
    exact (hAdj'.mpr ⟨TreeAdjacent.ne hta, hta⟩).2


lemma treeIsoToX_marks {n : ℕ} (hn : 1 ≤ n) (F : Factorization n)
    {x : EdgeMarkedTree ℝ} (hxfin : FiniteVertices x.1) (hxcount : vertexCount x.1 = n)
    (hbij : Set.BijOn x.2 {u | u ≠ [] ∧ Present x.1 u}
      {r : ℝ | ∃ j : ℕ, 1 ≤ j ∧ j ≤ n - 1 ∧ r = j})
    (π : Equiv.Perm (Fin n))
    (hword : F.1.1 = (wordList hn hxfin hxcount hbij).map (fun τ => π * τ * π⁻¹))
    (hπfix : π (rootPoint hn) = rootPoint hn)
    (hfroot : IsRootedTreeIso (treeIsoToX hn F hxfin hxcount hbij π))
    (u : {u : Address // Present (realizationTree F) u}) (hune : u.1 ≠ []) :
    realizationMarks F 1 u.1 =
      x.2 (treeIsoToX hn F hxfin hxcount hbij π u).1 := by
  classical
  let e := labelEquiv hn hxfin hxcount hbij
  let f := treeIsoToX hn F hxfin hxcount hbij π
  let eF := vertexEquiv hn F
  let i : Fin n := eF.symm u
  have hu_val : u.1 = addrOf hn F i := by
    have h := congrArg Subtype.val (eF.apply_symm_apply u)
    exact h.symm
  have hi_ne : i ≠ rootPoint hn := by
    intro h
    apply hune
    rw [hu_val, h]
    exact (addrOf_eq_nil_iff hn F (rootPoint hn)).mpr rfl
  obtain ⟨u', i', p', k, hu'_eq, haddr_eq, hvertex', hadjF, hp_final', hmark_data⟩ :=
    addrOf_nonroot_data hn F hi_ne
  have hmarkF_data : realizationMarks F 1 u.1 = (edgeTime F i' i : ℝ) := by
    rw [hu_val]
    exact hmark_data
  let v : {u : Address // Present x.1 u} := f u
  have hv_eq : v = e.symm (π.symm i) := rfl
  have hv_ne : v.1 ≠ [] := by
    intro hnil
    have hvroot : v = ⟨[], present_nil x.1⟩ := Subtype.ext hnil
    have hfroot_u : f u = v := rfl
    have froot := treeIsoToX_root hn F hxfin hxcount hbij π hπfix
    have hu_eq_root : u = ⟨[], present_nil (realizationTree F)⟩ := by
      apply f.injective
      rw [hfroot_u, hvroot, froot]
    exact hune (congrArg Subtype.val hu_eq_root)
  let j : ℕ := markIndex hbij v.1 v.2 hv_ne
  have hjspec := markIndex_spec hbij v.1 v.2 hv_ne
  have hj1 : 1 ≤ j := hjspec.1
  have hjn : j ≤ n - 1 := hjspec.2.1
  have hxmark : x.2 v.1 = (j : ℝ) := hjspec.2.2
  let idx : Fin (n - 1) := ⟨j - 1, by omega⟩
  have hev_val : (e v).val = j := by
    have h := vertexLabel_of_ne_nil hn hbij v hv_ne
    simpa [e, labelEquiv] using h
  have hev_eq : e v = ⟨j, by omega⟩ := Fin.ext hev_val
  have hidx : idx.val + 1 = j := by dsimp [idx]; omega
  have hwv : markVertex hn hxfin hxcount hbij idx = v := by
    apply e.injective
    rw [markVertex_label hn hxfin hxcount hbij idx, hev_eq]
    apply Fin.ext
    exact hidx
  have hparent_eq : parentVertex hn hxfin hxcount hbij idx =
      ⟨v.1.dropLast, present_dropLast v.2 hv_ne⟩ := by
    apply Subtype.ext
    change (markVertex hn hxfin hxcount hbij idx).1.dropLast = v.1.dropLast
    rw [congrArg Subtype.val hwv]
  have hltF : j - 1 < F.1.1.length := by
    rw [word_length hn F]
    omega
  have hword_entry : F.1.1[j - 1]'hltF =
      Equiv.swap (π (e (parentVertex hn hxfin hxcount hbij idx))) (π (e v)) := by
    have hword_lookup := congrArg (fun l : List (Equiv.Perm (Fin n)) => l[j - 1]?) hword
    rw [List.getElem?_eq_getElem hltF, List.getElem?_map] at hword_lookup
    have hget : (wordList hn hxfin hxcount hbij)[j - 1]? =
        some (edgeSwap hn hxfin hxcount hbij idx) := by
      have hlt : j - 1 < (wordList hn hxfin hxcount hbij).length := by
        rw [wordList_length]
        omega
      rw [List.getElem?_eq_getElem hlt]
      have hget_idx : (wordList hn hxfin hxcount hbij)[j - 1]'hlt =
          edgeSwap hn hxfin hxcount hbij idx := by
        change (List.ofFn (fun i : Fin (n - 1) => edgeSwap hn hxfin hxcount hbij i))[j - 1]'(by
          simpa [wordList] using hlt) = _
        rw [List.getElem_ofFn]
      exact congrArg some hget_idx
    rw [hget] at hword_lookup
    simp only [Option.map_some, Option.some.injEq] at hword_lookup
    rw [hword_lookup]
    unfold edgeSwap
    rw [hwv]
    exact swap_conj π (e (parentVertex hn hxfin hxcount hbij idx)) (e v)
  have htransF : transposition F j =
      Equiv.swap (π (e (parentVertex hn hxfin hxcount hbij idx))) (π (e v)) := by
    rw [transposition_getElem hn F hj1 hjn]
    exact hword_entry
  have hπB_eq_i : π (e v) = i := by
    rw [hv_eq, e.apply_symm_apply]
    simp
  have htransF' : transposition F j =
      Equiv.swap (π (e (parentVertex hn hxfin hxcount hbij idx))) i := by
    rw [htransF, hπB_eq_i]
  have hu'_present : Present (realizationTree F) u' := by
    rw [hu'_eq]
    exact present_addrOf hn F i'
  have huF_append : Present (realizationTree F) (u' ++ [k]) := by
    rw [← haddr_eq, ← hu_val]
    exact u.2
  have hfu'_val : (f ⟨u', hu'_present⟩).1 =
      (parentVertex hn hxfin hxcount hbij idx).1 := by
    have hpar := rootedIso_parent_address hfroot hu'_present huF_append
    have hfu_eq : f ⟨u' ++ [k], huF_append⟩ = v := by
      have hsub : (⟨u' ++ [k], huF_append⟩ :
          {u : Address // Present (realizationTree F) u}) = u := by
        apply Subtype.ext
        exact (hu_val.trans haddr_eq).symm
      have h := congrArg f hsub
      simpa [v] using h
    rw [← hpar, hfu_eq]
    change v.1.dropLast = (markVertex hn hxfin hxcount hbij idx).1.dropLast
    rw [congrArg Subtype.val hwv]
  have hfu'_eq : f ⟨u', hu'_present⟩ =
      parentVertex hn hxfin hxcount hbij idx := Subtype.ext hfu'_val
  have heF_i' : eF i' = ⟨u', hu'_present⟩ := by
    apply Subtype.ext
    change addrOf hn F i' = u'
    exact hu'_eq.symm
  have hef_u' : e (f ⟨u', hu'_present⟩) = π.symm i' := by
    change e (e.symm (π.symm ((vertexEquiv hn F).symm ⟨u', hu'_present⟩))) = π.symm i'
    have hsymm : (vertexEquiv hn F).symm ⟨u', hu'_present⟩ = i' := by
      rw [← heF_i']
      exact (vertexEquiv hn F).symm_apply_apply i'
    rw [hsymm, e.apply_symm_apply]
  have hi'_eq : i' = π (e (parentVertex hn hxfin hxcount hbij idx)) := by
    have h := congrArg e hfu'_eq
    rw [hef_u'] at h
    have := congrArg π h
    simpa using this
  obtain ⟨jF, hjF1, hjFn, htrF, htimeF⟩ := exists_transposition_of_adj hn F hadjF
  have htr_same : transposition F j = transposition F jF := by
    rw [htransF', htrF, hi'_eq]
  have hj_eq : j = jF := transposition_inj_on_times hn F hj1 hjn hjF1 hjFn htr_same
  rw [hmarkF_data]
  have hmark_eq_real : (edgeTime F i' i : ℝ) = (j : ℝ) := by
    rw [htimeF, ← hj_eq]
  rw [hmark_eq_real]
  change (j : ℝ) = x.2 v.1
  exact hxmark.symm


/-- Surjectivity in degree `n ≥ 2`: every pointed edge-labelled tree comes from a factorization. -/
lemma exists_factorization_eq_x {n : ℕ} (hn : 1 ≤ n) (hn2 : 2 ≤ n)
    {x : EdgeMarkedTree ℝ} (hxfin : FiniteVertices x.1) (hxcount : vertexCount x.1 = n)
    (hbij : Set.BijOn x.2 {u | u ≠ [] ∧ Present x.1 u}
      {r : ℝ | ∃ j : ℕ, 1 ≤ j ∧ j ≤ n - 1 ∧ r = j}) :
    ∃ F : Factorization n, edgeTree F 1 = pointedShape x := by
  let t : OrderedTranspositionTree n := orderedTree hn hxfin hxcount hbij
  obtain ⟨σ, F0, hσ, hword0⟩ := exists_sigma_factorization_of_orderedTree hn2 t
  have hword0' : F0.1.1 = wordList hn hxfin hxcount hbij := by
    rw [hword0]
    rfl
  obtain ⟨π, hπfix, hπconj⟩ := exists_conj_finRotate_fixing_root hn hn2 σ hσ
  have hlen0 : F0.1.1.length = n - 1 := by
    rw [hword0', wordList_length]
  let F : Factorization n := conjFactorization hn F0 π hlen0 hπconj
  have hwordF : F.1.1 = (wordList hn hxfin hxcount hbij).map (fun τ => π * τ * π⁻¹) := by
    change F0.1.1.map (fun τ => π * τ * π⁻¹) = _
    rw [hword0']
  let f := treeIsoToX hn F hxfin hxcount hbij π
  have hfroot : IsRootedTreeIso f := by
    refine ⟨?_, ?_⟩
    · exact treeIsoToX_root hn F hxfin hxcount hbij π hπfix
    · intro u v
      exact treeIsoToX_adj hn F hxfin hxcount hbij π hwordF u v
  have hfmarks : ∀ (u : Address) (hu : Present (realizationTree F) u), u ≠ [] →
      (realization F 1).2 u = x.2 (f ⟨u, hu⟩).1 := by
    intro u hu hne
    exact treeIsoToX_marks hn F hxfin hxcount hbij π hwordF hπfix hfroot ⟨u, hu⟩ hne
  have hiso : PointedMarkedIso (realization F 1) x := ⟨f, hfroot, hfmarks⟩
  exact ⟨F, (pointedShape_eq_iff (realization F 1) x).mpr hiso⟩


/-- Every `edgeTree F 1` is a pointed non-plane tree with `n` vertices and edge labels `1, …, n - 1`. -/
lemma edgeTree_mem {n : ℕ} (hn : 1 ≤ n) (F : Factorization n) :
    edgeTree F 1 ∈ pointedELabelledTrees n := by
  refine ⟨realization F 1, rfl, finiteVertices_realization hn F,
    vertexCount_realization hn F, realizationMarks_bijOn hn F⟩

lemma present_eq_nil_of_vertexCount_one {T : Tree} (hfin : FiniteVertices T)
    (hcount : vertexCount T = 1) {u : Address} (hu : Present T u) : u = [] := by
  classical
  by_contra hne
  have hfin' : {u : Address | Present T u}.Finite := hfin
  have hsub : ({[]} : Set Address) ⊂ {u : Address | Present T u} := by
    refine ⟨?_, ?_⟩
    · intro x hx
      rw [Set.mem_singleton_iff] at hx
      subst x
      exact present_nil T
    · intro hsubeq
      have : u ∈ ({[]} : Set Address) := hsubeq hu
      exact hne (Set.mem_singleton_iff.mp this)
  have hlt := Set.ncard_lt_ncard hsub hfin'
  rw [Set.ncard_singleton] at hlt
  unfold vertexCount at hcount
  omega

noncomputable def factorizationOne : Factorization 1 :=
  Classical.choice (instNonemptyFactorization (n := 1))

lemma exists_factorization_eq_x_one {x : EdgeMarkedTree ℝ}
    (hxfin : FiniteVertices x.1) (hxcount : vertexCount x.1 = 1)
    (_hbij : Set.BijOn x.2 {u | u ≠ [] ∧ Present x.1 u}
      {r : ℝ | ∃ j : ℕ, 1 ≤ j ∧ j ≤ 1 - 1 ∧ r = j}) :
    ∃ F : Factorization 1, edgeTree F 1 = pointedShape x := by
  classical
  let F := factorizationOne
  have hfinF : FiniteVertices (realizationTree F) := finiteVertices_realization (by omega) F
  have hcountF : vertexCount (realizationTree F) = 1 := by
    rw [vertexCount_realization (by omega) F]
  let f : {u : Address // Present (realizationTree F) u} ≃
      {u : Address // Present x.1 u} :=
    { toFun := fun _ => ⟨[], present_nil x.1⟩
      invFun := fun _ => ⟨[], present_nil (realizationTree F)⟩
      left_inv := fun u => Subtype.ext
        (present_eq_nil_of_vertexCount_one hfinF hcountF u.2).symm
      right_inv := fun v => Subtype.ext
        (present_eq_nil_of_vertexCount_one hxfin hxcount v.2).symm }
  have hfroot : IsRootedTreeIso f := by
    refine ⟨Subtype.ext rfl, ?_⟩
    intro u v
    have hu := present_eq_nil_of_vertexCount_one hfinF hcountF u.2
    have hv := present_eq_nil_of_vertexCount_one hfinF hcountF v.2
    have hu' : u.1 = [] := hu
    have hv' : v.1 = [] := hv
    rw [hu', hv']
    constructor
    · intro h
      exact (TreeAdjacent.ne h rfl).elim
    · intro h
      exact (TreeAdjacent.ne h rfl).elim
  have hfmarks : ∀ (u : Address) (hu : Present (realizationTree F) u), u ≠ [] →
      (realization F 1).2 u = x.2 (f ⟨u, hu⟩).1 := by
    intro u hu hne
    exact (hne (present_eq_nil_of_vertexCount_one hfinF hcountF hu)).elim
  refine ⟨F, ?_⟩
  exact (pointedShape_eq_iff (realization F 1) x).mpr ⟨f, hfroot, hfmarks⟩

/-- Injectivity of `F ↦ edgeTree F 1` as a function. -/
lemma edgeTree_injective_fun {n : ℕ} (hn : 1 ≤ n) :
    Function.Injective (fun F : Factorization n => edgeTree F 1) := by
  intro F G h
  exact edgeTree_injective hn (Set.mem_univ F) (Set.mem_univ G) h

/-- Proposition 2.2 (`prop:Mos`) in the case `n = 1`. -/
theorem proposition_2_2_proof_one :
    Set.BijOn (fun F : Factorization 1 => edgeTree F 1) Set.univ (pointedELabelledTrees 1) := by
  refine ⟨?_, ?_, ?_⟩
  · intro F _
    exact edgeTree_mem (by omega) F
  · intro F _ G _ h
    exact edgeTree_injective_fun (by omega) h
  · intro q hq
    obtain ⟨x, hxq, hxfin, hxcount, hxbij⟩ := hq
    obtain ⟨F, hF⟩ := exists_factorization_eq_x_one hxfin hxcount hxbij
    refine ⟨F, trivial, ?_⟩
    show edgeTree F 1 = q
    rw [hF, hxq]

/-- Proposition 2.2 (`prop:Mos`) in the case `n ≥ 2`. -/
theorem proposition_2_2_proof_ge_two {n : ℕ} (hn : 1 ≤ n) (hn2 : 2 ≤ n) :
    Set.BijOn (fun F : Factorization n => edgeTree F 1) Set.univ (pointedELabelledTrees n) := by
  refine ⟨?_, ?_, ?_⟩
  · intro F _
    exact edgeTree_mem hn F
  · intro F _ G _ h
    exact edgeTree_injective_fun hn h
  · intro q hq
    obtain ⟨x, hxq, hxfin, hxcount, hxbij⟩ := hq
    obtain ⟨F, hF⟩ := exists_factorization_eq_x hn hn2 hxfin hxcount hxbij
    refine ⟨F, trivial, ?_⟩
    show edgeTree F 1 = q
    rw [hF, hxq]

/-- Proposition 2.2 (`prop:Mos`, Moszkowski): `F ↦ edgeTree F 1` is a bijection from
`Factorization n` onto `pointedELabelledTrees n`. -/
theorem proposition_2_2_proof (n : ℕ) (hn : 1 ≤ n) :
    Set.BijOn (fun F : Factorization n => edgeTree F 1) Set.univ (pointedELabelledTrees n) := by
  match n with
  | 0 => omega
  | 1 => exact proposition_2_2_proof_one
  | m + 2 => exact proposition_2_2_proof_ge_two (n := m + 2) (by omega) (by omega)

end MinimalFactorizationTrajectories.Proofs.Proposition22
