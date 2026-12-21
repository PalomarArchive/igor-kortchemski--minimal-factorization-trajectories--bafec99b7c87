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
# Proof of Corollary 2.9

Helper module for the conditional proof of Corollary 2.9: assuming the frozen statements of
Lemmas 2.6 and 2.8, the signed tree `Tree(F̃)` is obtained by composing the half-budget Find and
OFind explorations of `E(F)`.
-/

@[expose] public section

open BGW BGW.LocallyFinite BGW.Spine BGW.Combinatorics BGW.Combinatorics.NonCrossing
open MinimalFactorizationTrajectories

namespace MinimalFactorizationTrajectories.Proofs.Corollary29

/-- All points of `Fin n` lie in the same cycle of `finRotate n`. -/
lemma sameCycle_finRotate (n : ℕ) (i j : Fin n) :
    (finRotate n).SameCycle i j := by
  by_cases hn : 2 ≤ n
  · apply (isCycle_finRotate_of_le hn).sameCycle <;>
      apply Equiv.Perm.mem_support.mp <;>
      rw [support_finRotate_of_le hn] <;> exact Finset.mem_univ _
  · have hn' : n = 0 ∨ n = 1 := by omega
    rcases hn' with rfl | rfl
    · exact Fin.elim0 i
    · exact (Subsingleton.elim i j).sameCycle _

/-- For `n ≥ 1`, the cycle partition of `finRotate n` has one block. -/
lemma card_parts_cyclePartition_finRotate {n : ℕ} (hn : 1 ≤ n) :
    (cyclePartition (finRotate n)).parts.card = 1 := by
  classical
  have hpart (i : Fin n) : (cyclePartition (finRotate n)).part i = Finset.univ := by
    ext j
    simp only [mem_cyclePartition_part_iff, Finset.mem_univ, iff_true]
    exact sameCycle_finRotate n i j
  have hne : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hmem : (Finset.univ : Finset (Fin n)) ∈ (cyclePartition (finRotate n)).parts := by
    let i : Fin n := Classical.choice hne
    have hm := (cyclePartition (finRotate n)).part_mem.mpr (Finset.mem_univ i)
    simpa only [hpart] using hm
  rw [show (cyclePartition (finRotate n)).parts = {Finset.univ} by
    apply Finset.eq_singleton_iff_unique_mem.mpr
    refine ⟨hmem, fun B hB => ?_⟩
    obtain ⟨i, hi⟩ := (cyclePartition (finRotate n)).nonempty_of_mem_parts hB
    exact ((cyclePartition (finRotate n)).part_eq_of_mem hB hi).symm.trans (hpart i),
    Finset.card_singleton]

/-- A minimal factorization of the `n`-cycle has length `n - 1`. -/
lemma length_factorization {n : ℕ} (hn : 1 ≤ n) (F : Factorization n) :
    F.1.1.length = n - 1 := by
  have h := F.1.2
  rw [h, card_parts_cyclePartition_finRotate hn]

/-- The transposition graph of a minimal factorization of a cycle with `n ≥ 2` is a tree. -/
lemma transpositionGraph_isTree {n : ℕ} (hn2 : 2 ≤ n) (F : Factorization n) :
    (factorizationGraph F).IsTree := by
  classical
  obtain ⟨e, he⟩ := nonempty_sigmaMinimalFactorizationEquiv_orderedTranspositionTree
    (k := n) hn2
  let σ : {σ : Equiv.Perm (Fin n) // σ.cycleType = {n}} :=
    ⟨finRotate n, cycleType_finRotate_of_le hn2⟩
  let x : (σ : {σ : Equiv.Perm (Fin n) // σ.cycleType = {n}}) ×
      MinimalFactorization σ.1 := ⟨σ, F⟩
  have htree := (e x).2.2
  have hlist : (e x).1.1 = F.1.1 := he x
  simpa [factorizationGraph, hlist] using htree

/-- Equality of two nontrivial transpositions implies equality of their unordered supports. -/
lemma swap_eq_swap_sym2 {n : ℕ} {a b c d : Fin n} (hab : a ≠ b) (hcd : c ≠ d)
    (h : Equiv.swap a b = Equiv.swap c d) : s(a, b) = s(c, d) := by
  have ha : (Equiv.swap c d) a = b := by
    rw [← h, Equiv.swap_apply_left]
  rw [Equiv.swap_apply_def] at ha
  split_ifs at ha with hac had
  · subst c; subst b
    rw [Sym2.eq_iff]
    exact Or.inl ⟨rfl, rfl⟩
  · subst d; subst b
    rw [Sym2.eq_iff]
    exact Or.inr ⟨rfl, rfl⟩
  · exact (hab ha).elim

/-- The unordered support of a transposition. -/
noncomputable def swapSym2 {n : ℕ} {τ : Equiv.Perm (Fin n)} (hτ : τ.IsSwap) :
    Sym2 (Fin n) :=
  let x := Classical.choose hτ
  let y := Classical.choose (Classical.choose_spec hτ)
  s(x, y)

/-- The unordered support depends only on the permutation, not on the swap proof. -/
lemma swapSym2_congr {n : ℕ} {τ σ : Equiv.Perm (Fin n)}
    (hτ : τ.IsSwap) (hσ : σ.IsSwap) (h : τ = σ) : swapSym2 hτ = swapSym2 hσ := by
  cases h
  rfl

/-- The unordered support of `swap x y` is `s(x, y)`. -/
lemma swapSym2_eq_of_eq_swap {n : ℕ} {τ : Equiv.Perm (Fin n)} (hτ : τ.IsSwap)
    {x y : Fin n} (hxy : x ≠ y) (h : τ = Equiv.swap x y) :
    swapSym2 hτ = s(x, y) := by
  unfold swapSym2
  let x' := Classical.choose hτ
  let hx' := Classical.choose_spec hτ
  let y' := Classical.choose hx'
  let hy' := Classical.choose_spec hx'
  have h' : Equiv.swap x' y' = Equiv.swap x y := by
    rw [← hy'.2, ← h]
  exact swap_eq_swap_sym2 hy'.1 hxy h'

/-- The list of transpositions of a minimal factorization has no duplicates. -/
lemma factorization_nodup {n : ℕ} (hn : 1 ≤ n) (F : Factorization n) :
    F.1.1.Nodup := by
  classical
  rcases Nat.lt_or_ge n 2 with hn1 | hn2
  · have hn_eq : n = 1 := by omega
    subst n
    have hlen : F.1.1.length = 0 := length_factorization hn F
    rw [List.nodup_iff_injective_getElem]
    intro i j _
    have : Subsingleton (Fin F.1.1.length) := by rw [hlen]; infer_instance
    exact Subsingleton.elim i j
  · let G := factorizationGraph F
    have htree : G.IsTree := transpositionGraph_isTree hn2 F
    have hcard : G.edgeFinset.card = n - 1 := by
      have h := htree.card_edgeFinset
      simp only [Fintype.card_fin] at h
      omega
    have hlen : F.1.1.length = n - 1 := length_factorization hn F
    let edgeAt (i : Fin F.1.1.length) : G.edgeFinset :=
      ⟨swapSym2 (F.2.1 F.1.1[i.1] (List.getElem_mem i.2)), by
        have hmemτ : F.1.1[i.1] ∈ F.1.1 := List.getElem_mem i.2
        let x := Classical.choose (F.2.1 F.1.1[i.1] hmemτ)
        let hx := Classical.choose_spec (F.2.1 F.1.1[i.1] hmemτ)
        let y := Classical.choose hx
        let hy := Classical.choose_spec hx
        have hs : swapSym2 (F.2.1 F.1.1[i.1] hmemτ) = s(x, y) := by
          exact swapSym2_eq_of_eq_swap _ hy.1 hy.2
        rw [hs, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
        exact (adj_transpositionGraph_iff F.1.1 x y).mpr
          ⟨hy.1, by rw [← hy.2]; exact hmemτ⟩⟩
    have hsurj : Function.Surjective edgeAt := by
      intro e
      rcases e with ⟨z, hz⟩
      induction z using Sym2.ind with
      | _ a b =>
        have hab : G.Adj a b :=
          (SimpleGraph.mem_edgeSet G).mp ((SimpleGraph.mem_edgeFinset).mp hz)
        obtain ⟨habne, hswapl⟩ := (adj_transpositionGraph_iff F.1.1 a b).mp hab
        obtain ⟨i, hi, hli⟩ := List.mem_iff_getElem.mp hswapl
        refine ⟨⟨i, hi⟩, ?_⟩
        apply Subtype.ext
        change swapSym2 (F.2.1 F.1.1[i] (List.getElem_mem hi)) = s(a, b)
        apply swapSym2_eq_of_eq_swap _ habne
        simpa using hli
    have hcardfin : Fintype.card (Fin F.1.1.length) = Fintype.card G.edgeFinset := by
      rw [Fintype.card_fin, Fintype.card_coe, hlen, hcard]
    have hbij : Function.Bijective edgeAt :=
      (Fintype.bijective_iff_surjective_and_card edgeAt).mpr ⟨hsurj, hcardfin⟩
    rw [List.nodup_iff_injective_getElem]
    intro i j hij
    apply hbij.1
    apply Subtype.ext
    exact swapSym2_congr _ _ hij

/-- A child address `v ++ [j]` is present exactly when `v` is present and `j` is a valid child index. -/
lemma present_append_singleton_iff (T : Tree) (v : Address) (j : ℕ) :
    Present T (v ++ [j]) ↔ Present T v ∧ 1 ≤ j ∧ j ≤ T.val v := by
  induction v generalizing T with
  | nil =>
      simp [degree]
  | cons k w ih =>
      rw [List.cons_append, present_cons, present_cons]
      rw [ih (child T k)]
      simp only [child_offspring]
      constructor
      · rintro ⟨hk1, hk2, hw, hj1, hj2⟩
        exact ⟨⟨hk1, hk2, hw⟩, hj1, hj2⟩
      · rintro ⟨⟨hk1, hk2, hw⟩, hj1, hj2⟩
        exact ⟨hk1, hk2, hw, hj1, hj2⟩

/-- The parent of a present address is present. -/
lemma present_dropLast {T : Tree} {u : Address} (hu : Present T u) :
    Present T u.dropLast := by
  cases u using List.reverseRecOn with
  | nil => exact present_nil T
  | append_singleton v j =>
      rw [List.dropLast_concat]
      exact ((present_append_singleton_iff T v j).mp hu).1

/-- Every present address of the plane realization carries a point and its parent. -/
lemma present_vertexAt {n : ℕ} (hn : 1 ≤ n) (F : Factorization n) {u : Address}
    (hu : Present (realizationTree F) u) :
    ∃ v p, vertexAt F u = some (v, p) := by
  induction u using List.reverseRecOn with
  | nil =>
      refine ⟨⟨0, by omega⟩, none, ?_⟩
      have hn0 : 0 < n := by omega
      simp [vertexAt, hn0]
  | append_singleton v j ih =>
      have hpres := (present_append_singleton_iff (realizationTree F) v j).mp hu
      obtain ⟨w, p, hv⟩ := ih hpres.1
      have hstep : vertexAt F (v ++ [j]) = addressStep F (vertexAt F v) j := by
        simp [vertexAt, List.foldl_append]
      have hoff : realizationOffspring F v = (childList F w p).length := by
        simp [realizationOffspring, hv]
      have hj1 : 1 ≤ j := hpres.2.1
      have hj2' : j ≤ realizationOffspring F v := hpres.2.2
      have hj2 : j ≤ (childList F w p).length := by
        simpa [hoff] using hj2'
      have hlt : j - 1 < (childList F w p).length := by omega
      have hstep' : addressStep F (some (w, p)) j = some ((childList F w p)[j - 1], some w) := by
        simp [addressStep, Nat.ne_of_gt hj1, List.getElem?_eq_getElem hlt]
      rw [hstep, hv, hstep']
      exact ⟨_, _, rfl⟩

/-- The `sInf` defining `edgeTime` is attained and labels the corresponding transposition. -/
lemma edgeTime_spec {n : ℕ} (hn : 1 ≤ n) (F : Factorization n) {a b : Fin n}
    (h : Equiv.swap a b ∈ F.1.1) :
    1 ≤ edgeTime F a b ∧ edgeTime F a b ≤ n - 1 ∧
      transposition F (edgeTime F a b) = Equiv.swap a b := by
  classical
  obtain ⟨i, hi, hli⟩ := List.mem_iff_getElem.mp h
  let j := i + 1
  have hjmem : j ∈ {j : ℕ | 1 ≤ j ∧ j ≤ n - 1 ∧ transposition F j = Equiv.swap a b} := by
    refine ⟨by omega, ?_, ?_⟩
    · have hlen := length_factorization hn F
      omega
    · have hlen := length_factorization hn F
      have hjne : j ≠ 0 := by omega
      have hget : F.1.1[j - 1]? = some (Equiv.swap a b) := by
        have : j - 1 = i := by omega
        rw [this, List.getElem?_eq_getElem hi, hli]
      simp only [transposition, hjne, ↓reduceIte]
      rw [List.getD_eq_getElem?_getD, hget]
      rfl
  have hnonempty : ({j : ℕ | 1 ≤ j ∧ j ≤ n - 1 ∧
      transposition F j = Equiv.swap a b}).Nonempty := ⟨j, hjmem⟩
  have hmem := Nat.sInf_mem hnonempty
  exact hmem

/-- Two distinct edges incident to the same vertex have distinct edge times. -/
lemma edgeTime_ne_of_adj {n : ℕ} (hn : 1 ≤ n) (F : Factorization n) {v w w' : Fin n}
    (hvw : (factorizationGraph F).Adj v w) (hvw' : (factorizationGraph F).Adj v w')
    (hww' : w ≠ w') : edgeTime F v w ≠ edgeTime F v w' := by
  intro heq
  obtain ⟨_, _, hspec⟩ := edgeTime_spec hn F hvw.2
  obtain ⟨_, _, hspec'⟩ := edgeTime_spec hn F hvw'.2
  have hswap : Equiv.swap v w = Equiv.swap v w' := by
    rw [← hspec, ← hspec', heq]
  have hv := congrArg (fun σ : Equiv.Perm (Fin n) => σ v) hswap
  exact hww' (by simpa only [Equiv.swap_apply_left] using hv)

/-- Membership in `childList` is adjacency in the factorization graph with a different parent. -/
lemma childList_mem_iff {n : ℕ} (F : Factorization n) (v : Fin n) (p : Option (Fin n))
    (w : Fin n) :
    w ∈ childList F v p ↔ (factorizationGraph F).Adj v w ∧ some w ≠ p := by
  classical
  simp [childList]

/-- The child list of a vertex has no duplicate points. -/
lemma childList_nodup {n : ℕ} (F : Factorization n) (v : Fin n) (p : Option (Fin n)) :
    (childList F v p).Nodup := by
  classical
  exact Finset.sort_nodup _ _

/-- Distinct children of a present vertex have distinct realization edge marks. -/
lemma realizationMarks_children_ne {n : ℕ} (hn : 1 ≤ n) (F : Factorization n)
    {v : Address} (hv : Present (realizationTree F) v) {j j' : ℕ}
    (hj1 : 1 ≤ j) (hj'1 : 1 ≤ j')
    (hj : j ≤ realizationOffspring F v) (hj' : j' ≤ realizationOffspring F v)
    (hjj' : j ≠ j') :
    realizationMarks F 1 (v ++ [j]) ≠ realizationMarks F 1 (v ++ [j']) := by
  obtain ⟨w, p, hvAt⟩ := present_vertexAt hn F hv
  let L := childList F w p
  have hLlen : realizationOffspring F v = L.length := by
    simp [realizationOffspring, hvAt, L]
  have hlt : j - 1 < L.length := by omega
  have hlt' : j' - 1 < L.length := by omega
  have hstep : vertexAt F (v ++ [j]) = some (L[j - 1], some w) := by
    have hstep0 : vertexAt F (v ++ [j]) = addressStep F (vertexAt F v) j := by
      simp [vertexAt, List.foldl_append]
    rw [hstep0, hvAt]
    simp [addressStep, L, Nat.ne_of_gt hj1, List.getElem?_eq_getElem hlt]
  have hstep' : vertexAt F (v ++ [j']) = some (L[j' - 1], some w) := by
    have hstep0 : vertexAt F (v ++ [j']) = addressStep F (vertexAt F v) j' := by
      simp [vertexAt, List.foldl_append]
    rw [hstep0, hvAt]
    simp [addressStep, L, Nat.ne_of_gt hj'1, List.getElem?_eq_getElem hlt']
  have hmem : L[j - 1] ∈ L := List.getElem_mem hlt
  have hmem' : L[j' - 1] ∈ L := List.getElem_mem hlt'
  have hadj : (factorizationGraph F).Adj w L[j - 1] := (childList_mem_iff F w p _).mp hmem |>.1
  have hadj' : (factorizationGraph F).Adj w L[j' - 1] := (childList_mem_iff F w p _).mp hmem' |>.1
  have hne : L[j - 1] ≠ L[j' - 1] := by
    intro heq
    have := (childList_nodup F w p).getElem_inj_iff.mp heq
    exact hjj' (by omega)
  have htime : edgeTime F w L[j - 1] ≠ edgeTime F w L[j' - 1] :=
    edgeTime_ne_of_adj hn F hadj hadj' hne
  intro hmark
  simp only [realizationMarks, hstep, hstep', one_mul] at hmark
  exact htime (by exact_mod_cast hmark)

/-- The inverse of a rooted tree isomorphism is a rooted tree isomorphism. -/
lemma rootedIso_symm {T S : Tree}
    (f : {u : Address // Present T u} ≃ {u : Address // Present S u})
    (hf : IsRootedTreeIso f) : IsRootedTreeIso f.symm := by
  refine ⟨?_, ?_⟩
  · calc
      f.symm ⟨[], present_nil S⟩ = f.symm (f ⟨[], present_nil T⟩) :=
        congrArg f.symm hf.1.symm
      _ = ⟨[], present_nil T⟩ := f.symm_apply_apply _
  · intro u v
    have h := hf.2 (f.symm u) (f.symm v)
    simpa only [f.apply_symm_apply] using h.symm

/-- A rooted tree isomorphism preserves the depth (address length) of present vertices. -/
lemma rootedIso_length_eq_aux :
    ∀ d (T S : Tree) (f : {u : Address // Present T u} ≃ {u : Address // Present S u}),
      IsRootedTreeIso f → ∀ (u : Address) (hu : Present T u), u.length = d →
        (f ⟨u, hu⟩).1.length = d := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro T S f hf u hu hlen
    by_cases hu0 : u = []
    · subst u
      simpa [hf.1] using hlen
    · let p := u.dropLast
      have hp : Present T p := present_dropLast hu
      have hup : TreeAdjacent T u p := ⟨hu, hp, Or.inl ⟨hu0, rfl⟩⟩
      have hadj : TreeAdjacent S (f ⟨u, hu⟩).1 (f ⟨p, hp⟩).1 :=
        (hf.2 ⟨u, hu⟩ ⟨p, hp⟩).mp hup
      have hdpos : 0 < d := by
        rw [← hlen]
        exact List.length_pos_of_ne_nil hu0
      have hplen : p.length = d - 1 := by
        simp only [p, List.length_dropLast, hlen]
      have hfp_len : (f ⟨p, hp⟩).1.length = d - 1 :=
        ih (d - 1) (by omega) T S f hf p hp hplen
      rcases hadj.2.2 with ⟨hfu_ne, hfu_drop⟩ | ⟨hfp_ne, hfp_drop⟩
      · have hdrop_len := congrArg List.length hfu_drop
        rw [List.length_dropLast] at hdrop_len
        have hpos : 0 < (f ⟨u, hu⟩).1.length := List.length_pos_of_ne_nil hfu_ne
        omega
      · have hdrop_len := congrArg List.length hfp_drop
        rw [List.length_dropLast] at hdrop_len
        have hpos : 0 < (f ⟨p, hp⟩).1.length := List.length_pos_of_ne_nil hfp_ne
        have hfu_len : (f ⟨u, hu⟩).1.length = d - 2 := by omega
        let w := (f ⟨u, hu⟩).1
        have hw : Present S w := (f ⟨u, hu⟩).2
        have hwlt : w.length < d := by
          simp only [w]
          omega
        have hgw := ih w.length hwlt S T f.symm (rootedIso_symm f hf) w hw rfl
        have hgw_eq : f.symm ⟨w, hw⟩ = ⟨u, hu⟩ := by
          simp [w]
        have hul : u.length = w.length := by
          simpa [hgw_eq] using hgw
        omega

/-- A rooted tree isomorphism preserves the depth of every present address. -/
lemma rootedIso_length_eq {T S : Tree}
    (f : {u : Address // Present T u} ≃ {u : Address // Present S u})
    (hf : IsRootedTreeIso f) (u : Address) (hu : Present T u) :
    (f ⟨u, hu⟩).1.length = u.length :=
  rootedIso_length_eq_aux u.length T S f hf u hu rfl

/-- A rooted automorphism of the plane realization preserving all genuine edge marks is the identity. -/
lemma rootedAutomorphism_fixed {n : ℕ} (hn : 1 ≤ n) (F : Factorization n)
    (f : {u : Address // Present (realizationTree F) u} ≃
      {u : Address // Present (realizationTree F) u})
    (hf : IsRootedTreeIso f)
    (hmarks : ∀ (u : Address) (hu : Present (realizationTree F) u), u ≠ [] →
      realizationMarks F 1 u = realizationMarks F 1 (f ⟨u, hu⟩).1)
    (u : Address) (hu : Present (realizationTree F) u) :
    (f ⟨u, hu⟩).1 = u := by
  let T := realizationTree F
  let P : Address → Prop := fun u => ∀ hu : Present T u, (f ⟨u, hu⟩).1 = u
  have hP : ∀ u, P u := by
    intro u
    induction u using List.reverseRecOn with
    | nil =>
        intro hu
        simpa using congrArg Subtype.val hf.1
    | append_singleton v j ih =>
        intro hu
        have hpres := (present_append_singleton_iff T v j).mp hu
        have hv : Present T v := hpres.1
        have hj1 : 1 ≤ j := hpres.2.1
        have hjle : j ≤ realizationOffspring F v := hpres.2.2
        have hfv : (f ⟨v, hv⟩).1 = v := ih hv
        have hfu_len : (f ⟨v ++ [j], hu⟩).1.length = (v ++ [j]).length :=
          rootedIso_length_eq f hf (v ++ [j]) hu
        have hadj : TreeAdjacent T (f ⟨v ++ [j], hu⟩).1 v := by
          have h1 : TreeAdjacent T (v ++ [j]) v := by
            refine ⟨hu, hv, Or.inl ?_⟩
            exact ⟨by simp, List.dropLast_concat⟩
          have h2 := (hf.2 ⟨v ++ [j], hu⟩ ⟨v, hv⟩).mp h1
          simpa [T, hfv] using h2
        let fu := (f ⟨v ++ [j], hu⟩).1
        have hfu_pres : Present T fu := (f ⟨v ++ [j], hu⟩).2
        have hfu_ne : fu ≠ [] := by
          intro h0
          have hroot : f (⟨v ++ [j], hu⟩ : {u : Address // Present T u}) =
              f ⟨[], present_nil T⟩ := by
            rw [hf.1]
            apply Subtype.ext
            exact h0
          have : (⟨v ++ [j], hu⟩ : {u : Address // Present T u}) =
              ⟨[], present_nil T⟩ := f.injective hroot
          simpa using congrArg Subtype.val this
        have hd : fu.dropLast = v := by
          rcases hadj.2.2 with ⟨hne, hdrop⟩ | ⟨hvne, hvdrop⟩
          · exact hdrop
          · have hdrop_len := congrArg List.length hvdrop
            rw [List.length_dropLast] at hdrop_len
            have hpos : 0 < v.length := List.length_pos_of_ne_nil hvne
            simp only [List.length_append, List.length_singleton] at hfu_len
            omega
        let k := fu.getLast hfu_ne
        have hfu_eq : fu = v ++ [k] := by
          have h := List.dropLast_append_getLast hfu_ne
          rw [hd] at h
          exact h.symm
        have hfp := (present_append_singleton_iff T v k).mp (hfu_eq ▸ hfu_pres)
        have hk1 : 1 ≤ k := hfp.2.1
        have hkle : k ≤ realizationOffspring F v := hfp.2.2
        have hmark_eq : realizationMarks F 1 (v ++ [j]) = realizationMarks F 1 (v ++ [k]) := by
          rw [← hfu_eq]
          exact hmarks (v ++ [j]) hu (by simp)
        by_cases hjk : j = k
        · rw [← hjk] at hfu_eq
          exact hfu_eq
        · exact (realizationMarks_children_ne hn F hv hj1 hk1 hjle hkle hjk hmark_eq).elim
  exact hP u hu

/-- Equality of two pointed EV shapes on the same realization forces equality of their vertex labels at every present address. -/
lemma pointedEVShape_label_eq {n : ℕ} (hn : 1 ≤ n) (F : Factorization n)
    {lab lab' : Address → VertexLabel}
    (h : pointedEVShape lab (realization F 1) =
      pointedEVShape lab' (realization F 1))
    {u : Address} (hu : Present (realizationTree F) u) :
    lab u = lab' u := by
  by_cases hu0 : u = []
  · subst u
    have hroot := congrArg PointedEVTree.rootLabel h
    simpa [pointedEVShape] using hroot
  · have hbody := congrArg PointedEVTree.body h
    dsimp only [pointedEVShape] at hbody
    rw [pointedShape_eq_iff] at hbody
    rcases hbody with ⟨f, hf, hmarks⟩
    have hpair := hmarks u hu hu0
    have hreal_all : ∀ (w : Address) (hw : Present (realizationTree F) w), w ≠ [] →
        realizationMarks F 1 w = realizationMarks F 1 (f ⟨w, hw⟩).1 := by
      intro w hw hw0
      exact congrArg Prod.fst (hmarks w hw hw0)
    have hfne : (f ⟨u, hu⟩).1 ≠ [] := by
      intro h0
      have hroot_eq : f (⟨u, hu⟩ : {w : Address // Present (realizationTree F) w}) =
          f ⟨[], present_nil (realizationTree F)⟩ := by
        apply Subtype.ext
        exact h0.trans (congrArg Subtype.val hf.1).symm
      have hu_eq : (⟨u, hu⟩ : {w : Address // Present (realizationTree F) w}) =
          ⟨[], present_nil (realizationTree F)⟩ := f.injective hroot_eq
      exact hu0 (congrArg Subtype.val hu_eq)
    have hlab := congrArg Prod.snd hpair
    simp only [hu0, ↓reduceIte, hfne] at hlab
    have hfix := rootedAutomorphism_fixed hn F f hf hreal_all u hu
    exact hlab.trans (congrArg lab' hfix)

/-- If `find?` on `List.range l` returns `i < k`, it returns the same value on `List.range k`. -/
lemma list_find?_range_prefix_some {p : ℕ → Bool} {l k i : ℕ}
    (h : (List.range l).find? p = some i) (hik : i < k) :
    (List.range k).find? p = some i := by
  rw [List.find?_eq_some_iff_getElem] at h ⊢
  rcases h with ⟨hpi, j, hjlt, hjeq, hmin⟩
  have hji : j = i := by simpa using hjeq
  subst j
  refine ⟨hpi, i, by simpa using hik, by simp, ?_⟩
  intro t ht
  have hmin' := hmin t (by simpa using ht)
  simpa using hmin'

/-- If `find?` on `List.range l` returns `i ≥ k`, then `find?` on `List.range k` is `none`. -/
lemma list_find?_range_prefix_none {p : ℕ → Bool} {l k i : ℕ}
    (h : (List.range l).find? p = some i) (hki : k ≤ i) :
    (List.range k).find? p = none := by
  rw [List.find?_eq_none]
  intro x hx
  have hxlt : x < k := by simpa using (List.mem_range.mp hx)
  rw [List.find?_eq_some_iff_getElem] at h
  rcases h with ⟨hpi, j, hjlt, hjeq, hmin⟩
  have hji : j = i := by simpa using hjeq
  subst j
  intro hpx
  have hxlti : x < i := lt_of_lt_of_le hxlt hki
  have hcontra := hmin x (by simpa using hxlti)
  simp only [List.getElem_range] at hcontra
  simp [hpx] at hcontra

/-- Truncating the budget of `findLabel` keeps labels at most the new budget and drops the others. -/
lemma findLabel_trunc {x : EdgeMarkedTree ℝ} {u : Address} {k l m : ℕ}
    (h : findLabel l x u = some (m : ℤ)) :
    findLabel k x u = if m ≤ k then some (m : ℤ) else none := by
  classical
  let p : ℕ → Bool := fun i => decide ((findStep x)^[i] [] = u)
  have hmap : ((List.range l).find? p).bind (fun a : ℕ => some ((a : ℤ) + 1)) =
      some (m : ℤ) := by
    simpa [findLabel, p] using h
  rw [Option.bind_eq_some_iff] at hmap
  rcases hmap with ⟨i, hfind, hsome⟩
  have him_z : (i : ℤ) + 1 = (m : ℤ) := Option.some.inj hsome
  have him : i + 1 = m := by exact_mod_cast him_z
  by_cases hmk : m ≤ k
  · simp only [hmk, ↓reduceIte]
    have hik : i < k := by omega
    have hfindk := list_find?_range_prefix_some hfind hik
    simp only [findLabel]
    rw [hfindk]
    simp [him_z]
  · simp only [hmk, ↓reduceIte]
    have hki : k ≤ i := by omega
    have hfindk := list_find?_range_prefix_none hfind hki
    simp only [findLabel]
    rw [hfindk]
    simp

/-- Truncating the budget of `ofindLabel` keeps labels of magnitude at most the new budget and drops the others. -/
lemma ofindLabel_trunc {x : EdgeMarkedTree ℝ} {u : Address} {k l r : ℕ}
    (h : ofindLabel l x u = some (-(r : ℤ))) :
    ofindLabel k x u = if r ≤ k then some (-(r : ℤ)) else none := by
  classical
  let p : ℕ → Bool := fun i => decide ((ofindStep x)^[i + 1] [] = u)
  have hmap : ((List.range (l + 1)).find? p).bind (fun a : ℕ => some (-(a : ℤ))) =
      some (-(r : ℤ)) := by
    simpa [ofindLabel, p] using h
  rw [Option.bind_eq_some_iff] at hmap
  rcases hmap with ⟨i, hfind, hsome⟩
  have hneg : -((i : ℤ)) = -((r : ℤ)) := Option.some.inj hsome
  have hir_z : (i : ℤ) = (r : ℤ) := by omega
  have hir : i = r := by exact_mod_cast hir_z
  subst i
  by_cases hrk : r ≤ k
  · simp only [hrk, ↓reduceIte]
    have hrlt : r < k + 1 := Nat.lt_succ_of_le hrk
    have hfindk := list_find?_range_prefix_some hfind hrlt
    simp only [ofindLabel]
    rw [hfindk]
    simp
  · simp only [hrk, ↓reduceIte]
    have hkr : k + 1 ≤ r := by omega
    have hfindk := list_find?_range_prefix_none hfind hkr
    simp only [ofindLabel]
    rw [hfindk]
    simp

/-- Lemma 2.6 identifies the `n`-budget Find label of a present address with its paper point label. -/
lemma findLabel_n_pointAt {n : ℕ} (hn : 1 ≤ n)
    (lemma_2_6 : ∀ (n : ℕ) (_hn : 1 ≤ n) (F : Factorization n),
      pointedEVShape (findLabel n (realization F 1)) (realization F 1) = labelledTree F 1)
    (F : Factorization n) {u : Address} (hu : Present (realizationTree F) u) :
    ∃ a : Fin n, pointAt F u = some a ∧
      findLabel n (realization F 1) u = some ((a.val + 1 : ℤ)) := by
  obtain ⟨a, p, hpa⟩ := present_vertexAt hn F hu
  have hpoint : pointAt F u = some a := by simp [pointAt, hpa]
  refine ⟨a, hpoint, ?_⟩
  have hshape : pointedEVShape (findLabel n (realization F 1)) (realization F 1) =
      pointedEVShape (addressLabel F (fun a => (a.val + 1 : ℤ))) (realization F 1) := by
    simpa [labelledTree] using lemma_2_6 n hn F
  have hlab := pointedEVShape_label_eq hn F hshape hu
  simpa [VertexLabel, addressLabel, hpoint] using hlab

/-- Lemma 2.8 identifies the `(n - 1)`-budget OFind label of a present address with its shifted paper point label. -/
lemma ofindLabel_pointAt {n : ℕ} (hn : 1 ≤ n)
    (lemma_2_8 : ∀ (n : ℕ) (_hn : 1 ≤ n) (F : Factorization n),
      pointedEVShape (ofindLabel (n - 1) (realization F 1)) (realization F 1) =
        pointedEVShape (addressLabel F fun a => (a.val + 1 : ℤ) - n) (realization F 1))
    (F : Factorization n) {u : Address} (hu : Present (realizationTree F) u) :
    ∃ a : Fin n, pointAt F u = some a ∧
      ofindLabel (n - 1) (realization F 1) u = some ((a.val + 1 : ℤ) - n) := by
  obtain ⟨a, p, hpa⟩ := present_vertexAt hn F hu
  have hpoint : pointAt F u = some a := by simp [pointAt, hpa]
  refine ⟨a, hpoint, ?_⟩
  have hlab := pointedEVShape_label_eq hn F (lemma_2_8 n hn F) hu
  simpa [VertexLabel, addressLabel, hpoint] using hlab

/-- The half-budget composite Find/OFind label equals the signed label at every present address. -/
lemma findOFindLabel_eq_signedLabel {n : ℕ} (hn : 1 ≤ n)
    (lemma_2_6 : ∀ (n : ℕ) (_hn : 1 ≤ n) (F : Factorization n),
      pointedEVShape (findLabel n (realization F 1)) (realization F 1) = labelledTree F 1)
    (lemma_2_8 : ∀ (n : ℕ) (_hn : 1 ≤ n) (F : Factorization n),
      pointedEVShape (ofindLabel (n - 1) (realization F 1)) (realization F 1) =
        pointedEVShape (addressLabel F fun a => (a.val + 1 : ℤ) - n) (realization F 1))
    (F : Factorization n) {u : Address} (hu : Present (realizationTree F) u) :
    findOFindLabel (n / 2) ((n - 1) / 2) (realization F 1) u =
      addressLabel F signedLabel u := by
  obtain ⟨a, hpoint, hfindn⟩ := findLabel_n_pointAt hn lemma_2_6 F hu
  obtain ⟨a', hpoint', hofindn⟩ := ofindLabel_pointAt hn lemma_2_8 F hu
  have haeq : a = a' := Option.some.inj (hpoint.symm.trans hpoint')
  subst a'
  let k := n / 2
  let k' := (n - 1) / 2
  let m := a.val + 1
  let r := n - m
  have hm_le : m ≤ n := Nat.succ_le_of_lt a.isLt
  have hz : (a.val + 1 : ℤ) - n = -((n - (a.val + 1) : ℕ) : ℤ) := by omega
  have hzr : (a.val + 1 : ℤ) - n = -(r : ℤ) := by
    simp only [r, m]
    exact hz
  have hofindn' : ofindLabel (n - 1) (realization F 1) u = some (-(r : ℤ)) := by
    simpa [hzr] using hofindn
  have hfindk : findLabel k (realization F 1) u =
      if m ≤ k then some (m : ℤ) else none := by
    simpa [k, m] using findLabel_trunc hfindn
  have hofindk : ofindLabel k' (realization F 1) u =
      if r ≤ k' then some (-(r : ℤ)) else none := by
    simpa [k', r] using ofindLabel_trunc hofindn'
  have hkk' : k + k' = n - 1 := by
    simp only [k, k']
    omega
  have hrhs : addressLabel F signedLabel u = some (signedLabel a) := by
    simp [VertexLabel, addressLabel, hpoint]
  rw [hrhs]
  by_cases hmk : m ≤ k
  · have hrk' : ¬ r ≤ k' := by
      simp only [r, m]
      omega
    have hfk : findLabel k (realization F 1) u = some (m : ℤ) := by
      simpa [hmk] using hfindk
    have hok : ofindLabel k' (realization F 1) u = none := by
      simpa [hrk'] using hofindk
    have hsigned : signedLabel a = (m : ℤ) := by
      unfold signedLabel
      have hle : a.val + 1 ≤ n / 2 := by simpa [m, k] using hmk
      simp [hle, m]
    rw [hsigned]
    unfold findOFindLabel
    rw [hfk, hok]
    simp
  · have hrk' : r ≤ k' := by
      simp only [r, m]
      omega
    have hfk : findLabel k (realization F 1) u = none := by
      simpa [hmk] using hfindk
    have hok : ofindLabel k' (realization F 1) u = some (-(r : ℤ)) := by
      simpa [hrk'] using hofindk
    have hsigned : signedLabel a = -((r : ℕ) : ℤ) := by
      have hnot : ¬ a.val + 1 ≤ n / 2 := by
        simpa [m, k] using hmk
      have hz2 : (a.val + 1 : ℤ) - n = -(r : ℤ) := by
        unfold r
        exact hz
      simp only [signedLabel, hnot, ↓reduceIte]
      exact hz2
    rw [hsigned]
    unfold findOFindLabel
    rw [hfk, hok]
    simp

/-- Conditional proof of Corollary 2.9 (`cor:Find`): assuming Lemmas 2.6 and 2.8, composing the
half-budget Find and OFind explorations yields the signed tree of the factorization. -/
theorem corollary_2_9_of
    (lemma_2_6 : ∀ (n : ℕ) (_hn : 1 ≤ n) (F : Factorization n),
      pointedEVShape (findLabel n (realization F 1)) (realization F 1) = labelledTree F 1)
    (lemma_2_8 : ∀ (n : ℕ) (_hn : 1 ≤ n) (F : Factorization n),
      pointedEVShape (ofindLabel (n - 1) (realization F 1)) (realization F 1) =
        pointedEVShape (addressLabel F fun a => (a.val + 1 : ℤ) - n) (realization F 1))
    (n : ℕ) (_hn : 1 ≤ n) (F : Factorization n) :
    signedTree F 1 = pointedFindOFind (n / 2) ((n - 1) / 2) (edgeTree F 1) := by
  let x := realization F 1
  have hlabel : ∀ (u : Address) (hu : Present (realizationTree F) u),
      findOFindLabel (n / 2) ((n - 1) / 2) x u = addressLabel F signedLabel u :=
    fun u hu => findOFindLabel_eq_signedLabel _hn lemma_2_6 lemma_2_8 F hu
  change pointedEVShape (addressLabel F signedLabel) x =
    pointedFindOFind (n / 2) ((n - 1) / 2) (pointedShape x)
  rw [pointedFindOFind_shape]
  apply PointedEVTree.ext
  · change addressLabel F signedLabel [] =
      findOFindLabel (n / 2) ((n - 1) / 2) x []
    exact (hlabel [] (present_nil (realizationTree F))).symm
  · change pointedShape (x.1, fun u => (x.2 u, if u = [] then none else addressLabel F signedLabel u)) =
      pointedShape (x.1, fun u => (x.2 u,
        if u = [] then none else findOFindLabel (n / 2) ((n - 1) / 2) x u))
    apply (pointedShape_eq_iff _ _).mpr
    refine ⟨Equiv.refl _, ⟨rfl, fun _ _ => Iff.rfl⟩, ?_⟩
    intro u hu hne
    apply Prod.ext
    · rfl
    · change (if u = [] then none else addressLabel F signedLabel u) =
        (if u = [] then none else findOFindLabel (n / 2) ((n - 1) / 2) x u)
      simp only [hne, ↓reduceIte]
      exact (hlabel u hu).symm

end MinimalFactorizationTrajectories.Proofs.Corollary29
