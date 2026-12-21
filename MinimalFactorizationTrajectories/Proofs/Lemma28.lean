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
# Proof of Lemma 2.8

Helper module of the proof node; the statement is in `MinimalFactorizationTrajectories.Statements`.

We identify the plane realization `realization F 1` of the tree of a minimal factorization `F`
with the graph `factorizationGraph F`, and prove that the greedy `OFind` sweep from the point
`a` ends at `(finRotate n).symm a`. Iterating from the root gives the reverse cyclic order
`n, n - 1, ..., 1`, hence the vertex labels `(a + 1) - n`.
-/

@[expose] public section

open BGW BGW.LocallyFinite BGW.Spine
open MinimalFactorizationTrajectories
open BGW.Combinatorics BGW.Combinatorics.NonCrossing

namespace MinimalFactorizationTrajectories.Proofs.Lemma28
/-! ## Stage 1: basic minimal factorization facts -/

section Stage1
variable {n : ℕ}

/-- The ordered transposition tree underlying a minimal factorization of an `n`-cycle, for `n ≥ 2`. -/
noncomputable def orderedTreeOfFactorization (F : Factorization n) (hn : 2 ≤ n) :
    OrderedTranspositionTree n := by
  classical
  let e := (nonempty_sigmaMinimalFactorizationEquiv_orderedTranspositionTree (k := n) hn).some
  let σ : {σ : Equiv.Perm (Fin n) // σ.cycleType = {n}} :=
    ⟨finRotate n, cycleType_finRotate_of_le hn⟩
  exact e.1 ⟨σ, F⟩

lemma orderedTreeOfFactorization_list (F : Factorization n) (hn : 2 ≤ n) :
    (orderedTreeOfFactorization F hn).1.1 = F.1.1 := by
  classical
  unfold orderedTreeOfFactorization
  exact (nonempty_sigmaMinimalFactorizationEquiv_orderedTranspositionTree (k := n) hn).some.2
    ⟨⟨finRotate n, cycleType_finRotate_of_le hn⟩, F⟩

/-- The transposition graph of a minimal factorization of a long cycle is a tree. -/
lemma factorizationGraph_isTree (F : Factorization n) (hn : 2 ≤ n) :
    (factorizationGraph F).IsTree := by
  have hlist := orderedTreeOfFactorization_list F hn
  have htree := (orderedTreeOfFactorization F hn).2.2
  change (transpositionGraph (orderedTreeOfFactorization F hn).1.1).IsTree at htree
  rw [hlist] at htree
  exact htree

lemma factorization_swaps (F : Factorization n) :
    ∀ τ ∈ F.1.1, τ.IsSwap := F.2.1

lemma factorization_length_ge2 (F : Factorization n) (hn : 2 ≤ n) :
    F.1.1.length = n - 1 := by
  have hlist := orderedTreeOfFactorization_list F hn
  have hlen := (orderedTreeOfFactorization F hn).1.2
  rw [hlist] at hlen
  simpa using hlen

noncomputable def sym2Swap {n : ℕ} : Sym2 (Fin n) → Equiv.Perm (Fin n) :=
  Sym2.lift ⟨fun i j => Equiv.swap i j, fun i j => Equiv.swap_comm i j⟩

lemma sym2Swap_mk {n : ℕ} (i j : Fin n) : sym2Swap s(i, j) = Equiv.swap i j := rfl

lemma sym2Swap_inj_on_nonDiag {n : ℕ} {e d : Sym2 (Fin n)}
    (he : ¬ e.IsDiag) (hd : ¬ d.IsDiag) (h : sym2Swap e = sym2Swap d) : e = d := by
  induction e using Sym2.ind with
  | _ a b =>
    induction d using Sym2.ind with
    | _ c e =>
      rw [Sym2.mk_isDiag_iff] at he hd
      simp only [sym2Swap_mk] at h
      have ha' : Equiv.swap c e a = b := by
        rw [← h, Equiv.swap_apply_left]
      have hc : a = c ∨ a = e := by
        by_contra hcon
        rw [Equiv.swap_apply_of_ne_of_ne (by tauto) (by tauto)] at ha'
        exact he ha'
      rcases hc with rfl | rfl
      · have hb : b = e := by
          rw [Equiv.swap_apply_left] at ha'
          exact ha'.symm
        subst hb; rfl
      · have hb : b = c := by
          rw [Equiv.swap_apply_right] at ha'
          exact ha'.symm
        subst hb
        exact Sym2.eq_swap

/-- The transpositions of a minimal factorization of a long cycle are pairwise distinct. -/
lemma factorization_nodup (F : Factorization n) (hn : 2 ≤ n) :
    F.1.1.Nodup := by
  classical
  let l := F.1.1
  let G := factorizationGraph F
  have htree : G.IsTree := factorizationGraph_isTree F hn
  have hcard : G.edgeFinset.card = l.length := by
    have hc := htree.card_edgeFinset
    simp only [Fintype.card_fin] at hc
    rw [factorization_length_ge2 F hn]
    omega
  have himg_card : (G.edgeFinset.image sym2Swap).card = l.length := by
    rw [← hcard, Finset.card_image_of_injOn]
    intro e he d hd hed
    exact sym2Swap_inj_on_nonDiag (G.not_isDiag_of_mem_edgeFinset he)
      (G.not_isDiag_of_mem_edgeFinset hd) hed
  have hsubset1 : l.toFinset ⊆ G.edgeFinset.image sym2Swap := by
    intro τ hτ
    rw [List.mem_toFinset] at hτ
    have hswap : τ.IsSwap := F.2.1 τ hτ
    obtain ⟨a, b, hab, rfl⟩ := hswap
    rw [Finset.mem_image]
    refine ⟨s(a, b), ?_, sym2Swap_mk a b⟩
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
    exact (adj_transpositionGraph_iff l a b).mpr ⟨hab, hτ⟩
  have hsubset2 : G.edgeFinset.image sym2Swap ⊆ l.toFinset := by
    intro τ hτ
    rw [Finset.mem_image] at hτ
    obtain ⟨e, he, rfl⟩ := hτ
    induction e using Sym2.ind with
    | _ a b =>
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
      simp only [sym2Swap_mk]
      rw [List.mem_toFinset]
      exact (adj_transpositionGraph_iff l a b).mp he |>.2
  have hcard_l : l.toFinset.card = l.length := by
    rw [← himg_card, Finset.Subset.antisymm hsubset1 hsubset2]
  have hnodup_multiset : (l : Multiset (Equiv.Perm (Fin n))).Nodup := by
    rw [← Multiset.toFinset_card_eq_card_iff_nodup]
    simpa using hcard_l
  exact hnodup_multiset

lemma transposition_eq_getElem (F : Factorization n) (hn : 2 ≤ n) {j : ℕ}
    (hj1 : 1 ≤ j) (hj2 : j ≤ n - 1) :
    transposition F j = F.1.1[j - 1]'(by rw [factorization_length_ge2 F hn]; omega) := by
  unfold transposition
  have hj0 : j ≠ 0 := by omega
  simp only [hj0, ite_false]
  rw [List.getD_eq_getElem _ _ (by rw [factorization_length_ge2 F hn]; omega)]

lemma transposition_inj_on_range (F : Factorization n) (hn : 2 ≤ n) {j k : ℕ}
    (hj1 : 1 ≤ j) (hj2 : j ≤ n - 1) (hk1 : 1 ≤ k) (hk2 : k ≤ n - 1)
    (h : transposition F j = transposition F k) : j = k := by
  have hnd := factorization_nodup F hn
  rw [transposition_eq_getElem F hn hj1 hj2, transposition_eq_getElem F hn hk1 hk2] at h
  have hlen := factorization_length_ge2 F hn
  have h1 : j - 1 < F.1.1.length := by omega
  have h2 : k - 1 < F.1.1.length := by omega
  have := hnd.getElem_inj_iff (i := j - 1) (j := k - 1) (hi := h1) (hj := h2) |>.mp h
  omega

lemma edgeTime_eq_of (F : Factorization n) (hn : 2 ≤ n) {a b : Fin n} {j : ℕ}
    (hj1 : 1 ≤ j) (hj2 : j ≤ n - 1) (hswap : transposition F j = Equiv.swap a b) :
    edgeTime F a b = j := by
  unfold edgeTime
  let S : Set ℕ := {j : ℕ | 1 ≤ j ∧ j ≤ n - 1 ∧ transposition F j = Equiv.swap a b}
  have hne : S.Nonempty := ⟨j, hj1, hj2, hswap⟩
  have hmem := Nat.sInf_mem hne
  have hs_eq : sInf S = j := by
    apply transposition_inj_on_range F hn hmem.1 hmem.2.1 hj1 hj2
    exact hmem.2.2.trans hswap.symm
  exact hs_eq

lemma edgeTime_mem_of_adj (F : Factorization n) (hn : 2 ≤ n) {a b : Fin n}
    (hadj : (factorizationGraph F).Adj a b) :
    1 ≤ edgeTime F a b ∧ edgeTime F a b ≤ n - 1 ∧
      transposition F (edgeTime F a b) = Equiv.swap a b := by
  have hmem : Equiv.swap a b ∈ F.1.1 := (adj_transpositionGraph_iff F.1.1 a b).mp hadj |>.2
  obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hmem
  have hlen := factorization_length_ge2 F hn
  have hj1 : 1 ≤ i + 1 := by omega
  have hj2 : i + 1 ≤ n - 1 := by omega
  have hτ : transposition F (i + 1) = Equiv.swap a b := by
    rw [transposition_eq_getElem F hn hj1 hj2]
    simpa using hget
  have heq := edgeTime_eq_of F hn hj1 hj2 hτ
  rw [heq]
  exact ⟨hj1, hj2, hτ⟩

lemma factorizationGraph_adj_iff (F : Factorization n) (hn : 2 ≤ n) (a b : Fin n) :
    (factorizationGraph F).Adj a b ↔
      a ≠ b ∧ ∃ j, 1 ≤ j ∧ j ≤ n - 1 ∧ transposition F j = Equiv.swap a b := by
  constructor
  · intro h
    refine ⟨h.1, ?_⟩
    obtain ⟨h1, h2, h3⟩ := edgeTime_mem_of_adj F hn h
    exact ⟨edgeTime F a b, h1, h2, h3⟩
  · rintro ⟨hab, j, hj1, hj2, hτ⟩
    rw [factorizationGraph, adj_transpositionGraph_iff]
    refine ⟨hab, ?_⟩
    rw [transposition_eq_getElem F hn hj1 hj2] at hτ
    have hlen := factorization_length_ge2 F hn
    have hlt : j - 1 < F.1.1.length := by omega
    rw [← hτ]
    exact List.getElem_mem hlt

lemma edgeTime_comm (F : Factorization n) (a b : Fin n) :
    edgeTime F a b = edgeTime F b a := by
  simp only [edgeTime, Equiv.swap_comm]

end Stage1

/-! ## Tree distance lemmas -/

section TreeLemmas
variable {V : Type*} {G : SimpleGraph V}

lemma dist_le_of_mem_support [DecidableEq V] {r v x : V} (p : G.Walk r v)
    (h : x ∈ p.support) : G.dist r x ≤ p.length := by
  have h1 : G.dist r x ≤ (p.takeUntil x h).length := SimpleGraph.dist_le _
  have h2 : (p.takeUntil x h).length ≤ p.length := SimpleGraph.Walk.length_takeUntil_le_length p h
  omega

lemma tree_eq_of_adj_of_dist_eq [DecidableEq V] (hG : G.IsTree) {r v q w : V}
    (hvq : G.Adj v q) (hvw : G.Adj v w)
    (hq : G.dist r q + 1 = G.dist r v) (hw : G.dist r w + 1 = G.dist r v) : q = w := by
  classical
  by_contra hne
  obtain ⟨pq, hpq, hpqlen⟩ := hG.connected.exists_path_of_dist r q
  obtain ⟨pw, hpw, hpwlen⟩ := hG.connected.exists_path_of_dist r w
  have hvq' : v ∉ pq.support := by
    intro hmem
    have hle := dist_le_of_mem_support pq hmem
    omega
  have hvw' : v ∉ pw.support := by
    intro hmem
    have hle := dist_le_of_mem_support pw hmem
    omega
  let P : G.Walk r v := pq.concat hvq.symm
  let Q : G.Walk r v := pw.concat hvw.symm
  have hP : P.IsPath := hpq.concat hvq' hvq.symm
  have hQ : Q.IsPath := hpw.concat hvw' hvw.symm
  have hPQ : P = Q := (hG.existsUnique_path r v).unique hP hQ
  have hpen : P.penultimate = Q.penultimate := congrArg SimpleGraph.Walk.penultimate hPQ
  simp only [P, Q, SimpleGraph.Walk.penultimate_concat] at hpen
  exact hne hpen

lemma tree_dist_other [DecidableEq V] (hG : G.IsTree) {r v q w : V}
    (hvq : G.Adj v q) (hdq : G.dist r q + 1 = G.dist r v)
    (hvw : G.Adj v w) (hne : w ≠ q) : G.dist r w = G.dist r v + 1 := by
  classical
  rcases hG.dist_eq_dist_add_one_of_adj r hvw with h | h
  · have hw : G.dist r w + 1 = G.dist r v := by omega
    exact absurd (tree_eq_of_adj_of_dist_eq hG hvq hvw hdq hw) (fun heq => hne heq.symm)
  · exact h

end TreeLemmas

/-! ## Stage 2: realization exploration -/

section Stage2
variable {n : ℕ}

lemma mem_childList (F : Factorization n) (v : Fin n) (p : Option (Fin n)) (w : Fin n) :
    w ∈ childList F v p ↔ (factorizationGraph F).Adj v w ∧ some w ≠ p := by
  classical
  unfold childList
  rw [Finset.mem_sort]
  simp [Finset.mem_filter]

lemma childList_nodup (F : Factorization n) (v : Fin n) (p : Option (Fin n)) :
    (childList F v p).Nodup := by
  classical
  unfold childList
  exact Finset.sort_nodup _ _

lemma vertexAt_nil (F : Factorization n) (hn : 1 ≤ n) :
    vertexAt F [] = some (⟨0, by omega⟩, none) := by
  simp [vertexAt, Nat.pos_of_ne_zero (by omega : n ≠ 0)]

lemma vertexAt_append_single (F : Factorization n) (u : Address) (j : ℕ) :
    vertexAt F (u ++ [j]) = addressStep F (vertexAt F u) j := by
  simp [vertexAt, List.foldl_append]

lemma vertexAt_append_single_some (F : Factorization n) {u : Address} {j : ℕ}
    {v' : Fin n} {p' : Option (Fin n)} (hu : vertexAt F u = some (v', p'))
    (hj1 : 1 ≤ j) (hjlen : j ≤ (childList F v' p').length) :
    vertexAt F (u ++ [j]) =
      some ((childList F v' p')[j - 1]'(by omega), some v') := by
  rw [vertexAt_append_single, hu]
  have hj0 : j ≠ 0 := by omega
  have hlen : j - 1 < (childList F v' p').length := by omega
  simp [addressStep, hj0, List.getElem?_eq_getElem hlen]

lemma vertexAt_append_single_eq_some (F : Factorization n) {u : Address} {j : ℕ}
    {v : Fin n} {q : Option (Fin n)}
    (h : vertexAt F (u ++ [j]) = some (v, q)) :
    ∃ v' p', vertexAt F u = some (v', p') ∧ q = some v' ∧ 1 ≤ j ∧
      j ≤ (childList F v' p').length ∧
      ∃ (hj : j - 1 < (childList F v' p').length),
        (childList F v' p')[j - 1] = v := by
  rw [vertexAt_append_single] at h
  cases hu : vertexAt F u with
  | none => simp [hu, addressStep] at h
  | some vp =>
    obtain ⟨v', p'⟩ := vp
    rw [hu] at h
    unfold addressStep at h
    by_cases hj0 : j = 0
    · simp [hj0] at h
    · simp only [hj0, ite_false] at h
      have hj1 : 1 ≤ j := by omega
      cases hget : (childList F v' p')[j - 1]? with
      | none => simp [hget] at h
      | some w =>
        simp only [hget, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨hv, hq⟩ := h
        have hlt : j - 1 < (childList F v' p').length := by
          by_contra hge
          have : (childList F v' p')[j - 1]? = none := List.getElem?_eq_none_iff.mpr (by omega)
          simp [this] at hget
        refine ⟨v', p', rfl, hq.symm, hj1, by omega, hlt, ?_⟩
        rw [List.getElem?_eq_getElem hlt] at hget
        injection hget with heq
        exact heq.trans hv

lemma present_append_single (T : Tree) (u : Address) (j : ℕ) :
    Present T (u ++ [j]) ↔ Present T u ∧ 1 ≤ j ∧ j ≤ T.val u := by
  induction u generalizing T with
  | nil =>
    simp [Present, degree]
  | cons k rest ih =>
    have h := ih (child T k)
    simp only [Present, List.cons_append]
    rw [h]
    simp only [child_offspring]
    constructor
    · rintro ⟨hk1, hk2, hrest⟩
      exact ⟨⟨hk1, hk2, hrest.1⟩, hrest.2.1, hrest.2.2⟩
    · rintro ⟨⟨hk1, hk2, hrest⟩, hj1, hj2⟩
      exact ⟨hk1, hk2, hrest, hj1, hj2⟩

/-- Present addresses of the plane realization are exactly the successoresses of `vertexAt`. -/
lemma present_realization_iff (F : Factorization n) (hn : 1 ≤ n) (u : Address) :
    Present (realizationTree F) u ↔ ∃ v p, vertexAt F u = some (v, p) := by
  induction u using List.reverseRecOn with
  | nil =>
    simp [realizationTree, vertexAt_nil F hn]
  | append_singleton u j ih =>
    rw [present_append_single]
    have hval : (realizationTree F).val u = realizationOffspring F u := rfl
    rw [hval]
    unfold realizationOffspring
    rw [ih]
    constructor
    · rintro ⟨⟨v', p', hu⟩, hj1, hj2⟩
      rw [hu] at hj2
      simp only at hj2
      exact ⟨_, _, vertexAt_append_single_some F hu hj1 hj2⟩
    · rintro ⟨v, q, hsome⟩
      obtain ⟨v', p', hu, hq, hj1, hjlen, hlt, hget⟩ :=
        vertexAt_append_single_eq_some F hsome
      refine ⟨⟨v', p', hu⟩, hj1, ?_⟩
      rw [hu]
      simpa using hjlen

lemma vertexAt_invariant (F : Factorization n) (hn : 2 ≤ n) (u : Address)
    {v : Fin n} {p : Option (Fin n)} (hu : vertexAt F u = some (v, p)) :
    (factorizationGraph F).dist (⟨0, by omega⟩ : Fin n) v = u.length ∧
      ((u = [] ∧ p = none ∧ v = (⟨0, by omega⟩ : Fin n)) ∨
        (∃ q, p = some q ∧ (factorizationGraph F).Adj v q ∧
          (factorizationGraph F).dist (⟨0, by omega⟩ : Fin n) q + 1 =
            (factorizationGraph F).dist (⟨0, by omega⟩ : Fin n) v)) := by
  classical
  have htree : (factorizationGraph F).IsTree := factorizationGraph_isTree F hn
  induction u using List.reverseRecOn generalizing v p with
  | nil =>
    rw [vertexAt_nil F (by omega)] at hu
    simp only [Option.some.injEq, Prod.mk.injEq] at hu
    obtain ⟨rfl, rfl⟩ := hu
    simp
  | append_singleton u j ih =>
    obtain ⟨v', p', hu', hq, hj1, hjlen, hlt, hget⟩ :=
      vertexAt_append_single_eq_some F hu
    subst hq
    obtain ⟨hdist, hcase⟩ := ih hu'
    have hlen : (u ++ [j]).length = u.length + 1 := by simp
    rw [hlen]
    have hmem : v ∈ childList F v' p' := by
      rw [← hget]
      exact List.getElem_mem hlt
    have hadj_vv' : (factorizationGraph F).Adj v' v :=
      (mem_childList F v' p' v).mp hmem |>.1
    have hsome_ne : some v ≠ p' := (mem_childList F v' p' v).mp hmem |>.2
    have hdist_v : (factorizationGraph F).dist (⟨0, by omega⟩ : Fin n) v = u.length + 1 := by
      rcases hcase with ⟨rfl, rfl, rfl⟩ | ⟨q, rfl, hadj_q, hdq⟩
      · have h1 : (factorizationGraph F).dist (⟨0, by omega⟩ : Fin n) v = 1 := by
          rw [SimpleGraph.dist_eq_one_iff_adj]
          exact hadj_vv'
        omega
      · have hne : v ≠ q := by
          intro hEq
          subst hEq
          exact hsome_ne rfl
        have h2 := tree_dist_other htree (r := (⟨0, by omega⟩ : Fin n)) hadj_q hdq hadj_vv' hne
        omega
    refine ⟨hdist_v, Or.inr ⟨v', rfl, hadj_vv'.symm, ?_⟩⟩
    omega


lemma exists_vertexAt (F : Factorization n) (hn : 2 ≤ n) (v : Fin n) :
    ∃ u p, vertexAt F u = some (v, p) := by
  classical
  have htree : (factorizationGraph F).IsTree := factorizationGraph_isTree F hn
  let r : Fin n := ⟨0, by omega⟩
  have hmain : ∀ d : ℕ, ∀ w : Fin n, (factorizationGraph F).dist r w = d →
      ∃ u p, vertexAt F u = some (w, p) := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro w hdw
      rcases Nat.eq_zero_or_pos d with rfl | hpos
      · have hwr : r = w := (htree.connected.dist_eq_zero_iff (u := r) (v := w)).mp hdw
        subst hwr
        exact ⟨[], none, vertexAt_nil F (by omega)⟩
      · obtain ⟨p, hp, hplen⟩ := htree.connected.exists_path_of_dist r w
        have hnil : ¬ p.Nil := by
          rw [SimpleGraph.Walk.not_nil_iff_lt_length]
          omega
        let q : Fin n := p.penultimate
        have hqv : (factorizationGraph F).Adj q w := p.adj_penultimate hnil
        have hdql : (factorizationGraph F).dist r q ≤ d - 1 := by
          have hle : (factorizationGraph F).dist r q ≤ p.dropLast.length :=
            SimpleGraph.dist_le p.dropLast
          have hdl : p.dropLast.length = p.length - 1 := SimpleGraph.Walk.length_dropLast p
          omega
        have hdq : (factorizationGraph F).dist r q = d - 1 := by
          rcases htree.dist_eq_dist_add_one_of_adj r hqv with h | h
          · omega
          · omega
        obtain ⟨u, p', hu⟩ := ih (d - 1) (by omega) q hdq
        have hv_child : w ∈ childList F q p' := by
          rw [mem_childList]
          refine ⟨hqv, ?_⟩
          intro hpeq
          cases p' with
          | none => simp at hpeq
          | some q' =>
            injection hpeq with hwq'
            subst hwq'
            have hinv := (vertexAt_invariant F hn u hu).2
            rcases hinv with ⟨rfl, hnone, _⟩ | ⟨q'', hsome, hadj, hdist'⟩
            · cases hnone
            · have hwq'' : w = q'' := by injection hsome
              subst hwq''
              have hdist'_r : (factorizationGraph F).dist r w + 1 =
                  (factorizationGraph F).dist r q := by simpa [r] using hdist'
              omega
        obtain ⟨k, hk, hget⟩ := List.getElem_of_mem hv_child
        refine ⟨u ++ [k + 1], some q, ?_⟩
        have hstep := vertexAt_append_single_some F hu (by omega : 1 ≤ k + 1)
          (by omega : k + 1 ≤ (childList F q p').length)
        simpa [hget] using hstep
  exact hmain ((factorizationGraph F).dist r v) v rfl

lemma exists_append_singleton_of_ne_nil {α : Type*} {l : List α} (h : l ≠ []) :
    ∃ a b, l = a ++ [b] := by
  cases l using List.reverseRecOn with
  | nil => exact absurd rfl h
  | append_singleton a b => exact ⟨a, b, rfl⟩

lemma vertexAt_eq_of_eq (F : Factorization n) (hn : 2 ≤ n) {u u' : Address}
    {v : Fin n} {p p' : Option (Fin n)}
    (hu : vertexAt F u = some (v, p)) (hu' : vertexAt F u' = some (v, p')) : u = u' := by
  classical
  have htree : (factorizationGraph F).IsTree := factorizationGraph_isTree F hn
  let r : Fin n := ⟨0, by omega⟩
  have hmain : ∀ d : ℕ, ∀ w : Fin n, (factorizationGraph F).dist r w = d →
      ∀ {u u' : Address} {p p' : Option (Fin n)},
        vertexAt F u = some (w, p) → vertexAt F u' = some (w, p') → u = u' := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro w hdw u u' p p' hu hu'
      have hdw_r : (factorizationGraph F).dist r w = d := hdw
      by_cases hd0 : d = 0
      · subst hd0
        have hcase1 := (vertexAt_invariant F hn u hu).2
        have hcase2 := (vertexAt_invariant F hn u' hu').2
        have hu_nil : u = [] := by
          rcases hcase1 with h | ⟨q, _, _, hdist⟩
          · exact h.1
          · exfalso
            have hdist_r : (factorizationGraph F).dist r q + 1 =
                (factorizationGraph F).dist r w := by simpa [r] using hdist
            omega
        have hu'_nil : u' = [] := by
          rcases hcase2 with h | ⟨q', _, _, hdist'⟩
          · exact h.1
          · exfalso
            have hdist_r : (factorizationGraph F).dist r q' + 1 =
                (factorizationGraph F).dist r w := by simpa [r] using hdist'
            omega
        rw [hu_nil, hu'_nil]
      · have hdpos : 0 < d := by omega
        have hcase1 := (vertexAt_invariant F hn u hu).2
        have hcase2 := (vertexAt_invariant F hn u' hu').2
        have hrw_ne : (factorizationGraph F).dist r w ≠ 0 := by omega
        rcases hcase1 with ⟨rfl, hnone, hroot⟩ | ⟨q, hpq, hadjq, hdq⟩
        · have : (factorizationGraph F).dist r w = 0 := by
            rw [hroot]; simp [r]
          exact absurd this hrw_ne
        rcases hcase2 with ⟨rfl, hnone, hroot⟩ | ⟨q', hpq', hadjq', hdq'⟩
        · have : (factorizationGraph F).dist r w = 0 := by
            rw [hroot]; simp [r]
          exact absurd this hrw_ne
        have hdq_r : (factorizationGraph F).dist r q + 1 = (factorizationGraph F).dist r w := by
          simpa [r] using hdq
        have hdq'_r : (factorizationGraph F).dist r q' + 1 = (factorizationGraph F).dist r w := by
          simpa [r] using hdq'
        have hqq' : q = q' := by
          apply tree_eq_of_adj_of_dist_eq htree (r := r) hadjq hadjq' ?_ ?_
          · simpa [r] using hdq_r
          · simpa [r] using hdq'_r
        subst q'
        have hune : u ≠ [] := by
          intro hnil
          rw [hnil] at hu
          rw [vertexAt_nil F (by omega : 1 ≤ n)] at hu
          simp only [Option.some.injEq, Prod.mk.injEq] at hu
          obtain ⟨h1, _⟩ := hu
          have : (⟨0, by omega⟩ : Fin n) = w := h1
          have hdist0 : (factorizationGraph F).dist r w = 0 := by
            rw [← this]; simp [r]
          exact hrw_ne hdist0
        have hu'ne : u' ≠ [] := by
          intro hnil
          rw [hnil] at hu'
          rw [vertexAt_nil F (by omega : 1 ≤ n)] at hu'
          simp only [Option.some.injEq, Prod.mk.injEq] at hu'
          obtain ⟨h1, _⟩ := hu'
          have : (⟨0, by omega⟩ : Fin n) = w := h1
          have hdist0 : (factorizationGraph F).dist r w = 0 := by
            rw [← this]; simp [r]
          exact hrw_ne hdist0
        obtain ⟨ub, j, rfl⟩ := exists_append_singleton_of_ne_nil hune
        obtain ⟨ub', j', rfl⟩ := exists_append_singleton_of_ne_nil hu'ne
        obtain ⟨v1, p1, hu1, hqv1, hj1, hjlen, hlt, hget⟩ :=
          vertexAt_append_single_eq_some F hu
        obtain ⟨v1', p1', hu1', hqv1', hj1', hjlen', hlt', hget'⟩ :=
          vertexAt_append_single_eq_some F hu'
        have hv1q : q = v1 := by
          have : some q = some v1 := by rw [← hpq]; exact hqv1
          exact Option.some.inj this
        have hv1q' : q = v1' := by
          have : some q = some v1' := by rw [← hpq']; exact hqv1'
          exact Option.some.inj this
        subst v1
        subst v1'
        have hdq_lt : (factorizationGraph F).dist r q = d - 1 := by
          omega
        have hub : ub = ub' := ih (d - 1) (by omega) q hdq_lt hu1 hu1'
        subst ub'
        have hp1eq : p1 = p1' := by
          have hp : some (q, p1) = some (q, p1') := hu1.symm.trans hu1'
          simp only [Option.some.injEq, Prod.mk.injEq] at hp
          exact hp.2
        subst p1'
        have hnodup := childList_nodup F q p1
        have hindex : j - 1 = j' - 1 :=
          hnodup.getElem_inj_iff (hi := hlt) (hj := hlt') |>.mp (hget.trans hget'.symm)
        have hj_eq : j = j' := by omega
        subst hj_eq
        rfl
  exact hmain ((factorizationGraph F).dist r v) v rfl hu hu'


/-- The unique present address of the point `v` in the plane realization. -/
noncomputable def addressOf (F : Factorization n) (hn : 2 ≤ n) (v : Fin n) : Address :=
  Classical.choose (exists_vertexAt F hn v)

lemma vertexAt_addressOf (F : Factorization n) (hn : 2 ≤ n) (v : Fin n) :
    ∃ p, vertexAt F (addressOf F hn v) = some (v, p) :=
  Classical.choose_spec (exists_vertexAt F hn v)

lemma present_addressOf (F : Factorization n) (hn : 2 ≤ n) (v : Fin n) :
    Present (realizationTree F) (addressOf F hn v) := by
  obtain ⟨p, hp⟩ := vertexAt_addressOf F hn v
  exact (present_realization_iff F (by omega) _).mpr ⟨v, p, hp⟩

lemma pointAt_addressOf (F : Factorization n) (hn : 2 ≤ n) (v : Fin n) :
    pointAt F (addressOf F hn v) = some v := by
  obtain ⟨p, hp⟩ := vertexAt_addressOf F hn v
  simp [pointAt, hp]

lemma pointAt_eq_some_iff (F : Factorization n) (u : Address) (v : Fin n) :
    pointAt F u = some v ↔ ∃ p, vertexAt F u = some (v, p) := by
  unfold pointAt
  cases vertexAt F u with
  | none => simp
  | some vp =>
    obtain ⟨a, b⟩ := vp
    simp

lemma addressOf_pointAt (F : Factorization n) (hn : 2 ≤ n) {u : Address} {v : Fin n}
    (hu : pointAt F u = some v) : u = addressOf F hn v := by
  obtain ⟨p, hp⟩ := (pointAt_eq_some_iff F u v).mp hu
  obtain ⟨p', hp'⟩ := vertexAt_addressOf F hn v
  exact vertexAt_eq_of_eq F hn hp hp'

lemma pointAt_inj (F : Factorization n) (hn : 2 ≤ n) {u u' : Address} {v : Fin n}
    (hu : pointAt F u = some v) (hu' : pointAt F u' = some v) : u = u' := by
  rw [addressOf_pointAt F hn hu, addressOf_pointAt F hn hu']

lemma addressOf_injective (F : Factorization n) (hn : 2 ≤ n) {v w : Fin n}
    (h : addressOf F hn v = addressOf F hn w) : v = w := by
  have hv := pointAt_addressOf F hn v
  have hw := pointAt_addressOf F hn w
  rw [h] at hv
  exact Option.some.inj (hv.symm.trans hw)

lemma addressOf_root (F : Factorization n) (hn : 2 ≤ n) :
    addressOf F hn (⟨0, by omega⟩ : Fin n) = [] := by
  symm
  apply addressOf_pointAt F hn
  simp only [pointAt, vertexAt_nil F (by omega), Option.map_some]

lemma exists_some_vertexAt_of_pointAt (F : Factorization n) {u : Address} {v : Fin n}
    (h : pointAt F u = some v) : ∃ p, vertexAt F u = some (v, p) :=
  (pointAt_eq_some_iff F u v).mp h

lemma dropLast_eq_addressOf_of_vertexAt (F : Factorization n) (hn : 2 ≤ n) {u : Address}
    {v : Fin n} {p : Fin n} (hu : vertexAt F u = some (v, some p)) :
    u ≠ [] ∧ u.dropLast = addressOf F hn p := by
  have hune : u ≠ [] := by
    intro hnil
    rw [hnil, vertexAt_nil F (by omega)] at hu
    simp at hu
  obtain ⟨ub, j, rfl⟩ := exists_append_singleton_of_ne_nil hune
  obtain ⟨v', p', hu', hqv', hj1, hjlen, hlt, hget⟩ :=
    vertexAt_append_single_eq_some F hu
  have hv'p : v' = p := (Option.some.inj hqv').symm
  subst hv'p
  refine ⟨by simp, ?_⟩
  simp only [List.dropLast_concat]
  apply addressOf_pointAt F hn
  simp [pointAt, hu']

lemma vertexAt_dropLast_of_vertexAt_some (F : Factorization n) (hn : 2 ≤ n)
    {u : Address} {v p : Fin n} (hu : vertexAt F u = some (v, some p)) :
    ∃ p', vertexAt F u.dropLast = some (p, p') := by
  obtain ⟨_, hdrop⟩ := dropLast_eq_addressOf_of_vertexAt F hn hu
  rw [hdrop]
  exact vertexAt_addressOf F hn p

lemma pointAt_dropLast_of_vertexAt_some (F : Factorization n) (hn : 2 ≤ n)
    {u : Address} {v p : Fin n} (hu : vertexAt F u = some (v, some p)) :
    pointAt F u.dropLast = some p := by
  obtain ⟨p', hp'⟩ := vertexAt_dropLast_of_vertexAt_some F hn hu
  simp [pointAt, hp']



lemma length_eq_dist_of_pointAt (F : Factorization n) (hn : 2 ≤ n) {u : Address} {v : Fin n}
    (h : pointAt F u = some v) :
    u.length = (factorizationGraph F).dist (⟨0, by omega⟩ : Fin n) v := by
  obtain ⟨p, hp⟩ := exists_some_vertexAt_of_pointAt F h
  exact (vertexAt_invariant F hn u hp).1.symm

lemma treeAdjacent_realization_iff (F : Factorization n) (hn : 2 ≤ n) {u v : Address}
    {a b : Fin n} (hua : pointAt F u = some a) (hvb : pointAt F v = some b) :
    TreeAdjacent (realizationTree F) u v ↔ (factorizationGraph F).Adj a b := by
  classical
  have htree : (factorizationGraph F).IsTree := factorizationGraph_isTree F hn
  have huP : Present (realizationTree F) u :=
    (present_realization_iff F (by omega) u).mpr
      (let ⟨p, hp⟩ := exists_some_vertexAt_of_pointAt F hua; ⟨a, p, hp⟩)
  have hvP : Present (realizationTree F) v :=
    (present_realization_iff F (by omega) v).mpr
      (let ⟨p, hp⟩ := exists_some_vertexAt_of_pointAt F hvb; ⟨b, p, hp⟩)
  constructor
  · rintro ⟨_, _, hrel⟩
    rcases hrel with ⟨hune, hdrop⟩ | ⟨hvne, hdrop⟩
    · obtain ⟨ub, j, rfl⟩ := exists_append_singleton_of_ne_nil hune
      have hubv : ub = v := by simpa using hdrop
      subst ub
      obtain ⟨q, hq⟩ := exists_some_vertexAt_of_pointAt F hua
      obtain ⟨v', p', hu', hqv', hj1, hjlen, hlt, hget⟩ :=
        vertexAt_append_single_eq_some F hq
      have hv'b : v' = b := by
        have : pointAt F v = some v' := by simp [pointAt, hu']
        exact Option.some.inj (this.symm.trans hvb)
      subst v'
      have hmem : a ∈ childList F b p' := by
        rw [← hget]
        exact List.getElem_mem hlt
      exact ((mem_childList F b p' a).mp hmem).1.symm
    · obtain ⟨vb, j, rfl⟩ := exists_append_singleton_of_ne_nil hvne
      have hvbu : vb = u := by simpa using hdrop
      subst vb
      obtain ⟨q, hq⟩ := exists_some_vertexAt_of_pointAt F hvb
      obtain ⟨v', p', hv', hqv', hj1, hjlen, hlt, hget⟩ :=
        vertexAt_append_single_eq_some F hq
      have hv'a : v' = a := by
        have : pointAt F u = some v' := by simp [pointAt, hv']
        exact Option.some.inj (this.symm.trans hua)
      subst v'
      have hmem : b ∈ childList F a p' := by
        rw [← hget]
        exact List.getElem_mem hlt
      exact ((mem_childList F a p' b).mp hmem).1
  · intro hadj
    have hne : a ≠ b := hadj.1
    have hlen_a : u.length = (factorizationGraph F).dist (⟨0, by omega⟩ : Fin n) a :=
      length_eq_dist_of_pointAt F hn hua
    have hlen_b : v.length = (factorizationGraph F).dist (⟨0, by omega⟩ : Fin n) b :=
      length_eq_dist_of_pointAt F hn hvb
    rcases htree.dist_eq_dist_add_one_of_adj (⟨0, by omega⟩ : Fin n) hadj with hd | hd
    · -- dist a = dist b + 1
      have hune : u ≠ [] := by
        intro hnil
        rw [hnil] at hlen_a
        simp at hlen_a
        omega
      obtain ⟨ub, j, rfl⟩ := exists_append_singleton_of_ne_nil hune
      have hub_len : ub.length = (factorizationGraph F).dist (⟨0, by omega⟩ : Fin n) b := by
        simp only [List.length_append, List.length_singleton] at hlen_a hd
        omega
      obtain ⟨q, hq⟩ := exists_some_vertexAt_of_pointAt F hua
      obtain ⟨v', p', hu', hqv', hj1, hjlen, hlt, hget⟩ :=
        vertexAt_append_single_eq_some F hq
      have hdist_v' : (factorizationGraph F).dist (⟨0, by omega⟩ : Fin n) v' + 1 =
          (factorizationGraph F).dist (⟨0, by omega⟩ : Fin n) a := by
        have hinv := (vertexAt_invariant F hn (ub ++ [j]) hq).2
        rcases hinv with ⟨hnil, hnone, _⟩ | ⟨q', hsome, hadj', hdist'⟩
        · simp at hnil
        · have hq' : v' = q' := Option.some.inj (hqv'.symm.trans hsome)
          subst q'
          exact hdist'
      have hv'b : v' = b := by
        apply tree_eq_of_adj_of_dist_eq htree (r := (⟨0, by omega⟩ : Fin n))
        · exact ((mem_childList F v' p' a).mp
            (by rw [← hget]; exact List.getElem_mem hlt)).1.symm
        · exact hadj
        · exact hdist_v'
        · omega
      subst v'
      have hpoint : pointAt F ub = some b := by simp [pointAt, hu']
      have hubv : ub = v := pointAt_inj F hn hpoint hvb
      subst ub
      refine ⟨huP, hvP, Or.inl ⟨by simp, ?_⟩⟩
      simp
    · -- dist b = dist a + 1
      have hvne : v ≠ [] := by
        intro hnil
        rw [hnil] at hlen_b
        simp at hlen_b
        omega
      obtain ⟨vb, j, rfl⟩ := exists_append_singleton_of_ne_nil hvne
      have hvb_len : vb.length = (factorizationGraph F).dist (⟨0, by omega⟩ : Fin n) a := by
        simp only [List.length_append, List.length_singleton] at hlen_b hd
        omega
      obtain ⟨q, hq⟩ := exists_some_vertexAt_of_pointAt F hvb
      obtain ⟨v', p', hu', hqv', hj1, hjlen, hlt, hget⟩ :=
        vertexAt_append_single_eq_some F hq
      have hdist_v' : (factorizationGraph F).dist (⟨0, by omega⟩ : Fin n) v' + 1 =
          (factorizationGraph F).dist (⟨0, by omega⟩ : Fin n) b := by
        have hinv := (vertexAt_invariant F hn (vb ++ [j]) hq).2
        rcases hinv with ⟨hnil, hnone, _⟩ | ⟨q', hsome, hadj', hdist'⟩
        · simp at hnil
        · have hq' : v' = q' := Option.some.inj (hqv'.symm.trans hsome)
          subst q'
          exact hdist'
      have hv'a : v' = a := by
        apply tree_eq_of_adj_of_dist_eq htree (r := (⟨0, by omega⟩ : Fin n))
        · exact ((mem_childList F v' p' b).mp
            (by rw [← hget]; exact List.getElem_mem hlt)).1.symm
        · exact hadj.symm
        · exact hdist_v'
        · omega
      subst v'
      have hpoint : pointAt F vb = some a := by simp [pointAt, hu']
      have hvbu : vb = u := pointAt_inj F hn hpoint hua
      subst vb
      refine ⟨huP, hvP, Or.inr ⟨by simp, ?_⟩⟩
      simp

lemma edgeLabel_realization_eq (F : Factorization n) {u v : Address}
    {a b : Fin n} (hua : pointAt F u = some a) (hvb : pointAt F v = some b)
    (h : TreeAdjacent (realizationTree F) u v) :
    edgeLabel (realization F 1) u v = (edgeTime F a b : ℝ) := by
  classical
  change (if TreeAdjacent (realizationTree F) u v then
      (if u ≠ [] ∧ v = List.dropLast u then realizationMarks F 1 u else realizationMarks F 1 v)
      else 0) = (edgeTime F a b : ℝ)
  rw [ite_eq_left h]
  have hrel := h.2.2
  by_cases hcase : u ≠ [] ∧ v = u.dropLast
  · rw [ite_eq_left hcase]
    have hune : u ≠ [] := hcase.1
    obtain ⟨ub, j, rfl⟩ := exists_append_singleton_of_ne_nil hune
    have hubv : ub = v := by simpa using hcase.2.symm
    subst ub
    obtain ⟨q, hq⟩ := exists_some_vertexAt_of_pointAt F hua
    obtain ⟨v', p', hu', hqv', hj1, hjlen, hlt, hget⟩ :=
      vertexAt_append_single_eq_some F hq
    have hv'b : v' = b := by
      have : pointAt F v = some v' := by simp [pointAt, hu']
      exact Option.some.inj (this.symm.trans hvb)
    subst v'
    rw [hqv'] at hq
    change realizationMarks F 1 (v ++ [j]) = (edgeTime F a b : ℝ)
    simp [realizationMarks, hq, edgeTime_comm]
  · rw [ite_eq_right hcase]
    have hcase' : v ≠ [] ∧ u = v.dropLast := by
      rcases hrel with hr | hr
      · exact absurd ⟨hr.1, hr.2.symm⟩ hcase
      · exact ⟨hr.1, hr.2.symm⟩
    have hvne : v ≠ [] := hcase'.1
    obtain ⟨vb, j, rfl⟩ := exists_append_singleton_of_ne_nil hvne
    have hvbu : vb = u := by simpa using hcase'.2.symm
    subst vb
    obtain ⟨q, hq⟩ := exists_some_vertexAt_of_pointAt F hvb
    obtain ⟨v', p', hv', hqv', hj1, hjlen, hlt, hget⟩ :=
      vertexAt_append_single_eq_some F hq
    have hv'a : v' = a := by
      have : pointAt F u = some v' := by simp [pointAt, hv']
      exact Option.some.inj (this.symm.trans hua)
    subst v'
    rw [hqv'] at hq
    change realizationMarks F 1 (u ++ [j]) = (edgeTime F a b : ℝ)
    simp [realizationMarks, hq]


/-! ## OFind determinism -/

def ofindEligible (x : EdgeMarkedTree ℝ) (b : Option ℝ) (u z : Address) : Prop :=
  TreeAdjacent x.1 u z ∧ ∀ r, b = some r → edgeLabel x u z < r

def ofindCandidate (x : EdgeMarkedTree ℝ) (b : Option ℝ) (u z : Address) : Prop :=
  ofindEligible x b u z ∧
    ∀ y, ofindEligible x b u y → edgeLabel x u y ≤ edgeLabel x u z

def ofindTrans (x : EdgeMarkedTree ℝ) :
    Option ℝ × Address → Option ℝ × Address → Prop :=
  fun s t => (∃! z : Address, ofindCandidate x s.1 s.2 z) ∧
    ofindCandidate x s.1 s.2 t.2 ∧ t.1 = some (edgeLabel x s.2 t.2)

lemma ofindReaches_iff' (x : EdgeMarkedTree ℝ) (v w : Address) :
    OFindReaches x v w ↔
      ∃ b : Option ℝ, Relation.ReflTransGen (ofindTrans x) (none, v) (b, w) ∧
        Present x.1 w ∧ ∀ z : Address, ¬ ofindEligible x b w z := by
  rw [ofindReaches_iff]
  rfl

lemma reflTransGen_det_terminal {α : Type*} {T : α → α → Prop}
    (hdet : ∀ s t1 t2, T s t1 → T s t2 → t1 = t2)
    {s0 t1 t2 : α} (h1 : Relation.ReflTransGen T s0 t1)
    (h2 : Relation.ReflTransGen T s0 t2)
    (hterm1 : ∀ u, ¬ T t1 u) (hterm2 : ∀ u, ¬ T t2 u) : t1 = t2 := by
  refine Relation.ReflTransGen.head_induction_on (motive := fun a _ =>
    ∀ t2, Relation.ReflTransGen T a t2 →
      (∀ u, ¬ T t1 u) → (∀ u, ¬ T t2 u) → t1 = t2) h1 ?_ ?_ t2 h2 hterm1 hterm2
  · intro t2 h2 hterm1 hterm2
    rcases Relation.ReflTransGen.cases_head h2 with heq | ⟨c, hT, _⟩
    · exact heq
    · exact absurd hT (hterm1 c)
  · intro a c h' h ih t2 h2 hterm1 hterm2
    rcases Relation.ReflTransGen.cases_head h2 with heq | ⟨d, h'', hrest⟩
    · rw [heq] at h'
      exact absurd h' (hterm2 c)
    · have hcd : c = d := hdet a c d h' h''
      subst d
      exact ih t2 hrest hterm1 hterm2

lemma ofindTrans_det (x : EdgeMarkedTree ℝ) (s t1 t2 : Option ℝ × Address)
    (h1 : ofindTrans x s t1) (h2 : ofindTrans x s t2) : t1 = t2 := by
  obtain ⟨hex, hcand1, hbound1⟩ := h1
  obtain ⟨_, hcand2, hbound2⟩ := h2
  have hsame : t1.2 = t2.2 := hex.unique hcand1 hcand2
  cases t1 with
  | mk b1 w1 =>
    cases t2 with
    | mk b2 w2 =>
      have hw : w1 = w2 := hsame
      subst w2
      have hb : b1 = b2 := hbound1.trans hbound2.symm
      subst b2
      rfl

/-- The greedy `OFind` terminal of a finite chain is unique. -/
lemma ofindReaches_unique (x : EdgeMarkedTree ℝ) {v w1 w2 : Address}
    (h1 : OFindReaches x v w1) (h2 : OFindReaches x v w2) : w1 = w2 := by
  obtain ⟨b1, ch1, _, term1⟩ := (ofindReaches_iff' x v w1).mp h1
  obtain ⟨b2, ch2, _, term2⟩ := (ofindReaches_iff' x v w2).mp h2
  have hterm1 : ∀ u : Option ℝ × Address, ¬ ofindTrans x (b1, w1) u := by
    rintro ⟨b, u⟩ ⟨_, hcand, _⟩
    exact term1 u hcand.1
  have hterm2 : ∀ u : Option ℝ × Address, ¬ ofindTrans x (b2, w2) u := by
    rintro ⟨b, u⟩ ⟨_, hcand, _⟩
    exact term2 u hcand.1
  have hpair : ((b1, w1) : Option ℝ × Address) = (b2, w2) :=
    reflTransGen_det_terminal (T := ofindTrans x) (ofindTrans_det x) ch1 ch2 hterm1 hterm2
  exact (Prod.mk.inj hpair).2



/-! ## Sweep state for OFind -/

lemma isSwap_eq_swap_of_ne {n : ℕ} {σ : Equiv.Perm (Fin n)} (hσ : σ.IsSwap) {a : Fin n}
    (h : σ a ≠ a) : σ = Equiv.swap a (σ a) := by
  obtain ⟨x, y, hxy, rfl⟩ := hσ
  by_cases hax : a = x
  · subst hax
    rw [Equiv.swap_apply_left]
  · by_cases hay : a = y
    · subst hay
      rw [Equiv.swap_apply_right, Equiv.swap_comm]
    · exfalso
      exact h (Equiv.swap_apply_of_ne_of_ne hax hay)

lemma list_prod_eq_inv_reverse_of_swaps {α : Type*} [DecidableEq α]
    (l : List (Equiv.Perm α)) (h : ∀ τ ∈ l, τ.IsSwap) :
    l.prod = (l.reverse.prod)⁻¹ := by
  have hmap : l.map (fun x => x⁻¹) = l := by
    calc l.map (fun x => x⁻¹) = l.map id := by
          apply List.map_congr_left
          intro τ hτ
          obtain ⟨a, b, _, rfl⟩ := h τ hτ
          exact Equiv.swap_inv a b
      _ = l := List.map_id l
  calc l.prod = (l.map fun x => x⁻¹).prod := by rw [hmap]
    _ = (l.reverse.prod)⁻¹ := by
          rw [List.prod_reverse_noncomm]
          simp

lemma list_prod_eq_finRotate_symm (F : Factorization n) :
    F.1.1.prod = (finRotate n).symm := by
  let l : List (Equiv.Perm (Fin n)) := F.1.1
  have hsw : ∀ τ ∈ l, τ.IsSwap := F.2.1
  have hrev : l.reverse.prod = finRotate n := F.2.2
  have h := list_prod_eq_inv_reverse_of_swaps l hsw
  rw [h, hrev]
  rfl

noncomputable def sweepStep (F : Factorization n) (s : Option ℝ × Fin n) (j : ℕ) :
    Option ℝ × Fin n :=
  if transposition F j s.2 = s.2 then s else (some (j : ℝ), transposition F j s.2)

lemma sweepStep_snd (F : Factorization n) (s : Option ℝ × Fin n) (j : ℕ) :
    (sweepStep F s j).2 = transposition F j s.2 := by
  unfold sweepStep
  by_cases h : transposition F j s.2 = s.2
  · rw [ite_eq_left h, h]
  · rw [ite_eq_right h]

lemma sweepStep_fst (F : Factorization n) (s : Option ℝ × Fin n) (j : ℕ) :
    (sweepStep F s j).1 = s.1 ∨ (sweepStep F s j).1 = some (j : ℝ) := by
  unfold sweepStep
  by_cases h : transposition F j s.2 = s.2
  · left; rw [ite_eq_left h]
  · right; rw [ite_eq_right h]

lemma sweepStep_eq_self_of_fixed (F : Factorization n) (s : Option ℝ × Fin n) (j : ℕ)
    (h : transposition F j s.2 = s.2) : sweepStep F s j = s := by
  simp [sweepStep, h]

/-- The state `(bound, point)` of the decreasing-time `OFind` sweep after `t` steps. -/
noncomputable def sweepState (F : Factorization n) (v : Fin n) : ℕ → Option ℝ × Fin n
  | 0 => (none, v)
  | t + 1 => sweepStep F (sweepState F v t) (n - 1 - t)

lemma sweepState_snd (F : Factorization n) (hn : 2 ≤ n) (v : Fin n) :
    ∀ t ≤ n - 1, (sweepState F v t).2 = (F.1.1.drop (n - 1 - t)).prod v := by
  intro t ht
  let l : List (Equiv.Perm (Fin n)) := F.1.1
  have hlen : l.length = n - 1 := factorization_length_ge2 F hn
  induction t with
  | zero =>
    show v = (l.drop (n - 1 - 0)).prod v
    have : l.drop (n - 1) = [] := by
      rw [← hlen]
      simp
    rw [show n - 1 - 0 = n - 1 by omega, this]
    simp
  | succ t ih =>
    have ht' : t ≤ n - 1 := by omega
    have hstep := sweepStep_snd F (sweepState F v t) (n - 1 - t)
    have hih := ih ht'
    show (sweepStep F (sweepState F v t) (n - 1 - t)).2 = (l.drop (n - 1 - (t + 1))).prod v
    rw [hstep, hih]
    have hj1 : 1 ≤ n - 1 - t := by omega
    have hj2 : n - 1 - t ≤ n - 1 := by omega
    have hlt : n - 1 - t - 1 < l.length := by omega
    have hdrop : l.drop (n - 1 - (t + 1)) =
        l[n - 1 - t - 1]'hlt :: l.drop (n - 1 - t) := by
      have heq : n - 1 - (t + 1) = n - 1 - t - 1 := by omega
      rw [heq]
      have hd := List.drop_eq_getElem_cons (l := l) (i := n - 1 - t - 1) hlt
      simpa [Nat.sub_add_cancel (by omega : 1 ≤ n - 1 - t)] using hd
    rw [hdrop, List.prod_cons, Equiv.Perm.mul_apply]
    have hτ := transposition_eq_getElem F hn hj1 hj2
    change transposition F (n - 1 - t) ((l.drop (n - 1 - t)).prod v) = _
    rw [← hτ]


lemma sweepState_invariant (F : Factorization n) (hn : 2 ≤ n) (v : Fin n) :
    ∀ t ≤ n - 1,
      (∀ r : ℝ, (sweepState F v t).1 = some r →
        ∃ b : ℕ, r = (b : ℝ) ∧ n - 1 - t < b ∧ b ≤ n - 1) ∧
      (∀ s : ℕ, n - 1 - t < s → s ≤ n - 1 →
        (∀ r : ℝ, (sweepState F v t).1 = some r → (s : ℝ) < r) →
        transposition F s (sweepState F v t).2 = (sweepState F v t).2) := by
  intro t ht
  induction t with
  | zero =>
    constructor
    · intro r hr
      simp [sweepState] at hr
    · intro s hs1 hs2 _
      omega
  | succ t ih =>
    have ht' : t ≤ n - 1 := by omega
    have hIH := ih ht'
    obtain ⟨hbound, hfix⟩ := hIH
    let j := n - 1 - t
    let st := sweepState F v t
    have hst_succ : sweepState F v (t + 1) = sweepStep F st j := rfl
    have hj1 : 1 ≤ j := by omega
    constructor
    · intro r hr
      rw [hst_succ] at hr
      have hfst := sweepStep_fst F st j
      rcases hfst with h | h
      · rw [h] at hr
        obtain ⟨b, hrb, hjb, hbN⟩ := hbound r hr
        exact ⟨b, hrb, by omega, hbN⟩
      · rw [h] at hr
        have hrj : r = (j : ℝ) := (Option.some.inj hr).symm
        exact ⟨j, hrj, by omega, by omega⟩
    · intro s hs1 hs2 helig
      have hs_ge : j ≤ s := by omega
      by_cases hfixj : transposition F j st.2 = st.2
      · -- fixed at time j
        rw [hst_succ, sweepStep_eq_self_of_fixed F st j hfixj]
        rcases Nat.eq_or_lt_of_le hs_ge with hsj | hlt
        · subst hsj
          exact hfixj
        · apply hfix s (by omega) hs2
          intro r hr
          have hst' : (sweepState F v (t + 1)).1 = some r := by
            rw [hst_succ, sweepStep_eq_self_of_fixed F st j hfixj]
            exact hr
          exact helig r hst'
      · -- move at time j
        have hstep_eq : sweepState F v (t + 1) = (some (j : ℝ), transposition F j st.2) := by
          rw [hst_succ]
          unfold sweepStep
          rw [ite_eq_right hfixj]
        -- show the eligibility condition is impossible
        have hcontr : False := by
          have hge : j ≤ s := hs_ge
          have hr_eq : (sweepState F v (t + 1)).1 = some (j : ℝ) := by rw [hstep_eq]
          have hltR : (s : ℝ) < (j : ℝ) := helig (j : ℝ) hr_eq
          have hltNat : s < j := by exact_mod_cast hltR
          omega
        exact hcontr.elim



lemma exists_pointAt_of_present (F : Factorization n) (hn : 1 ≤ n) {z : Address}
    (hz : Present (realizationTree F) z) : ∃ q : Fin n, pointAt F z = some q := by
  rw [present_realization_iff F hn z] at hz
  obtain ⟨q, p, hqp⟩ := hz
  exact ⟨q, by simp [pointAt, hqp]⟩

lemma sweepStep_candidate (F : Factorization n) (hn : 2 ≤ n) (v : Fin n) {t : ℕ}
    (ht : t < n - 1)
    (hbound : ∀ r : ℝ, (sweepState F v t).1 = some r →
      ∃ b : ℕ, r = (b : ℝ) ∧ n - 1 - t < b ∧ b ≤ n - 1)
    (hfix : ∀ s : ℕ, n - 1 - t < s → s ≤ n - 1 →
      (∀ r : ℝ, (sweepState F v t).1 = some r → (s : ℝ) < r) →
      transposition F s (sweepState F v t).2 = (sweepState F v t).2)
    (hmove : transposition F (n - 1 - t) (sweepState F v t).2 ≠
      (sweepState F v t).2) :
    let j := n - 1 - t
    let a := (sweepState F v t).2
    let b := (sweepState F v t).1
    let u := addressOf F hn a
    let u' := addressOf F hn (transposition F j a)
    ofindCandidate (realization F 1) b u u' ∧
      ∀ z : Address, ofindCandidate (realization F 1) b u z → z = u' := by
  classical
  intro j a b u u'
  have htree : (factorizationGraph F).IsTree := factorizationGraph_isTree F hn
  have hj1 : 1 ≤ j := by omega
  have hj2 : j ≤ n - 1 := by omega
  have hmem : transposition F j ∈ F.1.1 := by
    rw [transposition_eq_getElem F hn hj1 hj2]
    exact List.getElem_mem (by rw [factorization_length_ge2 F hn]; omega)
  have hswap : transposition F j = Equiv.swap a (transposition F j a) :=
    isSwap_eq_swap_of_ne (F.2.1 _ hmem) hmove
  have hadj : (factorizationGraph F).Adj a (transposition F j a) := by
    rw [factorizationGraph_adj_iff F hn]
    refine ⟨fun hEq => hmove hEq.symm, j, hj1, hj2, hswap⟩
  have hua : pointAt F u = some a := pointAt_addressOf F hn a
  have hua' : pointAt F (u') = some (transposition F j a) :=
    pointAt_addressOf F hn (transposition F j a)
  have htadj : TreeAdjacent (realizationTree F) u u' :=
    (treeAdjacent_realization_iff F hn hua hua').mpr hadj
  have hlabel : edgeLabel (realization F 1) u u' = (j : ℝ) := by
    rw [edgeLabel_realization_eq F hua hua' htadj]
    exact congrArg (fun x : ℕ => (x : ℝ)) (edgeTime_eq_of F hn hj1 hj2 hswap)
  have helig_u' : ofindEligible (realization F 1) b u u' := by
    refine ⟨htadj, ?_⟩
    intro r hbr
    rw [hlabel]
    obtain ⟨bn, hrb, hjlt, _⟩ := hbound r hbr
    rw [hrb]
    exact_mod_cast hjlt
  have hmax : ∀ z : Address, ofindEligible (realization F 1) b u z →
      edgeLabel (realization F 1) u z ≤ edgeLabel (realization F 1) u u' := by
    intro z hz
    obtain ⟨q, hqz⟩ := exists_pointAt_of_present F (by omega) hz.1.2.1
    have hadj_aq : (factorizationGraph F).Adj a q := by
      apply (treeAdjacent_realization_iff F hn hua hqz).mp
      exact hz.1
    let s := edgeTime F a q
    have hlabel_z : edgeLabel (realization F 1) u z = (s : ℝ) :=
      edgeLabel_realization_eq F hua hqz hz.1
    have hsmem := edgeTime_mem_of_adj F hn hadj_aq
    rw [hlabel, hlabel_z]
    have hsle : s ≤ j := by
      by_contra hgt
      push Not at hgt
      have hs_fix := hfix s (by omega) hsmem.2.1 (by
        intro r hbr
        rw [← hlabel_z]
        exact hz.2 r hbr)
      have hqne : q ≠ a := hadj_aq.1.symm
      have hτq : transposition F s a = q := by
        rw [hsmem.2.2]
        exact Equiv.swap_apply_left a q
      rw [hτq] at hs_fix
      exact hqne hs_fix
    exact_mod_cast hsle
  have hcand_u' : ofindCandidate (realization F 1) b u u' :=
    ⟨helig_u', fun y hy => hmax y hy⟩
  refine ⟨hcand_u', ?_⟩
  intro z hz
  have hz_le : edgeLabel (realization F 1) u z ≤ (j : ℝ) := by
    have := hmax z hz.1
    rwa [hlabel] at this
  have hj_le_z : (j : ℝ) ≤ edgeLabel (realization F 1) u z := by
    have := hz.2 u' helig_u'
    rwa [hlabel] at this
  have hlabel_eq : edgeLabel (realization F 1) u z = (j : ℝ) := le_antisymm hz_le hj_le_z
  obtain ⟨q, hqz⟩ := exists_pointAt_of_present F (by omega) hz.1.1.2.1
  have hadj_aq : (factorizationGraph F).Adj a q := by
    apply (treeAdjacent_realization_iff F hn hua hqz).mp
    exact hz.1.1
  let s := edgeTime F a q
  have hlabel_z : edgeLabel (realization F 1) u z = (s : ℝ) :=
    edgeLabel_realization_eq F hua hqz hz.1.1
  have hs_eq : s = j := by
    have : (s : ℝ) = (j : ℝ) := by rw [← hlabel_z, hlabel_eq]
    exact_mod_cast this
  have hsmem := edgeTime_mem_of_adj F hn hadj_aq
  have hs_eq' : edgeTime F a q = j := hs_eq
  have hswap_eq : Equiv.swap a q = Equiv.swap a (transposition F j a) := by
    calc Equiv.swap a q = transposition F (edgeTime F a q) := hsmem.2.2.symm
      _ = transposition F j := by rw [hs_eq']
      _ = Equiv.swap a (transposition F j a) := hswap
  have hq_eq : q = transposition F j a := by
    have := congrArg (fun σ : Equiv.Perm (Fin n) => σ a) hswap_eq
    simpa only [Equiv.swap_apply_left] using this
  apply pointAt_inj F hn hqz
  rw [hq_eq, hua']

lemma sweepStep_ofindTrans (F : Factorization n) (hn : 2 ≤ n) (v : Fin n) {t : ℕ}
    (ht : t < n - 1)
    (hbound : ∀ r : ℝ, (sweepState F v t).1 = some r →
      ∃ b : ℕ, r = (b : ℝ) ∧ n - 1 - t < b ∧ b ≤ n - 1)
    (hfix : ∀ s : ℕ, n - 1 - t < s → s ≤ n - 1 →
      (∀ r : ℝ, (sweepState F v t).1 = some r → (s : ℝ) < r) →
      transposition F s (sweepState F v t).2 = (sweepState F v t).2)
    (hmove : transposition F (n - 1 - t) (sweepState F v t).2 ≠
      (sweepState F v t).2) :
    ofindTrans (realization F 1)
      ((sweepState F v t).1, addressOf F hn (sweepState F v t).2)
      (some (((n - 1 - t : ℕ) : ℝ)),
        addressOf F hn (transposition F (n - 1 - t) (sweepState F v t).2)) := by
  classical
  obtain ⟨hcand, huniq⟩ := sweepStep_candidate F hn v ht hbound hfix hmove
  refine ⟨⟨addressOf F hn (transposition F (n - 1 - t) (sweepState F v t).2),
    hcand, fun z hz => huniq z hz⟩, hcand, ?_⟩
  have hlabel : edgeLabel (realization F 1)
      (addressOf F hn (sweepState F v t).2)
      (addressOf F hn (transposition F (n - 1 - t) (sweepState F v t).2)) =
      ((n - 1 - t : ℕ) : ℝ) := by
    have htree : (factorizationGraph F).IsTree := factorizationGraph_isTree F hn
    have hj1 : 1 ≤ n - 1 - t := by omega
    have hj2 : n - 1 - t ≤ n - 1 := by omega
    have hmem : transposition F (n - 1 - t) ∈ F.1.1 := by
      rw [transposition_eq_getElem F hn hj1 hj2]
      exact List.getElem_mem (by rw [factorization_length_ge2 F hn]; omega)
    have hswap := isSwap_eq_swap_of_ne (F.2.1 _ hmem) hmove
    have hadj : (factorizationGraph F).Adj (sweepState F v t).2
        (transposition F (n - 1 - t) (sweepState F v t).2) := by
      rw [factorizationGraph_adj_iff F hn]
      refine ⟨fun hEq => hmove hEq.symm, n - 1 - t, hj1, hj2, hswap⟩
    have hua := pointAt_addressOf F hn (sweepState F v t).2
    have hua' := pointAt_addressOf F hn
      (transposition F (n - 1 - t) (sweepState F v t).2)
    have htadj := (treeAdjacent_realization_iff F hn hua hua').mpr hadj
    rw [edgeLabel_realization_eq F hua hua' htadj]
    exact congrArg (fun x : ℕ => (x : ℝ)) (edgeTime_eq_of F hn hj1 hj2 hswap)
  rw [hlabel]


/-- The decreasing-time sweep produces a valid `OFind` chain from `v` to `(finRotate n).symm v`. -/
lemma sweepState_reaches (F : Factorization n) (hn : 2 ≤ n) (v : Fin n) :
    ∀ t ≤ n - 1,
      Relation.ReflTransGen (ofindTrans (realization F 1))
        (none, addressOf F hn v)
        ((sweepState F v t).1, addressOf F hn (sweepState F v t).2) := by
  intro t ht
  induction t with
  | zero =>
    exact Relation.ReflTransGen.refl
  | succ t ih =>
    have ht' : t ≤ n - 1 := by omega
    have hlt : t < n - 1 := by omega
    have hchain := ih ht'
    have hinv := sweepState_invariant F hn v t ht'
    obtain ⟨hbound, hfix⟩ := hinv
    let st := sweepState F v t
    let j := n - 1 - t
    by_cases hfixj : transposition F j st.2 = st.2
    · have hstep : sweepState F v (t + 1) = st := by
        show sweepStep F st j = st
        exact sweepStep_eq_self_of_fixed F st j hfixj
      simpa [hstep, st] using hchain
    · have htrans := sweepStep_ofindTrans F hn v hlt hbound hfix hfixj
      have hstep : sweepState F v (t + 1) =
          (some (j : ℝ), transposition F j st.2) := by
        show sweepStep F st j = _
        unfold sweepStep
        rw [ite_eq_right hfixj]
      have hchain' : Relation.ReflTransGen (ofindTrans (realization F 1))
          ((sweepState F v t).1, addressOf F hn (sweepState F v t).2)
          (some (j : ℝ), addressOf F hn (transposition F j st.2)) := by
        simpa [st] using Relation.ReflTransGen.single htrans
      have htail := Relation.ReflTransGen.trans hchain hchain'
      simpa [hstep, st, j] using htail

/-- At the end of the decreasing-time sweep no eligible incident edge remains. -/
lemma sweepState_terminal (F : Factorization n) (hn : 2 ≤ n) (v : Fin n) :
    ∀ z : Address, ¬ ofindEligible (realization F 1)
      (sweepState F v (n - 1)).1
      (addressOf F hn (sweepState F v (n - 1)).2) z := by
  classical
  intro z hz
  have hinv := sweepState_invariant F hn v (n - 1) le_rfl
  obtain ⟨hbound, hfix⟩ := hinv
  let a0 := (sweepState F v (n - 1)).2
  let u0 := addressOf F hn a0
  have hua : pointAt F u0 = some a0 := pointAt_addressOf F hn a0
  obtain ⟨q, hqz⟩ := exists_pointAt_of_present F (by omega) hz.1.2.1
  have hadj : (factorizationGraph F).Adj a0 q := by
    apply (treeAdjacent_realization_iff F hn hua hqz).mp
    exact hz.1
  let s := edgeTime F a0 q
  have hlabel : edgeLabel (realization F 1) u0 z = (s : ℝ) :=
    edgeLabel_realization_eq F hua hqz hz.1
  have hsmem := edgeTime_mem_of_adj F hn hadj
  have hs_fix := hfix s (by omega) hsmem.2.1 (by
    intro r hbr
    rw [← hlabel]
    exact hz.2 r hbr)
  have hτs : transposition F s a0 = q := by
    rw [hsmem.2.2]
    exact Equiv.swap_apply_left a0 q
  rw [hτs] at hs_fix
  have hqne : q ≠ a0 := hadj.1.symm
  exact hqne hs_fix

/-- One `OFind` sweep from `a` reaches `(finRotate n).symm a` in the realization of `F`. -/
lemma ofindReaches_realization (F : Factorization n) (hn : 2 ≤ n) (v : Fin n) :
    OFindReaches (realization F 1) (addressOf F hn v)
      (addressOf F hn ((finRotate n).symm v)) := by
  classical
  have hchain := sweepState_reaches F hn v (n - 1) le_rfl
  have hpt : (sweepState F v (n - 1)).2 = (finRotate n).symm v := by
    rw [sweepState_snd F hn v (n - 1) le_rfl]
    simp only [Nat.sub_self, List.drop_zero]
    rw [list_prod_eq_finRotate_symm F]
  rw [ofindReaches_iff']
  refine ⟨(sweepState F v (n - 1)).1, ?_, ?_, ?_⟩
  · simpa [hpt] using hchain
  · rw [← hpt]
    exact present_addressOf F hn _
  · rw [← hpt]
    exact sweepState_terminal F hn v



/-! ## Orbit and labels for n ≥ 2 -/

lemma fin_zero_sub_one_eq {n : ℕ} [NeZero n] (hn : 1 ≤ n) :
    (0 : Fin n) - 1 = ⟨n - 1, by omega⟩ := by
  ext
  rw [Fin.val_sub]
  have h1 : (1 : Fin n).val = 1 % n := Fin.val_one' n
  rw [h1]
  change (n - 1 % n + 0) % n = n - 1
  rcases Nat.eq_or_lt_of_le hn with hn1 | hn2
  · subst hn1
    simp
  · have hmod : 1 % n = 1 := Nat.mod_eq_of_lt (by omega)
    rw [hmod]
    simp [Nat.mod_eq_of_lt (by omega : n - 1 < n)]

lemma finRotate_symm_iterate_zero {n j : ℕ} (hj1 : 1 ≤ j) (hj2 : j ≤ n) :
    ((finRotate n).symm)^[j] (⟨0, by omega⟩ : Fin n) = ⟨n - j, by omega⟩ := by
  have : NeZero n := ⟨by omega⟩
  induction j with
  | zero => omega
  | succ j ih =>
    rcases Nat.eq_zero_or_pos j with rfl | hjpos
    · rw [Function.iterate_succ_apply']
      simp only [Function.iterate_zero_apply]
      rw [finRotate_symm_apply]
      exact fin_zero_sub_one_eq (by omega)
    · rw [Function.iterate_succ_apply']
      rw [ih (by omega) (by omega)]
      rw [finRotate_symm_apply]
      have hne : (⟨n - j, by omega⟩ : Fin n) ≠ 0 := by
        intro h0
        have := congrArg Fin.val h0
        simp at this
        omega
      ext
      rw [Fin.val_sub_one_of_ne_zero hne]
      simp
      omega

/-- The single `OFind` step on the realization of `F` is the inverse cyclic rotation. -/
lemma ofindStep_realization (F : Factorization n) (hn : 2 ≤ n) (v : Fin n) :
    ofindStep (realization F 1) (addressOf F hn v) =
      addressOf F hn ((finRotate n).symm v) := by
  have hreach := ofindReaches_realization F hn v
  have hunique : ∃! w, OFindReaches (realization F 1) (addressOf F hn v) w := by
    refine ⟨addressOf F hn ((finRotate n).symm v), hreach, ?_⟩
    intro w hw
    exact ofindReaches_unique (realization F 1) hw hreach
  exact ofindStep_eq hunique hreach

lemma ofindStep_iterate_root (F : Factorization n) (hn : 2 ≤ n) (j : ℕ) :
    (ofindStep (realization F 1))^[j] [] =
      addressOf F hn (((finRotate n).symm)^[j] (⟨0, by omega⟩ : Fin n)) := by
  induction j with
  | zero =>
    simp [addressOf_root F hn]
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih, ofindStep_realization F hn]
    rw [Function.iterate_succ_apply']

lemma ofindLabel_eq_some_of_find (x : EdgeMarkedTree ℝ) (u : Address) (k i : ℕ)
    (h : List.find? (fun j => decide ((ofindStep x)^[j + 1] [] = u))
      (List.range (k + 1)) = some i) :
    ofindLabel k x u = some (-(i : ℤ)) := by
  unfold ofindLabel
  rw [h]
  simp

lemma ofindLabel_eq_none_of_find (x : EdgeMarkedTree ℝ) (u : Address) (k : ℕ)
    (h : List.find? (fun j => decide ((ofindStep x)^[j + 1] [] = u))
      (List.range (k + 1)) = none) :
    ofindLabel k x u = none := by
  unfold ofindLabel
  rw [h]
  simp

lemma ofindLabel_realization_addressOf (F : Factorization n) (hn : 2 ≤ n) (a : Fin n) :
    ofindLabel (n - 1) (realization F 1) (addressOf F hn a) =
      some ((a.val : ℤ) + 1 - n) := by
  classical
  let x := realization F 1
  let i := n - a.val - 1
  have hilt : i < n := by
    have := a.isLt
    omega
  have hrange : i < (List.range (n - 1 + 1)).length := by
    simp only [List.length_range]
    omega
  have hP : (ofindStep x)^[i + 1] [] = addressOf F hn a := by
    dsimp only [i, x]
    rw [ofindStep_iterate_root F hn]
    have h1 : 1 ≤ n - a.val := by have := a.isLt; omega
    have h2 : n - a.val ≤ n := by omega
    have hsub : n - a.val - 1 + 1 = n - a.val := by omega
    rw [hsub, finRotate_symm_iterate_zero h1 h2]
    congr 1
    ext
    simp
    omega
  have hnotP : ∀ j : ℕ, j < i → ¬ (ofindStep x)^[j + 1] [] = addressOf F hn a := by
    intro j hj heq
    dsimp only [x] at heq
    have h1 : 1 ≤ j + 1 := by omega
    have h2 : j + 1 ≤ n := by omega
    rw [ofindStep_iterate_root F hn, finRotate_symm_iterate_zero h1 h2] at heq
    have hinj := addressOf_injective F hn heq
    have := congrArg Fin.val hinj
    simp at this
    omega
  have hfind : List.find?
      (fun j => decide ((ofindStep x)^[j + 1] [] = addressOf F hn a))
      (List.range (n - 1 + 1)) = some i := by
    rw [List.find?_eq_some_iff_getElem]
    refine ⟨decide_eq_true hP, i, hrange, List.getElem_range hrange, ?_⟩
    intro j hj
    have hjrange : j < (List.range (n - 1 + 1)).length := by
      simp only [List.length_range]
      omega
    rw [List.getElem_range hjrange]
    simp only [Bool.not_eq_true', decide_eq_false_iff_not]
    exact hnotP j hj
  rw [ofindLabel_eq_some_of_find x (addressOf F hn a) (n - 1) i hfind]
  congr 1
  have ha := a.isLt
  have hi : (i : ℤ) = (n : ℤ) - (a.val : ℤ) - 1 := by
    dsimp only [i]
    omega
  omega

/-- `OFind_{n-1}` labels each point `a` of the realization by `a - n` (paper convention). -/
lemma ofindLabel_realization_all (F : Factorization n) (hn : 2 ≤ n) (u : Address) :
    ofindLabel (n - 1) (realization F 1) u =
      (pointAt F u).map (fun a => (a.val + 1 : ℤ) - n) := by
  classical
  cases hpt : pointAt F u with
  | some a =>
    have hu : u = addressOf F hn a := addressOf_pointAt F hn hpt
    rw [hu, ofindLabel_realization_addressOf F hn a]
    rfl
  | none =>
    have hnotpresent : ¬ Present (realizationTree F) u := by
      intro hp
      obtain ⟨a, ha⟩ := exists_pointAt_of_present F (by omega) hp
      rw [hpt] at ha
      simp at ha
    have hfindnone : List.find?
        (fun i => decide ((ofindStep (realization F 1))^[i + 1] [] = u))
        (List.range (n - 1 + 1)) = none := by
      rw [List.find?_eq_none]
      intro i hi hdec
      have hP : (ofindStep (realization F 1))^[i + 1] [] = u :=
        of_decide_eq_true hdec
      have hilt : i < n := by
        have := List.mem_range.mp hi
        omega
      have h1 : 1 ≤ i + 1 := by omega
      have h2 : i + 1 ≤ n := by omega
      rw [ofindStep_iterate_root F hn, finRotate_symm_iterate_zero h1 h2] at hP
      have hpres : Present (realizationTree F) u := by
        rw [← hP]
        exact present_addressOf F hn _
      exact hnotpresent hpres
    rw [ofindLabel_eq_none_of_find (realization F 1) u (n - 1) hfindnone]
    rfl

/-- Lemma 2.8 for `n ≥ 2`. -/
lemma lemma_2_8_ge2 (F : Factorization n) (hn : 2 ≤ n) :
    pointedEVShape (ofindLabel (n - 1) (realization F 1)) (realization F 1) =
      pointedEVShape (addressLabel F fun a => (a.val + 1 : ℤ) - n) (realization F 1) := by
  classical
  apply PointedEVTree.ext
  · simp only [pointedEVShape]
    exact ofindLabel_realization_all F hn []
  · apply (pointedShape_eq_iff _ _).mpr
    refine ⟨Equiv.refl _, ⟨rfl, fun _ _ => Iff.rfl⟩, ?_⟩
    intro u hu hne
    simp only [Equiv.refl_apply]
    apply Prod.ext
    · rfl
    · simp only [hne, ↓reduceIte]
      exact ofindLabel_realization_all F hn u


/-! ## The case n = 1 -/

lemma cyclePartition_fin_one_card (σ : Equiv.Perm (Fin 1)) :
    (cyclePartition σ).parts.card = 1 := by
  classical
  let P := cyclePartition σ
  have hle : P.parts.card ≤ 1 := by
    have := P.card_parts_le_card
    simpa using this
  have hne : P.parts.Nonempty := P.parts_nonempty (by simp)
  exact Nat.le_antisymm hle (Nat.succ_le_of_lt (Finset.card_pos.mpr hne))

lemma factorization_one_length (F : Factorization 1) : F.1.1.length = 0 := by
  calc F.1.1.length = 1 - (cyclePartition (finRotate 1)).parts.card := F.1.2
    _ = 0 := by simp [cyclePartition_fin_one_card]

lemma factorization_one_nil (F : Factorization 1) : F.1.1 = [] := by
  apply List.length_eq_zero_iff.mp
  exact factorization_one_length F

lemma childList_eq_nil_of_list_nil (F : Factorization 1) (h : F.1.1 = [])
    (v : Fin 1) (p : Option (Fin 1)) : childList F v p = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro w hw
  rw [mem_childList] at hw
  have hmem : Equiv.swap v w ∈ F.1.1 := (adj_transpositionGraph_iff F.1.1 v w).mp hw.1 |>.2
  simp [h] at hmem

lemma realizationTree_one (F : Factorization 1) : realizationTree F = leaf := by
  have hnil := factorization_one_nil F
  apply Subtype.ext
  funext u
  show realizationOffspring F u = 0
  unfold realizationOffspring
  cases hv : vertexAt F u with
  | none => rfl
  | some vp =>
    obtain ⟨v, p⟩ := vp
    simp [childList_eq_nil_of_list_nil F hnil v p]

lemma present_leaf_iff (u : Address) : Present (leaf : Tree) u ↔ u = [] := by
  cases u with
  | nil => simp
  | cons j rest =>
    simp [Present]
    omega

lemma pointAt_one_eq_none_of_ne_nil (F : Factorization 1) {u : Address} (hu : u ≠ []) :
    pointAt F u = none := by
  cases h : pointAt F u with
  | none => rfl
  | some a =>
    exfalso
    obtain ⟨p, hp⟩ := (pointAt_eq_some_iff F u a).mp h
    have hpres : Present (realizationTree F) u :=
      (present_realization_iff F (by omega) u).mpr ⟨a, p, hp⟩
    rw [realizationTree_one F] at hpres
    exact hu ((present_leaf_iff u).mp hpres)

lemma not_treeAdjacent_leaf_nil (z : Address) : ¬ TreeAdjacent (leaf : Tree) [] z := by
  rintro ⟨_, hzP, hrel⟩
  rcases hrel with ⟨hne, _⟩ | ⟨hne, hdrop⟩
  · exact hne rfl
  · have hz : z = [] := (present_leaf_iff z).mp hzP
    exact hne hz

lemma ofindStep_one (F : Factorization 1) :
    ofindStep (realization F 1) [] = [] := by
  classical
  have htree : (realization F 1).1 = leaf := realizationTree_one F
  have hreach : OFindReaches (realization F 1) [] [] := by
    rw [ofindReaches_iff']
    refine ⟨none, Relation.ReflTransGen.refl, by simp, ?_⟩
    intro z hz
    rw [ofindEligible, htree] at hz
    exact not_treeAdjacent_leaf_nil z hz.1
  have hunique : ∃! w, OFindReaches (realization F 1) [] w :=
    ⟨[], hreach, fun w hw => ofindReaches_unique (realization F 1) hw hreach⟩
  exact ofindStep_eq hunique hreach

lemma ofindLabel_one_root (F : Factorization 1) :
    ofindLabel 0 (realization F 1) [] = some 0 := by
  have hstep := ofindStep_one F
  have hfind : List.find?
      (fun j => decide ((ofindStep (realization F 1))^[j + 1] [] = []))
      (List.range (0 + 1)) = some 0 := by
    simp [hstep]
  rw [ofindLabel_eq_some_of_find (realization F 1) [] 0 0 hfind]
  norm_num

lemma ofindLabel_one_ne_nil (F : Factorization 1) {u : Address} (hu : u ≠ []) :
    ofindLabel 0 (realization F 1) u = none := by
  have hstep := ofindStep_one F
  have hfind : List.find?
      (fun j => decide ((ofindStep (realization F 1))^[j + 1] [] = u))
      (List.range (0 + 1)) = none := by
    simp [hstep, hu]
  exact ofindLabel_eq_none_of_find (realization F 1) u 0 hfind

/-- Lemma 2.8 in the singleton case. -/
lemma lemma_2_8_one (F : Factorization 1) :
    pointedEVShape (ofindLabel (1 - 1) (realization F 1)) (realization F 1) =
      pointedEVShape (addressLabel F fun a => (a.val + 1 : ℤ) - 1) (realization F 1) := by
  classical
  apply PointedEVTree.ext
  · simp only [pointedEVShape]
    rw [show 1 - 1 = 0 by rfl, ofindLabel_one_root F]
    unfold addressLabel pointAt
    rw [vertexAt_nil F (by omega)]
    simp
    rfl
  · apply (pointedShape_eq_iff _ _).mpr
    refine ⟨Equiv.refl _, ⟨rfl, fun _ _ => Iff.rfl⟩, ?_⟩
    intro u hu hne
    have hu' : Present (realizationTree F) u := by simpa [realization] using hu
    rw [realizationTree_one F] at hu'
    exact absurd ((present_leaf_iff u).mp hu') hne


/-- **Lemma 2.8** (`lem:OFind`). `OFind_{n-1}(ℰ(F))` is `Tree(F)` with `n` subtracted from
    every vertex label, stated on the plane representative `realization F 1`. -/
theorem lemma_2_8 (n : ℕ) (hn : 1 ≤ n) (F : Factorization n) :
    pointedEVShape (ofindLabel (n - 1) (realization F 1)) (realization F 1) =
      pointedEVShape (addressLabel F fun a => (a.val + 1 : ℤ) - n) (realization F 1) := by
  rcases Nat.lt_or_ge n 2 with hlt | hge
  · have hn1 : n = 1 := by omega
    subst hn1
    exact lemma_2_8_one F
  · exact lemma_2_8_ge2 F hge

end Stage2
end MinimalFactorizationTrajectories.Proofs.Lemma28
