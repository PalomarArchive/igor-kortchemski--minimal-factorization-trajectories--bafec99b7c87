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
public import Mathlib.Order.Prod.Lex.Basic
public import Mathlib.Data.Multiset.Sort
public import Mathlib.Data.List.Indexes

/-!
# Proof of Corollary 3.1 (printed and unscaled forms)

Helper module of the proof node; the statement is in `MinimalFactorizationTrajectories.Statements`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Topology
open BGW BGW.LocallyFinite BGW.Spine BGW.Combinatorics BGW.Combinatorics.NonCrossing
open scoped Topology BoundedContinuousFunction ENNReal NNReal

namespace MinimalFactorizationTrajectories.Proofs.Corollary31

/-! ### Root children of a finite plane tree -/

noncomputable def rootChildIndex (t : PlaneTree) (i : Fin t.rootDegree) : Fin (t.size - 1) :=
  pointedPlaneIndexOfVertex (t := t)
    ⟨[i.val], (PlaneTree.isVertex_singleton_iff t i.val).mpr i.isLt⟩ (by simp)

lemma nonRootDfsAddress_rootChildIndex (t : PlaneTree) (i : Fin t.rootDegree) :
    nonRootDfsAddress t (rootChildIndex t i) = [i.val] :=
  nonRootDfsAddress_pointedPlaneIndexOfVertex _ _

lemma nonRootDfsAddress_eq_getElem {t : PlaneTree} (i : Fin (t.size - 1)) :
    nonRootDfsAddress t i = t.vertices.tail[i.val]'(by simp [PlaneTree.length_vertices]) := by
  unfold nonRootDfsAddress
  rw [List.get_eq_getElem]
  simp

lemma flatten_map_singleton_val {α β : Type*} (f : α → β) (L : List α) :
    (L.map (fun a => [[f a]])).flatten = L.map (fun a => [f a]) := by
  induction L with
  | nil => rfl
  | cons a t ih => simp [List.flatten_cons, ih]

lemma truncate_one_eq (T : Tree) :
    truncate 1 T = PlaneTree.node (List.ofFn (fun _ : Fin (T.val []) => PlaneTree.leaf)) := by
  change PlaneTree.node (List.ofFn (fun i : Fin (degree T) => truncate 0 (child T (i.val + 1)))) = _
  rw [show degree T = T.val [] from rfl]
  simp [truncate]

lemma rootDegree_truncate_one (T : Tree) : (truncate 1 T).rootDegree = T.val [] := by
  rw [truncate_one_eq]
  simp

lemma size_truncate_one (T : Tree) : (truncate 1 T).size = 1 + T.val [] := by
  rw [truncate_one_eq]
  simp

lemma vertices_truncate_one (T : Tree) :
    (truncate 1 T).vertices = [] :: (List.finRange (T.val [])).map (fun i => [i.val]) := by
  rw [truncate_one_eq, PlaneTree.vertices_node]
  simp only [List.mapIdx_eq_ofFn, List.get_ofFn, PlaneTree.vertices_leaf, List.map_cons, List.map_nil]
  rw [List.ofFn_eq_map, List.length_ofFn]
  congr 1
  exact flatten_map_singleton_val Fin.val (List.finRange (T.val []))

lemma nonRootDfsAddress_truncate_one (T : Tree) (i : Fin ((truncate 1 T).size - 1)) :
    nonRootDfsAddress (truncate 1 T) i = [i.val] := by
  have htail : (truncate 1 T).vertices.tail =
      (List.finRange (T.val [])).map (fun i : Fin (T.val []) => [i.val]) := by
    rw [vertices_truncate_one]; rfl
  have hi : i.val < ((truncate 1 T).vertices.tail).length := by
    simp [List.length_tail, PlaneTree.length_vertices]
  have h1 : nonRootDfsAddress (truncate 1 T) i =
      ((truncate 1 T).vertices.tail[i.val]?).getD [] := by
    unfold nonRootDfsAddress
    rw [List.get_eq_getElem]
    rw [List.getElem?_eq_getElem hi, Option.getD_some]
    congr 1
  rw [h1, htail, List.getElem?_map]
  have hi' : i.val < (List.finRange (T.val [])).length := by
    rw [List.length_finRange]
    have hi' := i.isLt
    have hs := size_truncate_one T
    omega
  rw [List.getElem?_eq_getElem hi', List.getElem_finRange]
  rfl

lemma rootChildIndex_truncate_one (T : Tree) (i : Fin ((truncate 1 T).rootDegree)) :
    rootChildIndex (truncate 1 T) i =
      Fin.cast (by rw [size_truncate_one, rootDegree_truncate_one]; omega) i := by
  apply nonRootDfsAddress_injective
  rw [nonRootDfsAddress_rootChildIndex, nonRootDfsAddress_truncate_one]
  rfl

lemma edgeMarkVector_truncate_one {α : Type*} (T : Tree) (marks : EdgeMarks α)
    (i : Fin ((truncate 1 T).size - 1)) :
    edgeMarkVector (truncate 1 T) marks i = marks [i.val + 1] := by
  unfold edgeMarkVector
  rw [nonRootDfsAddress_truncate_one]
  rfl

/-! ### Basic facts on minimal factorizations -/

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

lemma card_parts_cyclePartition_finRotate (n : ℕ) (hn : 1 ≤ n) :
    (cyclePartition (finRotate n)).parts.card = 1 := by
  classical
  have hpart : ∀ i : Fin n, (cyclePartition (finRotate n)).part i = Finset.univ := by
    intro i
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

lemma length_factorization {n : ℕ} (hn : 1 ≤ n) (F : Factorization n) :
    F.1.1.length = n - 1 := by
  have h := F.1.2
  rw [h, card_parts_cyclePartition_finRotate n hn]

lemma transpositionGraph_isTree {n : ℕ} (hn : 1 ≤ n) (F : Factorization n) :
    (factorizationGraph F).IsTree := by
  classical
  rcases eq_or_lt_of_le hn with rfl | h2
  · exact SimpleGraph.IsTree.of_subsingleton
  · have hσ : (finRotate n).cycleType = {n} := cycleType_finRotate_of_le h2
    obtain ⟨e, he⟩ := nonempty_sigmaMinimalFactorizationEquiv_orderedTranspositionTree (k := n) h2
    let x : (Σ σ : {σ : Equiv.Perm (Fin n) // σ.cycleType = {n}}, MinimalFactorization σ.1) :=
      ⟨⟨finRotate n, hσ⟩, F⟩
    let t := e x
    have hlist : (t.1.1 : List (Equiv.Perm (Fin n))) = F.1.1 := he x
    have htree : (transpositionGraph (t.1.1 : List (Equiv.Perm (Fin n)))).IsTree := t.2.2
    change (transpositionGraph (F.1.1 : List (Equiv.Perm (Fin n)))).IsTree
    rwa [← hlist]

noncomputable def edgeSwap {k : ℕ} (e : Sym2 (Fin k)) : Equiv.Perm (Fin k) :=
  Sym2.lift ⟨fun i j => Equiv.swap i j, fun i j => Equiv.swap_comm i j⟩ e

@[simp] lemma edgeSwap_mk {k : ℕ} (i j : Fin k) : edgeSwap s(i, j) = Equiv.swap i j := rfl

noncomputable def edgeSwapList {k : ℕ} (G : SimpleGraph (Fin k))
    [Fintype G.edgeSet] [DecidableRel G.Adj] :
    List (Equiv.Perm (Fin k)) :=
  G.edgeFinset.toList.map edgeSwap

lemma edgeSwap_injective_on {k : ℕ} (G : SimpleGraph (Fin k)) :
    Set.InjOn edgeSwap G.edgeSet := by
  classical
  intro e he d hd hed
  induction e using Sym2.ind with
  | _ a b =>
    induction d using Sym2.ind with
    | _ c d =>
      have hab : a ≠ b := G.not_isDiag_of_mem_edgeSet he
      have hcd : c ≠ d := G.not_isDiag_of_mem_edgeSet hd
      simp only [edgeSwap_mk] at hed
      have ha : a = c ∨ a = d := by
        have h := congrArg (fun τ : Equiv.Perm (Fin k) => τ a) hed
        simp only [Equiv.swap_apply_left] at h
        simp [Equiv.swap_apply_def] at h
        split_ifs at h <;> simp_all
      have hb : b = c ∨ b = d := by
        have h := congrArg (fun τ : Equiv.Perm (Fin k) => τ b) hed
        simp only [Equiv.swap_apply_right] at h
        simp [Equiv.swap_apply_def] at h
        split_ifs at h <;> simp_all
      apply Sym2.eq_iff.mpr
      aesop

lemma nodup_edgeSwapList {k : ℕ} (G : SimpleGraph (Fin k))
    [Fintype G.edgeSet] [DecidableRel G.Adj] :
    (edgeSwapList G).Nodup := by
  exact List.Nodup.map_on (fun _ he _ hd h => edgeSwap_injective_on G
    (SimpleGraph.mem_edgeFinset.mp (Finset.mem_toList.mp he))
    (SimpleGraph.mem_edgeFinset.mp (Finset.mem_toList.mp hd)) h) (Finset.nodup_toList _)

lemma mem_edgeSwapList_iff {k : ℕ} (G : SimpleGraph (Fin k))
    [Fintype G.edgeSet] [DecidableRel G.Adj]
    (τ : Equiv.Perm (Fin k)) :
    τ ∈ edgeSwapList G ↔ ∃ i j, G.Adj i j ∧ τ = Equiv.swap i j := by
  constructor
  · intro hτ
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hτ
    induction e using Sym2.ind with
    | _ i j =>
      exact ⟨i, j, SimpleGraph.mem_edgeFinset.mp (Finset.mem_toList.mp he), rfl⟩
  · rintro ⟨i, j, hij, rfl⟩
    apply List.mem_map.mpr
    refine ⟨s(i, j), ?_, rfl⟩
    exact Finset.mem_toList.mpr (SimpleGraph.mem_edgeFinset.mpr hij)

lemma length_edgeSwapList {k : ℕ} (G : SimpleGraph (Fin k))
    [Fintype G.edgeSet] [DecidableRel G.Adj] :
    (edgeSwapList G).length = G.edgeFinset.card := by
  simp [edgeSwapList]

lemma factorization_nodup {n : ℕ} (hn : 1 ≤ n) (F : Factorization n) :
    (F.1.1 : List (Equiv.Perm (Fin n))).Nodup := by
  classical
  let G := factorizationGraph F
  have htree : G.IsTree := transpositionGraph_isTree hn F
  have hsub : edgeSwapList G ⊆ F.1.1 := by
    intro τ hτ
    obtain ⟨i, j, hij, rfl⟩ := (mem_edgeSwapList_iff G τ).mp hτ
    exact ((adj_transpositionGraph_iff (F.1.1 : List (Equiv.Perm (Fin n))) i j).mp hij).2
  have hlen : (edgeSwapList G).length = (F.1.1 : List (Equiv.Perm (Fin n))).length := by
    rw [length_edgeSwapList]
    have hcard := htree.card_edgeFinset
    have hflen := length_factorization hn F
    simp only [Fintype.card_fin] at hcard
    omega
  have hperm : List.Perm (edgeSwapList G) (F.1.1 : List (Equiv.Perm (Fin n))) :=
    ((nodup_edgeSwapList G).subperm hsub).perm_of_length_le (by omega)
  exact hperm.nodup_iff.mp (nodup_edgeSwapList G)

lemma transposition_eq_one_of_zero {n : ℕ} (F : Factorization n) :
    transposition F 0 = 1 := by
  simp [transposition]

lemma transposition_eq_one_of_ge {n : ℕ} (hn : 1 ≤ n) (F : Factorization n) {j : ℕ}
    (hj : n ≤ j) : transposition F j = 1 := by
  have hne : j ≠ 0 := by omega
  have hlen := length_factorization hn F
  have hle : F.1.1.length ≤ j - 1 := by omega
  unfold transposition
  rw [ite_eq_right (fun h => hne h), List.getD_eq_default _ _ hle]

lemma transposition_eq_getElem {n : ℕ} (hn : 1 ≤ n) (F : Factorization n) {j : ℕ}
    (h1 : 1 ≤ j) (h2 : j ≤ n - 1) :
    transposition F j =
      F.1.1[j - 1]' (by rw [length_factorization hn F]; omega) := by
  have hne : j ≠ 0 := by omega
  have hlt : j - 1 < F.1.1.length := by rw [length_factorization hn F]; omega
  unfold transposition
  rw [ite_eq_right (fun h => hne h), List.getD_eq_getElem _ _ hlt]

lemma edgeTime_mem {n : ℕ} (hn : 1 ≤ n) (F : Factorization n) {a b : Fin n}
    (h : (factorizationGraph F).Adj a b) :
    1 ≤ edgeTime F a b ∧ edgeTime F a b ≤ n - 1 ∧
      transposition F (edgeTime F a b) = Equiv.swap a b := by
  classical
  have hswap : Equiv.swap a b ∈ (F.1.1 : List (Equiv.Perm (Fin n))) :=
    ((adj_transpositionGraph_iff (F.1.1 : List (Equiv.Perm (Fin n))) a b).mp h).2
  obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hswap
  let j := i + 1
  have hjmem : j ∈ {j : ℕ | 1 ≤ j ∧ j ≤ n - 1 ∧ transposition F j = Equiv.swap a b} := by
    refine ⟨by omega, ?_, ?_⟩
    · have hlen := length_factorization hn F
      omega
    · rw [transposition_eq_getElem hn F (by omega) (by
        have hlen := length_factorization hn F
        omega)]
      simpa [j] using hget
  have hne : ({j : ℕ | 1 ≤ j ∧ j ≤ n - 1 ∧ transposition F j = Equiv.swap a b}).Nonempty :=
    ⟨j, hjmem⟩
  have hmem := Nat.sInf_mem hne
  exact hmem

lemma edgeTime_eq_of_mem {n : ℕ} (hn : 1 ≤ n) (F : Factorization n) {a b : Fin n} {j : ℕ}
    (hj : 1 ≤ j ∧ j ≤ n - 1 ∧ transposition F j = Equiv.swap a b) :
    edgeTime F a b = j := by
  classical
  have hne : ({j : ℕ | 1 ≤ j ∧ j ≤ n - 1 ∧ transposition F j = Equiv.swap a b}).Nonempty :=
    ⟨j, hj⟩
  obtain ⟨hs1, hs2, hs3⟩ := Nat.sInf_mem hne
  change 1 ≤ edgeTime F a b at hs1
  change edgeTime F a b ≤ n - 1 at hs2
  change transposition F (edgeTime F a b) = Equiv.swap a b at hs3
  have hnodup := factorization_nodup hn F
  have hlen := length_factorization hn F
  obtain ⟨hj1, hj2, hj3⟩ := hj
  have h1 : edgeTime F a b - 1 < (F.1.1 : List (Equiv.Perm (Fin n))).length := by omega
  have h2 : j - 1 < (F.1.1 : List (Equiv.Perm (Fin n))).length := by omega
  have heq : (F.1.1 : List (Equiv.Perm (Fin n)))[edgeTime F a b - 1]'h1 =
      (F.1.1 : List (Equiv.Perm (Fin n)))[j - 1]'h2 := by
    rw [← transposition_eq_getElem hn F (by omega) (by omega),
      ← transposition_eq_getElem hn F hj1 hj2]
    exact hs3.trans hj3.symm
  have hidx := (hnodup.getElem_inj_iff).mp heq
  omega

lemma edgeTime_apply_left {n : ℕ} (hn : 1 ≤ n) (F : Factorization n) {a b : Fin n}
    (h : (factorizationGraph F).Adj a b) :
    transposition F (edgeTime F a b) a = b := by
  rw [(edgeTime_mem hn F h).2.2, Equiv.swap_apply_left]

lemma edgeTime_ne_of_adj {n : ℕ} (hn : 1 ≤ n) (F : Factorization n) {v w w' : Fin n}
    (hvw : (factorizationGraph F).Adj v w) (hvw' : (factorizationGraph F).Adj v w')
    (hww' : w ≠ w') : edgeTime F v w ≠ edgeTime F v w' := by
  intro heq
  obtain ⟨_, _, hspec⟩ := edgeTime_mem hn F hvw
  obtain ⟨_, _, hspec'⟩ := edgeTime_mem hn F hvw'
  have hswap : Equiv.swap v w = Equiv.swap v w' := by
    rw [← hspec, ← hspec', heq]
  have hv := congrArg (fun σ : Equiv.Perm (Fin n) => σ v) hswap
  exact hww' (by simpa only [Equiv.swap_apply_left] using hv)

lemma signedLabel_injective (n : ℕ) : Function.Injective (signedLabel (n := n)) := by
  intro a b hab
  unfold signedLabel at hab
  by_cases ha : a.val + 1 ≤ n / 2 <;> by_cases hb : b.val + 1 ≤ n / 2
  · simp only [ha, hb, ↓reduceIte] at hab
    exact Fin.ext (by omega)
  · simp only [ha, hb, ↓reduceIte] at hab
    have hb' : b.val + 1 ≤ n := b.isLt
    omega
  · simp only [ha, hb, ↓reduceIte] at hab
    have ha' : a.val + 1 ≤ n := a.isLt
    omega
  · simp only [ha, hb, ↓reduceIte] at hab
    exact Fin.ext (by omega)

lemma signedPoint_one {n : ℕ} [NeZero n] : signedPoint n 1 = (0 : Fin n) := by
  ext
  simp [signedPoint]

lemma vertexAt_nil_eq {n : ℕ} (hn : 1 ≤ n) (F : Factorization n) :
    vertexAt F [] = some ((⟨0, by omega⟩ : Fin n), (none : Option (Fin n))) := by
  unfold vertexAt
  have h : 0 < n := by omega
  simp [h]

lemma vertexAt_append {n : ℕ} (F : Factorization n) (u v : Address) :
    vertexAt F (u ++ v) = v.foldl (addressStep F) (vertexAt F u) := by
  unfold vertexAt
  rw [List.foldl_append]

lemma vertexAt_succ_eq {n : ℕ} (hn : 1 ≤ n) (F : Factorization n) (i : ℕ)
    (hi : i < (childList F (⟨0, by omega⟩ : Fin n) none).length) :
    vertexAt F [i + 1] = some ((childList F (⟨0, by omega⟩ : Fin n) none)[i]'hi, some (⟨0, by omega⟩ : Fin n)) := by
  rw [show ([i + 1] : Address) = [] ++ [i + 1] by simp, vertexAt_append, vertexAt_nil_eq hn F]
  simp only [List.foldl_cons, List.foldl_nil]
  unfold addressStep
  simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, List.getElem?_eq_getElem hi,
    Option.map_some]

lemma realizationTree_val_nil {n : ℕ} (hn : 1 ≤ n) (F : Factorization n) :
    (realizationTree F).val [] = (childList F (⟨0, by omega⟩ : Fin n) none).length := by
  change realizationOffspring F [] = _
  unfold realizationOffspring
  rw [vertexAt_nil_eq hn F]

/-! ### Root incident edges of finite pointed EV trees -/

abbrev EVMark := ℝ × BGW.Spine.VertexLabel

noncomputable instance corollary31VertexLabelDecidableEq : DecidableEq BGW.Spine.VertexLabel :=
  inferInstanceAs (DecidableEq (Option ℤ))

noncomputable def evMarkKey (p : EVMark) : ℝ ×ₗ (ℤ ×ₗ Bool) :=
  toLex (p.1, toLex (match p.2 with
    | none => (0, false)
    | some z => (z, true)))

lemma evMarkKey_injective : Function.Injective evMarkKey := by
  rintro ⟨m, l⟩ ⟨m', l'⟩ h
  cases l <;> cases l' <;> simp_all [evMarkKey]

noncomputable local instance corollary31EVMarkLinearOrder : LinearOrder EVMark :=
  LinearOrder.lift' evMarkKey evMarkKey_injective

noncomputable def rootPair (x : PointedPlaneRep EVMark) (i : Fin x.1.rootDegree) : EVMark :=
  x.2 (rootChildIndex x.1 i)

noncomputable def rootPairsMultiset (x : PointedPlaneRep EVMark) : Multiset EVMark :=
  (Finset.univ : Finset (Fin x.1.rootDegree)).val.map (rootPair x)

lemma rootPairsMultiset_card (x : PointedPlaneRep EVMark) :
    (rootPairsMultiset x).card = x.1.rootDegree := by
  simp [rootPairsMultiset]

lemma eq_singleton_of_adj_root {t : PlaneTree} {v : t.Vertex}
    (hv : t.vertexGraph.Adj ⟨[], PlaneTree.isVertex_nil t⟩ v) :
    ∃ j : Fin t.rootDegree, v.1 = [j.val] := by
  have hv' := (pointed_vertexGraph_adj_iff (t := t)
    (u := ⟨[], PlaneTree.isVertex_nil t⟩) (v := v)).mp hv
  rcases hv' with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact (h1 rfl).elim
  · let j := v.1.getLast h1
    have h2' : v.1.dropLast = [] := by simpa using h2
    have haddr : v.1 = [j] := by
      calc v.1 = v.1.dropLast ++ [j] := (List.dropLast_append_getLast h1).symm
        _ = [] ++ [j] := by rw [h2']
        _ = [j] := rfl
    have hj : j < t.rootDegree := by
      have hv' : t.IsVertex [j] := by
        rw [← haddr]
        exact v.2
      exact (PlaneTree.isVertex_singleton_iff t j).mp hv'
    exact ⟨⟨j, hj⟩, haddr⟩

lemma exists_rootChild_equiv_of_iso {x y : PointedPlaneRep EVMark}
    (h : PointedPlaneRepIso x y) :
    ∃ e : Fin x.1.rootDegree ≃ Fin y.1.rootDegree,
      ∀ i, rootPair x i = rootPair y (e i) := by
  classical
  obtain ⟨f, hf, hmarks⟩ := h
  let rootx : x.1.Vertex := ⟨[], PlaneTree.isVertex_nil x.1⟩
  let rooty : y.1.Vertex := ⟨[], PlaneTree.isVertex_nil y.1⟩
  have hfroot : f rootx = rooty := hf.1
  have hchild (i : Fin x.1.rootDegree) :
      ∃ j : Fin y.1.rootDegree,
        f (pointedPlaneNonRootVertex x (rootChildIndex x.1 i)) =
          pointedPlaneNonRootVertex y (rootChildIndex y.1 j) := by
    let u := pointedPlaneNonRootVertex x (rootChildIndex x.1 i)
    have hu_addr : u.1 = [i.val] := nonRootDfsAddress_rootChildIndex x.1 i
    have hu_adj : x.1.vertexGraph.Adj rootx u := by
      have h := (pointed_vertexGraph_adj_iff (t := x.1) (u := rootx) (v := u)).mpr
        (Or.inr ⟨by simp [u, hu_addr], by rw [hu_addr]; rfl⟩)
      exact h
    have hv_adj : y.1.vertexGraph.Adj rooty (f u) := by
      have := (hf.2 rootx u).mp hu_adj
      rwa [hfroot] at this
    obtain ⟨j, hj⟩ := eq_singleton_of_adj_root hv_adj
    refine ⟨j, ?_⟩
    apply Subtype.ext
    change (f u).1 = nonRootDfsAddress y.1 (rootChildIndex y.1 j)
    rw [nonRootDfsAddress_rootChildIndex, hj]
  choose e he using hchild
  have he_inj : Function.Injective e := by
    intro i j hij
    have h1 : f (pointedPlaneNonRootVertex x (rootChildIndex x.1 i)) =
        f (pointedPlaneNonRootVertex x (rootChildIndex x.1 j)) := by
      rw [he i, he j, hij]
    have h2 := f.injective h1
    have h3 : nonRootDfsAddress x.1 (rootChildIndex x.1 i) =
        nonRootDfsAddress x.1 (rootChildIndex x.1 j) := congrArg Subtype.val h2
    rw [nonRootDfsAddress_rootChildIndex, nonRootDfsAddress_rootChildIndex] at h3
    exact Fin.ext (by simpa using congrArg (fun l : List ℕ => l.headD 0) h3)
  have hsurj : Function.Surjective e := by
    intro j
    let v := pointedPlaneNonRootVertex y (rootChildIndex y.1 j)
    let u := f.symm v
    have hv_addr : v.1 = [j.val] := nonRootDfsAddress_rootChildIndex y.1 j
    have hv_adj : y.1.vertexGraph.Adj rooty v :=
      (pointed_vertexGraph_adj_iff (t := y.1) (u := rooty) (v := v)).mpr
        (Or.inr ⟨by simp [v, hv_addr], by rw [hv_addr]; rfl⟩)
    have hsymm_root : f.symm rooty = rootx := by
      apply f.injective
      simp [hfroot]
    have hu_adj : x.1.vertexGraph.Adj rootx u := by
      have h := (hf.2 (f.symm rooty) (f.symm v)).mpr (by simpa using hv_adj)
      simpa [u, hsymm_root] using h
    obtain ⟨i, hi⟩ := eq_singleton_of_adj_root hu_adj
    refine ⟨i, ?_⟩
    have hu_eq : u = pointedPlaneNonRootVertex x (rootChildIndex x.1 i) := by
      apply Subtype.ext
      change u.1 = nonRootDfsAddress x.1 (rootChildIndex x.1 i)
      rw [nonRootDfsAddress_rootChildIndex, hi]
    have hfu : f (pointedPlaneNonRootVertex x (rootChildIndex x.1 i)) = v := by
      rw [← hu_eq]
      exact f.apply_symm_apply v
    have h2 : pointedPlaneNonRootVertex y (rootChildIndex y.1 (e i)) =
        pointedPlaneNonRootVertex y (rootChildIndex y.1 j) := by
      rw [← he i, hfu]
    have h3 : nonRootDfsAddress y.1 (rootChildIndex y.1 (e i)) =
        nonRootDfsAddress y.1 (rootChildIndex y.1 j) := congrArg Subtype.val h2
    rw [nonRootDfsAddress_rootChildIndex, nonRootDfsAddress_rootChildIndex] at h3
    exact Fin.ext (by simpa using h3)
  have hbij : Function.Bijective e := ⟨he_inj, hsurj⟩
  let eEquiv : Fin x.1.rootDegree ≃ Fin y.1.rootDegree := Equiv.ofBijective e hbij
  refine ⟨eEquiv, ?_⟩
  intro i
  let i' := rootChildIndex x.1 i
  obtain ⟨j', hj'addr, hj'mark⟩ := hmarks i'
  have hfeq : f (pointedPlaneNonRootVertex x i') =
      pointedPlaneNonRootVertex y (rootChildIndex y.1 (e i)) := he i
  have hlu : nonRootDfsAddress y.1 j' =
      nonRootDfsAddress y.1 (rootChildIndex y.1 (e i)) := by
    rw [← hj'addr]
    exact congrArg Subtype.val hfeq
  have hjj : j' = rootChildIndex y.1 (e i) := nonRootDfsAddress_injective y.1 hlu
  change x.2 (rootChildIndex x.1 i) = y.2 (rootChildIndex y.1 (e i))
  rw [← hjj, hj'mark]

lemma rootPairsMultiset_eq_of_iso {x y : PointedPlaneRep EVMark}
    (h : PointedPlaneRepIso x y) :
    rootPairsMultiset x = rootPairsMultiset y := by
  obtain ⟨e, he⟩ := exists_rootChild_equiv_of_iso h
  unfold rootPairsMultiset
  have h1 : (Finset.univ : Finset (Fin x.1.rootDegree)).val.map (rootPair x) =
      (Finset.univ : Finset (Fin x.1.rootDegree)).val.map (fun i => rootPair y (e i)) := by
    apply Multiset.map_congr rfl
    intro i _
    exact he i
  have h2 : (Finset.univ : Finset (Fin x.1.rootDegree)).val.map (fun i => rootPair y (e i)) =
      ((Finset.map e.toEmbedding (Finset.univ : Finset (Fin x.1.rootDegree))).val).map (rootPair y) := by
    rw [Finset.map_val, Multiset.map_map]
    rfl
  have h3 : (Finset.map e.toEmbedding (Finset.univ : Finset (Fin x.1.rootDegree))) =
      (Finset.univ : Finset (Fin y.1.rootDegree)) := Finset.univ_map_equiv_to_embedding e
  rw [h1, h2, h3]

noncomputable def sortedRootPairs (x : PointedPlaneRep EVMark) : List EVMark :=
  Multiset.sort (rootPairsMultiset x) (· ≤ ·)

lemma sortedRootPairs_length (x : PointedPlaneRep EVMark) :
    (sortedRootPairs x).length = x.1.rootDegree := by
  rw [sortedRootPairs, Multiset.length_sort, rootPairsMultiset_card]

noncomputable def rootMarksDistinct (x : PointedPlaneRep EVMark) : Prop :=
  Multiset.Nodup ((rootPairsMultiset x).map Prod.fst)

noncomputable def rootLabelsAllSome (x : PointedPlaneRep EVMark) : Prop :=
  ∀ p ∈ rootPairsMultiset x, ∃ z : ℤ, p.2 = some z

noncomputable def vertexLabelKey (l : VertexLabel) : ℤ := l.getD 0

noncomputable def labelKey (p : EVMark) : ℤ := vertexLabelKey p.2

noncomputable def rootLabelsDistinct (x : PointedPlaneRep EVMark) : Prop :=
  Multiset.Nodup ((rootPairsMultiset x).map labelKey)

noncomputable def rootGood (x : PointedPlaneRep EVMark) : Prop :=
  rootMarksDistinct x ∧ rootLabelsAllSome x ∧ rootLabelsDistinct x

noncomputable def neighbourVectorIntGood (x : PointedPlaneRep EVMark) :
    Σ d : ℕ, Fin d → ℤ :=
  ⟨x.1.rootDegree, fun r =>
    match (sortedRootPairs x).getD r.val (0, (none : VertexLabel)) with
    | (_, some z) => z
    | (_, none) => 0⟩

noncomputable def neighbourVectorIntRep (x : PointedPlaneRep EVMark) :
    Σ d : ℕ, Fin d → ℤ := by
  classical
  exact if h : rootGood x then neighbourVectorIntGood x else ⟨0, fun _ => 0⟩

lemma sigma_fin_eq {dx dy : ℕ} (h : dx = dy) {f : Fin dx → ℤ} {g : Fin dy → ℤ}
    (hf : ∀ r : Fin dx, f r = g (Fin.cast h r)) :
    (⟨dx, f⟩ : Σ d : ℕ, Fin d → ℤ) = ⟨dy, g⟩ := by
  cases h
  congr
  funext r
  exact hf r

lemma rootGood_congr {x y : PointedPlaneRep EVMark} (h : PointedPlaneRepIso x y) :
    rootGood x ↔ rootGood y := by
  have hmult := rootPairsMultiset_eq_of_iso h
  unfold rootGood rootMarksDistinct rootLabelsAllSome rootLabelsDistinct
  rw [hmult]

lemma rootDegree_eq_of_iso {x y : PointedPlaneRep EVMark} (h : PointedPlaneRepIso x y) :
    x.1.rootDegree = y.1.rootDegree := by
  have hmult := rootPairsMultiset_eq_of_iso h
  have hcard := congrArg Multiset.card hmult
  simpa [rootPairsMultiset_card] using hcard

lemma neighbourVectorIntRep_eq_of_iso {x y : PointedPlaneRep EVMark}
    (h : PointedPlaneRepIso x y) :
    neighbourVectorIntRep x = neighbourVectorIntRep y := by
  have hmult := rootPairsMultiset_eq_of_iso h
  have hgood := rootGood_congr h
  have hdeg := rootDegree_eq_of_iso h
  have hsort : sortedRootPairs x = sortedRootPairs y := by
    simp [sortedRootPairs, hmult]
  by_cases hx : rootGood x
  · have hy : rootGood y := hgood.mp hx
    rw [neighbourVectorIntRep, dite_eq_left hx, neighbourVectorIntRep, dite_eq_left hy]
    apply sigma_fin_eq hdeg
    intro r
    simp only [hsort]
    rfl
  · have hy : ¬rootGood y := fun h => hx (hgood.mpr h)
    rw [neighbourVectorIntRep, dite_eq_right hx, neighbourVectorIntRep, dite_eq_right hy]

noncomputable def rootLabelsImage (x : PointedPlaneRep EVMark) : Finset VertexLabel := by
  classical
  exact (Finset.univ : Finset (Fin x.1.rootDegree)).image (fun i => (rootPair x i).2)

noncomputable def targetLabelFun (z : Σ d : ℕ, Fin d → ℤ) : Fin z.1 → VertexLabel :=
  fun i => some (z.2 i)

noncomputable def targetLabelsImage (z : Σ d : ℕ, Fin d → ℤ) : Finset VertexLabel := by
  classical
  exact (Finset.univ : Finset (Fin z.1)).image (targetLabelFun z)

noncomputable def labelMatches (z : Σ d : ℕ, Fin d → ℤ) (x : PointedPlaneRep EVMark) : Prop :=
  (rootPairsMultiset x).map Prod.snd =
    (Finset.univ : Finset (Fin z.1)).val.map (targetLabelFun z)

noncomputable def markOfLabel (z : Σ d : ℕ, Fin d → ℤ) (x : PointedPlaneRep EVMark)
    (i : Fin z.1) : ℝ := by
  classical
  exact ∑ j : Fin x.1.rootDegree,
    if (rootPair x j).2 = targetLabelFun z i then (rootPair x j).1 else 0

lemma rootLabelsImage_eq_of_iso {x y : PointedPlaneRep EVMark}
    (h : PointedPlaneRepIso x y) :
    rootLabelsImage x = rootLabelsImage y := by
  obtain ⟨e, he⟩ := exists_rootChild_equiv_of_iso h
  unfold rootLabelsImage
  ext l
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, hi⟩
    refine ⟨e i, ?_⟩
    rw [← he i]
    exact hi
  · rintro ⟨j, hj⟩
    refine ⟨e.symm j, ?_⟩
    have h := he (e.symm j)
    simp only [Equiv.apply_symm_apply] at h
    rw [h]
    exact hj

lemma labelMatches_congr (z : Σ d : ℕ, Fin d → ℤ) {x y : PointedPlaneRep EVMark}
    (h : PointedPlaneRepIso x y) :
    labelMatches z x ↔ labelMatches z y := by
  unfold labelMatches
  rw [rootPairsMultiset_eq_of_iso h]

lemma markOfLabel_eq_of_iso (z : Σ d : ℕ, Fin d → ℤ) {x y : PointedPlaneRep EVMark}
    (h : PointedPlaneRepIso x y) (i : Fin z.1) :
    markOfLabel z x i = markOfLabel z y i := by
  classical
  obtain ⟨e, he⟩ := exists_rootChild_equiv_of_iso h
  unfold markOfLabel
  exact Fintype.sum_equiv e
    (fun j : Fin x.1.rootDegree =>
      if (rootPair x j).2 = targetLabelFun z i then (rootPair x j).1 else 0)
    (fun k : Fin y.1.rootDegree =>
      if (rootPair y k).2 = targetLabelFun z i then (rootPair y k).1 else 0)
    (fun j => by rw [he j])

noncomputable def clamp01 (t : ℝ) : ℝ := max 0 (min 1 t)

lemma clamp01_continuous : Continuous clamp01 := by
  unfold clamp01
  exact continuous_const.max (continuous_const.min continuous_id)

lemma clamp01_nonneg (t : ℝ) : 0 ≤ clamp01 t := le_max_left _ _

lemma clamp01_le_one (t : ℝ) : clamp01 t ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

noncomputable def adjacentProduct (d : ℕ) (f : Fin d → ℝ) (g : ℝ → ℝ) : ℝ :=
  ∏ i : Fin d, if h : i.val + 1 < d then g (f ⟨i.val + 1, h⟩ - f i) else 1

noncomputable def lowerApprox (z : Σ d : ℕ, Fin d → ℤ) (k : ℕ) (x : PointedPlaneRep EVMark) : ℝ := by
  classical
  exact if labelMatches z x then
    adjacentProduct z.1 (markOfLabel z x) (fun t => clamp01 ((k : ℝ) * t))
  else 0

noncomputable def upperApprox (z : Σ d : ℕ, Fin d → ℤ) (k : ℕ) (x : PointedPlaneRep EVMark) : ℝ := by
  classical
  exact if labelMatches z x then
    adjacentProduct z.1 (markOfLabel z x) (fun t => clamp01 (1 + (k : ℝ) * t))
  else 0

lemma lowerApprox_eq_of_iso (z : Σ d : ℕ, Fin d → ℤ) (k : ℕ)
    {x y : PointedPlaneRep EVMark} (h : PointedPlaneRepIso x y) :
    lowerApprox z k x = lowerApprox z k y := by
  unfold lowerApprox
  rw [propext (labelMatches_congr z h)]
  have hmark : markOfLabel z x = markOfLabel z y := funext (markOfLabel_eq_of_iso z h)
  rw [hmark]

lemma upperApprox_eq_of_iso (z : Σ d : ℕ, Fin d → ℤ) (k : ℕ)
    {x y : PointedPlaneRep EVMark} (h : PointedPlaneRepIso x y) :
    upperApprox z k x = upperApprox z k y := by
  unfold upperApprox
  rw [propext (labelMatches_congr z h)]
  have hmark : markOfLabel z x = markOfLabel z y := funext (markOfLabel_eq_of_iso z h)
  rw [hmark]


/-! ### Ordering conditions and the countably many fibres -/

noncomputable def gapsPositive (z : Σ d : ℕ, Fin d → ℤ) (x : PointedPlaneRep EVMark) : Prop :=
  ∀ i j : Fin z.1, i < j → markOfLabel z x i < markOfLabel z x j

noncomputable def gapsNonneg (z : Σ d : ℕ, Fin d → ℤ) (x : PointedPlaneRep EVMark) : Prop :=
  ∀ i j : Fin z.1, i < j → markOfLabel z x i ≤ markOfLabel z x j

lemma gapsPositive_congr (z : Σ d : ℕ, Fin d → ℤ) {x y : PointedPlaneRep EVMark}
    (h : PointedPlaneRepIso x y) :
    gapsPositive z x ↔ gapsPositive z y := by
  unfold gapsPositive
  constructor <;> intro hxy i j hij
  · rw [← markOfLabel_eq_of_iso z h i, ← markOfLabel_eq_of_iso z h j]
    exact hxy i j hij
  · rw [markOfLabel_eq_of_iso z h i, markOfLabel_eq_of_iso z h j]
    exact hxy i j hij

lemma gapsNonneg_congr (z : Σ d : ℕ, Fin d → ℤ) {x y : PointedPlaneRep EVMark}
    (h : PointedPlaneRepIso x y) :
    gapsNonneg z x ↔ gapsNonneg z y := by
  unfold gapsNonneg
  constructor <;> intro hxy i j hij
  · rw [← markOfLabel_eq_of_iso z h i, ← markOfLabel_eq_of_iso z h j]
    exact hxy i j hij
  · rw [markOfLabel_eq_of_iso z h i, markOfLabel_eq_of_iso z h j]
    exact hxy i j hij

/-! ### Descent to pointed EV trees -/

noncomputable def neighbourVectorIntPlane :
    PointedEdgeMarkedPlaneTree EVMark → Σ d : ℕ, Fin d → ℤ :=
  Quotient.lift neighbourVectorIntRep (fun _ _ h => neighbourVectorIntRep_eq_of_iso h)

noncomputable def neighbourVectorIntTree (q : PointedEdgeMarkedTree EVMark) :
    Σ d : ℕ, Fin d → ℤ :=
  neighbourVectorIntPlane (pointedTruncate 1 q)

noncomputable def neighbourVectorIntEV (q : PointedEVTree) : Σ d : ℕ, Fin d → ℤ :=
  neighbourVectorIntTree q.body

noncomputable def toRealVector (z : Σ d : ℕ, Fin d → ℤ) : VectorSpace :=
  ⟨z.1, fun r => (z.2 r : ℝ)⟩

noncomputable def neighbourVectorEV (q : PointedEVTree) : VectorSpace :=
  toRealVector (neighbourVectorIntEV q)

noncomputable def rootGoodPlane : PointedEdgeMarkedPlaneTree EVMark → Prop :=
  Quotient.lift rootGood (fun _ _ h => propext (rootGood_congr h))

noncomputable def rootGoodTree (q : PointedEdgeMarkedTree EVMark) : Prop :=
  rootGoodPlane (pointedTruncate 1 q)

noncomputable def rootGoodEV (q : PointedEVTree) : Prop :=
  rootGoodTree q.body

noncomputable def labelMatchesPlane (z : Σ d : ℕ, Fin d → ℤ) :
    PointedEdgeMarkedPlaneTree EVMark → Prop :=
  Quotient.lift (labelMatches z) (fun _ _ h => propext (labelMatches_congr z h))

noncomputable def labelMatchesTree (z : Σ d : ℕ, Fin d → ℤ)
    (q : PointedEdgeMarkedTree EVMark) : Prop :=
  labelMatchesPlane z (pointedTruncate 1 q)

noncomputable def labelMatchesEV (z : Σ d : ℕ, Fin d → ℤ) (q : PointedEVTree) : Prop :=
  labelMatchesTree z q.body

noncomputable def gapsPositivePlane (z : Σ d : ℕ, Fin d → ℤ) :
    PointedEdgeMarkedPlaneTree EVMark → Prop :=
  Quotient.lift (gapsPositive z) (fun _ _ h => propext (gapsPositive_congr z h))

noncomputable def gapsPositiveTree (z : Σ d : ℕ, Fin d → ℤ)
    (q : PointedEdgeMarkedTree EVMark) : Prop :=
  gapsPositivePlane z (pointedTruncate 1 q)

noncomputable def gapsPositiveEV (z : Σ d : ℕ, Fin d → ℤ) (q : PointedEVTree) : Prop :=
  gapsPositiveTree z q.body

noncomputable def gapsNonnegPlane (z : Σ d : ℕ, Fin d → ℤ) :
    PointedEdgeMarkedPlaneTree EVMark → Prop :=
  Quotient.lift (gapsNonneg z) (fun _ _ h => propext (gapsNonneg_congr z h))

noncomputable def gapsNonnegTree (z : Σ d : ℕ, Fin d → ℤ)
    (q : PointedEdgeMarkedTree EVMark) : Prop :=
  gapsNonnegPlane z (pointedTruncate 1 q)

noncomputable def gapsNonnegEV (z : Σ d : ℕ, Fin d → ℤ) (q : PointedEVTree) : Prop :=
  gapsNonnegTree z q.body

noncomputable def fibreEV (z : Σ d : ℕ, Fin d → ℤ) (q : PointedEVTree) : Prop :=
  labelMatchesEV z q ∧ gapsPositiveEV z q

noncomputable def upperFibreEV (z : Σ d : ℕ, Fin d → ℤ) (q : PointedEVTree) : Prop :=
  labelMatchesEV z q ∧ gapsNonnegEV z q

noncomputable def lowerApproxPlane (z : Σ d : ℕ, Fin d → ℤ) (k : ℕ) :
    PointedEdgeMarkedPlaneTree EVMark → ℝ :=
  Quotient.lift (lowerApprox z k) (fun _ _ h => lowerApprox_eq_of_iso z k h)

noncomputable def lowerApproxTree (z : Σ d : ℕ, Fin d → ℤ) (k : ℕ)
    (q : PointedEdgeMarkedTree EVMark) : ℝ :=
  lowerApproxPlane z k (pointedTruncate 1 q)

noncomputable def lowerApproxEV (z : Σ d : ℕ, Fin d → ℤ) (k : ℕ) (q : PointedEVTree) : ℝ :=
  lowerApproxTree z k q.body

noncomputable def upperApproxPlane (z : Σ d : ℕ, Fin d → ℤ) (k : ℕ) :
    PointedEdgeMarkedPlaneTree EVMark → ℝ :=
  Quotient.lift (upperApprox z k) (fun _ _ h => upperApprox_eq_of_iso z k h)

noncomputable def upperApproxTree (z : Σ d : ℕ, Fin d → ℤ) (k : ℕ)
    (q : PointedEdgeMarkedTree EVMark) : ℝ :=
  upperApproxPlane z k (pointedTruncate 1 q)

noncomputable def upperApproxEV (z : Σ d : ℕ, Fin d → ℤ) (k : ℕ) (q : PointedEVTree) : ℝ :=
  upperApproxTree z k q.body

/-! ### Comparing sorted root pairs with the indices -/

lemma sortedRootPairs_getD_eq_get (x : PointedPlaneRep EVMark) (r : Fin x.1.rootDegree) :
    (sortedRootPairs x).getD r.val (0, (none : VertexLabel)) =
      (sortedRootPairs x)[r.val]'(by rw [sortedRootPairs_length]; exact r.isLt) := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [sortedRootPairs_length]; exact r.isLt)]
  rfl

lemma mem_sortedRootPairs_iff {x : PointedPlaneRep EVMark} {p : EVMark} :
    p ∈ sortedRootPairs x ↔ p ∈ rootPairsMultiset x := by
  rw [sortedRootPairs, Multiset.mem_sort]

lemma rootLabelsImage_eq_toFinset (x : PointedPlaneRep EVMark) :
    rootLabelsImage x = ((rootPairsMultiset x).map Prod.snd).toFinset := by
  classical
  ext l
  rw [Multiset.mem_toFinset, Multiset.mem_map]
  unfold rootLabelsImage rootPairsMultiset
  rw [Finset.mem_image]
  constructor
  · rintro ⟨i, _, hi⟩
    exact ⟨rootPair x i, Multiset.mem_map.mpr ⟨i, by simp, rfl⟩, hi⟩
  · rintro ⟨p, hp, hp2⟩
    rcases Multiset.mem_map.mp hp with ⟨i, _, rfl⟩
    exact ⟨i, by simp, hp2⟩

lemma targetLabelsImage_eq_toFinset (z : Σ d : ℕ, Fin d → ℤ) :
    targetLabelsImage z =
      (Multiset.map (targetLabelFun z) (Finset.univ : Finset (Fin z.1)).val).toFinset := by
  classical
  ext l
  rw [Multiset.mem_toFinset, Multiset.mem_map]
  unfold targetLabelsImage
  rw [Finset.mem_image]
  constructor
  · rintro ⟨i, _, hi⟩
    exact ⟨i, by simp, hi⟩
  · rintro ⟨i, _, hi2⟩
    exact ⟨i, by simp, hi2⟩

lemma sortedRootPairs_map_snd_eq (x : PointedPlaneRep EVMark) :
    ((sortedRootPairs x).map Prod.snd : Multiset VertexLabel) =
      (rootPairsMultiset x).map Prod.snd := by
  have h : (sortedRootPairs x : Multiset EVMark) = rootPairsMultiset x := by
    rw [sortedRootPairs, Multiset.sort_eq]
  simpa using congrArg (Multiset.map Prod.snd) h

lemma list_map_getD_snd_eq (L : List EVMark) (d : ℕ) (hL : L.length = d) :
    (List.finRange d).map (fun i : Fin d => (L.getD i.val (0, (none : VertexLabel))).snd) =
      L.map Prod.snd := by
  apply List.ext_getElem
  · simp [hL]
  · intro i hi1 hi2
    simp only [List.length_map, List.length_finRange] at hi1
    simp only [List.length_map] at hi2
    have hi : i < L.length := hi2
    have h1 : i < (List.finRange d).length := by simpa using hi1
    have hmap1 : i < (List.map (fun i : Fin d => (L.getD i.val (0, (none : VertexLabel))).snd)
        (List.finRange d)).length := by simpa using h1
    have hget1 : (List.finRange d)[i]'h1 = (⟨i, by omega⟩ : Fin d) := by
      simp [List.getElem_finRange]
    rw [List.getElem_map (h := hmap1), hget1]
    have hget2 : L.getD i (0, (none : VertexLabel)) = L[i]'hi := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
      rfl
    rw [hget2, List.getElem_map]

/-! ### Characterizing the good locus and the fibres -/

lemma mem_rootPairsMultiset_iff {x : PointedPlaneRep EVMark} {p : EVMark} :
    p ∈ rootPairsMultiset x ↔ ∃ j : Fin x.1.rootDegree, rootPair x j = p := by
  unfold rootPairsMultiset
  rw [show (Finset.univ : Finset (Fin x.1.rootDegree)).val = List.finRange x.1.rootDegree from rfl]
  rw [Multiset.mem_map]
  constructor
  · rintro ⟨j, _, hj⟩; exact ⟨j, hj⟩
  · rintro ⟨j, hj⟩; exact ⟨j, by simp, hj⟩

lemma rootMarksDistinct_iff_list (x : PointedPlaneRep EVMark) :
    rootMarksDistinct x ↔
      ((List.finRange x.1.rootDegree).map (fun j => (rootPair x j).1)).Nodup := by
  unfold rootMarksDistinct rootPairsMultiset
  rw [show (Finset.univ : Finset (Fin x.1.rootDegree)).val = List.finRange x.1.rootDegree from rfl]
  simp only [Multiset.map_coe, Multiset.coe_nodup, List.map_map]
  rfl

lemma rootLabelsDistinct_iff_list (x : PointedPlaneRep EVMark) :
    rootLabelsDistinct x ↔
      ((List.finRange x.1.rootDegree).map (fun j => labelKey (rootPair x j))).Nodup := by
  unfold rootLabelsDistinct rootPairsMultiset
  rw [show (Finset.univ : Finset (Fin x.1.rootDegree)).val = List.finRange x.1.rootDegree from rfl]
  simp only [Multiset.map_coe, Multiset.coe_nodup, List.map_map]
  rfl

lemma rootLabelsAllSome_iff (x : PointedPlaneRep EVMark) :
    rootLabelsAllSome x ↔ ∀ j : Fin x.1.rootDegree, ∃ z : ℤ, (rootPair x j).2 = some z := by
  constructor
  · intro h j
    exact h (rootPair x j) ((mem_rootPairsMultiset_iff).mpr ⟨j, rfl⟩)
  · intro h p hp
    rcases (mem_rootPairsMultiset_iff.mp hp) with ⟨j, rfl⟩
    exact h j

/-! ### The fibres of the neighbour vector -/

noncomputable def rootPairsList (x : PointedPlaneRep EVMark) : List EVMark :=
  (List.finRange x.1.rootDegree).map (rootPair x)

lemma rootPairsMultiset_eq_coe (x : PointedPlaneRep EVMark) :
    rootPairsMultiset x = ↑(rootPairsList x) := rfl

lemma evMark_le_of_fst_lt {p q : EVMark} (h : p.1 < q.1) : p ≤ q := by
  change evMarkKey p ≤ evMarkKey q
  rw [evMarkKey, evMarkKey]
  simp only [Prod.Lex.le_iff]
  exact Or.inl h


lemma labelKey_rootPair_injective (x : PointedPlaneRep EVMark) (hx : rootLabelsDistinct x)
    {j j' : Fin x.1.rootDegree} (h : labelKey (rootPair x j) = labelKey (rootPair x j')) :
    j = j' := by
  have hnd : ((rootPairsList x).map labelKey).Nodup := by
    rw [← Multiset.coe_nodup]
    change Multiset.Nodup ((rootPairsMultiset x).map labelKey)
    exact hx
  have hinj := List.nodup_iff_injective_get.mp hnd
  have h1 : j.val < ((rootPairsList x).map labelKey).length := by simp [rootPairsList]
  have h2 : j'.val < ((rootPairsList x).map labelKey).length := by simp [rootPairsList]
  have heq : ((rootPairsList x).map labelKey)[j.val]'h1 =
      ((rootPairsList x).map labelKey)[j'.val]'h2 := by
    simpa [rootPairsList, List.getElem_map] using h
  have hfin : (⟨j.val, h1⟩ : Fin ((rootPairsList x).map labelKey).length) =
      ⟨j'.val, h2⟩ := hinj heq
  exact Fin.ext (congrArg (fun k : Fin ((rootPairsList x).map labelKey).length => k.val) hfin)

lemma markOfLabel_eq_mark_of_unique (z : Σ d : ℕ, Fin d → ℤ) (x : PointedPlaneRep EVMark)
    (i : Fin z.1) (j : Fin x.1.rootDegree)
    (hj : (rootPair x j).2 = targetLabelFun z i)
    (huniq : ∀ j' : Fin x.1.rootDegree, (rootPair x j').2 = targetLabelFun z i → j' = j) :
    markOfLabel z x i = (rootPair x j).1 := by
  classical
  unfold markOfLabel
  rw [Finset.sum_eq_single j]
  · simp [hj]
  · intro j' _ hne
    have hne' : (rootPair x j').2 ≠ targetLabelFun z i := fun h => hne (huniq j' h)
    simp [hne']
  · intro hjnot
    exact (hjnot (Finset.mem_univ j)).elim

lemma labelMatches_gapsPositive_imp (z : Σ d : ℕ, Fin d → ℤ) (x : PointedPlaneRep EVMark)
    (hL : labelMatches z x) (hG : gapsPositive z x) :
    rootGood x ∧ neighbourVectorIntRep x = z := by
  classical
  have hzinj : Function.Injective z.2 := by
    intro i j hij
    by_contra hne
    have heq : markOfLabel z x i = markOfLabel z x j := by
      have ht : targetLabelFun z i = targetLabelFun z j := by
        exact congrArg (fun w => (some w : VertexLabel)) hij
      unfold markOfLabel
      rw [ht]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h := hG i j hlt
      linarith
    · have h := hG j i hgt
      linarith
  have hdeg : x.1.rootDegree = z.1 := by
    have hcard := congrArg Multiset.card hL
    simpa [rootPairsMultiset_card] using hcard
  have hmem_label : ∀ j : Fin x.1.rootDegree, ∃ i : Fin z.1,
      (rootPair x j).2 = targetLabelFun z i := by
    intro j
    have hmem : (rootPair x j).2 ∈ (rootPairsMultiset x).map Prod.snd := by
      rw [Multiset.mem_map]
      exact ⟨rootPair x j, (mem_rootPairsMultiset_iff).mpr ⟨j, rfl⟩, rfl⟩
    rw [hL] at hmem
    rcases Multiset.mem_map.mp hmem with ⟨i, _, hi⟩
    exact ⟨i, hi.symm⟩
  have hnodup_labels : ((List.finRange x.1.rootDegree).map (fun j => (rootPair x j).2)).Nodup := by
    have hmap : (rootPairsMultiset x).map Prod.snd =
        ↑((List.finRange x.1.rootDegree).map (fun j => (rootPair x j).2)) := by
      unfold rootPairsMultiset
      rw [show (Finset.univ : Finset (Fin x.1.rootDegree)).val =
        (List.finRange x.1.rootDegree : Multiset (Fin x.1.rootDegree)) from rfl]
      simp only [Multiset.map_coe, List.map_map]
      rfl
    rw [← Multiset.coe_nodup, ← hmap, hL]
    rw [show (Finset.univ : Finset (Fin z.1)).val = (List.finRange z.1 : Multiset (Fin z.1)) from rfl]
    rw [Multiset.map_coe, Multiset.coe_nodup]
    exact (List.nodup_finRange z.1).map (fun {i j} hij => hzinj (Option.some.inj hij))
  have huniq_label : ∀ (i : Fin z.1) (j j' : Fin x.1.rootDegree),
      (rootPair x j).2 = targetLabelFun z i → (rootPair x j').2 = targetLabelFun z i → j = j' := by
    intro i j j' hj hj'
    have hinj := (List.nodup_map_iff_inj_on (List.nodup_finRange x.1.rootDegree)).mp hnodup_labels
    exact hinj j (by simp) j' (by simp) (by rw [hj, hj'])
  have hall : rootLabelsAllSome x := by
    rw [rootLabelsAllSome_iff]
    intro j
    obtain ⟨i, hi⟩ := hmem_label j
    exact ⟨z.2 i, by simpa [targetLabelFun] using hi⟩
  have hmark_eq (i : Fin z.1) (j : Fin x.1.rootDegree)
      (hj : (rootPair x j).2 = targetLabelFun z i) :
      markOfLabel z x i = (rootPair x j).1 := by
    unfold markOfLabel
    rw [Finset.sum_eq_single j]
    · simp [hj]
    · intro j' _ hne
      have hne' : (rootPair x j').2 ≠ targetLabelFun z i := fun h => hne (huniq_label i j' j h hj)
      simp [hne']
    · intro hjnot
      exact (hjnot (Finset.mem_univ j)).elim
  let labelIndex : Fin x.1.rootDegree → Fin z.1 := fun j => Classical.choose (hmem_label j)
  have hlabelIndex (j) : (rootPair x j).2 = targetLabelFun z (labelIndex j) :=
    Classical.choose_spec (hmem_label j)
  have hlabelIndex_inj : Function.Injective labelIndex := by
    intro j j' h
    exact huniq_label (labelIndex j) j j' (hlabelIndex j) (by rw [h]; exact hlabelIndex j')
  have hldist : rootLabelsDistinct x := by
    rw [rootLabelsDistinct_iff_list]
    apply List.Nodup.map_on
    · intro j _ j' _ hjj
      apply hlabelIndex_inj
      apply hzinj
      have h1 : labelKey (rootPair x j) = z.2 (labelIndex j) := by
        rw [labelKey, hlabelIndex j]; rfl
      have h2 : labelKey (rootPair x j') = z.2 (labelIndex j') := by
        rw [labelKey, hlabelIndex j']; rfl
      rw [← h1, ← h2]
      exact hjj
    · exact List.nodup_finRange x.1.rootDegree
  have hmdist : rootMarksDistinct x := by
    rw [rootMarksDistinct_iff_list]
    apply (List.nodup_map_iff_inj_on (List.nodup_finRange x.1.rootDegree)).mpr
    intro j _ j' _ hmark
    by_contra hne
    have hi_ne : labelIndex j ≠ labelIndex j' := fun h => hne (hlabelIndex_inj h)
    have h1 : markOfLabel z x (labelIndex j) = (rootPair x j).1 := hmark_eq _ j (hlabelIndex j)
    have h2 : markOfLabel z x (labelIndex j') = (rootPair x j').1 := hmark_eq _ j' (hlabelIndex j')
    rcases lt_or_gt_of_ne hi_ne with hlt | hgt
    · have := hG (labelIndex j) (labelIndex j') hlt; linarith
    · have := hG (labelIndex j') (labelIndex j) hgt; linarith
  have hgood : rootGood x := ⟨hmdist, hall, hldist⟩
  refine ⟨hgood, ?_⟩
  rw [neighbourVectorIntRep, dite_eq_left hgood]
  let L : List EVMark := (List.finRange z.1).map (fun i => (markOfLabel z x i, targetLabelFun z i))
  have hL_pairwise : L.Pairwise (· ≤ ·) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp only [L, List.getElem_map, List.getElem_finRange]
    have hiz : i < z.1 := by simpa [L] using hi
    have hjz : j < z.1 := by simpa [L] using hj
    have hlt : markOfLabel z x ⟨i, hiz⟩ < markOfLabel z x ⟨j, hjz⟩ := hG _ _ hij
    exact evMark_le_of_fst_lt hlt
  have hL_sub_mem : ∀ p ∈ L, p ∈ rootPairsList x := by
    intro p hp
    rcases List.mem_map.mp hp with ⟨i, _, rfl⟩
    have hmem : targetLabelFun z i ∈ (rootPairsMultiset x).map Prod.snd := by
      rw [hL]
      rw [Multiset.mem_map]
      exact ⟨i, by simp, rfl⟩
    rw [Multiset.mem_map] at hmem
    rcases hmem with ⟨p', hp', hp'snd⟩
    rcases (mem_rootPairsMultiset_iff.mp hp') with ⟨j, rfl⟩
    have hj : (rootPair x j).2 = targetLabelFun z i := hp'snd
    rw [rootPairsList, List.mem_map]
    exact ⟨j, by simp, Prod.ext (hmark_eq i j hj).symm hj⟩
  have hL_nodup : L.Nodup := by
    unfold L
    apply List.Nodup.map_on
    · intro i _ j _ hij
      have hlab : targetLabelFun z i = targetLabelFun z j := congrArg Prod.snd hij
      exact hzinj (Option.some.inj hlab)
    · exact List.nodup_finRange z.1
  have hroot_nodup : (rootPairsList x).Nodup := by
    unfold rootPairsList
    apply (List.nodup_map_iff_inj_on (List.nodup_finRange x.1.rootDegree)).mpr
    intro j _ j' _ hj
    have hlab : (rootPair x j).2 = (rootPair x j').2 := congrArg Prod.snd hj
    have h1 := hlabelIndex j
    have h2 := hlabelIndex j'
    have hfun : targetLabelFun z (labelIndex j) = targetLabelFun z (labelIndex j') := by
      calc targetLabelFun z (labelIndex j) = (rootPair x j).2 := h1.symm
        _ = (rootPair x j').2 := hlab
        _ = targetLabelFun z (labelIndex j') := h2
    have hfun' : z.2 (labelIndex j) = z.2 (labelIndex j') := by
      apply Option.some.inj
      exact hfun
    exact hlabelIndex_inj (hzinj hfun')
  have hL_len : L.length = (rootPairsList x).length := by
    simp only [L, rootPairsList, List.length_map, List.length_finRange]
    exact hdeg.symm
  have hperm : L.Perm (rootPairsList x) :=
    (hL_nodup.subperm hL_sub_mem).perm_of_length_le (by omega)
  have hsort_eq : sortedRootPairs x = L := by
    have h1 : (sortedRootPairs x).Pairwise (· ≤ ·) := Multiset.pairwise_sort _ _
    have h2 : L.Pairwise (· ≤ ·) := hL_pairwise
    have h3 : (sortedRootPairs x).Perm L := by
      apply Multiset.coe_eq_coe.mp
      rw [sortedRootPairs, Multiset.sort_eq]
      exact (Multiset.coe_eq_coe.mpr hperm).symm
    exact List.Perm.eq_of_pairwise' h1 h2 h3
  apply sigma_fin_eq hdeg
  intro r
  have hr : r.val < z.1 := by omega
  change (match (sortedRootPairs x).getD r.val (0, (none : VertexLabel)) with
    | (_, some z) => z
    | (_, none) => 0) = z.2 (Fin.cast hdeg r)
  rw [hsort_eq]
  have hrL : r.val < L.length := by
    simpa [L] using hr
  have hget : (L.getD r.val (0, (none : VertexLabel))) = L[r.val]'hrL := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hrL]
    rfl
  rw [hget]
  simp only [L, List.getElem_map, List.getElem_finRange]
  rfl

lemma sortedRootPairs_map_fst_eq (x : PointedPlaneRep EVMark) :
    ((sortedRootPairs x).map Prod.fst : Multiset ℝ) = (rootPairsMultiset x).map Prod.fst := by
  have h : (sortedRootPairs x : Multiset EVMark) = rootPairsMultiset x := by
    rw [sortedRootPairs, Multiset.sort_eq]
  simpa using congrArg (Multiset.map Prod.fst) h

lemma fst_lt_of_le_ne {p q : EVMark} (hle : p ≤ q) (hne : p.1 ≠ q.1) : p.1 < q.1 := by
  have h := hle
  change evMarkKey p ≤ evMarkKey q at h
  rw [evMarkKey, evMarkKey] at h
  simp only [Prod.Lex.le_iff] at h
  rcases h with h | ⟨heq, _⟩
  · exact h
  · exact (hne heq).elim

lemma sortedRootPairs_getElem_snd (x : PointedPlaneRep EVMark) (hx : rootLabelsAllSome x)
    (i : Fin x.1.rootDegree) :
    ((sortedRootPairs x)[i.val]'(by rw [sortedRootPairs_length]; exact i.isLt)).2 =
      some ((neighbourVectorIntGood x).2 ⟨i.val, i.isLt⟩) := by
  have hi : i.val < (sortedRootPairs x).length := by rw [sortedRootPairs_length]; exact i.isLt
  let q := (sortedRootPairs x)[i.val]'hi
  have hmem : q ∈ rootPairsMultiset x := by
    rw [← mem_sortedRootPairs_iff]
    exact List.getElem_mem hi
  rcases (mem_rootPairsMultiset_iff.mp hmem) with ⟨j, hj⟩
  obtain ⟨w, hw⟩ := (rootLabelsAllSome_iff x).mp hx j
  have hq2 : q.2 = some w := by
    rw [← hj]
    exact hw
  have hget : (sortedRootPairs x).getD i.val (0, (none : VertexLabel)) = q := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
    rfl
  have hz : (neighbourVectorIntGood x).2 ⟨i.val, i.isLt⟩ = w := by
    simp only [neighbourVectorIntGood]
    rw [hget]
    rcases q with ⟨a, b⟩
    simp only at hq2
    simp [hq2]
  rw [hz, hq2]

lemma markOfLabel_eq_sorted_fst (x : PointedPlaneRep EVMark) (hx : rootGood x)
    (i : Fin x.1.rootDegree) :
    markOfLabel (neighbourVectorIntGood x) x
        ⟨i.val, i.isLt⟩ =
      ((sortedRootPairs x)[i.val]'(by rw [sortedRootPairs_length]; exact i.isLt)).1 := by
  classical
  have hxall : rootLabelsAllSome x := hx.2.1
  have hxdist : rootLabelsDistinct x := hx.2.2
  have hi : i.val < (sortedRootPairs x).length := by rw [sortedRootPairs_length]; exact i.isLt
  let z := neighbourVectorIntGood x
  let q := (sortedRootPairs x)[i.val]'hi
  have hq2 : q.2 = targetLabelFun z ⟨i.val, i.isLt⟩ := by
    have := sortedRootPairs_getElem_snd x hxall i
    simpa [z, targetLabelFun] using this
  have hqmem : q ∈ rootPairsMultiset x := by
    rw [← mem_sortedRootPairs_iff]
    exact List.getElem_mem hi
  have hnd : ((sortedRootPairs x).map labelKey).Nodup := by
    rw [← Multiset.coe_nodup]
    have hmap : (↑((sortedRootPairs x).map labelKey) : Multiset ℤ) =
        (rootPairsMultiset x).map labelKey := by
      have h := congrArg (Multiset.map vertexLabelKey)
        (sortedRootPairs_map_snd_eq x)
      rw [Multiset.map_map] at h
      rw [Multiset.map_coe, List.map_map] at h
      change (↑((sortedRootPairs x).map labelKey) : Multiset ℤ) =
        Multiset.map labelKey (rootPairsMultiset x) at h
      exact h
    rw [hmap]
    exact hxdist
  have hunique_q : ∀ j : Fin x.1.rootDegree,
      (rootPair x j).2 = q.2 → rootPair x j = q := by
    intro j hj
    have hmemj : rootPair x j ∈ rootPairsMultiset x := (mem_rootPairsMultiset_iff).mpr ⟨j, rfl⟩
    rw [← mem_sortedRootPairs_iff] at hmemj
    rcases List.mem_iff_getElem.mp hmemj with ⟨k, hk, hget⟩
    have hklt : k < (sortedRootPairs x).length := hk
    have hkeyeq : labelKey ((sortedRootPairs x)[k]'hklt) = labelKey ((sortedRootPairs x)[i.val]'hi) := by
      rw [hget]
      unfold labelKey
      rw [hj]
    have h1 : k < (List.map labelKey (sortedRootPairs x)).length := by simpa using hk
    have h2 : i.val < (List.map labelKey (sortedRootPairs x)).length := by simpa using hi
    have heq : (List.map labelKey (sortedRootPairs x))[k]'h1 =
        (List.map labelKey (sortedRootPairs x))[i.val]'h2 := by
      simpa [List.getElem_map] using hkeyeq
    have hki : k = i.val := congrArg Fin.val (List.nodup_iff_injective_get.mp hnd heq)
    subst hki
    exact hget.symm
  rcases (mem_rootPairsMultiset_iff.mp hqmem) with ⟨j0, hj0⟩
  have hmem_label : ∀ j : Fin x.1.rootDegree,
      (rootPair x j).2 = targetLabelFun z ⟨i.val, i.isLt⟩ →
        j = j0 := by
    intro j hj
    have hqj : (rootPair x j).2 = q.2 := by rw [hj, hq2]
    have h1 : rootPair x j = q := hunique_q j hqj
    have h2 : rootPair x j0 = q := hj0
    have hkey : labelKey (rootPair x j) = labelKey (rootPair x j0) := by rw [h1, h2]
    exact labelKey_rootPair_injective x hxdist hkey
  have := markOfLabel_eq_mark_of_unique z x
    ⟨i.val, i.isLt⟩ j0
    (by rw [hj0, hq2]) (fun j' hj' => hmem_label j' hj')
  simpa [z, q, hj0] using this

lemma rootGood_imp_labelMatches_gapsPositive (x : PointedPlaneRep EVMark) (hx : rootGood x) :
    labelMatches (neighbourVectorIntGood x) x ∧ gapsPositive (neighbourVectorIntGood x) x := by
  classical
  have hxmarks : rootMarksDistinct x := hx.1
  have hxall : rootLabelsAllSome x := hx.2.1
  have hxdist : rootLabelsDistinct x := hx.2.2
  let z := neighbourVectorIntGood x
  have hzdeg : z.1 = x.1.rootDegree := rfl
  -- The sorted pairs, as a list, have the expected second components.
  have hsorted_snd : (sortedRootPairs x).map Prod.snd =
      (List.finRange z.1).map (targetLabelFun z) := by
    apply List.ext_getElem
    · simp only [List.length_map, List.length_finRange]
      rw [sortedRootPairs_length]
      exact hzdeg.symm
    · intro i hi hj
      have hiz : i < x.1.rootDegree := by simpa [sortedRootPairs_length] using hi
      simp only [List.getElem_map, List.getElem_finRange]
      have hs := sortedRootPairs_getElem_snd x hxall ⟨i, hiz⟩
      simpa [z, targetLabelFun] using hs
  have hsorted_snd_multiset : ((sortedRootPairs x).map Prod.snd : Multiset VertexLabel) =
      (rootPairsMultiset x).map Prod.snd := sortedRootPairs_map_snd_eq x
  have hlabel : labelMatches z x := by
    unfold labelMatches
    rw [← hsorted_snd_multiset]
    have hcoe : (↑((sortedRootPairs x).map Prod.snd) : Multiset VertexLabel) =
        ↑((List.finRange z.1).map (targetLabelFun z)) := by
      rw [hsorted_snd]
    rw [hcoe]
    rw [show (Finset.univ : Finset (Fin z.1)).val =
      (List.finRange z.1 : Multiset (Fin z.1)) from rfl, Multiset.map_coe]
  -- Strict increase of the marks attached to the successive labels.
  have hgaps : gapsPositive z x := by
    intro i j hij
    have hiz : i.val < x.1.rootDegree := by omega
    have hjz : j.val < x.1.rootDegree := by omega
    have hmi := markOfLabel_eq_sorted_fst x hx ⟨i.val, hiz⟩
    have hmj := markOfLabel_eq_sorted_fst x hx ⟨j.val, hjz⟩
    change markOfLabel z x i < markOfLabel z x j
    rw [hmi, hmj]
    have hlen := sortedRootPairs_length x
    have hilt : i.val < (sortedRootPairs x).length := by omega
    have hjlt : j.val < (sortedRootPairs x).length := by omega
    have hp : (sortedRootPairs x)[i.val]'hilt ≤ (sortedRootPairs x)[j.val]'hjlt := by
      have hpair := Multiset.pairwise_sort (rootPairsMultiset x) (· ≤ ·)
      rw [List.pairwise_iff_getElem] at hpair
      exact hpair i.val j.val hilt hjlt hij
    have hnd : ((sortedRootPairs x).map Prod.fst).Nodup := by
      rw [← Multiset.coe_nodup, sortedRootPairs_map_fst_eq]
      exact hxmarks
    have hne : ((sortedRootPairs x)[i.val]'hilt).1 ≠
        ((sortedRootPairs x)[j.val]'hjlt).1 := by
      intro heq
      have h1 : i.val < ((sortedRootPairs x).map Prod.fst).length := by simpa using hilt
      have h2 : j.val < ((sortedRootPairs x).map Prod.fst).length := by simpa using hjlt
      have hval : ((sortedRootPairs x).map Prod.fst)[i.val]'h1 =
          ((sortedRootPairs x).map Prod.fst)[j.val]'h2 := by
        simpa [List.getElem_map] using heq
      have hfin : (⟨i.val, h1⟩ : Fin ((sortedRootPairs x).map Prod.fst).length) =
          ⟨j.val, h2⟩ := List.nodup_iff_injective_get.mp hnd hval
      have := congrArg Fin.val hfin
      simp only at this
      omega
    exact fst_lt_of_le_ne hp hne
  exact ⟨hlabel, hgaps⟩

/-! ### Continuity of the sandwich approximations -/

lemma isClopen_labelMatches_fibre (z : Σ d : ℕ, Fin d → ℤ) (t : PlaneTree) :
    IsClopen {x : Fin (t.size - 1) → EVMark | labelMatches z ⟨t, x⟩} := by
  classical
  let F : (Fin (t.size - 1) → EVMark) → (Fin t.rootDegree → VertexLabel) :=
    fun x j => (rootPair ⟨t, x⟩ j).2
  have hcont : Continuous F := by
    apply continuous_pi_iff.mpr
    intro j
    exact continuous_snd.comp (continuous_apply (rootChildIndex t j))
  have hmult : ∀ x : Fin (t.size - 1) → EVMark,
      (rootPairsMultiset ⟨t, x⟩).map Prod.snd =
        Multiset.ofList (List.ofFn (F x)) := by
    intro x
    unfold rootPairsMultiset
    rw [show (Finset.univ : Finset (Fin t.rootDegree)).val = List.finRange t.rootDegree from rfl]
    rw [show (List.finRange t.rootDegree : List (Fin t.rootDegree)) = List.ofFn id from rfl]
    simp [Multiset.map_coe, List.map_ofFn, Function.comp_def, F]
  have hset : {x : Fin (t.size - 1) → EVMark | labelMatches z ⟨t, x⟩} =
      F ⁻¹' {f : Fin t.rootDegree → VertexLabel |
        Multiset.ofList (List.ofFn f) =
          (Finset.univ : Finset (Fin z.1)).val.map (targetLabelFun z)} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_ofPred_eq]
    unfold labelMatches
    rw [hmult x]
  rw [hset]
  exact (isClopen_discrete _).preimage hcont

lemma continuous_markOfLabel_fibre (z : Σ d : ℕ, Fin d → ℤ) (t : PlaneTree) (i : Fin z.1) :
    Continuous (fun x : Fin (t.size - 1) → EVMark => markOfLabel z ⟨t, x⟩ i) := by
  classical
  unfold markOfLabel
  let f : Fin t.rootDegree → (Fin (t.size - 1) → EVMark) → ℝ :=
    fun j x => if (rootPair ⟨t, x⟩ j).2 = targetLabelFun z i then (rootPair ⟨t, x⟩ j).1 else 0
  have hsum := continuous_finsetSum (s := (Finset.univ : Finset (Fin t.rootDegree))) (f := f)
    (by
      intro j _
      have hlabel : Continuous (fun x : Fin (t.size - 1) → EVMark => (rootPair ⟨t, x⟩ j).2) :=
        continuous_snd.comp (continuous_apply (rootChildIndex t j))
      have hmark : Continuous (fun x : Fin (t.size - 1) → EVMark => (rootPair ⟨t, x⟩ j).1) :=
        continuous_fst.comp (continuous_apply (rootChildIndex t j))
      have hclopen : IsClopen {x : Fin (t.size - 1) → EVMark |
          (rootPair ⟨t, x⟩ j).2 = targetLabelFun z i} :=
        (isClopen_discrete {targetLabelFun z i}).preimage hlabel
      apply Continuous.if
      · intro x hx
        rw [hclopen.frontier_eq] at hx
        exact hx.elim
      · exact hmark
      · exact continuous_const)
  simpa [f] using hsum

lemma continuous_adjacentProduct_fibre (z : Σ d : ℕ, Fin d → ℤ) (t : PlaneTree)
    (g : ℝ → ℝ) (hg : Continuous g) :
    Continuous (fun x : Fin (t.size - 1) → EVMark =>
      adjacentProduct z.1 (fun i => markOfLabel z ⟨t, x⟩ i) g) := by
  classical
  unfold adjacentProduct
  apply continuous_finsetProd
  intro i _
  by_cases h : i.val + 1 < z.1
  · simp only [h, ↓reduceDIte]
    apply hg.comp
    exact (continuous_markOfLabel_fibre z t ⟨i.val + 1, h⟩).sub
      (continuous_markOfLabel_fibre z t i)
  · simp only [h, ↓reduceDIte]
    exact continuous_const

lemma continuous_lowerApprox_fibre (z : Σ d : ℕ, Fin d → ℤ) (k : ℕ) (t : PlaneTree) :
    Continuous (fun x : Fin (t.size - 1) → EVMark => lowerApprox z k ⟨t, x⟩) := by
  classical
  unfold lowerApprox
  apply Continuous.if
  · intro x hx
    rw [(isClopen_labelMatches_fibre z t).frontier_eq] at hx
    exact hx.elim
  · exact continuous_adjacentProduct_fibre z t _ ((clamp01_continuous).comp
      (continuous_const.mul continuous_id))
  · exact continuous_const

lemma continuous_upperApprox_fibre (z : Σ d : ℕ, Fin d → ℤ) (k : ℕ) (t : PlaneTree) :
    Continuous (fun x : Fin (t.size - 1) → EVMark => upperApprox z k ⟨t, x⟩) := by
  classical
  unfold upperApprox
  apply Continuous.if
  · intro x hx
    rw [(isClopen_labelMatches_fibre z t).frontier_eq] at hx
    exact hx.elim
  · exact continuous_adjacentProduct_fibre z t _ ((clamp01_continuous).comp
      (continuous_const.add (continuous_const.mul continuous_id)))
  · exact continuous_const

lemma continuous_lowerApproxPlane (z : Σ d : ℕ, Fin d → ℤ) (k : ℕ) :
    Continuous (lowerApproxPlane z k) := by
  apply continuous_quot_lift
  exact continuous_sigma_iff.mpr (fun t => continuous_lowerApprox_fibre z k t)

lemma continuous_upperApproxPlane (z : Σ d : ℕ, Fin d → ℤ) (k : ℕ) :
    Continuous (upperApproxPlane z k) := by
  apply continuous_quot_lift
  exact continuous_sigma_iff.mpr (fun t => continuous_upperApprox_fibre z k t)

lemma continuous_pointedEVTruncate (k : ℕ) : Continuous (pointedEVTruncate k) := by
  rw [continuous_iff_continuousAt]
  intro q
  have h := (tendsto_pointedEV_iff (l := 𝓝 q) (q := fun x : PointedEVTree => x) q).mp tendsto_id
  exact h.2 k

lemma continuous_lowerApproxEV (z : Σ d : ℕ, Fin d → ℤ) (k : ℕ) :
    Continuous (lowerApproxEV z k) := by
  have h1 : Continuous (lowerApproxPlane z k) := continuous_lowerApproxPlane z k
  have h2 : Continuous (fun q : PointedEVTree => (pointedEVTruncate 1 q).2) :=
    continuous_snd.comp (continuous_pointedEVTruncate 1)
  change Continuous (fun q : PointedEVTree => lowerApproxPlane z k (pointedEVTruncate 1 q).2)
  exact h1.comp h2

lemma continuous_upperApproxEV (z : Σ d : ℕ, Fin d → ℤ) (k : ℕ) :
    Continuous (upperApproxEV z k) := by
  have h1 : Continuous (upperApproxPlane z k) := continuous_upperApproxPlane z k
  have h2 : Continuous (fun q : PointedEVTree => (pointedEVTruncate 1 q).2) :=
    continuous_snd.comp (continuous_pointedEVTruncate 1)
  change Continuous (fun q : PointedEVTree => upperApproxPlane z k (pointedEVTruncate 1 q).2)
  exact h1.comp h2

/-! ### Finite monotonicity and the elementary approximation limits -/

lemma strictMono_fin_iff_adjacent {d : ℕ} (f : Fin d → ℝ) :
    (∀ i j : Fin d, i < j → f i < f j) ↔
      ∀ i : Fin d, ∀ h : i.val + 1 < d, f i < f ⟨i.val + 1, h⟩ := by
  constructor
  · intro h i hi
    exact h i ⟨i.val + 1, hi⟩ (Fin.mk_lt_mk.mpr (Nat.lt_succ_self _))
  · intro h i j hij
    have aux : ∀ k (hk : i.val + 1 + k < d),
        f i < f ⟨i.val + 1 + k, hk⟩ := by
      intro k
      induction k with
      | zero =>
        intro hk
        exact h i hk
      | succ k ih =>
        intro hk
        have hk' : i.val + 1 + k < d := by omega
        have hprev := ih hk'
        have hstep : f ⟨i.val + 1 + k, hk'⟩ < f ⟨i.val + 1 + (k + 1), hk⟩ := by
          have hh := h ⟨i.val + 1 + k, hk'⟩ (by omega)
          simpa [Nat.add_assoc] using hh
        exact hprev.trans hstep
    have hklt : i.val + 1 + (j.val - (i.val + 1)) < d := by omega
    have hres := aux (j.val - (i.val + 1)) hklt
    have heq : (⟨i.val + 1 + (j.val - (i.val + 1)), hklt⟩ : Fin d) = j := by
      apply Fin.ext
      show i.val + 1 + (j.val - (i.val + 1)) = j.val
      omega
    rwa [heq] at hres

lemma monotone_fin_iff_adjacent {d : ℕ} (f : Fin d → ℝ) :
    (∀ i j : Fin d, i < j → f i ≤ f j) ↔
      ∀ i : Fin d, ∀ h : i.val + 1 < d, f i ≤ f ⟨i.val + 1, h⟩ := by
  constructor
  · intro h i hi
    exact h i ⟨i.val + 1, hi⟩ (Fin.mk_lt_mk.mpr (Nat.lt_succ_self _))
  · intro h i j hij
    have aux : ∀ k (hk : i.val + 1 + k < d),
        f i ≤ f ⟨i.val + 1 + k, hk⟩ := by
      intro k
      induction k with
      | zero =>
        intro hk
        exact h i hk
      | succ k ih =>
        intro hk
        have hk' : i.val + 1 + k < d := by omega
        have hprev := ih hk'
        have hstep : f ⟨i.val + 1 + k, hk'⟩ ≤ f ⟨i.val + 1 + (k + 1), hk⟩ := by
          have hh := h ⟨i.val + 1 + k, hk'⟩ (by omega)
          simpa [Nat.add_assoc] using hh
        exact hprev.trans hstep
    have hklt : i.val + 1 + (j.val - (i.val + 1)) < d := by omega
    have hres := aux (j.val - (i.val + 1)) hklt
    have heq : (⟨i.val + 1 + (j.val - (i.val + 1)), hklt⟩ : Fin d) = j := by
      apply Fin.ext
      show i.val + 1 + (j.val - (i.val + 1)) = j.val
      omega
    rwa [heq] at hres

lemma gapsPositive_iff_adjacent (z : Σ d : ℕ, Fin d → ℤ) (x : PointedPlaneRep EVMark) :
    gapsPositive z x ↔
      ∀ i : Fin z.1, ∀ h : i.val + 1 < z.1,
        markOfLabel z x i < markOfLabel z x ⟨i.val + 1, h⟩ :=
  strictMono_fin_iff_adjacent (fun i => markOfLabel z x i)

lemma gapsNonneg_iff_adjacent (z : Σ d : ℕ, Fin d → ℤ) (x : PointedPlaneRep EVMark) :
    gapsNonneg z x ↔
      ∀ i : Fin z.1, ∀ h : i.val + 1 < z.1,
        markOfLabel z x i ≤ markOfLabel z x ⟨i.val + 1, h⟩ :=
  monotone_fin_iff_adjacent (fun i => markOfLabel z x i)

lemma clamp01_mul_tendsto_one {t : ℝ} (ht : 0 < t) :
    Tendsto (fun k : ℕ => clamp01 ((k : ℝ) * t)) atTop (𝓝 1) := by
  have hnat : Tendsto (fun k : ℕ => (k : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have htend : Tendsto (fun k : ℕ => (k : ℝ) * t) atTop atTop :=
    hnat.atTop_mul_const ht
  have hev : ∀ᶠ k : ℕ in atTop, 1 ≤ (k : ℝ) * t := htend.eventually (eventually_ge_atTop 1)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hev] with k hk
  simp [clamp01, min_eq_left hk]

lemma clamp01_mul_eq_zero {t : ℝ} (ht : t ≤ 0) (k : ℕ) :
    clamp01 ((k : ℝ) * t) = 0 := by
  have h : (k : ℝ) * t ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg k) ht
  have h1 : (k : ℝ) * t ≤ 1 := h.trans zero_le_one
  simp [clamp01, min_eq_right h1, max_eq_left h]

lemma clamp01_one_add_eq_one {t : ℝ} (ht : 0 ≤ t) (k : ℕ) :
    clamp01 (1 + (k : ℝ) * t) = 1 := by
  have h : 1 ≤ 1 + (k : ℝ) * t := by
    have := mul_nonneg (Nat.cast_nonneg k) ht
    linarith
  simp [clamp01, min_eq_left h]

lemma clamp01_one_add_tendsto_zero {t : ℝ} (ht : t < 0) :
    Tendsto (fun k : ℕ => clamp01 (1 + (k : ℝ) * t)) atTop (𝓝 0) := by
  have htpos : 0 < -t := by linarith
  have hnat : Tendsto (fun k : ℕ => (k : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have htend : Tendsto (fun k : ℕ => (k : ℝ) * (-t)) atTop atTop :=
    hnat.atTop_mul_const htpos
  have hev : ∀ᶠ k : ℕ in atTop, 1 ≤ (k : ℝ) * (-t) := htend.eventually (eventually_ge_atTop 1)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hev] with k hk
  have hle : 1 + (k : ℝ) * t ≤ 0 := by linarith
  have hle1 : 1 + (k : ℝ) * t ≤ 1 := by
    have := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg k) (le_of_lt ht)
    linarith
  simp [clamp01, min_eq_right hle1, max_eq_left hle]

/-! ### Pointwise bounds and limits of the approximations -/

noncomputable def fibreRep (z : Σ d : ℕ, Fin d → ℤ) (x : PointedPlaneRep EVMark) : Prop :=
  labelMatches z x ∧ gapsPositive z x

noncomputable def upperFibreRep (z : Σ d : ℕ, Fin d → ℤ) (x : PointedPlaneRep EVMark) : Prop :=
  labelMatches z x ∧ gapsNonneg z x

noncomputable def indicatorFibreRep (z : Σ d : ℕ, Fin d → ℤ) (x : PointedPlaneRep EVMark) : ℝ := by
  classical
  exact if fibreRep z x then 1 else 0

noncomputable def indicatorUpperFibreRep (z : Σ d : ℕ, Fin d → ℤ) (x : PointedPlaneRep EVMark) : ℝ := by
  classical
  exact if upperFibreRep z x then 1 else 0

lemma adjacentProduct_nonneg (d : ℕ) (f : Fin d → ℝ) (g : ℝ → ℝ) (hg : ∀ t, 0 ≤ g t) :
    0 ≤ adjacentProduct d f g := by
  unfold adjacentProduct
  apply Finset.prod_nonneg
  intro i _
  split_ifs
  · exact hg _
  · exact zero_le_one

lemma finset_prod_le_one_of_nonneg_le_one {ι : Type*} [DecidableEq ι] {s : Finset ι} {f : ι → ℝ}
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ 1) : ∏ i ∈ s, f i ≤ 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha0 : 0 ≤ f a := h0 a (Finset.mem_insert_self a s)
    have ha1 : f a ≤ 1 := h1 a (Finset.mem_insert_self a s)
    have hs0 : ∀ i ∈ s, 0 ≤ f i := fun i hi => h0 i (Finset.mem_insert_of_mem hi)
    have hs1 : ∀ i ∈ s, f i ≤ 1 := fun i hi => h1 i (Finset.mem_insert_of_mem hi)
    have hs := ih hs0 hs1
    have hprod0 : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg hs0
    simpa using mul_le_mul ha1 hs hprod0 zero_le_one

lemma adjacentProduct_le_one (d : ℕ) (f : Fin d → ℝ) (g : ℝ → ℝ)
    (hg0 : ∀ t, 0 ≤ g t) (hg1 : ∀ t, g t ≤ 1) :
    adjacentProduct d f g ≤ 1 := by
  unfold adjacentProduct
  apply finset_prod_le_one_of_nonneg_le_one
  · intro i _; split_ifs
    · exact hg0 _
    · exact zero_le_one
  · intro i _; split_ifs
    · exact hg1 _
    · exact le_rfl

lemma adjacentProduct_eq_zero_of_zero (d : ℕ) (f : Fin d → ℝ) (g : ℝ → ℝ)
    {i0 : Fin d} (h : i0.val + 1 < d) (hg : g (f ⟨i0.val + 1, h⟩ - f i0) = 0) :
    adjacentProduct d f g = 0 := by
  unfold adjacentProduct
  apply Finset.prod_eq_zero (Finset.mem_univ i0)
  simp [h, hg]

lemma tendsto_prod_zero_of_factor_tendsto_zero {ι : Type*} [DecidableEq ι] {s : Finset ι} {f : ι → ℕ → ℝ}
    (hnonneg : ∀ i ∈ s, ∀ k, 0 ≤ f i k) (hle1 : ∀ i ∈ s, ∀ k, f i k ≤ 1)
    {i0 : ι} (hi0 : i0 ∈ s) (h0 : Tendsto (f i0) atTop (𝓝 0)) :
    Tendsto (fun k => ∏ i ∈ s, f i k) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0 ?_ ?_
  · intro k
    exact Finset.prod_nonneg (fun i hi => hnonneg i hi k)
  · intro k
    change (∏ i ∈ s, f i k) ≤ f i0 k
    rw [← Finset.mul_prod_erase s (fun i => f i k) hi0]
    have hprod : ∏ i ∈ s.erase i0, f i k ≤ 1 := by
      apply finset_prod_le_one_of_nonneg_le_one
      · intro i hi; exact hnonneg i (Finset.mem_of_mem_erase hi) k
      · intro i hi; exact hle1 i (Finset.mem_of_mem_erase hi) k
    calc f i0 k * ∏ i ∈ s.erase i0, f i k ≤ f i0 k * 1 := by
          exact mul_le_mul_of_nonneg_left hprod (hnonneg i0 hi0 k)
      _ = f i0 k := mul_one _

lemma lowerApprox_nonneg (z : Σ d : ℕ, Fin d → ℤ) (k : ℕ) (x : PointedPlaneRep EVMark) :
    0 ≤ lowerApprox z k x := by
  unfold lowerApprox
  split_ifs
  · exact adjacentProduct_nonneg _ _ _ (fun t => clamp01_nonneg _)
  · exact le_rfl

lemma lowerApprox_le_one (z : Σ d : ℕ, Fin d → ℤ) (k : ℕ) (x : PointedPlaneRep EVMark) :
    lowerApprox z k x ≤ 1 := by
  unfold lowerApprox
  split_ifs
  · exact adjacentProduct_le_one _ _ _ (fun t => clamp01_nonneg _) (fun t => clamp01_le_one _)
  · exact zero_le_one

lemma upperApprox_nonneg (z : Σ d : ℕ, Fin d → ℤ) (k : ℕ) (x : PointedPlaneRep EVMark) :
    0 ≤ upperApprox z k x := by
  unfold upperApprox
  split_ifs
  · exact adjacentProduct_nonneg _ _ _ (fun t => clamp01_nonneg _)
  · exact le_rfl

lemma upperApprox_le_one (z : Σ d : ℕ, Fin d → ℤ) (k : ℕ) (x : PointedPlaneRep EVMark) :
    upperApprox z k x ≤ 1 := by
  unfold upperApprox
  split_ifs
  · exact adjacentProduct_le_one _ _ _ (fun t => clamp01_nonneg _) (fun t => clamp01_le_one _)
  · exact zero_le_one

lemma lowerApprox_le_indicator (z : Σ d : ℕ, Fin d → ℤ) (k : ℕ) (x : PointedPlaneRep EVMark) :
    lowerApprox z k x ≤ indicatorFibreRep z x := by
  classical
  unfold indicatorFibreRep
  by_cases hf : fibreRep z x
  · rw [ite_eq_left hf]
    exact lowerApprox_le_one z k x
  · rw [ite_eq_right hf]
    unfold lowerApprox
    by_cases hL : labelMatches z x
    · simp only [hL, ↓reduceIte]
      have hg : ¬gapsPositive z x := fun hg => hf ⟨hL, hg⟩
      rw [gapsPositive_iff_adjacent] at hg
      push Not at hg
      rcases hg with ⟨i, hi, hle⟩
      have hgap : markOfLabel z x ⟨i.val + 1, hi⟩ - markOfLabel z x i ≤ 0 := by linarith
      have hz : adjacentProduct z.1 (markOfLabel z x) (fun t => clamp01 ((k : ℝ) * t)) = 0 := by
        apply adjacentProduct_eq_zero_of_zero _ _ _ hi
        exact clamp01_mul_eq_zero hgap k
      rw [hz]
    · rw [ite_eq_right hL]

lemma indicator_le_upperApprox (z : Σ d : ℕ, Fin d → ℤ) (k : ℕ) (x : PointedPlaneRep EVMark) :
    indicatorFibreRep z x ≤ upperApprox z k x := by
  classical
  unfold indicatorFibreRep
  by_cases hf : fibreRep z x
  · rw [ite_eq_left hf]
    unfold upperApprox
    simp only [hf.1, ↓reduceIte]
    unfold adjacentProduct
    have hprod : ∏ i : Fin z.1,
        (if h : i.val + 1 < z.1 then
          clamp01 (1 + (k : ℝ) * (markOfLabel z x ⟨i.val + 1, h⟩ - markOfLabel z x i)) else 1) = 1 := by
      apply Finset.prod_eq_one
      intro i _
      by_cases h : i.val + 1 < z.1
      · simp only [h, ↓reduceDIte]
        have hnn : 0 ≤ markOfLabel z x ⟨i.val + 1, h⟩ - markOfLabel z x i := by
          have := hf.2 i ⟨i.val + 1, h⟩ (Fin.mk_lt_mk.mpr (Nat.lt_succ_self _))
          linarith
        exact clamp01_one_add_eq_one hnn k
      · simp [h]
    rw [hprod]
  · rw [ite_eq_right hf]
    exact upperApprox_nonneg z k x

lemma lowerApprox_tendsto (z : Σ d : ℕ, Fin d → ℤ) (x : PointedPlaneRep EVMark) :
    Tendsto (fun k : ℕ => lowerApprox z k x) atTop
      (𝓝 (indicatorFibreRep z x)) := by
  classical
  unfold indicatorFibreRep
  by_cases hf : fibreRep z x
  · rw [ite_eq_left hf]
    unfold lowerApprox
    simp only [hf.1, ↓reduceIte]
    unfold adjacentProduct
    have hprod : Tendsto (fun k : ℕ => ∏ i : Fin z.1,
        (if h : i.val + 1 < z.1 then
          clamp01 ((k : ℝ) * (markOfLabel z x ⟨i.val + 1, h⟩ - markOfLabel z x i)) else 1))
        atTop (𝓝 (∏ i : Fin z.1, (1 : ℝ))) := by
      apply tendsto_finsetProd
      intro i _
      by_cases h : i.val + 1 < z.1
      · simp only [h, ↓reduceDIte]
        have hpos : 0 < markOfLabel z x ⟨i.val + 1, h⟩ - markOfLabel z x i := by
          have := hf.2 i ⟨i.val + 1, h⟩ (Fin.mk_lt_mk.mpr (Nat.lt_succ_self _))
          linarith
        exact clamp01_mul_tendsto_one hpos
      · simp only [h, ↓reduceDIte]
        exact tendsto_const_nhds
    simpa using hprod
  · rw [ite_eq_right hf]
    unfold lowerApprox
    by_cases hL : labelMatches z x
    · simp only [hL, ↓reduceIte]
      have hg : ¬gapsPositive z x := fun hg => hf ⟨hL, hg⟩
      rw [gapsPositive_iff_adjacent] at hg
      push Not at hg
      rcases hg with ⟨i, hi, hle⟩
      have hgap : markOfLabel z x ⟨i.val + 1, hi⟩ - markOfLabel z x i ≤ 0 := by linarith
      have hzero : ∀ k : ℕ, adjacentProduct z.1 (markOfLabel z x)
          (fun t => clamp01 ((k : ℝ) * t)) = 0 := by
        intro k
        apply adjacentProduct_eq_zero_of_zero _ _ _ hi
        exact clamp01_mul_eq_zero hgap k
      simp only [hzero]
      exact tendsto_const_nhds
    · simp only [hL, ↓reduceIte]
      exact tendsto_const_nhds

lemma upperApprox_tendsto (z : Σ d : ℕ, Fin d → ℤ) (x : PointedPlaneRep EVMark) :
    Tendsto (fun k : ℕ => upperApprox z k x) atTop
      (𝓝 (indicatorUpperFibreRep z x)) := by
  classical
  unfold indicatorUpperFibreRep
  by_cases hf : upperFibreRep z x
  · rw [ite_eq_left hf]
    unfold upperApprox
    simp only [hf.1, ↓reduceIte]
    unfold adjacentProduct
    have hprod : Tendsto (fun k : ℕ => ∏ i : Fin z.1,
        (if h : i.val + 1 < z.1 then
          clamp01 (1 + (k : ℝ) * (markOfLabel z x ⟨i.val + 1, h⟩ - markOfLabel z x i)) else 1))
        atTop (𝓝 (∏ i : Fin z.1, (1 : ℝ))) := by
      apply tendsto_finsetProd
      intro i _
      by_cases h : i.val + 1 < z.1
      · simp only [h, ↓reduceDIte]
        have hnn : 0 ≤ markOfLabel z x ⟨i.val + 1, h⟩ - markOfLabel z x i := by
          have := hf.2 i ⟨i.val + 1, h⟩ (Fin.mk_lt_mk.mpr (Nat.lt_succ_self _))
          linarith
        have hconst : (fun k : ℕ => clamp01 (1 + (k : ℝ) *
            (markOfLabel z x ⟨i.val + 1, h⟩ - markOfLabel z x i))) = fun _ => (1 : ℝ) := by
          funext k
          exact clamp01_one_add_eq_one hnn k
        rw [hconst]
        exact tendsto_const_nhds
      · simp only [h, ↓reduceDIte]
        exact tendsto_const_nhds
    simpa using hprod
  · rw [ite_eq_right hf]
    unfold upperApprox
    by_cases hL : labelMatches z x
    · simp only [hL, ↓reduceIte]
      have hg : ¬gapsNonneg z x := fun hg => hf ⟨hL, hg⟩
      rw [gapsNonneg_iff_adjacent] at hg
      push Not at hg
      rcases hg with ⟨i, hi, hlt⟩
      have hgap : markOfLabel z x ⟨i.val + 1, hi⟩ - markOfLabel z x i < 0 := by linarith
      have hzero : Tendsto (fun k : ℕ => clamp01 (1 + (k : ℝ) *
          (markOfLabel z x ⟨i.val + 1, hi⟩ - markOfLabel z x i))) atTop (𝓝 0) :=
        clamp01_one_add_tendsto_zero hgap
      let F : Fin z.1 → ℕ → ℝ := fun j k =>
        if h : j.val + 1 < z.1 then
          clamp01 (1 + (k : ℝ) * (markOfLabel z x ⟨j.val + 1, h⟩ - markOfLabel z x j))
        else 1
      have hnonneg : ∀ j ∈ (Finset.univ : Finset (Fin z.1)), ∀ k, 0 ≤ F j k := by
        intro j _ k
        simp only [F]
        split_ifs
        · exact clamp01_nonneg _
        · exact zero_le_one
      have hle1 : ∀ j ∈ (Finset.univ : Finset (Fin z.1)), ∀ k, F j k ≤ 1 := by
        intro j _ k
        simp only [F]
        split_ifs
        · exact clamp01_le_one _
        · exact le_rfl
      have hzeroF : Tendsto (F i) atTop (𝓝 0) := by
        simp only [F, hi, ↓reduceDIte]
        exact hzero
      have hprod_zero := tendsto_prod_zero_of_factor_tendsto_zero hnonneg hle1
        (Finset.mem_univ i) hzeroF
      simpa [F, adjacentProduct] using hprod_zero
    · simp only [hL, ↓reduceIte]
      exact tendsto_const_nhds

/-! ### Evaluating at a plane representative of the radius-one truncation -/

noncomputable def truncRep (q : PointedEVTree) : PointedPlaneRep EVMark :=
  Quotient.out (pointedTruncate 1 q.body)

lemma truncRep_mk (q : PointedEVTree) :
    pointedPlaneMk (truncRep q) = pointedTruncate 1 q.body :=
  Quotient.out_eq _

lemma labelMatchesEV_iff (z : Σ d : ℕ, Fin d → ℤ) (q : PointedEVTree) :
    labelMatchesEV z q ↔ labelMatches z (truncRep q) := by
  unfold labelMatchesEV labelMatchesTree labelMatchesPlane
  rw [← truncRep_mk q]
  rfl

lemma gapsPositiveEV_iff (z : Σ d : ℕ, Fin d → ℤ) (q : PointedEVTree) :
    gapsPositiveEV z q ↔ gapsPositive z (truncRep q) := by
  unfold gapsPositiveEV gapsPositiveTree gapsPositivePlane
  rw [← truncRep_mk q]
  rfl

lemma gapsNonnegEV_iff (z : Σ d : ℕ, Fin d → ℤ) (q : PointedEVTree) :
    gapsNonnegEV z q ↔ gapsNonneg z (truncRep q) := by
  unfold gapsNonnegEV gapsNonnegTree gapsNonnegPlane
  rw [← truncRep_mk q]
  rfl

lemma fibreEV_iff (z : Σ d : ℕ, Fin d → ℤ) (q : PointedEVTree) :
    fibreEV z q ↔ fibreRep z (truncRep q) := by
  unfold fibreEV fibreRep
  rw [labelMatchesEV_iff, gapsPositiveEV_iff]

lemma upperFibreEV_iff (z : Σ d : ℕ, Fin d → ℤ) (q : PointedEVTree) :
    upperFibreEV z q ↔ upperFibreRep z (truncRep q) := by
  unfold upperFibreEV upperFibreRep
  rw [labelMatchesEV_iff, gapsNonnegEV_iff]

lemma rootGoodEV_iff (q : PointedEVTree) :
    rootGoodEV q ↔ rootGood (truncRep q) := by
  unfold rootGoodEV rootGoodTree rootGoodPlane
  rw [← truncRep_mk q]
  rfl

lemma neighbourVectorIntEV_eq (q : PointedEVTree) :
    neighbourVectorIntEV q = neighbourVectorIntRep (truncRep q) := by
  unfold neighbourVectorIntEV neighbourVectorIntTree neighbourVectorIntPlane
  rw [← truncRep_mk q]
  rfl

lemma lowerApproxEV_eq (z : Σ d : ℕ, Fin d → ℤ) (k : ℕ) (q : PointedEVTree) :
    lowerApproxEV z k q = lowerApprox z k (truncRep q) := by
  unfold lowerApproxEV lowerApproxTree lowerApproxPlane
  rw [← truncRep_mk q]
  rfl

lemma upperApproxEV_eq (z : Σ d : ℕ, Fin d → ℤ) (k : ℕ) (q : PointedEVTree) :
    upperApproxEV z k q = upperApprox z k (truncRep q) := by
  unfold upperApproxEV upperApproxTree upperApproxPlane
  rw [← truncRep_mk q]
  rfl

noncomputable def indicatorFibreEV (z : Σ d : ℕ, Fin d → ℤ) (q : PointedEVTree) : ℝ := by
  classical
  exact if fibreEV z q then 1 else 0

noncomputable def indicatorUpperFibreEV (z : Σ d : ℕ, Fin d → ℤ) (q : PointedEVTree) : ℝ := by
  classical
  exact if upperFibreEV z q then 1 else 0

lemma indicatorFibreEV_eq (z : Σ d : ℕ, Fin d → ℤ) (q : PointedEVTree) :
    indicatorFibreEV z q = indicatorFibreRep z (truncRep q) := by
  unfold indicatorFibreEV indicatorFibreRep
  rw [propext (fibreEV_iff z q)]

lemma indicatorUpperFibreEV_eq (z : Σ d : ℕ, Fin d → ℤ) (q : PointedEVTree) :
    indicatorUpperFibreEV z q = indicatorUpperFibreRep z (truncRep q) := by
  unfold indicatorUpperFibreEV indicatorUpperFibreRep
  rw [propext (upperFibreEV_iff z q)]

lemma lowerApproxEV_nonneg (z) (k) (q) : 0 ≤ lowerApproxEV z k q := by
  rw [lowerApproxEV_eq]; exact lowerApprox_nonneg z k _

lemma lowerApproxEV_le_one (z) (k) (q) : lowerApproxEV z k q ≤ 1 := by
  rw [lowerApproxEV_eq]; exact lowerApprox_le_one z k _

lemma upperApproxEV_nonneg (z) (k) (q) : 0 ≤ upperApproxEV z k q := by
  rw [upperApproxEV_eq]; exact upperApprox_nonneg z k _

lemma upperApproxEV_le_one (z) (k) (q) : upperApproxEV z k q ≤ 1 := by
  rw [upperApproxEV_eq]; exact upperApprox_le_one z k _

lemma lowerApproxEV_le_indicator (z) (k) (q) :
    lowerApproxEV z k q ≤ indicatorFibreEV z q := by
  rw [lowerApproxEV_eq, indicatorFibreEV_eq]
  exact lowerApprox_le_indicator z k _

lemma indicator_le_upperApproxEV (z) (k) (q) :
    indicatorFibreEV z q ≤ upperApproxEV z k q := by
  rw [indicatorFibreEV_eq, upperApproxEV_eq]
  exact indicator_le_upperApprox z k _

lemma lowerApproxEV_tendsto (z) (q) :
    Tendsto (fun k : ℕ => lowerApproxEV z k q) atTop (𝓝 (indicatorFibreEV z q)) := by
  have h := lowerApprox_tendsto z (truncRep q)
  rw [← indicatorFibreEV_eq z q] at h
  refine h.congr (fun k => ?_)
  exact (lowerApproxEV_eq z k q).symm

lemma upperApproxEV_tendsto (z) (q) :
    Tendsto (fun k : ℕ => upperApproxEV z k q) atTop (𝓝 (indicatorUpperFibreEV z q)) := by
  have h := upperApprox_tendsto z (truncRep q)
  rw [← indicatorUpperFibreEV_eq z q] at h
  refine h.congr (fun k => ?_)
  exact (upperApproxEV_eq z k q).symm

/-! ### Bounded continuous functions in `[0,1]` and their integrals -/

noncomputable def bcfOf01 (f : PointedEVTree → ℝ) (hf : Continuous f)
    (h0 : ∀ q, 0 ≤ f q) (h1 : ∀ q, f q ≤ 1) : PointedEVTree →ᵇ ℝ≥0 :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun q => ⟨f q, h0 q⟩, Continuous.subtype_mk hf h0⟩
    1 (by
      intro q q'
      rw [NNReal.dist_eq]
      change |f q - f q'| ≤ 1
      have hq0 := h0 q
      have hq1 := h1 q
      have hq'0 := h0 q'
      have hq'1 := h1 q'
      rw [abs_le]
      constructor <;> linarith)

@[simp] lemma bcfOf01_apply (f : PointedEVTree → ℝ) (hf : Continuous f)
    (h0 : ∀ q, 0 ≤ f q) (h1 : ∀ q, f q ≤ 1) (q : PointedEVTree) :
    (bcfOf01 f hf h0 h1 q : ℝ) = f q := rfl

lemma bcfOf01_coe_ennreal (f : PointedEVTree → ℝ) (hf : Continuous f)
    (h0 : ∀ q, 0 ≤ f q) (h1 : ∀ q, f q ≤ 1) (q : PointedEVTree) :
    ((bcfOf01 f hf h0 h1 q : ℝ≥0) : ENNReal) = ENNReal.ofReal (f q) := by
  rw [ENNReal.ofReal_eq_coe_nnreal (h0 q)]
  rfl

noncomputable def lowerApproxBCF (z : Σ d : ℕ, Fin d → ℤ) (k : ℕ) : PointedEVTree →ᵇ ℝ≥0 :=
  bcfOf01 (lowerApproxEV z k) (continuous_lowerApproxEV z k)
    (lowerApproxEV_nonneg z k) (lowerApproxEV_le_one z k)

noncomputable def upperApproxBCF (z : Σ d : ℕ, Fin d → ℤ) (k : ℕ) : PointedEVTree →ᵇ ℝ≥0 :=
  bcfOf01 (upperApproxEV z k) (continuous_upperApproxEV z k)
    (upperApproxEV_nonneg z k) (upperApproxEV_le_one z k)

lemma lintegral_lowerApproxBCF_eq (z) (k) (μ : Measure PointedEVTree) :
    ∫⁻ q, lowerApproxBCF z k q ∂μ =
      ∫⁻ q, ENNReal.ofReal (lowerApproxEV z k q) ∂μ := by
  apply lintegral_congr
  intro q
  exact bcfOf01_coe_ennreal _ _ _ _ q

lemma lintegral_upperApproxBCF_eq (z) (k) (μ : Measure PointedEVTree) :
    ∫⁻ q, upperApproxBCF z k q ∂μ =
      ∫⁻ q, ENNReal.ofReal (upperApproxEV z k q) ∂μ := by
  apply lintegral_congr
  intro q
  exact bcfOf01_coe_ennreal _ _ _ _ q

lemma measurableSet_fibreEV (z : Σ d : ℕ, Fin d → ℤ) :
    MeasurableSet {q : PointedEVTree | fibreEV z q} := by
  have hlim : Tendsto (fun k : ℕ => lowerApproxEV z k) atTop (𝓝 (indicatorFibreEV z)) := by
    rw [tendsto_pi_nhds]
    intro q
    exact lowerApproxEV_tendsto z q
  have hmeas : Measurable (indicatorFibreEV z) :=
    measurable_of_tendsto_metrizable (f := fun k q => lowerApproxEV z k q)
      (fun k => (continuous_lowerApproxEV z k).measurable) hlim
  have hset : {q : PointedEVTree | fibreEV z q} = indicatorFibreEV z ⁻¹' {1} := by
    ext q
    unfold indicatorFibreEV
    by_cases h : fibreEV z q <;> simp [h]
  rw [hset]
  exact hmeas (measurableSet_singleton 1)

lemma measurableSet_upperFibreEV (z : Σ d : ℕ, Fin d → ℤ) :
    MeasurableSet {q : PointedEVTree | upperFibreEV z q} := by
  have hlim : Tendsto (fun k : ℕ => upperApproxEV z k) atTop (𝓝 (indicatorUpperFibreEV z)) := by
    rw [tendsto_pi_nhds]
    intro q
    exact upperApproxEV_tendsto z q
  have hmeas : Measurable (indicatorUpperFibreEV z) :=
    measurable_of_tendsto_metrizable (f := fun k q => upperApproxEV z k q)
      (fun k => (continuous_upperApproxEV z k).measurable) hlim
  have hset : {q : PointedEVTree | upperFibreEV z q} = indicatorUpperFibreEV z ⁻¹' {1} := by
    ext q
    unfold indicatorUpperFibreEV
    by_cases h : upperFibreEV z q <;> simp [h]
  rw [hset]
  exact hmeas (measurableSet_singleton 1)

lemma lintegral_ofReal_indicatorFibreEV (z) (μ : Measure PointedEVTree) :
    ∫⁻ q, ENNReal.ofReal (indicatorFibreEV z q) ∂μ = μ {q | fibreEV z q} := by
  have hfun : (fun q => ENNReal.ofReal (indicatorFibreEV z q)) =
      Set.indicator {q | fibreEV z q} (fun _ : PointedEVTree => (1 : ENNReal)) := by
    funext q
    unfold indicatorFibreEV
    by_cases h : fibreEV z q <;> simp_all
  rw [hfun]
  exact lintegral_indicator_one (measurableSet_fibreEV z)

lemma lintegral_ofReal_indicatorUpperFibreEV (z) (μ : Measure PointedEVTree) :
    ∫⁻ q, ENNReal.ofReal (indicatorUpperFibreEV z q) ∂μ = μ {q | upperFibreEV z q} := by
  have hfun : (fun q => ENNReal.ofReal (indicatorUpperFibreEV z q)) =
      Set.indicator {q | upperFibreEV z q} (fun _ : PointedEVTree => (1 : ENNReal)) := by
    funext q
    unfold indicatorUpperFibreEV
    by_cases h : upperFibreEV z q <;> simp_all
  rw [hfun]
  exact lintegral_indicator_one (measurableSet_upperFibreEV z)

lemma tendsto_lintegral_lowerApproxEV (z) (μ : Measure PointedEVTree) [IsProbabilityMeasure μ] :
    Tendsto (fun k : ℕ => ∫⁻ q, ENNReal.ofReal (lowerApproxEV z k q) ∂μ) atTop
      (𝓝 (μ {q | fibreEV z q})) := by
  rw [← lintegral_ofReal_indicatorFibreEV z μ]
  refine tendsto_lintegral_filter_of_dominated_convergence (bound := fun _ => 1) ?_ ?_ ?_ ?_
  · exact Filter.Eventually.of_forall (fun k =>
      ENNReal.measurable_ofReal.comp (continuous_lowerApproxEV z k).measurable)
  · exact Filter.Eventually.of_forall (fun k =>
      Filter.Eventually.of_forall (fun q => by
        simpa using ENNReal.ofReal_le_ofReal (lowerApproxEV_le_one z k q)))
  · simp
  · exact Filter.Eventually.of_forall (fun q =>
      ENNReal.continuous_ofReal.tendsto _ |>.comp (lowerApproxEV_tendsto z q))

lemma tendsto_lintegral_upperApproxEV (z) (μ : Measure PointedEVTree) [IsProbabilityMeasure μ] :
    Tendsto (fun k : ℕ => ∫⁻ q, ENNReal.ofReal (upperApproxEV z k q) ∂μ) atTop
      (𝓝 (μ {q | upperFibreEV z q})) := by
  rw [← lintegral_ofReal_indicatorUpperFibreEV z μ]
  refine tendsto_lintegral_filter_of_dominated_convergence (bound := fun _ => 1) ?_ ?_ ?_ ?_
  · exact Filter.Eventually.of_forall (fun k =>
      ENNReal.measurable_ofReal.comp (continuous_upperApproxEV z k).measurable)
  · exact Filter.Eventually.of_forall (fun k =>
      Filter.Eventually.of_forall (fun q => by
        simpa using ENNReal.ofReal_le_ofReal (upperApproxEV_le_one z k q)))
  · simp
  · exact Filter.Eventually.of_forall (fun q =>
      ENNReal.continuous_ofReal.tendsto _ |>.comp (upperApproxEV_tendsto z q))

/-! ### Distinct labels in the infinite Find/OFind exploration -/

lemma findLabelInfty_some_pos {x : EdgeMarkedTree ℝ} {u : Address} {z : ℤ}
    (h : findLabelInfty x u = some z) : 1 ≤ z := by
  unfold findLabelInfty at h
  split_ifs at h with hh
  · simp only [Option.some.injEq] at h
    omega

lemma ofindLabelInfty_some_nonpos {x : EdgeMarkedTree ℝ} {u : Address} {z : ℤ}
    (h : ofindLabelInfty x u = some z) : z ≤ 0 := by
  unfold ofindLabelInfty at h
  split_ifs at h with hh
  · simp only [Option.some.injEq] at h
    omega

lemma findLabelInfty_eq_of_eq_some {x : EdgeMarkedTree ℝ} {u v : Address} {z : ℤ}
    (hu : findLabelInfty x u = some z) (hv : findLabelInfty x v = some z) : u = v := by
  unfold findLabelInfty at hu hv
  by_cases h1 : ∃ i, (findStep x)^[i] [] = u <;>
    by_cases h2 : ∃ i, (findStep x)^[i] [] = v
  · rw [dite_eq_left h1] at hu
    rw [dite_eq_left h2] at hv
    simp only [Option.some.injEq] at hu hv
    have hn : Nat.find h1 = Nat.find h2 := by omega
    rw [← Nat.find_spec h1, ← Nat.find_spec h2, hn]
  · rw [dite_eq_left h1] at hu
    rw [dite_eq_right h2] at hv
    simp at hv
  · rw [dite_eq_right h1] at hu
    simp at hu
  · rw [dite_eq_right h1] at hu
    simp at hu

lemma ofindLabelInfty_eq_of_eq_some {x : EdgeMarkedTree ℝ} {u v : Address} {z : ℤ}
    (hu : ofindLabelInfty x u = some z) (hv : ofindLabelInfty x v = some z) : u = v := by
  unfold ofindLabelInfty at hu hv
  by_cases h1 : ∃ i, (ofindStep x)^[i + 1] [] = u <;>
    by_cases h2 : ∃ i, (ofindStep x)^[i + 1] [] = v
  · rw [dite_eq_left h1] at hu
    rw [dite_eq_left h2] at hv
    simp only [Option.some.injEq] at hu hv
    have hn : Nat.find h1 = Nat.find h2 := by omega
    rw [← Nat.find_spec h1, ← Nat.find_spec h2, hn]
  · rw [dite_eq_left h1] at hu
    rw [dite_eq_right h2] at hv
    simp at hv
  · rw [dite_eq_right h1] at hu
    simp at hu
  · rw [dite_eq_right h1] at hu
    simp at hu

lemma findOFindLabelInfty_eq_some_of_exclusive {x : EdgeMarkedTree ℝ} {u : Address} {z : ℤ}
    (h : (findLabelInfty x u = some z ∧ ofindLabelInfty x u = none) ∨
         (findLabelInfty x u = none ∧ ofindLabelInfty x u = some z)) :
    findOFindLabelInfty x u = some z := by
  unfold findOFindLabelInfty
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]

lemma findOFindLabelInfty_injective {x : EdgeMarkedTree ℝ}
    (hone : OneEnded x.1) (hI : NoInfiniteIncreasingPath x)
    (hD : NoInfiniteDecreasingPath x) (hdistinct : GenuineLabelsDistinct x)
    {u v : Address} (hu : Present x.1 u) (hv : Present x.1 v)
    (h : findOFindLabelInfty x u = findOFindLabelInfty x v) : u = v := by
  obtain ⟨zu, hzu, -⟩ := findOFindInfty_label_exists_unique x hone hI hD hdistinct hu
  obtain ⟨zv, hzv, -⟩ := findOFindInfty_label_exists_unique x hone hI hD hdistinct hv
  have hsu : findOFindLabelInfty x u = some zu := findOFindLabelInfty_eq_some_of_exclusive hzu
  have hsv : findOFindLabelInfty x v = some zv := findOFindLabelInfty_eq_some_of_exclusive hzv
  have hz : zu = zv := Option.some.inj (hsu.symm.trans (h.trans hsv))
  subst hz
  rcases hzu with ⟨hf, ho⟩ | ⟨hf, ho⟩ <;> rcases hzv with ⟨hf', ho'⟩ | ⟨hf', ho'⟩
  · exact findLabelInfty_eq_of_eq_some hf hf'
  · have hpos := findLabelInfty_some_pos hf
    have hnonpos := ofindLabelInfty_some_nonpos ho'
    omega
  · have hpos := findLabelInfty_some_pos hf'
    have hnonpos := ofindLabelInfty_some_nonpos ho
    omega
  · exact ofindLabelInfty_eq_of_eq_some ho ho'

lemma rootPair_truncate_one (T : Tree) (marks : EdgeMarks EVMark) (j : Fin (T.val [])) :
    rootPair (⟨truncate 1 T, edgeMarkVector (truncate 1 T) marks⟩ : PointedPlaneRep EVMark)
        ⟨j.val, by rw [rootDegree_truncate_one]; exact j.isLt⟩ =
      marks [j.val + 1] := by
  unfold rootPair
  rw [rootChildIndex_truncate_one]
  change edgeMarkVector (truncate 1 T) marks
      (Fin.cast (by rw [size_truncate_one, rootDegree_truncate_one]; omega) ⟨j.val, _⟩) = marks [j.val + 1]
  rw [edgeMarkVector_truncate_one]
  rfl

lemma rootPair_truncate_one_apply (T : Tree) (marks : EdgeMarks EVMark)
    (j : Fin (truncate 1 T).rootDegree) :
    rootPair (⟨truncate 1 T, edgeMarkVector (truncate 1 T) marks⟩ : PointedPlaneRep EVMark) j =
      marks [j.val + 1] := by
  have hj : j.val < T.val [] := (rootDegree_truncate_one T) ▸ j.isLt
  have h := rootPair_truncate_one T marks ⟨j.val, hj⟩
  simpa using h

lemma rootGood_truncRep_pointedFindOFindInfty_of_conditions {x : EdgeMarkedTree ℝ}
    (hone : OneEnded x.1) (hI : NoInfiniteIncreasingPath x)
    (hD : NoInfiniteDecreasingPath x) (hdistinct : GenuineLabelsDistinct x) :
    rootGood (truncRep (pointedFindOFindInfty (pointedShape x))) := by
  classical
  let T := x.1
  let labels : Address → VertexLabel := fun u => if u = [] then none else findOFindLabelInfty x u
  let marks : EdgeMarks EVMark := fun u => (x.2 u, labels u)
  let x' : PointedPlaneRep EVMark := ⟨truncate 1 T, edgeMarkVector (truncate 1 T) marks⟩
  have hpresent (j : Fin (T.val [])) : Present T [j.val + 1] := by
    simp only [Present, degree]
    exact ⟨by omega, by omega, trivial⟩
  have hpair_eq (j : Fin (truncate 1 T).rootDegree) :
      rootPair x' j = (x.2 [j.val + 1], findOFindLabelInfty x [j.val + 1]) := by
    rw [rootPair_truncate_one_apply]
    dsimp only [marks, labels]
    simp only [List.cons_ne_nil, ↓reduceIte]
    rfl
  -- Distinct real marks at the root
  have hmarks : rootMarksDistinct x' := by
    rw [rootMarksDistinct_iff_list]
    apply (List.nodup_map_iff_inj_on (List.nodup_finRange _)).mpr
    intro j _ j' _ hmark
    rw [hpair_eq j, hpair_eq j'] at hmark
    by_contra hne
    have hne' : (j.val : ℕ) + 1 ≠ (j'.val : ℕ) + 1 := by
      intro h
      apply hne
      ext
      omega
    have hjpres : Present T [j.val + 1] := by
      have hj : j.val < T.val [] := by
        rw [← rootDegree_truncate_one T]; exact j.isLt
      exact hpresent ⟨j.val, hj⟩
    have hj'pres : Present T [j'.val + 1] := by
      have hj' : j'.val < T.val [] := by
        rw [← rootDegree_truncate_one T]; exact j'.isLt
      exact hpresent ⟨j'.val, hj'⟩
    have := hdistinct [j.val + 1] [j'.val + 1] (by simp) (by simp) hjpres hj'pres
      (by simpa using hne')
    exact this hmark
  -- All labels are some
  have hall : rootLabelsAllSome x' := by
    rw [rootLabelsAllSome_iff]
    intro j
    have hj : j.val < T.val [] := by
      rw [← rootDegree_truncate_one T]; exact j.isLt
    obtain ⟨z, hz, -⟩ := findOFindInfty_label_exists_unique x hone hI hD hdistinct (hpresent ⟨j.val, hj⟩)
    have hz' : findOFindLabelInfty x [j.val + 1] = some z :=
      findOFindLabelInfty_eq_some_of_exclusive hz
    rw [hpair_eq j]
    exact ⟨z, hz'⟩
  -- Distinct labels
  have hldist : rootLabelsDistinct x' := by
    rw [rootLabelsDistinct_iff_list]
    apply (List.nodup_map_iff_inj_on (List.nodup_finRange _)).mpr
    intro j _ j' _ hkey
    rw [hpair_eq j, hpair_eq j'] at hkey
    obtain ⟨zj, hzj⟩ := (rootLabelsAllSome_iff x').mp hall j
    obtain ⟨zj', hzj'⟩ := (rootLabelsAllSome_iff x').mp hall j'
    rw [hpair_eq j] at hzj
    rw [hpair_eq j'] at hzj'
    -- hkey : labelKey (x.2 _, findOFindLabelInfty _) = ...
    have hlab : findOFindLabelInfty x [j.val + 1] = findOFindLabelInfty x [j'.val + 1] := by
      have hlj : (findOFindLabelInfty x [j.val + 1] : VertexLabel) = (some zj : VertexLabel) := by
        exact hzj
      have hlj' : (findOFindLabelInfty x [j'.val + 1] : VertexLabel) = (some zj' : VertexLabel) := by
        exact hzj'
      have hz : zj = zj' := by
        have h := hkey
        unfold labelKey vertexLabelKey at h
        rw [hlj, hlj'] at h
        simpa using h
      exact (hlj.trans (congrArg (fun z => (some z : VertexLabel)) hz)).trans hlj'.symm
    have hj : j.val < T.val [] := by
      rw [← rootDegree_truncate_one T]; exact j.isLt
    have hj' : j'.val < T.val [] := by
      rw [← rootDegree_truncate_one T]; exact j'.isLt
    have haddr := findOFindLabelInfty_injective hone hI hD hdistinct
      (hpresent ⟨j.val, hj⟩) (hpresent ⟨j'.val, hj'⟩) hlab
    ext
    simpa using haddr
  have hgood' : rootGood x' := ⟨hmarks, hall, hldist⟩
  -- Identify the plane representative of `pointedFindOFindInfty (pointedShape x)`.
  let q := pointedFindOFindInfty (pointedShape x)
  have hq : q = pointedEVShape (findOFindLabelInfty x) x := pointedFindOFindInfty_shape x
  have hqbody : q.body = pointedShape (T, marks) := by
    rw [hq]
    rfl
  have hmk : pointedPlaneMk (truncRep q) = pointedPlaneMk x' := by
    rw [truncRep_mk q, hqbody]
    rw [pointedTruncate_shape]
    rfl
  have hiso : PointedPlaneRepIso (truncRep q) x' := Quotient.exact hmk
  exact (rootGood_congr hiso).mpr hgood'

/-! ### Partitioning the good locus into the fibres -/

lemma gapsPositive_injective (z : Σ d : ℕ, Fin d → ℤ) (x : PointedPlaneRep EVMark)
    (hG : gapsPositive z x) : Function.Injective z.2 := by
  intro i j hij
  by_contra hne
  have heq : markOfLabel z x i = markOfLabel z x j := by
    have ht : targetLabelFun z i = targetLabelFun z j :=
      congrArg (fun w => (some w : VertexLabel)) hij
    unfold markOfLabel
    rw [ht]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := hG i j hlt; linarith
  · have := hG j i hgt; linarith

lemma fibreEV_imp_rootGood_and_eq (z : Σ d : ℕ, Fin d → ℤ) (q : PointedEVTree)
    (h : fibreEV z q) : rootGoodEV q ∧ neighbourVectorIntEV q = z := by
  rw [fibreEV_iff] at h
  obtain ⟨hgood, heq⟩ := labelMatches_gapsPositive_imp z (truncRep q) h.1 h.2
  refine ⟨(rootGoodEV_iff q).mpr hgood, ?_⟩
  rw [neighbourVectorIntEV_eq q]
  exact heq

lemma rootGoodEV_imp_fibreEV (q : PointedEVTree) (h : rootGoodEV q) :
    fibreEV (neighbourVectorIntEV q) q := by
  have hx : rootGood (truncRep q) := (rootGoodEV_iff q).mp h
  have hg := rootGood_imp_labelMatches_gapsPositive (truncRep q) hx
  rw [neighbourVectorIntEV_eq q, fibreEV_iff, neighbourVectorIntRep, dite_eq_left hx]
  exact hg

lemma rootGoodEV_iff_exists_fibreEV (q : PointedEVTree) :
    rootGoodEV q ↔ ∃ z : Σ d : ℕ, Fin d → ℤ, fibreEV z q := by
  constructor
  · intro h
    exact ⟨neighbourVectorIntEV q, rootGoodEV_imp_fibreEV q h⟩
  · rintro ⟨z, hz⟩
    exact (fibreEV_imp_rootGood_and_eq z q hz).1

abbrev InjectiveIntVector := {z : Σ d : ℕ, Fin d → ℤ // Function.Injective z.2}

noncomputable instance corollary31InjectiveIntVectorCountable : Countable InjectiveIntVector := by
  unfold InjectiveIntVector
  infer_instance

lemma measurableSet_rootGoodEV :
    MeasurableSet {q : PointedEVTree | rootGoodEV q} := by
  have hset : {q : PointedEVTree | rootGoodEV q} =
      ⋃ z : InjectiveIntVector, {q : PointedEVTree | fibreEV z.1 q} := by
    ext q
    rw [Set.mem_iUnion]
    constructor
    · intro h
      obtain ⟨z, hz⟩ := (rootGoodEV_iff_exists_fibreEV q).mp h
      have hzinj : Function.Injective z.2 := by
        have hrep : gapsPositive z (truncRep q) := (fibreEV_iff z q).mp hz |>.2
        exact gapsPositive_injective z (truncRep q) hrep
      exact ⟨⟨z, hzinj⟩, hz⟩
    · rintro ⟨z, hz⟩
      exact (rootGoodEV_iff_exists_fibreEV q).mpr ⟨z.1, hz⟩
  rw [hset]
  exact MeasurableSet.iUnion (fun z => measurableSet_fibreEV z.1)

lemma ae_rootGoodEV_kestenShapeLaw :
    ∀ᵐ q ∂(kestenShapeLaw.map pointedFindOFindInfty).toMeasure, rootGoodEV q := by
  let μ₀ : Measure (EdgeMarkedTree ℝ) :=
    (unitIidRealEdgeMarkedLaw poissonOneTreeLaw).toMeasure
  have hμ₀ : ∀ᵐ x ∂μ₀, rootGood (truncRep (pointedFindOFindInfty (pointedShape x))) := by
    filter_upwards [ae_findOfind_total_poissonOne] with x hx
    exact rootGood_truncRep_pointedFindOFindInfty_of_conditions hx.1 hx.2.1 hx.2.2.1 hx.2.2.2
  have hmeas_shape : Measurable (pointedShape : EdgeMarkedTree ℝ → PointedEdgeMarkedTree ℝ) :=
    measurable_pointedShape
  have hae_shape : AEMeasurable (pointedShape : EdgeMarkedTree ℝ → PointedEdgeMarkedTree ℝ) μ₀ :=
    hmeas_shape.aemeasurable
  have hshape_eq : Measure.map pointedShape μ₀ =
      (poissonOnePointedUnitIidEdgeMarkLaw : Measure (PointedEdgeMarkedTree ℝ)) := by
    rw [← ProbabilityMeasure.toMeasure_map]
    exact congrArg ProbabilityMeasure.toMeasure
      (pointedUnitIidEdgeMarkLaw_eq_map_shape poissonOneTreeLaw).symm
  have hae_infty : AEMeasurable pointedFindOFindInfty (Measure.map pointedShape μ₀) := by
    rw [hshape_eq]
    exact aemeasurable_pointedFindOFindInfty_poissonOne
  have hcompose := AEMeasurable.comp_measurable (f := pointedShape)
    (g := pointedFindOFindInfty) hae_infty hmeas_shape
  have hmap : (kestenShapeLaw.map pointedFindOFindInfty).toMeasure =
      Measure.map (fun x => pointedFindOFindInfty (pointedShape x)) μ₀ := by
    change Measure.map pointedFindOFindInfty (kestenShapeLaw.toMeasure) = _
    rw [show kestenShapeLaw.toMeasure = Measure.map pointedShape μ₀ from hshape_eq.symm]
    exact AEMeasurable.map_map_of_aemeasurable hae_infty hae_shape
  rw [hmap]
  exact (ae_map_iff hcompose measurableSet_rootGoodEV).mpr (hμ₀.mono fun x hx =>
    (rootGoodEV_iff _).mpr hx)

/-! ### Upper and lower fibres have the same mass under the limit law -/

lemma labelMatches_allSome (z : Σ d : ℕ, Fin d → ℤ) (x : PointedPlaneRep EVMark)
    (hL : labelMatches z x) :
    ∀ p ∈ rootPairsMultiset x, ∃ w : ℤ, p.2 = some w := by
  intro p hp
  have hmem : p.2 ∈ (rootPairsMultiset x).map Prod.snd := Multiset.mem_map.mpr ⟨p, hp, rfl⟩
  unfold labelMatches at hL
  rw [hL] at hmem
  rcases Multiset.mem_map.mp hmem with ⟨i, _, hi⟩
  exact ⟨z.2 i, hi.symm⟩

lemma labelMatches_nodup_snd (z : Σ d : ℕ, Fin d → ℤ) (x : PointedPlaneRep EVMark)
    (hL : labelMatches z x) (hD : rootLabelsDistinct x) :
    Multiset.Nodup ((rootPairsMultiset x).map Prod.snd) := by
  classical
  have hall := labelMatches_allSome z x hL
  have hmap : (rootPairsMultiset x).map Prod.snd =
      ((rootPairsMultiset x).map labelKey).map (fun w : ℤ => (some w : VertexLabel)) := by
    rw [Multiset.map_map]
    refine Multiset.map_congr (s := rootPairsMultiset x) (t := rootPairsMultiset x) rfl ?_
    intro p hp
    obtain ⟨w, hw⟩ := hall p hp
    change p.2 = (some (labelKey p) : VertexLabel)
    unfold labelKey vertexLabelKey
    rw [hw]
    rfl
  rw [hmap]
  exact hD.map (fun a b h => Option.some.inj h)

lemma labelMatches_injective (z : Σ d : ℕ, Fin d → ℤ) (x : PointedPlaneRep EVMark)
    (hL : labelMatches z x) (hD : rootLabelsDistinct x) :
    Function.Injective z.2 := by
  classical
  have hnodup_snd := labelMatches_nodup_snd z x hL hD
  have hnodup_target : ((List.finRange z.1).map (targetLabelFun z)).Nodup := by
    have hm : (rootPairsMultiset x).map Prod.snd =
        ↑((List.finRange z.1).map (targetLabelFun z)) := by
      unfold labelMatches at hL
      rw [hL]
      rw [show (Finset.univ : Finset (Fin z.1)).val = (List.finRange z.1 : Multiset (Fin z.1)) from rfl]
      rw [Multiset.map_coe]
    rw [← Multiset.coe_nodup, ← hm]
    exact hnodup_snd
  have hinj := (List.nodup_map_iff_inj_on (List.nodup_finRange z.1)).mp hnodup_target
  intro i j hij
  exact hinj i (List.mem_finRange i) j (List.mem_finRange j)
    (congrArg (fun w => (some w : VertexLabel)) hij)

lemma labelMatches_gapsPositive_of_gapsNonneg (z : Σ d : ℕ, Fin d → ℤ)
    (x : PointedPlaneRep EVMark) (hL : labelMatches z x)
    (hM : rootMarksDistinct x) (hD : rootLabelsDistinct x) (hN : gapsNonneg z x) :
    gapsPositive z x := by
  classical
  have hzinj := labelMatches_injective z x hL hD
  have hall := labelMatches_allSome z x hL
  -- each target label occurs among the root children
  have hexists (i : Fin z.1) : ∃ j : Fin x.1.rootDegree, (rootPair x j).2 = targetLabelFun z i := by
    have hmem : targetLabelFun z i ∈ (rootPairsMultiset x).map Prod.snd := by
      unfold labelMatches at hL
      rw [hL]
      rw [Multiset.mem_map]
      exact ⟨i, by simp, rfl⟩
    rcases Multiset.mem_map.mp hmem with ⟨p, hp, hp2⟩
    rcases (mem_rootPairsMultiset_iff.mp hp) with ⟨j, rfl⟩
    exact ⟨j, hp2⟩
  -- uniqueness of the root child with a given label
  have huniq (i : Fin z.1) (j j' : Fin x.1.rootDegree)
      (hj : (rootPair x j).2 = targetLabelFun z i)
      (hj' : (rootPair x j').2 = targetLabelFun z i) : j = j' := by
    have hnd_list : ((List.finRange x.1.rootDegree).map (fun j => labelKey (rootPair x j))).Nodup :=
      (rootLabelsDistinct_iff_list x).mp hD
    have hinj := (List.nodup_map_iff_inj_on (List.nodup_finRange x.1.rootDegree)).mp hnd_list
    apply hinj j (List.mem_finRange j) j' (List.mem_finRange j')
    have h1 : labelKey (rootPair x j) = z.2 i := by
      unfold labelKey vertexLabelKey
      rw [hj]; rfl
    have h2 : labelKey (rootPair x j') = z.2 i := by
      unfold labelKey vertexLabelKey
      rw [hj']; rfl
    exact h1.trans h2.symm
  -- markOfLabel is the mark of the unique child
  have hmark (i : Fin z.1) (j : Fin x.1.rootDegree)
      (hj : (rootPair x j).2 = targetLabelFun z i) :
      markOfLabel z x i = (rootPair x j).1 :=
    markOfLabel_eq_mark_of_unique z x i j hj (fun j' hj' => huniq i j' j hj' hj)
  -- convert gapsNonneg to gapsPositive using distinct root marks
  rw [gapsPositive_iff_adjacent]
  rw [gapsNonneg_iff_adjacent] at hN
  intro i hi
  have hle := hN i hi
  by_contra hlt
  have heq : markOfLabel z x i = markOfLabel z x ⟨i.val + 1, hi⟩ := by linarith
  obtain ⟨j, hj⟩ := hexists i
  obtain ⟨j', hj'⟩ := hexists ⟨i.val + 1, hi⟩
  have hjeq : j ≠ j' := by
    intro h
    subst h
    have hlab : z.2 i = z.2 ⟨i.val + 1, hi⟩ := by
      apply Option.some.inj
      exact hj.symm.trans hj'
    have hfin := hzinj hlab
    have hval := congrArg Fin.val hfin
    simp at hval
  have hm := hmark i j hj
  have hm' := hmark ⟨i.val + 1, hi⟩ j' hj'
  have hnd_marks : ((List.finRange x.1.rootDegree).map (fun j => (rootPair x j).1)).Nodup :=
    (rootMarksDistinct_iff_list x).mp hM
  have hinj := (List.nodup_map_iff_inj_on (List.nodup_finRange x.1.rootDegree)).mp hnd_marks
  apply hjeq
  apply hinj j (List.mem_finRange j) j' (List.mem_finRange j')
  rw [← hm, ← hm', heq]

lemma upperFibreEV_not_fibreEV_imp_not_rootGoodEV (z : Σ d : ℕ, Fin d → ℤ)
    (q : PointedEVTree) (hU : upperFibreEV z q) (hnf : ¬fibreEV z q) : ¬rootGoodEV q := by
  intro hG
  apply hnf
  have hL : labelMatches z (truncRep q) := (labelMatchesEV_iff z q).mp hU.1
  have hN : gapsNonneg z (truncRep q) := (gapsNonnegEV_iff z q).mp hU.2
  have hx : rootGood (truncRep q) := (rootGoodEV_iff q).mp hG
  have hP := labelMatches_gapsPositive_of_gapsNonneg z (truncRep q) hL hx.1 hx.2.2 hN
  exact (fibreEV_iff z q).mpr ⟨hL, hP⟩

lemma measure_upperFibreEV_eq_fibreEV (z : Σ d : ℕ, Fin d → ℤ)
    (_hz : Function.Injective z.2) :
    (kestenShapeLaw.map pointedFindOFindInfty).toMeasure {q | upperFibreEV z q} =
      (kestenShapeLaw.map pointedFindOFindInfty).toMeasure {q | fibreEV z q} := by
  let μ := (kestenShapeLaw.map pointedFindOFindInfty).toMeasure
  have hsub : {q : PointedEVTree | fibreEV z q} ⊆ {q : PointedEVTree | upperFibreEV z q} := by
    intro q hq
    have hq' : fibreRep z (truncRep q) := (fibreEV_iff z q).mp hq
    change upperFibreEV z q
    rw [upperFibreEV_iff z q]
    exact ⟨hq'.1, fun i j hij => le_of_lt (hq'.2 i j hij)⟩
  have hnull : μ {q : PointedEVTree | ¬rootGoodEV q} = 0 :=
    ae_iff.mp ae_rootGoodEV_kestenShapeLaw
  have hdiff : {q : PointedEVTree | upperFibreEV z q} \ {q : PointedEVTree | fibreEV z q} ⊆
      {q : PointedEVTree | ¬rootGoodEV q} := by
    intro q hq
    exact upperFibreEV_not_fibreEV_imp_not_rootGoodEV z q hq.1 hq.2
  have hdiff0 : μ ({q : PointedEVTree | upperFibreEV z q} \ {q : PointedEVTree | fibreEV z q}) = 0 :=
    measure_mono_null hdiff hnull
  have hunion : {q : PointedEVTree | upperFibreEV z q} =
      {q : PointedEVTree | fibreEV z q} ∪
        ({q : PointedEVTree | upperFibreEV z q} \ {q : PointedEVTree | fibreEV z q}) := by
    ext q
    constructor
    · intro hq
      by_cases h : fibreEV z q
      · exact Or.inl h
      · exact Or.inr ⟨hq, h⟩
    · rintro (h | ⟨h, -⟩)
      · exact hsub h
      · exact h
  rw [hunion, measure_union disjoint_sdiff_self_right
    ((measurableSet_upperFibreEV z).diff (measurableSet_fibreEV z)), hdiff0, add_zero]

/-! ### Convergence of the masses of the fibres -/

lemma tendsto_measure_fibreEV
    (h212 : Tendsto (fun m : ℕ => (uniformLaw (m + 1)).map fun F =>
      signedTree F (1 / (m + 1 : ℝ))) atTop (𝓝 (kestenShapeLaw.map pointedFindOFindInfty)))
    (z : Σ d : ℕ, Fin d → ℤ) (hz : Function.Injective z.2) :
    Tendsto (fun m : ℕ =>
        (((uniformLaw (m + 1)).map fun F => signedTree F (1 / (m + 1 : ℝ)) :
          ProbabilityMeasure PointedEVTree) : Measure PointedEVTree) {q | fibreEV z q})
      atTop (𝓝 (((kestenShapeLaw.map pointedFindOFindInfty :
          ProbabilityMeasure PointedEVTree) : Measure PointedEVTree) {q | fibreEV z q})) := by
  classical
  let ν : ℕ → ProbabilityMeasure PointedEVTree := fun m =>
    (uniformLaw (m + 1)).map fun F => signedTree F (1 / (m + 1 : ℝ))
  let μ : ProbabilityMeasure PointedEVTree := kestenShapeLaw.map pointedFindOFindInfty
  let S : Set PointedEVTree := {q | fibreEV z q}
  let U : Set PointedEVTree := {q | upperFibreEV z q}
  have hmem_le : ∀ m : ℕ, (ν m : Measure PointedEVTree) S ≤ (1 : ENNReal) := by
    intro m
    calc (ν m : Measure PointedEVTree) S ≤ (ν m : Measure PointedEVTree) Set.univ :=
          measure_mono (Set.subset_univ _)
      _ = 1 := by simp
  have hbound_le : IsBoundedUnder (· ≤ ·) atTop (fun m : ℕ => (ν m : Measure PointedEVTree) S) := by
    refine ⟨(1 : ENNReal), ?_⟩
    rw [Filter.eventually_map]
    exact Filter.Eventually.of_forall hmem_le
  have hbound_ge : IsBoundedUnder (· ≥ ·) atTop (fun m : ℕ => (ν m : Measure PointedEVTree) S) := by
    refine ⟨(0 : ENNReal), ?_⟩
    rw [Filter.eventually_map]
    exact Filter.Eventually.of_forall (fun _ => zero_le)
  -- Lower bound via `lowerApproxEV`
  have hlower : (μ : Measure PointedEVTree) S ≤
      liminf (fun m : ℕ => (ν m : Measure PointedEVTree) S) atTop := by
    have hstep : ∀ k : ℕ, ∫⁻ q, ENNReal.ofReal (lowerApproxEV z k q) ∂(μ : Measure PointedEVTree) ≤
        liminf (fun m : ℕ => (ν m : Measure PointedEVTree) S) atTop := by
      intro k
      have hle_m : ∀ m : ℕ, ∫⁻ q, ENNReal.ofReal (lowerApproxEV z k q) ∂(ν m : Measure PointedEVTree) ≤
          (ν m : Measure PointedEVTree) S := by
        intro m
        rw [← lintegral_ofReal_indicatorFibreEV z (ν m : Measure PointedEVTree)]
        apply lintegral_mono
        intro q
        exact ENNReal.ofReal_le_ofReal (lowerApproxEV_le_indicator z k q)
      have htend : Tendsto (fun m : ℕ =>
          ∫⁻ q, ENNReal.ofReal (lowerApproxEV z k q) ∂(ν m : Measure PointedEVTree)) atTop
          (𝓝 (∫⁻ q, ENNReal.ofReal (lowerApproxEV z k q) ∂(μ : Measure PointedEVTree))) := by
        have hbc := ProbabilityMeasure.tendsto_iff_forall_lintegral_tendsto.mp h212 (lowerApproxBCF z k)
        simpa [ν, μ, lintegral_lowerApproxBCF_eq] using hbc
      rw [← htend.liminf_eq]
      exact liminf_le_liminf (Filter.Eventually.of_forall hle_m)
    exact le_of_tendsto (tendsto_lintegral_lowerApproxEV z (μ : Measure PointedEVTree))
      (Filter.Eventually.of_forall hstep)
  -- Upper bound via `upperApproxEV`
  have hupper : limsup (fun m : ℕ => (ν m : Measure PointedEVTree) S) atTop ≤
      (μ : Measure PointedEVTree) S := by
    have hstep : ∀ k : ℕ, limsup (fun m : ℕ => (ν m : Measure PointedEVTree) S) atTop ≤
        ∫⁻ q, ENNReal.ofReal (upperApproxEV z k q) ∂(μ : Measure PointedEVTree) := by
      intro k
      have hle_m : ∀ m : ℕ, (ν m : Measure PointedEVTree) S ≤
          ∫⁻ q, ENNReal.ofReal (upperApproxEV z k q) ∂(ν m : Measure PointedEVTree) := by
        intro m
        rw [← lintegral_ofReal_indicatorFibreEV z (ν m : Measure PointedEVTree)]
        apply lintegral_mono
        intro q
        exact ENNReal.ofReal_le_ofReal (indicator_le_upperApproxEV z k q)
      have htend : Tendsto (fun m : ℕ =>
          ∫⁻ q, ENNReal.ofReal (upperApproxEV z k q) ∂(ν m : Measure PointedEVTree)) atTop
          (𝓝 (∫⁻ q, ENNReal.ofReal (upperApproxEV z k q) ∂(μ : Measure PointedEVTree))) := by
        have hbc := ProbabilityMeasure.tendsto_iff_forall_lintegral_tendsto.mp h212 (upperApproxBCF z k)
        simpa [ν, μ, lintegral_upperApproxBCF_eq] using hbc
      rw [← htend.limsup_eq]
      exact limsup_le_limsup (Filter.Eventually.of_forall hle_m)
    have hU : Tendsto (fun k : ℕ => ∫⁻ q, ENNReal.ofReal (upperApproxEV z k q) ∂(μ : Measure PointedEVTree))
        atTop (𝓝 ((μ : Measure PointedEVTree) U)) :=
      tendsto_lintegral_upperApproxEV z (μ : Measure PointedEVTree)
    have hUeq : (μ : Measure PointedEVTree) U = (μ : Measure PointedEVTree) S := by
      have h := measure_upperFibreEV_eq_fibreEV z hz
      simpa [μ, U, S] using h
    rw [← hUeq]
    exact ge_of_tendsto hU (Filter.Eventually.of_forall hstep)
  refine tendsto_of_le_liminf_of_limsup_le hlower hupper hbound_le hbound_ge

/-! ### The unscaled neighbour vector from a finite factorization -/

lemma childList_mem_iff {n : ℕ} (F : Factorization n) (v : Fin n) (p : Option (Fin n)) (w : Fin n) :
    w ∈ childList F v p ↔ (factorizationGraph F).Adj v w ∧ some w ≠ p := by
  classical
  unfold childList
  simp [Finset.mem_sort]

lemma childList_nodup {n : ℕ} (F : Factorization n) (v : Fin n) (p : Option (Fin n)) :
    (childList F v p).Nodup := by
  classical
  unfold childList
  exact Finset.sort_nodup _ _


lemma isSwap_eq_swap_of_apply_ne' {n : ℕ} {τ : Equiv.Perm (Fin n)} (hs : τ.IsSwap)
    {p q : Fin n} (hq : τ p = q) (hne : q ≠ p) : τ = Equiv.swap p q := by
  obtain ⟨a, b, hab, rfl⟩ := hs
  by_cases hpa : p = a
  · subst hpa
    simp [Equiv.swap_apply_left] at hq
    subst hq
    rfl
  · by_cases hpb : p = b
    · subst hpb
      simp [Equiv.swap_apply_right] at hq
      subst hq
      exact Equiv.swap_comm a p
    · simp [Equiv.swap_apply_def, hpa, hpb] at hq
      exact (hne hq.symm).elim

lemma transposition_isSwap {n : ℕ} (hn : 1 ≤ n) (F : Factorization n) {j : ℕ}
    (h1 : 1 ≤ j) (h2 : j ≤ n - 1) : (transposition F j).IsSwap := by
  rw [transposition_eq_getElem hn F h1 h2]
  exact F.2.1 _ (List.getElem_mem _)

lemma edgeTime_mem_signedTranspositionTimes {n : ℕ} [NeZero n] (hn : 1 ≤ n)
    (F : Factorization n) {w : Fin n} (hw : w ∈ childList F (0 : Fin n) none) :
    edgeTime F 0 w ∈ signedTranspositionTimes F 1 := by
  have hadj : (factorizationGraph F).Adj (0 : Fin n) w :=
    (childList_mem_iff F 0 none w).mp hw |>.1
  have hmem := edgeTime_mem hn F hadj
  rw [signedTranspositionTimes, signedPoint_one, transpositionTimes, Finset.mem_filter,
    Finset.mem_Icc]
  refine ⟨⟨hmem.1, hmem.2.1⟩, ?_⟩
  rw [hmem.2.2]
  simpa [Equiv.swap_apply_left] using hadj.1.symm

lemma exists_mem_childList_of_mem_signedTranspositionTimes {n : ℕ} [NeZero n] (hn : 1 ≤ n)
    (F : Factorization n) {t : ℕ} (ht : t ∈ signedTranspositionTimes F 1) :
    ∃ w ∈ childList F (0 : Fin n) none, w = transposition F t 0 ∧ edgeTime F 0 w = t := by
  rw [signedTranspositionTimes, signedPoint_one, transpositionTimes, Finset.mem_filter,
    Finset.mem_Icc] at ht
  obtain ⟨⟨ht1, ht2⟩, htw⟩ := ht
  let w : Fin n := transposition F t 0
  have hswap : (transposition F t).IsSwap := transposition_isSwap hn F ht1 ht2
  have hswap_eq : transposition F t = Equiv.swap 0 w :=
    isSwap_eq_swap_of_apply_ne' hswap rfl htw
  have hmem_list : Equiv.swap 0 w ∈ (F.1.1 : List (Equiv.Perm (Fin n))) := by
    rw [← hswap_eq]
    rw [transposition_eq_getElem hn F ht1 ht2]
    exact List.getElem_mem _
  have hadj : (factorizationGraph F).Adj (0 : Fin n) w := by
    rw [factorizationGraph, adj_transpositionGraph_iff]
    exact ⟨fun h => htw (by simpa [w] using h.symm), hmem_list⟩
  have hw : w ∈ childList F (0 : Fin n) none := (childList_mem_iff F 0 none w).mpr ⟨hadj, by simp⟩
  have hetime : edgeTime F 0 w = t :=
    edgeTime_eq_of_mem hn F ⟨ht1, ht2, hswap_eq⟩
  exact ⟨w, hw, rfl, hetime⟩

lemma edgeTime_rootChildList_injective {n : ℕ} [NeZero n] (hn : 1 ≤ n) (F : Factorization n) :
    Function.Injective (fun j : Fin (childList F (0 : Fin n) none).length =>
      edgeTime F 0 ((childList F (0 : Fin n) none)[j.val])) := by
  intro j j' hij
  have hmem : (childList F (0 : Fin n) none)[j.val] ∈ childList F (0 : Fin n) none :=
    List.getElem_mem j.isLt
  have hmem' : (childList F (0 : Fin n) none)[j'.val] ∈ childList F (0 : Fin n) none :=
    List.getElem_mem j'.isLt
  have hadj : (factorizationGraph F).Adj (0 : Fin n) ((childList F (0 : Fin n) none)[j.val]) :=
    (childList_mem_iff F 0 none _).mp hmem |>.1
  have hadj' : (factorizationGraph F).Adj (0 : Fin n) ((childList F (0 : Fin n) none)[j'.val]) :=
    (childList_mem_iff F 0 none _).mp hmem' |>.1
  by_contra hne
  have hwne : (childList F (0 : Fin n) none)[j.val] ≠ (childList F (0 : Fin n) none)[j'.val] := by
    intro heq
    exact hne (Fin.ext (List.Nodup.getElem_inj_iff (childList_nodup F 0 none) |>.mp heq))
  exact edgeTime_ne_of_adj hn F hadj hadj' hwne hij

noncomputable def signedNeighbourVectorInt {n : ℕ} [NeZero n] (F : Factorization n) :
    Σ d : ℕ, Fin d → ℤ :=
  let times := (signedTranspositionTimes F 1).sort (· ≤ ·)
  ⟨times.length, fun r => signedLabel (transposition F (times[r]) (signedPoint n 1))⟩

/-! ### The identity between the tree neighbour vector and the factorization vector -/

lemma card_signedTranspositionTimes_eq {n : ℕ} [NeZero n] (hn : 1 ≤ n) (F : Factorization n) :
    (signedTranspositionTimes F 1).card = (childList F (0 : Fin n) none).length := by
  classical
  let d := (childList F (0 : Fin n) none).length
  let S := signedTranspositionTimes F 1
  let φ : Fin d → S := fun j =>
    ⟨edgeTime F 0 ((childList F (0 : Fin n) none)[j.val]),
      edgeTime_mem_signedTranspositionTimes hn F (List.getElem_mem j.isLt)⟩
  have hφ : Function.Bijective φ := by
    constructor
    · intro j j' h
      exact edgeTime_rootChildList_injective hn F (congrArg Subtype.val h)
    · intro t
      obtain ⟨w, hw, hwt, htime⟩ := exists_mem_childList_of_mem_signedTranspositionTimes hn F t.2
      rcases List.mem_iff_getElem.mp hw with ⟨k, hk, hget⟩
      refine ⟨⟨k, hk⟩, ?_⟩
      ext
      simp [φ, hget, htime]
  have hcard := Fintype.card_congr (Equiv.ofBijective φ hφ)
  simpa [d, S] using hcard.symm

lemma signedTree_truncRep_iso {n : ℕ} [NeZero n] (F : Factorization n) (c : ℝ) :
    PointedPlaneRepIso (truncRep (signedTree F c))
      ⟨truncate 1 (realizationTree F),
        edgeMarkVector (truncate 1 (realizationTree F))
          (fun u => ((realizationMarks F c) u, if u = [] then none else addressLabel F signedLabel u))⟩ := by
  classical
  let marks : EdgeMarks EVMark := fun u =>
    ((realizationMarks F c) u, if u = [] then none else addressLabel F signedLabel u)
  let x' : PointedPlaneRep EVMark :=
    ⟨truncate 1 (realizationTree F), edgeMarkVector (truncate 1 (realizationTree F)) marks⟩
  have hbody : (signedTree F c).body = pointedShape (realizationTree F, marks) := rfl
  apply Quotient.exact (s := pointedPlaneRepSetoid EVMark)
  change pointedPlaneMk (truncRep (signedTree F c)) = pointedPlaneMk x'
  rw [truncRep_mk, hbody, pointedTruncate_shape]
  rfl

lemma rootPair_realizationTrunc {n : ℕ} [NeZero n] (F : Factorization n) (hn : 1 ≤ n) (c : ℝ)
    (j : Fin (childList F (0 : Fin n) none).length) :
    rootPair (⟨truncate 1 (realizationTree F),
        edgeMarkVector (truncate 1 (realizationTree F))
          (fun u => ((realizationMarks F c) u, if u = [] then none else addressLabel F signedLabel u))⟩ :
        PointedPlaneRep EVMark)
        ⟨j.val, by
          rw [rootDegree_truncate_one, realizationTree_val_nil hn]
          exact j.isLt⟩ =
      (c * (edgeTime F 0 ((childList F (0 : Fin n) none)[j.val]) : ℝ),
        (some (signedLabel ((childList F (0 : Fin n) none)[j.val])) : VertexLabel)) := by
  classical
  let T := realizationTree F
  let marks : EdgeMarks EVMark := fun u =>
    ((realizationMarks F c) u, if u = [] then none else addressLabel F signedLabel u)
  let w := (childList F (0 : Fin n) none)[j.val]
  have hj : j.val < T.val [] := by
    change j.val < (realizationTree F).val []
    rw [realizationTree_val_nil hn F]
    exact j.isLt
  have hroot : rootPair (⟨truncate 1 T, edgeMarkVector (truncate 1 T) marks⟩ : PointedPlaneRep EVMark)
      ⟨j.val, by rw [rootDegree_truncate_one, realizationTree_val_nil hn]; exact j.isLt⟩ =
      marks [j.val + 1] := by
    have h := rootPair_truncate_one T marks ⟨j.val, hj⟩
    simpa using h
  rw [hroot]
  have hvert := vertexAt_succ_eq hn F j.val j.isLt
  have hpt : pointAt F [j.val + 1] = some w := by
    unfold pointAt
    rw [hvert]
    rfl
  have hmark : (realizationMarks F c) [j.val + 1] = c * (edgeTime F 0 w : ℝ) := by
    unfold realizationMarks
    rw [hvert]
    rfl
  have hlab : addressLabel F signedLabel [j.val + 1] = (some (signedLabel w) : VertexLabel) := by
    unfold addressLabel
    rw [hpt]
    rfl
  simp only [marks, List.cons_ne_nil, ↓reduceIte, hmark, hlab]
  rfl

/-- A root edge and its endpoint label, indexed by transposition time. -/
noncomputable def chronologicalPair {n : ℕ} [NeZero n] (F : Factorization n)
    (c : ℝ) (t : ℕ) : EVMark :=
  (c * (t : ℝ), some (signedLabel (transposition F t 0)))

/-- The good root of a finite factorization has its pairs sorted in chronological order. -/
lemma rootGood_sortedRootPairs_of_realization {n : ℕ} [NeZero n] (hn : 1 ≤ n)
    (F : Factorization n) {c : ℝ} (hc : 0 < c) :
    let x := (⟨truncate 1 (realizationTree F),
      edgeMarkVector (truncate 1 (realizationTree F))
        (fun u => ((realizationMarks F c) u, if u = [] then none else addressLabel F signedLabel u))⟩ :
        PointedPlaneRep EVMark)
    rootGood x ∧ sortedRootPairs x =
      ((signedTranspositionTimes F 1).sort (· ≤ ·)).map (chronologicalPair F c) := by
  classical
  intro x
  let S := signedTranspositionTimes F 1
  have hd : x.1.rootDegree = (childList F (0 : Fin n) none).length := by
    change (truncate 1 (realizationTree F)).rootDegree = _
    rw [rootDegree_truncate_one, realizationTree_val_nil hn]
    congr
  have hp (j : Fin x.1.rootDegree) :
      rootPair x j = (c * (edgeTime F 0 ((childList F (0 : Fin n) none)[j.val]) : ℝ),
        some (signedLabel ((childList F (0 : Fin n) none)[j.val]))) :=
    rootPair_realizationTrunc F hn c (Fin.cast hd j)
  have hgood : rootGood x := by
    refine ⟨(rootMarksDistinct_iff_list x).mpr ?_, (rootLabelsAllSome_iff x).mpr ?_,
      (rootLabelsDistinct_iff_list x).mpr ?_⟩
    · apply (List.nodup_finRange _).map
      intro i j h
      change (rootPair x i).1 = (rootPair x j).1 at h
      rw [hp, hp] at h
      have ht : edgeTime F 0 ((childList F (0 : Fin n) none)[i.val]) =
          edgeTime F 0 ((childList F (0 : Fin n) none)[j.val]) := by
        exact_mod_cast (mul_left_cancel₀ hc.ne' h)
      exact (Fin.cast_injective hd) (edgeTime_rootChildList_injective hn F ht)
    · intro j
      rw [hp]
      exact ⟨_, rfl⟩
    · apply (List.nodup_finRange _).map
      intro i j h
      change labelKey (rootPair x i) = labelKey (rootPair x j) at h
      rw [hp, hp] at h
      exact Fin.ext ((List.Nodup.getElem_inj_iff (childList_nodup F 0 none)).mp
        (signedLabel_injective n h))
  have hmul : rootPairsMultiset x = (S.sort (· ≤ ·)).map (chronologicalPair F c) := by
    apply (Multiset.Nodup.ext (Multiset.Nodup.of_map _ hgood.1) ?_).mpr
    · intro p
      rw [mem_rootPairsMultiset_iff, Multiset.mem_coe, List.mem_map]
      constructor
      · rintro ⟨j, rfl⟩
        let w := (childList F (0 : Fin n) none)[j.val]
        have hw : w ∈ childList F (0 : Fin n) none := List.getElem_mem _
        refine ⟨edgeTime F 0 w, (Finset.mem_sort (· ≤ ·)).mpr (edgeTime_mem_signedTranspositionTimes hn F hw), ?_⟩
        rw [hp, chronologicalPair, edgeTime_apply_left hn F ((childList_mem_iff F 0 none w).mp hw).1]
        rfl
      · rintro ⟨t, ht, rfl⟩
        obtain ⟨w, hw, hwt, htime⟩ :=
          exists_mem_childList_of_mem_signedTranspositionTimes hn F ((Finset.mem_sort (· ≤ ·)).mp ht)
        obtain ⟨j, hj, hjw⟩ := List.mem_iff_getElem.mp hw
        refine ⟨⟨j, hd.symm ▸ hj⟩, ?_⟩
        rw [hp, chronologicalPair]
        rw [show (childList F (0 : Fin n) none)[j] = w from hjw, htime, hwt]
        rfl
    · apply Multiset.coe_nodup.mpr
      apply (S.sort_nodup (· ≤ ·)).map
      intro t u h
      exact_mod_cast (mul_left_cancel₀ hc.ne' (congrArg Prod.fst h))
  refine ⟨hgood, ?_⟩
  rw [sortedRootPairs, hmul, Multiset.coe_sort, List.mergeSort_eq_self]
  apply List.pairwise_map.mpr
  exact (Finset.sortedLT_sort S).pairwise.imp fun h =>
    evMark_le_of_fst_lt (mul_lt_mul_of_pos_left (by exact_mod_cast h) hc)

/-- Reading the good root of the signed tree gives the unscaled factorization vector. -/
lemma neighbourVectorIntEV_signedTree {n : ℕ} [NeZero n] (hn : 1 ≤ n)
    (F : Factorization n) {c : ℝ} (hc : 0 < c) :
    neighbourVectorIntEV (signedTree F c) = signedNeighbourVectorInt F := by
  rw [neighbourVectorIntEV_eq, neighbourVectorIntRep_eq_of_iso (signedTree_truncRep_iso F c)]
  obtain ⟨hg, hs⟩ := rootGood_sortedRootPairs_of_realization hn F hc
  rw [neighbourVectorIntRep, dite_eq_left hg]
  have hd := (sortedRootPairs_length _).symm.trans
    ((congrArg List.length hs).trans (List.length_map _))
  apply sigma_fin_eq hd
  intro r
  dsimp only [neighbourVectorIntGood, signedNeighbourVectorInt]
  rw [sortedRootPairs_getD_eq_get]
  simp only [hs, List.getElem_map, chronologicalPair, signedPoint_one]
  rfl

noncomputable local instance corollary31IntVectorMeasurableSpace :
    MeasurableSpace (Σ d : ℕ, Fin d → ℤ) := ⊤

local instance corollary31IntVectorDiscreteMeasurableSpace :
    DiscreteMeasurableSpace (Σ d : ℕ, Fin d → ℤ) := ⟨fun _ => trivial⟩

lemma measurable_neighbourVectorIntEV : Measurable neighbourVectorIntEV := by
  classical
  apply measurable_to_countable'
  intro z
  let emptyVector : Σ d : ℕ, Fin d → ℤ := ⟨0, fun _ => 0⟩
  have hbad (q : PointedEVTree) (hq : ¬ rootGoodEV q) : neighbourVectorIntEV q = emptyVector := by
    rw [neighbourVectorIntEV_eq, neighbourVectorIntRep, dite_eq_right (mt (rootGoodEV_iff q).mpr hq)]
  have heq : neighbourVectorIntEV ⁻¹' {z} =
      {q | fibreEV z q} ∪ (if emptyVector = z then {q | rootGoodEV q}ᶜ else ∅) := by
    ext q
    by_cases hq : rootGoodEV q
    · have hiff : neighbourVectorIntEV q = z ↔ fibreEV z q := by
        constructor
        · intro h
          rw [← h]
          exact rootGoodEV_imp_fibreEV q hq
        · exact fun h => (fibreEV_imp_rootGood_and_eq z q h).2
      by_cases hz : emptyVector = z <;> simp [hq, hz, hiff]
    · have hf : ¬ fibreEV z q := fun h => hq (fibreEV_imp_rootGood_and_eq z q h).1
      by_cases hz : emptyVector = z <;> simp [hq, hz, hf, hbad q hq]
  rw [heq]
  apply (measurableSet_fibreEV z).union
  split_ifs
  · exact measurableSet_rootGoodEV.compl
  · exact MeasurableSet.empty

/-- Limits of functions of the integer root vector may be taken along the finite-tree laws.
Each finite collection of fibres whose limiting images are in an open set eventually contributes
its full mass to that open set. -/
lemma tendsto_map_rootVector
    (h212 : Tendsto (fun m : ℕ => (uniformLaw (m + 1)).map fun F =>
      signedTree F (1 / (m + 1 : ℝ))) atTop (𝓝 (kestenShapeLaw.map pointedFindOFindInfty)))
    (g : ℕ → (Σ d : ℕ, Fin d → ℤ) → VectorSpace)
    (gLimit : (Σ d : ℕ, Fin d → ℤ) → VectorSpace)
    (hg : ∀ z, Tendsto (fun m => g m z) atTop (𝓝 (gLimit z))) :
    Tendsto (fun m : ℕ => (uniformLaw (m + 1)).map fun F => g m (signedNeighbourVectorInt F))
      atTop (𝓝 ((kestenShapeLaw.map pointedFindOFindInfty).map
        (gLimit ∘ neighbourVectorIntEV))) := by
  let μ := kestenShapeLaw.map pointedFindOFindInfty
  let ν : ℕ → ProbabilityMeasure PointedEVTree :=
    fun m => (uniformLaw (m + 1)).map fun F => signedTree F (1 / (m + 1 : ℝ))
  have hmeas (f : (Σ d : ℕ, Fin d → ℤ) → VectorSpace) :
      Measurable (f ∘ neighbourVectorIntEV) :=
    Measurable.of_discrete.comp measurable_neighbourVectorIntEV
  have hmap (m : ℕ) :
      (ν m).map (g m ∘ neighbourVectorIntEV) =
        (uniformLaw (m + 1)).map (fun F => g m (signedNeighbourVectorInt F)) := by
    apply Subtype.ext
    change ((uniformLaw (m + 1)).toMeasure.map
        (fun F => signedTree F (1 / (m + 1 : ℝ)))).map (g m ∘ neighbourVectorIntEV) =
      (uniformLaw (m + 1)).toMeasure.map (fun F => g m (signedNeighbourVectorInt F))
    rw [Measure.map_map (hmeas _) Measurable.of_discrete]
    congr 1
    funext F
    exact congrArg (g m) (neighbourVectorIntEV_signedTree (by omega) F (by positivity))
  simp_rw [← hmap]
  apply tendsto_of_forall_isOpen_le_liminf_nat'
  intro G hG
  simp_rw [ProbabilityMeasure.map_apply' _ (hmeas _).aemeasurable hG.measurableSet]
  let I := {z : InjectiveIntVector // gLimit z.1 ∈ G}
  let fibre : I → Set PointedEVTree := fun z => {q | fibreEV z.1.1 q}
  have hdis : Pairwise (fun i j => Disjoint (fibre i) (fibre j)) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro q hi hj
    apply hij
    apply Subtype.ext
    apply Subtype.ext
    exact ((fibreEV_imp_rootGood_and_eq _ q hi).2).symm.trans
      (fibreEV_imp_rootGood_and_eq _ q hj).2
  have hcover : ((gLimit ∘ neighbourVectorIntEV) ⁻¹' G) ≤ᵐ[μ.toMeasure] ⋃ z, fibre z := by
    filter_upwards [ae_rootGoodEV_kestenShapeLaw] with q hq hqG
    let z := neighbourVectorIntEV q
    have hf := rootGoodEV_imp_fibreEV q hq
    have hz : Function.Injective z.2 :=
      gapsPositive_injective z (truncRep q) ((fibreEV_iff z q).mp hf).2
    exact Set.mem_iUnion.mpr ⟨⟨⟨z, hz⟩, hqG⟩, hf⟩
  refine (measure_mono_ae hcover).trans ?_
  rw [measure_iUnion hdis (fun z => measurableSet_fibreEV z.1.1), ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun s => ?_
  have hlim : Tendsto (fun m => ∑ z ∈ s, (ν m : Measure PointedEVTree) (fibre z))
      atTop (𝓝 (∑ z ∈ s, (μ : Measure PointedEVTree) (fibre z))) :=
    tendsto_finsetSum s fun z _ => tendsto_measure_fibreEV h212 z.1.1 z.1.2
  rw [← hlim.liminf_eq]
  refine liminf_le_liminf ?_ ⟨0, Eventually.of_forall fun _ => zero_le⟩
    (isCoboundedUnder_ge_of_le _ fun _ => le_top)
  have hevent : ∀ᶠ m in atTop, ∀ z ∈ s, g m z.1.1 ∈ G :=
    (Filter.eventually_all_finset s).mpr fun z _ => (hg z.1.1).eventually (hG.mem_nhds z.2)
  filter_upwards [hevent] with m hm
  rw [← measure_biUnion_finset (hdis.set_pairwise _) (fun z _ => measurableSet_fibreEV z.1.1)]
  apply measure_mono
  intro q hq
  obtain ⟨z, hzs, hqz⟩ := Set.mem_iUnion₂.mp hq
  change g m (neighbourVectorIntEV q) ∈ G
  rw [(fibreEV_imp_rootGood_and_eq _ q hqz).2]
  exact hm z hzs

/-- Corollary 3.1 without rescaling, conditional on Theorem 2.12. -/
theorem corollary_3_1_unscaled_of
    (h212 : Tendsto (fun m : ℕ => (uniformLaw (m + 1)).map fun F => signedTree F (1 / (m + 1 : ℝ)))
      atTop (𝓝 (kestenShapeLaw.map pointedFindOFindInfty))) :
    ∃ μ : ProbabilityMeasure VectorSpace,
      Tendsto (fun m : ℕ => (uniformLaw (m + 1)).map fun F =>
        (⟨(neighbourVector F).1, fun r => ((m + 1 : ℕ) : ℝ) * (neighbourVector F).2 r⟩ :
          VectorSpace)) atTop (𝓝 μ) := by
  have h := tendsto_map_rootVector h212 (fun _ => toRealVector) toRealVector
    (fun _ => tendsto_const_nhds)
  refine ⟨(kestenShapeLaw.map pointedFindOFindInfty).map
    (toRealVector ∘ neighbourVectorIntEV), h.congr fun m => ?_⟩
  congr 1
  funext F
  simp only [toRealVector, signedNeighbourVectorInt, neighbourVector]
  congr 1
  funext r
  have hn : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp

/-- The printed Corollary 3.1, conditional on Theorem 2.12. The limit has zero entries
and the root degree of the limiting tree as its length. -/
theorem corollary_3_1_of
    (h212 : Tendsto (fun m : ℕ => (uniformLaw (m + 1)).map fun F => signedTree F (1 / (m + 1 : ℝ)))
      atTop (𝓝 (kestenShapeLaw.map pointedFindOFindInfty))) :
    ∃ μ : ProbabilityMeasure VectorSpace,
      Tendsto (fun m : ℕ => (uniformLaw (m + 1)).map neighbourVector) atTop (𝓝 μ) := by
  let g (m : ℕ) (z : Σ d : ℕ, Fin d → ℤ) : VectorSpace :=
    ⟨z.1, fun r => (z.2 r : ℝ) / ((m + 1 : ℕ) : ℝ)⟩
  let gLimit (z : Σ d : ℕ, Fin d → ℤ) : VectorSpace := ⟨z.1, fun _ => 0⟩
  have hg (z : Σ d : ℕ, Fin d → ℤ) : Tendsto (fun m => g m z) atTop (𝓝 (gLimit z)) := by
    apply continuous_sigmaMk.continuousAt.tendsto.comp
    apply tendsto_pi_nhds.mpr
    intro r
    simpa [Nat.cast_add, div_eq_mul_inv] using
      (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (z.2 r : ℝ))
  refine ⟨_, tendsto_map_rootVector h212 g gLimit hg⟩

end MinimalFactorizationTrajectories.Proofs.Corollary31
