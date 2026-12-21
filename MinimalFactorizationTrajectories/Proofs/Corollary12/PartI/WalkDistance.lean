/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import MinimalFactorizationTrajectories.Proofs.Corollary12.PartI.FiniteStat
public import MinimalFactorizationTrajectories.Proofs.Lemma26
public import MinimalFactorizationTrajectories.Proofs.Lemma28

/-!
# Moving times as graph distance

The trajectory `k ↦ partialProduct F k a` traces a trail through the transposition graph of a
minimal factorization. Since that graph is a tree, the number of moving times of `a` is the
graph distance from `a` to `finRotate n a`.
-/

@[expose] public section

open BGW BGW.LocallyFinite BGW.Spine
open MinimalFactorizationTrajectories
open SimpleGraph

namespace MinimalFactorizationTrajectories.Proofs.Corollary12.PartI

noncomputable section

variable {n : ℕ}

/-- The position of the trajectory of `a` after `k` transposition times. -/
def trajState (F : Factorization n) (a : Fin n) (k : ℕ) : Fin n :=
  partialProduct F k a

lemma trajState_succ (hn : 1 ≤ n) (F : Factorization n) (a : Fin n) (k : ℕ) :
    trajState F a (k + 1) = transposition F (k + 1) (trajState F a k) := by
  unfold trajState
  rw [Proofs.Lemma26.partialProduct_succ hn F k]
  rfl

lemma trajState_finRotate (F : Factorization n) (hn : 2 ≤ n) (a : Fin n) :
    trajState F a (n - 1) = finRotate n a := by
  unfold trajState
  rw [Proofs.Lemma26.partialProduct_ge (by omega) F le_rfl]

/-- The walk in the factorization graph obtained by following the trajectory and skipping the
steps at which the point does not move. -/
noncomputable def trajWalk (hn : 1 ≤ n) (F : Factorization n) (a : Fin n) :
    (m : ℕ) → Walk (factorizationGraph F) a (trajState F a m)
  | 0 => Walk.nil
  | m + 1 =>
      if h : trajState F a (m + 1) = trajState F a m then
        (trajWalk hn F a m).copy rfl h.symm
      else
        (trajWalk hn F a m).concat
          (Proofs.Lemma26.adj_of_transposition_apply_ne hn F (trajState_succ hn F a m).symm h)

/-- The times `k < m` at which the trajectory moves, zero-based. -/
def moveList (F : Factorization n) (a : Fin n) (m : ℕ) : List ℕ :=
  (List.range m).filter fun k => decide (trajState F a (k + 1) ≠ trajState F a k)

lemma trajWalk_length (hn : 1 ≤ n) (F : Factorization n) (a : Fin n) (m : ℕ) :
    (trajWalk hn F a m).length = (moveList F a m).length := by
  induction m with
  | zero => rfl
  | succ m ih =>
      unfold trajWalk
      by_cases h : trajState F a (m + 1) = trajState F a m
      · rw [dite_eq_left h, Walk.length_copy, ih]
        unfold moveList
        rw [List.range_succ, List.filter_append]
        simp [h]
      · rw [dite_eq_right h, Walk.length_concat, ih]
        unfold moveList
        rw [List.range_succ, List.filter_append]
        simp [h]

lemma movingTimes_eq_image_moveList (F : Factorization n) (a : Fin n) :
    movingTimes F a = (moveList F a (n - 1)).toFinset.image (· + 1) := by
  classical
  ext j
  simp only [movingTimes, moveList, Finset.mem_filter, Finset.mem_Icc, Finset.mem_image,
    List.mem_toFinset, List.mem_filter, List.mem_range]
  constructor
  · rintro ⟨⟨hj1, hjn⟩, hne⟩
    refine ⟨j - 1, ⟨by omega, ?_⟩, by omega⟩
    have hjp : j - 1 + 1 = j := by omega
    simp [trajState, hjp]
    intro h
    exact hne h.symm
  · rintro ⟨k, ⟨hkl, hk⟩, rfl⟩
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    have hk' : trajState F a (k + 1) ≠ trajState F a k := of_decide_eq_true hk
    intro h
    exact hk' (by simpa [trajState] using h.symm)

lemma movingTimes_card_eq_moveList_length (F : Factorization n) (a : Fin n) :
    (movingTimes F a).card = (moveList F a (n - 1)).length := by
  classical
  rw [movingTimes_eq_image_moveList]
  rw [Finset.card_image_of_injective _ (fun x y h => by omega)]
  rw [List.toFinset_card_of_nodup]
  apply List.Nodup.filter
  exact List.nodup_range

/-- The edges traversed by the trajectory walk. -/
noncomputable def trajEdgeList (F : Factorization n) (a : Fin n) (m : ℕ) : List (Sym2 (Fin n)) :=
  (moveList F a m).map fun k => s(trajState F a k, trajState F a (k + 1))

lemma moveList_succ_eq (F : Factorization n) (a : Fin n) (m : ℕ)
    (h : trajState F a (m + 1) = trajState F a m) :
    moveList F a (m + 1) = moveList F a m := by
  unfold moveList
  rw [List.range_succ, List.filter_append]
  simp [h]

lemma moveList_succ_ne (F : Factorization n) (a : Fin n) (m : ℕ)
    (h : trajState F a (m + 1) ≠ trajState F a m) :
    moveList F a (m + 1) = moveList F a m ++ [m] := by
  unfold moveList
  rw [List.range_succ, List.filter_append]
  simp [h]

lemma edges_trajWalk (hn : 1 ≤ n) (F : Factorization n) (a : Fin n) (m : ℕ) :
    (trajWalk hn F a m).edges = trajEdgeList F a m := by
  induction m with
  | zero => rfl
  | succ m ih =>
      by_cases h : trajState F a (m + 1) = trajState F a m
      · unfold trajWalk
        rw [dite_eq_left h, Walk.edges_copy, ih]
        unfold trajEdgeList
        rw [moveList_succ_eq F a m h]
      · unfold trajWalk
        rw [dite_eq_right h, Walk.edges_concat, ih]
        unfold trajEdgeList
        rw [moveList_succ_ne F a m h]
        simp

lemma transposition_mem (F : Factorization n) (hn : 2 ≤ n) {j : ℕ}
    (hj1 : 1 ≤ j) (hj2 : j ≤ n - 1) :
    transposition F j ∈ F.1.1 := by
  rw [Proofs.Lemma26.transposition_eq_getElem (by omega : 1 ≤ n) F hj1 hj2]
  exact List.getElem_mem _

lemma state_ne_of_mem_moveList {F : Factorization n} {a : Fin n} {m k : ℕ}
    (hk : k ∈ moveList F a m) :
    trajState F a (k + 1) ≠ trajState F a k := by
  unfold moveList at hk
  exact of_decide_eq_true (List.mem_filter.mp hk).2

lemma state_lt_of_mem_moveList {F : Factorization n} {a : Fin n} {m k : ℕ}
    (hk : k ∈ moveList F a m) : k < m := by
  unfold moveList at hk
  exact List.mem_range.mp (List.mem_filter.mp hk).1

lemma moveEdge_injective (F : Factorization n) (hn : 2 ≤ n) (a : Fin n)
    {k₁ k₂ : ℕ} (hk₁ : k₁ ∈ moveList F a (n - 1)) (hk₂ : k₂ ∈ moveList F a (n - 1))
    (h : s(trajState F a k₁, trajState F a (k₁ + 1)) =
      s(trajState F a k₂, trajState F a (k₂ + 1))) :
    k₁ = k₂ := by
  have hne₁ := state_ne_of_mem_moveList hk₁
  have hne₂ := state_ne_of_mem_moveList hk₂
  have hlt₁ := state_lt_of_mem_moveList hk₁
  have hlt₂ := state_lt_of_mem_moveList hk₂
  have hswap₁ : Equiv.swap (trajState F a k₁) (trajState F a (k₁ + 1)) =
      transposition F (k₁ + 1) := by
    symm
    apply Proofs.Lemma26.isSwap_eq_swap_of_apply_ne
      (F.2.1 (transposition F (k₁ + 1)) (transposition_mem F hn (by omega) (by omega)))
    · exact (trajState_succ (by omega) F a k₁).symm
    · exact hne₁
  have hswap₂ : Equiv.swap (trajState F a k₂) (trajState F a (k₂ + 1)) =
      transposition F (k₂ + 1) := by
    symm
    apply Proofs.Lemma26.isSwap_eq_swap_of_apply_ne
      (F.2.1 (transposition F (k₂ + 1)) (transposition_mem F hn (by omega) (by omega)))
    · exact (trajState_succ (by omega) F a k₂).symm
    · exact hne₂
  have hτ : transposition F (k₁ + 1) = transposition F (k₂ + 1) := by
    rcases Sym2.eq_iff.mp h with ⟨hab, hcd⟩ | ⟨hab, hcd⟩
    · rw [← hswap₁, ← hswap₂, hab, hcd]
    · rw [← hswap₁, ← hswap₂, hab, hcd, Equiv.swap_comm]
  exact Nat.succ.inj (Proofs.Lemma28.transposition_inj_on_range F hn (by omega) (by omega) (by omega) (by omega) hτ)

lemma edgeList_nodup (F : Factorization n) (hn : 2 ≤ n) (a : Fin n) :
    (trajEdgeList F a (n - 1)).Nodup := by
  unfold trajEdgeList
  apply List.Nodup.map_on
  · intro x hx y hy hxy
    exact moveEdge_injective F hn a hx hy hxy
  · exact List.Nodup.filter _ (List.nodup_range)

lemma trajWalk_isTrail (F : Factorization n) (hn : 2 ≤ n) (a : Fin n) :
    (trajWalk (by omega : 1 ≤ n) F a (n - 1)).IsTrail := by
  rw [Walk.isTrail_def, edges_trajWalk]
  exact edgeList_nodup F hn a

/-- The number of moving times of a point in a minimal factorization is the graph distance
from `a` to its image under the long cycle. -/
theorem movingTimes_card_eq_dist (F : Factorization n) (hn : 2 ≤ n) (a : Fin n) :
    (movingTimes F a).card = (factorizationGraph F).dist a (finRotate n a) := by
  classical
  have hn1 : 1 ≤ n := by omega
  let p0 := trajWalk hn1 F a (n - 1)
  have hp0_trail : p0.IsTrail := trajWalk_isTrail F hn a
  let p : Walk (factorizationGraph F) a (finRotate n a) :=
    p0.copy rfl (trajState_finRotate F hn a)
  have hp_trail : p.IsTrail := by
    simpa [p] using hp0_trail
  have hG := Proofs.Lemma26.factorizationGraph_isTree hn1 F
  have hp_path : p.IsPath := (hG.isAcyclic.isPath_iff_isTrail p).mpr hp_trail
  obtain ⟨q, hq_path, hq_len⟩ := hG.connected.exists_path_of_dist a (finRotate n a)
  have hpq : p = q := (hG.existsUnique_path a (finRotate n a)).unique hp_path hq_path
  have hlen0 : p0.length = (factorizationGraph F).dist a (finRotate n a) := by
    calc p0.length = p.length := by simp [p]
      _ = q.length := congrArg Walk.length hpq
      _ = _ := hq_len
  calc (movingTimes F a).card = (moveList F a (n - 1)).length :=
        movingTimes_card_eq_moveList_length F a
    _ = p0.length := (trajWalk_length hn1 F a (n - 1)).symm
    _ = _ := hlen0

end

end MinimalFactorizationTrajectories.Proofs.Corollary12.PartI

