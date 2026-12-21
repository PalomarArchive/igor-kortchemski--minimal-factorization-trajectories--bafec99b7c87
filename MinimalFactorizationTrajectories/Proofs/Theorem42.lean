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
public import MinimalFactorizationTrajectories.Proofs.Lemma41

/-!
# Proof of Theorem 4.2

Helper module of the proof node; the statement is in `MinimalFactorizationTrajectories.Statements`.
-/

@[expose] public section

namespace MinimalFactorizationTrajectories.Proofs.Theorem42

open MinimalFactorizationTrajectories.Proofs.Lemma41

variable {n : ℕ}

/-- Membership in the set of times at which the trajectory of `a` moves. -/
theorem mem_movingTimes (F : Factorization n) (a : Fin n) (j : ℕ) :
    j ∈ movingTimes F a ↔ 1 ≤ j ∧ j ≤ n - 1 ∧
      partialProduct F (j - 1) a ≠ partialProduct F j a := by
  simp [movingTimes, and_assoc]

/-- Membership in the set of transpositions of `F` containing the point `a`. -/
theorem mem_transpositionTimes (F : Factorization n) (a : Fin n) (j : ℕ) :
    j ∈ transpositionTimes F a ↔ 1 ≤ j ∧ j ≤ n - 1 ∧ transposition F j a ≠ a := by
  simp [transpositionTimes, and_assoc]

/-- A dual transposition `d_j` moves `a` exactly when `P_{j-1} a ≠ P_j a`. -/
theorem dualTransposition_apply_ne_iff (F : Factorization n) {j : ℕ} (hj1 : 1 ≤ j)
    (hj2 : j ≤ n - 1) (a : Fin n) :
    dualTransposition F j a ≠ a ↔
      partialProduct F (j - 1) a ≠ partialProduct F j a := by
  have hsucc : partialProduct F j = transposition F j * partialProduct F (j - 1) := by
    have h := partialProduct_succ F (k := j - 1) (by omega)
    rwa [show j - 1 + 1 = j by omega] at h
  rw [dualTransposition, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hsucc]
  rw [Equiv.Perm.mul_apply]
  constructor
  · intro h heq
    apply h
    rw [← heq]
    simp
  · intro h heq
    apply h
    have h' := congrArg (partialProduct F (j - 1)) heq
    simpa using h'.symm

/-- The partial products of the explicit dual factorization are expressed through those of `F`. -/
theorem partialProduct_dualFactorizationExplicit (F : Factorization n) :
    ∀ s, s ≤ n - 1 →
      partialProduct (dualFactorizationExplicit F) s =
        (partialProduct F (n - 1 - s))⁻¹ * partialProduct F (n - 1) := by
  intro s
  induction s with
  | zero =>
    intro hs
    simp [partialProduct_zero]
  | succ s ih =>
    intro hs
    have hlt : s < n - 1 := by omega
    rw [partialProduct_succ (dualFactorizationExplicit F) hlt]
    rw [transposition_dualFactorizationExplicit F (by omega) (by omega)]
    rw [dualTransposition_eq_partialProduct F (by omega) (by omega)]
    rw [ih (by omega)]
    have h1 : n - 1 - s = n - (s + 1) := by omega
    have h2 : n - 1 - (s + 1) = n - (s + 1) - 1 := by omega
    rw [h1, h2]
    group

/-- The partial product of the dual factorization applied to `(finRotate n).symm i`. -/
theorem partialProduct_dualFactorizationExplicit_finRotate_symm_apply (F : Factorization n)
    {s : ℕ} (hs : s ≤ n - 1) (i : Fin n) :
    partialProduct (dualFactorizationExplicit F) s ((finRotate n).symm i) =
      (partialProduct F (n - 1 - s))⁻¹ i := by
  rw [partialProduct_dualFactorizationExplicit F s hs, partialProduct_full F,
    Equiv.Perm.mul_apply, Equiv.apply_symm_apply]

/-- The moving condition for the dual word at the rotated point is the transposition condition
for `F`. -/
theorem partialProduct_inv_apply_ne_iff (F : Factorization n) {t : ℕ} (ht1 : 1 ≤ t)
    (ht2 : t ≤ n - 1) (i : Fin n) :
    (partialProduct F t)⁻¹ i ≠ (partialProduct F (t - 1))⁻¹ i ↔
      transposition F t i ≠ i := by
  obtain ⟨a, b, hab, hτ⟩ := transposition_mem F ht1 ht2
  have hsucc : partialProduct F t = transposition F t * partialProduct F (t - 1) := by
    have h := partialProduct_succ F (k := t - 1) (by omega)
    rwa [show t - 1 + 1 = t by omega] at h
  have hτinv : (transposition F t)⁻¹ = transposition F t := by
    rw [hτ, Equiv.swap_inv]
  have hPtinv : (partialProduct F t)⁻¹ =
      (partialProduct F (t - 1))⁻¹ * transposition F t := by
    rw [hsucc, mul_inv_rev, hτinv]
  rw [hPtinv]
  simp only [Equiv.Perm.mul_apply]
  constructor
  · intro h heq
    apply h
    rw [heq]
  · intro h heq
    apply h
    exact (partialProduct F (t - 1)).symm.injective heq

/-- The map `j ↦ n - j` identifies the moving times of `F` at `i` with the transposition times
of the explicit dual factorization at `i`. -/
theorem card_movingTimes_eq_card_transpositionTimes_dual (F : Factorization n) (i : Fin n) :
    (movingTimes F i).card =
      (transpositionTimes (dualFactorizationExplicit F) i).card := by
  refine Finset.card_bij (fun j _ => n - j) ?hmem ?hinj ?hsurj
  · intro j hj
    rw [mem_movingTimes] at hj
    rw [mem_transpositionTimes]
    refine ⟨by omega, by omega, ?_⟩
    rw [transposition_dualFactorizationExplicit F (by omega) (by omega)]
    have hpow : n - (n - j) = j := by omega
    rw [hpow]
    exact (dualTransposition_apply_ne_iff F hj.1 hj.2.1 i).mpr hj.2.2
  · intro j₁ hj₁ j₂ hj₂ heq
    rw [mem_movingTimes] at hj₁ hj₂
    omega
  · intro s hs
    rw [mem_transpositionTimes] at hs
    refine ⟨n - s, ?_, by omega⟩
    rw [mem_movingTimes]
    refine ⟨by omega, by omega, ?_⟩
    rw [transposition_dualFactorizationExplicit F hs.1 hs.2.1] at hs
    exact (dualTransposition_apply_ne_iff F (by omega) (by omega) i).mp hs.2.2

/-- The map `t ↦ n - t` identifies the transposition times of `F` at `i` with the moving times
of the explicit dual factorization at `(finRotate n).symm i`. -/
theorem card_transpositionTimes_eq_card_movingTimes_dual_symm (F : Factorization n) (i : Fin n) :
    (transpositionTimes F i).card =
      (movingTimes (dualFactorizationExplicit F) ((finRotate n).symm i)).card := by
  refine Finset.card_bij (fun t _ => n - t) ?hmem ?hinj ?hsurj
  · intro t ht
    rw [mem_transpositionTimes] at ht
    rw [mem_movingTimes]
    refine ⟨by omega, by omega, ?_⟩
    have h1 : n - 1 - (n - t) = t - 1 := by omega
    have h2 : n - 1 - (n - t - 1) = t := by omega
    rw [partialProduct_dualFactorizationExplicit_finRotate_symm_apply F (by omega) i,
      partialProduct_dualFactorizationExplicit_finRotate_symm_apply F (by omega) i,
      h1, h2]
    exact (partialProduct_inv_apply_ne_iff F ht.1 ht.2.1 i).mpr ht.2.2
  · intro t₁ ht₁ t₂ ht₂ heq
    rw [mem_transpositionTimes] at ht₁ ht₂
    omega
  · intro s hs
    rw [mem_movingTimes] at hs
    refine ⟨n - s, ?_, by omega⟩
    rw [mem_transpositionTimes]
    refine ⟨by omega, by omega, ?_⟩
    have h1 : n - 1 - (s - 1) = n - s := by omega
    have h2 : n - 1 - s = n - s - 1 := by omega
    rw [partialProduct_dualFactorizationExplicit_finRotate_symm_apply F (by omega) i,
      partialProduct_dualFactorizationExplicit_finRotate_symm_apply F (by omega) i,
      h1, h2] at hs
    exact (partialProduct_inv_apply_ne_iff F (by omega) (by omega) i).mp hs.2.2

/-- Theorem 4.2 for the explicit dual factorization. -/
theorem theorem_4_2_explicit (F : Factorization n) (i : Fin n) :
    (movingTimes F i).card =
        (transpositionTimes (dualFactorizationExplicit F) i).card ∧
      (transpositionTimes F i).card =
        (movingTimes (dualFactorizationExplicit F) ((finRotate n).symm i)).card :=
  ⟨card_movingTimes_eq_card_transpositionTimes_dual F i,
    card_transpositionTimes_eq_card_movingTimes_dual_symm F i⟩

/-- Theorem 4.2: for any factorization `G` dual to `F`,
`#M^F_i = #T^G_i` and `#T^F_i = #M^G_{(finRotate n).symm i}`. -/
theorem theorem_4_2_proof (n : ℕ) (F G : Factorization n) (hG : IsDualFactorization F G)
    (i : Fin n) :
    (movingTimes F i).card = (transpositionTimes G i).card ∧
      (transpositionTimes F i).card =
        (movingTimes G ((finRotate n).symm i)).card := by
  have hn : 1 ≤ n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst n
      exact Fin.elim0 i
    · exact h
  have huniq := (lemma_4_1_proof n F).unique hG
    (@isDualFactorization_explicit n ⟨hn⟩ F)
  rw [huniq]
  exact theorem_4_2_explicit F i

end MinimalFactorizationTrajectories.Proofs.Theorem42
