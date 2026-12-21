/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import MinimalFactorizationTrajectories.Proofs.Theorem13

/-!
# Horizontal symmetry

Reindexing by the reflection of factorizations fixing the point `0`.
-/

@[expose] public section

open MinimalFactorizationTrajectories

namespace MinimalFactorizationTrajectories.Proofs.HorizontalSymmetry

/-- Reflection fixing `0` sends `j + 1` to `Fin.rev j`. -/
theorem reflPerm_one_finRotate (n : ℕ) (j : Fin n) :
    Proofs.Theorem13.reflPerm n 1 (finRotate n j) = Fin.rev j := by
  unfold Proofs.Theorem13.reflPerm
  rw [pow_one, Equiv.Perm.mul_apply, Proofs.Theorem13.revPerm_finRotate_apply,
    Equiv.apply_symm_apply, Fin.revPerm_apply]

/-- The reflection of order one fixes the point `0`. -/
theorem reflPerm_one_zero (n : ℕ) (hn : 1 ≤ n) :
    Proofs.Theorem13.reflPerm n 1 (⟨0, hn⟩ : Fin n) = ⟨0, hn⟩ := by
  cases n with
  | zero => omega
  | succ n =>
    apply Fin.ext
    simp [Proofs.Theorem13.reflPerm, Equiv.Perm.mul_apply, finRotate_apply,
      Fin.revPerm_apply]

/-- Reflection fixing `0` sends `Fin.rev j` to `j + 1`. -/
theorem reflPerm_one_rev (n : ℕ) (j : Fin n) :
    Proofs.Theorem13.reflPerm n 1 (Fin.rev j) = finRotate n j := by
  unfold Proofs.Theorem13.reflPerm
  rw [pow_one, Equiv.Perm.mul_apply, ← Fin.revPerm_apply]
  simp only [Fin.revPerm_apply, Fin.rev_rev]

/-- **Equation (`eq:Horizontal_Symmetry`)**, proved by reindexing factorizations by reflection. -/
theorem horizontal_symmetry {R : Type*} [CommSemiring R]
    (n : ℕ) (hn : 1 ≤ n) (j : Fin n) (x y : R) :
    (∑ F : Factorization n,
      x ^ (transpositionTimes F ⟨0, hn⟩).card * y ^ (movingTimes F j).card) =
    ∑ F : Factorization n,
      x ^ (transpositionTimes F ⟨0, hn⟩).card * y ^ (movingTimes F (Fin.rev j)).card := by
  let e : Factorization n ≃ Factorization n :=
    Equiv.ofBijective (Proofs.Theorem13.reflFactorization 1)
      (Proofs.Theorem13.reflFactorization_injective 1).bijective_of_finite
  refine Fintype.sum_equiv e _ _ (fun F => ?_)
  dsimp [e]
  rw [Proofs.Theorem13.card_transpositionTimes_reflFactorization,
    Proofs.Theorem13.card_movingTimes_reflFactorization,
    reflPerm_one_zero, reflPerm_one_rev]
  simp only [Equiv.Perm.inv_def, Equiv.symm_apply_apply]

end MinimalFactorizationTrajectories.Proofs.HorizontalSymmetry
