/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Combinatorics.MinimalTranspositionFactorization
public import Mathlib.Probability.UniformOn
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
# Minimal factorizations, trajectories and the statistics `T_i`, `M_i`

Notation of Section 1 of [FerayKortchemski2019] (arXiv:1810.07586v2).

* The point `a : Fin n` stands for the paper's point `a + 1` of `{1, …, n}`; with this convention
  `finRotate n` is the `n`-cycle `(1, 2, …, n)`.
* A minimal factorization `F : Factorization n` stores the word `(τ_1, …, τ_{n-1})` in
  chronological order, and its reversed list product is `finRotate n`: products are read from left
  to right, as in the paper (`τ_1 τ_2` first applies `τ_1`, then `τ_2`).
* `partialProduct F k` is the paper's `τ_1 ⋯ τ_k`, as a permutation acting on points.
* `signedLabel` is the relabelling `a ↦ ã` of Section 1.2, onto
  `{-⌊(n-1)/2⌋, …, ⌊n/2⌋}`, and `signedPoint n` its inverse.
-/

@[expose] public section

open MeasureTheory
open BGW.Combinatorics BGW.Combinatorics.NonCrossing

namespace MinimalFactorizationTrajectories

/-- The set `𝔐_n` of minimal factorizations of the `n`-cycle `(1, 2, …, n)` into `n - 1`
transpositions. -/
abbrev Factorization (n : ℕ) : Type := MinimalFactorization (finRotate n)

/-- Minimal factorizations form a finite type. -/
noncomputable instance instFintypeFactorization (n : ℕ) : Fintype (Factorization n) :=
  minimalFactorizationFintype (finRotate n)

/-- Every subset of the finite set of factorizations is measurable. -/
instance instMeasurableSpaceFactorization (n : ℕ) : MeasurableSpace (Factorization n) := ⊤

instance instDiscreteMeasurableSpaceFactorization (n : ℕ) :
    DiscreteMeasurableSpace (Factorization n) :=
  ⟨fun _ => trivial⟩

/-- There is at least one minimal factorization (Dénes: there are `n ^ (n - 2)` of them). -/
instance instNonemptyFactorization (n : ℕ) : Nonempty (Factorization n) := by
  classical
  have h := card_longCycleFactorization (n := n)
  apply Fintype.card_pos_iff.mp
  have hpos : (0 : NNReal) < (n : NNReal) ^ (n - 2) := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · exact pow_pos (by exact_mod_cast hn) _
  rw [← h] at hpos
  exact_mod_cast hpos

/-- The law of a uniform random minimal factorization `𝓕^{(n)}` of `(1, 2, …, n)`. -/
noncomputable def uniformLaw (n : ℕ) : ProbabilityMeasure (Factorization n) :=
  ⟨ProbabilityTheory.uniformOn Set.univ, inferInstance⟩

variable {n : ℕ}

/-- The transposition `τ_j` of a factorization, for `1 ≤ j ≤ n - 1` (the identity otherwise). -/
def transposition (F : Factorization n) (j : ℕ) : Equiv.Perm (Fin n) :=
  if j = 0 then 1 else F.1.1.getD (j - 1) 1

/-- The partial product `τ_1 τ_2 ⋯ τ_k` in the paper's left-to-right convention, as the
permutation that first applies `τ_1`, then `τ_2`, and so on. It is the identity for `k = 0` and
the whole product `(1, 2, …, n)` for `k ≥ n - 1`. -/
def partialProduct (F : Factorization n) (k : ℕ) : Equiv.Perm (Fin n) :=
  (F.1.1.take k).reverse.prod

/-- The set `T_a` of times `1 ≤ j ≤ n - 1` such that the transposition `τ_j` contains the point
`a`. -/
noncomputable def transpositionTimes (F : Factorization n) (a : Fin n) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 (n - 1)).filter fun j => transposition F j a ≠ a

/-- The set `M_a` of times `1 ≤ j ≤ n - 1` at which the trajectory of `a` moves:
`τ_1 ⋯ τ_{j-1}(a) ≠ τ_1 ⋯ τ_j(a)`. -/
noncomputable def movingTimes (F : Factorization n) (a : Fin n) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 (n - 1)).filter fun j => partialProduct F (j - 1) a ≠ partialProduct F j a

/-! ### Signed labels -/

/-- The integer interval `{-⌊(n-1)/2⌋, …, 0, 1, …, ⌊n/2⌋}` of signed labels. -/
def signedSet (n : ℕ) : Finset ℤ :=
  Finset.Icc (-(((n - 1) / 2 : ℕ) : ℤ)) ((n / 2 : ℕ) : ℤ)

/-- The signed label `ã` of the paper's point `a + 1`: itself if it is at most `n / 2`, and itself
minus `n` otherwise. -/
def signedLabel (a : Fin n) : ℤ :=
  if a.val + 1 ≤ n / 2 then (a.val + 1 : ℤ) else (a.val + 1 : ℤ) - n

/-- The point whose paper label is congruent to `i` modulo `n`; on `signedSet n`, the inverse of
`signedLabel`. -/
def signedPoint (n : ℕ) [NeZero n] (i : ℤ) : Fin n :=
  ⟨((i - 1) % (n : ℤ)).toNat, by
    have hn : (0 : ℤ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
    have h0 := Int.emod_nonneg (i - 1) hn.ne'
    have h1 := Int.emod_lt_of_pos (i - 1) hn
    omega⟩

/-- The trajectory `X^{(n)}_i(k) = τ̃_1 ⋯ τ̃_k (i)` of the signed label `i` in the relabelled
factorization `𝓕̃^{(n)}`, for `0 ≤ k ≤ n` (constant from `k = n - 1` on). Meaningful for
`i ∈ signedSet n`. -/
def trajectory [NeZero n] (F : Factorization n) (i : ℤ) (k : ℕ) : ℤ :=
  signedLabel (partialProduct F k (signedPoint n i))

/-- The set `𝕋̃_i` of times of the transpositions of `𝓕̃^{(n)}` that contain the signed label
`i`. -/
noncomputable def signedTranspositionTimes [NeZero n] (F : Factorization n) (i : ℤ) :
    Finset ℕ :=
  transpositionTimes F (signedPoint n i)

/-- The set `𝕄̃_i` of times of the transpositions of `𝓕̃^{(n)}` that affect the trajectory of the
signed label `i`. -/
noncomputable def signedMovingTimes [NeZero n] (F : Factorization n) (i : ℤ) : Finset ℕ :=
  movingTimes F (signedPoint n i)

end MinimalFactorizationTrajectories
