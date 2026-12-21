/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import MinimalFactorizationTrajectories.Proofs.Theorem11.FiniteSide

/-!
# The signed labelling `a ↦ ã` of `Fin n`

Basic bijection facts for `signedLabel` and `signedPoint`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open BGW BGW.LocallyFinite BGW.Spine
open scoped Topology

namespace MinimalFactorizationTrajectories.Proofs.Theorem11

theorem signedLabel_mem_signedSet {n : ℕ} [NeZero n] (a : Fin n) :
    signedLabel a ∈ signedSet n := by
  unfold signedLabel signedSet
  simp only [Finset.mem_Icc]
  have hn : (0 : ℤ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have ha0 : (0 : ℤ) ≤ a.val := by exact_mod_cast Nat.zero_le a.val
  have haN : (a.val : ℤ) < n := by exact_mod_cast a.isLt
  by_cases h : a.val + 1 ≤ n / 2
  · simp only [h, ↓reduceIte]
    constructor <;> omega
  · simp only [h, ↓reduceIte]
    constructor <;> omega

theorem signedPoint_signedLabel {n : ℕ} [NeZero n] (a : Fin n) :
    signedPoint n (signedLabel a) = a := by
  apply Fin.ext
  unfold signedPoint signedLabel
  have hn : (0 : ℤ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have ha0 : (0 : ℤ) ≤ a.val := by exact_mod_cast Nat.zero_le a.val
  have haN : (a.val : ℤ) < n := by exact_mod_cast a.isLt
  have ha0' : ((a.val : ℕ) : ℤ) = a.val := rfl
  split_ifs with h
  · dsimp only
    have hsub : ((a.val : ℤ) + 1 - 1) = a.val := by ring
    rw [hsub, Int.emod_eq_of_lt ha0 haN]
    exact_mod_cast Int.toNat_of_nonneg ha0
  · dsimp only
    have hsub : ((a.val : ℤ) + 1 - n - 1) = a.val + (n : ℤ) * (-1) := by ring
    rw [hsub, Int.add_mul_emod_self_left (a.val : ℤ) (n : ℤ) (-1),
      Int.emod_eq_of_lt ha0 haN]
    exact_mod_cast Int.toNat_of_nonneg ha0

theorem signedPoint_inj {n : ℕ} [NeZero n] {i j : ℤ}
    (hi : i ∈ signedSet n) (hj : j ∈ signedSet n)
    (h : signedPoint n i = signedPoint n j) : i = j := by
  unfold signedSet at hi hj
  simp only [Finset.mem_Icc] at hi hj
  have hn : (0 : ℤ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have hval := congrArg Fin.val h
  unfold signedPoint at hval
  dsimp only at hval
  have hem : (i - 1) % (n : ℤ) = (j - 1) % (n : ℤ) := by
    have h1 : (((i - 1) % (n : ℤ)).toNat : ℤ) = (i - 1) % (n : ℤ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg _ hn.ne')
    have h2 : (((j - 1) % (n : ℤ)).toNat : ℤ) = (j - 1) % (n : ℤ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg _ hn.ne')
    rw [← h1, ← h2, hval]
  have hdvd : (n : ℤ) ∣ i - j := by
    have h0 := (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hem)
    have hsub : (i - 1) - (j - 1) = i - j := by ring
    rw [hsub] at h0
    exact (Int.dvd_iff_emod_eq_zero).mpr h0
  have habs : |i - j| < (n : ℤ) := by
    rw [abs_lt]
    constructor <;> omega
  have hzero : i - j = 0 := Int.eq_zero_of_abs_lt_dvd hdvd habs
  omega

theorem signedLabel_signedPoint {n : ℕ} [NeZero n] {i : ℤ} (hi : i ∈ signedSet n) :
    signedLabel (signedPoint n i) = i := by
  have hmem := signedLabel_mem_signedSet (signedPoint n i)
  have h := signedPoint_signedLabel (signedPoint n i)
  exact signedPoint_inj hmem hi h

end MinimalFactorizationTrajectories.Proofs.Theorem11
