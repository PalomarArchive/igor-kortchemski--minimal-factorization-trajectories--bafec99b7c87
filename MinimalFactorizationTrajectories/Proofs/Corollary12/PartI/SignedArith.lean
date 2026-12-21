/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import MinimalFactorizationTrajectories.Trajectories

/-!
# Arithmetic of signed labels

The signed labels `signedLabel` and the signed points `signedPoint` are inverse bijections
between the points of the cycle and the signed interval.
-/

@[expose] public section

open MinimalFactorizationTrajectories

namespace MinimalFactorizationTrajectories.Proofs.Corollary12.PartI

/-- `signedPoint` is a right inverse of `signedLabel`. -/
lemma signedPoint_signedLabel {n : ℕ} [NeZero n] (_hn : 1 ≤ n) (a : Fin n) :
    signedPoint n (signedLabel a) = a := by
  apply Fin.ext
  unfold signedPoint signedLabel
  simp only
  have hnpos : (0 : ℤ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have ha := a.isLt
  by_cases hle : a.val + 1 ≤ n / 2
  · simp only [hle, ↓reduceIte]
    have h1 : ((a.val + 1 : ℤ) - 1) = (a.val : ℤ) := by omega
    rw [h1]
    have hmod : (a.val : ℤ) % (n : ℤ) = (a.val : ℤ) :=
      Int.emod_eq_of_lt (by positivity) (by exact_mod_cast ha)
    rw [hmod]
    exact_mod_cast (Int.toNat_of_nonneg (a := (a.val : ℤ)) (by positivity) :
      ((a.val : ℤ).toNat : ℤ) = _)
  · simp only [hle, ↓reduceIte]
    have hsub : (a.val + 1 : ℤ) - (n : ℤ) - 1 = (a.val : ℤ) + (n : ℤ) * (-1) := by ring
    rw [hsub, Int.add_mul_emod_self_left]
    have hmod : (a.val : ℤ) % (n : ℤ) = (a.val : ℤ) :=
      Int.emod_eq_of_lt (by positivity) (by exact_mod_cast ha)
    rw [hmod]
    exact_mod_cast (Int.toNat_of_nonneg (a := (a.val : ℤ)) (by positivity) :
      ((a.val : ℤ).toNat : ℤ) = _)

/-- On the signed interval, `signedLabel` is a left inverse of `signedPoint`. -/
lemma signedLabel_signedPoint {n : ℕ} [NeZero n] (hn : 1 ≤ n) {i : ℤ} (hi : i ∈ signedSet n) :
    signedLabel (signedPoint n i) = i := by
  unfold signedSet at hi
  simp only [Finset.mem_Icc] at hi
  have hnpos : (0 : ℤ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have hn1 : (1 : ℤ) ≤ n := by exact_mod_cast hn
  have hdiv2_lt : ((n / 2 : ℕ) : ℤ) < n := by
    have : n / 2 < n := by omega
    exact_mod_cast this
  have hdiv1_lt : (((n - 1) / 2 : ℕ) : ℤ) < n := by
    have : (n - 1) / 2 < n := by omega
    exact_mod_cast this
  have hdiv_sum : ((n / 2 : ℕ) : ℤ) < (n : ℤ) - (((n - 1) / 2 : ℕ) : ℤ) := by
    have h : n - (n - 1) / 2 = n / 2 + 1 := by omega
    have hle : (n - 1) / 2 ≤ n := by omega
    calc ((n / 2 : ℕ) : ℤ) < ((n / 2 + 1 : ℕ) : ℤ) := by
          rw [Nat.cast_add, Nat.cast_one]; omega
      _ = (((n - (n - 1) / 2 : ℕ)) : ℤ) := by rw [h]
      _ = (n : ℤ) - (((n - 1) / 2 : ℕ) : ℤ) := by rw [Nat.cast_sub hle]
  set m : ℕ := ((i - 1) % (n : ℤ)).toNat with hm_def
  have hm_nonneg : (0 : ℤ) ≤ (m : ℤ) := by positivity
  have hm_eq : (m : ℤ) = (i - 1) % (n : ℤ) := by
    dsimp [m]
    exact Int.toNat_of_nonneg (Int.emod_nonneg (i - 1) hnpos.ne')
  have hm_lt : (m : ℤ) < n := by
    rw [hm_eq]
    exact Int.emod_lt_of_pos (i - 1) hnpos
  have hcong : ((m : ℤ) + 1) % (n : ℤ) = i % (n : ℤ) := by
    have h1 : (m : ℤ) + 1 = i + (n : ℤ) * (-((i - 1) / (n : ℤ))) := by
      rw [hm_eq, Int.emod_def]
      ring
    rw [h1, Int.add_mul_emod_self_left]
  unfold signedPoint signedLabel
  simp only
  change (if m + 1 ≤ n / 2 then (m : ℤ) + 1 else (m : ℤ) + 1 - (n : ℤ)) = i
  by_cases hpos : 1 ≤ i
  · have hi_le : i ≤ ((n / 2 : ℕ) : ℤ) := hi.2
    have hi_lt_n : i < n := by omega
    have hu_lt_n : (m : ℤ) + 1 < n := by
      by_contra hnot
      have hu_eqn : (m : ℤ) + 1 = n := by omega
      have hzero : ((m : ℤ) + 1) % (n : ℤ) = 0 := by
        rw [hu_eqn]
        exact Int.emod_self
      have hizero : i % (n : ℤ) = 0 := by rw [← hcong, hzero]
      rw [Int.emod_eq_of_lt (by omega) hi_lt_n] at hizero
      omega
    have hu_nonneg : 0 ≤ (m : ℤ) + 1 := by omega
    have hui : (m : ℤ) + 1 = i := by
      have h1 := hcong
      rw [Int.emod_eq_of_lt hu_nonneg hu_lt_n, Int.emod_eq_of_lt (by omega) hi_lt_n] at h1
      exact h1
    have hle_nat : m + 1 ≤ n / 2 := by
      have : ((m + 1 : ℕ) : ℤ) ≤ ((n / 2 : ℕ) : ℤ) := by
        rw [Nat.cast_add, Nat.cast_one]
        omega
      exact_mod_cast this
    rw [ite_eq_left hle_nat]
    exact hui
  · have hi_le0 : i ≤ 0 := by omega
    have hlo : -(((n - 1) / 2 : ℕ) : ℤ) ≤ i := hi.1
    let j : ℤ := i + n
    have hj_pos : 0 < j := by
      dsimp [j]
      omega
    have hj_le_n : j ≤ n := by dsimp [j]; omega
    have hu_le_n : (m : ℤ) + 1 ≤ n := by omega
    have hu_pos : 0 < (m : ℤ) + 1 := by omega
    have hcong_j : ((m : ℤ) + 1) % (n : ℤ) = j % (n : ℤ) := by
      rw [hcong]
      have : j = i + (n : ℤ) * 1 := by dsimp [j]; ring
      rw [this, Int.add_mul_emod_self_left]
    have huj : (m : ℤ) + 1 = j := by
      have hj_nonneg : 0 ≤ j := by linarith
      by_cases hjn : j < n
      · have hu_lt_n : (m : ℤ) + 1 < n := by
          by_contra hnot
          have hu_eq : (m : ℤ) + 1 = n := by omega
          have h0 : ((m : ℤ) + 1) % (n : ℤ) = 0 := by
            rw [hu_eq, Int.emod_self]
          have hj0 : j % (n : ℤ) = 0 := by rw [← hcong_j, h0]
          rw [Int.emod_eq_of_lt hj_nonneg hjn] at hj0
          linarith
        have h := hcong_j
        rw [Int.emod_eq_of_lt (by linarith) hu_lt_n,
          Int.emod_eq_of_lt hj_nonneg hjn] at h
        exact h
      · have hj_eq : j = n := by omega
        have hu_eq : (m : ℤ) + 1 = n := by
          by_contra hne
          have hu_lt_n : (m : ℤ) + 1 < n := by omega
          have h := hcong_j
          rw [hj_eq, Int.emod_self,
            Int.emod_eq_of_lt (by linarith) hu_lt_n] at h
          linarith
        exact hu_eq.trans hj_eq.symm
    have hgt_half : ¬ (m + 1 ≤ n / 2) := by
      have h1 : ((n / 2 : ℕ) : ℤ) < (m : ℤ) + 1 := by
        dsimp [j] at huj
        omega
      intro hle
      have : ((m + 1 : ℕ) : ℤ) ≤ ((n / 2 : ℕ) : ℤ) := by
        rw [Nat.cast_add, Nat.cast_one]
        exact_mod_cast hle
      omega
    rw [ite_eq_right hgt_half]
    dsimp [j] at huj
    omega


/-- Advancing the signed index by one corresponds to the long cycle `finRotate n`. -/
lemma signedPoint_add_one {n : ℕ} [NeZero n] (i : ℤ) :
    signedPoint n (i + 1) = finRotate n (signedPoint n i) := by
  apply Fin.ext
  unfold signedPoint
  simp only
  have hn : (0 : ℤ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have hL : ((i + 1 - 1) % (n : ℤ)) = i % (n : ℤ) := by ring_nf
  rw [hL]
  rw [finRotate_apply]
  simp only [Fin.val_add, Fin.val_one']
  by_cases hn1 : n = 1
  · subst hn1
    simp
  · have h1mod : 1 % n = 1 := Nat.mod_eq_of_lt (by omega)
    rw [h1mod]
    apply Nat.cast_injective (R := ℤ)
    rw [← Int.ofNat_mod_ofNat, Nat.cast_add, Nat.cast_one]
    have h2 : 0 ≤ ((i - 1) % (n : ℤ)) := Int.emod_nonneg (i - 1) hn.ne'
    rw [Int.toNat_of_nonneg h2]
    rw [Int.toNat_of_nonneg (Int.emod_nonneg i hn.ne')]
    have hcong : ((i - 1) % (n : ℤ) + 1) % (n : ℤ) = i % (n : ℤ) := by
      have hdecomp : (i - 1) % (n : ℤ) + 1 = i + (n : ℤ) * (-((i - 1) / (n : ℤ))) := by
        rw [Int.emod_def]
        ring
      rw [hdecomp, Int.add_mul_emod_self_left]
    exact hcong.symm

/-- The signed labelling is injective. -/
lemma signedLabel_injective {n : ℕ} [NeZero n] (hn : 1 ≤ n) :
    Function.Injective (signedLabel (n := n)) := by
  intro a b h
  calc a = signedPoint n (signedLabel a) := (signedPoint_signedLabel hn a).symm
    _ = signedPoint n (signedLabel b) := by rw [h]
    _ = b := signedPoint_signedLabel hn b

end MinimalFactorizationTrajectories.Proofs.Corollary12.PartI

