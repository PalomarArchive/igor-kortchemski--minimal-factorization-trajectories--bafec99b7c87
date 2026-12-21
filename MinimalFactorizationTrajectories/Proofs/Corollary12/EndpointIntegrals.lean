/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # Integrals for the Poisson Find endpoint laws -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal Interval

namespace MinimalFactorizationTrajectories.Proofs.Corollary12

/-- Integrating a nonnegative function over unit marks above a threshold agrees with the
corresponding real interval integral. -/
theorem lintegral_unitInterval_Ioi_ofReal (x : unitInterval) {f : ℝ → ℝ} (hf : Continuous f)
    (hp : ∀ y ∈ Icc (x : ℝ) 1, 0 ≤ f y) :
    (∫⁻ y : unitInterval in Ioi x, ENNReal.ofReal (f y)) =
      ENNReal.ofReal (∫ y in (x : ℝ)..1, f y) := by
  have hm := setLIntegral_map (μ := (volume : Measure unitInterval)) (s := Ioi (x : ℝ))
    (g := fun y : unitInterval => (y : ℝ)) measurableSet_Ioi
    (ENNReal.measurable_ofReal.comp hf.measurable) measurable_subtype_coe
  change (∫⁻ y : ℝ in Ioi (x : ℝ), ENNReal.ofReal (f y)
    ∂Measure.map (fun y : unitInterval => (y : ℝ)) volume) =
      (∫⁻ y : unitInterval in Ioi x, ENNReal.ofReal (f y)) at hm
  rw [← hm, unitInterval.measurePreserving_coe.map_eq, Measure.restrict_restrict measurableSet_Ioi]
  have he : Ioi (x : ℝ) ∩ unitInterval = Ioc (x : ℝ) 1 := by
    ext y
    exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, x.2.1.trans h.1.le, h.2⟩⟩
  rw [he, intervalIntegral.integral_of_le x.2.2, ofReal_integral_eq_lintegral_ofReal]
  · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le x.2.2).mp
      (hf.intervalIntegrable _ _)
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    exact hp y ⟨hy.1.le, hy.2⟩

/-- Polynomial integral used by the depth recurrence. -/
theorem integral_remaining_pow (a : ℝ) (n : ℕ) :
    (∫ y in a..1, (1 - y) ^ n) = (1 - a) ^ (n + 1) / (n + 1 : ℝ) := by
  have hd (y : ℝ) : HasDerivAt (fun z : ℝ => -(1 - z) ^ (n + 1) / (n + 1 : ℝ))
      ((1 - y) ^ n) y := by
    have hh : HasDerivAt (fun z : ℝ => -(1 - z) ^ (n + 1) / (n + 1 : ℝ))
        (-(↑(n + 1) * (1 - y) ^ (n + 1 - 1) * (0 - 1)) / ((n : ℝ) + 1)) y :=
      ((((hasDerivAt_const y (1 : ℝ)).sub (hasDerivAt_id y)).pow (n + 1)).neg).div_const _
    convert hh using 1
    have H : (n : ℝ) + 1 ≠ 0 := by positivity
    simp [Nat.cast_add, H, mul_comm]
  have hc : Continuous (fun y : ℝ => (1 - y) ^ n) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hd y) (hc.intervalIntegrable _ _)]
  simp [neg_div]

/-- The exponential integral for the joint law of root degree and Find depth. -/
theorem integral_depth_final (n : ℕ) :
    (∫ y in (0 : ℝ)..1, Real.exp y * (1 - y) ^ n * (y + (n : ℝ))) = 1 := by
  have hd (y : ℝ) : HasDerivAt (fun z : ℝ => -(Real.exp z * (1 - z) ^ (n + 1)))
      (Real.exp y * (1 - y) ^ n * (y + (n : ℝ))) y := by
    have hh : HasDerivAt (fun z : ℝ => -(Real.exp z * (1 - z) ^ (n + 1)))
        (-(Real.exp y * (1 - y) ^ (n + 1) +
          Real.exp y * (↑(n + 1) * (1 - y) ^ (n + 1 - 1) * (0 - 1)))) y :=
      ((Real.hasDerivAt_exp y).mul
        (((hasDerivAt_const y (1 : ℝ)).sub (hasDerivAt_id y)).pow (n + 1))).neg
    convert hh using 1
    simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel, pow_succ]
    ring
  have hc : Continuous (fun y : ℝ => Real.exp y * (1 - y) ^ n * (y + (n : ℝ))) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hd y) (hc.intervalIntegrable _ _)]
  simp

/-- Natural-parameter Beta integral for the two-degree law. -/
theorem integral_degree_beta (k c : ℕ) :
    (∫ y in (0 : ℝ)..1, (1 - y) ^ k * y ^ c) =
      (k.factorial : ℝ) * c.factorial / (k + c + 1).factorial := by
  let a : ℂ := (c : ℂ) + 1
  let b : ℂ := (k : ℂ) + 1
  have ha : 0 < a.re := by simp [a]; positivity
  have hb : 0 < b.re := by simp [b]; positivity
  have hab : a + b = ((k + c + 1 : ℕ) : ℂ) + 1 := by push_cast; dsimp [a, b]; ring
  have h := Complex.Gamma_mul_Gamma_eq_betaIntegral ha hb
  rw [hab, Complex.Gamma_nat_eq_factorial, show a = (c : ℂ) + 1 from rfl,
    show b = (k : ℂ) + 1 from rfl, Complex.Gamma_nat_eq_factorial,
    Complex.Gamma_nat_eq_factorial] at h
  have hfac : ((k + c + 1).factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  have hval : Complex.betaIntegral a b = (k.factorial : ℂ) * c.factorial /
      (k + c + 1).factorial := by
    apply (eq_div_iff hfac).mpr
    rw [mul_comm _ ((k + c + 1).factorial : ℂ)]
    rw [← h]
    ring
  rw [Complex.betaIntegral] at hval
  have hf : (fun y : ℝ => (y : ℂ) ^ (a - 1) * ((1 : ℂ) - y) ^ (b - 1)) =
      (fun y : ℝ => (((1 - y) ^ k * y ^ c : ℝ) : ℂ)) := by
    funext y
    have h₁ : a - 1 = (c : ℂ) := by simp [a]
    have h₂ : b - 1 = (k : ℂ) := by simp [b]
    rw [h₁, h₂, Complex.cpow_natCast, Complex.cpow_natCast]
    push_cast
    ring
  rw [hf] at hval
  change (∫ y in (0 : ℝ)..1, (((1 - y) ^ k * y ^ c : ℝ) : ℂ)) = _ at hval
  have hh := (intervalIntegral.integral_ofReal (μ := volume)
    (a := 0) (b := 1) (f := fun y => (1 - y) ^ k * y ^ c)).symm.trans hval
  apply Complex.ofReal_injective
  push_cast
  exact hh

end MinimalFactorizationTrajectories.Proofs.Corollary12
