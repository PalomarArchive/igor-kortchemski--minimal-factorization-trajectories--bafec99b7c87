/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import MinimalFactorizationTrajectories.Proofs.Corollary12.PoissonRecurrence

/-! # Summing the endpoint recurrence over its depth -/

@[expose] public section

open MeasureTheory Set Filter BGW.LocallyFinite BGW.Spine
open scoped ENNReal Topology Interval

namespace MinimalFactorizationTrajectories.Proofs.Corollary12

noncomputable section

def kernelIntegral (K : unitInterval → unitInterval → ℝ≥0∞)
    (F : unitInterval → ℝ≥0∞) (t : unitInterval) : ℝ≥0∞ :=
  ∫⁻ y, K t y * F y

theorem kernelIntegral_tsum (K : unitInterval → unitInterval → ℝ≥0∞)
    (F : ℕ → unitInterval → ℝ≥0∞) (hK : ∀ t, Measurable (K t))
    (hF : ∀ n, Measurable (F n)) (t : unitInterval) :
    (∑' n, kernelIntegral K (F n) t) = kernelIntegral K (fun y => ∑' n, F n y) t := by
  unfold kernelIntegral
  rw [← lintegral_tsum (μ := (volume : Measure unitInterval)) (f := fun n y => K t y * F n y)
    (fun n => ((hK t).mul (hF n)).aemeasurable)]
  simp_rw [ENNReal.tsum_mul_left]

/-- Probability of the offspring condition at the endpoint, summed over its depth. -/
def totalEndpoint (P : Measure (EdgeMarkedTree unitInterval)) (U : Set ℕ) (t : unitInterval) :=
  ∑' h, endpointMass P h U t

theorem measurable_totalEndpoint (P : Measure (EdgeMarkedTree unitInterval)) [SFinite P]
    (U : Set ℕ) : Measurable (totalEndpoint P U) :=
  Measurable.tsum fun h => measurable_endpointMass P h U

theorem totalEndpoint_le_one (P : Measure (EdgeMarkedTree unitInterval)) [IsProbabilityMeasure P]
    (U : Set ℕ) (t : unitInterval) : totalEndpoint P U t ≤ 1 := by
  let A (h : ℕ) := Prod.mk t ⁻¹' endpointEvent h U
  have hm (h : ℕ) : MeasurableSet (A h) :=
    measurable_prodMk_left (measurableSet_endpointEvent h U)
  have hd : Pairwise (fun i j => Disjoint (A i) (A j)) := by
    intro i j hij
    apply disjoint_left.mpr
    rintro x ⟨u, hu, hp, _⟩ ⟨v, hv, hq, _⟩
    exact hij (hu.symm.trans ((congrArg List.length (findPath_unique hp hq)).trans hv))
  change (∑' h, P (A h)) ≤ _
  rw [← measure_iUnion hd hm]
  exact prob_le_one

def totalNormal (U : Set ℕ) :=
  totalEndpoint (decorate (bienaymeLaw (ProbabilityTheory.poissonMeasure 1))) U

def totalSpine (U : Set ℕ) :=
  totalEndpoint (decorate poissonOneTreeLaw.toMeasure) U

theorem measurable_totalNormal (U : Set ℕ) : Measurable (totalNormal U) :=
  measurable_totalEndpoint _ U

theorem measurable_totalSpine (U : Set ℕ) : Measurable (totalSpine U) :=
  measurable_totalEndpoint _ U

theorem totalNormal_recursion (U : Set ℕ) (t : unitInterval) :
    totalNormal U t = normalEndpoint 0 U t + kernelIntegral findKernel (totalNormal U) t := by
  change (∑' h, normalEndpoint h U t) = _
  rw [tsum_eq_zero_add' ENNReal.summable]
  simp_rw [normalEndpoint_succ]
  exact congrArg (normalEndpoint 0 U t + ·) (kernelIntegral_tsum findKernel
    (fun h => normalEndpoint h U) measurable_findKernel (fun h => measurable_normalEndpoint h U) t)

theorem totalSpine_recursion (U : Set ℕ) (t : unitInterval) :
    totalSpine U t = (spineEndpoint 0 U t + kernelIntegral leaveKernel (totalNormal U) t) +
      kernelIntegral findKernel (totalSpine U) t := by
  change (∑' h, spineEndpoint h U t) = _
  rw [tsum_eq_zero_add' ENNReal.summable]
  simp_rw [spineEndpoint_succ, ENNReal.tsum_add]
  change spineEndpoint 0 U t + ((∑' h, kernelIntegral findKernel (spineEndpoint h U) t) +
    ∑' h, kernelIntegral leaveKernel (normalEndpoint h U) t) = _
  rw [kernelIntegral_tsum _ _ measurable_findKernel (fun h => measurable_spineEndpoint h U),
    kernelIntegral_tsum _ _ measurable_leaveKernel (fun h => measurable_normalEndpoint h U)]
  ac_rfl

theorem findKernel_integral (t : unitInterval) :
    (∫⁻ y, findKernel t y) = ENNReal.ofReal (1 - Real.exp ((t : ℝ) - 1)) := by
  unfold findKernel
  rw [lintegral_indicator measurableSet_Ioi, lintegral_unitInterval_Ioi_ofReal _
    (by fun_prop) (fun _ _ => (Real.exp_pos _).le)]
  congr 1
  have hd (y : ℝ) : HasDerivAt (fun z : ℝ => -Real.exp ((t : ℝ) - z))
      (Real.exp ((t : ℝ) - y)) y := by
    have hh : HasDerivAt (fun z : ℝ => -Real.exp ((t : ℝ) - z))
        (-(Real.exp ((t : ℝ) - y) * (0 - 1))) y :=
      (((hasDerivAt_const y (t : ℝ)).sub (hasDerivAt_id y)).exp).neg
    convert hh using 1
    ring
  have hc : Continuous (fun z : ℝ => Real.exp ((t : ℝ) - z)) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hd y) (hc.intervalIntegrable _ _)]
  simp [sub_eq_add_neg, add_comm]

/-- Bounded measurable solutions of the Find Volterra equation are unique. Its integral
operator has norm bounded by `1 - exp(-1)` on the unit interval. -/
theorem findKernel_fixedPoint_unique {A F G : unitInterval → ℝ≥0∞}
    (hF : Measurable F) (hG : Measurable G) {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (hFC : ∀ t, F t ≤ C) (hGC : ∀ t, G t ≤ C)
    (hFrec : ∀ t, F t = A t + kernelIntegral findKernel F t)
    (hGrec : ∀ t, G t = A t + kernelIntegral findKernel G t) : F = G := by
  let r := ENNReal.ofReal (1 - Real.exp (-1))
  have hr : r < 1 := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by linarith [Real.exp_pos (-1)])
  have hK (t : unitInterval) : (∫⁻ y, findKernel t y) ≤ r := by
    rw [findKernel_integral]
    apply ENNReal.ofReal_le_ofReal
    have hh : Real.exp (-1) ≤ Real.exp ((t : ℝ) - 1) :=
      Real.exp_le_exp.mpr (by linarith [t.2.1])
    linarith
  have oneWay (P Q : unitInterval → ℝ≥0∞) (hQ : Measurable Q)
      (hP : ∀ t, P t ≤ C)
      (hPr : ∀ t, P t = A t + kernelIntegral findKernel P t)
      (hQr : ∀ t, Q t = A t + kernelIntegral findKernel Q t) : ∀ t, P t ≤ Q t := by
    have hn (n : ℕ) : ∀ t, P t ≤ Q t + C * r ^ n := by
      induction n with
      | zero => intro t; exact (hP t).trans (by simp)
      | succ n ih =>
        intro t
        rw [hPr t, hQr t, add_assoc]
        apply add_le_add_right
        calc
          kernelIntegral findKernel P t ≤ ∫⁻ y, findKernel t y * (Q y + C * r ^ n) :=
            lintegral_mono fun y => mul_le_mul' le_rfl (ih y)
          _ = kernelIntegral findKernel Q t + (C * r ^ n) * ∫⁻ y, findKernel t y := by
            simp_rw [mul_add, mul_comm (findKernel t _) (C * r ^ n)]
            rw [lintegral_add_fun volume (fun y => findKernel t y * Q y) _
              ((measurable_findKernel t).mul hQ),
              lintegral_const_mul_fun volume _ _ (measurable_findKernel t)]
            rfl
          _ ≤ kernelIntegral findKernel Q t + C * r ^ (n + 1) := by
            rw [pow_succ, ← mul_assoc]
            exact add_le_add_right (mul_le_mul' le_rfl (hK t)) _
    intro t
    have hl := ENNReal.Tendsto.const_mul (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hr)
      (Or.inr hC)
    have hl' : Tendsto (fun n : ℕ => Q t + C * r ^ n) atTop (𝓝 (Q t)) := by
      simpa using (tendsto_const_nhds (x := Q t)).add hl
    exact ge_of_tendsto' hl' fun n => hn n t
  funext t
  exact le_antisymm (oneWay F G hG hFC hFrec hGrec t) (oneWay G F hF hGC hGrec hFrec t)

end
end MinimalFactorizationTrajectories.Proofs.Corollary12
