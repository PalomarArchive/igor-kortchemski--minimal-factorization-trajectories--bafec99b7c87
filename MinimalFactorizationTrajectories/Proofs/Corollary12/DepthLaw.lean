/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import MinimalFactorizationTrajectories.Proofs.Corollary12.PoissonRecurrence

/-! # The Poisson depth law of the first Find endpoint -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set BGW.LocallyFinite BGW.Spine
open scoped ENNReal Interval

namespace MinimalFactorizationTrajectories.Proofs.Corollary12

noncomputable section

/-- At threshold `t`, the ordinary Poisson walk makes `h` further steps with this mass. -/
def depthMass (h : ℕ) (t : ℝ) : ℝ :=
  Real.exp (t - 1) * (1 - t) ^ h / h.factorial

theorem depthMass_nonneg (h : ℕ) {t : ℝ} (ht : t ≤ 1) : 0 ≤ depthMass h t := by
  unfold depthMass
  positivity

theorem cast_mul_ofReal {a b : ℝ} (ha : 0 ≤ a) :
    ENNReal.ofReal a * ENNReal.ofReal b = ENNReal.ofReal (a * b) :=
  (ENNReal.ofReal_mul ha).symm

theorem lintegral_depth_step (t : unitInterval) (h : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    (∫⁻ y : unitInterval in Ioi t,
      ENNReal.ofReal (Real.exp ((t : ℝ) - 1) * (1 - y) ^ h / h.factorial * a)) =
      ENNReal.ofReal (depthMass (h + 1) t * a) := by
  rw [lintegral_unitInterval_Ioi_ofReal t
    (f := fun y => Real.exp ((t : ℝ) - 1) * (1 - y) ^ h / h.factorial * a) (by fun_prop)
    (fun y hy => by have := hy.2; positivity)]
  congr 1
  simp_rw [div_eq_mul_inv, mul_assoc]
  have he : (fun y : ℝ => Real.exp ((t : ℝ) - 1) *
      ((1 - y) ^ h * ((h.factorial : ℝ)⁻¹ * a))) =
      fun y => (Real.exp ((t : ℝ) - 1) * ((h.factorial : ℝ)⁻¹ * a)) * (1 - y) ^ h := by
    funext y
    ac_rfl
  rw [he, intervalIntegral.integral_const_mul, integral_remaining_pow, depthMass, Nat.factorial_succ]
  push_cast
  have hh : (h.factorial : ℝ) ≠ 0 := by positivity
  have hh' : (h : ℝ) + 1 ≠ 0 := by positivity
  field_simp

theorem lintegral_depth_normal (t : unitInterval) (h : ℕ) :
    (∫⁻ y : unitInterval, findKernel t y * ENNReal.ofReal (depthMass h y)) =
      ENNReal.ofReal (depthMass (h + 1) t) := by
  rw [← mul_one (depthMass (h + 1) t), ← lintegral_depth_step t h zero_le_one,
    ← lintegral_indicator measurableSet_Ioi]
  apply lintegral_congr
  intro y
  by_cases hy : y ∈ Ioi t
  · rw [findKernel, indicator_of_mem hy, indicator_of_mem hy, cast_mul_ofReal (Real.exp_pos _).le]
    congr 1
    unfold depthMass
    rw [mul_one, mul_div_assoc, ← mul_assoc, ← Real.exp_add]
    ring_nf
  · simp [findKernel, hy]

theorem lintegral_depth_spine (t : unitInterval) (h : ℕ) :
    (∫⁻ y : unitInterval, findKernel t y * ENNReal.ofReal ((y + (h : ℝ)) * depthMass h y)) +
      (∫⁻ y : unitInterval, leaveKernel t y * ENNReal.ofReal (depthMass h y)) =
      ENNReal.ofReal (((t : ℝ) + (h + 1 : ℝ)) * depthMass (h + 1) t) := by
  rw [mul_comm _ (depthMass (h + 1) t), ← lintegral_depth_step t h
    (by have := t.2.1; positivity), ← lintegral_indicator measurableSet_Ioi]
  rw [← lintegral_add_fun volume
    (fun y : unitInterval => findKernel t y * ENNReal.ofReal ((y + (h : ℝ)) * depthMass h y))
    (fun y : unitInterval => leaveKernel t y * ENNReal.ofReal (depthMass h y))
    ((measurable_findKernel t).mul
    (ENNReal.measurable_ofReal.comp (show Measurable (fun y : unitInterval =>
      (y + (h : ℝ)) * depthMass h y) by unfold depthMass; fun_prop)))]
  apply lintegral_congr
  intro y
  by_cases hy : y ∈ Ioi t
  · have hs : 0 ≤ (t : ℝ) + (1 - (y : ℝ)) := by have := t.2.1; have := y.2.2; linarith
    have hpos : 0 ≤ (y + (h : ℝ)) * depthMass h y :=
      mul_nonneg (by have := y.2.1; positivity) (depthMass_nonneg _ y.2.2)
    rw [leaveKernel, findKernel, indicator_of_mem hy, indicator_of_mem hy,
      cast_mul_ofReal hs, cast_mul_ofReal (mul_nonneg hs (Real.exp_pos _).le),
      cast_mul_ofReal (Real.exp_pos _).le, ← ENNReal.ofReal_add
        (mul_nonneg (Real.exp_pos _).le hpos)
        (mul_nonneg (mul_nonneg hs (Real.exp_pos _).le) (depthMass_nonneg _ y.2.2))]
    congr 1
    have hexp : Real.exp ((t : ℝ) - y) * Real.exp ((y : ℝ) - 1) = Real.exp ((t : ℝ) - 1) := by
      rw [← Real.exp_add]
      congr 1
      ring
    calc
      _ = Real.exp ((t : ℝ) - y) * Real.exp ((y : ℝ) - 1) *
          ((1 - y) ^ h / h.factorial) * ((t : ℝ) + (h + 1 : ℝ)) := by
        unfold depthMass
        ring
      _ = _ := by rw [hexp]; ring
  · simp [leaveKernel, findKernel, hy]

/-- Depth distributions from an ordinary or a distinguished vertex, for any incoming mark. -/
theorem normal_spine_depth (h : ℕ) :
    (∀ t : unitInterval, normalEndpoint h univ t = ENNReal.ofReal (depthMass h t)) ∧
    (∀ t : unitInterval, spineEndpoint h univ t =
      ENNReal.ofReal (((t : ℝ) + h) * depthMass h t)) := by
  induction h with
  | zero =>
    constructor
    · intro t
      simp only [normalEndpoint_zero, mem_univ, ite_true]
      rw [poissonAtom_mul_tsum _ t.2.1]
      simp [depthMass]
    · intro t
      simp only [spineEndpoint_zero, mem_univ, ite_true]
      rw [poissonAtom_mul_size_tsum _ t.2.1, cast_mul_ofReal t.2.1]
      simp [depthMass]
  | succ h ih =>
    constructor
    · intro t
      simp_rw [normalEndpoint_succ, ih.1]
      exact lintegral_depth_normal t h
    · intro t
      simp_rw [spineEndpoint_succ, ih.1, ih.2]
      simpa only [Nat.cast_succ, add_assoc] using lintegral_depth_spine t h

/-- Joint probability of positive root degree and positive depth, in their predecessor
indices. -/
theorem spineEndpointRoot_depth (k h : ℕ) :
    spineEndpointRoot (k + 1) (h + 1) univ 0 = poissonAtom k * poissonAtom h := by
  rw [spineEndpointRoot_succ, poissonAtom_eq h]
  congr 1
  have he : (∫⁻ y : unitInterval,
      arrivingDensity k 0 y * (spineEndpoint h univ y + (k : ℝ≥0∞) * normalEndpoint h univ y)) =
    ∫⁻ y : unitInterval in Ioi (0 : unitInterval),
      ENNReal.ofReal (Real.exp (y : ℝ) * (1 - y) ^ (k + h) * (y + ((k + h : ℕ) : ℝ)) *
        (Real.exp (-1) / h.factorial)) := by
    rw [← lintegral_indicator measurableSet_Ioi]
    apply lintegral_congr
    intro y
    by_cases hy : y ∈ Ioi (0 : unitInterval)
    · have hbn := depthMass_nonneg h y.2.2
      have hypos := y.2.1
      have hys := y.2.2
      have hp : 0 ≤ ((y : ℝ) + h) * depthMass h y := by positivity
      have hk : 0 ≤ (k : ℝ) * depthMass h y := by positivity
      rw [arrivingDensity, indicator_of_mem hy, indicator_of_mem hy,
        (normal_spine_depth h).1, (normal_spine_depth h).2, ← ENNReal.ofReal_natCast k,
        cast_mul_ofReal (Nat.cast_nonneg k), ← ENNReal.ofReal_add hp hk]
      simp only [show ((0 : unitInterval) : ℝ) = 0 from rfl, zero_add]
      rw [← ENNReal.ofReal_pow (sub_nonneg.mpr hys), cast_mul_ofReal (by positivity)]
      congr 1
      have hexp := Real.exp_add (y : ℝ) (-1)
      unfold depthMass
      rw [show (y : ℝ) - 1 = y + (-1) by ring, hexp, pow_add, Nat.cast_add]
      ring
    · simp [arrivingDensity, hy]
  rw [he, lintegral_unitInterval_Ioi_ofReal (0 : unitInterval)
    (f := fun y => Real.exp y * (1 - y) ^ (k + h) * (y + ((k + h : ℕ) : ℝ)) *
      (Real.exp (-1) / h.factorial)) (by fun_prop)
    (fun y hy => by have := hy.1; have := hy.2; simp only [show ((0 : unitInterval) : ℝ) = 0 from rfl] at *; positivity)]
  simp only [show ((0 : unitInterval) : ℝ) = 0 from rfl]
  rw [intervalIntegral.integral_mul_const, integral_depth_final, one_mul]

theorem sizeBiasedPoissonOne_singleton_succ (k : ℕ) :
    sizeBiasedPoissonOne.toMeasure {k + 1} = poissonAtom k := by
  change (Measure.map (fun j : ℕ => j + 1) (poissonMeasure 1)) _ = _
  rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton _)]
  exact congrArg (poissonMeasure 1) (by ext x; simp)

theorem sizeBiasedPoissonOne_singleton_zero :
    sizeBiasedPoissonOne.toMeasure {0} = 0 := by
  change (Measure.map (fun j : ℕ => j + 1) (poissonMeasure 1)) _ = _
  rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton _)]
  have he : (fun j : ℕ => j + 1) ⁻¹' ({0} : Set ℕ) = ∅ := by
    ext x
    simp
  rw [he, measure_empty]

/-- The two marginals of Corollary 1.2 (iii) are independent size-biased Poisson(1) laws. -/
theorem kestenStatisticsLaw_root_depth :
    (kestenStatisticsLaw.map fun s => (s.1, s.2.1)) =
      sizeBiasedPoissonOne.prod sizeBiasedPoissonOne := by
  apply Subtype.ext
  change Measure.map (fun s : TwoVertexStatistics => (s.1, s.2.1)) kestenStatisticsLaw.toMeasure =
    sizeBiasedPoissonOne.toMeasure.prod sizeBiasedPoissonOne.toMeasure
  apply Measure.ext_of_singleton
  rintro ⟨i, h⟩
  have he : ({(i, h)} : Set (ℕ × ℕ)) = {i} ×ˢ {h} := by ext p; simp
  rw [he, Measure.prod_prod, Measure.map_apply Measurable.of_discrete
      ((measurableSet_singleton i).prod (measurableSet_singleton h))]
  have hh : (fun s : TwoVertexStatistics => (s.1, s.2.1)) ⁻¹' ({i} ×ˢ {h}) =
      {s | s.1 = i ∧ s.2.1 = h ∧ s.2.2 - 1 ∈ (univ : Set ℕ)} := by ext s; simp
  cases h with
  | zero =>
    rw [sizeBiasedPoissonOne_singleton_zero, mul_zero]
    apply measure_mono_null (t := {s : TwoVertexStatistics | ¬ (0 < s.2.1 ∧ 0 < s.2.2)}) _
      (ae_iff.mp ae_kestenStatisticsLaw_pos)
    rintro s ⟨_, hs⟩
    exact fun hp => (not_lt_of_ge (Nat.le_of_eq (Set.mem_singleton_iff.mp hs))) hp.1
  | succ h =>
    rw [hh, kestenStatisticsLaw_endpointMass, sizeBiasedPoissonOne_singleton_succ]
    change spineEndpointRoot i (h + 1) univ 0 = _
    cases i with
    | zero => rw [spineEndpointRoot_zeroDegree, sizeBiasedPoissonOne_singleton_zero, zero_mul]
    | succ k => rw [spineEndpointRoot_depth, sizeBiasedPoissonOne_singleton_succ]

end
end MinimalFactorizationTrajectories.Proofs.Corollary12
