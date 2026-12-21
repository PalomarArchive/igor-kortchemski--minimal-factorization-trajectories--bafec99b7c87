/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import MinimalFactorizationTrajectories.Proofs.Corollary12.KestenLimit
public import MinimalFactorizationTrajectories.Proofs.Corollary12.EndpointIntegrals

/-! # The Poisson kernels for the increasing Find chain -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set BGW.LocallyFinite BGW.Spine
open scoped ENNReal

namespace MinimalFactorizationTrajectories.Proofs.Corollary12

noncomputable section

theorem lintegral_add_fun {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (f g : X → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ y, f y + g y ∂μ) = (∫⁻ y, f y ∂μ) + (∫⁻ y, g y ∂μ) :=
  lintegral_add_left hf g

theorem lintegral_const_mul_fun {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (c : ℝ≥0∞) (f : X → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ y, c * f y ∂μ) = c * ∫⁻ y, f y ∂μ :=
  lintegral_const_mul c hf

/-- Poisson(1) mass at an offspring count. -/
def poissonAtom (k : ℕ) : ℝ≥0∞ := poissonMeasure 1 {k}

theorem poissonAtom_eq (k : ℕ) :
    poissonAtom k = ENNReal.ofReal (Real.exp (-1) / k.factorial) := by
  simp [poissonAtom, poissonMeasure_singleton]

theorem poissonAtom_succ_mul (k : ℕ) : (k + 1 : ℝ≥0∞) * poissonAtom (k + 1) = poissonAtom k := by
  have hc : ENNReal.ofReal ((k : ℝ) + 1) = (k : ℝ≥0∞) + 1 := by
    simpa only [Nat.cast_add, Nat.cast_one] using ENNReal.ofReal_natCast (k + 1)
  rw [poissonAtom_eq, poissonAtom_eq, ← hc, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  field_simp

theorem poissonAtom_mul_tsum (s : ℝ) (hs : 0 ≤ s) :
    (∑' k : ℕ, poissonAtom k * ENNReal.ofReal s ^ k) = ENNReal.ofReal (Real.exp (s - 1)) := by
  have he : Real.exp s = ∑' k : ℕ, s ^ k / (k.factorial : ℝ) := by
    rw [Real.exp_eq_exp_ℝ]
    exact (NormedSpace.expSeries_div_hasSum_exp s).tsum_eq.symm
  have hh : Summable (fun k : ℕ => Real.exp (-1) * (s ^ k / (k.factorial : ℝ))) :=
    (Real.summable_pow_div_factorial s).mul_left _
  rw [show s - 1 = -1 + s by ring, Real.exp_add, he, ← tsum_mul_left,
    ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hh]
  apply tsum_congr
  intro k
  rw [poissonAtom_eq, ← ENNReal.ofReal_pow hs, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

theorem poissonAtom_mul_size_tsum (s : ℝ) (hs : 0 ≤ s) :
    (∑' k : ℕ, (k : ℝ≥0∞) * poissonAtom k * ENNReal.ofReal s ^ k) =
      ENNReal.ofReal s * ENNReal.ofReal (Real.exp (s - 1)) := by
  rw [tsum_eq_zero_add' ENNReal.summable]
  simp only [Nat.cast_zero, zero_mul, zero_add]
  simp_rw [Nat.cast_succ, poissonAtom_succ_mul, pow_succ, ← mul_assoc, ENNReal.tsum_mul_right,
    poissonAtom_mul_tsum s hs, mul_comm]

/-- Selection kernel for a normal subtree and for following the distinguished child. -/
def findKernel (t y : unitInterval) : ℝ≥0∞ :=
  (Ioi t).indicator (fun z => ENNReal.ofReal (Real.exp ((t : ℝ) - z))) y

/-- Selection kernel for leaving the spine. -/
def leaveKernel (t y : unitInterval) : ℝ≥0∞ :=
  ENNReal.ofReal ((t : ℝ) + (1 - (y : ℝ))) * findKernel t y

theorem measurable_findKernel (t : unitInterval) : Measurable (findKernel t) :=
  (ENNReal.measurable_ofReal.comp
    (measurable_const.sub measurable_subtype_coe).exp).indicator measurableSet_Ioi

theorem measurable_leaveKernel (t : unitInterval) : Measurable (leaveKernel t) :=
  (ENNReal.measurable_ofReal.comp
    (measurable_const.add (measurable_const.sub measurable_subtype_coe))).mul
      (measurable_findKernel t)

theorem tsum_poisson_arrivingDensity (t y : unitInterval) :
    (∑' k : ℕ, poissonAtom k * arrivingDensity k t y) = findKernel t y := by
  by_cases hy : y ∈ Ioi t
  · simp only [arrivingDensity, findKernel, indicator_of_mem hy]
    rw [poissonAtom_mul_tsum _ (by have := t.2.1; have := y.2.2; linarith)]
    congr 2
    ring
  · simp [arrivingDensity, findKernel, hy]

theorem tsum_poisson_arrivingDensity_size (t y : unitInterval) :
    (∑' k : ℕ, (k : ℝ≥0∞) * poissonAtom k * arrivingDensity k t y) = leaveKernel t y := by
  by_cases hy : y ∈ Ioi t
  · simp only [arrivingDensity, leaveKernel, findKernel, indicator_of_mem hy]
    rw [poissonAtom_mul_size_tsum _ (by have := t.2.1; have := y.2.2; linarith)]
    congr 3
    ring
  · simp [arrivingDensity, leaveKernel, findKernel, hy]

/-- Endpoint mass for an ordinary Poisson(1) subtree. -/
def normalEndpoint (h : ℕ) (U : Set ℕ) :=
  endpointMass (decorate (bienaymeLaw (poissonMeasure 1))) h U

/-- Endpoint mass for a Poisson(1) Kesten subtree. -/
def spineEndpoint (h : ℕ) (U : Set ℕ) :=
  endpointMass (decorate poissonOneTreeLaw.toMeasure) h U

/-- Endpoint mass with the root degree also specified. -/
def spineEndpointRoot (k h : ℕ) (U : Set ℕ) :=
  endpointMass (decorate (poissonOneTreeLaw.toMeasure.restrict (rootDegreeEvent k))) h U

theorem measurable_normalEndpoint (h : ℕ) (U : Set ℕ) : Measurable (normalEndpoint h U) :=
  measurable_endpointMass _ h U

theorem measurable_spineEndpoint (h : ℕ) (U : Set ℕ) : Measurable (spineEndpoint h U) :=
  measurable_endpointMass _ h U

theorem endpointMass_root_sum (μ : Measure Tree) (h : ℕ) (U : Set ℕ) (t : unitInterval) :
    endpointMass (decorate μ) h U t =
      ∑' k, endpointMass (decorate (μ.restrict (rootDegreeEvent k))) h U t := by
  conv_lhs => rw [← sum_restrict_rootDegree μ, decorate_sum, endpointMass_sum]

theorem bienayme_rootDegree (μ : Measure ℕ) [IsProbabilityMeasure μ] (k : ℕ) :
    bienaymeLaw μ (rootDegreeEvent k) = μ {k} := by
  have he : childrenEvent k (fun _ => univ) = rootDegreeEvent k := by
    ext x
    simp [childrenEvent, rootDegreeEvent]
  rw [← he, bienaymeLaw_childrenEvent μ k _ (fun _ => MeasurableSet.univ)]
  simp

theorem poissonOne_rootDegree (k : ℕ) :
    poissonOneTreeLaw.toMeasure (rootDegreeEvent k) = (k : ℝ≥0∞) * poissonAtom k := by
  change poissonOneTreeLaw.toMeasure (degree ⁻¹' {k}) = _
  rw [← Measure.map_apply continuous_degree.measurable (measurableSet_singleton k)]
  change (treeLaw (poissonMeasure 1) _ _).map degree {k} = _
  rw [treeLaw_map_degree, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton k)]
  simp [offspringMean_poisson_one, poissonAtom]

open scoped Classical in
theorem normalEndpoint_zero (U : Set ℕ) (t : unitInterval) :
    normalEndpoint 0 U t = ∑' k : ℕ,
      if k ∈ U then poissonAtom k * ENNReal.ofReal (t : ℝ) ^ k else 0 := by
  rw [normalEndpoint, endpointMass_root_sum]
  apply tsum_congr
  intro k
  have ha := endpointMass_zero_of_degree
    ((bienaymeLaw (poissonMeasure 1)).restrict (rootDegreeEvent k))
    (ae_restrict_mem (μ := bienaymeLaw (poissonMeasure 1)) (measurableSet_rootDegreeEvent k)) U t
  change endpointMass _ 0 U t = _ at ha
  rw [ha, Measure.restrict_apply_univ, bienayme_rootDegree]
  rfl

open scoped Classical in
theorem spineEndpoint_zero (U : Set ℕ) (t : unitInterval) :
    spineEndpoint 0 U t = ∑' k : ℕ,
      if k ∈ U then ((k : ℝ≥0∞) * poissonAtom k) * ENNReal.ofReal (t : ℝ) ^ k else 0 := by
  rw [spineEndpoint, endpointMass_root_sum]
  apply tsum_congr
  intro k
  have ha := endpointMass_zero_of_degree
    (poissonOneTreeLaw.toMeasure.restrict (rootDegreeEvent k))
    (ae_restrict_mem (μ := poissonOneTreeLaw.toMeasure) (measurableSet_rootDegreeEvent k)) U t
  rw [ha, Measure.restrict_apply_univ, poissonOne_rootDegree]

/-- The selected root step, with its degree prescribed, followed by the two possible
subtree laws. -/
theorem spineEndpointRoot_succ (k h : ℕ) (U : Set ℕ) (t : unitInterval) :
    spineEndpointRoot (k + 1) (h + 1) U t =
      poissonAtom k *
        (∫⁻ y, arrivingDensity k t y *
          (spineEndpoint h U y + (k : ℝ≥0∞) * normalEndpoint h U y)) := by
  have hm0 : offspringMean (poissonMeasure 1) ≠ 0 := by simp [offspringMean_poisson_one]
  have hmfin : offspringMean (poissonMeasure 1) ≠ ⊤ := by simp [offspringMean_poisson_one]
  let μ := poissonMeasure 1
  have he : poissonOneTreeLaw.toMeasure = treeLaw μ hm0 hmfin := rfl
  change endpointMass (decorate (poissonOneTreeLaw.toMeasure.restrict _)) _ _ _ = _
  rw [he, treeLaw_restrict_rootDegree, decorate_sum, endpointMass_sum, tsum_fintype]
  have hbranch (j : Fin (k + 1)) :
      endpointMass (decorate (((jointLaw μ hm0 hmfin).restrict (rootSpineEvent j)).map Prod.fst))
        (h + 1) U t =
      poissonAtom (k + 1) * (∫⁻ y, arrivingDensity k t y * spineEndpoint h U y) +
      (k : ℝ≥0∞) * poissonAtom (k + 1) * (∫⁻ y, arrivingDensity k t y * normalEndpoint h U y) := by
    have hh := endpointMass_kesten_spine_succ μ hm0 hmfin k h U t j
    have hm : offspringMean μ = 1 := offspringMean_poisson_one
    rw [hm, div_one, ← he] at hh
    exact hh
  simp only [hbranch]
  change ∑ _ : Fin (k + 1), ((poissonAtom (k + 1) *
      (∫⁻ y, arrivingDensity k t y * spineEndpoint h U y)) +
      (k : ℝ≥0∞) * poissonAtom (k + 1) * (∫⁻ y, arrivingDensity k t y * normalEndpoint h U y)) = _
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_succ]
  simp_rw [mul_add, mul_left_comm (arrivingDensity k t _) (k : ℝ≥0∞)]
  rw [lintegral_add_fun volume (fun y => arrivingDensity k t y * spineEndpoint h U y) _
    ((measurable_arrivingDensity k t).mul (measurable_spineEndpoint h U)),
    lintegral_const_mul_fun volume _ (fun y => arrivingDensity k t y * normalEndpoint h U y)
      ((measurable_arrivingDensity k t).mul (measurable_normalEndpoint h U))]
  rw [mul_add, ← mul_assoc, poissonAtom_succ_mul]
  congr 1
  calc
    _ = ((k + 1 : ℝ≥0∞) * poissonAtom (k + 1)) *
        ((k : ℝ≥0∞) * (∫⁻ y, arrivingDensity k t y * normalEndpoint h U y)) := by ac_rfl
    _ = _ := by rw [poissonAtom_succ_mul]

theorem spineEndpointRoot_zeroDegree (h : ℕ) (U : Set ℕ) (t : unitInterval) :
    spineEndpointRoot 0 h U t = 0 := by
  have hz : poissonOneTreeLaw.toMeasure (rootDegreeEvent 0) = 0 := by simp [poissonOne_rootDegree]
  rw [spineEndpointRoot, Measure.restrict_eq_zero.mpr hz]
  simp [decorate, endpointMass, Measure.zero_prod]

theorem tsum_weighted_lintegral (c : ℕ → ℝ≥0∞) (F : unitInterval → ℝ≥0∞)
    (hF : Measurable F) (t : unitInterval) :
    (∑' k, c k * ∫⁻ y, arrivingDensity k t y * F y) =
      ∫⁻ y, (∑' k, c k * arrivingDensity k t y) * F y := by
  have he (k : ℕ) : c k * (∫⁻ y, arrivingDensity k t y * F y) =
      ∫⁻ y, (c k * arrivingDensity k t y) * F y := by
    simp only [mul_assoc]
    exact (lintegral_const_mul_fun volume (c k) (fun y => arrivingDensity k t y * F y)
      ((measurable_arrivingDensity k t).mul hF)).symm
  simp_rw [he]
  rw [← lintegral_tsum (μ := (volume : Measure unitInterval))
    (f := fun k y => c k * arrivingDensity k t y * F y)
    (fun k : ℕ => ((measurable_const.mul (measurable_arrivingDensity k t)).mul
      hF).aemeasurable)]
  simp_rw [ENNReal.tsum_mul_right]

theorem normalEndpoint_succ (h : ℕ) (U : Set ℕ) (t : unitInterval) :
    normalEndpoint (h + 1) U t = ∫⁻ y, findKernel t y * normalEndpoint h U y := by
  conv_lhs => rw [normalEndpoint, endpointMass_root_sum, tsum_eq_zero_add' ENNReal.summable]
  have hz := endpointMass_succ_of_degree_zero
    ((bienaymeLaw (poissonMeasure 1)).restrict (rootDegreeEvent 0))
    (ae_restrict_mem (μ := bienaymeLaw (poissonMeasure 1)) (measurableSet_rootDegreeEvent 0)) h U t
  rw [hz, zero_add]
  have hh (k : ℕ) :
      endpointMass (decorate ((bienaymeLaw (poissonMeasure 1)).restrict (rootDegreeEvent (k + 1))))
        (h + 1) U t =
        poissonAtom k * ∫⁻ y, arrivingDensity k t y * normalEndpoint h U y := by
    have hh := endpointMass_bienayme_root_succ (poissonMeasure 1) k h U t
    change _ = (k + 1 : ℝ≥0∞) * poissonAtom (k + 1) * _ at hh
    rw [poissonAtom_succ_mul] at hh
    exact hh
  simp_rw [hh]
  rw [tsum_weighted_lintegral _ _ (measurable_normalEndpoint h U)]
  simp_rw [tsum_poisson_arrivingDensity]

theorem spineEndpoint_succ (h : ℕ) (U : Set ℕ) (t : unitInterval) :
    spineEndpoint (h + 1) U t = (∫⁻ y, findKernel t y * spineEndpoint h U y) +
      (∫⁻ y, leaveKernel t y * normalEndpoint h U y) := by
  conv_lhs => rw [spineEndpoint, endpointMass_root_sum, tsum_eq_zero_add' ENNReal.summable]
  change spineEndpointRoot 0 (h + 1) U t + (∑' k, spineEndpointRoot (k + 1) (h + 1) U t) = _
  rw [spineEndpointRoot_zeroDegree, zero_add]
  have hh (k : ℕ) : spineEndpointRoot (k + 1) (h + 1) U t =
      poissonAtom k * (∫⁻ y, arrivingDensity k t y * spineEndpoint h U y) +
        ((k : ℝ≥0∞) * poissonAtom k) * (∫⁻ y, arrivingDensity k t y * normalEndpoint h U y) := by
    rw [spineEndpointRoot_succ]
    simp_rw [mul_add, mul_left_comm (arrivingDensity k t _) (k : ℝ≥0∞)]
    rw [lintegral_add_fun volume (fun y => arrivingDensity k t y * spineEndpoint h U y) _
      ((measurable_arrivingDensity k t).mul (measurable_spineEndpoint h U)),
      lintegral_const_mul_fun volume _ (fun y => arrivingDensity k t y * normalEndpoint h U y)
        ((measurable_arrivingDensity k t).mul (measurable_normalEndpoint h U)),
      mul_add]
    ac_rfl
  simp_rw [hh, ENNReal.tsum_add]
  rw [tsum_weighted_lintegral _ _ (measurable_spineEndpoint h U),
    tsum_weighted_lintegral _ _ (measurable_normalEndpoint h U)]
  simp_rw [tsum_poisson_arrivingDensity, tsum_poisson_arrivingDensity_size]

end
end MinimalFactorizationTrajectories.Proofs.Corollary12
