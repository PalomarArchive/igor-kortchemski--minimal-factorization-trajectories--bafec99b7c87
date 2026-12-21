/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import MinimalFactorizationTrajectories.Proofs.Corollary12.TotalEndpointLaw
public import MinimalFactorizationTrajectories.Proofs.Corollary12.DepthLaw

/-! # The joint degree law at the root and the first Find endpoint -/

@[expose] public section

open MeasureTheory Set Filter BGW.LocallyFinite BGW.Spine
open scoped ENNReal Interval

namespace MinimalFactorizationTrajectories.Proofs.Corollary12

noncomputable section

/-- Integrated monomial tail on the unit interval. -/
def monomialTail (c : ℕ) (y : ℝ) : ℝ := (1 - y ^ (c + 1)) / (c + 1 : ℝ)

def normalDegreeFormula (c : ℕ) (y : ℝ) : ℝ := y ^ c + monomialTail c y

def spineDegreeFormula (c : ℕ) (y : ℝ) : ℝ := (c : ℝ) * y ^ c + (1 - y ^ (c + 1))

theorem monomialTail_nonneg (c : ℕ) {y : ℝ} (hy : y ∈ unitInterval) :
    0 ≤ monomialTail c y := by
  unfold monomialTail
  exact div_nonneg (sub_nonneg.mpr (pow_le_one₀ hy.1 hy.2)) (by positivity)

theorem normalDegreeFormula_nonneg (c : ℕ) {y : ℝ} (hy : y ∈ unitInterval) :
    0 ≤ normalDegreeFormula c y :=
  add_nonneg (pow_nonneg hy.1 _) (monomialTail_nonneg c hy)

theorem spineDegreeFormula_nonneg (c : ℕ) {y : ℝ} (hy : y ∈ unitInterval) :
    0 ≤ spineDegreeFormula c y :=
  add_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hy.1 _))
    (sub_nonneg.mpr (pow_le_one₀ hy.1 hy.2))

theorem monomialTail_hasDerivAt (c : ℕ) (y : ℝ) :
    HasDerivAt (monomialTail c) (-y ^ c) y := by
  have hh := ((hasDerivAt_const y (1 : ℝ)).sub
    ((hasDerivAt_id y).pow (c + 1))).div_const ((c : ℝ) + 1)
  have he : (0 - ↑(c + 1) * id y ^ (c + 1 - 1) * 1) / ((c : ℝ) + 1) = -y ^ c := by
    have hc : (c : ℝ) + 1 ≠ 0 := by positivity
    simp only [id_eq, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, mul_one, zero_sub]
    field_simp
  rw [he] at hh
  exact hh

/-- Evaluation of the ordinary-degree Volterra integral. -/
theorem integral_normalDegree (c : ℕ) (t : ℝ) :
    (∫ y in t..1, Real.exp (t - y) * normalDegreeFormula c y) = monomialTail c t := by
  have hd (y : ℝ) : HasDerivAt (fun z => -(Real.exp (t - z) * monomialTail c z))
      (Real.exp (t - y) * normalDegreeFormula c y) y := by
    have hh : HasDerivAt (fun z => -(Real.exp (t - z) * monomialTail c z))
        (-(Real.exp (t - y) * (0 - 1) * monomialTail c y + Real.exp (t - y) * -y ^ c)) y :=
      ((((hasDerivAt_const y t).sub (hasDerivAt_id y)).exp).mul
        (monomialTail_hasDerivAt c y)).neg
    convert hh using 1
    unfold normalDegreeFormula
    ring
  have hc : Continuous (fun y => Real.exp (t - y) * normalDegreeFormula c y) := by
    unfold normalDegreeFormula monomialTail
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hd y) (hc.intervalIntegrable _ _)]
  simp [monomialTail]

/-- Evaluation of the distinguished-degree Volterra integral, including the term for
leaving the spine. -/
theorem integral_spineDegree (c : ℕ) (t : ℝ) :
    (∫ y in t..1, Real.exp (t - y) *
      (spineDegreeFormula c y + (t + (1 - y)) * normalDegreeFormula c y)) =
      1 - t ^ (c + 1) := by
  let W : ℝ → ℝ := fun y => (1 - y ^ (c + 1)) + (t - y) * monomialTail c y
  have hd (y : ℝ) : HasDerivAt (fun z => -(Real.exp (t - z) * W z))
      (Real.exp (t - y) *
        (spineDegreeFormula c y + (t + (1 - y)) * normalDegreeFormula c y)) y := by
    have hA : HasDerivAt (fun z : ℝ => 1 - z ^ (c + 1)) (-(c + 1 : ℝ) * y ^ c) y := by
      have hh := (hasDerivAt_const y (1 : ℝ)).sub ((hasDerivAt_id y).pow (c + 1))
      have he : 0 - ↑(c + 1) * id y ^ (c + 1 - 1) * 1 = -(c + 1 : ℝ) * y ^ c := by
        simp [Nat.cast_add]
        ring
      rw [he] at hh
      exact hh
    have hB : HasDerivAt (fun z : ℝ => (t - z) * monomialTail c z)
        ((0 - 1) * monomialTail c y + (t - y) * -y ^ c) y :=
      ((hasDerivAt_const y t).sub (hasDerivAt_id y)).mul (monomialTail_hasDerivAt c y)
    have hW : HasDerivAt W
        (-(c + 1 : ℝ) * y ^ c + ((0 - 1) * monomialTail c y + (t - y) * -y ^ c)) y :=
      hA.add hB
    have hh : HasDerivAt (fun z => -(Real.exp (t - z) * W z))
        (-(Real.exp (t - y) * (0 - 1) * W y +
          Real.exp (t - y) * (-(c + 1 : ℝ) * y ^ c +
            ((0 - 1) * monomialTail c y + (t - y) * -y ^ c)))) y :=
      ((((hasDerivAt_const y t).sub (hasDerivAt_id y)).exp).mul hW).neg
    convert hh using 1
    unfold normalDegreeFormula spineDegreeFormula W
    ring
  have hc : Continuous (fun y => Real.exp (t - y) *
      (spineDegreeFormula c y + (t + (1 - y)) * normalDegreeFormula c y)) := by
    unfold spineDegreeFormula normalDegreeFormula monomialTail
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hd y) (hc.intervalIntegrable _ _)]
  simp [W, monomialTail, sub_eq_add_neg, add_comm]

/-- Candidate for the probability of terminal degree `c+1` from an ordinary vertex. -/
def normalDegreeCandidate (c : ℕ) (y : unitInterval) : ℝ≥0∞ :=
  poissonAtom c * ENNReal.ofReal (normalDegreeFormula c y)

/-- Candidate for the probability of terminal degree `c+1` from a distinguished vertex. -/
def spineDegreeCandidate (c : ℕ) (y : unitInterval) : ℝ≥0∞ :=
  poissonAtom c * ENNReal.ofReal (spineDegreeFormula c y)

theorem measurable_normalDegreeCandidate (c : ℕ) : Measurable (normalDegreeCandidate c) := by
  unfold normalDegreeCandidate normalDegreeFormula monomialTail
  fun_prop

theorem measurable_spineDegreeCandidate (c : ℕ) : Measurable (spineDegreeCandidate c) := by
  unfold spineDegreeCandidate spineDegreeFormula
  fun_prop

theorem normalDegreeCandidate_le (c : ℕ) (t : unitInterval) :
    normalDegreeCandidate c t ≤ (2 : ℝ≥0∞) := by
  unfold normalDegreeCandidate
  have h : normalDegreeFormula c t ≤ 2 := by
    have hp : (t : ℝ) ^ c ≤ 1 := pow_le_one₀ t.2.1 t.2.2
    have hq : monomialTail c t ≤ 1 := by
      unfold monomialTail
      apply (div_le_iff₀ (by positivity : 0 < (c : ℝ) + 1)).mpr
      linarith [pow_nonneg t.2.1 (c + 1), Nat.cast_nonneg (α := ℝ) c]
    unfold normalDegreeFormula
    linarith
  calc
    _ ≤ 1 * ENNReal.ofReal (2 : ℝ) :=
      mul_le_mul' prob_le_one (ENNReal.ofReal_le_ofReal h)
    _ = _ := by norm_num

theorem spineDegreeCandidate_le (c : ℕ) (t : unitInterval) :
    spineDegreeCandidate c t ≤ (c : ℝ≥0∞) + 2 := by
  unfold spineDegreeCandidate
  have hin : spineDegreeFormula c t ≤ (c : ℝ) + 2 := by
    have hp := mul_le_mul_of_nonneg_left (pow_le_one₀ t.2.1 t.2.2 (n := c))
      (Nat.cast_nonneg (α := ℝ) c)
    unfold spineDegreeFormula
    linarith [pow_nonneg t.2.1 (c + 1)]
  have he : ENNReal.ofReal ((c : ℝ) + 2) = (c : ℝ≥0∞) + 2 := by
    rw [ENNReal.ofReal_add (Nat.cast_nonneg c) (by norm_num), ENNReal.ofReal_natCast]
    norm_num
  rw [← he]
  exact (mul_le_mul' prob_le_one (ENNReal.ofReal_le_ofReal hin)).trans_eq (one_mul _)

/-- The base mass is the probability of stopping with the prescribed offspring count. -/
theorem normalEndpoint_zero_singleton (c : ℕ) (t : unitInterval) :
    normalEndpoint 0 {c} t = poissonAtom c * ENNReal.ofReal ((t : ℝ) ^ c) := by
  rw [normalEndpoint_zero]
  simp [← ENNReal.ofReal_pow t.2.1]

theorem spineEndpoint_zero_singleton (c : ℕ) (t : unitInterval) :
    spineEndpoint 0 {c} t = poissonAtom c * ENNReal.ofReal ((c : ℝ) * (t : ℝ) ^ c) := by
  rw [spineEndpoint_zero]
  simp only [mem_singleton_iff, tsum_ite_eq, ENNReal.ofReal_mul (Nat.cast_nonneg c),
    ENNReal.ofReal_natCast, ENNReal.ofReal_pow t.2.1]
  ac_rfl

theorem normalDegreeCandidate_rec (c : ℕ) (t : unitInterval) :
    normalDegreeCandidate c t = normalEndpoint 0 {c} t +
      kernelIntegral findKernel (normalDegreeCandidate c) t := by
  have hi : kernelIntegral findKernel (normalDegreeCandidate c) t =
      poissonAtom c * ENNReal.ofReal (monomialTail c t) := by
    unfold kernelIntegral normalDegreeCandidate
    simp_rw [mul_left_comm (findKernel t _) (poissonAtom c)]
    rw [lintegral_const_mul_fun volume _
      (fun y => findKernel t y * ENNReal.ofReal (normalDegreeFormula c y))
      ((measurable_findKernel t).mul (ENNReal.measurable_ofReal.comp
        (show Measurable (fun y : unitInterval => normalDegreeFormula c y) by
          unfold normalDegreeFormula monomialTail; fun_prop)))]
    congr 1
    have he : (∫⁻ y : unitInterval, findKernel t y * ENNReal.ofReal (normalDegreeFormula c y)) =
        ∫⁻ y : unitInterval in Ioi t,
          ENNReal.ofReal (Real.exp ((t : ℝ) - y) * normalDegreeFormula c y) := by
      rw [← lintegral_indicator measurableSet_Ioi]
      apply lintegral_congr
      intro y
      by_cases hy : y ∈ Ioi t
      · rw [findKernel, indicator_of_mem hy, indicator_of_mem hy,
          ← ENNReal.ofReal_mul (Real.exp_nonneg _)]
      · simp [findKernel, hy]
    rw [he, lintegral_unitInterval_Ioi_ofReal t
      (f := fun y => Real.exp ((t : ℝ) - y) * normalDegreeFormula c y)
      (by unfold normalDegreeFormula monomialTail; fun_prop)
      (fun y hy => mul_nonneg (Real.exp_nonneg _) (normalDegreeFormula_nonneg c
        ⟨t.2.1.trans hy.1, hy.2⟩)), integral_normalDegree]
  rw [hi, normalEndpoint_zero_singleton, ← mul_add, ← ENNReal.ofReal_add
    (pow_nonneg t.2.1 _) (monomialTail_nonneg c t.2)]
  rfl

theorem spineDegreeCandidate_rec (c : ℕ) (t : unitInterval) :
    spineDegreeCandidate c t =
      (spineEndpoint 0 {c} t + kernelIntegral leaveKernel (normalDegreeCandidate c) t) +
        kernelIntegral findKernel (spineDegreeCandidate c) t := by
  have hi : kernelIntegral leaveKernel (normalDegreeCandidate c) t +
      kernelIntegral findKernel (spineDegreeCandidate c) t =
      poissonAtom c * ENNReal.ofReal (1 - (t : ℝ) ^ (c + 1)) := by
    unfold kernelIntegral normalDegreeCandidate spineDegreeCandidate
    simp_rw [mul_left_comm (leaveKernel t _) (poissonAtom c),
      mul_left_comm (findKernel t _) (poissonAtom c)]
    have hn : Measurable (fun y : unitInterval =>
        leaveKernel t y * ENNReal.ofReal (normalDegreeFormula c y)) :=
      (measurable_leaveKernel t).mul (ENNReal.measurable_ofReal.comp
        (show Measurable (fun y : unitInterval => normalDegreeFormula c y) by
          unfold normalDegreeFormula monomialTail; fun_prop))
    have hs : Measurable (fun y : unitInterval =>
        findKernel t y * ENNReal.ofReal (spineDegreeFormula c y)) :=
      (measurable_findKernel t).mul (ENNReal.measurable_ofReal.comp
        (show Measurable (fun y : unitInterval => spineDegreeFormula c y) by
          unfold spineDegreeFormula; fun_prop))
    rw [lintegral_const_mul_fun volume _ _ hn, lintegral_const_mul_fun volume _ _ hs, ← mul_add,
      ← lintegral_add_fun volume _ _ hn]
    congr 1
    have he : (∫⁻ y : unitInterval, leaveKernel t y *
          ENNReal.ofReal (normalDegreeFormula c y) + findKernel t y *
          ENNReal.ofReal (spineDegreeFormula c y)) =
        ∫⁻ y : unitInterval in Ioi t, ENNReal.ofReal (Real.exp ((t : ℝ) - y) *
          (spineDegreeFormula c y + ((t : ℝ) + (1 - y)) * normalDegreeFormula c y)) := by
      rw [← lintegral_indicator measurableSet_Ioi]
      apply lintegral_congr
      intro y
      by_cases hy : y ∈ Ioi t
      · rw [leaveKernel, findKernel, indicator_of_mem hy, indicator_of_mem hy]
        have hsen : 0 ≤ (t : ℝ) + (1 - y) := by linarith [t.2.1, y.2.2]
        have hE := Real.exp_nonneg ((t : ℝ) - y)
        rw [← ENNReal.ofReal_mul hsen, ← ENNReal.ofReal_mul (mul_nonneg hsen hE),
          ← ENNReal.ofReal_mul hE, ← ENNReal.ofReal_add
            (mul_nonneg (mul_nonneg hsen hE) (normalDegreeFormula_nonneg c y.2))
            (mul_nonneg hE (spineDegreeFormula_nonneg c y.2))]
        congr 1
        ring
      · simp [leaveKernel, findKernel, hy]
    rw [he, lintegral_unitInterval_Ioi_ofReal t (f := fun y => Real.exp ((t : ℝ) - y) *
        (spineDegreeFormula c y + ((t : ℝ) + (1 - y)) * normalDegreeFormula c y))
      (by unfold spineDegreeFormula normalDegreeFormula monomialTail; fun_prop),
      integral_spineDegree]
    intro y hy
    have hmem : y ∈ unitInterval := ⟨t.2.1.trans hy.1, hy.2⟩
    exact mul_nonneg (Real.exp_nonneg _)
      (add_nonneg (spineDegreeFormula_nonneg c hmem)
        (mul_nonneg (by linarith [t.2.1, hy.2]) (normalDegreeFormula_nonneg c hmem)))
  rw [add_assoc, hi, spineEndpoint_zero_singleton, ← mul_add, ← ENNReal.ofReal_add
    (mul_nonneg (Nat.cast_nonneg c) (pow_nonneg t.2.1 _))
    (sub_nonneg.mpr (pow_le_one₀ t.2.1 t.2.2))]
  rfl

theorem totalNormal_singleton (c : ℕ) : totalNormal {c} = normalDegreeCandidate c :=
  findKernel_fixedPoint_unique (measurable_totalNormal _) (measurable_normalDegreeCandidate c)
    (C := 2) (by simp) (fun t => (totalEndpoint_le_one _ _ t).trans (by norm_num))
    (normalDegreeCandidate_le c) (totalNormal_recursion _) (normalDegreeCandidate_rec c)

theorem totalSpine_singleton (c : ℕ) : totalSpine {c} = spineDegreeCandidate c := by
  refine findKernel_fixedPoint_unique
    (A := fun t => spineEndpoint 0 {c} t + kernelIntegral leaveKernel (normalDegreeCandidate c) t)
    (measurable_totalSpine _) (measurable_spineDegreeCandidate c)
    (C := (c : ℝ≥0∞) + 2) (by simp) ?_ (spineDegreeCandidate_le c) ?_ (spineDegreeCandidate_rec c)
  · intro t
    exact (totalEndpoint_le_one _ _ t).trans (by
      have hh : (2 : ℝ≥0∞) ≤ (c : ℝ≥0∞) + 2 := le_add_self
      exact (by norm_num : (1 : ℝ≥0∞) ≤ 2).trans hh)
  · intro t
    rw [totalSpine_recursion, totalNormal_singleton]

/-- Summing over depths of the first Find endpoint gives the probability of the two
prescribed degrees. -/
theorem kestenStatisticsLaw_degree_sum (k c : ℕ) :
    kestenStatisticsLaw.toMeasure {s | s.1 = k + 1 ∧ s.2.2 = c + 1} =
      ∑' h : ℕ, spineEndpointRoot (k + 1) (h + 1) {c} 0 := by
  let S (h : ℕ) : Set TwoVertexStatistics :=
    {s | s.1 = k + 1 ∧ s.2.1 = h + 1 ∧ s.2.2 - 1 ∈ ({c} : Set ℕ)}
  have he : {s : TwoVertexStatistics | s.1 = k + 1 ∧ s.2.2 = c + 1} =ᵐ[kestenStatisticsLaw.toMeasure]
      ⋃ h, S h := by
    filter_upwards [ae_kestenStatisticsLaw_pos] with s hs
    apply propext
    rw [Set.mem_iUnion]
    refine ⟨fun ⟨hk, hj⟩ => ⟨s.2.1 - 1, hk, by omega, ?_⟩, ?_⟩
    · exact Set.mem_singleton_iff.mpr (by omega)
    · rintro ⟨h, hk, _, hj⟩
      have hh := Set.mem_singleton_iff.mp hj
      exact ⟨hk, by omega⟩
  have hd : Pairwise (fun i j => Disjoint (S i) (S j)) := by
    intro i j hij
    exact disjoint_left.mpr fun s hi hj => hij (Nat.succ.inj (hi.2.1.symm.trans hj.2.1))
  rw [measure_congr he, measure_iUnion hd (fun _ => MeasurableSet.of_discrete)]
  exact tsum_congr fun h => kestenStatisticsLaw_endpointMass (k + 1) (h + 1) {c}

theorem tsum_spineEndpointRoot_singleton (k c : ℕ) :
    (∑' h : ℕ, spineEndpointRoot (k + 1) (h + 1) {c} 0) =
      poissonAtom k * (∫⁻ y, arrivingDensity k 0 y *
        (spineDegreeCandidate c y + (k : ℝ≥0∞) * normalDegreeCandidate c y)) := by
  simp_rw [spineEndpointRoot_succ, ENNReal.tsum_mul_left]
  congr 1
  rw [← lintegral_tsum (μ := (volume : Measure unitInterval))
    (f := fun h y => arrivingDensity k 0 y *
      (spineEndpoint h {c} y + (k : ℝ≥0∞) * normalEndpoint h {c} y))
    (fun h => ((measurable_arrivingDensity k 0).mul ((measurable_spineEndpoint h {c}).add
      (measurable_const.mul (measurable_normalEndpoint h {c})))).aemeasurable)]
  simp_rw [ENNReal.tsum_mul_left, ENNReal.tsum_add, ENNReal.tsum_mul_left]
  change (∫⁻ y, arrivingDensity k 0 y *
    (totalSpine {c} y + (k : ℝ≥0∞) * totalNormal {c} y)) = _
  rw [totalSpine_singleton, totalNormal_singleton]

def degreeIntegrand (k c : ℕ) (y : ℝ) : ℝ :=
  (1 - y) ^ k * (spineDegreeFormula c y + (k : ℝ) * normalDegreeFormula c y)

theorem degreeIntegrand_nonneg (k c : ℕ) {y : ℝ} (hy : y ∈ unitInterval) :
    0 ≤ degreeIntegrand k c y :=
  mul_nonneg (pow_nonneg (sub_nonneg.mpr hy.2) _) (add_nonneg
    (spineDegreeFormula_nonneg c hy) (mul_nonneg (Nat.cast_nonneg _) (normalDegreeFormula_nonneg c hy)))

theorem lintegral_degree_final (k c : ℕ) :
    (∫⁻ y, arrivingDensity k 0 y *
        (spineDegreeCandidate c y + (k : ℝ≥0∞) * normalDegreeCandidate c y)) =
      poissonAtom c * ENNReal.ofReal (∫ y in (0 : ℝ)..1, degreeIntegrand k c y) := by
  have he : (∫⁻ y : unitInterval, arrivingDensity k 0 y *
        (spineDegreeCandidate c y + (k : ℝ≥0∞) * normalDegreeCandidate c y)) =
      ∫⁻ y : unitInterval, poissonAtom c *
        (Ioi (0 : unitInterval)).indicator (fun z => ENNReal.ofReal (degreeIntegrand k c z)) y := by
    apply lintegral_congr
    intro y
    by_cases hy : y ∈ Ioi (0 : unitInterval)
    · rw [indicator_of_mem hy, spineDegreeCandidate, normalDegreeCandidate, arrivingDensity,
        indicator_of_mem hy, mul_left_comm (k : ℝ≥0∞) (poissonAtom c), ← mul_add, mul_left_comm]
      rw [← ENNReal.ofReal_natCast k, ← ENNReal.ofReal_mul (Nat.cast_nonneg k),
        ← ENNReal.ofReal_add (spineDegreeFormula_nonneg c y.2)
          (mul_nonneg (Nat.cast_nonneg _) (normalDegreeFormula_nonneg c y.2))]
      simp only [show ((0 : unitInterval) : ℝ) = 0 from rfl, zero_add]
      rw [← ENNReal.ofReal_pow (sub_nonneg.mpr y.2.2),
        ← ENNReal.ofReal_mul (pow_nonneg (sub_nonneg.mpr y.2.2) _)]
      rfl
    · simp [arrivingDensity, hy]
  have hc : Continuous (degreeIntegrand k c) := by
    unfold degreeIntegrand spineDegreeFormula normalDegreeFormula monomialTail
    fun_prop
  rw [he, lintegral_const_mul_fun volume _ _
    ((ENNReal.measurable_ofReal.comp (hc.measurable.comp measurable_subtype_coe)).indicator
      measurableSet_Ioi), lintegral_indicator measurableSet_Ioi,
    lintegral_unitInterval_Ioi_ofReal (0 : unitInterval) hc
      (fun _ hy => degreeIntegrand_nonneg k c hy)]
  rfl

theorem integral_degree_eq_beta (k c : ℕ) :
    (∫ y in (0 : ℝ)..1, degreeIntegrand k c y) =
      ((k : ℝ) + c) * ((k.factorial : ℝ) * c.factorial / (k + c + 1).factorial) +
      (1 + (k : ℝ) / (c + 1 : ℝ)) *
        (1 / (k + 1 : ℝ) - (k.factorial : ℝ) * (c + 1).factorial / (k + (c + 1) + 1).factorial) := by
  have hf : degreeIntegrand k c =
      fun y : ℝ => ((k : ℝ) + c) * ((1 - y) ^ k * y ^ c) +
        (1 + (k : ℝ) / (c + 1 : ℝ)) * ((1 - y) ^ k - (1 - y) ^ k * y ^ (c + 1)) := by
    funext y
    unfold degreeIntegrand spineDegreeFormula normalDegreeFormula monomialTail
    ring
  have h₁ : Continuous (fun y : ℝ => ((k : ℝ) + c) * ((1 - y) ^ k * y ^ c)) := by fun_prop
  have h₂ : Continuous (fun y : ℝ => (1 + (k : ℝ) / (c + 1 : ℝ)) *
        ((1 - y) ^ k - (1 - y) ^ k * y ^ (c + 1))) := by fun_prop
  have h₃ : Continuous (fun y : ℝ => (1 - y) ^ k) := by fun_prop
  have h₄ : Continuous (fun y : ℝ => (1 - y) ^ k * y ^ (c + 1)) := by fun_prop
  rw [hf, intervalIntegral.integral_add (h₁.intervalIntegrable _ _) (h₂.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub (h₃.intervalIntegrable _ _) (h₄.intervalIntegrable _ _),
    integral_degree_beta, integral_degree_beta, integral_remaining_pow]
  simp

/-- The probability in Corollary 1.2 (iv), in positive degree indices. -/
theorem kestenStatisticsLaw_root_degree_succ (k c : ℕ) :
    (kestenStatisticsLaw.toMeasure {s | s.1 = k + 1 ∧ s.2.2 = c + 1}).toReal =
      Real.exp (-2) *
        (((k + c : ℕ) : ℝ) / ((k + c + 1).factorial : ℝ) +
          ((k + c + 1 : ℕ) : ℝ) / (((k + 1).factorial : ℝ) * ((c + 1).factorial : ℝ)) -
          ((k + c + 1 : ℕ) : ℝ) / ((k + c + 2).factorial : ℝ)) := by
  rw [kestenStatisticsLaw_degree_sum, tsum_spineEndpointRoot_singleton, lintegral_degree_final]
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, poissonAtom_eq, poissonAtom_eq,
    ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal]
  · rw [integral_degree_eq_beta, show (-2 : ℝ) = -1 + -1 by norm_num, Real.exp_add]
    have hcc : ((c + 1).factorial : ℝ) = ((c : ℝ) + 1) * (c.factorial : ℝ) := by
      rw [Nat.factorial_succ]
      push_cast
      rfl
    have hkk : ((k + 1).factorial : ℝ) = ((k : ℝ) + 1) * (k.factorial : ℝ) := by
      rw [Nat.factorial_succ]
      push_cast
      rfl
    have hd : ((k + c + 2).factorial : ℝ) =
        ((k : ℝ) + c + 2) * ((k + c + 1).factorial : ℝ) := by
      rw [show k + c + 2 = (k + c + 1) + 1 by omega, Nat.factorial_succ, Nat.cast_mul]
      push_cast
      ring
    rw [show k + (c + 1) + 1 = k + c + 2 by omega, hcc, hkk, hd]
    push_cast
    have h₁ : (k.factorial : ℝ) ≠ 0 := by positivity
    have h₂ : (c.factorial : ℝ) ≠ 0 := by positivity
    have h₃ : ((k + c + 1).factorial : ℝ) ≠ 0 := by positivity
    have h₄ : (k : ℝ) + 1 ≠ 0 := by positivity
    have h₅ : (c : ℝ) + 1 ≠ 0 := by positivity
    have h₆ : (k : ℝ) + c + 2 ≠ 0 := by positivity
    field_simp
    ring
  · rw [intervalIntegral.integral_of_le zero_le_one]
    exact setIntegral_nonneg measurableSet_Ioc fun y hy =>
      degreeIntegrand_nonneg k c ⟨hy.1.le, hy.2⟩

end
end MinimalFactorizationTrajectories.Proofs.Corollary12
