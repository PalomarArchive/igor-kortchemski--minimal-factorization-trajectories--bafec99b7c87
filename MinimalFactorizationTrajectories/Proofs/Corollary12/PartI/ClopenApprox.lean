/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import MinimalFactorizationTrajectories.Proofs.Corollary12.PartI.WeakDiscrete
public import MinimalFactorizationTrajectories.Proofs.Corollary12.PartI.LimitSupport
public import MinimalFactorizationTrajectories.Proofs.Corollary12.PartI.StatMeasurable
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Clopen approximation of the local statistics

The set where all finite-ball stability radii exist is a countable union of clopen sets. On each
such clopen set the vector statistic is continuous, so its fibres are clopen; weak convergence is
then obtained from convergence of clopen measures and continuity from below.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal
open BGW BGW.LocallyFinite BGW.Spine
open MinimalFactorizationTrajectories

namespace MinimalFactorizationTrajectories.Proofs.Corollary12.PartI

noncomputable section

/-- The joint vector of degree and distance statistics indexed by `i ∈ [-k, k]`. -/
def statVec (k : ℕ) (q : PointedEVTree) :
    Finset.Icc (-(k : ℤ)) k → ℕ × ℕ :=
  fun i => (degreeOfLabel q (i : ℤ), distOfLabels q (i : ℤ))

lemma measurable_statVec (k : ℕ) : Measurable (statVec k) :=
  measurable_pi_iff.mpr fun i => measurable_statAt (i : ℤ)

lemma continuousAt_statVec_of_all_LimitGood (k : ℕ) (q : PointedEVTree)
    (h : ∀ i ∈ Finset.Icc (-(k : ℤ)) k, LimitGood (i : ℤ) q) :
    ContinuousAt (statVec k) q := by
  rw [continuousAt_pi]
  intro i
  have hi := h i i.2
  exact (continuousAt_degreeOfLabel_of_exists q (i : ℤ) hi.1).prodMk
    (continuousAt_distOfLabels_of_exists q (i : ℤ) hi.2)

lemma ae_all_LimitGood (k : ℕ) :
    ∀ᵐ q ∂((kestenShapeLaw.map pointedFindOFindInfty :
      ProbabilityMeasure PointedEVTree) : Measure PointedEVTree),
      ∀ i ∈ Finset.Icc (-(k : ℤ)) k, LimitGood (i : ℤ) q := by
  rw [Filter.eventually_all_finset]
  intro i _
  exact ae_LimitGood (i : ℤ)

/-- The event that all required statistics are read inside the radius-`R` ball. -/
def GoodBall (k R : ℕ) (q : PointedEVTree) : Prop :=
  ∀ i ∈ Finset.Icc (-(k : ℤ)) k,
    (∃ r ≤ R, GoodDeg r q (i : ℤ)) ∧ (∃ r ≤ R, GoodDist r q (i : ℤ))

lemma isClopen_goodDeg (R : ℕ) (i : ℤ) :
    IsClopen {q : PointedEVTree | GoodDeg R q i} := by
  have hset : {q : PointedEVTree | GoodDeg R q i} =
      (fun q : PointedEVTree => GoodDegBool R q i) ⁻¹' {true} := by
    ext q
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff]
    exact goodDeg_iff_bool R q i
  rw [hset]
  exact (isClopen_discrete {true}).preimage (continuous_goodDegBool R i)

lemma isClopen_goodDist (R : ℕ) (i : ℤ) :
    IsClopen {q : PointedEVTree | GoodDist R q i} := by
  have hset : {q : PointedEVTree | GoodDist R q i} =
      (fun q : PointedEVTree => GoodDistBool R q i) ⁻¹' {true} := by
    ext q
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff]
    exact goodDist_iff_bool R q i
  rw [hset]
  exact (isClopen_discrete {true}).preimage (continuous_goodDistBool R i)

lemma isClopen_goodBall (k R : ℕ) : IsClopen {q : PointedEVTree | GoodBall k R q} := by
  classical
  have hset : {q : PointedEVTree | GoodBall k R q} =
      ⋂ i ∈ Finset.Icc (-(k : ℤ)) k,
        ((⋃ r ∈ Finset.range (R + 1), {q : PointedEVTree | GoodDeg r q (i : ℤ)}) ∩
          (⋃ r ∈ Finset.range (R + 1), {q : PointedEVTree | GoodDist r q (i : ℤ)})) := by
    ext q
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_iUnion, Set.mem_inter_iff,
      Finset.mem_range, Nat.lt_succ_iff, GoodBall]
    constructor <;> intro h i hi <;> simpa using h i hi
  rw [hset]
  refine isClopen_biInter_finset fun i _ => ?_
  refine IsClopen.inter ?_ ?_
  · exact isClopen_biUnion_finset fun r _ => isClopen_goodDeg r (i : ℤ)
  · exact isClopen_biUnion_finset fun r _ => isClopen_goodDist r (i : ℤ)

lemma goodBall_mono (k : ℕ) : Monotone (fun R => {q : PointedEVTree | GoodBall k R q}) := by
  intro R R' hRR' q hq i hi
  refine ⟨?_, ?_⟩
  · rcases (hq i hi).1 with ⟨r, hr, hg⟩
    exact ⟨r, hr.trans hRR', hg⟩
  · rcases (hq i hi).2 with ⟨r, hr, hg⟩
    exact ⟨r, hr.trans hRR', hg⟩

lemma mem_iUnion_goodBall (k : ℕ) (q : PointedEVTree) :
    q ∈ (⋃ R : ℕ, {q : PointedEVTree | GoodBall k R q}) ↔
      ∀ i ∈ Finset.Icc (-(k : ℤ)) k, LimitGood (i : ℤ) q := by
  classical
  constructor
  · intro hq i hi
    rcases Set.mem_iUnion.mp hq with ⟨R, hR⟩
    exact ⟨⟨(hR i hi).1.choose, (hR i hi).1.choose_spec.2⟩,
      ⟨(hR i hi).2.choose, (hR i hi).2.choose_spec.2⟩⟩
  · intro hq
    let S := Finset.Icc (-(k : ℤ)) k
    let f : S → ℕ := fun i =>
      max (Classical.choose (hq i.1 i.2).1) (Classical.choose (hq i.1 i.2).2)
    let R : ℕ := S.attach.sup f
    refine Set.mem_iUnion.mpr ⟨R, ?_⟩
    intro i hi
    let iS : S := ⟨i, hi⟩
    have hge : f iS ≤ R := Finset.le_sup (f := f) (Finset.mem_attach _ iS)
    constructor
    · refine ⟨Classical.choose (hq i hi).1, ?_, Classical.choose_spec (hq i hi).1⟩
      exact (Nat.le_max_left _ _).trans hge
    · refine ⟨Classical.choose (hq i hi).2, ?_, Classical.choose_spec (hq i hi).2⟩
      exact (Nat.le_max_right _ _).trans hge

lemma continuousOn_statVec_goodBall (k R : ℕ) :
    ContinuousOn (statVec k) {q : PointedEVTree | GoodBall k R q} := by
  intro q hq
  apply ContinuousAt.continuousWithinAt
  apply continuousAt_statVec_of_all_LimitGood k q
  intro i hi
  exact ⟨⟨(hq i hi).1.choose, (hq i hi).1.choose_spec.2⟩,
    ⟨(hq i hi).2.choose, (hq i hi).2.choose_spec.2⟩⟩

lemma isClopen_statVec_preimage_inter_goodBall (k R : ℕ)
    {U : Set (Finset.Icc (-(k : ℤ)) k → ℕ × ℕ)} (hU : IsClopen U) :
    IsClopen (((statVec k) ⁻¹' U) ∩ {q : PointedEVTree | GoodBall k R q}) := by
  let E : Set PointedEVTree := (statVec k) ⁻¹' U
  let S : Set PointedEVTree := {q | GoodBall k R q}
  have hS : IsClopen S := isClopen_goodBall k R
  have hcont : ContinuousOn (statVec k) S := continuousOn_statVec_goodBall k R
  have hSE : IsOpen (S ∩ E) :=
    hcont.isOpen_inter_preimage hS.isOpen hU.isOpen
  have hopen : IsOpen (E ∩ S) := by simpa [Set.inter_comm] using hSE
  have hSE' : IsOpen (Sᶜ ∪ (S ∩ Eᶜ)) :=
    hS.compl.isOpen.union (hcont.isOpen_inter_preimage hS.isOpen hU.compl.isOpen)
  have hcompl : (E ∩ S)ᶜ = Sᶜ ∪ (S ∩ Eᶜ) := by
    ext q
    by_cases hq : q ∈ S
    · simp [hq, E]
    · simp [hq]
  refine ⟨?_, hopen⟩
  rw [← isOpen_compl_iff, hcompl]
  exact hSE'

lemma isClopen_fiber_inter_goodBall (k R : ℕ) (v : Finset.Icc (-(k : ℤ)) k → ℕ × ℕ) :
    IsClopen (((statVec k) ⁻¹' {v}) ∩ {q : PointedEVTree | GoodBall k R q}) :=
  isClopen_statVec_preimage_inter_goodBall k R (isClopen_discrete {v})

lemma tendsto_measure_isClopen_of_tendsto {Ω ι : Type*} [MeasurableSpace Ω]
    [TopologicalSpace Ω] [BorelSpace Ω] {L : Filter ι}
    {μs : ι → ProbabilityMeasure Ω} {μ : ProbabilityMeasure Ω}
    (h : Tendsto μs L (𝓝 μ)) {E : Set Ω} (hE : IsClopen E) :
    Tendsto (fun i => (μs i : Measure Ω) E) L (𝓝 ((μ : Measure Ω) E)) := by
  have hint := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp h)
    (BoundedContinuousFunction.indicator E hE)
  have hEq : ∀ ν : ProbabilityMeasure Ω,
      ∫ x, BoundedContinuousFunction.indicator E hE x ∂(ν : Measure Ω) = (ν : Measure Ω).real E := by
    intro ν
    change ∫ x, E.indicator (fun _ => (1 : ℝ)) x ∂(ν : Measure Ω) = (ν : Measure Ω).real E
    exact integral_indicator_one hE.isOpen.measurableSet
  simp_rw [hEq] at hint
  have hreal : Tendsto (fun i => ((μs i : Measure Ω) E).toReal) L
      (𝓝 (((μ : Measure Ω) E).toReal)) := by
    simpa [Measure.real] using hint
  have hof : Tendsto (fun i => ENNReal.ofReal (((μs i : Measure Ω) E).toReal)) L
      (𝓝 (ENNReal.ofReal (((μ : Measure Ω) E).toReal))) :=
    (ENNReal.continuous_ofReal.tendsto _).comp hreal
  have hfn : (fun i => ENNReal.ofReal (((μs i : Measure Ω) E).toReal)) =
      fun i => (μs i : Measure Ω) E :=
    funext fun i => ENNReal.ofReal_toReal (measure_ne_top _ _)
  have hlim : ENNReal.ofReal (((μ : Measure Ω) E).toReal) = (μ : Measure Ω) E :=
    ENNReal.ofReal_toReal (measure_ne_top _ _)
  rw [hfn, hlim] at hof
  exact hof

lemma le_liminf_measure_statVec_preimage
    (k : ℕ) {ν : ProbabilityMeasure PointedEVTree}
    (hae : ∀ᵐ q ∂(ν : Measure PointedEVTree),
      ∀ i ∈ Finset.Icc (-(k : ℤ)) k, LimitGood (i : ℤ) q)
    {νs : ℕ → ProbabilityMeasure PointedEVTree}
    (hνs : Tendsto νs atTop (𝓝 ν))
    {U : Set (Finset.Icc (-(k : ℤ)) k → ℕ × ℕ)} (hU : IsClopen U) :
    (ν : Measure PointedEVTree) ((statVec k) ⁻¹' U) ≤
      atTop.liminf (fun m => (νs m : Measure PointedEVTree) ((statVec k) ⁻¹' U)) := by
  let E : Set PointedEVTree := (statVec k) ⁻¹' U
  let S : ℕ → Set PointedEVTree := fun R => {q | GoodBall k R q}
  have hEinter_clopen : ∀ R, IsClopen (E ∩ S R) := fun R =>
    isClopen_statVec_preimage_inter_goodBall k R hU
  have hRlim : ∀ R, Tendsto (fun m => (νs m : Measure PointedEVTree) (E ∩ S R)) atTop
      (𝓝 ((ν : Measure PointedEVTree) (E ∩ S R))) := fun R =>
    tendsto_measure_isClopen_of_tendsto hνs (hEinter_clopen R)
  have hRle : ∀ R, (ν : Measure PointedEVTree) (E ∩ S R) ≤
      atTop.liminf (fun m => (νs m : Measure PointedEVTree) E) := by
    intro R
    rw [← (hRlim R).liminf_eq]
    exact liminf_le_liminf (Eventually.of_forall fun m =>
      measure_mono (Set.inter_subset_left))
  have hcompl : (ν : Measure PointedEVTree) ((⋃ R, S R)ᶜ) = 0 := by
    have hbad : (ν : Measure PointedEVTree)
        {q | ¬ ∀ i ∈ Finset.Icc (-(k : ℤ)) k, LimitGood (i : ℤ) q} = 0 :=
      ae_iff.mp hae
    have hset : {q : PointedEVTree | ¬ ∀ i ∈ Finset.Icc (-(k : ℤ)) k, LimitGood (i : ℤ) q} =
        (⋃ R, S R)ᶜ := by
      ext q
      simp only [Set.mem_ofPred_eq, Set.mem_compl_iff]
      change (¬ ∀ i ∈ Finset.Icc (-(k : ℤ)) k, LimitGood (i : ℤ) q) ↔
        ¬ q ∈ (⋃ R : ℕ, {q : PointedEVTree | GoodBall k R q})
      rw [mem_iUnion_goodBall]
    rwa [hset] at hbad
  have hEeq : (ν : Measure PointedEVTree) E =
      (ν : Measure PointedEVTree) (⋃ R, E ∩ S R) := by
    rw [← Set.inter_iUnion]
    apply le_antisymm
    · calc (ν : Measure PointedEVTree) E
          ≤ (ν : Measure PointedEVTree) ((E ∩ ⋃ R, S R) ∪ (⋃ R, S R)ᶜ) := by
            refine measure_mono ?_
            intro q hq
            by_cases h : q ∈ ⋃ R, S R
            · exact Or.inl ⟨hq, h⟩
            · exact Or.inr h
        _ ≤ (ν : Measure PointedEVTree) (E ∩ ⋃ R, S R) +
              (ν : Measure PointedEVTree) ((⋃ R, S R)ᶜ) := measure_union_le _ _
        _ = (ν : Measure PointedEVTree) (E ∩ ⋃ R, S R) := by rw [hcompl, add_zero]
    · exact measure_mono Set.inter_subset_left
  have hmono : Monotone (fun R => E ∩ S R) := fun R R' hRR' =>
    Set.inter_subset_inter_right E (goodBall_mono k hRR')
  calc (ν : Measure PointedEVTree) E
      = (ν : Measure PointedEVTree) (⋃ R, E ∩ S R) := hEeq
    _ = ⨆ R, (ν : Measure PointedEVTree) (E ∩ S R) := hmono.measure_iUnion
    _ ≤ atTop.liminf (fun m => (νs m : Measure PointedEVTree) E) := iSup_le hRle

lemma tendsto_measure_statVec_preimage_of_isClopen
    (k : ℕ) {ν : ProbabilityMeasure PointedEVTree}
    (hae : ∀ᵐ q ∂(ν : Measure PointedEVTree),
      ∀ i ∈ Finset.Icc (-(k : ℤ)) k, LimitGood (i : ℤ) q)
    {νs : ℕ → ProbabilityMeasure PointedEVTree}
    (hνs : Tendsto νs atTop (𝓝 ν))
    {U : Set (Finset.Icc (-(k : ℤ)) k → ℕ × ℕ)} (hU : IsClopen U) :
    Tendsto (fun m => (νs m : Measure PointedEVTree) ((statVec k) ⁻¹' U)) atTop
      (𝓝 ((ν : Measure PointedEVTree) ((statVec k) ⁻¹' U))) := by
  let E : Set PointedEVTree := (statVec k) ⁻¹' U
  have hinf : (ν : Measure PointedEVTree) E ≤
      atTop.liminf (fun m => (νs m : Measure PointedEVTree) E) :=
    le_liminf_measure_statVec_preimage k hae hνs hU
  have hinf_compl : (ν : Measure PointedEVTree) Eᶜ ≤
      atTop.liminf (fun m => (νs m : Measure PointedEVTree) Eᶜ) := by
    have h := le_liminf_measure_statVec_preimage k hae hνs hU.compl
    simpa [E, Set.preimage_compl] using h
  have hsup : atTop.limsup (fun m => (νs m : Measure PointedEVTree) E) ≤
      (ν : Measure PointedEVTree) E := by
    have hEmeas : MeasurableSet E :=
      hU.isOpen.measurableSet.preimage (measurable_statVec k)
    have hEq : (fun m => (νs m : Measure PointedEVTree) E) =
        fun m => 1 - (νs m : Measure PointedEVTree) Eᶜ := by
      funext m
      exact ENNReal.eq_sub_of_add_eq (measure_ne_top (νs m : Measure PointedEVTree) Eᶜ)
        (by rw [measure_add_measure_compl hEmeas, measure_univ])
    have hνEq : (ν : Measure PointedEVTree) E =
        1 - (ν : Measure PointedEVTree) Eᶜ :=
      ENNReal.eq_sub_of_add_eq (measure_ne_top (ν : Measure PointedEVTree) Eᶜ)
        (by rw [measure_add_measure_compl hEmeas, measure_univ])
    rw [hEq, ENNReal.limsup_const_sub atTop _ ENNReal.one_ne_top, hνEq]
    exact tsub_le_tsub_left hinf_compl 1
  exact tendsto_of_le_liminf_of_limsup_le hinf hsup

