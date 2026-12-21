/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import MinimalFactorizationTrajectories.Proofs.Corollary12.KestenLimit
public import MinimalFactorizationTrajectories.Proofs.Corollary12.PoissonRecurrence
public import MinimalFactorizationTrajectories.Proofs.Corollary12.EndpointIntegrals
public import MinimalFactorizationTrajectories.Proofs.Corollary12.PartII.PathSign
public import MinimalFactorizationTrajectories.Proofs.Corollary12.PartII.Window
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

@[expose] public section

open BGW BGW.LocallyFinite BGW.Spine Set MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace MinimalFactorizationTrajectories.Proofs.Corollary12.PartII

noncomputable section

/-- The selected coordinate is strictly smaller than every competitor. -/
def leastMarkEvent {k : ℕ} (i : Fin (k + 1)) : Set (Fin (k + 1) → unitInterval) :=
  {z | ∀ j, j ≠ i → z i < z j}

lemma measurableSet_leastMarkEvent {k : ℕ} (i : Fin (k + 1)) :
    MeasurableSet (leastMarkEvent i) := by
  have he : leastMarkEvent i = ⋂ j, ⋂ (_ : j ≠ i), {z | z i < z j} := by
    ext z
    simp [leastMarkEvent]
  rw [he]
  exact .iInter fun j => .iInter fun _ =>
    measurableSet_lt (measurable_pi_apply i) (measurable_pi_apply j)

lemma leastMarkEvent_mass {k : ℕ} (i : Fin (k + 1))
    (hpos : ∀ᵐ z ∂(unitIidUnitMarginalLaw (k + 1)).toMeasure, ∀ j, 0 < z j) :
    (unitIidUnitMarginalLaw (k + 1)).toMeasure (leastMarkEvent i) =
      ENNReal.ofReal (1 / (k + 1 : ℝ)) := by
  have he : leastMarkEvent i =ᵐ[(unitIidUnitMarginalLaw (k + 1)).toMeasure]
      chosenMarkEvent i 0 univ := by
    filter_upwards [hpos] with z hz
    apply propext
    simp only [leastMarkEvent, chosenMarkEvent, Set.mem_ofPred_eq]
    simp only [mem_inter_iff, mem_univ, mem_Ioi, true_and, allowedSiblingMarks, mem_union, mem_Iic]
    refine ⟨fun h => ⟨hz i, fun j => Or.inr (h _ (Fin.succAbove_ne _ _))⟩, ?_⟩
    rintro ⟨_, h⟩ j hji
    obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq hji
    exact (h j').resolve_left (hz _).not_ge
  rw [measure_congr he, iid_chosenMarkEvent i 0 MeasurableSet.univ, univ_inter]
  have hz : ((0 : unitInterval) : ℝ) = 0 := rfl
  simp only [hz, zero_add]
  have hpow : (fun y : unitInterval => ENNReal.ofReal (1 - (y : ℝ)) ^ k) =
      fun y : unitInterval => ENNReal.ofReal ((1 - (y : ℝ)) ^ k) := by
    funext y
    rw [ENNReal.ofReal_pow (sub_nonneg.mpr y.2.2)]
  rw [hpow, lintegral_unitInterval_Ioi_ofReal 0 (f := fun y => (1 - y) ^ k) (by fun_prop)
    (fun y hy => pow_nonneg (sub_nonneg.mpr hy.2) _)]
  rw [hz, integral_remaining_pow]
  simp

/-- A finite collection of distinct edge addresses gives the usual minimum probability. -/
lemma iid_leastMarkEvent_on_addresses {k : ℕ} {a : Fin (k + 1) → Address}
    (ha : Function.Injective a) (i : Fin (k + 1)) :
    unitIidEdgeMarkLaw.toMeasure {ℓ | ∀ j, j ≠ i → ℓ (a i) < ℓ (a j)} =
      ENNReal.ofReal (1 / (k + 1 : ℝ)) := by
  let f (ℓ : EdgeMarks unitInterval) : Fin (k + 1) → unitInterval := fun j => ℓ (a j)
  have hm : Measurable f := measurable_pi_iff.mpr fun j => measurable_pi_apply (a j)
  have hmap : Measure.map f unitIidEdgeMarkLaw.toMeasure =
      (unitIidUnitMarginalLaw (k + 1)).toMeasure :=
    congrArg ProbabilityMeasure.toMeasure (iidEdgeMarkVectorLaw_eq ha)
  have hpos : ∀ᵐ z ∂(unitIidUnitMarginalLaw (k + 1)).toMeasure, ∀ j, 0 < z j := by
    rw [ae_all_iff]
    intro j
    rw [← hmap, ae_map_iff hm.aemeasurable
      (measurableSet_lt measurable_const (measurable_pi_apply j))]
    exact ae_positive_unitIidEdgeMarkLaw.mono fun ℓ h => h (a j)
  change unitIidEdgeMarkLaw.toMeasure (f ⁻¹' leastMarkEvent i) = _
  rw [← Measure.map_apply hm (measurableSet_leastMarkEvent i), hmap]
  exact leastMarkEvent_mass i hpos

abbrev SpineTree := Tree × (ℕ → ℕ)

def poissonSpineJoint : Measure SpineTree :=
  jointLaw (poissonMeasure 1) (by simp [offspringMean_poisson_one])
    (by simp [offspringMean_poisson_one])

/-- The first spine mark is smaller than the second spine mark and the sibling marks. -/
def badSpineMarks : Set (SpineTree × EdgeMarks unitInterval) :=
  {z | z.2 [z.1.2 0] < z.2 [z.1.2 0, z.1.2 1] ∧
    ∀ j, 1 ≤ j → j ≤ degree z.1.1 → j ≠ z.1.2 0 → z.2 [z.1.2 0] < z.2 [j]}

lemma measurable_spineMark {ι : Type*} [Countable ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (a : ι → Address) {f : SpineTree → ι} (hf : Measurable f) :
    Measurable (fun z : SpineTree × EdgeMarks unitInterval => z.2 (a (f z.1))) := by
  intro s hs
  have he : (fun z : SpineTree × EdgeMarks unitInterval => z.2 (a (f z.1))) ⁻¹' s =
      ⋃ i : ι, {z | f z.1 = i} ∩ {z | z.2 (a i) ∈ s} := by
    ext z
    simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_ofPred_eq]
    exact ⟨fun h => ⟨_, rfl, h⟩, by rintro ⟨i, hi, h⟩; rwa [hi]⟩
  rw [he]
  exact MeasurableSet.iUnion fun i => ((hf.comp measurable_fst) (measurableSet_singleton i)).inter
    (((measurable_pi_apply (a i)).comp measurable_snd) hs)

lemma measurableSet_badSpineMarks : MeasurableSet badSpineMarks := by
  have ha := measurable_spineMark (fun i => [i])
    ((measurable_pi_apply 0).comp (measurable_snd (α := Tree)))
  have hb := measurable_spineMark (fun i : ℕ × ℕ => [i.1, i.2])
      (((measurable_pi_apply 0).comp measurable_snd).prodMk
        ((measurable_pi_apply 1).comp measurable_snd))
  have he : badSpineMarks = {z | z.2 [z.1.2 0] < z.2 [z.1.2 0, z.1.2 1]} ∩
      ⋂ j, ({z | 1 ≤ j ∧ j ≤ degree z.1.1 ∧ j ≠ z.1.2 0}ᶜ ∪
        {z | z.2 [z.1.2 0] < z.2 [j]}) := by
    ext z
    simp only [badSpineMarks, mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_union, mem_compl_iff]
    refine and_congr_right' ⟨?_, ?_⟩
    · intro h j
      by_cases hj : 1 ≤ j ∧ j ≤ degree z.1.1 ∧ j ≠ z.1.2 0
      · exact Or.inr (h j hj.1 hj.2.1 hj.2.2)
      · exact Or.inl hj
    · intro h j hj₁ hj₂ hj₃
      exact (h j).resolve_left (fun hn => hn ⟨hj₁, hj₂, hj₃⟩)
  rw [he]
  refine (measurableSet_lt ha hb).inter
    (.iInter fun j => ?_)
  exact ((MeasurableSet.const _).inter
    ((measurableSet_le measurable_const (continuous_degree.measurable.comp
      (measurable_fst.comp measurable_fst))).inter
      (measurableSet_eq_fun measurable_const ((measurable_pi_apply 0).comp
        (measurable_snd.comp measurable_fst))).compl)).compl.union
    (measurableSet_lt ha ((measurable_pi_apply [j]).comp measurable_snd))

lemma badSpineMarks_section {z : SpineTree} (hr : IsInfiniteRay z.1 z.2) :
    unitIidEdgeMarkLaw.toMeasure (Prod.mk z ⁻¹' badSpineMarks) =
      ENNReal.ofReal (1 / (degree z.1 + 1 : ℝ)) := by
  let k := degree z.1
  let a : Fin (k + 1) → Address :=
    Fin.lastCases [z.2 0, z.2 1] (fun i => [i.val + 1])
  have ha : Function.Injective a := by
    intro i j h
    induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
      simp [a, Fin.ext_iff] at h ⊢
    exact h
  have hr₁ : Present z.1 [z.2 0] := hr 1
  rw [present_cons] at hr₁
  let i : Fin k := ⟨z.2 0 - 1, by dsimp [k]; omega⟩
  have hi : a i.castSucc = [z.2 0] := by
    simp only [a, Fin.lastCases_castSucc, i]
    congr 1
    omega
  have he : Prod.mk z ⁻¹' badSpineMarks =
      {ℓ | ∀ j, j ≠ i.castSucc → ℓ (a i.castSucc) < ℓ (a j)} := by
    ext ℓ
    simp only [mem_preimage, badSpineMarks, mem_ofPred_eq]
    rw [show (∀ j, j ≠ i.castSucc → ℓ (a i.castSucc) < ℓ (a j)) ↔
      (ℓ (a i.castSucc) < ℓ (a (Fin.last k))) ∧
        ∀ j : Fin k, j ≠ i → ℓ (a i.castSucc) < ℓ (a j.castSucc) by
      constructor
      · intro h
        exact ⟨h _ ((Fin.castSucc_lt_last i).ne'), fun j hj => h _ (fun h => hj (Fin.castSucc_injective _ h))⟩
      · intro h j hj
        induction j using Fin.lastCases with
        | last => exact h.1
        | cast j => exact h.2 j (fun h => hj (congrArg Fin.castSucc h))]
    simp only [hi, a, Fin.lastCases_last, Fin.lastCases_castSucc]
    refine and_congr_right' ⟨fun h j hj => h (j.val + 1) (by omega) (by dsimp [k] at j; omega)
      (fun he => hj (Fin.ext (by dsimp [i]; omega))), ?_⟩
    intro h j hj₁ hj₂ hn
    let j' : Fin k := ⟨j - 1, by dsimp [k]; omega⟩
    have hh := h j' (fun he => hn (by have he' := congrArg Fin.val he; dsimp [j', i] at he'; omega))
    simpa [j', Nat.sub_add_cancel hj₁] using hh
  rw [he, iid_leastMarkEvent_on_addresses ha]

lemma poisson_bad_sum :
    (∑' k : ℕ, (k : ℝ≥0∞) * poissonAtom k * ENNReal.ofReal (1 / (k + 1 : ℝ))) =
      ENNReal.ofReal (Real.exp (-1)) := by
  have hstep (n : ℕ) :
      poissonAtom n * ENNReal.ofReal (1 / ((n : ℝ) + 2)) + poissonAtom (n + 2) =
        poissonAtom (n + 1) := by
    simp only [poissonAtom_eq]
    rw [← ENNReal.ofReal_mul (div_nonneg (Real.exp_pos (-1)).le (Nat.cast_nonneg n.factorial))]
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    rw [Nat.factorial_succ (n + 1), Nat.factorial_succ n, Nat.cast_mul, Nat.cast_mul]
    push_cast
    field_simp
    ring
  have hsum : (∑' n : ℕ, poissonAtom n) = 1 := by
    simpa using poissonAtom_mul_tsum 1 zero_le_one
  have htail : (∑' n : ℕ, poissonAtom (n + 2)) ≠ ⊤ := by
    apply ne_top_of_le_ne_top ENNReal.one_ne_top
    calc
      _ ≤ ∑' n : ℕ, poissonAtom n := ENNReal.tsum_comp_le_tsum_of_injective (f := fun n : ℕ => n + 2)
        (fun i j h => Nat.add_right_cancel h) poissonAtom
      _ = 1 := hsum
  rw [tsum_eq_zero_add' ENNReal.summable]
  simp only [Nat.cast_zero, zero_mul, zero_add, Nat.cast_add, Nat.cast_one, poissonAtom_succ_mul]
  simp_rw [show ∀ n : ℕ, (n : ℝ) + 1 + 1 = (n : ℝ) + 2 by intro n; ring]
  have h : (∑' n : ℕ, (poissonAtom n * ENNReal.ofReal (1 / ((n : ℝ) + 2)) +
      poissonAtom (n + 2))) = (∑' n : ℕ, poissonAtom (n + 1)) := tsum_congr hstep
  rw [ENNReal.tsum_add, tsum_eq_zero_add' ENNReal.summable (f := fun n => poissonAtom (n + 1))] at h
  have he := (ENNReal.add_left_inj htail).mp h
  simpa [poissonAtom_eq] using he

lemma poissonSpineJoint_fst : poissonSpineJoint.map Prod.fst = poissonOneTreeLaw.toMeasure := rfl

instance partIIPoissonSpineJointProbability : IsProbabilityMeasure poissonSpineJoint := by
  unfold poissonSpineJoint
  infer_instance

abbrev poissonSpineMarked : Measure (SpineTree × EdgeMarks unitInterval) :=
  poissonSpineJoint.prod unitIidEdgeMarkLaw.toMeasure

/-- The probability of the bad spine event is the Poisson(1) mass at one. -/
theorem badSpineMarks_mass : poissonSpineMarked badSpineMarks =
    ENNReal.ofReal (Real.exp (-1)) := by
  let f (k : ℕ) := ENNReal.ofReal (1 / (k + 1 : ℝ))
  have hf : Measurable f := Measurable.of_discrete
  have hd : Measurable (fun z : SpineTree => degree z.1) :=
    continuous_degree.measurable.comp measurable_fst
  rw [Measure.prod_apply measurableSet_badSpineMarks]
  have hr : ∀ᵐ z ∂poissonSpineJoint, IsInfiniteRay z.1 z.2 :=
    ae_isInfiniteRay_jointLaw _ _ _
  calc
    _ = ∫⁻ z : SpineTree, f (degree z.1) ∂poissonSpineJoint :=
      lintegral_congr_ae (hr.mono fun _ hz => badSpineMarks_section hz)
    _ = ∫⁻ k, f k ∂(poissonSpineJoint.map fun z => degree z.1) :=
      (lintegral_map hf hd).symm
    _ = ∑' k : ℕ, (k : ℝ≥0∞) * poissonAtom k * f k := by
      rw [lintegral_countable']
      apply tsum_congr
      intro k
      have hk : (poissonSpineJoint.map fun z => degree z.1) {k} =
          (k : ℝ≥0∞) * poissonAtom k := by
        change (poissonSpineJoint.map (degree ∘ Prod.fst)) {k} = _
        rw [← Measure.map_map continuous_degree.measurable measurable_fst,
          poissonSpineJoint_fst, Measure.map_apply continuous_degree.measurable
            (measurableSet_singleton k)]
        exact poissonOne_rootDegree k
      rw [hk, mul_comm]
    _ = _ := poisson_bad_sum

/-- Forget the spine and retain real marks. -/
def spineMarkedToReal (z : SpineTree × EdgeMarks unitInterval) : EdgeMarkedTree ℝ :=
  realMarked (z.1.1, z.2)

lemma measurable_spineMarkedToReal : Measurable spineMarkedToReal :=
  measurable_realMarked.comp (measurable_fst.prodMap measurable_id)

lemma map_spineMarkedToReal :
    poissonSpineMarked.map spineMarkedToReal = kestenMarkedLaw.toMeasure := by
  have he := Measure.map_prod_map poissonSpineJoint unitIidEdgeMarkLaw.toMeasure
    measurable_fst measurable_id
  rw [Measure.map_id, poissonSpineJoint_fst] at he
  change Measure.map (realMarked ∘ Prod.map Prod.fst id) poissonSpineMarked =
    Measure.map realMarked (poissonOneTreeLaw.toMeasure.prod unitIidEdgeMarkLaw.toMeasure)
  rw [← Measure.map_map measurable_realMarked (measurable_fst.prodMap measurable_id), ← he]

lemma ae_spineMarked_good :
    ∀ᵐ z ∂poissonSpineMarked, IsInfiniteRay z.1.1 z.1.2 ∧ OffSpineFinite z.1.1 z.1.2 := by
  have hr : ∀ᵐ z ∂poissonSpineJoint, IsInfiniteRay z.1 z.2 :=
    ae_isInfiniteRay_jointLaw _ _ _
  have hf : ∀ᵐ z ∂poissonSpineJoint, OffSpineFinite z.1 z.2 :=
    ae_offSpineFinite_jointLaw _ _ _ (by simp [offspringMean_poisson_one])
      (by simp [poissonMeasure_singleton])
  apply ae_of_ae_map (f := Prod.fst)
    (p := fun z : SpineTree => IsInfiniteRay z.1 z.2 ∧ OffSpineFinite z.1 z.2)
    measurable_fst.aemeasurable
  rw [(measurePreserving_fst (μ := poissonSpineJoint)
    (ν := unitIidEdgeMarkLaw.toMeasure)).map_eq]
  exact hr.and hf

/-- The limiting positivity test has expectation one minus the bad spine mass. -/
theorem windowPositive_integral_eq
    (hm : AEMeasurable (fun x => limitWindow x 1) (kestenMarkedLaw : Measure _)) :
    (∫ x, windowPositiveTest (limitWindow x 1) ∂(kestenMarkedLaw : Measure _)) =
      1 - Real.exp (-1) := by
  have hg := Theorem11.ae_goodLimitTree
  have hfin := Theorem11.Sweep.ae_limitTrajectory_and_windowSet.2 1 le_rfl
  have hcad := Theorem11.Sweep.ae_limitTrajectory_and_windowSet.1
  have hgood := ae_of_ae_map measurable_spineMarkedToReal.aemeasurable
    (map_spineMarkedToReal.symm ▸ ((hg.and hfin).and hcad))
  have heq : (fun z => windowPositiveTest (limitWindow (spineMarkedToReal z) 1)) =ᵐ[poissonSpineMarked]
      badSpineMarksᶜ.indicator 1 := by
    classical
    filter_upwards [hgood, ae_spineMarked_good] with z ⟨⟨hg', hf'⟩, hc'⟩ ⟨hr, hf⟩
    rw [limitWindowPositive_apply hf' (hc' 1).1 (hc' 1).2.2.1]
    have hn := root_not_positive_iff hg' hr hf
    have hh : (∀ t : Icc (0 : ℝ) 1, 1 ≤ limitTrajectory (spineMarkedToReal z) 1 t) ↔
        z ∈ badSpineMarksᶜ := by
      simpa only [Set.mem_compl_iff, not_not, badSpineMarks, Set.mem_ofPred_eq,
        spineMarkedToReal, realMarked, Subtype.coe_lt_coe] using not_congr hn
    rw [hh]
    rfl
  have hmeas : AEStronglyMeasurable (fun x => windowPositiveTest (limitWindow x 1))
      (kestenMarkedLaw : Measure _) := by
    exact (continuous_windowPositiveTest.measurable.comp_aemeasurable hm).aestronglyMeasurable
  rw [← map_spineMarkedToReal, integral_map measurable_spineMarkedToReal.aemeasurable
    (map_spineMarkedToReal.symm ▸ hmeas), integral_congr_ae heq,
    integral_indicator_one measurableSet_badSpineMarks.compl]
  have hmass := measure_add_measure_compl (μ := poissonSpineMarked) measurableSet_badSpineMarks
  rw [measure_univ, badSpineMarks_mass] at hmass
  have hreal := congrArg ENNReal.toReal hmass
  rw [ENNReal.toReal_add ENNReal.ofReal_ne_top (measure_ne_top _ _),
    ENNReal.toReal_ofReal (Real.exp_pos _).le, ENNReal.toReal_one] at hreal
  change (poissonSpineMarked badSpineMarksᶜ).toReal = _
  linarith

end

end MinimalFactorizationTrajectories.Proofs.Corollary12.PartII
