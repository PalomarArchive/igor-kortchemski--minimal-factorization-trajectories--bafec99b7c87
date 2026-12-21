/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import MinimalFactorizationTrajectories.Proofs.Theorem11
public import MinimalFactorizationTrajectories.Proofs.Proposition22
public import BGW.Skorokhod.Continuous

@[expose] public section

open BGW.LocallyFinite BGW.Spine BGW.Skorokhod Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace MinimalFactorizationTrajectories.Proofs.Corollary12.PartII

noncomputable section

/-- A continuous test that detects positivity on integer-valued paths. -/
def pathPositiveTest (f : D 1 ℝ) : ℝ :=
  ⨅ t : Icc (0 : ℝ) 1, max 0 (min 1 (f t))

lemma pathPositiveTest_bdd (f : D 1 ℝ) :
    BddBelow (range fun t : Icc (0 : ℝ) 1 => max 0 (min 1 (f t))) :=
  ⟨0, by rintro _ ⟨t, rfl⟩; exact le_max_left _ _⟩

lemma pathPositiveTest_nonneg (f : D 1 ℝ) : 0 ≤ pathPositiveTest f := by
  let : Nonempty (Icc (0 : ℝ) 1) := ⟨⟨0, le_rfl, zero_le_one⟩⟩
  exact le_ciInf fun _ => le_max_left _ _

lemma pathPositiveTest_le_one (f : D 1 ℝ) : pathPositiveTest f ≤ 1 :=
  (ciInf_le (pathPositiveTest_bdd f) ⟨0, le_rfl, zero_le_one⟩).trans
    (max_le zero_le_one (min_le_left _ _))

lemma continuous_pathPositiveTest : Continuous pathPositiveTest := by
  apply continuous_iff_continuousAt.mpr
  intro f
  obtain ⟨σ, _, hp⟩ := (tendsto_iff_exists_timeChange (u := id) (f := f)).mp tendsto_id
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [(tendsto_order.1 hp).2 (ε / 2) (by positivity)] with g hg
  have hval (t : Icc (0 : ℝ) 1) : dist (g (σ g t)) (f t) < ε / 2 :=
    (le_ciSup (bddAbove_comp_dist zero_le_one g f (σ g)) t).trans_lt hg
  have hclip {a b d : ℝ} (hd : 0 ≤ d) (hab : a ≤ b + d) :
      max 0 (min 1 a) ≤ max 0 (min 1 b) + d := by
    apply max_le (by linarith [le_max_left 0 (min 1 b)])
    rcases le_total b 1 with hb | hb
    · rw [min_eq_right hb]
      linarith [min_le_right (1 : ℝ) a, le_max_right 0 b]
    · rw [min_eq_left hb]
      linarith [min_le_left (1 : ℝ) a, le_max_right (0 : ℝ) 1]
  let : Nonempty (Icc (0 : ℝ) 1) := ⟨⟨0, le_rfl, zero_le_one⟩⟩
  have hupper : pathPositiveTest g - ε / 2 ≤ pathPositiveTest f := by
    apply le_ciInf
    intro t
    have hh := hval t
    rw [Real.dist_eq, abs_lt] at hh
    unfold pathPositiveTest
    linarith [ciInf_le (pathPositiveTest_bdd g) (σ g t),
      hclip (d := ε / 2) (by positivity) (show g (σ g t) ≤ f t + ε / 2 by linarith)]
  have hlower : pathPositiveTest f - ε / 2 ≤ pathPositiveTest g := by
    apply le_ciInf
    intro t
    have hh := hval ((σ g).symm t)
    rw [OrderIso.apply_symm_apply, Real.dist_eq, abs_lt] at hh
    unfold pathPositiveTest
    linarith [ciInf_le (pathPositiveTest_bdd f) ((σ g).symm t),
      hclip (d := ε / 2) (by positivity) (show f ((σ g).symm t) ≤ g t + ε / 2 by linarith)]
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

lemma pathPositiveTest_apply (f : D 1 ℝ) (z : Icc (0 : ℝ) 1 → ℤ)
    (hz : ∀ t, f t = (z t : ℝ)) :
    pathPositiveTest f = (by classical exact if ∀ t, 1 ≤ z t then 1 else 0) := by
  classical
  split_ifs with h
  · apply le_antisymm (pathPositiveTest_le_one f)
    let : Nonempty (Icc (0 : ℝ) 1) := ⟨⟨0, le_rfl, zero_le_one⟩⟩
    apply le_ciInf
    intro t
    rw [hz, min_eq_left (by exact_mod_cast h t)]
    exact le_max_right _ _
  · push Not at h
    obtain ⟨t, ht⟩ := h
    apply le_antisymm _ (pathPositiveTest_nonneg f)
    refine (ciInf_le (pathPositiveTest_bdd f) t).trans ?_
    have ht' : (z t : ℝ) ≤ 0 := by exact_mod_cast (show z t ≤ 0 by omega)
    rw [hz, min_eq_right (ht'.trans zero_le_one), max_eq_left ht']

/-- The window test reads path 1 on every summand that contains it. -/
def windowPositiveTest (W : WindowSpace) : ℝ :=
  if h : 1 ∈ W.1 then pathPositiveTest (W.2 ⟨1, h⟩) else 0

lemma continuous_windowPositiveTest : Continuous windowPositiveTest := by
  apply continuous_sigma
  intro I
  by_cases h : 1 ∈ I
  · have hc : Continuous (fun a : I → D 1 ℝ => pathPositiveTest (a ⟨1, h⟩)) :=
      continuous_pathPositiveTest.comp (continuous_apply (⟨1, h⟩ : I))
    simpa only [windowPositiveTest, dite_eq_left h] using hc
  · simpa only [windowPositiveTest, dite_eq_right h] using
      (continuous_const : Continuous fun _ : I → D 1 ℝ => (0 : ℝ))

def windowPositiveBCF : BoundedContinuousFunction WindowSpace ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup windowPositiveTest continuous_windowPositiveTest 1 fun W => by
    change ‖windowPositiveTest W‖ ≤ 1
    unfold windowPositiveTest
    split_ifs
    · rw [Real.norm_eq_abs, abs_of_nonneg (pathPositiveTest_nonneg _)]
      exact pathPositiveTest_le_one _
    · simp

lemma finitePathFun_positive_iff (m : ℕ) (F : Factorization (m + 1)) :
    (∀ t : Icc (0 : ℝ) 1, (1 : ℝ) ≤ finitePathFun F 1 t) ↔
      ∀ k < m + 1, 1 ≤ trajectory F 1 k := by
  have hn : (0 : ℝ) < (m + 1 : ℕ) := by positivity
  have hlen := Proposition22.word_length (n := m + 1) (by omega) F
  constructor
  · intro h k hk
    have ht : (k : ℝ) / (m + 1 : ℕ) ∈ Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one hn).2 (by exact_mod_cast hk.le)⟩
    have hp := h ⟨_, ht⟩
    change (1 : ℝ) ≤ (trajectory F 1 (⌊((m + 1 : ℕ) : ℝ) * ((k : ℝ) / (m + 1 : ℕ))⌋).toNat : ℝ) at hp
    rw [mul_div_cancel₀ _ hn.ne', Int.floor_natCast, Int.toNat_natCast] at hp
    exact_mod_cast hp
  · intro h t
    let k := (⌊((m + 1 : ℕ) : ℝ) * (t : ℝ)⌋).toNat
    have hk : k ≤ m + 1 := by
      have hf : ⌊((m + 1 : ℕ) : ℝ) * (t : ℝ)⌋ ≤ ((m + 1 : ℕ) : ℤ) := by
        calc
          _ ≤ ⌊((m + 1 : ℕ) : ℝ)⌋ := Int.floor_mono (mul_le_of_le_one_right hn.le t.2.2)
          _ = _ := Int.floor_natCast _
      exact mod_cast Int.toNat_le_toNat hf
    change (1 : ℝ) ≤ (trajectory F 1 k : ℝ)
    by_cases hkm : k < m + 1
    · exact_mod_cast h k hkm
    · have hEq : trajectory F 1 k = trajectory F 1 m := by
        unfold trajectory partialProduct
        rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)]
      rw [hEq]
      exact_mod_cast h m (by omega)

lemma finiteWindowPositive_apply (m : ℕ) (hm : 1 ≤ m) (F : Factorization (m + 1)) :
    windowPositiveTest (finiteWindow F 1) =
      {F : Factorization (m + 1) | ∀ k < m + 1, 1 ≤ trajectory F 1 k}.indicator 1 F := by
  classical
  have hs : (1 : ℤ) ∈ signedSet (m + 1) := by
    simp [signedSet]
    omega
  have hzero : trajectory F 1 0 = 1 := by
    simpa [trajectory, partialProduct] using Theorem11.signedLabel_signedPoint hs
  have hi : (1 : ℤ) ∈ finiteWindowIndex F 1 := by
    simp only [finiteWindowIndex, Finset.mem_filter]
    refine ⟨hs, 0, Finset.mem_range.mpr (by omega), ?_⟩
    simp [hzero]
  unfold windowPositiveTest
  rw [dite_eq_left (show 1 ∈ (finiteWindow F 1).1 from hi)]
  change pathPositiveTest (finitePath F 1) = _
  have hf (t : Icc (0 : ℝ) 1) :
      finitePath F 1 t = (trajectory F 1 ⌊((m + 1 : ℕ) : ℝ) * (t : ℝ)⌋.toNat : ℝ) := by
    unfold finitePath toPath
    rw [dite_eq_left (Theorem11.isCadlag_finitePathFun m F 1)]
    rfl
  rw [pathPositiveTest_apply _ _ hf]
  have he := finitePathFun_positive_iff m F
  have hgrid : (∀ t : Icc (0 : ℝ) 1,
      1 ≤ trajectory F 1 ⌊((m + 1 : ℕ) : ℝ) * (t : ℝ)⌋.toNat) ↔
      ∀ k < m + 1, 1 ≤ trajectory F 1 k := by
    rw [← he]
    unfold finitePathFun
    exact ⟨fun h t => by exact_mod_cast h t, fun h t => by exact_mod_cast h t⟩
  rw [hgrid]
  rfl

lemma limitWindowPositive_apply {x : EdgeMarkedTree ℝ}
    (hfin : (limitWindowSet x 1).Finite)
    (hcad : IsCadlag (fun t : Icc (0 : ℝ) 1 => (limitTrajectory x 1 t : ℝ)))
    (hzero : limitTrajectory x 1 0 = 1) :
    windowPositiveTest (limitWindow x 1) =
      (by classical exact if ∀ t : Icc (0 : ℝ) 1, 1 ≤ limitTrajectory x 1 t then 1 else 0) := by
  classical
  have hi : (1 : ℤ) ∈ (limitWindow x 1).1 := by
    change 1 ∈ limitWindowIndex x 1
    unfold limitWindowIndex
    rw [dite_eq_left hfin, Set.Finite.mem_toFinset]
    exact ⟨0, ⟨le_rfl, zero_le_one⟩, by simp [hzero]⟩
  unfold windowPositiveTest
  rw [dite_eq_left hi]
  change pathPositiveTest (limitPath x 1) = _
  apply pathPositiveTest_apply
  intro t
  unfold limitPath toPath
  rw [dite_eq_left hcad]
  rfl

/-- The probability in the finite factorization converges to the window test under Kesten's law. -/
theorem tendsto_positive_to_windowIntegral
    (h₂ : Tendsto (fun m : ℕ => (uniformLaw (m + 1)).map fun F => signedTree F (1 / (m + 1 : ℝ)))
      atTop (𝓝 (kestenShapeLaw.map pointedFindOFindInfty))) :
    Tendsto (fun m : ℕ => ((uniformLaw (m + 1) : Measure (Factorization (m + 1)))
        {F | ∀ k < m + 1, 1 ≤ trajectory F 1 k}).toReal) atTop
      (𝓝 (∫ x, windowPositiveTest (limitWindow x 1) ∂(kestenMarkedLaw : Measure _))) := by
  obtain ⟨_, hm, ht⟩ := (Theorem11.theorem_1_1_of h₂).2 1 le_rfl
  have ht' := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp ht) windowPositiveBCF
  change Tendsto (fun m => ∫ w, windowPositiveTest w
    ∂((uniformLaw (m + 1)).map (fun F => finiteWindow F 1) : Measure WindowSpace)) atTop
    (𝓝 (∫ w, windowPositiveTest w ∂(kestenMarkedLaw.map (fun x => limitWindow x 1) : Measure _))) at ht'
  rw [ProbabilityMeasure.toMeasure_map kestenMarkedLaw,
    integral_map hm continuous_windowPositiveTest.measurable.aestronglyMeasurable] at ht'
  apply ht'.congr'
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with m hpos
  have hfm : AEMeasurable (fun F : Factorization (m + 1) => finiteWindow F 1)
      (uniformLaw (m + 1) : Measure _) := Measurable.of_discrete.aemeasurable
  rw [ProbabilityMeasure.toMeasure_map (uniformLaw (m + 1)),
    integral_map hfm continuous_windowPositiveTest.measurable.aestronglyMeasurable]
  simp_rw [finiteWindowPositive_apply m hpos]
  exact integral_indicator_one MeasurableSet.of_discrete

end

end MinimalFactorizationTrajectories.Proofs.Corollary12.PartII
