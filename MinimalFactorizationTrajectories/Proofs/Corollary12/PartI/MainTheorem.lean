/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import MinimalFactorizationTrajectories.Proofs.Corollary12.PartI.WeakDiscrete
public import MinimalFactorizationTrajectories.Proofs.Corollary12.PartI.ClopenApprox
public import MinimalFactorizationTrajectories.Proofs.Corollary12.PartI.LimitSupport
public import MinimalFactorizationTrajectories.Proofs.Corollary12.PartI.Theorem13Sym
public import MinimalFactorizationTrajectories.Proofs.Corollary12.PartI.StatMeasurable

/-!
# Proof of Corollary 1.2 (i)

The joint vector of signed transposition and moving counts converges via the local convergence of
`signedTree` and finite-ball continuity. Its marginals are identified using Corollary 3.2 and the
symmetry of Theorem 1.3.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal
open BGW BGW.LocallyFinite BGW.Spine
open MinimalFactorizationTrajectories
open MinimalFactorizationTrajectories.Proofs.Lemma26

namespace MinimalFactorizationTrajectories.Proofs.Corollary12.PartI

noncomputable section

/-- Theorem 2.12 implies convergence in law of the vector of local statistics. -/
lemma vector_tendsto_of_theorem2_12
    (theorem_2_12 :
      Tendsto (fun m : ℕ => (uniformLaw (m + 1)).map fun F => signedTree F (1 / (m + 1 : ℝ)))
        atTop (𝓝 (kestenShapeLaw.map pointedFindOFindInfty)))
    (k : ℕ) :
    Tendsto (fun m : ℕ =>
        ((uniformLaw (m + 1)).map fun F => signedTree F (1 / (m + 1 : ℝ))).map (statVec k))
      atTop (𝓝 ((kestenShapeLaw.map pointedFindOFindInfty).map (statVec k))) := by
  let Y := Finset.Icc (-(k : ℤ)) k → ℕ × ℕ
  have hνs : Tendsto (fun m : ℕ =>
      ((uniformLaw (m + 1)).map fun F => signedTree F (1 / (m + 1 : ℝ)) :
        ProbabilityMeasure PointedEVTree))
      atTop (𝓝 (kestenShapeLaw.map pointedFindOFindInfty)) := theorem_2_12
  apply tendsto_of_forall_singleton_discrete
  intro v
  have hbv : Tendsto (fun m : ℕ =>
      (((uniformLaw (m + 1)).map fun F => signedTree F (1 / (m + 1 : ℝ)) :
          ProbabilityMeasure PointedEVTree) : Measure PointedEVTree) ((statVec k) ⁻¹' {v}))
      atTop (𝓝 (((kestenShapeLaw.map pointedFindOFindInfty : ProbabilityMeasure PointedEVTree) :
        Measure PointedEVTree) ((statVec k) ⁻¹' {v}))) :=
    tendsto_measure_statVec_preimage_of_isClopen k (ae_all_LimitGood k) hνs
      (isClopen_discrete {v})
  have hsource : ∀ m : ℕ,
      (((((uniformLaw (m + 1)).map fun F => signedTree F (1 / (m + 1 : ℝ))).map (statVec k) :
            ProbabilityMeasure Y) : Measure Y) {v}) =
        (((uniformLaw (m + 1)).map fun F => signedTree F (1 / (m + 1 : ℝ)) :
            ProbabilityMeasure PointedEVTree) : Measure PointedEVTree) ((statVec k) ⁻¹' {v}) := by
    intro m
    exact ProbabilityMeasure.map_apply' _ (measurable_statVec k).aemeasurable
      (measurableSet_singleton v)
  have htarget : ((((kestenShapeLaw.map pointedFindOFindInfty).map (statVec k) :
        ProbabilityMeasure Y) : Measure Y) {v}) =
      (((kestenShapeLaw.map pointedFindOFindInfty : ProbabilityMeasure PointedEVTree) :
        Measure PointedEVTree) ((statVec k) ⁻¹' {v})) := by
    exact ProbabilityMeasure.map_apply' _ (measurable_statVec k).aemeasurable
      (measurableSet_singleton v)
  simpa only [hsource, htarget] using hbv

lemma signedSet_mem_of_bounds {n k : ℕ} {i : ℤ}
    (hi : i ∈ Finset.Icc (-(k : ℤ)) k) (hn : 2 * k + 4 ≤ n) :
    i ∈ signedSet n ∧ i + 1 ∈ signedSet n := by
  unfold signedSet
  simp only [Finset.mem_Icc] at hi ⊢
  have hlo : (((n - 1) / 2 : ℕ) : ℤ) ≥ (k : ℤ) + 1 := by
    have : k + 1 ≤ (n - 1) / 2 := by omega
    exact_mod_cast this
  have hhi : (k : ℤ) + 1 ≤ ((n / 2 : ℕ) : ℤ) := by
    have : k + 1 ≤ n / 2 := by omega
    exact_mod_cast this
  constructor
  · constructor <;> omega
  · constructor <;> omega

lemma eventually_statVec_eq_finite (k : ℕ) :
    ∀ᶠ m : ℕ in atTop, ∀ F : Factorization (m + 1),
      statVec k (signedTree F (1 / (m + 1 : ℝ))) =
        fun i : Finset.Icc (-(k : ℤ)) k =>
          ((signedTranspositionTimes F (i : ℤ)).card,
            (signedMovingTimes F (i : ℤ)).card) := by
  rw [Filter.eventually_atTop]
  refine ⟨2 * k + 4, fun m hm F => ?_⟩
  funext i
  have hi := signedSet_mem_of_bounds i.2 (by omega : 2 * k + 4 ≤ m + 1)
  have hn2 : 2 ≤ m + 1 := by omega
  simp only [statVec, degreeOfLabel_signedTree F hn2 (1 / (m + 1 : ℝ)) hi.1,
    distOfLabels_signedTree F hn2 (1 / (m + 1 : ℝ)) hi.1 hi.2]

/-- The finite vector of local statistics converges to the push-forward of the local limit law. -/
lemma tendsto_statVec_finite
    (theorem_2_12 :
      Tendsto (fun m : ℕ => (uniformLaw (m + 1)).map fun F => signedTree F (1 / (m + 1 : ℝ)))
        atTop (𝓝 (kestenShapeLaw.map pointedFindOFindInfty)))
    (k : ℕ) :
    Tendsto (fun m : ℕ => (uniformLaw (m + 1)).map fun F (i : Finset.Icc (-(k : ℤ)) k) =>
        ((signedTranspositionTimes F (i : ℤ)).card,
          (signedMovingTimes F (i : ℤ)).card))
      atTop (𝓝 ((kestenShapeLaw.map pointedFindOFindInfty).map (statVec k))) := by
  have h := vector_tendsto_of_theorem2_12 theorem_2_12 k
  refine h.congr' ?_
  filter_upwards [eventually_statVec_eq_finite k] with m hm
  apply ProbabilityMeasure.toMeasure_injective
  change Measure.map (statVec k)
      (Measure.map (fun F : Factorization (m + 1) => signedTree F (1 / (m + 1 : ℝ)))
        (uniformLaw (m + 1) : Measure (Factorization (m + 1)))) =
    Measure.map (fun F (i : Finset.Icc (-(k : ℤ)) k) =>
        ((signedTranspositionTimes F (i : ℤ)).card,
          (signedMovingTimes F (i : ℤ)).card))
      (uniformLaw (m + 1) : Measure (Factorization (m + 1)))
  rw [Measure.map_map (measurable_statVec k) (measurable_of_countable _)]
  congr 1
  funext F
  exact hm F

lemma sizeBiasedPoissonOne_zero :
    (((sizeBiasedPoissonOne : ProbabilityMeasure ℕ) : Measure ℕ) {0}) = 0 := by
  change (Measure.map (fun j : ℕ => j + 1) (poissonMeasure 1)) {0} = 0
  rw [Measure.map_apply (measurable_of_countable (fun j : ℕ => j + 1))
    (measurableSet_singleton 0)]
  have hempty : (fun j : ℕ => j + 1) ⁻¹' {0} = ∅ := by
    ext j
    simp
  rw [hempty, measure_empty]

lemma sizeBiasedPoissonOne_atom_toReal (j : ℕ) (hj : 1 ≤ j) :
    (((sizeBiasedPoissonOne : ProbabilityMeasure ℕ) : Measure ℕ) {j}).toReal =
      Real.exp (-1) / (Nat.factorial (j - 1) : ℝ) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  change ((Measure.map (fun j : ℕ => j + 1) (poissonMeasure 1)) {k + 1}).toReal =
    Real.exp (-1) / (Nat.factorial ((k + 1) - 1) : ℝ)
  rw [Measure.map_apply (measurable_of_countable (fun j : ℕ => j + 1))
    (measurableSet_singleton (k + 1))]
  have hpre : (fun j : ℕ => j + 1) ⁻¹' {k + 1} = {k} := by
    ext j
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Nat.add_right_cancel_iff]
  rw [hpre]
  rw [show (Nat.succ k - 1) = k by omega]
  rw [poissonMeasure_singleton]
  rw [ENNReal.toReal_ofReal (by positivity)]
  simp [Real.exp_neg]

lemma signedTranspositionTimes_card_pos {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    (F : Factorization n) (i : ℤ) : 0 < (signedTranspositionTimes F i).card := by
  classical
  let a := signedPoint n i
  by_contra hcard
  have hempty : signedTranspositionTimes F i = ∅ := Finset.card_eq_zero.mp (by omega)
  have hfix : ∀ j, 0 < j → j ≤ n - 1 → transposition F j a = a := by
    intro j hj1 hj2
    by_contra hne
    have hmem : j ∈ signedTranspositionTimes F i := by
      rw [signedTranspositionTimes, transpositionTimes, Finset.mem_filter]
      exact ⟨Finset.mem_Icc.mpr ⟨by omega, hj2⟩, by simpa [a] using hne⟩
    rw [hempty] at hmem
    exact Finset.notMem_empty _ hmem
  have hpart := partialProduct_eq_of_fixed F (t := 0) (b := n - 1) (by omega) a
    (fun j hj1 hj2 => by simpa [a] using hfix j hj1 hj2)
  have hge : partialProduct F (n - 1) = finRotate n := partialProduct_ge (by omega) F le_rfl
  have hrot : finRotate n a = a := by
    rw [← hge, hpart]
    rfl
  exact finRotate_ne_self hn a hrot

/-- The law of the signed transposition count at `i` converges to `1 + Poisson(1)`. -/
lemma tendsto_signedTranspositionTimes_card_law
    (corollary_3_2 :
      ∀ (i : ℤ) (j : ℕ) (_hj : 1 ≤ j),
        Tendsto (fun m : ℕ => ((uniformLaw (m + 1) : Measure (Factorization (m + 1)))
            {F | (signedTranspositionTimes F i).card = j}).toReal) atTop
          (𝓝 (Real.exp (-1) / (Nat.factorial (j - 1) : ℝ))))
    (i : ℤ) :
    Tendsto (fun m : ℕ => (uniformLaw (m + 1)).map fun F =>
        (signedTranspositionTimes F i).card) atTop (𝓝 sizeBiasedPoissonOne) := by
  apply tendsto_of_forall_singleton_discrete
  intro j
  by_cases hj : j = 0
  · subst hj
    have hev : ∀ᶠ m : ℕ in atTop,
        ((((uniformLaw (m + 1)).map fun F => (signedTranspositionTimes F i).card :
          ProbabilityMeasure ℕ) : Measure ℕ) {0}) = 0 := by
      filter_upwards [Filter.eventually_ge_atTop 1] with m hm
      have hpre : (fun F : Factorization (m + 1) =>
          (signedTranspositionTimes F i).card) ⁻¹' {0} = ∅ := by
        ext F
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
        have hpos := signedTranspositionTimes_card_pos (n := m + 1) (by omega) F i
        omega
      exact (ProbabilityMeasure.map_apply' (uniformLaw (m + 1)) (measurable_of_countable _).aemeasurable
        (measurableSet_singleton 0)).trans (by rw [hpre, measure_empty])
    rw [sizeBiasedPoissonOne_zero]
    exact tendsto_const_nhds.congr' (hev.mono fun m hm => hm.symm)
  · have hj1 : 1 ≤ j := by omega
    have hreal := corollary_3_2 i j hj1
    have hsource : ∀ m : ℕ,
        ((((uniformLaw (m + 1)).map fun F => (signedTranspositionTimes F i).card :
          ProbabilityMeasure ℕ) : Measure ℕ) {j}) =
        (uniformLaw (m + 1) : Measure (Factorization (m + 1)))
          {F | (signedTranspositionTimes F i).card = j} := by
      intro m
      exact (ProbabilityMeasure.map_apply' (uniformLaw (m + 1)) (measurable_of_countable _).aemeasurable
        (measurableSet_singleton j)).trans rfl
    have htarget : (((sizeBiasedPoissonOne : ProbabilityMeasure ℕ) : Measure ℕ) {j}).toReal =
        Real.exp (-1) / (Nat.factorial (j - 1) : ℝ) :=
      sizeBiasedPoissonOne_atom_toReal j hj1
    have hreal' : Tendsto (fun m =>
        ((((uniformLaw (m + 1)).map fun F => (signedTranspositionTimes F i).card :
          ProbabilityMeasure ℕ) : Measure ℕ) {j}).toReal) atTop
        (𝓝 ((((sizeBiasedPoissonOne : ProbabilityMeasure ℕ) : Measure ℕ) {j}).toReal)) := by
      simpa only [hsource, htarget] using hreal
    have hENN : Tendsto (fun m =>
        ENNReal.ofReal (((((uniformLaw (m + 1)).map fun F =>
          (signedTranspositionTimes F i).card : ProbabilityMeasure ℕ) : Measure ℕ) {j}).toReal))
        atTop (𝓝 (ENNReal.ofReal
          ((((sizeBiasedPoissonOne : ProbabilityMeasure ℕ) : Measure ℕ) {j}).toReal))) :=
      (ENNReal.continuous_ofReal.tendsto _).comp hreal'
    have hfn : (fun m => ENNReal.ofReal (((((uniformLaw (m + 1)).map fun F =>
        (signedTranspositionTimes F i).card : ProbabilityMeasure ℕ) : Measure ℕ) {j}).toReal)) =
        fun m => ((((uniformLaw (m + 1)).map fun F =>
          (signedTranspositionTimes F i).card : ProbabilityMeasure ℕ) : Measure ℕ) {j}) := by
      funext m
      exact ENNReal.ofReal_toReal (measure_ne_top _ _)
    have hlim : ENNReal.ofReal
        ((((sizeBiasedPoissonOne : ProbabilityMeasure ℕ) : Measure ℕ) {j}).toReal) =
        (((sizeBiasedPoissonOne : ProbabilityMeasure ℕ) : Measure ℕ) {j}) :=
      ENNReal.ofReal_toReal (measure_ne_top _ _)
    rwa [hfn, hlim] at hENN

/-- The law of the signed moving count at `i` converges to `1 + Poisson(1)`. -/
lemma tendsto_signedMovingTimes_card_law
    (theorem_1_3 :
      ∀ (n k : ℕ) (hn : 1 ≤ n) (_hk : 1 ≤ k),
        let pt : Fin k → Fin n := fun i => ⟨i.val % n, Nat.mod_lt _ hn⟩
        (uniformLaw n).map (fun F i => ((transpositionTimes F (pt i)).card,
            (movingTimes F (pt i)).card)) =
          (uniformLaw n).map (fun F i => ((movingTimes F ((finRotate n).symm (pt i))).card,
            (transpositionTimes F (pt i)).card)) ∧
        (uniformLaw n).map (fun F i => ((transpositionTimes F (pt i)).card,
            (movingTimes F (pt i)).card)) =
          (uniformLaw n).map (fun F i => ((movingTimes F (pt (Fin.rev i))).card,
            (transpositionTimes F (pt (Fin.rev i))).card)))
    (corollary_3_2 :
      ∀ (i : ℤ) (j : ℕ) (_hj : 1 ≤ j),
        Tendsto (fun m : ℕ => ((uniformLaw (m + 1) : Measure (Factorization (m + 1)))
            {F | (signedTranspositionTimes F i).card = j}).toReal) atTop
          (𝓝 (Real.exp (-1) / (Nat.factorial (j - 1) : ℝ))))
    (i : ℤ) :
    Tendsto (fun m : ℕ => (uniformLaw (m + 1)).map fun F =>
        (signedMovingTimes F i).card) atTop (𝓝 sizeBiasedPoissonOne) := by
  have h := tendsto_signedTranspositionTimes_card_law corollary_3_2 (i + 1)
  refine h.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with m hm
  have hsym := uniformLaw_signedMovingTimes_card_eq_next (n := m + 1)
    theorem_1_3 (by omega : 2 ≤ m + 1) i
  exact hsym.symm

lemma map_statVec_proj1_finite (m k : ℕ) (i : Finset.Icc (-(k : ℤ)) k) :
    ((((uniformLaw (m + 1)).map fun F (j : Finset.Icc (-(k : ℤ)) k) =>
        ((signedTranspositionTimes F (j : ℤ)).card,
          (signedMovingTimes F (j : ℤ)).card)) : ProbabilityMeasure
            (Finset.Icc (-(k : ℤ)) k → ℕ × ℕ)).map
      (fun v : Finset.Icc (-(k : ℤ)) k → ℕ × ℕ => (v i).1)) =
    (uniformLaw (m + 1)).map (fun F => (signedTranspositionTimes F (i : ℤ)).card) := by
  apply ProbabilityMeasure.toMeasure_injective
  change Measure.map (fun v : Finset.Icc (-(k : ℤ)) k → ℕ × ℕ => (v i).1)
      (Measure.map (fun F (j : Finset.Icc (-(k : ℤ)) k) =>
        ((signedTranspositionTimes F (j : ℤ)).card,
          (signedMovingTimes F (j : ℤ)).card))
        (uniformLaw (m + 1) : Measure (Factorization (m + 1)))) =
    Measure.map (fun F => (signedTranspositionTimes F (i : ℤ)).card)
      (uniformLaw (m + 1) : Measure (Factorization (m + 1)))
  rw [Measure.map_map (measurable_of_countable _) (measurable_of_countable _)]
  rfl

lemma map_statVec_proj2_finite (m k : ℕ) (i : Finset.Icc (-(k : ℤ)) k) :
    ((((uniformLaw (m + 1)).map fun F (j : Finset.Icc (-(k : ℤ)) k) =>
        ((signedTranspositionTimes F (j : ℤ)).card,
          (signedMovingTimes F (j : ℤ)).card)) : ProbabilityMeasure
            (Finset.Icc (-(k : ℤ)) k → ℕ × ℕ)).map
      (fun v : Finset.Icc (-(k : ℤ)) k → ℕ × ℕ => (v i).2)) =
    (uniformLaw (m + 1)).map (fun F => (signedMovingTimes F (i : ℤ)).card) := by
  apply ProbabilityMeasure.toMeasure_injective
  change Measure.map (fun v : Finset.Icc (-(k : ℤ)) k → ℕ × ℕ => (v i).2)
      (Measure.map (fun F (j : Finset.Icc (-(k : ℤ)) k) =>
        ((signedTranspositionTimes F (j : ℤ)).card,
          (signedMovingTimes F (j : ℤ)).card))
        (uniformLaw (m + 1) : Measure (Factorization (m + 1)))) =
    Measure.map (fun F => (signedMovingTimes F (i : ℤ)).card)
      (uniformLaw (m + 1) : Measure (Factorization (m + 1)))
  rw [Measure.map_map (measurable_of_countable _) (measurable_of_countable _)]
  rfl

end

end MinimalFactorizationTrajectories.Proofs.Corollary12.PartI

