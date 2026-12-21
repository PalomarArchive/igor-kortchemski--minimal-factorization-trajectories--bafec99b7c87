/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import MinimalFactorizationTrajectories.Trajectories
public import MinimalFactorizationTrajectories.Laws
public import MinimalFactorizationTrajectories.Duality
public import BGW.Spine.ShapeExplorationLimit
public import MinimalFactorizationTrajectories.Proofs.Corollary12.Combinatorics
public import MinimalFactorizationTrajectories.Proofs.Corollary12.DegreeLaw

/-!
# Proof of Corollary 1.2 (iii)–(iv)

Theorem 2.12 gives convergence of the statistics read from signed trees. The limiting
root degree, Find endpoint depth, and Find endpoint degree are evaluated by the Poisson
branching and mark-selection recurrences.
-/

@[expose] public section

namespace MinimalFactorizationTrajectories.Proofs.Corollary12

open Filter MeasureTheory BGW BGW.Spine
open scoped Topology

/-- Under Theorem 2.12 the two root trajectory statistics converge jointly to the root degree
and depth of the first Find endpoint. -/
theorem tendsto_rootDegree_findDepth_of_theorem_2_12
    (theorem_2_12 :
      Tendsto (fun m : ℕ => (uniformLaw (m + 1)).map fun F => signedTree F (1 / (m + 1 : ℝ)))
        atTop (𝓝 (kestenShapeLaw.map pointedFindOFindInfty))) :
    Tendsto (fun m : ℕ => (uniformLaw (m + 1)).map fun F =>
        ((signedTranspositionTimes F 1).card, (signedMovingTimes F 1).card)) atTop
      (𝓝 (kestenStatisticsLaw.map fun s => (s.1, s.2.1))) := by
  let f : TwoVertexStatistics → ℕ × ℕ := fun s => (s.1, s.2.1)
  have hc : Continuous f := continuous_of_discreteTopology
  have h := (ProbabilityMeasure.continuous_map hc).continuousAt.tendsto.comp
    (tendsto_statistics_of_theorem_2_12 theorem_2_12)
  apply (tendsto_congr fun m => ?_).2 h
  apply Subtype.ext
  let g : Factorization (m + 1) → TwoVertexStatistics := fun F =>
    ((signedTranspositionTimes F 1).card, (signedMovingTimes F 1).card,
      (signedTranspositionTimes F 2).card)
  have hg : Measurable g := Measurable.of_discrete
  exact (Measure.map_map hc.measurable hg).symm

/-- Under Theorem 2.12 the probabilities for two prescribed degrees converge to the
corresponding first Find endpoint probabilities. -/
theorem tendsto_rootDegree_findDegree_of_theorem_2_12
    (theorem_2_12 :
      Tendsto (fun m : ℕ => (uniformLaw (m + 1)).map fun F => signedTree F (1 / (m + 1 : ℝ)))
        atTop (𝓝 (kestenShapeLaw.map pointedFindOFindInfty)))
    (i j : ℕ) :
    Tendsto (fun m : ℕ => ((uniformLaw (m + 1) : Measure (Factorization (m + 1)))
        {F | (signedTranspositionTimes F 1).card = i ∧
          (signedTranspositionTimes F 2).card = j}).toReal) atTop
      (𝓝 ((kestenStatisticsLaw : Measure TwoVertexStatistics)
        {s | s.1 = i ∧ s.2.2 = j}).toReal) := by
  let S : Set TwoVertexStatistics := {s | s.1 = i ∧ s.2.2 = j}
  have hS : IsClopen S := ⟨isClosed_discrete _, isOpen_discrete _⟩
  have h := tendsto_measure_clopen (tendsto_statistics_of_theorem_2_12 theorem_2_12) hS
  apply (tendsto_congr fun m => ?_).2 h
  rw [ProbabilityMeasure.map_apply' _ Measurable.of_discrete.aemeasurable hS.2.measurableSet]
  rfl


/-- Corollary 1.2 (iii), conditional on Theorem 2.12. -/
theorem corollary_1_2_iii_of
    (theorem_2_12 :
      Tendsto (fun m : ℕ => (uniformLaw (m + 1)).map fun F => signedTree F (1 / (m + 1 : ℝ)))
        atTop (𝓝 (kestenShapeLaw.map pointedFindOFindInfty))) :
    Tendsto (fun m : ℕ => (uniformLaw (m + 1)).map fun F =>
        ((signedTranspositionTimes F 1).card, (signedMovingTimes F 1).card)) atTop
      (𝓝 (sizeBiasedPoissonOne.prod sizeBiasedPoissonOne)) := by
  rw [← kestenStatisticsLaw_root_depth]
  exact tendsto_rootDegree_findDepth_of_theorem_2_12 theorem_2_12

/-- Corollary 1.2 (iv), conditional on Theorem 2.12. -/
theorem corollary_1_2_iv_of
    (theorem_2_12 :
      Tendsto (fun m : ℕ => (uniformLaw (m + 1)).map fun F => signedTree F (1 / (m + 1 : ℝ)))
        atTop (𝓝 (kestenShapeLaw.map pointedFindOFindInfty)))
    (i j : ℕ) (_hi : 1 ≤ i) (_hj : 1 ≤ j) :
    Tendsto (fun m : ℕ => ((uniformLaw (m + 1) : Measure (Factorization (m + 1)))
        {F | (signedTranspositionTimes F 1).card = i ∧
          (signedTranspositionTimes F 2).card = j}).toReal) atTop
      (𝓝 (Real.exp (-2) *
        (((i + j - 2 : ℕ) : ℝ) / (Nat.factorial (i + j - 1) : ℝ) +
          ((i + j - 1 : ℕ) : ℝ) / ((Nat.factorial i : ℝ) * (Nat.factorial j : ℝ)) -
          ((i + j - 1 : ℕ) : ℝ) / (Nat.factorial (i + j) : ℝ)))) := by
  have h := tendsto_rootDegree_findDegree_of_theorem_2_12 theorem_2_12 i j
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le _hi
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le _hj
  rw [Nat.add_comm 1 k, Nat.add_comm 1 c] at h ⊢
  rw [kestenStatisticsLaw_root_degree_succ] at h
  have he₁ : k + 1 + (c + 1) - 2 = k + c := by omega
  have he₂ : k + 1 + (c + 1) - 1 = k + c + 1 := by omega
  have he₃ : k + 1 + (c + 1) = k + c + 2 := by omega
  rw [he₁, he₂, he₃]
  exact h

end MinimalFactorizationTrajectories.Proofs.Corollary12
