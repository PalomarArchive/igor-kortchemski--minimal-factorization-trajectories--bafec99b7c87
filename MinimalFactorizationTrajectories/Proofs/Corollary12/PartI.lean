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
public import BGW.Tree.VertexFinite
public import Mathlib.MeasureTheory.Measure.Portmanteau
public import MinimalFactorizationTrajectories.Proofs.Corollary29
public import MinimalFactorizationTrajectories.Proofs.Corollary32
public import MinimalFactorizationTrajectories.Proofs.Lemma28
public import MinimalFactorizationTrajectories.Proofs.Corollary12.PartI.FiniteStat
public import MinimalFactorizationTrajectories.Proofs.Corollary12.PartI.BallStat
public import MinimalFactorizationTrajectories.Proofs.Corollary12.PartI.StatMeasurable
public import MinimalFactorizationTrajectories.Proofs.Corollary12.PartI.Theorem13Sym
public import MinimalFactorizationTrajectories.Proofs.Corollary12.PartI.MainTheorem
public import MinimalFactorizationTrajectories.Proofs.Corollary12.PartI.ClopenApprox
public import MinimalFactorizationTrajectories.Proofs.Corollary12.PartI.WeakDiscrete
public import MinimalFactorizationTrajectories.Proofs.Corollary12.PartI.WalkDistance
public import MinimalFactorizationTrajectories.Proofs.Corollary12.PartI.SignedArith
public import MinimalFactorizationTrajectories.Proofs.Corollary12.PartI.RealizationStat
public import MinimalFactorizationTrajectories.Proofs.Corollary12.PartI.SignedTreeStat
public import MinimalFactorizationTrajectories.Proofs.Corollary12.PartI.LimitSupport

/-!
# Proof of Corollary 1.2 (i)

Helper module of node Corollary12, part (i); the statement is in
`MinimalFactorizationTrajectories.Statements`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal
open BGW BGW.LocallyFinite BGW.Spine
open MinimalFactorizationTrajectories

namespace MinimalFactorizationTrajectories.Proofs.Corollary12.PartI

noncomputable section

/-- **Corollary 1.2 (i)**, conditional on Theorem 2.12, Theorem 1.3 and Corollary 3.2. -/
theorem corollary_1_2_i_of
    (theorem_2_12 :
      Tendsto (fun m : ℕ => (uniformLaw (m + 1)).map fun F => signedTree F (1 / (m + 1 : ℝ)))
        atTop (𝓝 (kestenShapeLaw.map pointedFindOFindInfty)))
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
    (k : ℕ) (_hk : 1 ≤ k) :
    ∃ μ : ProbabilityMeasure (Finset.Icc (-(k : ℤ)) k → ℕ × ℕ),
      Tendsto (fun m : ℕ => (uniformLaw (m + 1)).map fun F (i : Finset.Icc (-(k : ℤ)) k) =>
          ((signedTranspositionTimes F i).card, (signedMovingTimes F i).card)) atTop (𝓝 μ) ∧
      ∀ i, μ.map (fun v => (v i).1) = sizeBiasedPoissonOne ∧
        μ.map (fun v => (v i).2) = sizeBiasedPoissonOne := by
  let Y := Finset.Icc (-(k : ℤ)) k → ℕ × ℕ
  let μ : ProbabilityMeasure Y := (kestenShapeLaw.map pointedFindOFindInfty).map (statVec k)
  refine ⟨μ, tendsto_statVec_finite theorem_2_12 k, ?_⟩
  intro i
  constructor
  · have hlim1 : Tendsto (fun m : ℕ => (uniformLaw (m + 1)).map fun F =>
        (signedTranspositionTimes F (i : ℤ)).card) atTop
        (𝓝 (μ.map (fun v : Y => (v i).1))) := by
      have hmap := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous
        (fun m : ℕ => (uniformLaw (m + 1)).map fun F (j : Finset.Icc (-(k : ℤ)) k) =>
          ((signedTranspositionTimes F (j : ℤ)).card,
            (signedMovingTimes F (j : ℤ)).card))
        μ (tendsto_statVec_finite theorem_2_12 k)
        (continuous_fst.comp (continuous_apply i))
      refine hmap.congr' ?_
      filter_upwards [] with m
      exact map_statVec_proj1_finite m k i
    have hlim2 := tendsto_signedTranspositionTimes_card_law corollary_3_2 (i : ℤ)
    exact tendsto_nhds_unique hlim1 hlim2
  · have hlim1 : Tendsto (fun m : ℕ => (uniformLaw (m + 1)).map fun F =>
        (signedMovingTimes F (i : ℤ)).card) atTop
        (𝓝 (μ.map (fun v : Y => (v i).2))) := by
      have hmap := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous
        (fun m : ℕ => (uniformLaw (m + 1)).map fun F (j : Finset.Icc (-(k : ℤ)) k) =>
          ((signedTranspositionTimes F (j : ℤ)).card,
            (signedMovingTimes F (j : ℤ)).card))
        μ (tendsto_statVec_finite theorem_2_12 k)
        (continuous_snd.comp (continuous_apply i))
      refine hmap.congr' ?_
      filter_upwards [] with m
      exact map_statVec_proj2_finite m k i
    have hlim2 := tendsto_signedMovingTimes_card_law theorem_1_3 corollary_3_2 (i : ℤ)
    exact tendsto_nhds_unique hlim1 hlim2

end

end MinimalFactorizationTrajectories.Proofs.Corollary12.PartI

