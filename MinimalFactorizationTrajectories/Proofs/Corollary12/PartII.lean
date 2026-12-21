/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import MinimalFactorizationTrajectories.Proofs.Corollary12.Core
public import MinimalFactorizationTrajectories.Proofs.Corollary12.PartII.SpineProbability

/-!
# Corollary 1.2 (ii)

Conditional on Theorem 2.12.
-/

@[expose] public section

open BGW.Spine Filter MeasureTheory ProbabilityTheory
open scoped Topology

namespace MinimalFactorizationTrajectories.Proofs.Corollary12.PartII

/-- Corollary 1.2 (ii) (`corol:main`) conditional on Theorem 2.12. -/
theorem corollary_1_2_ii_of
    (h₂ : Tendsto (fun m : ℕ => (uniformLaw (m + 1)).map fun F => signedTree F (1 / (m + 1 : ℝ)))
      atTop (𝓝 (kestenShapeLaw.map pointedFindOFindInfty))) :
    Tendsto (fun m : ℕ => ((uniformLaw (m + 1) : Measure (Factorization (m + 1)))
        {F | ∀ k < m + 1, 1 ≤ trajectory F 1 k}).toReal) atTop
      (𝓝 (1 - Real.exp (-1))) := by
  have hm := ((Theorem11.theorem_1_1_of h₂).2 1 le_rfl).2.1
  simpa only [windowPositive_integral_eq hm] using tendsto_positive_to_windowIntegral h₂

end MinimalFactorizationTrajectories.Proofs.Corollary12.PartII
