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

/-!
# Proof of Proposition 2.1

Helper module of the proof node; the statement is in `MinimalFactorizationTrajectories.Statements`.
-/

@[expose] public section

namespace MinimalFactorizationTrajectories.Proofs.Proposition21

open Filter Topology
open BGW BGW.Spine

/-- Proposition 2.1 (`Prop:Local_Cv_BGW`), with the project's names for the size-conditioned
and Kesten shape laws. The library theorem already uses size `m + 1` at index `m`. -/
theorem proposition_2_1 :
    Tendsto (fun m : ℕ => scaledUniformEdgeOrderPoissonShapeLaw m) atTop (𝓝 kestenShapeLaw) := by
  exact BGW.Spine.tendsto_shape_uniformEdgeOrder_poisson_one

end MinimalFactorizationTrajectories.Proofs.Proposition21
