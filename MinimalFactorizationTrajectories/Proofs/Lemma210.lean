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
# Proof of Lemma 2.10

Helper module of the proof node; the statement is in `MinimalFactorizationTrajectories.Statements`.
-/

@[expose] public section

open BGW BGW.LocallyFinite BGW.Spine

namespace MinimalFactorizationTrajectories.Proofs.Lemma210

/-- **Lemma 2.10** (`lem:UniqueLabel`). In an infinite locally finite tree with one end, distinct
edge labels, and conditions (I) and (D), every present vertex receives a label from exactly one of
`Find_∞` and `OFind_∞`, with exclusive provenance. -/
theorem lemma_2_10 (x : EdgeMarkedTree ℝ) (hone : OneEnded x.1)
    (hI : NoInfiniteIncreasingPath x) (hD : NoInfiniteDecreasingPath x)
    (hdistinct : GenuineLabelsDistinct x) (u : Address) (hu : Present x.1 u) :
    ∃! z : ℤ,
      (findLabelInfty x u = some z ∧ ofindLabelInfty x u = none) ∨
        (findLabelInfty x u = none ∧ ofindLabelInfty x u = some z) :=
  findOFindInfty_label_exists_unique x hone hI hD hdistinct hu

end MinimalFactorizationTrajectories.Proofs.Lemma210
