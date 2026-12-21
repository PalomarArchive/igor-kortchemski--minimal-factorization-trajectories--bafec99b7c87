/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import MinimalFactorizationTrajectories.Trajectories
public import MinimalFactorizationTrajectories.Laws
public import MinimalFactorizationTrajectories.Duality
public import MinimalFactorizationTrajectories.Proofs.Theorem11.Sweep
public import MinimalFactorizationTrajectories.Proofs.Theorem11.AEPaths
public import MinimalFactorizationTrajectories.Proofs.Theorem11.WindowFinite
public import MinimalFactorizationTrajectories.Proofs.Theorem11.FiniteSide
public import MinimalFactorizationTrajectories.Proofs.Theorem11.EVWindow
public import MinimalFactorizationTrajectories.Proofs.Theorem11.ScalingSweep
public import MinimalFactorizationTrajectories.Proofs.Theorem11.SignedLabels
public import MinimalFactorizationTrajectories.Proofs.Theorem11.FiniteEV
public import MinimalFactorizationTrajectories.Proofs.Theorem11.WindowConvergence
public import MinimalFactorizationTrajectories.Proofs.Theorem11.WindowMatch
public import MinimalFactorizationTrajectories.Proofs.Theorem11.TimeAlignment
public import MinimalFactorizationTrajectories.Proofs.Theorem11.BallTopology
public import MinimalFactorizationTrajectories.Proofs.Theorem11.WindowContinuity
public import BGW.Spine.ShapeExplorationLimit
public import BGW.Skorokhod.ExchangeableBlockBridgeAuxGrid

/-!
# Proof of Theorem 1.1 (both forms) and the càdlàg property of the rescaled finite trajectories

Helper module of the proof node; the statement is in `MinimalFactorizationTrajectories.Statements`.

The reduction is organised in the modules under `Theorem11/`:

* `Sweep`: edge-label calculus, greedy sweeps, Find/OFind orbits, vertex labels, step functions
  and their càdlàg property, and the basic facts about `limitTrajectory` at times `0` and `1`.
* `AEPaths`: the almost-sure structural hypotheses on Kesten's tree and the almost-sure path
  properties of the limiting trajectories (`ae_limitTrajectory_properties`).
* `WindowFinite`: almost-sure finiteness of `𝓘_A` (`ae_limitWindowSet_finite`) and the combined
  statement `ae_limitTrajectory_and_windowSet`.
* `FiniteSide`, `ScalingSweep`, `SignedLabels`, `FiniteEV`: identification of the finite
  trajectories with greedy sweeps on the realization tree, time scaling and floor invariance, and
  the identity `evWindow (signedEVRoot F) (signedEVBody F (1/n)) A = finiteWindow F A`.
* `EVWindow`: identification of the limiting window with the EV-window of
  `pointedFindOFindInfty (pointedShape x)` (`evWindow_limitEVBody`), plus the candidate shape-level
  map `evWindowOf`.

The finite-ball comparison transports sweeps and aligns edge marks by a common Skorokhod
time change. The relation between explored shapes and windows on the finite and limiting
families suffices for the Portmanteau argument.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open BGW BGW.LocallyFinite BGW.Spine
open scoped Topology

namespace MinimalFactorizationTrajectories.Proofs.Theorem11

/-- The floor-sampled finite trajectory is càdlàg on `[0, 1]`. -/
theorem isCadlag_finitePathFun (m : ℕ) (F : Factorization (m + 1)) (i : ℤ) :
    IsCadlag (fun t : Set.Icc (0 : ℝ) 1 => finitePathFun F i t) := by
  simpa only [finitePathFun, Int.floor_toNat] using
    (BGW.Skorokhod.ExchangeableBlockBridge.cadlag_grid_values (m + 1)
      (fun k => (trajectory F i k : ℝ)))

/-- The good raw representatives of the limiting explored tree. -/
def GoodLimitTree (x : EdgeMarkedTree ℝ) : Prop :=
  OneEnded x.1 ∧ NoInfiniteIncreasingPath x ∧ NoInfiniteDecreasingPath x ∧
    GenuineLabelsDistinct x ∧ ∀ u v, TreeAdjacent x.1 u v → edgeLabel x u v ∈ Set.Ioo 0 1

/-- Under the limiting law the tree has terminating searches and distinct interior edge marks. -/
theorem ae_goodLimitTree : ∀ᵐ x ∂(kestenMarkedLaw : Measure (EdgeMarkedTree ℝ)), GoodLimitTree x := by
  filter_upwards [ae_findOfind_total_poissonOne, Sweep.ae_edgeLabel_mem_Ioo_kestenMarkedLaw]
    with x ⟨hone, hI, hD, hdist⟩ hmarks
  exact ⟨hone, hI, hD, hdist, hmarks⟩

/-- Values of the window on the finite and good limiting trees of Theorem 1.1. -/
def WindowRelation (A : ℝ) (q : PointedEVTree) (W : WindowSpace) : Prop :=
  (∃ (m : ℕ) (F : Factorization (m + 1)), 1 ≤ m ∧
    q = signedTree F (1 / (m + 1 : ℝ)) ∧ W = finiteWindow F A) ∨
  (∃ x : EdgeMarkedTree ℝ, GoodLimitTree x ∧
    q = pointedFindOFindInfty (pointedShape x) ∧ W = limitWindow x A)

/-- The topological hypothesis needed for the law of the trajectory window. -/
def LocalWindowContinuity (A : ℝ) : Prop :=
  ∀ x : EdgeMarkedTree ℝ, GoodLimitTree x → ∀ V ∈ 𝓝 (limitWindow x A),
    ∀ᶠ q in 𝓝 (pointedFindOFindInfty (pointedShape x)), ∀ W, WindowRelation A q W → W ∈ V

/-- Given the local window continuity, Theorem 2.12 implies convergence of the window laws
and measurability of the limiting window. -/
theorem window_laws_of_theorem_2_12
    (h₂ : Tendsto (fun m : ℕ => (uniformLaw (m + 1)).map fun F => signedTree F (1 / (m + 1 : ℝ)))
      atTop (𝓝 (kestenShapeLaw.map pointedFindOFindInfty)))
    (A : ℝ) (hlocal : LocalWindowContinuity A) :
    AEMeasurable (fun x => limitWindow x A) (kestenMarkedLaw : Measure (EdgeMarkedTree ℝ)) ∧
    Tendsto (fun m : ℕ => (uniformLaw (m + 1)).map fun F => finiteWindow F A) atTop
      (𝓝 (kestenMarkedLaw.map fun x => limitWindow x A)) := by
  let g := fun x : EdgeMarkedTree ℝ => pointedFindOFindInfty (pointedShape x)
  have hg : AEMeasurable g (kestenMarkedLaw : Measure (EdgeMarkedTree ℝ)) := by
    refine AEMeasurable.comp_aemeasurable ?_ measurable_pointedShape.aemeasurable
    change AEMeasurable pointedFindOFindInfty (kestenMarkedLaw.map pointedShape : Measure _)
    rw [← show kestenShapeLaw = kestenMarkedLaw.map pointedShape from
      pointedUnitIidEdgeMarkLaw_eq_map_shape poissonOneTreeLaw]
    exact aemeasurable_pointedFindOFindInfty_poissonOne
  have hlim : ∀ᵐ x ∂(kestenMarkedLaw : Measure (EdgeMarkedTree ℝ)),
      WindowRelation A (g x) (limitWindow x A) ∧ ∀ V ∈ 𝓝 (limitWindow x A),
        ∀ᶠ q in 𝓝 (g x), ∀ w, WindowRelation A q w → w ∈ V :=
    ae_goodLimitTree.mono fun x hx => ⟨Or.inr ⟨x, hx, rfl, rfl⟩, hlocal x hx⟩
  have hv := aemeasurable_of_local_relation
    (⟨∅, fun i => (Finset.notMem_empty i.1 i.2).elim⟩ : WindowSpace) hg hlim
  refine ⟨hv, tendsto_window_laws_of_local_relation
    (fun m => uniformLaw (m + 1)) kestenMarkedLaw
    (fun m F => signedTree F (1 / (m + 1 : ℝ))) g (fun _ F => finiteWindow F A)
    (fun x => limitWindow x A) (WindowRelation A)
    (fun _ => Measurable.of_discrete.aemeasurable) hg (fun _ => Measurable.of_discrete.aemeasurable)
    hv ?_ ?_ (hlim.mono fun _ hx => hx.2)⟩
  · rw [← kesten_explored_law]
    exact h₂
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with m hm F
    exact Or.inl ⟨m, F, hm, rfl, rfl⟩

/-- The explicit description on Kesten's tree yields the existential formulation of Theorem 1.1. -/
theorem theorem_1_1_exists_of_explicit
    (h : (∀ᵐ x ∂(kestenMarkedLaw : Measure (EdgeMarkedTree ℝ)), ∀ i : ℤ,
      IsCadlag (fun t : Set.Icc (0 : ℝ) 1 => (limitTrajectory x i t : ℝ)) ∧
      (∃ s : Finset ℝ, ∀ t₁ ∈ Set.Icc (0 : ℝ) 1, ∀ t₂ ∈ Set.Icc (0 : ℝ) 1, t₁ ≤ t₂ →
        (∀ r ∈ s, ¬(t₁ < r ∧ r ≤ t₂)) → limitTrajectory x i t₁ = limitTrajectory x i t₂) ∧
      limitTrajectory x i 0 = i ∧ limitTrajectory x i 1 = i + 1) ∧
    ∀ A : ℝ, 1 ≤ A →
      (∀ᵐ x ∂(kestenMarkedLaw : Measure (EdgeMarkedTree ℝ)), (limitWindowSet x A).Finite) ∧
      AEMeasurable (fun x => limitWindow x A) (kestenMarkedLaw : Measure (EdgeMarkedTree ℝ)) ∧
      Tendsto (fun m : ℕ => (uniformLaw (m + 1)).map fun F => finiteWindow F A) atTop
        (𝓝 (kestenMarkedLaw.map fun x => limitWindow x A))) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : ProbabilityMeasure Ω) (X : Ω → ℤ → ℝ → ℤ),
      (∀ᵐ ω ∂(P : Measure Ω), ∀ i : ℤ,
        IsCadlag (fun t : Set.Icc (0 : ℝ) 1 => (X ω i t : ℝ)) ∧
        ∃ s : Finset ℝ, ∀ t₁ ∈ Set.Icc (0 : ℝ) 1, ∀ t₂ ∈ Set.Icc (0 : ℝ) 1, t₁ ≤ t₂ →
          (∀ r ∈ s, ¬(t₁ < r ∧ r ≤ t₂)) → X ω i t₁ = X ω i t₂) ∧
      ∀ A : ℝ, 1 ≤ A →
        let I : Ω → Set ℤ := fun ω => {i | ∃ t ∈ Set.Icc (0 : ℝ) 1, |(X ω i t : ℝ)| ≤ A}
        let W : Ω → WindowSpace := fun ω =>
          ⟨haveI := Classical.dec (I ω).Finite; if h : (I ω).Finite then h.toFinset else ∅,
            fun i => toPath fun t => (X ω i t : ℝ)⟩
        (∀ᵐ ω ∂(P : Measure Ω), (I ω).Finite) ∧ AEMeasurable W (P : Measure Ω) ∧
        Tendsto (fun m : ℕ => (uniformLaw (m + 1)).map fun F => finiteWindow F A) atTop
          (𝓝 (P.map W)) := by
  refine ⟨EdgeMarkedTree ℝ, inferInstance, kestenMarkedLaw, limitTrajectory, ?_, ?_⟩
  · exact h.1.mono fun x hx i => ⟨(hx i).1, (hx i).2.1⟩
  · exact h.2

/-- The window readout is continuous along the finite and good limiting trees of
Theorem 1.1. -/
theorem localWindowContinuity (A : ℝ) : LocalWindowContinuity A := by
  intro x ⟨hone, hI, hD, hd, hmark⟩ V hV
  let r := findOFindLabelInfty x []
  let e := Sweep.limitEVBody x
  have he : Sweep.evReal e = x := Sweep.evReal_limitEVBody x
  have hshape : (⟨r, pointedShape e⟩ : PointedEVTree) = pointedFindOFindInfty (pointedShape x) := by
    rw [pointedFindOFindInfty_shape]
    rfl
  have hwindow := Sweep.evWindow_limitEVBody hone hI hD hd A
  have hall (j : ℤ) (_ : |(j : ℝ)| ≤ A) : ∃ v, Present e.1 v ∧ Sweep.evVertexLabel r e v = some j :=
    ⟨labelledVertex x j, Orbit.labelledVertex_present j,
      (Sweep.evVertexLabel_limitEVBody x _).trans
        (Orbit.findOFindLabelInfty_labelledVertex hone hI hD hd j)⟩
  have hab := Sweep.eventually_evWindow_mem_nhds r e A
    (Sweep.evLabelsUnique_limitEVBody hone hI hD hd) (he.symm ▸ hI) (he.symm ▸ hD) (he.symm ▸ hd)
    (show ∀ u v, TreeAdjacent e.1 u v → edgeLabel (Sweep.evReal e) u v ∈ Set.Ioo 0 1 by
      intro u v huv
      rw [he]
      exact hmark u v huv)
    hall (show V ∈ 𝓝 (Sweep.evWindow r e A) by rwa [hwindow])
  rw [hshape] at hab
  filter_upwards [hab] with q hq
  intro W hW
  rcases hW with ⟨m, F, hm, hqF, rfl⟩ | ⟨y, ⟨hone', hI', hD', hd', _⟩, hqy, rfl⟩
  · have hn : 1 ≤ m + 1 := by omega
    have hn' : 2 ≤ m + 1 := by omega
    let c : ℝ := 1 / (m + 1 : ℝ)
    have hc : 0 < c := by dsimp [c]; positivity
    rw [← Sweep.evWindow_signedEVBody hn' F A, Nat.cast_add, Nat.cast_one]
    exact hq _ (Sweep.signedEVBody F c) hqF (Sweep.evLabelsUnique_signedEVBody hn F c)
      (Sweep.signedEVBody_noInfiniteIncreasingPath hn F c)
      (Sweep.signedEVBody_genuineLabelsDistinct hn F hc)
  · rw [← Sweep.evWindow_limitEVBody hone' hI' hD' hd' A]
    have hey := Sweep.evReal_limitEVBody y
    rw [pointedFindOFindInfty_shape] at hqy
    exact hq _ (Sweep.limitEVBody y) hqy
      (Sweep.evLabelsUnique_limitEVBody hone' hI' hD' hd') (hey.symm ▸ hI') (hey.symm ▸ hd')

/-- **Theorem 1.1** (`thm:cvtraj`) conditional on Theorem 2.12. -/
theorem theorem_1_1_of
    (h₂ : Tendsto (fun m : ℕ => (uniformLaw (m + 1)).map fun F => signedTree F (1 / (m + 1 : ℝ)))
      atTop (𝓝 (kestenShapeLaw.map pointedFindOFindInfty))) :
    (∀ᵐ x ∂(kestenMarkedLaw : Measure (EdgeMarkedTree ℝ)), ∀ i : ℤ,
      IsCadlag (fun t : Set.Icc (0 : ℝ) 1 => (limitTrajectory x i t : ℝ)) ∧
      (∃ s : Finset ℝ, ∀ t₁ ∈ Set.Icc (0 : ℝ) 1, ∀ t₂ ∈ Set.Icc (0 : ℝ) 1, t₁ ≤ t₂ →
        (∀ r ∈ s, ¬(t₁ < r ∧ r ≤ t₂)) → limitTrajectory x i t₁ = limitTrajectory x i t₂) ∧
      limitTrajectory x i 0 = i ∧ limitTrajectory x i 1 = i + 1) ∧
    ∀ A : ℝ, 1 ≤ A →
      (∀ᵐ x ∂(kestenMarkedLaw : Measure (EdgeMarkedTree ℝ)), (limitWindowSet x A).Finite) ∧
      AEMeasurable (fun x => limitWindow x A) (kestenMarkedLaw : Measure (EdgeMarkedTree ℝ)) ∧
      Tendsto (fun m : ℕ => (uniformLaw (m + 1)).map fun F => finiteWindow F A) atTop
        (𝓝 (kestenMarkedLaw.map fun x => limitWindow x A)) := by
  refine ⟨Sweep.ae_limitTrajectory_and_windowSet.1, fun A hA => ?_⟩
  exact ⟨Sweep.ae_limitTrajectory_and_windowSet.2 A hA,
    window_laws_of_theorem_2_12 h₂ A (localWindowContinuity A)⟩

/-- The existential form of **Theorem 1.1** (`thm:cvtraj`) conditional on Theorem 2.12. -/
theorem theorem_1_1_exists_of
    (h₂ : Tendsto (fun m : ℕ => (uniformLaw (m + 1)).map fun F => signedTree F (1 / (m + 1 : ℝ)))
      atTop (𝓝 (kestenShapeLaw.map pointedFindOFindInfty))) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : ProbabilityMeasure Ω) (X : Ω → ℤ → ℝ → ℤ),
      (∀ᵐ ω ∂(P : Measure Ω), ∀ i : ℤ,
        IsCadlag (fun t : Set.Icc (0 : ℝ) 1 => (X ω i t : ℝ)) ∧
        ∃ s : Finset ℝ, ∀ t₁ ∈ Set.Icc (0 : ℝ) 1, ∀ t₂ ∈ Set.Icc (0 : ℝ) 1, t₁ ≤ t₂ →
          (∀ r ∈ s, ¬(t₁ < r ∧ r ≤ t₂)) → X ω i t₁ = X ω i t₂) ∧
      ∀ A : ℝ, 1 ≤ A →
        let I : Ω → Set ℤ := fun ω => {i | ∃ t ∈ Set.Icc (0 : ℝ) 1, |(X ω i t : ℝ)| ≤ A}
        let W : Ω → WindowSpace := fun ω =>
          ⟨haveI := Classical.dec (I ω).Finite; if h : (I ω).Finite then h.toFinset else ∅,
            fun i => toPath fun t => (X ω i t : ℝ)⟩
        (∀ᵐ ω ∂(P : Measure Ω), (I ω).Finite) ∧ AEMeasurable W (P : Measure Ω) ∧
        Tendsto (fun m : ℕ => (uniformLaw (m + 1)).map fun F => finiteWindow F A) atTop
          (𝓝 (P.map W)) := by
  exact theorem_1_1_exists_of_explicit (theorem_1_1_of h₂)

end MinimalFactorizationTrajectories.Proofs.Theorem11
