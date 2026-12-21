/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import MinimalFactorizationTrajectories.Proofs.Theorem11.WindowFinite
public import MinimalFactorizationTrajectories.Laws
public import BGW.Spine.ShapeExplorationLimit
public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.Topology.Metrizable.Urysohn
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import BGW.Tree.Finite
public import BGW.Tree.VertexFinite

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open BGW BGW.LocallyFinite BGW.Spine
open scoped ENNReal Topology

namespace MinimalFactorizationTrajectories.Proofs.Theorem11

/-- The finite marked quotient projection is closed. In each target plane-tree component,
the saturation of a closed set is a finite union of preimages along mark reindexings. -/
theorem isClosedMap_pointedPlaneMk {α : Type*} [TopologicalSpace α] :
    IsClosedMap (pointedPlaneMk : PointedPlaneRep α → PointedEdgeMarkedPlaneTree α) := by
  classical
  intro C hC
  change IsClosed[instTopologicalSpaceQuotient] (pointedPlaneMk '' C)
  rw [isClosed_coinduced, isClosed_sigma_iff]
  intro t
  let J := {s : PlaneTree | ∃ f : t.Vertex ≃ s.Vertex, IsRootedPlaneTreeIso f}
  have hJ : J.Finite := by
    refine (PlaneTree.finite_size_eq t.size).subset ?_
    rintro s ⟨f, hf⟩
    exact (BGW.ContinuumTrees.FiniteTree.card_vertex _).symm.trans
      ((Fintype.card_congr f).symm.trans (BGW.ContinuumTrees.FiniteTree.card_vertex _))
  let C' (s : PlaneTree) (j : Fin (s.size - 1) → Fin (t.size - 1)) :
      Set (Fin (t.size - 1) → α) := {z | (⟨s, fun i => z (j i)⟩ : PointedPlaneRep α) ∈ C}
  let compatible (s : PlaneTree) (j : Fin (s.size - 1) → Fin (t.size - 1)) : Prop :=
    ∃ f : s.Vertex ≃ t.Vertex, IsRootedPlaneTreeIso f ∧ ∀ i,
      (f (pointedPlaneNonRootVertex (⟨s, fun _ => ()⟩ : PointedPlaneRep Unit) i)).1 =
        nonRootDfsAddress t (j i)
  have heq : (fun z : Fin (t.size - 1) → α => (⟨t, z⟩ : PointedPlaneRep α)) ⁻¹'
        (pointedPlaneMk ⁻¹' (pointedPlaneMk '' C)) =
        ⋃ s ∈ J, ⋃ j, ⋃ (_ : compatible s j), C' s j := by
    ext z
    constructor
    · rintro ⟨x, hx, heq⟩
      obtain ⟨f, hf, hm⟩ := (pointedPlaneMk_eq_iff _ _).mp heq
      choose j hj hv using hm
      apply Set.mem_iUnion₂.mpr
      refine ⟨x.1, ⟨f.symm, ?_⟩, Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨⟨f, hf, hj⟩, ?_⟩⟩⟩
      · exact ⟨f.symm_apply_eq.mpr hf.1.symm, fun u v => by
          simpa using (hf.2 (f.symm u) (f.symm v)).symm⟩
      · have : (fun i => z (j i)) = x.2 := funext fun i => (hv i).symm
        exact show (⟨x.1, fun i => z (j i)⟩ : PointedPlaneRep α) ∈ C from by
          rwa [this]
    · intro hz
      obtain ⟨s, _, hz⟩ := Set.mem_iUnion₂.mp hz
      obtain ⟨j, hz⟩ := Set.mem_iUnion.mp hz
      obtain ⟨⟨f, hf, hj⟩, hc⟩ := Set.mem_iUnion.mp hz
      exact ⟨_, hc, (pointedPlaneMk_eq_iff _ _).mpr ⟨f, hf, fun i => ⟨j i, hj i, rfl⟩⟩⟩
  change IsClosed ((fun z : Fin (t.size - 1) → α => (⟨t, z⟩ : PointedPlaneRep α)) ⁻¹'
    (pointedPlaneMk ⁻¹' (pointedPlaneMk '' C)))
  rw [heq]
  refine hJ.isClosed_biUnion fun s _ => isClosed_iUnion_of_finite fun j =>
    isClosed_iUnion_of_finite fun _ => ?_
  let g : (Fin (t.size - 1) → α) → (Fin (s.size - 1) → α) := fun z i => z (j i)
  have hg : Continuous g := continuous_pi fun i => continuous_apply (j i)
  exact IsClosed.preimage (t := (fun z : Fin (s.size - 1) → α => (⟨s, z⟩ :
    PointedPlaneRep α)) ⁻¹' C) hg ((isClosed_sigma_iff.mp hC) s)

/-- The quotient topology on each finite ball is regular. -/
instance theorem11PointedPlaneRegularSpace {α : Type*} [TopologicalSpace α] [RegularSpace α] :
    RegularSpace (PointedEdgeMarkedPlaneTree α) := by
  classical
  refine RegularSpace.of_exists_mem_nhds_isClosed_subset ?_
  intro q U hU
  obtain ⟨x, rfl⟩ : ∃ x : PointedPlaneRep α, pointedPlaneMk x = q := Quotient.mk_surjective q
  let j : (Fin (x.1.size - 1) → α) → PointedPlaneRep α := @Sigma.mk PlaneTree (fun t => Fin (t.size - 1) → α) x.1
  have hc : Continuous ((pointedPlaneMk : PointedPlaneRep α → PointedEdgeMarkedPlaneTree α) ∘ j) :=
    continuous_quot_mk.comp continuous_sigmaMk
  obtain ⟨C, ⟨hCn, hCc⟩, hCsub⟩ :=
    (closed_nhds_basis x.2).mem_iff.mp (hc.continuousAt hU)
  refine ⟨pointedPlaneMk '' (j '' C), ?_, isClosedMap_pointedPlaneMk _ (isClosedMap_sigmaMk _ hCc), ?_⟩
  · obtain ⟨V, hVC, hVo, hx⟩ := mem_nhds_iff.mp hCn
    exact mem_of_superset ((pointedPlaneMk_isOpenMap _ (isOpenMap_sigmaMk _ hVo)).mem_nhds
      ⟨x, ⟨x.2, hx, rfl⟩, rfl⟩) (image_mono (image_mono hVC))
  · rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    exact hCsub hz

/-- Pointed EV trees form a regular space, using the root and all finite-ball projections. -/
instance theorem11PointedEVRegularSpace : RegularSpace PointedEVTree := by
  let f : PointedEVTree → VertexLabel × (ℕ → PointedEVPlaneTree) :=
    fun q => (q.rootLabel, fun k => pointedEVTruncate k q)
  have h : Topology.IsInducing f := by
    refine Topology.isInducing_iff_nhds.mpr fun q => ?_
    apply le_antisymm
    · rw [← Filter.tendsto_iff_comap]
      change Tendsto f (𝓝 q) (𝓝 (q.rootLabel, fun k => pointedEVTruncate k q))
      rw [nhds_prod_eq]
      apply Filter.Tendsto.prodMk
      · exact tendsto_nhds_of_eventually_eq ((tendsto_pointedEV_iff q).mp tendsto_id).1
      · exact tendsto_pi_nhds.mpr ((tendsto_pointedEV_iff q).mp tendsto_id).2
    · have hself : Tendsto f (comap f (𝓝 (f q))) (𝓝 (f q)) := Filter.map_comap_le
      have hprod : Tendsto f (comap f (𝓝 (f q)))
          (𝓝 q.rootLabel ×ˢ 𝓝 fun k => pointedEVTruncate k q) := by
        rw [← nhds_prod_eq]
        exact hself
      have hroot := hprod.fst
      have hball := tendsto_pi_nhds.mp hprod.snd
      have hr : ∀ᶠ q' in comap f (𝓝 (f q)), q'.rootLabel = q.rootLabel := by
        exact hroot (show {z : VertexLabel | z = q.rootLabel} ∈ 𝓝 q.rootLabel from
          mem_nhds_discrete.mpr rfl)
      exact (tendsto_pointedEV_iff q).mpr ⟨hr, hball⟩
  exact h.regularSpace

/-- A pushforward can be compared along a relation between the two spaces. Near almost every
limit point, all related values must lie in each prescribed neighborhood of the limit value. -/
theorem tendsto_window_laws_of_local_relation
    {S T Ω : Type*} [TopologicalSpace S] [MeasurableSpace S] [OpensMeasurableSpace S]
    [HasOuterApproxClosed S] [TopologicalSpace T] [MeasurableSpace T]
    [OpensMeasurableSpace T] [MeasurableSpace Ω]
    {Ωn : ℕ → Type*} [∀ n, MeasurableSpace (Ωn n)]
    (P : ∀ n, ProbabilityMeasure (Ωn n)) (Q : ProbabilityMeasure Ω)
    (f : ∀ n, Ωn n → S) (g : Ω → S) (u : ∀ n, Ωn n → T) (v : Ω → T)
    (R : S → T → Prop)
    (hf : ∀ n, AEMeasurable (f n) (P n))
    (hg : AEMeasurable g Q)
    (hu : ∀ n, AEMeasurable (u n) (P n))
    (hv : AEMeasurable v Q)
    (hlim : Tendsto (fun n => (P n).map (f n)) atTop (𝓝 (Q.map g)))
    (hR : ∀ᶠ n in atTop, ∀ ω, R (f n ω) (u n ω))
    (hloc : ∀ᵐ ω ∂(Q : Measure Ω), ∀ V ∈ 𝓝 (v ω),
      ∀ᶠ q in 𝓝 (g ω), ∀ w, R q w → w ∈ V) :
    Tendsto (fun n => (P n).map (u n)) atTop (𝓝 (Q.map v)) := by
  apply tendsto_of_forall_isClosed_limsup_le'
  intro F hF
  let C : Set S := closure {q | ∃ w ∈ F, R q w}
  have hC : IsClosed C := isClosed_closure
  have hbound : ∀ᶠ n in atTop, ((P n).map (u n) : Measure T) F ≤
      ((P n).map (f n) : Measure S) C := by
    filter_upwards [hR] with n hn
    rw [ProbabilityMeasure.map_apply' _ (hu n) hF.measurableSet,
      ProbabilityMeasure.map_apply' _ (hf n) hC.measurableSet]
    exact measure_mono fun ω hω => subset_closure ⟨u n ω, hω, hn ω⟩
  have hlimitBound : (Q.map g : Measure S) C ≤ (Q.map v : Measure T) F := by
    rw [ProbabilityMeasure.map_apply' _ hg hC.measurableSet,
      ProbabilityMeasure.map_apply' _ hv hF.measurableSet]
    apply measure_mono_ae
    filter_upwards [hloc] with ω hω hgω
    by_contra hvω
    have hV : Fᶜ ∈ 𝓝 (v ω) := hF.isOpen_compl.mem_nhds hvω
    have hdis : ∀ᶠ q in 𝓝 (g ω), q ∉ {q | ∃ w ∈ F, R q w} :=
      (hω _ hV).mono fun q hq ⟨w, hw, hr⟩ => hq w hr hw
    exact (mem_closure_iff_frequently.mp hgω) hdis
  exact (Filter.limsup_le_limsup hbound (by isBoundedDefault) (by isBoundedDefault)).trans
    ((ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hlim hC).trans hlimitBound)


/-- The locally finite explored tree and its raw representative induce the same target law. -/
theorem kesten_explored_law :
    kestenShapeLaw.map pointedFindOFindInfty =
      kestenMarkedLaw.map (fun x => pointedFindOFindInfty (pointedShape x)) := by
  have hshape : kestenShapeLaw = kestenMarkedLaw.map pointedShape :=
    pointedUnitIidEdgeMarkLaw_eq_map_shape poissonOneTreeLaw
  have hg : AEMeasurable pointedFindOFindInfty (kestenMarkedLaw.map pointedShape) := by
    rw [← hshape]
    exact aemeasurable_pointedFindOFindInfty_poissonOne
  apply Subtype.ext
  rw [hshape]
  exact AEMeasurable.map_map_of_aemeasurable hg measurable_pointedShape.aemeasurable

/-- Continuity of related values on a full-measure family implies measurability on the
original probability space, even when the relation is defined only for that family. -/
theorem aemeasurable_of_local_relation
    {S T Ω : Type*} [TopologicalSpace S] [MeasurableSpace S] [OpensMeasurableSpace S]
    [TopologicalSpace T] [MeasurableSpace T] [BorelSpace T] [MeasurableSpace Ω]
    {Q : Measure Ω} {g : Ω → S} {v : Ω → T} {R : S → T → Prop}
    (defaultValue : T) (hg : AEMeasurable g Q)
    (hloc : ∀ᵐ ω ∂Q, R (g ω) (v ω) ∧ ∀ V ∈ 𝓝 (v ω),
      ∀ᶠ q in 𝓝 (g ω), ∀ w, R q w → w ∈ V) :
    AEMeasurable v Q := by
  classical
  let G : Set Ω := {ω | g ω = hg.mk g ω ∧ R (g ω) (v ω) ∧ ∀ V ∈ 𝓝 (v ω),
      ∀ᶠ q in 𝓝 (g ω), ∀ w, R q w → w ∈ V}
  have hG : ∀ᵐ ω ∂Q, ω ∈ G := hg.ae_eq_mk.and hloc
  obtain ⟨N, hNsub, hNmeas, hNnull⟩ :=
    exists_measurable_superset_of_null (show Q Gᶜ = 0 from ae_iff.mp hG)
  let E := Nᶜ
  have hE : MeasurableSet E := hNmeas.compl
  have hEsub : E ⊆ G := by simpa [E] using compl_subset_compl.mpr hNsub
  have hEae : ∀ᵐ ω ∂Q, ω ∈ E := by
    rw [ae_iff]
    simpa [E] using hNnull
  refine ⟨E.piecewise v (fun _ => defaultValue), measurable_of_isOpen ?_, ?_⟩
  · intro V hV
    let B : Set (Set S) := {U | IsOpen U ∧ ∀ q ∈ U, ∀ w, R q w → w ∈ V}
    have hB : IsOpen (⋃₀ B) := isOpen_sUnion fun U hU => hU.1
    have heq : E ∩ v ⁻¹' V = E ∩ (hg.mk g) ⁻¹' (⋃₀ B) := by
      ext ω
      constructor
      · rintro ⟨hω, hv⟩
        obtain ⟨he, _, ht⟩ := hEsub hω
        obtain ⟨U, hUsub, hU, hUω⟩ := mem_nhds_iff.mp (ht V (hV.mem_nhds hv))
        exact ⟨hω, mem_sUnion.mpr ⟨U, ⟨hU, fun q hq => hUsub hq⟩, he ▸ hUω⟩⟩
      · rintro ⟨hω, hBω⟩
        obtain ⟨he, hR, _⟩ := hEsub hω
        obtain ⟨U, hU, hUω⟩ := mem_sUnion.mp hBω
        exact ⟨hω, hU.2 _ (he.symm ▸ hUω) _ hR⟩
    rw [piecewise_preimage]
    have hpre : E.ite (v ⁻¹' V) ((fun _ => defaultValue) ⁻¹' V) =
        (E ∩ v ⁻¹' V) ∪ (Eᶜ ∩ (fun _ => defaultValue) ⁻¹' V) := by
      ext ω
      by_cases hω : ω ∈ E <;> simp [Set.ite, hω]
    rw [hpre, heq]
    exact (hE.inter (hg.measurable_mk hB.measurableSet)).union
      (hE.compl.inter (measurable_const (a := defaultValue) hV.measurableSet))
  · filter_upwards [hEae] with ω hω
    exact (piecewise_eq_of_mem E v _ hω).symm

end MinimalFactorizationTrajectories.Proofs.Theorem11
