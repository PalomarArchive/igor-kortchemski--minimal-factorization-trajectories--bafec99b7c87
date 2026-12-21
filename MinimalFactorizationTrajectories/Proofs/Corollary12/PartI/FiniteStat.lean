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

/-!
# Finite-ball statistics of EV-labelled pointed trees

The degree of the vertex carrying a given signed label and the graph distance between two such
vertices are read on a finite pointed EV plane tree. These definitions descend to the finite
quotient and are continuous in the marked-shape topology.
-/

@[expose] public section

open BGW BGW.LocallyFinite BGW.Spine
open MinimalFactorizationTrajectories

namespace MinimalFactorizationTrajectories.Proofs.Corollary12.PartI

noncomputable section

/-- The vertex label at a vertex of a finite EV plane representative. -/
def planeVertexLabel (r : VertexLabel) (x : PointedPlaneRep (ℝ × VertexLabel))
    (v : x.1.Vertex) : VertexLabel :=
  if h : v.1 = [] then r else (x.2 (pointedPlaneIndexOfVertex v h)).2

/-- The degree of a vertex in a finite plane tree. -/
def planeVertexDegree (t : PlaneTree) (v : t.Vertex) : ℕ := by
  classical
  exact (Finset.univ.filter fun w : t.Vertex => t.vertexGraph.Adj v w).card

/-- Vertices of a finite plane tree carrying a given integer label. -/
def treeVerticesWithLabel {t : PlaneTree} (lab : t.Vertex → VertexLabel)
    (i : ℤ) : Finset t.Vertex := by
  classical
  exact Finset.univ.filter fun v => lab v = some i

/-- A chosen element of a singleton finite set. -/
def chooseOne {α : Type*} (s : Finset α) (h : s.card = 1) : α :=
  Classical.choose (Finset.card_eq_one.mp h)

lemma treeVerticesWithLabel_eq_singleton {t : PlaneTree} (lab : t.Vertex → VertexLabel)
    (i : ℤ) (h : (treeVerticesWithLabel lab i).card = 1) :
    treeVerticesWithLabel lab i = {chooseOne (treeVerticesWithLabel lab i) h} := by
  classical
  exact Classical.choose_spec (Finset.card_eq_one.mp h)

/-- The degree of the unique vertex with a given label, or zero when the label is not unique. -/
def treeDegreeOfLabel (t : PlaneTree) (lab : t.Vertex → VertexLabel) (i : ℤ) : ℕ :=
  if h : (treeVerticesWithLabel lab i).card = 1 then
    planeVertexDegree t (chooseOne (treeVerticesWithLabel lab i) h)
  else 0

/-- The graph distance between the unique vertices labelled `i` and `i + 1`, or zero when one of
the labels is not unique. -/
def treeDistOfLabels (t : PlaneTree) (lab : t.Vertex → VertexLabel) (i : ℤ) : ℕ :=
  if h₁ : (treeVerticesWithLabel lab i).card = 1 then
    if h₂ : (treeVerticesWithLabel lab (i + 1)).card = 1 then
      t.vertexGraph.dist (chooseOne (treeVerticesWithLabel lab i) h₁)
        (chooseOne (treeVerticesWithLabel lab (i + 1)) h₂)
    else 0
  else 0

/-- Degree of the vertex labelled `i` in a finite EV plane representative. -/
def planeDegreeOfLabel (r : VertexLabel) (x : PointedPlaneRep (ℝ × VertexLabel))
    (i : ℤ) : ℕ :=
  treeDegreeOfLabel x.1 (planeVertexLabel r x) i

/-- Distance between the vertices labelled `i` and `i + 1` in a finite EV plane representative. -/
def planeDistOfLabels (r : VertexLabel) (x : PointedPlaneRep (ℝ × VertexLabel))
    (i : ℤ) : ℕ :=
  treeDistOfLabels x.1 (planeVertexLabel r x) i

lemma planeVertexLabel_depends_label (r : VertexLabel) (t : PlaneTree)
    (v : Fin (t.size - 1) → (ℝ × VertexLabel)) :
    planeVertexLabel r ⟨t, v⟩ =
      planeVertexLabel r ⟨t, fun j => ((0 : ℝ), (v j).2)⟩ := by
  funext u
  unfold planeVertexLabel
  split_ifs <;> simp

lemma continuous_planeDegreeOfLabel_fixed (r : VertexLabel) (i : ℤ) :
    Continuous fun x : PointedPlaneRep (ℝ × VertexLabel) => planeDegreeOfLabel r x i := by
  apply continuous_sigma_iff.mpr
  intro t
  let lab : (Fin (t.size - 1) → (ℝ × VertexLabel)) → (Fin (t.size - 1) → VertexLabel) :=
    fun v j => (v j).2
  have hlab : Continuous lab := continuous_pi fun j => continuous_snd.comp (continuous_apply j)
  let g : (Fin (t.size - 1) → VertexLabel) → ℕ := fun z =>
    planeDegreeOfLabel r ⟨t, fun j => ((0 : ℝ), z j)⟩ i
  have hg : Continuous g := continuous_of_discreteTopology
  have hcomp : Continuous (g ∘ lab) := hg.comp hlab
  convert hcomp using 1
  funext v
  simp only [Function.comp_apply, g, lab, planeDegreeOfLabel]
  congr 1

lemma continuous_planeDistOfLabels_fixed (r : VertexLabel) (i : ℤ) :
    Continuous fun x : PointedPlaneRep (ℝ × VertexLabel) => planeDistOfLabels r x i := by
  apply continuous_sigma_iff.mpr
  intro t
  let lab : (Fin (t.size - 1) → (ℝ × VertexLabel)) → (Fin (t.size - 1) → VertexLabel) :=
    fun v j => (v j).2
  have hlab : Continuous lab := continuous_pi fun j => continuous_snd.comp (continuous_apply j)
  let g : (Fin (t.size - 1) → VertexLabel) → ℕ := fun z =>
    planeDistOfLabels r ⟨t, fun j => ((0 : ℝ), z j)⟩ i
  have hg : Continuous g := continuous_of_discreteTopology
  have hcomp : Continuous (g ∘ lab) := hg.comp hlab
  convert hcomp using 1
  funext v
  simp only [Function.comp_apply, g, lab, planeDistOfLabels]
  congr 1

lemma planeVertexLabel_map_iso {r : VertexLabel} {x y : PointedPlaneRep (ℝ × VertexLabel)}
    (f : x.1.Vertex ≃ y.1.Vertex) (hf : IsRootedPlaneTreeIso f)
    (hmarks : ∀ i, ∃ j, (f (pointedPlaneNonRootVertex x i)).1 = nonRootDfsAddress y.1 j ∧
        x.2 i = y.2 j)
    (v : x.1.Vertex) :
    planeVertexLabel r x v = planeVertexLabel r y (f v) := by
  by_cases hv : v.1 = []
  · have hvroot : v = ⟨[], PlaneTree.isVertex_nil x.1⟩ := Subtype.ext hv
    have hfv : (f v).1 = [] := by
      rw [hvroot]
      simpa using congrArg Subtype.val hf.1
    simp [planeVertexLabel, hv, hfv]
  · let i := pointedPlaneIndexOfVertex v hv
    have hvi : pointedPlaneNonRootVertex x i = v := by
      apply Subtype.ext
      exact nonRootDfsAddress_pointedPlaneIndexOfVertex v hv
    obtain ⟨j, hjaddr, hjmark⟩ := hmarks i
    have hfvaddr : (f v).1 = nonRootDfsAddress y.1 j := by
      simpa [hvi] using hjaddr
    have hfvne : (f v).1 ≠ [] := by
      rw [hfvaddr]
      exact nonRootDfsAddress_ne_nil y.1 j
    have hidx : pointedPlaneIndexOfVertex (f v) hfvne = j := by
      apply nonRootDfsAddress_injective y.1
      rw [nonRootDfsAddress_pointedPlaneIndexOfVertex (f v) hfvne, hfvaddr]
    simp only [planeVertexLabel, dite_eq_right hv, dite_eq_right hfvne]
    change (x.2 i).2 = (y.2 (pointedPlaneIndexOfVertex (f v) hfvne)).2
    rw [hidx]
    exact congrArg Prod.snd hjmark

lemma image_treeVerticesWithLabel {r : VertexLabel} {x y : PointedPlaneRep (ℝ × VertexLabel)}
    (f : x.1.Vertex ≃ y.1.Vertex) (hf : IsRootedPlaneTreeIso f)
    (hmarks : ∀ i, ∃ j, (f (pointedPlaneNonRootVertex x i)).1 = nonRootDfsAddress y.1 j ∧
        x.2 i = y.2 j)
    (i : ℤ) :
    (treeVerticesWithLabel (planeVertexLabel r x) i).map ⟨f, f.injective⟩ =
      treeVerticesWithLabel (planeVertexLabel r y) i := by
  classical
  ext w
  constructor
  · intro hw
    rcases Finset.mem_map.mp hw with ⟨v, hv, rfl⟩
    unfold treeVerticesWithLabel at hv ⊢
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    have hlabel := planeVertexLabel_map_iso (r := r) f hf hmarks v
    change planeVertexLabel r y (f v) = some i
    rw [← hlabel]
    exact hv
  · intro hw
    refine Finset.mem_map.mpr ⟨f.symm w, ?_, f.apply_symm_apply w⟩
    unfold treeVerticesWithLabel at hw ⊢
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
    have hlabel := planeVertexLabel_map_iso (r := r) f hf hmarks (f.symm w)
    rw [f.apply_symm_apply w] at hlabel
    rw [hlabel]
    exact hw

lemma planeVertexDegree_map_iso {x y : PointedPlaneRep (ℝ × VertexLabel)}
    (f : x.1.Vertex ≃ y.1.Vertex) (hf : IsRootedPlaneTreeIso f) (v : x.1.Vertex) :
    planeVertexDegree x.1 v = planeVertexDegree y.1 (f v) := by
  classical
  unfold planeVertexDegree
  apply Finset.card_bij (fun w _ => f w)
  · intro w hw
    have hadj := (Finset.mem_filter.mp hw).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hf.2 v w).mp hadj⟩
  · intro a _ b _ hab
    exact f.injective hab
  · intro w hw
    have hadj := (Finset.mem_filter.mp hw).2
    refine ⟨f.symm w, ?_, f.apply_symm_apply w⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    exact (hf.2 v (f.symm w)).mpr (by simpa using hadj)

lemma vertexGraph_dist_map_iso {x y : PointedPlaneRep (ℝ × VertexLabel)}
    (f : x.1.Vertex ≃ y.1.Vertex) (hf : IsRootedPlaneTreeIso f) (u v : x.1.Vertex) :
    x.1.vertexGraph.dist u v = y.1.vertexGraph.dist (f u) (f v) := by
  let φ : x.1.vertexGraph ≃g y.1.vertexGraph := {
    toEquiv := f
    map_rel_iff' := by
      intro a b
      exact (hf.2 a b).symm }
  apply le_antisymm
  · obtain ⟨p, hp⟩ := y.1.vertexGraph_connected.exists_walk_length_eq_dist (f u) (f v)
    have hlen : (p.map φ.symm.toHom).length = y.1.vertexGraph.dist (f u) (f v) := by
      rw [SimpleGraph.Walk.length_map, hp]
    have hle := SimpleGraph.dist_le (p.map φ.symm.toHom)
    rw [hlen] at hle
    simpa [φ] using hle
  · obtain ⟨p, hp⟩ := x.1.vertexGraph_connected.exists_walk_length_eq_dist u v
    have hlen : (p.map φ.toHom).length = x.1.vertexGraph.dist u v := by
      rw [SimpleGraph.Walk.length_map, hp]
    have hle := SimpleGraph.dist_le (p.map φ.toHom)
    rw [hlen] at hle
    simpa [φ] using hle

lemma planeDegreeOfLabel_iso {r : VertexLabel} {x y : PointedPlaneRep (ℝ × VertexLabel)}
    (h : PointedPlaneRepIso x y) (i : ℤ) :
    planeDegreeOfLabel r x i = planeDegreeOfLabel r y i := by
  classical
  obtain ⟨f, hf, hmarks⟩ := h
  have himage := image_treeVerticesWithLabel (r := r) f hf hmarks i
  have hcard : (treeVerticesWithLabel (planeVertexLabel r x) i).card =
      (treeVerticesWithLabel (planeVertexLabel r y) i).card := by
    rw [← himage, Finset.card_map]
  unfold planeDegreeOfLabel treeDegreeOfLabel
  by_cases hx : (treeVerticesWithLabel (planeVertexLabel r x) i).card = 1
  · have hy : (treeVerticesWithLabel (planeVertexLabel r y) i).card = 1 := by
      rw [← hcard]; exact hx
    rw [dite_eq_left hx, dite_eq_left hy]
    let u := chooseOne (treeVerticesWithLabel (planeVertexLabel r x) i) hx
    let v := chooseOne (treeVerticesWithLabel (planeVertexLabel r y) i) hy
    have hux : u ∈ treeVerticesWithLabel (planeVertexLabel r x) i := by
      rw [treeVerticesWithLabel_eq_singleton _ _ hx]
      simp [u]
    have hfu : f u ∈ treeVerticesWithLabel (planeVertexLabel r y) i := by
      rw [← himage]
      exact Finset.mem_map.mpr ⟨u, hux, rfl⟩
    have hfuv : f u = v := by
      have hsing := treeVerticesWithLabel_eq_singleton (planeVertexLabel r y) i hy
      rw [hsing] at hfu
      simpa [v] using hfu
    change planeVertexDegree x.1 u = planeVertexDegree y.1 v
    rw [← hfuv]
    exact planeVertexDegree_map_iso f hf u
  · have hy : (treeVerticesWithLabel (planeVertexLabel r y) i).card ≠ 1 := by
      rw [← hcard]; exact hx
    rw [dite_eq_right hx, dite_eq_right hy]

lemma planeDistOfLabels_iso {r : VertexLabel} {x y : PointedPlaneRep (ℝ × VertexLabel)}
    (h : PointedPlaneRepIso x y) (i : ℤ) :
    planeDistOfLabels r x i = planeDistOfLabels r y i := by
  classical
  obtain ⟨f, hf, hmarks⟩ := h
  have himage1 := image_treeVerticesWithLabel (r := r) f hf hmarks i
  have himage2 := image_treeVerticesWithLabel (r := r) f hf hmarks (i + 1)
  have hcard1 : (treeVerticesWithLabel (planeVertexLabel r x) i).card =
      (treeVerticesWithLabel (planeVertexLabel r y) i).card := by
    rw [← himage1, Finset.card_map]
  have hcard2 : (treeVerticesWithLabel (planeVertexLabel r x) (i + 1)).card =
      (treeVerticesWithLabel (planeVertexLabel r y) (i + 1)).card := by
    rw [← himage2, Finset.card_map]
  unfold planeDistOfLabels treeDistOfLabels
  by_cases hx1 : (treeVerticesWithLabel (planeVertexLabel r x) i).card = 1
  · have hy1 : (treeVerticesWithLabel (planeVertexLabel r y) i).card = 1 := by
      rw [← hcard1]; exact hx1
    rw [dite_eq_left hx1, dite_eq_left hy1]
    by_cases hx2 : (treeVerticesWithLabel (planeVertexLabel r x) (i + 1)).card = 1
    · have hy2 : (treeVerticesWithLabel (planeVertexLabel r y) (i + 1)).card = 1 := by
        rw [← hcard2]; exact hx2
      rw [dite_eq_left hx2, dite_eq_left hy2]
      let u1 := chooseOne (treeVerticesWithLabel (planeVertexLabel r x) i) hx1
      let v1 := chooseOne (treeVerticesWithLabel (planeVertexLabel r y) i) hy1
      let u2 := chooseOne (treeVerticesWithLabel (planeVertexLabel r x) (i + 1)) hx2
      let v2 := chooseOne (treeVerticesWithLabel (planeVertexLabel r y) (i + 1)) hy2
      have hu1 : u1 ∈ treeVerticesWithLabel (planeVertexLabel r x) i := by
        rw [treeVerticesWithLabel_eq_singleton _ _ hx1]; simp [u1]
      have hu2 : u2 ∈ treeVerticesWithLabel (planeVertexLabel r x) (i + 1) := by
        rw [treeVerticesWithLabel_eq_singleton _ _ hx2]; simp [u2]
      have hfu1 : f u1 ∈ treeVerticesWithLabel (planeVertexLabel r y) i := by
        rw [← himage1]; exact Finset.mem_map.mpr ⟨u1, hu1, rfl⟩
      have hfu2 : f u2 ∈ treeVerticesWithLabel (planeVertexLabel r y) (i + 1) := by
        rw [← himage2]; exact Finset.mem_map.mpr ⟨u2, hu2, rfl⟩
      have hfu1v : f u1 = v1 := by
        have hsing := treeVerticesWithLabel_eq_singleton (planeVertexLabel r y) i hy1
        rw [hsing] at hfu1
        simpa [v1] using hfu1
      have hfu2v : f u2 = v2 := by
        have hsing := treeVerticesWithLabel_eq_singleton (planeVertexLabel r y) (i + 1) hy2
        rw [hsing] at hfu2
        simpa [v2] using hfu2
      change x.1.vertexGraph.dist u1 u2 = y.1.vertexGraph.dist v1 v2
      rw [← hfu1v, ← hfu2v]
      exact vertexGraph_dist_map_iso f hf u1 u2
    · have hy2 : (treeVerticesWithLabel (planeVertexLabel r y) (i + 1)).card ≠ 1 := by
        rw [← hcard2]; exact hx2
      rw [dite_eq_right hx2, dite_eq_right hy2]
  · have hy1 : (treeVerticesWithLabel (planeVertexLabel r y) i).card ≠ 1 := by
      rw [← hcard1]; exact hx1
    rw [dite_eq_right hx1, dite_eq_right hy1]

/-- The finite quotient lift of the degree of a vertex with a given label. -/
def evPlaneDegreeOfLabel (q : PointedEVPlaneTree) (i : ℤ) : ℕ :=
  Quotient.lift (fun x : PointedPlaneRep (ℝ × VertexLabel) => planeDegreeOfLabel q.1 x i)
    (by
      intro x y h
      exact planeDegreeOfLabel_iso h i)
    q.2

/-- The finite quotient lift of the distance between the vertices labelled `i` and `i + 1`. -/
def evPlaneDistOfLabels (q : PointedEVPlaneTree) (i : ℤ) : ℕ :=
  Quotient.lift (fun x : PointedPlaneRep (ℝ × VertexLabel) => planeDistOfLabels q.1 x i)
    (by
      intro x y h
      exact planeDistOfLabels_iso h i)
    q.2

lemma continuous_evPlaneDegreeOfLabel_fixed (r : VertexLabel) (i : ℤ) :
    Continuous fun q : PointedEdgeMarkedPlaneTree (ℝ × VertexLabel) =>
      evPlaneDegreeOfLabel (r, q) i := by
  exact continuous_quot_lift
    (r := fun x y : PointedPlaneRep (ℝ × VertexLabel) =>
      (pointedPlaneRepSetoid (ℝ × VertexLabel)).r x y)
    (f := fun x : PointedPlaneRep (ℝ × VertexLabel) => planeDegreeOfLabel r x i)
    (fun x y h => planeDegreeOfLabel_iso h i)
    (continuous_planeDegreeOfLabel_fixed r i)

lemma continuous_evPlaneDistOfLabels_fixed (r : VertexLabel) (i : ℤ) :
    Continuous fun q : PointedEdgeMarkedPlaneTree (ℝ × VertexLabel) =>
      evPlaneDistOfLabels (r, q) i := by
  exact continuous_quot_lift
    (r := fun x y : PointedPlaneRep (ℝ × VertexLabel) =>
      (pointedPlaneRepSetoid (ℝ × VertexLabel)).r x y)
    (f := fun x : PointedPlaneRep (ℝ × VertexLabel) => planeDistOfLabels r x i)
    (fun x y h => planeDistOfLabels_iso h i)
    (continuous_planeDistOfLabels_fixed r i)

lemma continuous_of_discrete_left {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    [DiscreteTopology X] {f : X × Y → Z}
    (hf : ∀ x, Continuous fun y => f (x, y)) : Continuous f := by
  refine ⟨?_⟩
  intro U hU
  have hset : f ⁻¹' U = ⋃ x : X, {x} ×ˢ ((fun y => f (x, y)) ⁻¹' U) := by
    ext ⟨x, y⟩
    simp
  rw [hset]
  exact isOpen_iUnion fun x => (isOpen_discrete {x}).prod ((hf x).isOpen_preimage U hU)

theorem continuous_evPlaneDegreeOfLabel (i : ℤ) :
    Continuous fun q : PointedEVPlaneTree => evPlaneDegreeOfLabel q i := by
  apply continuous_of_discrete_left
  intro r
  exact continuous_evPlaneDegreeOfLabel_fixed r i

theorem continuous_evPlaneDistOfLabels (i : ℤ) :
    Continuous fun q : PointedEVPlaneTree => evPlaneDistOfLabels q i := by
  apply continuous_of_discrete_left
  intro r
  exact continuous_evPlaneDistOfLabels_fixed r i


lemma isRootedPlaneTreeIso_symm {t s : PlaneTree} {f : t.Vertex ≃ s.Vertex}
    (hf : IsRootedPlaneTreeIso f) : IsRootedPlaneTreeIso f.symm := by
  refine ⟨?_, ?_⟩
  · exact f.symm_apply_eq.mpr hf.1.symm
  · intro u v
    have h := hf.2 (f.symm u) (f.symm v)
    simpa using h.symm

lemma pointedPlaneIso_marks_symm {x y : PointedPlaneRep (ℝ × VertexLabel)}
    (f : x.1.Vertex ≃ y.1.Vertex) (hf : IsRootedPlaneTreeIso f)
    (hmarks : ∀ i, ∃ j, (f (pointedPlaneNonRootVertex x i)).1 = nonRootDfsAddress y.1 j ∧
        x.2 i = y.2 j) :
    ∀ j, ∃ i, (f.symm (pointedPlaneNonRootVertex y j)).1 = nonRootDfsAddress x.1 i ∧
        y.2 j = x.2 i := by
  intro j
  let u := f.symm (pointedPlaneNonRootVertex y j)
  have hu_ne : u.1 ≠ [] := by
    intro hnil
    have hroot : u = ⟨[], PlaneTree.isVertex_nil x.1⟩ := Subtype.ext hnil
    have hfu : f u = ⟨[], PlaneTree.isVertex_nil y.1⟩ := by
      rw [hroot, hf.1]
    have hfy : f u = pointedPlaneNonRootVertex y j := f.apply_symm_apply _
    have hval := congrArg Subtype.val (hfy.symm.trans hfu)
    exact nonRootDfsAddress_ne_nil y.1 j (by simpa [pointedPlaneNonRootVertex] using hval)
  let i := pointedPlaneIndexOfVertex u hu_ne
  have hui : pointedPlaneNonRootVertex x i = u := by
    apply Subtype.ext
    exact nonRootDfsAddress_pointedPlaneIndexOfVertex u hu_ne
  obtain ⟨j', hj'addr, hj'mark⟩ := hmarks i
  have haddr : (f (pointedPlaneNonRootVertex x i)).1 = (pointedPlaneNonRootVertex y j).1 := by
    rw [hui]
    exact congrArg Subtype.val (f.apply_symm_apply _)
  have hjj : j' = j := by
    apply nonRootDfsAddress_injective y.1
    rw [← hj'addr, haddr]
    rfl
  subst hjj
  refine ⟨i, ?_, ?_⟩
  · simpa [i, u] using (nonRootDfsAddress_pointedPlaneIndexOfVertex u hu_ne).symm
  · exact hj'mark.symm

lemma pointedPlaneRepIso_symm {x y : PointedPlaneRep (ℝ × VertexLabel)}
    (h : PointedPlaneRepIso x y) : PointedPlaneRepIso y x := by
  obtain ⟨f, hf, hmarks⟩ := h
  refine ⟨f.symm, isRootedPlaneTreeIso_symm hf, ?_⟩
  exact pointedPlaneIso_marks_symm f hf hmarks

def planeGoodDeg (R : ℕ) (r : VertexLabel) (x : PointedPlaneRep (ℝ × VertexLabel)) (i : ℤ) : Prop :=
  ∃ u : x.1.Vertex, u.1.length ≤ R ∧ planeVertexLabel r x u = some i ∧
    (∀ v : x.1.Vertex, v.1.length ≤ R → planeVertexLabel r x v = some i → v = u) ∧
    (∀ w : x.1.Vertex, x.1.vertexGraph.Adj u w → w.1.length ≤ R)

def planeGoodDist (r : VertexLabel) (x : PointedPlaneRep (ℝ × VertexLabel)) (i : ℤ) : Prop :=
  (treeVerticesWithLabel (planeVertexLabel r x) i).card = 1 ∧
    (treeVerticesWithLabel (planeVertexLabel r x) (i + 1)).card = 1

lemma planeGoodDeg_of_iso {R : ℕ} {r : VertexLabel} {x y : PointedPlaneRep (ℝ × VertexLabel)}
    (h : PointedPlaneRepIso x y) (i : ℤ) :
    planeGoodDeg R r x i → planeGoodDeg R r y i := by
  obtain ⟨f, hf, hmarks⟩ := h
  rintro ⟨u, huR, hulab, huniq, hnbhd⟩
  refine ⟨f u, ?_, ?_, ?_, ?_⟩
  · rw [pointed_planeIso_length f hf.1 hf.2 u]
    exact huR
  · rw [← planeVertexLabel_map_iso (r := r) f hf hmarks u, hulab]
  · intro v hvR hvlab
    have hvx : (f.symm v).1.length ≤ R := by
      have hlen := pointed_planeIso_length f hf.1 hf.2 (f.symm v)
      rw [f.apply_symm_apply v] at hlen
      exact hlen.symm.trans_le hvR
    have hvxlab : planeVertexLabel r x (f.symm v) = some i := by
      have h := planeVertexLabel_map_iso (r := r) f hf hmarks (f.symm v)
      rw [f.apply_symm_apply v] at h
      rw [h]
      exact hvlab
    have heq : f.symm v = u := huniq (f.symm v) hvx hvxlab
    calc v = f (f.symm v) := (f.apply_symm_apply v).symm
      _ = f u := congrArg f heq
  · intro w hw
    have hwx : x.1.vertexGraph.Adj u (f.symm w) := by
      apply (hf.2 u (f.symm w)).mpr
      simpa using hw
    have hR := hnbhd (f.symm w) hwx
    have hlen := pointed_planeIso_length f hf.1 hf.2 (f.symm w)
    rw [f.apply_symm_apply w] at hlen
    exact hlen.trans_le hR

lemma planeGoodDeg_iso {R : ℕ} {r : VertexLabel} {x y : PointedPlaneRep (ℝ × VertexLabel)}
    (h : PointedPlaneRepIso x y) (i : ℤ) :
    planeGoodDeg R r x i ↔ planeGoodDeg R r y i :=
  ⟨planeGoodDeg_of_iso h i, planeGoodDeg_of_iso (pointedPlaneRepIso_symm h) i⟩

lemma planeGoodDist_iso {r : VertexLabel} {x y : PointedPlaneRep (ℝ × VertexLabel)}
    (h : PointedPlaneRepIso x y) (i : ℤ) :
    planeGoodDist r x i ↔ planeGoodDist r y i := by
  obtain ⟨f, hf, hmarks⟩ := h
  have himage1 := image_treeVerticesWithLabel (r := r) f hf hmarks i
  have himage2 := image_treeVerticesWithLabel (r := r) f hf hmarks (i + 1)
  have hcard1 : (treeVerticesWithLabel (planeVertexLabel r x) i).card =
      (treeVerticesWithLabel (planeVertexLabel r y) i).card := by
    rw [← himage1, Finset.card_map]
  have hcard2 : (treeVerticesWithLabel (planeVertexLabel r x) (i + 1)).card =
      (treeVerticesWithLabel (planeVertexLabel r y) (i + 1)).card := by
    rw [← himage2, Finset.card_map]
  unfold planeGoodDist
  rw [hcard1, hcard2]


lemma planeGoodDeg_depends_label (R : ℕ) (r : VertexLabel) (t : PlaneTree)
    (v : Fin (t.size - 1) → (ℝ × VertexLabel)) (i : ℤ) :
    planeGoodDeg R r ⟨t, v⟩ i ↔
      planeGoodDeg R r ⟨t, fun j => ((0 : ℝ), (v j).2)⟩ i := by
  unfold planeGoodDeg
  simp only [planeVertexLabel_depends_label]

lemma planeGoodDist_depends_label (r : VertexLabel) (t : PlaneTree)
    (v : Fin (t.size - 1) → (ℝ × VertexLabel)) (i : ℤ) :
    planeGoodDist r ⟨t, v⟩ i ↔
      planeGoodDist r ⟨t, fun j => ((0 : ℝ), (v j).2)⟩ i := by
  unfold planeGoodDist
  simp only [planeVertexLabel_depends_label]

/-- The finite quotient lift of the degree-good-radius predicate. -/
def evPlaneGoodDeg (R : ℕ) (q : PointedEVPlaneTree) (i : ℤ) : Prop :=
  Quotient.lift (fun x : PointedPlaneRep (ℝ × VertexLabel) => planeGoodDeg R q.1 x i)
    (by
      intro x y h
      exact propext (planeGoodDeg_iso h i))
    q.2

/-- The finite quotient lift of the distance-good-radius predicate. -/
def evPlaneGoodDist (q : PointedEVPlaneTree) (i : ℤ) : Prop :=
  Quotient.lift (fun x : PointedPlaneRep (ℝ × VertexLabel) => planeGoodDist q.1 x i)
    (by
      intro x y h
      exact propext (planeGoodDist_iso h i))
    q.2

/-- Boolean form of `evPlaneGoodDeg`. -/
def evPlaneGoodDegBool (R : ℕ) (q : PointedEVPlaneTree) (i : ℤ) : Bool := by
  classical
  exact Quotient.lift (fun x : PointedPlaneRep (ℝ × VertexLabel) =>
      decide (planeGoodDeg R q.1 x i))
    (by
      intro x y h
      exact decide_eq_decide.mpr (planeGoodDeg_iso h i))
    q.2

/-- Boolean form of `evPlaneGoodDist`. -/
def evPlaneGoodDistBool (q : PointedEVPlaneTree) (i : ℤ) : Bool := by
  classical
  exact Quotient.lift (fun x : PointedPlaneRep (ℝ × VertexLabel) =>
      decide (planeGoodDist q.1 x i))
    (by
      intro x y h
      exact decide_eq_decide.mpr (planeGoodDist_iso h i))
    q.2

lemma continuous_evPlaneGoodDegBool_fixed (R : ℕ) (r : VertexLabel) (i : ℤ) :
    Continuous fun q : PointedEdgeMarkedPlaneTree (ℝ × VertexLabel) =>
      evPlaneGoodDegBool R (r, q) i := by
  classical
  exact continuous_quot_lift
    (r := fun x y : PointedPlaneRep (ℝ × VertexLabel) =>
      (pointedPlaneRepSetoid (ℝ × VertexLabel)).r x y)
    (f := fun x : PointedPlaneRep (ℝ × VertexLabel) => decide (planeGoodDeg R r x i))
    (fun x y h => decide_eq_decide.mpr (planeGoodDeg_iso h i))
    (by
      apply continuous_sigma_iff.mpr
      intro t
      let lab : (Fin (t.size - 1) → (ℝ × VertexLabel)) → (Fin (t.size - 1) → VertexLabel) :=
        fun v j => (v j).2
      have hlab : Continuous lab := continuous_pi fun j => continuous_snd.comp (continuous_apply j)
      let g : (Fin (t.size - 1) → VertexLabel) → Bool := fun z =>
        decide (planeGoodDeg R r ⟨t, fun j => ((0 : ℝ), z j)⟩ i)
      have hg : Continuous g := continuous_of_discreteTopology
      have hcomp : Continuous (g ∘ lab) := hg.comp hlab
      convert hcomp using 1
      funext v
      simp only [Function.comp_apply, g, lab]
      exact decide_eq_decide.mpr (planeGoodDeg_depends_label R r t v i))

lemma continuous_evPlaneGoodDistBool_fixed (r : VertexLabel) (i : ℤ) :
    Continuous fun q : PointedEdgeMarkedPlaneTree (ℝ × VertexLabel) =>
      evPlaneGoodDistBool (r, q) i := by
  classical
  exact continuous_quot_lift
    (r := fun x y : PointedPlaneRep (ℝ × VertexLabel) =>
      (pointedPlaneRepSetoid (ℝ × VertexLabel)).r x y)
    (f := fun x : PointedPlaneRep (ℝ × VertexLabel) => decide (planeGoodDist r x i))
    (fun x y h => decide_eq_decide.mpr (planeGoodDist_iso h i))
    (by
      apply continuous_sigma_iff.mpr
      intro t
      let lab : (Fin (t.size - 1) → (ℝ × VertexLabel)) → (Fin (t.size - 1) → VertexLabel) :=
        fun v j => (v j).2
      have hlab : Continuous lab := continuous_pi fun j => continuous_snd.comp (continuous_apply j)
      let g : (Fin (t.size - 1) → VertexLabel) → Bool := fun z =>
        decide (planeGoodDist r ⟨t, fun j => ((0 : ℝ), z j)⟩ i)
      have hg : Continuous g := continuous_of_discreteTopology
      have hcomp : Continuous (g ∘ lab) := hg.comp hlab
      convert hcomp using 1
      funext v
      simp only [Function.comp_apply, g, lab]
      exact decide_eq_decide.mpr (planeGoodDist_depends_label r t v i))

theorem continuous_evPlaneGoodDegBool (R : ℕ) (i : ℤ) :
    Continuous fun q : PointedEVPlaneTree => evPlaneGoodDegBool R q i := by
  apply continuous_of_discrete_left
  intro r
  exact continuous_evPlaneGoodDegBool_fixed R r i

theorem continuous_evPlaneGoodDistBool (i : ℤ) :
    Continuous fun q : PointedEVPlaneTree => evPlaneGoodDistBool q i := by
  apply continuous_of_discrete_left
  intro r
  exact continuous_evPlaneGoodDistBool_fixed r i

lemma evPlaneGoodDeg_iff_bool (R : ℕ) (q : PointedEVPlaneTree) (i : ℤ) :
    evPlaneGoodDeg R q i ↔ evPlaneGoodDegBool R q i = true := by
  classical
  obtain ⟨r, q0⟩ := q
  refine Quotient.inductionOn q0 ?_
  intro x
  change planeGoodDeg R r x i ↔ decide (planeGoodDeg R r x i) = true
  by_cases h : planeGoodDeg R r x i <;> simp [h]

lemma evPlaneGoodDist_iff_bool (q : PointedEVPlaneTree) (i : ℤ) :
    evPlaneGoodDist q i ↔ evPlaneGoodDistBool q i = true := by
  classical
  obtain ⟨r, q0⟩ := q
  refine Quotient.inductionOn q0 ?_
  intro x
  change planeGoodDist r x i ↔ decide (planeGoodDist r x i) = true
  by_cases h : planeGoodDist r x i <;> simp [h]

end

end MinimalFactorizationTrajectories.Proofs.Corollary12.PartI

