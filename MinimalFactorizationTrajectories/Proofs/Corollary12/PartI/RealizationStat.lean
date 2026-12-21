/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import MinimalFactorizationTrajectories.Proofs.Corollary12.PartI.FiniteStat
public import MinimalFactorizationTrajectories.Proofs.Corollary12.PartI.WalkDistance
public import MinimalFactorizationTrajectories.Proofs.Corollary12.PartI.SignedArith
public import MinimalFactorizationTrajectories.Proofs.Corollary29
public import MinimalFactorizationTrajectories.Proofs.Corollary32

/-!
# Statistics of the realization tree of a factorization

The finite plane representation of a factorization is compared with its transposition graph and
with the signed EVs of `signedTree`.
-/

@[expose] public section

open BGW BGW.LocallyFinite BGW.Spine
open MinimalFactorizationTrajectories
open MinimalFactorizationTrajectories.Proofs.Lemma26
open MinimalFactorizationTrajectories.Proofs.Lemma28
open SimpleGraph

namespace MinimalFactorizationTrajectories.Proofs.Corollary12.PartI

noncomputable section

variable {n : ℕ}

/-! ### Finite plane trees and their parent graphs -/

lemma dropLast_map_succ (u : List ℕ) :
    (u.map Nat.succ).dropLast = u.dropLast.map Nat.succ := by
  rcases List.eq_nil_or_concat u with rfl | ⟨l, a, rfl⟩
  · rfl
  · simp

lemma dropLast_eq_iff_exists_append_singleton {u v : List ℕ} :
    (u ≠ [] ∧ u.dropLast = v) ↔ ∃ i, u = v ++ [i] := by
  constructor
  · rintro ⟨hne, hdrop⟩
    refine ⟨u.getLast hne, ?_⟩
    rw [← hdrop]
    exact (List.dropLast_append_getLast hne).symm
  · rintro ⟨i, rfl⟩
    exact ⟨by simp, List.dropLast_concat⟩

lemma positiveAddress_ne_nil_iff (u : List ℕ) :
    PlaneTree.positiveAddress u ≠ [] ↔ u ≠ [] := by
  simp [PlaneTree.positiveAddress]

lemma positiveAddress_dropLast_eq_iff (u v : List ℕ) :
    (PlaneTree.positiveAddress u).dropLast = PlaneTree.positiveAddress v ↔ u.dropLast = v := by
  unfold PlaneTree.positiveAddress
  rw [dropLast_map_succ]
  constructor
  · intro h
    exact (List.map_injective_iff.mpr Nat.succ_injective) h
  · intro h; rw [h]

/-- Transport a finite vertex to the corresponding present address of its locally finite tree. -/
def planeToPresent (t : PlaneTree) (v : t.Vertex) :
    {u : Address // Present t.toLocallyFinite u} :=
  ⟨PlaneTree.positiveAddress v.1, (PlaneTree.present_toLocallyFinite t v.1).mpr v.2⟩

/-- The canonical equivalence between the vertices of a finite plane tree and the present
addresses of its locally finite realization. -/
noncomputable def planePresentEquiv (t : PlaneTree) :
    t.Vertex ≃ {u : Address // Present t.toLocallyFinite u} where
  toFun := planeToPresent t
  invFun u :=
    let v := Classical.choose (PlaneTree.exists_positiveAddress_of_present u.2)
    have hv : PlaneTree.positiveAddress v = u.1 := Classical.choose_spec
      (PlaneTree.exists_positiveAddress_of_present u.2)
    ⟨v, by
      rw [← (PlaneTree.present_toLocallyFinite t v), hv]
      exact u.2⟩
  left_inv v := by
    apply Subtype.ext
    let w := Classical.choose (PlaneTree.exists_positiveAddress_of_present
      (planeToPresent t v).2)
    have hw : PlaneTree.positiveAddress w = PlaneTree.positiveAddress v.1 :=
      Classical.choose_spec (PlaneTree.exists_positiveAddress_of_present
        (planeToPresent t v).2)
    exact (List.map_injective_iff.mpr Nat.succ_injective) hw
  right_inv u := by
    apply Subtype.ext
    exact Classical.choose_spec (PlaneTree.exists_positiveAddress_of_present u.2)

lemma pointedParentGraph_adj_iff (T : Tree) (u v : {u : Address // Present T u}) :
    (pointedParentGraph T).Adj u v ↔ u ≠ v ∧ TreeAdjacent T u.1 v.1 := by
  rw [pointedParentGraph, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨hne, h | h⟩
    · exact ⟨hne, h⟩
    · exact ⟨hne, ⟨h.2.1, h.1, h.2.2.symm⟩⟩
  · rintro ⟨hne, h⟩
    exact ⟨hne, Or.inl h⟩

lemma planeToPresent_adj_iff (t : PlaneTree) (v w : t.Vertex) :
    t.vertexGraph.Adj v w ↔
      (pointedParentGraph t.toLocallyFinite).Adj (planeToPresent t v) (planeToPresent t w) := by
  rw [pointedParentGraph_adj_iff, PlaneTree.vertexGraph_adj_iff]
  have hne_iff : planeToPresent t v ≠ planeToPresent t w ↔ v ≠ w := by
    constructor
    · intro h heq
      apply h
      subst heq
      rfl
    · intro h heq
      apply h
      exact Subtype.ext ((List.map_injective_iff.mpr Nat.succ_injective)
        (congrArg Subtype.val heq))
  have htl_iff : TreeAdjacent t.toLocallyFinite (planeToPresent t v).1 (planeToPresent t w).1 ↔
      (∃ i, w.1 = v.1 ++ [i]) ∨ ∃ i, v.1 = w.1 ++ [i] := by
    unfold TreeAdjacent planeToPresent
    simp only [PlaneTree.present_toLocallyFinite, v.2, w.2, true_and]
    rw [positiveAddress_ne_nil_iff, positiveAddress_ne_nil_iff,
      positiveAddress_dropLast_eq_iff, positiveAddress_dropLast_eq_iff]
    rw [or_comm]
    rw [← dropLast_eq_iff_exists_append_singleton (u := v.1) (v := w.1),
      ← dropLast_eq_iff_exists_append_singleton (u := w.1) (v := v.1)]
  rw [hne_iff, htl_iff]

lemma simpleGraph_dist_eq_of_equiv {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : V ≃ W) (hadj : ∀ u v, G.Adj u v ↔ H.Adj (e u) (e v))
    (hG : G.Connected) (hH : H.Connected) (u v : V) :
    G.dist u v = H.dist (e u) (e v) := by
  let φ : G ≃g H := { toEquiv := e, map_rel_iff' := by intro a b; exact (hadj a b).symm }
  apply le_antisymm
  · obtain ⟨p, hp⟩ := hH.exists_walk_length_eq_dist (e u) (e v)
    have hlen : (p.map φ.symm.toHom).length = H.dist (e u) (e v) := by
      rw [SimpleGraph.Walk.length_map, hp]
    have hle := SimpleGraph.dist_le (p.map φ.symm.toHom)
    rw [hlen] at hle
    simpa [φ] using hle
  · obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist u v
    have hlen : (p.map φ.toHom).length = G.dist u v := by
      rw [SimpleGraph.Walk.length_map, hp]
    have hle := SimpleGraph.dist_le (p.map φ.toHom)
    rw [hlen] at hle
    simpa [φ] using hle

lemma planePresentEquiv_adj (t : PlaneTree) (v w : t.Vertex) :
    t.vertexGraph.Adj v w ↔
      (pointedParentGraph t.toLocallyFinite).Adj (planePresentEquiv t v) (planePresentEquiv t w) := by
  change t.vertexGraph.Adj v w ↔
    (pointedParentGraph t.toLocallyFinite).Adj (planeToPresent t v) (planeToPresent t w)
  exact planeToPresent_adj_iff t v w

lemma pointedParentGraph_connected (t : PlaneTree) :
    (pointedParentGraph t.toLocallyFinite).Connected := by
  let φ : t.vertexGraph ≃g pointedParentGraph t.toLocallyFinite :=
    { toEquiv := planePresentEquiv t
      map_rel_iff' := by intro a b; exact (planePresentEquiv_adj t a b).symm }
  exact (SimpleGraph.Iso.connected_iff φ).mp (PlaneTree.vertexGraph_connected t)

lemma dist_plane_eq_pointedParentGraph (t : PlaneTree) (v w : t.Vertex) :
    t.vertexGraph.dist v w =
      (pointedParentGraph t.toLocallyFinite).dist (planePresentEquiv t v) (planePresentEquiv t w) :=
  simpleGraph_dist_eq_of_equiv (planePresentEquiv t) (planePresentEquiv_adj t)
    (PlaneTree.vertexGraph_connected t) (pointedParentGraph_connected t) v w

/-! ### The realization tree and the factorization graph -/

lemma pointAt_presentPointEquiv (hn : 1 ≤ n) (F : Factorization n)
    (u : {u : Address // Present (realizationTree F) u}) :
    pointAt F u.1 = some (presentPointEquiv hn F u) :=
  Classical.choose_spec (pointAt_exists_of_present hn F u.2)

lemma presentPointEquiv_adj (F : Factorization n) (hn : 2 ≤ n)
    (u v : {u : Address // Present (realizationTree F) u}) :
    (pointedParentGraph (realizationTree F)).Adj u v ↔
      (factorizationGraph F).Adj (presentPointEquiv (by omega) F u)
        (presentPointEquiv (by omega) F v) := by
  rw [pointedParentGraph_adj_iff]
  have htl := treeAdjacent_realization_iff F hn
    (pointAt_presentPointEquiv (by omega) F u)
    (pointAt_presentPointEquiv (by omega) F v)
  have hne : u ≠ v ↔ presentPointEquiv (by omega) F u ≠ presentPointEquiv (by omega) F v := by
    constructor
    · intro h heq
      apply h
      exact (presentPointEquiv (by omega) F).injective heq
    · intro h heq
      apply h
      rw [heq]
  rw [hne, htl]
  constructor
  · rintro ⟨_, hadj⟩; exact hadj
  · intro hadj
    exact ⟨fun heq => hadj.ne (by rw [heq]), hadj⟩

lemma pointedParentGraph_realization_connected (F : Factorization n) (hn : 2 ≤ n) :
    (pointedParentGraph (realizationTree F)).Connected := by
  let φ : (factorizationGraph F) ≃g pointedParentGraph (realizationTree F) :=
    { toEquiv := (presentPointEquiv (by omega) F).symm
      map_rel_iff' := by
        intro a b
        simpa using (presentPointEquiv_adj F hn
          ((presentPointEquiv (by omega) F).symm a)
          ((presentPointEquiv (by omega) F).symm b)) }
  have hconn : (factorizationGraph F).Connected :=
    (Proofs.Lemma26.factorizationGraph_isTree (by omega) F).connected
  exact (SimpleGraph.Iso.connected_iff φ).mp hconn

lemma dist_pointedParentGraph_realization (F : Factorization n) (hn : 2 ≤ n)
    (u v : {u : Address // Present (realizationTree F) u}) :
    (pointedParentGraph (realizationTree F)).dist u v =
      (factorizationGraph F).dist (presentPointEquiv (by omega) F u)
        (presentPointEquiv (by omega) F v) :=
  simpleGraph_dist_eq_of_equiv (presentPointEquiv (by omega) F) (presentPointEquiv_adj F hn)
    (pointedParentGraph_realization_connected F hn)
    ((Proofs.Lemma26.factorizationGraph_isTree (by omega) F).connected) u v

def subtypeTreeEquiv {T S : Tree} (h : T = S) :
    {u : Address // Present T u} ≃ {u : Address // Present S u} where
  toFun u := ⟨u.1, h ▸ u.2⟩
  invFun u := ⟨u.1, h.symm ▸ u.2⟩
  left_inv u := by apply Subtype.ext; rfl
  right_inv u := by apply Subtype.ext; rfl

lemma pointedParentGraph_adj_subtypeTreeEquiv {T S : Tree} (h : T = S)
    (u v : {u : Address // Present T u}) :
    (pointedParentGraph T).Adj u v ↔
      (pointedParentGraph S).Adj (subtypeTreeEquiv h u) (subtypeTreeEquiv h v) := by
  cases h
  simp [subtypeTreeEquiv]

/-- The vertices of a depth-`R` truncation of the realization tree, identified with the points
`Fin n`. -/
noncomputable def truncPointEquiv (F : Factorization n) (hn : 2 ≤ n) (R : ℕ)
    (hT : (truncate R (realizationTree F)).toLocallyFinite = realizationTree F) :
    (truncate R (realizationTree F)).Vertex ≃ Fin n :=
  (planePresentEquiv _).trans ((subtypeTreeEquiv hT).trans (presentPointEquiv (by omega) F))

lemma truncPointEquiv_adj (F : Factorization n) (hn : 2 ≤ n) (R : ℕ)
    (hT : (truncate R (realizationTree F)).toLocallyFinite = realizationTree F)
    (v w : (truncate R (realizationTree F)).Vertex) :
    (truncate R (realizationTree F)).vertexGraph.Adj v w ↔
      (factorizationGraph F).Adj (truncPointEquiv F hn R hT v) (truncPointEquiv F hn R hT w) := by
  rw [planePresentEquiv_adj]
  rw [pointedParentGraph_adj_subtypeTreeEquiv hT]
  exact presentPointEquiv_adj F hn _ _

lemma dist_planeTrunc_eq_factorizationGraph (F : Factorization n) (hn : 2 ≤ n) (R : ℕ)
    (hT : (truncate R (realizationTree F)).toLocallyFinite = realizationTree F)
    (v w : (truncate R (realizationTree F)).Vertex) :
    (truncate R (realizationTree F)).vertexGraph.dist v w =
      (factorizationGraph F).dist (truncPointEquiv F hn R hT v) (truncPointEquiv F hn R hT w) :=
  simpleGraph_dist_eq_of_equiv (truncPointEquiv F hn R hT) (truncPointEquiv_adj F hn R hT)
    (PlaneTree.vertexGraph_connected _)
    ((Proofs.Lemma26.factorizationGraph_isTree (by omega) F).connected) v w

/-! ### Labels and degrees on the signed truncation -/

lemma planeVertexLabel_markedTruncate (F : Factorization n) (c : ℝ) (R : ℕ)
    (v : (truncate R (realizationTree F)).Vertex) :
    planeVertexLabel (addressLabel F signedLabel [])
      ⟨truncate R (realizationTree F),
        planeEdgeMarkVector (truncate R (realizationTree F))
          (fun u => (realizationMarks F c (PlaneTree.positiveAddress u),
            if PlaneTree.positiveAddress u = [] then none else
              addressLabel F signedLabel (PlaneTree.positiveAddress u)))⟩ v
    = addressLabel F signedLabel (PlaneTree.positiveAddress v.1) := by
  unfold planeVertexLabel
  by_cases hv : v.1 = []
  · simp [hv]
  · simp only [dite_eq_right hv]
    unfold planeEdgeMarkVector
    rw [nonRootDfsAddress_pointedPlaneIndexOfVertex v hv]
    have hpos : PlaneTree.positiveAddress v.1 ≠ [] := by
      intro h
      apply hv
      exact List.map_eq_nil_iff.mp h
    simp [hpos]

lemma pointedEVTruncate_signedTree (F : Factorization n) (c : ℝ) (R : ℕ) :
    pointedEVTruncate R (signedTree F c) =
      (addressLabel F signedLabel [],
        pointedPlaneShape (markedTruncate R
          (realizationTree F, fun u => (realizationMarks F c u,
            if u = [] then none else addressLabel F signedLabel u)))) := by
  unfold signedTree realization pointedEVShape
  rw [pointedEVTruncate_mk]
  rfl

lemma evPlaneDegreeOfLabel_signedTree_trunc (F : Factorization n) (c : ℝ) (R : ℕ) (i : ℤ) :
    evPlaneDegreeOfLabel (pointedEVTruncate R (signedTree F c)) i =
      planeDegreeOfLabel (addressLabel F signedLabel [])
        ⟨truncate R (realizationTree F),
          planeEdgeMarkVector (truncate R (realizationTree F))
            (fun u => (realizationMarks F c (PlaneTree.positiveAddress u),
              if PlaneTree.positiveAddress u = [] then none else
                addressLabel F signedLabel (PlaneTree.positiveAddress u)))⟩ i := by
  unfold evPlaneDegreeOfLabel
  rw [pointedEVTruncate_signedTree]
  rfl

lemma evPlaneDistOfLabels_signedTree_trunc (F : Factorization n) (c : ℝ) (R : ℕ) (i : ℤ) :
    evPlaneDistOfLabels (pointedEVTruncate R (signedTree F c)) i =
      planeDistOfLabels (addressLabel F signedLabel [])
        ⟨truncate R (realizationTree F),
          planeEdgeMarkVector (truncate R (realizationTree F))
            (fun u => (realizationMarks F c (PlaneTree.positiveAddress u),
              if PlaneTree.positiveAddress u = [] then none else
                addressLabel F signedLabel (PlaneTree.positiveAddress u)))⟩ i := by
  unfold evPlaneDistOfLabels
  rw [pointedEVTruncate_signedTree]
  rfl

/-- The finite vertex corresponding to the realization address of `a`. -/
noncomputable def truncVertexOfAddress (F : Factorization n) (hn : 2 ≤ n) (R : ℕ) (a : Fin n)
    (h : (addressOf F hn a).length ≤ R) : (truncate R (realizationTree F)).Vertex :=
  let v := Classical.choose (PlaneTree.exists_positiveAddress_of_present (present_addressOf F hn a))
  have hv : PlaneTree.positiveAddress v = addressOf F hn a := Classical.choose_spec
    (PlaneTree.exists_positiveAddress_of_present (present_addressOf F hn a))
  ⟨v, (pointed_isVertex_truncate_iff (realizationTree F) R v).mpr
    ⟨by rw [hv]; exact present_addressOf F hn a, by
      have hlen : v.length = (addressOf F hn a).length := by
        simpa [PlaneTree.positiveAddress] using congrArg List.length hv
      exact hlen.trans_le h⟩⟩

lemma positiveAddress_truncVertexOfAddress (F : Factorization n) (hn : 2 ≤ n) (R : ℕ) (a : Fin n)
    (h : (addressOf F hn a).length ≤ R) :
    PlaneTree.positiveAddress (truncVertexOfAddress F hn R a h).1 = addressOf F hn a := by
  classical
  unfold truncVertexOfAddress
  exact Classical.choose_spec (PlaneTree.exists_positiveAddress_of_present (present_addressOf F hn a))

lemma planeVertexLabel_truncVertexOfAddress (F : Factorization n) (c : ℝ) (hn : 2 ≤ n) (R : ℕ)
    (a : Fin n) (h : (addressOf F hn a).length ≤ R) :
    planeVertexLabel (addressLabel F signedLabel [])
      ⟨truncate R (realizationTree F),
        planeEdgeMarkVector (truncate R (realizationTree F))
          (fun u => (realizationMarks F c (PlaneTree.positiveAddress u),
            if PlaneTree.positiveAddress u = [] then none else
              addressLabel F signedLabel (PlaneTree.positiveAddress u)))⟩
      (truncVertexOfAddress F hn R a h)
    = some (signedLabel a) := by
  rw [planeVertexLabel_markedTruncate, positiveAddress_truncVertexOfAddress]
  simp [addressLabel, pointAt_addressOf]
  rfl

lemma truncVertexOfAddress_eq_of_planeVertexLabel_eq (F : Factorization n) (c : ℝ) (hn : 2 ≤ n)
    (R : ℕ) (a : Fin n) (h : (addressOf F hn a).length ≤ R) (i : ℤ)
    (ha : signedLabel a = i) (v : (truncate R (realizationTree F)).Vertex)
    (hv : planeVertexLabel (addressLabel F signedLabel [])
      ⟨truncate R (realizationTree F),
        planeEdgeMarkVector (truncate R (realizationTree F))
          (fun u => (realizationMarks F c (PlaneTree.positiveAddress u),
            if PlaneTree.positiveAddress u = [] then none else
              addressLabel F signedLabel (PlaneTree.positiveAddress u)))⟩ v = some i) :
    v = truncVertexOfAddress F hn R a h := by
  have hlab := planeVertexLabel_markedTruncate F c R v
  rw [hv] at hlab
  unfold addressLabel at hlab
  cases hpt : pointAt F (PlaneTree.positiveAddress v.1) with
  | none => simp [hpt] at hlab
  | some b =>
    simp [hpt] at hlab
    have hlab' : signedLabel b = i := Option.some.inj hlab.symm
    have hb : b = a :=
      @signedLabel_injective n ⟨by omega⟩ (by omega) b a (hlab'.trans ha.symm)
    have haddr : PlaneTree.positiveAddress v.1 = addressOf F hn a := by
      have h := addressOf_pointAt F hn hpt
      rw [hb] at h
      exact h
    have hposv : PlaneTree.positiveAddress v.1 =
        PlaneTree.positiveAddress (truncVertexOfAddress F hn R a h).1 := by
      rw [haddr, positiveAddress_truncVertexOfAddress]
    apply Subtype.ext
    exact (List.map_injective_iff.mpr Nat.succ_injective) hposv

lemma chooseOne_mem {α : Type*} {s : Finset α} (h : s.card = 1) : chooseOne s h ∈ s := by
  change Classical.choose (Finset.card_eq_one.mp h) ∈ s
  by_contra hnot
  have hspec := Classical.choose_spec (Finset.card_eq_one.mp h)
  have hne : s.Nonempty := Finset.card_pos.mp (by omega)
  rcases hne with ⟨x, hx⟩
  have hx0 : x ∈ s := hx
  rw [hspec] at hx
  have hx_eq : x = Classical.choose (Finset.card_eq_one.mp h) :=
    Finset.mem_singleton.mp hx
  have hc : Classical.choose (Finset.card_eq_one.mp h) ∈ s := by
    rw [← hx_eq]; exact hx0
  exact hnot hc

lemma chooseOne_eq_of_eq_singleton {α : Type*} {s : Finset α} (h : s.card = 1) {a : α}
    (hs : s = {a}) : chooseOne s h = a :=
  (Finset.card_eq_one_iff_existsUnique.mp h).unique (chooseOne_mem h) (by rw [hs]; simp)

lemma planeDegreeOfLabel_eq_planeVertexDegree_of_unique (r : VertexLabel)
    (x : PointedPlaneRep (ℝ × VertexLabel)) (i : ℤ) (v : x.1.Vertex)
    (hv : planeVertexLabel r x v = some i)
    (huniq : ∀ w, planeVertexLabel r x w = some i → w = v) :
    planeDegreeOfLabel r x i = planeVertexDegree x.1 v := by
  classical
  have hset : treeVerticesWithLabel (planeVertexLabel r x) i = {v} := by
    ext w
    unfold treeVerticesWithLabel
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨huniq w, fun hw => hw ▸ hv⟩
  have hcard : (treeVerticesWithLabel (planeVertexLabel r x) i).card = 1 := by
    rw [hset]; simp
  unfold planeDegreeOfLabel treeDegreeOfLabel
  rw [dite_eq_left hcard]
  rw [chooseOne_eq_of_eq_singleton hcard hset]

lemma planeDistOfLabels_eq_dist_of_unique (r : VertexLabel)
    (x : PointedPlaneRep (ℝ × VertexLabel)) (i : ℤ) (v w : x.1.Vertex)
    (hv : planeVertexLabel r x v = some i)
    (huniq : ∀ u, planeVertexLabel r x u = some i → u = v)
    (hw : planeVertexLabel r x w = some (i + 1))
    (huniqw : ∀ u, planeVertexLabel r x u = some (i + 1) → u = w) :
    planeDistOfLabels r x i = x.1.vertexGraph.dist v w := by
  classical
  have hset1 : treeVerticesWithLabel (planeVertexLabel r x) i = {v} := by
    ext u
    unfold treeVerticesWithLabel
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨huniq u, fun hu => hu ▸ hv⟩
  have hset2 : treeVerticesWithLabel (planeVertexLabel r x) (i + 1) = {w} := by
    ext u
    unfold treeVerticesWithLabel
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨huniqw u, fun hu => hu ▸ hw⟩
  have hcard1 : (treeVerticesWithLabel (planeVertexLabel r x) i).card = 1 := by
    rw [hset1]; simp
  have hcard2 : (treeVerticesWithLabel (planeVertexLabel r x) (i + 1)).card = 1 := by
    rw [hset2]; simp
  unfold planeDistOfLabels treeDistOfLabels
  rw [dite_eq_left hcard1, dite_eq_left hcard2]
  rw [chooseOne_eq_of_eq_singleton hcard1 hset1,
    chooseOne_eq_of_eq_singleton hcard2 hset2]

lemma card_planeVertexDegree_eq_graphNeighbours (F : Factorization n) (hn : 2 ≤ n) (R : ℕ)
    (hT : (truncate R (realizationTree F)).toLocallyFinite = realizationTree F)
    (v : (truncate R (realizationTree F)).Vertex) :
    planeVertexDegree (truncate R (realizationTree F)) v =
      (Proofs.Corollary32.graphNeighbours F (truncPointEquiv F hn R hT v)).card := by
  classical
  unfold planeVertexDegree Proofs.Corollary32.graphNeighbours
  apply Finset.card_bij (fun w _ => truncPointEquiv F hn R hT w)
  · intro w hw
    have hadj := (Finset.mem_filter.mp hw).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (truncPointEquiv_adj F hn R hT v w).mp hadj⟩
  · intro a _ b _ hab
    exact (truncPointEquiv F hn R hT).injective hab
  · intro b hb
    have hadj := (Finset.mem_filter.mp hb).2
    refine ⟨(truncPointEquiv F hn R hT).symm b, ?_, by simp⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    exact (truncPointEquiv_adj F hn R hT v ((truncPointEquiv F hn R hT).symm b)).mpr
      (by simpa using hadj)

lemma card_graphNeighbours_eq_transpositionTimes (hn : 1 ≤ n) (F : Factorization n)
    (a : Fin n) :
    (Proofs.Corollary32.graphNeighbours F a).card = (transpositionTimes F a).card := by
  classical
  rw [Proofs.Corollary32.transpositionTimes_eq_image_edgeTime hn F a]
  refine (Finset.card_image_of_injOn ?_).symm
  intro b hb c hc hbc
  have hb' := (Proofs.Corollary32.mem_graphNeighbours F a b).mp hb
  have hc' := (Proofs.Corollary32.mem_graphNeighbours F a c).mp hc
  have htb := Proofs.Lemma26.edgeTime_mem hn F hb'
  have htc := Proofs.Lemma26.edgeTime_mem hn F hc'
  have hswap : Equiv.swap a b = Equiv.swap a c := by
    rw [← htb.2.2, ← htc.2.2, hbc]
  have happ := congrArg (fun τ : Equiv.Perm (Fin n) => τ a) hswap
  simpa using happ

/-! ### The graph metric of present addresses -/

lemma present_of_prefix {T : Tree} {u v : Address} (hv : Present T v) (hu : u <+: v) :
    Present T u := by
  induction u generalizing T v with
  | nil => trivial
  | cons a u ih =>
      cases v with
      | nil => simp at hu
      | cons b v =>
          rw [List.cons_prefix_cons] at hu
          obtain ⟨rfl, huv⟩ := hu
          rw [Present] at hv
          exact ⟨hv.1, hv.2.1, ih hv.2.2 huv⟩

lemma graphDist_adj_le {T : Tree} (x y : {u : Address // Present T u})
    (h : (pointedParentGraph T).Adj x y) : PlaneTree.graphDist x.1 y.1 ≤ 1 := by
  rw [pointedParentGraph_adj_iff] at h
  obtain ⟨_, htl⟩ := h
  rcases htl.2.2 with ⟨hxne, hdrop⟩ | ⟨hyne, hdrop⟩
  · rw [← hdrop, PlaneTree.graphDist_comm, PlaneTree.graphDist_dropLast _ hxne]
  · rw [← hdrop, PlaneTree.graphDist_dropLast _ hyne]

lemma graphDist_le_walk_length {T : Tree} (u v : {u : Address // Present T u})
    (p : (pointedParentGraph T).Walk u v) :
    PlaneTree.graphDist u.1 v.1 ≤ p.length := by
  induction p with
  | nil => simp
  | @cons a b c hadj p ih =>
      rw [SimpleGraph.Walk.length_cons]
      calc PlaneTree.graphDist a.1 c.1
          ≤ PlaneTree.graphDist a.1 b.1 + PlaneTree.graphDist b.1 c.1 :=
            PlaneTree.graphDist_triangle _ _ _
        _ ≤ 1 + p.length := Nat.add_le_add (graphDist_adj_le a b hadj) ih
        _ = p.length + 1 := Nat.add_comm _ _

lemma exists_walk_to_prefix {T : Tree} (u0 w0 : Address) (hu : Present T u0) (h : w0 <+: u0) :
    ∃ p : (pointedParentGraph T).Walk ⟨u0, hu⟩ ⟨w0, present_of_prefix hu h⟩,
      p.length = u0.length - w0.length := by
  induction u0 using List.reverseRecOn generalizing w0 with
  | nil =>
      have hw0 : w0 = [] := List.prefix_nil.mp h
      subst hw0
      exact ⟨SimpleGraph.Walk.nil, rfl⟩
  | append_singleton l a ih =>
      by_cases hww : w0 = l ++ [a]
      · subst hww
        refine ⟨(SimpleGraph.Walk.nil : (pointedParentGraph T).Walk
          ⟨l ++ [a], hu⟩ ⟨l ++ [a], hu⟩).copy rfl (Subtype.ext rfl), ?_⟩
        simp
      · have hwl : w0 <+: l := by
          rcases h with ⟨s, hs⟩
          cases s with
          | nil =>
              exfalso
              apply hww
              simpa using hs
          | cons c s =>
              refine ⟨(c :: s).dropLast, ?_⟩
              have hd := congrArg List.dropLast hs
              rw [List.dropLast_append_of_ne_nil (by simp), List.dropLast_concat] at hd
              exact hd
        have hpres_l : Present T l :=
          present_of_prefix hu (List.prefix_append l [a])
        obtain ⟨p, hp⟩ := ih w0 hpres_l hwl
        let p' : (pointedParentGraph T).Walk
            ⟨l, hpres_l⟩ ⟨w0, present_of_prefix hu h⟩ :=
          p.copy rfl (Subtype.ext rfl)
        have hadj : (pointedParentGraph T).Adj
            (⟨l ++ [a], hu⟩ : {u : Address // Present T u})
            (⟨l, hpres_l⟩ : {u : Address // Present T u}) := by
          rw [pointedParentGraph_adj_iff]
          refine ⟨?_, hu, hpres_l, Or.inl ⟨?_, ?_⟩⟩ <;> simp
        refine ⟨SimpleGraph.Walk.cons hadj p', ?_⟩
        rw [SimpleGraph.Walk.length_cons]
        simp only [p', SimpleGraph.Walk.length_copy, hp]
        have hle : w0.length ≤ l.length :=
          (List.prefix_iff_eq_append.mp hwl).symm ▸ by simp
        simp only [List.length_append, List.length_singleton]
        omega

lemma pointedParentGraph_connected_of_tree (T : Tree) : (pointedParentGraph T).Connected := by
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨⟨[], present_nil T⟩, fun u => ?_⟩
  obtain ⟨p, _⟩ := exists_walk_to_prefix u.1 [] u.2 List.nil_prefix
  exact p.reachable.symm

lemma pointedParentGraph_dist_eq_graphDist {T : Tree} (u v : {u : Address // Present T u}) :
    (pointedParentGraph T).dist u v = PlaneTree.graphDist u.1 v.1 := by
  apply le_antisymm
  · let w := PlaneTree.lca u.1 v.1
    have hwu : w <+: u.1 := PlaneTree.lca_prefix_left u.1 v.1
    have hwv : w <+: v.1 := PlaneTree.lca_prefix_right u.1 v.1
    have hw : Present T w := present_of_prefix u.2 hwu
    obtain ⟨p1, hp1⟩ := exists_walk_to_prefix u.1 w u.2 hwu
    obtain ⟨p2, hp2⟩ := exists_walk_to_prefix v.1 w v.2 hwv
    let p := p1.append p2.reverse
    have hlen : p.length = PlaneTree.graphDist u.1 v.1 := by
      dsimp [p]
      rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse, hp1, hp2]
      have hsum := PlaneTree.graphDist_add_two_lca u.1 v.1
      have hu := (PlaneTree.lca_prefix_left u.1 v.1).length_le
      have hv := (PlaneTree.lca_prefix_right u.1 v.1).length_le
      dsimp [w] at hu hv ⊢
      omega
    exact (SimpleGraph.dist_le p).trans_eq hlen
  · obtain ⟨p, hp⟩ := (pointedParentGraph_connected_of_tree T).exists_walk_length_eq_dist u v
    rw [← hp]
    exact graphDist_le_walk_length u v p

lemma lca_map_succ (u v : List ℕ) :
    PlaneTree.lca (u.map Nat.succ) (v.map Nat.succ) = (PlaneTree.lca u v).map Nat.succ := by
  induction u generalizing v with
  | nil => simp
  | cons a u ih =>
      cases v with
      | nil => simp
      | cons b v =>
          by_cases hab : a = b
          · subst hab
            simp only [List.map_cons, PlaneTree.lca, ↓reduceIte, List.cons.injEq, true_and]
            exact ih v
          · simp [PlaneTree.lca, hab]

lemma graphDist_positiveAddress (u v : List ℕ) :
    PlaneTree.graphDist (PlaneTree.positiveAddress u) (PlaneTree.positiveAddress v) =
      PlaneTree.graphDist u v := by
  unfold PlaneTree.graphDist PlaneTree.positiveAddress
  rw [lca_map_succ]
  simp

lemma trunc_vertexGraph_adj_iff_pointedParentGraph {T : Tree} (R : ℕ)
    (v w : (truncate R T).Vertex)
    (hv : Present T (PlaneTree.positiveAddress v.1))
    (hw : Present T (PlaneTree.positiveAddress w.1)) :
    (truncate R T).vertexGraph.Adj v w ↔
      (pointedParentGraph T).Adj
        ⟨PlaneTree.positiveAddress v.1, hv⟩
        ⟨PlaneTree.positiveAddress w.1, hw⟩ := by
  have hmain : (truncate R T).vertexGraph.Adj v w ↔
      (pointedParentGraph (truncate R T).toLocallyFinite).Adj
        (planeToPresent (truncate R T) v) (planeToPresent (truncate R T) w) := by
    change (truncate R T).vertexGraph.Adj v w ↔
      (pointedParentGraph (truncate R T).toLocallyFinite).Adj
        (planePresentEquiv (truncate R T) v) (planePresentEquiv (truncate R T) w)
    exact planePresentEquiv_adj (truncate R T) v w
  rw [hmain, pointedParentGraph_adj_iff, pointedParentGraph_adj_iff]
  have hne : planeToPresent (truncate R T) v ≠ planeToPresent (truncate R T) w ↔
      (⟨PlaneTree.positiveAddress v.1, hv⟩ : {u : Address // Present T u}) ≠
      ⟨PlaneTree.positiveAddress w.1, hw⟩ := by
    constructor
    · intro h heq
      have hval : (planeToPresent (truncate R T) v).1 =
          (planeToPresent (truncate R T) w).1 := by
        change PlaneTree.positiveAddress v.1 = PlaneTree.positiveAddress w.1
        exact congrArg Subtype.val heq
      exact h (Subtype.ext hval)
    · intro h heq
      have hval : (⟨PlaneTree.positiveAddress v.1, hv⟩ : {u : Address // Present T u}).1 =
          (⟨PlaneTree.positiveAddress w.1, hw⟩ : {u : Address // Present T u}).1 := by
        change PlaneTree.positiveAddress v.1 = PlaneTree.positiveAddress w.1
        exact congrArg Subtype.val heq
      exact h (Subtype.ext hval)
  have htl : TreeAdjacent (truncate R T).toLocallyFinite
      (planeToPresent (truncate R T) v).1 (planeToPresent (truncate R T) w).1 ↔
      TreeAdjacent T (PlaneTree.positiveAddress v.1) (PlaneTree.positiveAddress w.1) := by
    unfold TreeAdjacent
    simp only [planeToPresent, PlaneTree.present_toLocallyFinite, v.2, w.2, true_and]
    simp [hv, hw]
  rw [hne, htl]

/-- The point of `Fin n` whose realization address is the positive address of a finite vertex. -/
noncomputable def truncPointFun (F : Factorization n) (hn : 2 ≤ n) (R : ℕ)
    (v : (truncate R (realizationTree F)).Vertex) : Fin n :=
  presentPointEquiv (by omega) F
    ⟨PlaneTree.positiveAddress v.1,
      ((pointed_isVertex_truncate_iff (realizationTree F) R v.1).mp v.2).1⟩

lemma pointAt_positiveAddress_truncVertex (F : Factorization n) (hn : 2 ≤ n) (R : ℕ)
    (v : (truncate R (realizationTree F)).Vertex) :
    pointAt F (PlaneTree.positiveAddress v.1) = some (truncPointFun F hn R v) := by
  unfold truncPointFun
  exact pointAt_presentPointEquiv (by omega) F
    ⟨PlaneTree.positiveAddress v.1,
      ((pointed_isVertex_truncate_iff (realizationTree F) R v.1).mp v.2).1⟩

lemma truncPointFun_adj (F : Factorization n) (hn : 2 ≤ n) (R : ℕ)
    (v w : (truncate R (realizationTree F)).Vertex) :
    (truncate R (realizationTree F)).vertexGraph.Adj v w ↔
      (factorizationGraph F).Adj (truncPointFun F hn R v) (truncPointFun F hn R w) := by
  rw [trunc_vertexGraph_adj_iff_pointedParentGraph R v w
    (((pointed_isVertex_truncate_iff (realizationTree F) R v.1).mp v.2).1)
    (((pointed_isVertex_truncate_iff (realizationTree F) R w.1).mp w.2).1)]
  exact presentPointEquiv_adj F hn _ _

lemma truncPointFun_truncVertexOfAddress (F : Factorization n) (hn : 2 ≤ n) (R : ℕ)
    (a : Fin n) (h : (addressOf F hn a).length ≤ R) :
    truncPointFun F hn R (truncVertexOfAddress F hn R a h) = a := by
  have hpt := pointAt_positiveAddress_truncVertex F hn R (truncVertexOfAddress F hn R a h)
  rw [positiveAddress_truncVertexOfAddress, pointAt_addressOf] at hpt
  exact Option.some.inj hpt.symm

lemma truncPointFun_injective (F : Factorization n) (hn : 2 ≤ n) (R : ℕ) :
    Function.Injective (truncPointFun F hn R) := by
  intro v w h
  have hv := pointAt_positiveAddress_truncVertex F hn R v
  have hw := pointAt_positiveAddress_truncVertex F hn R w
  rw [h] at hv
  have haddr : PlaneTree.positiveAddress v.1 = PlaneTree.positiveAddress w.1 :=
    pointAt_inj F hn hv hw
  exact Subtype.ext ((List.map_injective_iff.mpr Nat.succ_injective) haddr)

lemma planeVertexDegree_trunc_eq_graphNeighbours_of_bound (F : Factorization n) (hn : 2 ≤ n)
    (R : ℕ) (v : (truncate R (realizationTree F)).Vertex)
    (hsurj : ∀ b, (factorizationGraph F).Adj (truncPointFun F hn R v) b →
      (addressOf F hn b).length ≤ R) :
    planeVertexDegree (truncate R (realizationTree F)) v =
      (Proofs.Corollary32.graphNeighbours F (truncPointFun F hn R v)).card := by
  classical
  unfold planeVertexDegree Proofs.Corollary32.graphNeighbours
  apply Finset.card_bij (fun w _ => truncPointFun F hn R w)
  · intro w hw
    have hadj := (Finset.mem_filter.mp hw).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (truncPointFun_adj F hn R v w).mp hadj⟩
  · intro a _ b _ hab
    exact truncPointFun_injective F hn R hab
  · intro b hb
    have hadj := (Finset.mem_filter.mp hb).2
    have hbR := hsurj b hadj
    refine ⟨truncVertexOfAddress F hn R b hbR, ?_, truncPointFun_truncVertexOfAddress F hn R b hbR⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    exact (truncPointFun_adj F hn R v (truncVertexOfAddress F hn R b hbR)).mpr
      (by simpa [truncPointFun_truncVertexOfAddress] using hadj)

lemma dist_planeTrunc_eq_factorizationGraph_trunc (F : Factorization n) (hn : 2 ≤ n) (R : ℕ)
    (v w : (truncate R (realizationTree F)).Vertex) :
    (truncate R (realizationTree F)).vertexGraph.dist v w =
      (factorizationGraph F).dist (truncPointFun F hn R v) (truncPointFun F hn R w) := by
  rw [PlaneTree.vertexGraph_dist]
  have hv : Present (realizationTree F) (PlaneTree.positiveAddress v.1) :=
    ((pointed_isVertex_truncate_iff (realizationTree F) R v.1).mp v.2).1
  have hw : Present (realizationTree F) (PlaneTree.positiveAddress w.1) :=
    ((pointed_isVertex_truncate_iff (realizationTree F) R w.1).mp w.2).1
  let u : {u : Address // Present (realizationTree F) u} :=
    ⟨PlaneTree.positiveAddress v.1, hv⟩
  let z : {u : Address // Present (realizationTree F) u} :=
    ⟨PlaneTree.positiveAddress w.1, hw⟩
  rw [← graphDist_positiveAddress v.1 w.1]
  rw [← pointedParentGraph_dist_eq_graphDist u z]
  exact dist_pointedParentGraph_realization F hn u z

end

end MinimalFactorizationTrajectories.Proofs.Corollary12.PartI

