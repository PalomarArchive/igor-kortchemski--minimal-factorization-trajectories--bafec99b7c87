/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import MinimalFactorizationTrajectories.Proofs.Corollary12.PartI.RealizationStat
public import MinimalFactorizationTrajectories.Proofs.Corollary12.PartI.BallStat

/-!
# Statistics of `signedTree` as finite-tree degrees and distances

The signed transposition count and the signed moving count of a factorization are read as the
degree of the vertex with the corresponding signed label and the distance between consecutive
signed vertices in the realization tree.
-/

@[expose] public section

open BGW BGW.LocallyFinite BGW.Spine
open MinimalFactorizationTrajectories
open MinimalFactorizationTrajectories.Proofs.Lemma26
open MinimalFactorizationTrajectories.Proofs.Lemma28

namespace MinimalFactorizationTrajectories.Proofs.Corollary12.PartI

noncomputable section

variable {n : ℕ}

/-- The finite plane representative of `signedTree F c` on the radius-`R` ball. -/
@[reducible] noncomputable def signedTruncRep (F : Factorization n) (c : ℝ) (R : ℕ) :
    PointedPlaneRep (ℝ × VertexLabel) :=
  ⟨truncate R (realizationTree F),
    planeEdgeMarkVector (truncate R (realizationTree F))
      (fun u => (realizationMarks F c (PlaneTree.positiveAddress u),
        if PlaneTree.positiveAddress u = [] then none else
          addressLabel F signedLabel (PlaneTree.positiveAddress u)))⟩

lemma evPlaneDegreeOfLabel_signedTree_trunc' (F : Factorization n) (c : ℝ) (R : ℕ) (i : ℤ) :
    evPlaneDegreeOfLabel (pointedEVTruncate R (signedTree F c)) i =
      planeDegreeOfLabel (addressLabel F signedLabel []) (signedTruncRep F c R) i :=
  evPlaneDegreeOfLabel_signedTree_trunc F c R i

lemma evPlaneDistOfLabels_signedTree_trunc' (F : Factorization n) (c : ℝ) (R : ℕ) (i : ℤ) :
    evPlaneDistOfLabels (pointedEVTruncate R (signedTree F c)) i =
      planeDistOfLabels (addressLabel F signedLabel []) (signedTruncRep F c R) i :=
  evPlaneDistOfLabels_signedTree_trunc F c R i

lemma evPlaneGoodDeg_signedTree_trunc_general (F : Factorization n) (c : ℝ) (R k : ℕ) (i : ℤ) :
    evPlaneGoodDeg R (pointedEVTruncate k (signedTree F c)) i ↔
      planeGoodDeg R (addressLabel F signedLabel []) (signedTruncRep F c k) i := by
  unfold evPlaneGoodDeg
  rw [pointedEVTruncate_signedTree]
  rfl

lemma evPlaneGoodDeg_signedTree_trunc (F : Factorization n) (c : ℝ) (R : ℕ) (i : ℤ) :
    evPlaneGoodDeg R (pointedEVTruncate R (signedTree F c)) i ↔
      planeGoodDeg R (addressLabel F signedLabel []) (signedTruncRep F c R) i :=
  evPlaneGoodDeg_signedTree_trunc_general F c R R i

lemma evPlaneGoodDist_signedTree_trunc (F : Factorization n) (c : ℝ) (R : ℕ) (i : ℤ) :
    evPlaneGoodDist (pointedEVTruncate R (signedTree F c)) i ↔
      planeGoodDist (addressLabel F signedLabel []) (signedTruncRep F c R) i := by
  unfold evPlaneGoodDist
  rw [pointedEVTruncate_signedTree]
  rfl

lemma positiveAddress_length (u : List ℕ) :
    (PlaneTree.positiveAddress u).length = u.length := by
  simp [PlaneTree.positiveAddress]


lemma label_of_treeVerticesWithLabel_eq_singleton {t : PlaneTree} (lab : t.Vertex → VertexLabel)
    (i : ℤ) {v : t.Vertex} (h : treeVerticesWithLabel lab i = {v}) : lab v = some i := by
  classical
  have hv : v ∈ treeVerticesWithLabel lab i := by
    rw [h]
    simp
  unfold treeVerticesWithLabel at hv
  exact (Finset.mem_filter.mp hv).2

lemma length_le_succ_of_treeAdjacent {T : Tree} {x y : Address} (h : TreeAdjacent T x y) :
    y.length ≤ x.length + 1 := by
  rcases h.2.2 with ⟨hxne, hdrop⟩ | ⟨hyne, hdrop⟩
  · rw [← hdrop, List.length_dropLast]
    have hpos : 0 < x.length := List.length_pos_iff.mpr hxne
    omega
  · rw [← hdrop, List.length_dropLast]
    have hpos : 0 < y.length := List.length_pos_iff.mpr hyne
    omega

lemma exists_pointAt_of_planeVertexLabel_eq (F : Factorization n) (c : ℝ) (R : ℕ)
    (u : (truncate R (realizationTree F)).Vertex) {i : ℤ}
    (h : planeVertexLabel (addressLabel F signedLabel []) (signedTruncRep F c R) u = some i) :
    ∃ a : Fin n, pointAt F (PlaneTree.positiveAddress u.1) = some a ∧ signedLabel a = i := by
  have hlab := planeVertexLabel_markedTruncate F c R u
  unfold signedTruncRep at h
  rw [hlab] at h
  unfold addressLabel at h
  cases hpt : pointAt F (PlaneTree.positiveAddress u.1) with
  | none => simp [hpt] at h
  | some a =>
      refine ⟨a, rfl, ?_⟩
      simp only [hpt, Option.map_some] at h
      exact Option.some.inj h

lemma goodDeg_witness [NeZero n] (F : Factorization n) (hn : 2 ≤ n) (c : ℝ) {i : ℤ}
    (hi : i ∈ signedSet n) (R : ℕ) (hgood : GoodDeg R (signedTree F c) i) :
    (addressOf F hn (signedPoint n i)).length ≤ R ∧
      ∀ b, (factorizationGraph F).Adj (signedPoint n i) b →
        (addressOf F hn b).length ≤ R := by
  have hpgood : planeGoodDeg R (addressLabel F signedLabel []) (signedTruncRep F c (R + 1)) i := by
    unfold GoodDeg at hgood
    rw [← evPlaneGoodDeg_signedTree_trunc_general F c R (R + 1) i]
    exact hgood
  unfold planeGoodDeg at hpgood
  dsimp only [signedTruncRep] at hpgood
  obtain ⟨u, huR, hulab, huniq, hnbhd⟩ := hpgood
  obtain ⟨a, hpta, hlabela⟩ :=
    exists_pointAt_of_planeVertexLabel_eq F c (R + 1) u hulab
  have ha_eq : a = signedPoint n i :=
    signedLabel_injective (by omega) (hlabela.trans (signedLabel_signedPoint (by omega) hi).symm)
  subst ha_eq
  have haddr : PlaneTree.positiveAddress u.1 = addressOf F hn (signedPoint n i) :=
    addressOf_pointAt F hn hpta
  have hlen_a : (addressOf F hn (signedPoint n i)).length ≤ R := by
    rw [← haddr, positiveAddress_length]
    exact huR
  refine ⟨hlen_a, fun b hadj => ?_⟩
  have htl : TreeAdjacent (realizationTree F) (addressOf F hn (signedPoint n i))
      (addressOf F hn b) := by
    apply (treeAdjacent_realization_iff F hn (pointAt_addressOf F hn _)
      (pointAt_addressOf F hn b)).mpr
    exact hadj
  have hbR₁ : (addressOf F hn b).length ≤ R + 1 :=
    (length_le_succ_of_treeAdjacent htl).trans (by omega)
  let w := truncVertexOfAddress F hn (R + 1) b hbR₁
  have huw : (truncate (R + 1) (realizationTree F)).vertexGraph.Adj u w := by
    rw [trunc_vertexGraph_adj_iff_pointedParentGraph (R + 1) u w
      (((pointed_isVertex_truncate_iff (realizationTree F) (R + 1) u.1).mp u.2).1)
      (((pointed_isVertex_truncate_iff (realizationTree F) (R + 1) w.1).mp w.2).1)]
    rw [pointedParentGraph_adj_iff]
    have hpos_w : PlaneTree.positiveAddress w.1 = addressOf F hn b :=
      positiveAddress_truncVertexOfAddress F hn (R + 1) b hbR₁
    refine ⟨?_, ?_⟩
    · intro heq
      have hval : PlaneTree.positiveAddress u.1 = PlaneTree.positiveAddress w.1 :=
        congrArg Subtype.val heq
      rw [haddr, hpos_w] at hval
      exact hadj.ne (addressOf_injective F hn hval)
    · change TreeAdjacent (realizationTree F) (PlaneTree.positiveAddress u.1)
        (PlaneTree.positiveAddress w.1)
      rw [haddr, hpos_w]
      exact htl
  have hwR : w.1.length ≤ R := hnbhd w huw
  have hwLen : w.1.length = (addressOf F hn b).length := by
    rw [← positiveAddress_length w.1, positiveAddress_truncVertexOfAddress]
  rw [← hwLen]
  exact hwR

/-- If `GoodDeg R` holds, the degree read from the radius-`R` ball is the signed transposition
count at `i`. -/
theorem ballDegree_eq_transpositionTimes_of_goodDeg [NeZero n] (F : Factorization n)
    (hn : 2 ≤ n) (c : ℝ) {i : ℤ} (hi : i ∈ signedSet n) (R : ℕ)
    (hgood : GoodDeg R (signedTree F c) i) :
    ballDegree R (signedTree F c) i = (signedTranspositionTimes F i).card := by
  classical
  let a := signedPoint n i
  have ha : signedLabel a = i := signedLabel_signedPoint (by omega) hi
  obtain ⟨haR, hnbhd⟩ := goodDeg_witness F hn c hi R hgood
  have hball : ballDegree R (signedTree F c) i =
      planeDegreeOfLabel (addressLabel F signedLabel []) (signedTruncRep F c R) i :=
    evPlaneDegreeOfLabel_signedTree_trunc' F c R i
  rw [hball]
  dsimp only [signedTruncRep]
  let v := truncVertexOfAddress F hn R a haR
  have hv : planeVertexLabel (addressLabel F signedLabel []) (signedTruncRep F c R) v = some i := by
    have h := planeVertexLabel_truncVertexOfAddress F c hn R a haR
    unfold signedTruncRep
    rw [h, ha]
  have huniq : ∀ w, planeVertexLabel (addressLabel F signedLabel []) (signedTruncRep F c R) w =
      some i → w = v := by
    intro w hw
    exact truncVertexOfAddress_eq_of_planeVertexLabel_eq F c hn R a haR i ha w hw
  rw [planeDegreeOfLabel_eq_planeVertexDegree_of_unique _ _ _ v hv huniq]
  have hsurj : ∀ b, (factorizationGraph F).Adj (truncPointFun F hn R v) b →
      (addressOf F hn b).length ≤ R := by
    intro b hb
    rw [show truncPointFun F hn R v = a from truncPointFun_truncVertexOfAddress F hn R a haR] at hb
    exact hnbhd b hb
  rw [planeVertexDegree_trunc_eq_graphNeighbours_of_bound F hn R v hsurj]
  rw [show truncPointFun F hn R v = a from truncPointFun_truncVertexOfAddress F hn R a haR]
  rw [card_graphNeighbours_eq_transpositionTimes (by omega) F a]
  rfl

/-- `GoodDeg` holds at any radius bounding all addresses of the realization tree. -/
lemma goodDeg_signedTree_of_heightBound [NeZero n] (F : Factorization n) (hn : 2 ≤ n) (c : ℝ)
    {i : ℤ} (hi : i ∈ signedSet n) (R : ℕ)
    (hR : ∀ u, Present (realizationTree F) u → u.length ≤ R) :
    GoodDeg R (signedTree F c) i := by
  let a := signedPoint n i
  have ha : signedLabel a = i := signedLabel_signedPoint (by omega) hi
  have haR : (addressOf F hn a).length ≤ R := hR _ (present_addressOf F hn a)
  have haR₁ : (addressOf F hn a).length ≤ R + 1 := by omega
  let v := truncVertexOfAddress F hn (R + 1) a haR₁
  have hvLen : v.1.length ≤ R := by
    rw [← positiveAddress_length v.1, positiveAddress_truncVertexOfAddress]
    exact haR
  have hvLab : planeVertexLabel (addressLabel F signedLabel []) (signedTruncRep F c (R + 1)) v =
      some i := by
    have h := planeVertexLabel_truncVertexOfAddress F c hn (R + 1) a haR₁
    unfold signedTruncRep
    rw [h, ha]
  have huniq : ∀ w : (truncate (R + 1) (realizationTree F)).Vertex,
      w.1.length ≤ R →
        planeVertexLabel (addressLabel F signedLabel []) (signedTruncRep F c (R + 1)) w = some i →
        w = v := by
    intro w _ hw
    exact truncVertexOfAddress_eq_of_planeVertexLabel_eq F c hn (R + 1) a haR₁ i ha w hw
  have hnbhd : ∀ w : (truncate (R + 1) (realizationTree F)).Vertex,
      (truncate (R + 1) (realizationTree F)).vertexGraph.Adj v w → w.1.length ≤ R := by
    intro w _
    rw [← positiveAddress_length w.1]
    exact hR _ (((pointed_isVertex_truncate_iff (realizationTree F) (R + 1) w.1).mp w.2).1)
  unfold GoodDeg
  rw [evPlaneGoodDeg_signedTree_trunc_general F c R (R + 1) i]
  dsimp only [signedTruncRep]
  exact ⟨v, hvLen, hvLab, huniq, hnbhd⟩

/-- On `signedTree`, the degree of the vertex labelled `i` is the signed transposition count. -/
theorem degreeOfLabel_signedTree [NeZero n] (F : Factorization n) (hn : 2 ≤ n) (c : ℝ)
    {i : ℤ} (hi : i ∈ signedSet n) :
    degreeOfLabel (signedTree F c) i = (signedTranspositionTimes F i).card := by
  classical
  obtain ⟨R, hR⟩ := (finiteVertices_realization (by omega : 1 ≤ n) F).exists_height_bound
  have hgoodR : GoodDeg R (signedTree F c) i := goodDeg_signedTree_of_heightBound F hn c hi R hR
  have h : ∃ R, GoodDeg R (signedTree F c) i := ⟨R, hgoodR⟩
  have hdeg : degreeOfLabel (signedTree F c) i = ballDegree (Nat.find h) (signedTree F c) i := by
    unfold degreeOfLabel
    rw [dite_eq_left h]
  rw [hdeg]
  exact ballDegree_eq_transpositionTimes_of_goodDeg F hn c hi (Nat.find h) (Nat.find_spec h)

lemma goodDist_witness [NeZero n] (F : Factorization n) (hn : 2 ≤ n) (c : ℝ) {i : ℤ}
    (hi : i ∈ signedSet n) (hi1 : i + 1 ∈ signedSet n) (R : ℕ)
    (hgood : GoodDist R (signedTree F c) i) :
    (addressOf F hn (signedPoint n i)).length ≤ R ∧
      (addressOf F hn (signedPoint n (i + 1))).length ≤ R := by
  have hpgood : planeGoodDist (addressLabel F signedLabel []) (signedTruncRep F c R) i := by
    unfold GoodDist at hgood
    rw [← evPlaneGoodDist_signedTree_trunc]
    exact hgood
  unfold planeGoodDist at hpgood
  dsimp only [signedTruncRep] at hpgood
  obtain ⟨hcard1, hcard2⟩ := hpgood
  obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hcard1
  obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hcard2
  have huLab : planeVertexLabel (addressLabel F signedLabel []) (signedTruncRep F c R) u = some i :=
    label_of_treeVerticesWithLabel_eq_singleton
      (planeVertexLabel (addressLabel F signedLabel []) (signedTruncRep F c R)) i hu
  obtain ⟨a, hpta, hlabela⟩ :=
    exists_pointAt_of_planeVertexLabel_eq F c R u huLab
  have ha_eq : a = signedPoint n i :=
    signedLabel_injective (by omega) (hlabela.trans (signedLabel_signedPoint (by omega) hi).symm)
  subst ha_eq
  have haddr_u : PlaneTree.positiveAddress u.1 = addressOf F hn (signedPoint n i) :=
    addressOf_pointAt F hn hpta
  have hlen_a : (addressOf F hn (signedPoint n i)).length ≤ R := by
    rw [← haddr_u, positiveAddress_length]
    exact ((pointed_isVertex_truncate_iff (realizationTree F) R u.1).mp u.2).2
  have hwLab : planeVertexLabel (addressLabel F signedLabel []) (signedTruncRep F c R) w =
      some (i + 1) :=
    label_of_treeVerticesWithLabel_eq_singleton
      (planeVertexLabel (addressLabel F signedLabel []) (signedTruncRep F c R)) (i + 1) hw
  obtain ⟨b, hptb, hlabelb⟩ :=
    exists_pointAt_of_planeVertexLabel_eq F c R w hwLab
  have hb_eq : b = signedPoint n (i + 1) :=
    signedLabel_injective (by omega) (hlabelb.trans (signedLabel_signedPoint (by omega) hi1).symm)
  subst hb_eq
  have haddr_w : PlaneTree.positiveAddress w.1 = addressOf F hn (signedPoint n (i + 1)) :=
    addressOf_pointAt F hn hptb
  have hlen_b : (addressOf F hn (signedPoint n (i + 1))).length ≤ R := by
    rw [← haddr_w, positiveAddress_length]
    exact ((pointed_isVertex_truncate_iff (realizationTree F) R w.1).mp w.2).2
  exact ⟨hlen_a, hlen_b⟩

lemma planeVertexLabel_signedTruncRep_unique [NeZero n] (F : Factorization n) (hn : 2 ≤ n)
    (c : ℝ) (R : ℕ) (a : Fin n) (h : (addressOf F hn a).length ≤ R) :
    planeVertexLabel (addressLabel F signedLabel []) (signedTruncRep F c R)
        (truncVertexOfAddress F hn R a h) = some (signedLabel a) ∧
      ∀ u : (truncate R (realizationTree F)).Vertex,
        planeVertexLabel (addressLabel F signedLabel []) (signedTruncRep F c R) u =
          some (signedLabel a) → u = truncVertexOfAddress F hn R a h := by
  have hlab : planeVertexLabel (addressLabel F signedLabel []) (signedTruncRep F c R)
      (truncVertexOfAddress F hn R a h) = some (signedLabel a) :=
    planeVertexLabel_truncVertexOfAddress F c hn R a h
  refine ⟨hlab, fun u hu => ?_⟩
  exact truncVertexOfAddress_eq_of_planeVertexLabel_eq F c hn R a h (signedLabel a) rfl u hu

/-- If `GoodDist R` holds, the distance read from the radius-`R` ball is the signed moving
count at `i`. -/
theorem ballDist_eq_movingTimes_of_goodDist [NeZero n] (F : Factorization n) (hn : 2 ≤ n)
    (c : ℝ) {i : ℤ} (hi : i ∈ signedSet n) (hi1 : i + 1 ∈ signedSet n) (R : ℕ)
    (hgood : GoodDist R (signedTree F c) i) :
    ballDist R (signedTree F c) i = (signedMovingTimes F i).card := by
  classical
  let a := signedPoint n i
  let b := signedPoint n (i + 1)
  have ha : signedLabel a = i := signedLabel_signedPoint (by omega) hi
  have hb : signedLabel b = i + 1 := signedLabel_signedPoint (by omega) hi1
  obtain ⟨haR, hbR⟩ := goodDist_witness F hn c hi hi1 R hgood
  have hball : ballDist R (signedTree F c) i =
      planeDistOfLabels (addressLabel F signedLabel []) (signedTruncRep F c R) i :=
    evPlaneDistOfLabels_signedTree_trunc' F c R i
  rw [hball]
  dsimp only [signedTruncRep]
  let va := truncVertexOfAddress F hn R a haR
  let vb := truncVertexOfAddress F hn R b hbR
  have hva : planeVertexLabel (addressLabel F signedLabel []) (signedTruncRep F c R) va = some i := by
    have h := planeVertexLabel_truncVertexOfAddress F c hn R a haR
    change planeVertexLabel (addressLabel F signedLabel []) (signedTruncRep F c R) va =
      some (signedLabel a) at h
    rw [h, ha]
  have hvb : planeVertexLabel (addressLabel F signedLabel []) (signedTruncRep F c R) vb =
      some (i + 1) := by
    have h := planeVertexLabel_truncVertexOfAddress F c hn R b hbR
    change planeVertexLabel (addressLabel F signedLabel []) (signedTruncRep F c R) vb =
      some (signedLabel b) at h
    rw [h, hb]
  have huniqA : ∀ u, planeVertexLabel (addressLabel F signedLabel []) (signedTruncRep F c R) u =
      some i → u = va := by
    intro u hu
    exact truncVertexOfAddress_eq_of_planeVertexLabel_eq F c hn R a haR i ha u hu
  have huniqB : ∀ u, planeVertexLabel (addressLabel F signedLabel []) (signedTruncRep F c R) u =
      some (i + 1) → u = vb := by
    intro u hu
    exact truncVertexOfAddress_eq_of_planeVertexLabel_eq F c hn R b hbR (i + 1) hb u hu
  rw [planeDistOfLabels_eq_dist_of_unique _ _ _ va vb hva huniqA hvb huniqB]
  rw [dist_planeTrunc_eq_factorizationGraph_trunc F hn R va vb]
  rw [show truncPointFun F hn R va = a from truncPointFun_truncVertexOfAddress F hn R a haR]
  rw [show truncPointFun F hn R vb = b from truncPointFun_truncVertexOfAddress F hn R b hbR]
  have hbrot : b = finRotate n a := signedPoint_add_one i
  rw [hbrot]
  exact (movingTimes_card_eq_dist F hn a).symm

/-- `GoodDist` holds at any radius bounding all addresses of the realization tree. -/
lemma goodDist_signedTree_of_heightBound [NeZero n] (F : Factorization n) (hn : 2 ≤ n) (c : ℝ)
    {i : ℤ} (hi : i ∈ signedSet n) (hi1 : i + 1 ∈ signedSet n) (R : ℕ)
    (hR : ∀ u, Present (realizationTree F) u → u.length ≤ R) :
    GoodDist R (signedTree F c) i := by
  let a := signedPoint n i
  let b := signedPoint n (i + 1)
  have ha : signedLabel a = i := signedLabel_signedPoint (by omega) hi
  have hb : signedLabel b = i + 1 := signedLabel_signedPoint (by omega) hi1
  have haR : (addressOf F hn a).length ≤ R := hR _ (present_addressOf F hn a)
  have hbR : (addressOf F hn b).length ≤ R := hR _ (present_addressOf F hn b)
  have hset1 : treeVerticesWithLabel (planeVertexLabel (addressLabel F signedLabel [])
      (signedTruncRep F c R)) i = {truncVertexOfAddress F hn R a haR} := by
    ext u
    unfold treeVerticesWithLabel
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hu
      exact truncVertexOfAddress_eq_of_planeVertexLabel_eq F c hn R a haR i ha u hu
    · intro hu
      subst hu
      have h := planeVertexLabel_truncVertexOfAddress F c hn R a haR
      dsimp only [signedTruncRep] at h ⊢
      rw [h, ha]
  have hset2 : treeVerticesWithLabel (planeVertexLabel (addressLabel F signedLabel [])
      (signedTruncRep F c R)) (i + 1) = {truncVertexOfAddress F hn R b hbR} := by
    ext u
    unfold treeVerticesWithLabel
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hu
      exact truncVertexOfAddress_eq_of_planeVertexLabel_eq F c hn R b hbR (i + 1) hb u hu
    · intro hu
      subst hu
      have h := planeVertexLabel_truncVertexOfAddress F c hn R b hbR
      dsimp only [signedTruncRep] at h ⊢
      rw [h, hb]
  unfold GoodDist
  rw [evPlaneGoodDist_signedTree_trunc]
  unfold planeGoodDist
  rw [hset1, hset2]
  simp

/-- On `signedTree`, the distance between consecutive signed vertices is the signed moving
count. -/
theorem distOfLabels_signedTree [NeZero n] (F : Factorization n) (hn : 2 ≤ n) (c : ℝ)
    {i : ℤ} (hi : i ∈ signedSet n) (hi1 : i + 1 ∈ signedSet n) :
    distOfLabels (signedTree F c) i = (signedMovingTimes F i).card := by
  classical
  obtain ⟨R, hR⟩ := (finiteVertices_realization (by omega : 1 ≤ n) F).exists_height_bound
  have hgoodR : GoodDist R (signedTree F c) i :=
    goodDist_signedTree_of_heightBound F hn c hi hi1 R hR
  have h : ∃ R, GoodDist R (signedTree F c) i := ⟨R, hgoodR⟩
  have hdist : distOfLabels (signedTree F c) i = ballDist (Nat.find h) (signedTree F c) i := by
    unfold distOfLabels
    rw [dite_eq_left h]
  rw [hdist]
  exact ballDist_eq_movingTimes_of_goodDist F hn c hi hi1 (Nat.find h) (Nat.find_spec h)

end

end MinimalFactorizationTrajectories.Proofs.Corollary12.PartI

