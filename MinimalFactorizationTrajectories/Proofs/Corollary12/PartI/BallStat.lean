/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import MinimalFactorizationTrajectories.Proofs.Corollary12.PartI.FiniteStat

/-!
# Local statistics read from finite balls of an EV-labelled pointed tree

For a fixed signed index `i`, the degree of the vertex labelled `i` and the distance between
the vertices labelled `i` and `i + 1` are read from a finite ball whose radius is chosen by a
minimality search over radii satisfying a local stability condition. The resulting functions are
continuous at every point where such a radius exists.
-/

@[expose] public section

open Filter Topology
open BGW BGW.LocallyFinite BGW.Spine
open MinimalFactorizationTrajectories

namespace MinimalFactorizationTrajectories.Proofs.Corollary12.PartI

noncomputable section

/-- Truncating an EV tree to a finite ball is continuous. -/
lemma continuous_pointedEVTruncate (k : ℕ) : Continuous (pointedEVTruncate k) := by
  rw [continuous_iff_continuousAt]
  intro q
  rw [ContinuousAt]
  exact ((tendsto_pointedEV_iff (l := 𝓝 q) (q := fun x : PointedEVTree => x) q).mp
    tendsto_id).2 k

/-- The degree of the unique vertex labelled `i` in the radius-`R` ball. -/
def ballDegree (R : ℕ) (q : PointedEVTree) (i : ℤ) : ℕ :=
  evPlaneDegreeOfLabel (pointedEVTruncate R q) i

/-- The distance between the unique vertices labelled `i` and `i + 1` in the radius-`R` ball. -/
def ballDist (R : ℕ) (q : PointedEVTree) (i : ℤ) : ℕ :=
  evPlaneDistOfLabels (pointedEVTruncate R q) i

/-- The degree-stability predicate at radius `R`, read on the radius-`(R + 1)` ball. -/
def GoodDeg (R : ℕ) (q : PointedEVTree) (i : ℤ) : Prop :=
  evPlaneGoodDeg R (pointedEVTruncate (R + 1) q) i

/-- The distance-stability predicate at radius `R`, read on the radius-`R` ball. -/
def GoodDist (R : ℕ) (q : PointedEVTree) (i : ℤ) : Prop :=
  evPlaneGoodDist (pointedEVTruncate R q) i

/-- Boolean form of `GoodDeg`. -/
def GoodDegBool (R : ℕ) (q : PointedEVTree) (i : ℤ) : Bool :=
  evPlaneGoodDegBool R (pointedEVTruncate (R + 1) q) i

/-- Boolean form of `GoodDist`. -/
def GoodDistBool (R : ℕ) (q : PointedEVTree) (i : ℤ) : Bool :=
  evPlaneGoodDistBool (pointedEVTruncate R q) i

lemma goodDeg_iff_bool (R : ℕ) (q : PointedEVTree) (i : ℤ) :
    GoodDeg R q i ↔ GoodDegBool R q i = true :=
  evPlaneGoodDeg_iff_bool R (pointedEVTruncate (R + 1) q) i

lemma goodDist_iff_bool (R : ℕ) (q : PointedEVTree) (i : ℤ) :
    GoodDist R q i ↔ GoodDistBool R q i = true :=
  evPlaneGoodDist_iff_bool (pointedEVTruncate R q) i

/-- The degree of the vertex labelled `i`, using the least radius with verified local stability. -/
def degreeOfLabel (q : PointedEVTree) (i : ℤ) : ℕ := by
  classical
  exact if h : ∃ R, GoodDeg R q i then ballDegree (Nat.find h) q i else 0

/-- The distance between the vertices labelled `i` and `i + 1`, using the least radius with two
uniquely labelled vertices. -/
def distOfLabels (q : PointedEVTree) (i : ℤ) : ℕ := by
  classical
  exact if h : ∃ R, GoodDist R q i then ballDist (Nat.find h) q i else 0

lemma continuous_ballDegree (R : ℕ) (i : ℤ) :
    Continuous fun q : PointedEVTree => ballDegree R q i := by
  unfold ballDegree
  exact (continuous_evPlaneDegreeOfLabel i).comp (continuous_pointedEVTruncate R)

lemma continuous_ballDist (R : ℕ) (i : ℤ) :
    Continuous fun q : PointedEVTree => ballDist R q i := by
  unfold ballDist
  exact (continuous_evPlaneDistOfLabels i).comp (continuous_pointedEVTruncate R)

lemma continuous_goodDegBool (R : ℕ) (i : ℤ) :
    Continuous fun q : PointedEVTree => GoodDegBool R q i := by
  unfold GoodDegBool
  exact (continuous_evPlaneGoodDegBool R i).comp (continuous_pointedEVTruncate (R + 1))

lemma continuous_goodDistBool (R : ℕ) (i : ℤ) :
    Continuous fun q : PointedEVTree => GoodDistBool R q i := by
  unfold GoodDistBool
  exact (continuous_evPlaneGoodDistBool i).comp (continuous_pointedEVTruncate R)

theorem continuousAt_degreeOfLabel_of_exists (q : PointedEVTree) (i : ℤ)
    (h : ∃ R, GoodDeg R q i) :
    ContinuousAt (fun q => degreeOfLabel q i) q := by
  classical
  let R0 := Nat.find h
  have hR0 : GoodDeg R0 q i := Nat.find_spec h
  have hmin : ∀ R < R0, ¬ GoodDeg R q i := fun R hR => Nat.find_min h hR
  let U : Set PointedEVTree :=
    (⋂ R ∈ Finset.range (R0 + 1), {q' | GoodDegBool R q' i = GoodDegBool R q i}) ∩
      {q' | ballDegree R0 q' i = ballDegree R0 q i}
  have hUopen : IsOpen U := by
    refine IsOpen.inter ?_ ?_
    · exact isOpen_biInter_finset fun R _ =>
        (continuous_goodDegBool R i).isOpen_preimage _ (isOpen_discrete {GoodDegBool R q i})
    · exact (continuous_ballDegree R0 i).isOpen_preimage _ (isOpen_discrete {ballDegree R0 q i})
  have hqU : q ∈ U := by
    simp [U]
  have hconst : ∀ q' ∈ U, degreeOfLabel q' i = degreeOfLabel q i := by
    intro q' hq'
    have hq'R : GoodDegBool R0 q' i = GoodDegBool R0 q i := by
      have := hq'.1
      simp only [Set.mem_iInter] at this
      exact this R0 (Finset.mem_range.mpr (Nat.lt_succ_self R0))
    have hq'ball : ballDegree R0 q' i = ballDegree R0 q i := hq'.2
    have hgood' : ∃ R, GoodDeg R q' i := by
      refine ⟨R0, ?_⟩
      rw [goodDeg_iff_bool]
      rw [hq'R]
      exact (goodDeg_iff_bool R0 q i).mp hR0
    have hfind' : Nat.find hgood' = R0 := by
      rw [Nat.find_eq_iff hgood']
      refine ⟨(goodDeg_iff_bool R0 q' i).mpr ?_, ?_⟩
      · rw [hq'R]
        exact (goodDeg_iff_bool R0 q i).mp hR0
      · intro R hR hgoodR
        have hboolq' : GoodDegBool R q' i = true := (goodDeg_iff_bool R q' i).mp hgoodR
        have hboolR : GoodDegBool R q' i = GoodDegBool R q i := by
          have := hq'.1
          simp only [Set.mem_iInter] at this
          exact this R (Finset.mem_range.mpr (by omega))
        have hgoodq : GoodDeg R q i := (goodDeg_iff_bool R q i).mpr (hboolR ▸ hboolq')
        exact hmin R hR hgoodq
    rw [degreeOfLabel, degreeOfLabel]
    rw [dite_eq_left hgood', dite_eq_left h]
    rw [hfind']
    exact hq'ball
  rw [ContinuousAt]
  apply tendsto_nhds_of_eventually_eq
  exact mem_nhds_iff.mpr ⟨U, hconst, hUopen, hqU⟩

theorem continuousAt_distOfLabels_of_exists (q : PointedEVTree) (i : ℤ)
    (h : ∃ R, GoodDist R q i) :
    ContinuousAt (fun q => distOfLabels q i) q := by
  classical
  let R0 := Nat.find h
  have hR0 : GoodDist R0 q i := Nat.find_spec h
  have hmin : ∀ R < R0, ¬ GoodDist R q i := fun R hR => Nat.find_min h hR
  let U : Set PointedEVTree :=
    (⋂ R ∈ Finset.range (R0 + 1), {q' | GoodDistBool R q' i = GoodDistBool R q i}) ∩
      {q' | ballDist R0 q' i = ballDist R0 q i}
  have hUopen : IsOpen U := by
    refine IsOpen.inter ?_ ?_
    · exact isOpen_biInter_finset fun R _ =>
        (continuous_goodDistBool R i).isOpen_preimage _ (isOpen_discrete {GoodDistBool R q i})
    · exact (continuous_ballDist R0 i).isOpen_preimage _ (isOpen_discrete {ballDist R0 q i})
  have hqU : q ∈ U := by
    simp [U]
  have hconst : ∀ q' ∈ U, distOfLabels q' i = distOfLabels q i := by
    intro q' hq'
    have hq'R : GoodDistBool R0 q' i = GoodDistBool R0 q i := by
      have := hq'.1
      simp only [Set.mem_iInter] at this
      exact this R0 (Finset.mem_range.mpr (Nat.lt_succ_self R0))
    have hq'ball : ballDist R0 q' i = ballDist R0 q i := hq'.2
    have hgood' : ∃ R, GoodDist R q' i := by
      refine ⟨R0, ?_⟩
      rw [goodDist_iff_bool]
      rw [hq'R]
      exact (goodDist_iff_bool R0 q i).mp hR0
    have hfind' : Nat.find hgood' = R0 := by
      rw [Nat.find_eq_iff hgood']
      refine ⟨(goodDist_iff_bool R0 q' i).mpr ?_, ?_⟩
      · rw [hq'R]
        exact (goodDist_iff_bool R0 q i).mp hR0
      · intro R hR hgoodR
        have hboolq' : GoodDistBool R q' i = true := (goodDist_iff_bool R q' i).mp hgoodR
        have hboolR : GoodDistBool R q' i = GoodDistBool R q i := by
          have := hq'.1
          simp only [Set.mem_iInter] at this
          exact this R (Finset.mem_range.mpr (by omega))
        have hgoodq : GoodDist R q i := (goodDist_iff_bool R q i).mpr (hboolR ▸ hboolq')
        exact hmin R hR hgoodq
    rw [distOfLabels, distOfLabels]
    rw [dite_eq_left hgood', dite_eq_left h]
    rw [hfind']
    exact hq'ball
  rw [ContinuousAt]
  apply tendsto_nhds_of_eventually_eq
  exact mem_nhds_iff.mpr ⟨U, hconst, hUopen, hqU⟩

end

end MinimalFactorizationTrajectories.Proofs.Corollary12.PartI

