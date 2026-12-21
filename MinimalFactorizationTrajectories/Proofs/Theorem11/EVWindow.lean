/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import MinimalFactorizationTrajectories.Proofs.Theorem11.FiniteSide

/-!
# Trajectories read off an edge- and vertex-labelled tree

We define the window of trajectories computed from a raw edge- and vertex-labelled tree, and
identify it on the one hand with `limitWindow x A` for the canonical limit tree, and on the other
with `finiteWindow F A` for the tree of a minimal factorization.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open BGW BGW.LocallyFinite BGW.Spine
open scoped Topology

namespace MinimalFactorizationTrajectories.Proofs.Theorem11

namespace Sweep

/-- The real edge marks of a raw EV-labelled tree. -/
def evReal (e : EdgeMarkedTree (ℝ × VertexLabel)) : EdgeMarkedTree ℝ :=
  (e.1, fun u => (e.2 u).1)

/-- The vertex label at an address of a raw EV-labelled tree. -/
def evVertexLabel (r : VertexLabel) (e : EdgeMarkedTree (ℝ × VertexLabel)) (u : Address) :
    VertexLabel :=
  if u = [] then r else (e.2 u).2

/-- The vertex carrying a given label, or `[]` when there is no unique such vertex. -/
noncomputable def evVertex (r : VertexLabel) (e : EdgeMarkedTree (ℝ × VertexLabel)) (i : ℤ) :
    Address := by
  classical
  exact if h : ∃ u : Address, Present e.1 u ∧ evVertexLabel r e u = some i then
    Classical.choose h else []

/-- The trajectory of `i` in a raw EV-labelled tree. -/
noncomputable def evTrajectory (r : VertexLabel) (e : EdgeMarkedTree (ℝ × VertexLabel))
    (i : ℤ) (t : ℝ) : ℤ :=
  (evVertexLabel r e (sweepVertex (evReal e) (evVertex r e i) t)).getD 0

/-- The window index set computed from a raw EV-labelled tree: only labels realized by a present
vertex are considered. -/
def evWindowSet (r : VertexLabel) (e : EdgeMarkedTree (ℝ × VertexLabel)) (A : ℝ) : Set ℤ :=
  {i | (∃ u : Address, Present e.1 u ∧ evVertexLabel r e u = some i) ∧
    ∃ t ∈ Set.Icc (0 : ℝ) 1, |(evTrajectory r e i t : ℝ)| ≤ A}

/-- The window index set as a finite set (empty when infinite, a junk value). -/
noncomputable def evWindowIndex (r : VertexLabel) (e : EdgeMarkedTree (ℝ × VertexLabel))
    (A : ℝ) : Finset ℤ := by
  classical
  exact if h : (evWindowSet r e A).Finite then h.toFinset else ∅

/-- The window of trajectories computed from a raw EV-labelled tree. -/
noncomputable def evWindow (r : VertexLabel) (e : EdgeMarkedTree (ℝ × VertexLabel)) (A : ℝ) :
    WindowSpace :=
  ⟨evWindowIndex r e A, fun i => toPath fun t => (evTrajectory r e i t : ℝ)⟩

/-- Raw EV body attached to the limit tree `x` by `Find_∞ ∘ OFind_∞`. -/
noncomputable def limitEVBody (x : EdgeMarkedTree ℝ) : EdgeMarkedTree (ℝ × VertexLabel) :=
  (x.1, fun u => (x.2 u, if u = [] then none else findOFindLabelInfty x u))

theorem evReal_limitEVBody (x : EdgeMarkedTree ℝ) : evReal (limitEVBody x) = x := by
  rcases x with ⟨T, m⟩
  rfl

theorem evVertexLabel_limitEVBody (x : EdgeMarkedTree ℝ) (u : Address) :
    evVertexLabel (findOFindLabelInfty x []) (limitEVBody x) u = findOFindLabelInfty x u := by
  unfold evVertexLabel limitEVBody
  by_cases hu : u = []
  · subst hu
    rfl
  · simp only [hu]
    rfl

theorem evVertex_eq_labelledVertex {x : EdgeMarkedTree ℝ} (hone : OneEnded x.1) (hI : NoInfiniteIncreasingPath x)
    (hD : NoInfiniteDecreasingPath x) (hdistinct : GenuineLabelsDistinct x) (i : ℤ) :
    evVertex (findOFindLabelInfty x []) (limitEVBody x) i = labelledVertex x i := by
  classical
  have hv := Orbit.labelledVertex_present (x := x) i
  have hlabel : findOFindLabelInfty x (labelledVertex x i) = some i :=
    Orbit.findOFindLabelInfty_labelledVertex (x := x) hone hI hD hdistinct i
  have hex : ∃ u : Address, Present (limitEVBody x).1 u ∧
      evVertexLabel (findOFindLabelInfty x []) (limitEVBody x) u = some i :=
    ⟨labelledVertex x i, by simpa [limitEVBody] using hv, by
      rw [evVertexLabel_limitEVBody]; exact hlabel⟩
  unfold evVertex
  rw [dite_eq_left hex]
  have hspec := Classical.choose_spec hex
  obtain ⟨hpres, hvl⟩ := hspec
  rw [evVertexLabel_limitEVBody] at hvl
  have hpres' : Present x.1 (Classical.choose hex) := by simpa [limitEVBody] using hpres
  exact Orbit.eq_labelledVertex_of_findOFindLabelInfty_eq_some hvl

theorem evTrajectory_limitEVBody {x : EdgeMarkedTree ℝ} (hone : OneEnded x.1) (hI : NoInfiniteIncreasingPath x)
    (hD : NoInfiniteDecreasingPath x) (hdistinct : GenuineLabelsDistinct x) (i : ℤ) (t : ℝ) :
    evTrajectory (findOFindLabelInfty x []) (limitEVBody x) i t = limitTrajectory x i t := by
  unfold evTrajectory
  rw [evVertex_eq_labelledVertex hone hI hD hdistinct i, evReal_limitEVBody,
    evVertexLabel_limitEVBody]
  rw [limitTrajectory_eq_vertexLabel hone hI hD hdistinct i t]
  unfold vertexLabel
  rfl

theorem evWindowSet_limitEVBody {x : EdgeMarkedTree ℝ} (hone : OneEnded x.1) (hI : NoInfiniteIncreasingPath x)
    (hD : NoInfiniteDecreasingPath x) (hdistinct : GenuineLabelsDistinct x) (A : ℝ) :
    evWindowSet (findOFindLabelInfty x []) (limitEVBody x) A = limitWindowSet x A := by
  ext i
  simp only [evWindowSet, limitWindowSet, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨-, t, ht, hval⟩
    exact ⟨t, ht, by rwa [evTrajectory_limitEVBody hone hI hD hdistinct i t] at hval⟩
  · rintro ⟨t, ht, hval⟩
    refine ⟨?_, t, ht, ?_⟩
    · refine ⟨labelledVertex x i, by simpa [limitEVBody] using Orbit.labelledVertex_present (x := x) i, ?_⟩
      rw [evVertexLabel_limitEVBody]
      exact Orbit.findOFindLabelInfty_labelledVertex (x := x) hone hI hD hdistinct i
    · rwa [evTrajectory_limitEVBody hone hI hD hdistinct i t]

theorem evWindow_limitEVBody {x : EdgeMarkedTree ℝ} (hone : OneEnded x.1) (hI : NoInfiniteIncreasingPath x)
    (hD : NoInfiniteDecreasingPath x) (hdistinct : GenuineLabelsDistinct x) (A : ℝ) :
    evWindow (findOFindLabelInfty x []) (limitEVBody x) A = limitWindow x A := by
  unfold evWindow limitWindow
  have hidx : evWindowIndex (findOFindLabelInfty x []) (limitEVBody x) A =
      limitWindowIndex x A := by
    unfold evWindowIndex limitWindowIndex
    rw [evWindowSet_limitEVBody hone hI hD hdistinct A]
  rw [hidx]
  congr 1
  funext i
  have hfun : (fun t : ℝ => (evTrajectory (findOFindLabelInfty x []) (limitEVBody x) (i : ℤ) t : ℝ)) =
      (fun t : ℝ => (limitTrajectory x (i : ℤ) t : ℝ)) := by
    funext t
    rw [evTrajectory_limitEVBody hone hI hD hdistinct (i : ℤ) t]
  rw [hfun, limitPath]

end Sweep

end MinimalFactorizationTrajectories.Proofs.Theorem11

namespace MinimalFactorizationTrajectories.Proofs.Theorem11

namespace Sweep

/-- Candidate window map on pointed EV shapes, defined using a quotient representative. Its
compatibility with `evWindow (signedEVRoot F) (signedEVBody F c)` and
`evWindow (findOFindLabelInfty x []) (limitEVBody x)` requires invariance under rooted marked
isomorphism. -/
noncomputable def evWindowOf (q : PointedEVTree) (A : ℝ) : WindowSpace :=
  evWindow q.rootLabel (Quotient.out q.body) A

end Sweep

end MinimalFactorizationTrajectories.Proofs.Theorem11
