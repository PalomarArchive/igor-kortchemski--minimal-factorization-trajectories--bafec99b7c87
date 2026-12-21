/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import MinimalFactorizationTrajectories.Basic
public import BGW.Spine.ShapeExploration

/-!
# The trees of a minimal factorization

Section 2.2 of [FerayKortchemski2019]. A factorization `F` of size `n` is coded by the tree with
vertex set the points, one edge `{a, b}` for each transposition `τ_j = (a b)`, carrying the edge
label `j`, and pointed at the point `1` (here `0 : Fin n`).

The library represents pointed non-plane edge-marked trees as quotients of locally finite plane
trees with marks on the parent edges (`BGW.Spine.PointedEdgeMarkedTree`). We realize the tree of
`F` as a plane tree by exploring from the point `1`: the children of a vertex are its neighbours
other than its parent, in increasing order of their index. The plane order is forgotten by the
quotient, so it plays no role in the statements.

* `edgeTree F c` is `E(F)` with every edge label multiplied by `c`: `E(F)` for `c = 1`, and
  `(1/n) · E(F)` for `c = 1/n`.
* `labelledTree F c` is `Tree(F)`, with vertex labels `1, …, n`.
* `signedTree F c` is `Tree(F̃)`, with the signed vertex labels of `signedLabel`.
-/

@[expose] public section

open BGW BGW.LocallyFinite BGW.Spine

namespace MinimalFactorizationTrajectories

variable {n : ℕ}

/-- The time `j` of the transposition `(a b)` in `F`, its edge label (zero if it does not
occur). -/
noncomputable def edgeTime (F : Factorization n) (a b : Fin n) : ℕ :=
  sInf {j : ℕ | 1 ≤ j ∧ j ≤ n - 1 ∧ transposition F j = Equiv.swap a b}

/-- The graph on the points whose edges are the transpositions of `F`. -/
def factorizationGraph (F : Factorization n) : SimpleGraph (Fin n) :=
  BGW.Combinatorics.transpositionGraph F.1.1

/-- The neighbours of `v` other than its parent `p`, in increasing order of their index. -/
noncomputable def childList (F : Factorization n) (v : Fin n) (p : Option (Fin n)) :
    List (Fin n) := by
  classical
  exact (Finset.univ.filter fun w => (factorizationGraph F).Adj v w ∧ some w ≠ p).sort (· ≤ ·)

/-- One step down from a vertex `v` with parent `p` to its `j`-th child (`j ≥ 1`), if any. -/
noncomputable def addressStep (F : Factorization n) :
    Option (Fin n × Option (Fin n)) → ℕ → Option (Fin n × Option (Fin n))
  | none, _ => none
  | some (v, p), j =>
      if j = 0 then none else ((childList F v p)[j - 1]?).map fun w => (w, some v)

/-- The vertex at a plane address, with its parent, when the address is present. -/
noncomputable def vertexAt (F : Factorization n) (u : Address) :
    Option (Fin n × Option (Fin n)) :=
  u.foldl (addressStep F) (if h : 0 < n then some (⟨0, h⟩, none) else none)

/-- The offspring field of the plane realization. -/
noncomputable def realizationOffspring (F : Factorization n) : Offspring := fun u =>
  match vertexAt F u with
  | none => 0
  | some (v, p) => (childList F v p).length

theorem realizationOffspring_canonical (F : Factorization n) :
    Canonical (realizationOffspring F) := by
  intro u j hj
  have hstep : vertexAt F (u ++ [j]) = addressStep F (vertexAt F u) j := by
    simp [vertexAt, List.foldl_append]
  unfold realizationOffspring at hj ⊢
  rw [hstep]
  rcases hv : vertexAt F u with _ | ⟨v, p⟩
  · simp [addressStep]
  · rw [hv] at hj
    simp only at hj
    by_cases hj0 : j = 0
    · simp [addressStep, hj0]
    · have hlen : (childList F v p).length ≤ j - 1 := by omega
      simp [addressStep, hj0, List.getElem?_eq_none hlen]

/-- The plane realization of the tree of `F`, rooted at the point `1`. -/
noncomputable def realizationTree (F : Factorization n) : Tree :=
  ⟨realizationOffspring F, realizationOffspring_canonical F⟩

/-- The point at a plane address (`none` at absent addresses). -/
noncomputable def pointAt (F : Factorization n) (u : Address) : Option (Fin n) :=
  (vertexAt F u).map Prod.fst

/-- The edge marks of the realization: the parent edge of the vertex at `u` gets `c` times its
label (zero at the root and at absent addresses). -/
noncomputable def realizationMarks (F : Factorization n) (c : ℝ) : EdgeMarks ℝ := fun u =>
  match vertexAt F u with
  | some (v, some p) => c * (edgeTime F p v : ℝ)
  | _ => 0

/-- The raw edge-marked plane realization of the tree of `F`, edge labels multiplied by `c`. -/
noncomputable def realization (F : Factorization n) (c : ℝ) : EdgeMarkedTree ℝ :=
  (realizationTree F, realizationMarks F c)

/-- `E(F)` with edge labels multiplied by `c`: the pointed non-plane edge-labelled tree of `F`,
pointed at the point `1`, without vertex labels. -/
noncomputable def edgeTree (F : Factorization n) (c : ℝ) : PointedEdgeMarkedTree ℝ :=
  pointedShape (realization F c)

/-- Vertex labels at plane addresses, given a labelling of the points. -/
noncomputable def addressLabel (F : Factorization n) (lab : Fin n → ℤ) : Address → VertexLabel :=
  fun u => (pointAt F u).map lab

/-- `Tree(F)` with edge labels multiplied by `c`: the pointed edge- and vertex-labelled tree of
`F`, each point labelled by its paper label in `{1, …, n}`. -/
noncomputable def labelledTree (F : Factorization n) (c : ℝ) : PointedEVTree :=
  pointedEVShape (addressLabel F fun a => (a.val + 1 : ℤ)) (realization F c)

/-- `Tree(F̃)` with edge labels multiplied by `c`: the same tree, each point labelled by its signed
label in `{-⌊(n-1)/2⌋, …, ⌊n/2⌋}`. -/
noncomputable def signedTree (F : Factorization n) (c : ℝ) : PointedEVTree :=
  pointedEVShape (addressLabel F signedLabel) (realization F c)

end MinimalFactorizationTrajectories
