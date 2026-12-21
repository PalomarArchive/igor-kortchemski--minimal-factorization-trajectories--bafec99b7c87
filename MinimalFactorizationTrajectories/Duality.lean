/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import MinimalFactorizationTrajectories.Basic

/-!
# The Goulden–Yong duality and the bijection `𝓑`

Section 4 of [FerayKortchemski2019]. The tree `ℰ(F)` of a factorization `F` is drawn in the
closed unit disk with the point `j` on the circle (in clockwise order), each transposition
`τ_t = (a b)` drawn as the chord `[a, b]` with label `t`. The chords do not cross, and each face
of the drawing contains exactly one arc `(j, j + 1)` of the circle (indices modulo `n`), so the
faces are indexed by the arcs. The dual tree `ℰ^†(F)` has one vertex per face, labelled by the
index `j` of its arc, and joins two faces separated by a single chord of `ℰ(F)`, with that
chord's label; `ℰ̄^†(F)` replaces each label `t` by `n - t`.

We use the combinatorial form of this description, which needs no planar topology. With the
paper's point `a + 1` stored as `a : Fin n`, the arc `j : Fin n` runs from the point `j` to the
point `j + 1` (modulo `n`). The chord `(a b)`, `a < b`, splits the arcs into those with
`a ≤ j < b` and the others; it separates two arcs when they lie on different sides. Two faces
are adjacent in `ℰ(F)` exactly when a single chord separates their arcs.
-/

@[expose] public section

namespace MinimalFactorizationTrajectories

variable {n : ℕ}

/-- The arc `j` (from the point `j` to the point `j + 1`) lies on the inner side of the chord of
the transposition `σ = (a b)`, `a < b`: `a ≤ j < b`. -/
def ArcInside (σ : Equiv.Perm (Fin n)) (j : Fin n) : Prop :=
  ∃ a b : Fin n, a < b ∧ σ = Equiv.swap a b ∧ a ≤ j ∧ j < b

/-- The chord of `τ_t` separates the arcs `j` and `k`. -/
def SeparatedBy (F : Factorization n) (t : ℕ) (j k : Fin n) : Prop :=
  Xor (ArcInside (transposition F t) j) (ArcInside (transposition F t) k)

/-- `ℰ̄^†(F)` has an edge between the faces of the arcs `j` and `k`, with label `s`: exactly one
chord of `ℰ(F)` separates them, and its label is `n - s`. -/
def DualEdge (F : Factorization n) (j k : Fin n) (s : ℕ) : Prop :=
  1 ≤ s ∧ s ≤ n - 1 ∧ SeparatedBy F (n - s) j k ∧
    ∀ t, 1 ≤ t → t ≤ n - 1 → SeparatedBy F t j k → t = n - s

/-- The drawing `ℰ(G)` of `G` is `ℰ̄^†(F)`: for every label `1 ≤ s ≤ n - 1` and points `j ≠ k`,
the transposition of `G` with label `s` is `(j k)` exactly when `ℰ̄^†(F)` has the edge `{j, k}`
with label `s`. -/
def IsDualFactorization (F G : Factorization n) : Prop :=
  ∀ s, 1 ≤ s → s ≤ n - 1 → ∀ j k : Fin n, j ≠ k →
    (DualEdge F j k s ↔ transposition G s = Equiv.swap j k)

/-- The factorization `𝓑(F)` of Lemma 4.1 (`F` itself when it does not exist or is not unique, a
junk value: Lemma 4.1 rules this out). -/
noncomputable def dualFactorization (F : Factorization n) : Factorization n := by
  classical
  exact if h : ∃! G, IsDualFactorization F G then Classical.choose h.exists else F

end MinimalFactorizationTrajectories
