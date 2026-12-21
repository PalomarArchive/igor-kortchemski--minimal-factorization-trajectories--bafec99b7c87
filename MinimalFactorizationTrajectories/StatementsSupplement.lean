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
import MinimalFactorizationTrajectories.Proofs.Lemma211
import MinimalFactorizationTrajectories.Proofs.Lemma211Plane
import MinimalFactorizationTrajectories.Proofs.HorizontalSymmetry

/-!
# Supplementary statements of [FerayKortchemski2019]

Approved after the freeze of `Statements.lean` (2026-12-21), frozen by a second record:
Lemma 2.11 (`lem:Find_Continuous`) in its two cases, non-plane pointed and plane, and the
generating-function identity `eq:Horizontal_Symmetry` of Section 4, an additional result (a numbered
equation, not a theorem environment).
-/

@[expose] public section

open Filter Topology
open BGW BGW.LocallyFinite BGW.Spine

namespace MinimalFactorizationTrajectories

/-- **Lemma 2.11** (`lem:Find_Continuous`). If edge-labelled trees `T_n` with `n` vertices and
distinct labels converge locally to a one-ended tree `T` with distinct labels satisfying (I) and
(D), then `Find_{⌊n/2⌋} ∘ OFind_{⌊(n-1)/2⌋}(T_n)` converges locally to
`Find_∞ ∘ OFind_∞(T)`. (Indexed by `T_{m+1} = q m`.) -/
theorem lemma_2_11 {q : ℕ → PointedEdgeMarkedTree ℝ} {q₀ : PointedEdgeMarkedTree ℝ}
    (_hq : Tendsto q atTop (𝓝 q₀)) (_hone : PointedOneEnded q₀)
    (_hI : PointedNoInfiniteIncreasingPath q₀) (_hD : PointedNoInfiniteDecreasingPath q₀)
    (_hdistinct : pointedGenuineLabelsDistinct q₀)
    (_hdistinctn : ∀ m, pointedGenuineLabelsDistinct (q m))
    (_hsize : ∀ m, pointedSize (q m) = m + 1) :
    Tendsto (fun m => pointedFindOFind ((m + 1) / 2) (m / 2) (q m)) atTop
      (𝓝 (pointedFindOFindInfty q₀)) := by
  exact tendsto_pointedFindOFind_half_of_tendsto _hq _hone _hI _hD _hdistinct _hdistinctn _hsize


/-- **Lemma 2.11, plane case** (`lem:Find_Continuous`). If plane edge-labelled trees `T_{m+1} = x m`
with `m + 1` vertices and distinct labels converge locally to a one-ended plane tree `t` with distinct
labels satisfying (I) and (D) — every ball of `x m` eventually has the shape of that of `t`, and the
edge labels converge — then the vertex labels of `Find_{⌊n/2⌋} ∘ OFind_{⌊(n-1)/2⌋}(T_n)` eventually
agree with those of `Find_∞ ∘ OFind_∞(t)` on every ball. Since Find and OFind keep the tree and its
edge labels, this is the local convergence of the EV-labelled trees. -/
theorem lemma_2_11_plane {x : ℕ → EdgeMarkedTree ℝ} {t : EdgeMarkedTree ℝ}
    (_hshape : ∀ h, ∀ᶠ m in atTop, truncate h (x m).1 = truncate h t.1)
    (_hmarks : ∀ u, u ≠ [] → Present t.1 u →
      Tendsto (fun m => (x m).2 u) atTop (𝓝 (t.2 u)))
    (_hone : OneEnded t.1)
    (_hI : NoInfiniteIncreasingPath t)
    (_hD : NoInfiniteDecreasingPath t)
    (_hd : GenuineLabelsDistinct t)
    (_hdn : ∀ m, GenuineLabelsDistinct (x m))
    (_hsize : ∀ m, vertexCount (x m).1 = m + 1) :
    ∀ h, ∀ᶠ m in atTop, ∀ u, Present (truncate h t.1).toLocallyFinite u →
      findOFindLabel ((m + 1) / 2) (m / 2) (x m) u = findOFindLabelInfty t u := by
  exact Proofs.Lemma211Plane.lemma_2_11_plane _hshape _hmarks _hone _hI _hD _hd _hdn _hsize

/-- **Equation (`eq:Horizontal_Symmetry`)**, Section 4. For `1 ≤ j ≤ n`,
`∑_F x^{#T^F_1} y^{#M^F_j} = ∑_F x^{#T^F_1} y^{#M^F_{n+1-j}}`, the sums over minimal factorizations
of the `n`-cycle, as an identity in any commutative semiring (`Fin.rev j` is the point `n + 1 - j`
in the convention that `a : Fin n` is the point `a + 1`). -/
theorem horizontal_symmetry {R : Type*} [CommSemiring R]
    (n : ℕ) (hn : 1 ≤ n) (j : Fin n) (x y : R) :
    (∑ F : Factorization n,
      x ^ (transpositionTimes F ⟨0, hn⟩).card * y ^ (movingTimes F j).card) =
    ∑ F : Factorization n,
      x ^ (transpositionTimes F ⟨0, hn⟩).card * y ^ (movingTimes F (Fin.rev j)).card := by
  exact Proofs.HorizontalSymmetry.horizontal_symmetry n hn j x y

end MinimalFactorizationTrajectories
