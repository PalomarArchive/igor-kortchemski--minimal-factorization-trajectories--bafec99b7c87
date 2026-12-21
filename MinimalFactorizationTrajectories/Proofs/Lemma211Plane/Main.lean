/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import MinimalFactorizationTrajectories.Trajectories
public import MinimalFactorizationTrajectories.Laws
public import MinimalFactorizationTrajectories.Duality
public import MinimalFactorizationTrajectories.Proofs.Lemma210
public import BGW.Spine.ShapeExplorationLimit
import all BGW.Spine.ExplorationLabelAux

/-!
# Proof of Lemma 2.11, plane case

Finite determination of the composed exploration label on each fixed ball of the limiting tree,
combined with the finite-budget stability of the greedy exploration and Lemma 2.10.
-/

@[expose] public section

open Filter Set
open BGW BGW.LocallyFinite BGW.Spine
open scoped Topology

namespace MinimalFactorizationTrajectories.Proofs.Lemma211Plane

/-- The first index is found by `List.find?` on `List.range k` when it satisfies the predicate. -/
theorem findRange_zero_eq_some (p : ℕ → Bool) (hp : p 0 = true) {k : ℕ} (hk : 1 ≤ k) :
    (List.range k).find? p = some 0 := by
  apply List.find?_eq_some_iff_getElem.mpr
  refine ⟨?_, 0, ?_, ?_, ?_⟩
  · simpa using hp
  · simp; omega
  · simp
  · intro j hj
    omega

/-- A vertex of a truncated tree is a vertex of the original tree. -/
theorem present_of_present_truncate {T : Tree} {r : ℕ} {u : Address}
    (hu : Present (truncate r T).toLocallyFinite u) : Present T u := by
  obtain ⟨v, rfl⟩ := PlaneTree.exists_positiveAddress_of_present hu
  exact ((pointed_isVertex_truncate_iff T r v).mp
    ((PlaneTree.present_toLocallyFinite (truncate r T) v).mp hu)).1

/-- The forward exploration visits the root at step zero, so its finite label is `1` whenever
the budget is positive. -/
theorem findLabel_nil_of_one_le (x : EdgeMarkedTree ℝ) {k : ℕ} (hk : 1 ≤ k) :
    findLabel k x [] = some 1 := by
  unfold findLabel
  rw [findRange_zero_eq_some (fun i => decide ((findStep x)^[i] [] = [])) (by simp) hk]
  simp

/-- The composed finite exploration labels the root by `1` whenever the forward budget is
positive. -/
theorem findOFindLabel_nil_of_one_le (x : EdgeMarkedTree ℝ) {k k' : ℕ} (hk : 1 ≤ k) :
    findOFindLabel k k' x [] = some 1 := by
  unfold findOFindLabel
  rw [findLabel_nil_of_one_le x hk]
  simp

/-- The infinite composed exploration labels the root by `1`. -/
theorem findOFindLabelInfty_nil (x : EdgeMarkedTree ℝ) :
    findOFindLabelInfty x [] = some 1 := by
  unfold findOFindLabelInfty findLabelInfty
  have h : ∃ i, (findStep x)^[i] [] = ([] : Address) := ⟨0, rfl⟩
  rw [dite_eq_left h]
  have hmin : Nat.find h = 0 := Nat.eq_zero_of_le_zero (Nat.find_min' h rfl)
  simp [hmin]

/-- **Lemma 2.11, plane case** (`lem:Find_Continuous`). If plane edge-labelled trees `x m` with
`m + 1` vertices and distinct labels converge locally to a one-ended plane tree `t` with distinct
labels satisfying (I) and (D), then the finite labels `Find_{⌊(m+1)/2⌋} ∘ OFind_{⌊m/2⌋}(x m)`
eventually agree with `Find_∞ ∘ OFind_∞(t)` on every finite ball. -/
theorem lemma_2_11_plane {x : ℕ → EdgeMarkedTree ℝ} {t : EdgeMarkedTree ℝ}
    (hshape : ∀ h, ∀ᶠ m in atTop, truncate h (x m).1 = truncate h t.1)
    (hmarks : ∀ u, u ≠ [] → Present t.1 u →
      Tendsto (fun m => (x m).2 u) atTop (𝓝 (t.2 u)))
    (hone : OneEnded t.1)
    (hI : NoInfiniteIncreasingPath t)
    (hD : NoInfiniteDecreasingPath t)
    (hd : GenuineLabelsDistinct t)
    (hdn : ∀ m, GenuineLabelsDistinct (x m))
    (hsize : ∀ m, vertexCount (x m).1 = m + 1) :
    ∀ h, ∀ᶠ m in atTop, ∀ u, Present (truncate h t.1).toLocallyFinite u →
      findOFindLabel ((m + 1) / 2) (m / 2) (x m) u = findOFindLabelInfty t u := by
  intro h
  let T := truncate h t.1
  have hfinT : FiniteVertices T.toLocallyFinite := PlaneTree.finiteVertices_toLocallyFinite T
  let s : Finset Address := hfinT.toFinset
  have hmem : ∀ u, u ∈ s ↔ Present T.toLocallyFinite u := fun u => hfinT.mem_toFinset
  have hmain : ∀ᶠ m in atTop, ∀ u ∈ s, Present T.toLocallyFinite u →
      findOFindLabel ((m + 1) / 2) (m / 2) (x m) u = findOFindLabelInfty t u := by
    rw [Finset.eventually_all]
    intro u hu_mem
    have hu_ball : Present T.toLocallyFinite u := (hmem u).mp hu_mem
    by_cases hnil : u = []
    · subst u
      filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with m hm _
      rw [findOFindLabel_nil_of_one_le (x m) (by omega), findOFindLabelInfty_nil t]
    · have hu_pres : Present t.1 u := present_of_present_truncate hu_ball
      obtain ⟨z, hz, _⟩ :=
        MinimalFactorizationTrajectories.Proofs.Lemma210.lemma_2_10 t hone hI hD hd u hu_pres
      obtain ⟨K, hK⟩ := findOFindLabel_eventually_budget t
        (hz.elim (fun h => Or.inl ⟨z, h⟩) (fun h => Or.inr ⟨z, h⟩))
      obtain ⟨r, su, hdet⟩ := exists_determinedWithin_findOFindLabel t hI hD K K u
      have hK_eq : findOFindLabel K K t u = findOFindLabelInfty t u :=
        (hK K K le_rfl le_rfl).1
      have hK_ne : findOFindLabel K K t u ≠ none := (hK K K le_rfl le_rfl).2
      have hℓ : ∀ v ∈ su, Tendsto (fun m => (x m).2 v) atTop (𝓝 (t.2 v)) := by
        intro v hv
        obtain ⟨hv_ne, hv_ball⟩ := hdet.1 v hv
        exact hmarks v hv_ne (present_of_present_truncate hv_ball)
      have hne : ∀ v ∈ su, ∀ w ∈ su, v ≠ w → t.2 v ≠ t.2 w := by
        intro v hv w hw hvw
        obtain ⟨hv_ne, hv_ball⟩ := hdet.1 v hv
        obtain ⟨hw_ne, hw_ball⟩ := hdet.1 w hw
        exact hd v w hv_ne hw_ne (present_of_present_truncate hv_ball)
          (present_of_present_truncate hw_ball) hvw
      have heq_eventually : ∀ᶠ m in atTop,
          findOFindLabel K K (x m) u = findOFindLabel K K t u :=
        eventually_obs_eq_of_determinedWithin hdet hℓ hne (hshape r)
      filter_upwards [heq_eventually, Filter.eventually_ge_atTop (2 * K)] with m heq hm _
      have hxfin : FiniteVertices (x m).1 := by
        apply Set.finite_of_ncard_pos
        change 0 < vertexCount (x m).1
        rw [hsize m]
        exact Nat.succ_pos m
      have hbudget : ((m + 1) / 2) + (m / 2) + 1 ≤ vertexCount (x m).1 := by
        rw [hsize m]
        omega
      have hx_some : findOFindLabel K K (x m) u ≠ none := by
        rw [heq]
        exact hK_ne
      have hmono := findOFindLabel_mono_of_some (K := K) (K' := K)
        (k := (m + 1) / 2) (k' := m / 2) hxfin (hdn m)
        (by omega) (by omega) hbudget hx_some
      rw [hmono, heq, hK_eq]
  filter_upwards [hmain] with m hm u hu
  exact hm u ((hmem u).mpr hu) hu

end MinimalFactorizationTrajectories.Proofs.Lemma211Plane
