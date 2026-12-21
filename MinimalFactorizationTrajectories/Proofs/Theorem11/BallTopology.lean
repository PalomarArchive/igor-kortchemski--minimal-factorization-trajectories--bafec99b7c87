/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import MinimalFactorizationTrajectories.Proofs.Theorem11.WindowMatch
public import MinimalFactorizationTrajectories.Proofs.Theorem11.TimeAlignment

@[expose] public section

open BGW BGW.LocallyFinite BGW.Spine BGW.Skorokhod Filter Set
open scoped Topology

namespace MinimalFactorizationTrajectories.Proofs.Theorem11.Sweep

abbrev BallVertex (T : Tree) (H : ℕ) := {u : Address // Present T u ∧ u.length ≤ H}

def ballVertexEquiv (T : Tree) (H : ℕ) : (truncate H T).Vertex ≃ BallVertex T H where
  toFun u := ⟨PlaneTree.positiveAddress u.1, by
    simpa [PlaneTree.positiveAddress] using (pointed_isVertex_truncate_iff T H _).mp u.2⟩
  invFun u := ⟨u.1.map Nat.pred, (pointed_isVertex_truncate_iff T H _).mpr
    ⟨by simpa only [pointed_positiveAddress_map_pred_of_present u.2.1] using u.2.1,
      by simpa using u.2.2⟩⟩
  left_inv u := Subtype.ext (by simp [PlaneTree.positiveAddress, List.map_map, Function.comp_def])
  right_inv u := Subtype.ext (pointed_positiveAddress_map_pred_of_present u.2.1)

theorem ballVertexEquiv_adj {T : Tree} {H : ℕ} (u v : (truncate H T).Vertex) :
    (truncate H T).vertexGraph.Adj u v ↔
      TreeAdjacent T (ballVertexEquiv T H u).1 (ballVertexEquiv T H v).1 := by
  rw [pointed_vertexGraph_adj_iff]
  have h (a b : List ℕ) :
      a ≠ [] ∧ a.dropLast = b ↔
        PlaneTree.positiveAddress a ≠ [] ∧
          (PlaneTree.positiveAddress a).dropLast = PlaneTree.positiveAddress b := by
    have hmap (z : List ℕ) : (z.map Nat.succ).dropLast = z.dropLast.map Nat.succ := by
      induction z using List.reverseRecOn <;> simp_all
    simp only [PlaneTree.positiveAddress, hmap]
    refine and_congr ?_ ((List.map_injective_iff.mpr Nat.succ_injective).eq_iff).symm
    cases a <;> simp
  exact ⟨fun hUV => ⟨(ballVertexEquiv T H u).2.1, (ballVertexEquiv T H v).2.1,
      (or_congr (h u.1 v.1) (h v.1 u.1)).mp hUV⟩,
    fun hUV => (or_congr (h u.1 v.1) (h v.1 u.1)).mpr hUV.2.2⟩

noncomputable def ballMap {T S : Tree} {H : ℕ} (f : BallVertex T H ≃ BallVertex S H)
    (u : Address) : Address := by
  classical
  exact if h : Present T u ∧ u.length ≤ H then (f ⟨u, h⟩).1 else []

theorem ballMap_apply {T S : Tree} {H : ℕ} (f : BallVertex T H ≃ BallVertex S H)
    {u : Address} (h : Present T u ∧ u.length ≤ H) : ballMap f u = (f ⟨u, h⟩).1 := by
  simp [ballMap, h]

/-- Lift a finite plane-ball isomorphism to a comparison of the locally finite trees. -/
theorem exists_sweepBallComparison_of_planeIso
    {x y : EdgeMarkedTree (ℝ × VertexLabel)} {rx ry : VertexLabel} (hroot : rx = ry)
    {H : ℕ} {θ : ℝ ≃o ℝ}
    (f : (truncate H x.1).Vertex ≃ (truncate H y.1).Vertex)
    (hf : IsRootedPlaneTreeIso f)
    (hm : ∀ (u : (truncate H x.1).Vertex), u.1 ≠ [] →
      let a := x.2 (PlaneTree.positiveAddress u.1)
      let b := y.2 (PlaneTree.positiveAddress (f u).1)
      θ a.1 = b.1 ∧ a.2 = b.2) :
    ∃ B : SweepBallComparison (evReal x) (evReal y) H θ,
      ∀ u, Present x.1 u → u.length ≤ H →
        evVertexLabel ry y (B.forward u) = evVertexLabel rx x u := by
  let e := (ballVertexEquiv x.1 H).symm.trans (f.trans (ballVertexEquiv y.1 H))
  have ee (u : (truncate H x.1).Vertex) :
      e (ballVertexEquiv x.1 H u) = ballVertexEquiv y.1 H (f u) := by
    simp [e]
  have hdepth (u : BallVertex x.1 H) : (e u).1.length = u.1.length := by
    obtain ⟨v, rfl⟩ := (ballVertexEquiv x.1 H).surjective u
    rw [ee]
    change (PlaneTree.positiveAddress (f v).1).length = (PlaneTree.positiveAddress v.1).length
    simpa [PlaneTree.positiveAddress] using pointed_planeIso_length f hf.1 hf.2 v
  have hadj (u v : BallVertex x.1 H) : TreeAdjacent x.1 u.1 v.1 ↔
      TreeAdjacent y.1 (e u).1 (e v).1 := by
    obtain ⟨u, rfl⟩ := (ballVertexEquiv x.1 H).surjective u
    obtain ⟨v, rfl⟩ := (ballVertexEquiv x.1 H).surjective v
    rw [ee, ee, ← ballVertexEquiv_adj, ← ballVertexEquiv_adj]
    exact hf.2 u v
  have hmark (u : BallVertex x.1 H) (hu : u.1 ≠ []) :
      θ (x.2 u.1).1 = (y.2 (e u).1).1 ∧ (x.2 u.1).2 = (y.2 (e u).1).2 := by
    obtain ⟨v, rfl⟩ := (ballVertexEquiv x.1 H).surjective u
    rw [ee]
    exact hm v (fun hv => hu (congrArg PlaneTree.positiveAddress hv))
  have hne (u : BallVertex x.1 H) : (e u).1 ≠ [] ↔ u.1 ≠ [] := by
    simp only [← List.length_pos_iff, hdepth]
  refine ⟨⟨ballMap e, ballMap e.symm, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro u hu hH
    rw [ballMap_apply e ⟨hu, hH⟩, ballMap_apply e.symm (e ⟨u, hu, hH⟩).2,
      e.symm_apply_apply]
  · intro v hv hH
    rw [ballMap_apply e.symm ⟨hv, hH⟩, ballMap_apply e (e.symm ⟨v, hv, hH⟩).2,
      e.apply_symm_apply]
  · intro u hu hH
    rw [ballMap_apply e ⟨hu, hH⟩]
    exact (e ⟨u, hu, hH⟩).2.1
  · intro u hu hH
    rw [ballMap_apply e ⟨hu, hH⟩]
    exact hdepth ⟨u, hu, hH⟩
  · intro u v hH h
    have hvH := (length_le_of_adjacent h).trans (Nat.succ_le_of_lt hH)
    rw [ballMap_apply e ⟨h.1, hH.le⟩, ballMap_apply e ⟨h.2.1, hvH⟩]
    exact (hadj ⟨u, h.1, hH.le⟩ ⟨v, h.2.1, hvH⟩).mp h
  · intro u v hH h hu
    rw [ballMap_apply e ⟨hu, hH.le⟩] at h
    have hvH := length_le_of_adjacent h
    rw [hdepth] at hvH
    have hvH' : v.length ≤ H := hvH.trans (Nat.succ_le_of_lt hH)
    rw [ballMap_apply e.symm ⟨h.2.1, hvH'⟩]
    apply (hadj ⟨u, hu, hH.le⟩ (e.symm ⟨v, h.2.1, hvH'⟩)).mpr
    change TreeAdjacent y.1 _ _ at h
    simpa only [e.apply_symm_apply] using h
  · intro u v hH h
    have hvH := (length_le_of_adjacent h).trans (Nat.succ_le_of_lt hH)
    rw [ballMap_apply e ⟨h.1, hH.le⟩, ballMap_apply e ⟨h.2.1, hvH⟩]
    let a : BallVertex x.1 H := ⟨u, h.1, hH.le⟩
    let b : BallVertex x.1 H := ⟨v, h.2.1, hvH⟩
    change edgeLabel (evReal y) (e a).1 (e b).1 = θ (edgeLabel (evReal x) u v)
    have h' := (hadj a b).mp h
    have hparent (u v : BallVertex x.1 H) (h : TreeAdjacent x.1 u.1 v.1)
        (hp : u.1 ≠ [] ∧ u.1.dropLast = v.1) : (e u).1.dropLast = (e v).1 := by
      have hh := (hadj u v).mp h
      rcases hh.2.2 with h₁ | h₂
      · exact h₁.2
      · have hx := congrArg List.length hp.2
        have hy := congrArg List.length h₂.2
        have hpu := List.length_pos_iff.mpr hp.1
        simp only [List.length_dropLast, hdepth] at hx hy
        omega
    rcases h.2.2 with hp | hp
    · rw [edgeLabel_eq_mark_left h hp.1 hp.2.symm,
        edgeLabel_eq_mark_left h' ((hne a).mpr hp.1)
          (hparent a b h hp).symm]
      exact (hmark a hp.1).1.symm
    · rw [edgeLabel_eq_mark_right h hp.1 hp.2.symm,
        edgeLabel_eq_mark_right h' ((hne b).mpr hp.1)
          (hparent b a (treeAdjacent_comm h) hp).symm]
      exact (hmark b hp.1).1.symm
  · intro u hu hH
    change evVertexLabel ry y (ballMap e u) = evVertexLabel rx x u
    rw [ballMap_apply e ⟨hu, hH⟩]
    let a : BallVertex x.1 H := ⟨u, hu, hH⟩
    change evVertexLabel ry y (e a).1 = evVertexLabel rx x a.1
    by_cases h : a.1 ≠ []
    · simp [evVertexLabel, h, (hne a).mpr h, (hmark a h).2]
    · have h' : (e a).1 = [] := by
        by_contra hn
        exact h ((hne a).mp hn)
      have ha : a.1 = [] := by simpa using h
      simp [evVertexLabel, h', ha, hroot]


theorem present_of_append_singleton {T : Tree} {u : Address} {i : ℕ}
    (hu : Present T (u ++ [i])) : Present T u := by
  induction u generalizing T with
  | nil => exact present_nil T
  | cons j v ih => exact ⟨hu.1, hu.2.1, ih hu.2.2⟩

theorem present_dropLast {T : Tree} {u : Address} (hu : Present T u) :
    Present T u.dropLast := by
  induction u using List.reverseRecOn with
  | nil => exact present_nil T
  | append_singleton v i _ =>
      rw [List.dropLast_concat]
      exact present_of_append_singleton hu

/-- Sufficiently close finite EV balls have a matched ball with the same vertex labels
and a common uniformly small time change for all their edge marks. -/
theorem eventually_sweepBallComparison
    (r : VertexLabel) (x : EdgeMarkedTree (ℝ × VertexLabel)) (H : ℕ)
    (hd : GenuineLabelsDistinct (evReal x))
    (hmark : ∀ u v, TreeAdjacent x.1 u v → edgeLabel (evReal x) u v ∈ Ioo (0 : ℝ) 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ q in 𝓝 (⟨r, pointedShape x⟩ : PointedEVTree),
      ∀ (s : VertexLabel) (y : EdgeMarkedTree (ℝ × VertexLabel)),
        q = ⟨s, pointedShape y⟩ →
        ∃ (θ : ℝ ≃o ℝ) (σ : TimeChange 1)
          (B : SweepBallComparison (evReal x) (evReal y) H θ),
          θ 0 = 0 ∧ θ 1 = 1 ∧ (∀ t : Icc (0 : ℝ) 1, θ t = σ t) ∧
          (∀ t : Icc (0 : ℝ) 1, |(σ t : ℝ) - t| ≤ ε) ∧
          ∀ u, Present x.1 u → u.length ≤ H →
            evVertexLabel s y (B.forward u) = evVertexLabel r x u := by
  let T := truncate H x.1
  let ℓ := edgeMarkVector T x.2
  let a := fun i => (ℓ i).1
  let vertex (i : Fin (T.size - 1)) :=
    PlaneTree.positiveAddress (nonRootDfsAddress T i)
  have hp (i : Fin (T.size - 1)) : Present x.1 (vertex i) :=
    (ballVertexEquiv x.1 H (pointedPlaneNonRootVertex ⟨T, ℓ⟩ i)).2.1
  have hn (i : Fin (T.size - 1)) : vertex i ≠ [] := by
    simpa [vertex, PlaneTree.positiveAddress] using nonRootDfsAddress_ne_nil T i
  have ha (i : Fin (T.size - 1)) : a i ∈ Ioo (0 : ℝ) 1 := by
    have h : TreeAdjacent x.1 (vertex i) (vertex i).dropLast :=
      ⟨hp i, present_dropLast (hp i), Or.inl ⟨hn i, rfl⟩⟩
    have hh := hmark _ _ h
    rw [edgeLabel_eq_mark_left h (hn i) rfl] at hh
    exact hh
  have hi : Function.Injective a := by
    intro i j h
    by_contra hij
    apply hd (vertex i) (vertex j) (hn i) (hn j) (hp i) (hp j) _ h
    exact fun hv => hij (nonRootDfsAddress_injective T
      (List.map_injective_iff.mpr Nat.succ_injective hv))
  obtain ⟨δ, hδ, hδalign⟩ := exists_aligning_timeChange a ha hi hε
  let U : Set (Fin (T.size - 1) → ℝ × VertexLabel) :=
    {m | ∀ i, |(m i).1 - (ℓ i).1| < δ ∧ (m i).2 = (ℓ i).2}
  have hU : IsOpen U := by
    have heq : U = ⋂ i, {m : Fin (T.size - 1) → ℝ × VertexLabel |
        |(m i).1 - (ℓ i).1| < δ ∧ (m i).2 = (ℓ i).2} := by
      ext m
      simp [U]
    rw [heq]
    apply isOpen_iInter_of_finite
    intro i
    have hc : Continuous (fun m : Fin (T.size - 1) → ℝ × VertexLabel => m i) := continuous_apply i
    exact (isOpen_lt ((hc.fst.sub continuous_const).abs) continuous_const).inter
      ((isOpen_discrete {j : VertexLabel | j = (ℓ i).2}).preimage hc.snd)
  let V := pointedPlaneMk '' ((fun m => (⟨T, m⟩ : PointedPlaneRep (ℝ × VertexLabel))) '' U)
  have hV : IsOpen V := pointedPlaneMk_isOpenMap _ (isOpenMap_sigmaMk _ hU)
  let q₀ : PointedEVTree := ⟨r, pointedShape x⟩
  have hq₀ : (pointedEVTruncate H q₀).2 ∈ V :=
    ⟨⟨T, ℓ⟩, ⟨ℓ, fun i => ⟨by simpa using hδ, rfl⟩, rfl⟩, rfl⟩
  obtain ⟨hroot, hTr⟩ := (tendsto_pointedEV_iff q₀).mp (tendsto_id (x := 𝓝 q₀))
  have hTr' : Tendsto (fun q => (pointedEVTruncate H q).2) (𝓝 q₀)
      (𝓝 (pointedEVTruncate H q₀).2) := continuous_snd.continuousAt.tendsto.comp (hTr H)
  filter_upwards [hroot, hTr' (hV.mem_nhds hq₀)] with q hr hq
  intro s y hy
  subst q
  obtain ⟨_, ⟨m, hm, rfl⟩, heq⟩ := hq
  obtain ⟨f, hf, hfm⟩ := (pointedPlaneMk_eq_iff _ _).mp heq
  obtain ⟨θ, σ, h0, h1, hnodes, hθσ, hdisp⟩ :=
    hδalign (fun i => (m i).1) (fun i => (hm i).1)
  have hmarks (u : (truncate H x.1).Vertex) (hu : u.1 ≠ []) :
      let a := x.2 (PlaneTree.positiveAddress u.1)
      let b := y.2 (PlaneTree.positiveAddress (f u).1)
      θ a.1 = b.1 ∧ a.2 = b.2 := by
    let i := pointedPlaneIndexOfVertex u hu
    have hui : nonRootDfsAddress T i = u.1 := nonRootDfsAddress_pointedPlaneIndexOfVertex u hu
    obtain ⟨j, hj, hjm⟩ := hfm i
    have hfu : (f u).1 = nonRootDfsAddress (truncate H y.1) j := by
      have hue : u = pointedPlaneNonRootVertex (⟨T, m⟩ :
          PointedPlaneRep (ℝ × VertexLabel)) i := Subtype.ext hui.symm
      rw [hue]
      exact hj
    have hsrc : ℓ i = x.2 (PlaneTree.positiveAddress u.1) :=
      congrArg (fun v => x.2 (PlaneTree.positiveAddress v)) hui
    have htgt : m i = y.2 (PlaneTree.positiveAddress (f u).1) :=
      hjm.trans (congrArg (fun v => y.2 (PlaneTree.positiveAddress v)) hfu.symm)
    dsimp only
    rw [← hsrc, ← htgt]
    exact ⟨hnodes i, (hm i).2.symm⟩
  obtain ⟨B, hB⟩ := exists_sweepBallComparison_of_planeIso hr.symm f hf hmarks
  exact ⟨θ, σ, B, h0, h1, hθσ, hdisp, hB⟩

end MinimalFactorizationTrajectories.Proofs.Theorem11.Sweep
