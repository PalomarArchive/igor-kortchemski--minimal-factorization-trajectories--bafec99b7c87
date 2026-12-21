/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import MinimalFactorizationTrajectories.Proofs.Theorem11.SignedLabels
public import MinimalFactorizationTrajectories.Proofs.Theorem11.EVWindow
public import MinimalFactorizationTrajectories.Proofs.Theorem11.ScalingSweep

/-!
# The finite window as an EV-window

The rescaled symmetric tree `signedTree F (1/n)` may be viewed as a raw EV-labelled tree; its
EV-window is exactly `finiteWindow F A`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open BGW BGW.LocallyFinite BGW.Spine
open scoped Topology

namespace MinimalFactorizationTrajectories.Proofs.Theorem11

namespace Sweep

open MinimalFactorizationTrajectories.Proofs.Lemma26

theorem toPath_congr {f g : ℝ → ℝ} (h : ∀ t ∈ Set.Icc (0 : ℝ) 1, f t = g t) :
    toPath f = toPath g := by
  have hfun : (fun t : Set.Icc (0 : ℝ) 1 => f t) =
      (fun t : Set.Icc (0 : ℝ) 1 => g t) := by
    funext t
    exact h t t.2
  unfold toPath
  by_cases hc : IsCadlag (fun t : Set.Icc (0 : ℝ) 1 => f t)
  · have hc' : IsCadlag (fun t : Set.Icc (0 : ℝ) 1 => g t) := hfun ▸ hc
    rw [dite_eq_left hc, dite_eq_left hc']
    apply DFunLike.ext
    intro t
    exact congrFun hfun t
  · have hc' : ¬ IsCadlag (fun t : Set.Icc (0 : ℝ) 1 => g t) := hfun ▸ hc
    rw [dite_eq_right hc, dite_eq_right hc']

theorem realization_eq_scaleMarks {n : ℕ} (F : Factorization n) (c : ℝ) :
    realization F c = scaleMarks c (realization F 1) := by
  apply Prod.ext
  · rfl
  · funext u
    cases h : vertexAt F u with
    | none => simp [realization, realizationMarks, scaleMarks, h]
    | some vp =>
        rcases vp with ⟨v, p⟩
        cases p <;> simp [realization, realizationMarks, scaleMarks, h]

theorem sweepVertex_realization_scale {n : ℕ} (hn2 : 2 ≤ n) (F : Factorization n)
    {c : ℝ} (hc : 0 < c) (u : Address) (t : ℝ) :
    sweepVertex (realization F c) u t = sweepVertex (realization F 1) u (t / c) := by
  rw [realization_eq_scaleMarks]
  exact sweepVertex_scaleMarks (realization F 1)
    (genuineLabelsDistinct_realization (by omega) F) hc u t

theorem div_one_div_eq_mul {n : ℕ} (hn : 0 < n) (t : ℝ) :
    t / (1 / (n : ℝ)) = (n : ℝ) * t := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  field_simp

theorem realization_edgeLabel_int {n : ℕ} (hn : 1 ≤ n) (F : Factorization n) (u v : Address) :
    ∃ m : ℤ, edgeLabel (realization F 1) u v = (m : ℝ) := by
  by_cases hadj : TreeAdjacent (realizationTree F) u v
  · obtain ⟨p, q, -, -, -, hlabel⟩ := pointAt_exists_of_treeAdjacent hn F hadj
    refine ⟨(edgeTime F p q : ℤ), ?_⟩
    rw [hlabel]
    norm_num
  · refine ⟨0, ?_⟩
    unfold edgeLabel
    simp only [realization, hadj, ite_false, Int.cast_zero]

theorem sweepAt_floor_of_int_edgeLabel {x : EdgeMarkedTree ℝ}
    (hint : ∀ u v, TreeAdjacent x.1 u v → ∃ m : ℤ, edgeLabel x u v = (m : ℝ))
    {u w : Address} {t : ℝ} :
    SweepAt x u t w ↔ SweepAt x u (⌊t⌋ : ℝ) w := by
  let r₁ : Option ℝ × Address → Option ℝ × Address → Prop :=
    fun s s' => SweepStep x s s' ∧ edgeLabel x s.2 s'.2 ≤ t
  let r₂ : Option ℝ × Address → Option ℝ × Address → Prop :=
    fun s s' => SweepStep x s s' ∧ edgeLabel x s.2 s'.2 ≤ (⌊t⌋ : ℝ)
  have hstep : ∀ s s' : Option ℝ × Address, r₁ s s' ↔ r₂ s s' := by
    intro s s'
    constructor
    · rintro ⟨h, hle⟩
      obtain ⟨m, hm⟩ := hint s.2 s'.2 (sweepStep_eligible h)
      refine ⟨h, ?_⟩
      rw [hm] at hle ⊢
      exact_mod_cast (Int.le_floor.mpr hle)
    · rintro ⟨h, hle⟩
      obtain ⟨m, hm⟩ := hint s.2 s'.2 (sweepStep_eligible h)
      refine ⟨h, ?_⟩
      rw [hm] at hle ⊢
      have hle' : m ≤ ⌊t⌋ := by exact_mod_cast hle
      exact_mod_cast (Int.le_floor.mp hle')
  have hchain_iff : ∀ a b : Option ℝ × Address,
      Relation.ReflTransGen r₁ a b ↔ Relation.ReflTransGen r₂ a b := by
    intro a b
    constructor
    · intro h
      induction h with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hst ih => exact ih.tail ((hstep _ _).mp hst)
    · intro h
      induction h with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hst ih => exact ih.tail ((hstep _ _).mpr hst)
  have hterm_iff : ∀ b : Option ℝ, ∀ w : Address,
      (∀ z, SweepCandidate x b w z → t < edgeLabel x w z) ↔
      (∀ z, SweepCandidate x b w z → (⌊t⌋ : ℝ) < edgeLabel x w z) := by
    intro b w
    constructor
    · intro h z hz
      obtain ⟨m, hm⟩ := hint w z hz.1.1
      have ht := h z hz
      rw [hm] at ht ⊢
      exact_mod_cast (Int.floor_lt.mpr ht)
    · intro h z hz
      obtain ⟨m, hm⟩ := hint w z hz.1.1
      have ht := h z hz
      rw [hm] at ht ⊢
      have ht' : ⌊t⌋ < m := by exact_mod_cast ht
      exact_mod_cast (Int.floor_lt.mp ht')
  constructor
  · rintro ⟨b, hchain, hpres, hterm⟩
    exact ⟨b, (hchain_iff _ _).mp hchain, hpres, (hterm_iff b w).mp hterm⟩
  · rintro ⟨b, hchain, hpres, hterm⟩
    exact ⟨b, (hchain_iff _ _).mpr hchain, hpres, (hterm_iff b w).mpr hterm⟩

/-- Raw EV-labelled realization of the signed tree of `F`. -/
noncomputable def signedEVBody {n : ℕ} (F : Factorization n) (c : ℝ) :
    EdgeMarkedTree (ℝ × VertexLabel) :=
  (realizationTree F,
    fun u => (realizationMarks F c u, if u = [] then none else addressLabel F signedLabel u))

/-- Root label of the signed EV-tree of `F`. -/
noncomputable def signedEVRoot {n : ℕ} (F : Factorization n) : VertexLabel :=
  addressLabel F signedLabel []

theorem evReal_signedEVBody {n : ℕ} (F : Factorization n) (c : ℝ) :
    evReal (signedEVBody F c) = realization F c := rfl

theorem evVertexLabel_signedEVBody {n : ℕ} (F : Factorization n) (c : ℝ) (u : Address) :
    evVertexLabel (signedEVRoot F) (signedEVBody F c) u = addressLabel F signedLabel u := by
  unfold evVertexLabel signedEVRoot signedEVBody
  by_cases hu : u = []
  · subst hu
    rfl
  · simp [hu]

theorem evVertex_signedEVBody {n : ℕ} [NeZero n] (hn2 : 2 ≤ n) (F : Factorization n)
    {c : ℝ} {i : ℤ} (hi : i ∈ signedSet n) :
    evVertex (signedEVRoot F) (signedEVBody F c) i = addressOfPoint F (signedPoint n i) := by
  classical
  let a := signedPoint n i
  let u0 := addressOfPoint F a
  have hu0 : Present (realizationTree F) u0 := present_addressOfPoint hn2 F a
  have hpoint0 : pointAt F u0 = some a := pointAt_addressOfPoint hn2 F a
  have hlabel0 : addressLabel F signedLabel u0 = some i := by
    unfold addressLabel
    rw [hpoint0]
    exact congrArg (fun z : ℤ => (some z : VertexLabel)) (signedLabel_signedPoint hi)
  have hpres0 : Present (signedEVBody F c).1 u0 := by simpa [signedEVBody] using hu0
  have hex : ∃ u : Address, Present (signedEVBody F c).1 u ∧
      evVertexLabel (signedEVRoot F) (signedEVBody F c) u = some i :=
    ⟨u0, hpres0, by rw [evVertexLabel_signedEVBody]; exact hlabel0⟩
  unfold evVertex
  rw [dite_eq_left hex]
  have hspec := Classical.choose_spec hex
  obtain ⟨hpres, hvlabel⟩ := hspec
  rw [evVertexLabel_signedEVBody] at hvlabel
  have hpres' : Present (realizationTree F) (Classical.choose hex) := by
    simpa [signedEVBody] using hpres
  obtain ⟨b, hb⟩ := pointAt_exists_of_present (by omega : 1 ≤ n) F hpres'
  have hlabel : signedLabel b = i := by
    unfold addressLabel at hvlabel
    rw [hb] at hvlabel
    exact Option.some.inj hvlabel
  have hb_eq : b = a := by
    rw [← signedPoint_signedLabel b, hlabel]
  have hu_eq : Classical.choose hex = u0 := by
    exact pointAt_injective' (by omega : 1 ≤ n) F hpres' hu0 hb (by rw [hb_eq, hpoint0])
  exact hu_eq

theorem noInfiniteIncreasingPath_realization {n : ℕ} (hn : 1 ≤ n) (F : Factorization n) :
    NoInfiniteIncreasingPath (realization F 1) := by
  rintro ⟨p, hp, hpath⟩
  exact (Set.infinite_of_injective_forall_mem hp (fun m => (hpath m).1.1))
    (finiteVertices_realization hn F)

theorem sweepVertex_floor_of_int_edgeLabel {x : EdgeMarkedTree ℝ}
    (hdistinct : GenuineLabelsDistinct x)
    (hint : ∀ u v, TreeAdjacent x.1 u v → ∃ m : ℤ, edgeLabel x u v = (m : ℝ))
    {u : Address} {t : ℝ} :
    sweepVertex x u t = sweepVertex x u (⌊t⌋ : ℝ) := by
  classical
  by_cases hex1 : ∃ w, SweepAt x u t w
  · have hex2 : ∃ w, SweepAt x u (⌊t⌋ : ℝ) w := by
      obtain ⟨w, hw⟩ := hex1
      exact ⟨w, (sweepAt_floor_of_int_edgeLabel (x := x) hint (u := u) (w := w) (t := t)).mp hw⟩
    unfold sweepVertex
    rw [dite_eq_left hex1, dite_eq_left hex2]
    refine sweepAt_unique (x := x) (v := u) (t := t) hdistinct
      (Classical.choose_spec hex1) ?_
    exact (sweepAt_floor_of_int_edgeLabel (x := x) hint (u := u)
      (w := Classical.choose hex2) (t := t)).mpr (Classical.choose_spec hex2)
  · have hex2 : ¬ ∃ w, SweepAt x u (⌊t⌋ : ℝ) w := by
      intro h
      obtain ⟨w, hw⟩ := h
      exact hex1 ⟨w, (sweepAt_floor_of_int_edgeLabel (x := x) hint (u := u) (w := w) (t := t)).mpr hw⟩
    unfold sweepVertex
    rw [dite_eq_right hex1, dite_eq_right hex2]

theorem evTrajectory_signedEVBody {n : ℕ} [NeZero n] (hn2 : 2 ≤ n) (F : Factorization n)
    {i : ℤ} (hi : i ∈ signedSet n) {t : ℝ} (ht0 : 0 ≤ t) :
    evTrajectory (signedEVRoot F) (signedEVBody F (1 / (n : ℝ))) i t =
      trajectory F i ⌊(n : ℝ) * t⌋.toNat := by
  unfold evTrajectory
  rw [evVertex_signedEVBody hn2 F hi, evReal_signedEVBody, evVertexLabel_signedEVBody]
  have hnpos : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have hscale : sweepVertex (realization F (1 / (n : ℝ)))
        (addressOfPoint F (signedPoint n i)) t =
      sweepVertex (realization F 1) (addressOfPoint F (signedPoint n i)) ((n : ℝ) * t) := by
    rw [sweepVertex_realization_scale hn2 F (by positivity) _ t, div_one_div_eq_mul (by omega) t]
  rw [hscale]
  have ht_nonneg : 0 ≤ (n : ℝ) * t := mul_nonneg (by positivity) ht0
  rw [sweepVertex_floor_of_int_edgeLabel (genuineLabelsDistinct_realization (by omega) F)
    (fun u v _ => realization_edgeLabel_int (by omega) F u v)]
  have hfloor_cast : ((⌊(n : ℝ) * t⌋ : ℤ) : ℝ) = ((⌊(n : ℝ) * t⌋.toNat : ℕ) : ℝ) := by
    have hnn : 0 ≤ ⌊(n : ℝ) * t⌋ := Int.floor_nonneg.mpr ht_nonneg
    exact_mod_cast (Int.toNat_of_nonneg hnn).symm
  rw [hfloor_cast]
  have hw_pres : Present (realizationTree F)
      (sweepVertex (realization F 1) (addressOfPoint F (signedPoint n i))
        ((⌊(n : ℝ) * t⌋.toNat : ℕ) : ℝ)) := by
    obtain ⟨_, _, hp, _⟩ := sweepAt_sweepVertex (noInfiniteIncreasingPath_realization (by omega) F)
      (genuineLabelsDistinct_realization (by omega) F)
      (present_addressOfPoint hn2 F (signedPoint n i)) _
    exact hp
  obtain ⟨a, ha⟩ := pointAt_exists_of_present (by omega : 1 ≤ n) F hw_pres
  unfold addressLabel
  rw [ha]
  have htraj := trajectory_eq_sweepVertex (n := n) hn2 F i ⌊(n : ℝ) * t⌋.toNat
  simp only [Option.map_some, Option.getD_some]
  rw [htraj, ha]
  rfl

theorem trajectory_ge {n : ℕ} [NeZero n] (hn : 1 ≤ n) (F : Factorization n) (i : ℤ)
    {k : ℕ} (hk : n - 1 ≤ k) : trajectory F i k = trajectory F i (n - 1) := by
  unfold trajectory
  rw [partialProduct_ge hn F hk, partialProduct_ge hn F le_rfl]

theorem evWindowSet_signedEVBody {n : ℕ} [NeZero n] (hn2 : 2 ≤ n) (F : Factorization n) (A : ℝ) :
    evWindowSet (signedEVRoot F) (signedEVBody F (1 / (n : ℝ))) A = ↑(finiteWindowIndex F A) := by
  have hn : 1 ≤ n := by omega
  ext i
  constructor
  · rintro ⟨⟨u, hu, hulabel⟩, t, ht, hval⟩
    rw [Finset.mem_coe, finiteWindowIndex, Finset.mem_filter]
    obtain ⟨b, hb⟩ := pointAt_exists_of_present hn F hu
    rw [evVertexLabel_signedEVBody] at hulabel
    have hlabel : signedLabel b = i := by
      unfold addressLabel at hulabel
      rw [hb] at hulabel
      exact Option.some.inj hulabel
    have hi : i ∈ signedSet n := by rw [← hlabel]; exact signedLabel_mem_signedSet b
    refine ⟨hi, ?_⟩
    have hval' := hval
    rw [evTrajectory_signedEVBody hn2 F hi ht.1] at hval'
    let K := ⌊(n : ℝ) * t⌋.toNat
    have hK_le : K ≤ n := by
      have h1 : (n : ℝ) * t ≤ (n : ℝ) := by
        calc (n : ℝ) * t ≤ (n : ℝ) * 1 :=
              mul_le_mul_of_nonneg_left ht.2 (by positivity)
          _ = n := mul_one _
      have hfloor_le : (⌊(n : ℝ) * t⌋ : ℤ) ≤ (n : ℤ) := by
        rw [Int.floor_le_iff]
        have : (n : ℝ) < ((n : ℤ) : ℝ) + 1 := by norm_num
        linarith
      have hnn : 0 ≤ ⌊(n : ℝ) * t⌋ := Int.floor_nonneg.mpr (mul_nonneg (by positivity) ht.1)
      omega
    refine ⟨min K (n - 1), ?_, ?_⟩
    · rw [Finset.mem_range]; omega
    by_cases hKn : K ≤ n - 1
    · rw [min_eq_left hKn]
      exact hval'
    · have htraj_eq : trajectory F i (n - 1) = trajectory F i K := by
        rw [← trajectory_ge hn F i (by omega : n - 1 ≤ K)]
      rw [min_eq_right (by omega), htraj_eq]
      exact hval'
  · intro hi
    rw [Finset.mem_coe, finiteWindowIndex, Finset.mem_filter] at hi
    obtain ⟨hiset, k, hk, hval⟩ := hi
    rw [Finset.mem_range] at hk
    obtain ⟨b, hb⟩ := pointAt_exists_of_present hn F
      (present_addressOfPoint hn2 F (signedPoint n i))
    have hpoint0 : pointAt F (addressOfPoint F (signedPoint n i)) = some (signedPoint n i) :=
      pointAt_addressOfPoint hn2 F (signedPoint n i)
    have hlabel0 : addressLabel F signedLabel (addressOfPoint F (signedPoint n i)) = some i := by
      unfold addressLabel
      rw [hpoint0]
      exact congrArg (fun z : ℤ => (some z : VertexLabel)) (signedLabel_signedPoint hiset)
    refine ⟨⟨addressOfPoint F (signedPoint n i),
      by simpa [signedEVBody] using present_addressOfPoint hn2 F (signedPoint n i), by
        rw [evVertexLabel_signedEVBody]; exact hlabel0⟩, ?_⟩
    have hnpos : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
    refine ⟨(k : ℝ) / n, ⟨by positivity, ?_⟩, ?_⟩
    · rw [div_le_one hnpos]
      have hkn : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_of_lt hk
      exact hkn
    · rw [evTrajectory_signedEVBody hn2 F hiset (by positivity : (0 : ℝ) ≤ (k : ℝ) / n)]
      have hfloor : ⌊(n : ℝ) * ((k : ℝ) / n)⌋ = (k : ℤ) := by
        have hneq : (n : ℝ) ≠ 0 := hnpos.ne'
        rw [mul_div_cancel₀ _ hneq, Int.floor_natCast]
      have htoNat : (⌊(n : ℝ) * ((k : ℝ) / n)⌋).toNat = k := by
        rw [hfloor]
        exact Int.toNat_natCast k
      rw [htoNat]
      exact hval

theorem evWindow_signedEVBody {n : ℕ} [NeZero n] (hn2 : 2 ≤ n) (F : Factorization n) (A : ℝ) :
    evWindow (signedEVRoot F) (signedEVBody F (1 / (n : ℝ))) A = finiteWindow F A := by
  unfold evWindow finiteWindow
  have hset := evWindowSet_signedEVBody hn2 F A
  have hfin : (evWindowSet (signedEVRoot F) (signedEVBody F (1 / (n : ℝ))) A).Finite := by
    rw [hset]
    exact Finset.finite_toSet _
  have hidx : evWindowIndex (signedEVRoot F) (signedEVBody F (1 / (n : ℝ))) A =
      finiteWindowIndex F A := by
    ext i
    have h1 : i ∈ evWindowIndex (signedEVRoot F) (signedEVBody F (1 / (n : ℝ))) A ↔
        i ∈ evWindowSet (signedEVRoot F) (signedEVBody F (1 / (n : ℝ))) A := by
      unfold evWindowIndex
      rw [dite_eq_left hfin]
      exact hfin.mem_toFinset
    rw [h1, hset]
    exact Finset.mem_coe.symm
  rw [hidx]
  congr 1
  funext i
  have hidx_mem : (i : ℤ) ∈ signedSet n := (Finset.mem_filter.mp i.2).1
  unfold finitePath finitePathFun
  apply toPath_congr
  intro t ht
  exact congrArg (fun z : ℤ => (z : ℝ)) (evTrajectory_signedEVBody hn2 F hidx_mem ht.1)

end Sweep

end MinimalFactorizationTrajectories.Proofs.Theorem11
