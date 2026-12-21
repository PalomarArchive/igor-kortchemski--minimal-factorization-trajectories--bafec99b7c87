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

/-!
# Proof of Theorem 2.12

Helper module of the proof node; the statement is in `MinimalFactorizationTrajectories.Statements`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open BGW BGW.LocallyFinite BGW.Spine
open scoped Topology

namespace MinimalFactorizationTrajectories.Proofs.Theorem212

variable {n : ℕ}

/-! ### Scaling invariance of greedy exploration -/

/-- Scaling all edge marks multiplies every genuine edge label by the same factor. -/
lemma edgeLabel_scaleMarks (c : ℝ) (x : EdgeMarkedTree ℝ) (u v : Address) :
    edgeLabel (scaleMarks c x) u v = c * edgeLabel x u v := by
  unfold edgeLabel scaleMarks
  simp only
  split_ifs <;> simp

/-- Eligibility in the greedy exploration, identified with the local predicate of
`findReaches_iff` and `ofindReaches_iff`. -/
def scaledEligible (increasing : Bool) (x : EdgeMarkedTree ℝ)
    (bound : Option ℝ) (v w : Address) : Prop :=
  TreeAdjacent x.1 v w ∧
    ∀ r, bound = some r →
      if increasing then r < edgeLabel x v w else edgeLabel x v w < r

/-- Greedy candidate condition for `scaledEligible`. -/
def scaledCandidate (increasing : Bool) (x : EdgeMarkedTree ℝ)
    (bound : Option ℝ) (v w : Address) : Prop :=
  scaledEligible increasing x bound v w ∧
    ∀ z, scaledEligible increasing x bound v z →
      if increasing then edgeLabel x v w ≤ edgeLabel x v z
        else edgeLabel x v z ≤ edgeLabel x v w

/-- Relational greedy transition for `scaledEligible`. -/
def scaledTransition (increasing : Bool) (x : EdgeMarkedTree ℝ) :
    Option ℝ × Address → Option ℝ × Address → Prop :=
  fun s t => (∃! w, scaledCandidate increasing x s.1 s.2 w) ∧
      scaledCandidate increasing x s.1 s.2 t.2 ∧
    t.1 = some (edgeLabel x s.2 t.2)

lemma eligible_scaleMarks {c : ℝ} (hc : 0 < c) (increasing : Bool)
    (x : EdgeMarkedTree ℝ) (b : Option ℝ) (v w : Address) :
    scaledEligible increasing (scaleMarks c x) (b.map (c * ·)) v w ↔
      scaledEligible increasing x b v w := by
  unfold scaledEligible
  rw [edgeLabel_scaleMarks]
  cases b with
  | none => simp [scaleMarks]
  | some r =>
    simp only [Option.map_some, Option.some.injEq, forall_eq']
    have hA : TreeAdjacent (scaleMarks c x).1 v w ↔ TreeAdjacent x.1 v w := Iff.rfl
    rw [hA]
    cases increasing
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact and_congr_right fun _ => mul_lt_mul_iff_right₀ hc
    · simp only [↓reduceIte]
      exact and_congr_right fun _ => mul_lt_mul_iff_right₀ hc

lemma candidate_scaleMarks {c : ℝ} (hc : 0 < c) (increasing : Bool)
    (x : EdgeMarkedTree ℝ) (b : Option ℝ) (v w : Address) :
    scaledCandidate increasing (scaleMarks c x) (b.map (c * ·)) v w ↔
      scaledCandidate increasing x b v w := by
  unfold scaledCandidate
  rw [eligible_scaleMarks hc]
  simp only [edgeLabel_scaleMarks]
  constructor
  · intro h
    refine ⟨h.1, fun z hz => ?_⟩
    have := h.2 z ((eligible_scaleMarks hc increasing x b v z).mpr hz)
    cases increasing <;> simp only [Bool.false_eq_true, ↓reduceIte] at this ⊢
    · exact (mul_le_mul_iff_right₀ hc).mp this
    · exact (mul_le_mul_iff_right₀ hc).mp this
  · intro h
    refine ⟨h.1, fun z hz => ?_⟩
    have hz' := (eligible_scaleMarks hc increasing x b v z).mp hz
    have := h.2 z hz'
    cases increasing <;> simp only [Bool.false_eq_true, ↓reduceIte] at this ⊢
    · exact (mul_le_mul_iff_right₀ hc).mpr this
    · exact (mul_le_mul_iff_right₀ hc).mpr this

/-- Scale a previous-edge bound in the greedy exploration. -/
def scaleState (c : ℝ) : Option ℝ × Address → Option ℝ × Address :=
  fun s => (s.1.map (c * ·), s.2)

lemma scaleState_scaleState_inv {c : ℝ} (hc : c ≠ 0) (s : Option ℝ × Address) :
    scaleState c (scaleState c⁻¹ s) = s := by
  rcases s with ⟨b, v⟩
  cases b with
  | none => simp [scaleState]
  | some r =>
    simp [scaleState, ← mul_assoc, mul_inv_cancel₀ hc]

lemma transition_scaleMarks {c : ℝ} (hc : 0 < c) (increasing : Bool)
    (x : EdgeMarkedTree ℝ) (s t : Option ℝ × Address) :
    scaledTransition increasing (scaleMarks c x) (scaleState c s) (scaleState c t) ↔
      scaledTransition increasing x s t := by
  unfold scaledTransition
  have hcand : ∀ (b : Option ℝ) (v w : Address),
      scaledCandidate increasing (scaleMarks c x) (b.map (c * ·)) v w ↔
        scaledCandidate increasing x b v w :=
    fun b v w => candidate_scaleMarks hc increasing x b v w
  change (∃! w, scaledCandidate increasing (scaleMarks c x) (s.1.map (c * ·)) s.2 w) ∧
      scaledCandidate increasing (scaleMarks c x) (s.1.map (c * ·)) s.2 t.2 ∧
      t.1.map (c * ·) = some (edgeLabel (scaleMarks c x) s.2 t.2) ↔
    (∃! w, scaledCandidate increasing x s.1 s.2 w) ∧
      scaledCandidate increasing x s.1 s.2 t.2 ∧
      t.1 = some (edgeLabel x s.2 t.2)
  rw [edgeLabel_scaleMarks]
  have h1 : (∃! w, scaledCandidate increasing (scaleMarks c x)
      (s.1.map (c * ·)) s.2 w) ↔
      (∃! w, scaledCandidate increasing x s.1 s.2 w) := by
    constructor
    · rintro ⟨w, hw, hu⟩
      exact ⟨w, (hcand s.1 s.2 w).mp hw, fun y hy => hu y ((hcand s.1 s.2 y).mpr hy)⟩
    · rintro ⟨w, hw, hu⟩
      exact ⟨w, (hcand s.1 s.2 w).mpr hw, fun y hy => hu y ((hcand s.1 s.2 y).mp hy)⟩
  have h2 : scaledCandidate increasing (scaleMarks c x)
      (s.1.map (c * ·)) s.2 t.2 ↔ scaledCandidate increasing x s.1 s.2 t.2 :=
    hcand s.1 s.2 t.2
  have h3 : t.1.map (c * ·) = some (c * edgeLabel x s.2 t.2) ↔
      t.1 = some (edgeLabel x s.2 t.2) := by
    cases ht : t.1 with
    | none => simp
    | some a =>
      simp only [Option.map_some, Option.some.injEq]
      exact ⟨fun h => mul_left_cancel₀ hc.ne' h, fun h => congrArg (c * ·) h⟩
  rw [h1, h2, h3]

lemma reflTransGen_scaleState {c : ℝ} (hc : 0 < c) (increasing : Bool)
    (x : EdgeMarkedTree ℝ) {s t : Option ℝ × Address}
    (h : Relation.ReflTransGen (scaledTransition increasing x) s t) :
    Relation.ReflTransGen (scaledTransition increasing (scaleMarks c x))
      (scaleState c s) (scaleState c t) := by
  induction h with
  | refl => exact .refl
  | tail _ hst ih =>
      exact .tail ih ((transition_scaleMarks hc increasing x _ _).mpr hst)

lemma reflTransGen_scaleState_inv {c : ℝ} (hc : 0 < c) (increasing : Bool)
    (x : EdgeMarkedTree ℝ) {s t : Option ℝ × Address}
    (h : Relation.ReflTransGen (scaledTransition increasing (scaleMarks c x))
      (scaleState c s) t) :
    ∃ s', t = scaleState c s' ∧
      Relation.ReflTransGen (scaledTransition increasing x) s s' := by
  induction h with
  | refl => exact ⟨s, rfl, .refl⟩
  | @tail b d hbd hbt ih =>
      obtain ⟨s', rfl, hs'⟩ := ih
      rcases d with ⟨bd, vd⟩
      have hbd' : bd = some (c * edgeLabel x s'.2 vd) := by
        have := hbt.2.2
        rw [edgeLabel_scaleMarks] at this
        simpa [scaleState] using this
      let t' : Option ℝ × Address := (some (edgeLabel x s'.2 vd), vd)
      refine ⟨t', ?_, ?_⟩
      · simp [scaleState, t', hbd']
      · have hbt' : scaledTransition increasing (scaleMarks c x)
            (scaleState c s') (scaleState c t') := by
          simpa [scaleState, t', hbd'] using hbt
        exact hs'.tail ((transition_scaleMarks hc increasing x s' t').mp hbt')

lemma reach_scaleMarks_aux {c : ℝ} (hc : 0 < c) (increasing : Bool)
    (x : EdgeMarkedTree ℝ) (v w : Address) :
    (∃ b : Option ℝ,
      Relation.ReflTransGen (scaledTransition increasing (scaleMarks c x))
        (none, v) (b, w) ∧
      Present (scaleMarks c x).1 w ∧
      ∀ z, ¬ scaledEligible increasing (scaleMarks c x) b w z) ↔
    (∃ b : Option ℝ,
      Relation.ReflTransGen (scaledTransition increasing x) (none, v) (b, w) ∧
      Present x.1 w ∧ ∀ z, ¬ scaledEligible increasing x b w z) := by
  constructor
  · rintro ⟨b, hpath, hpres, hterm⟩
    obtain ⟨s', hb, hpath'⟩ :=
      reflTransGen_scaleState_inv hc increasing x (s := (none, v)) (t := (b, w)) hpath
    have hb' : b = s'.1.map (c * ·) := by
      have := congrArg Prod.fst hb
      simpa [scaleState] using this
    have hw' : w = s'.2 := by
      have := congrArg Prod.snd hb
      simpa [scaleState] using this
    rw [hw'] at hpres ⊢
    refine ⟨s'.1, ?_, ?_, ?_⟩
    · simpa [hb'] using hpath'
    · simpa [scaleMarks] using hpres
    · intro z hz
      have hz' : scaledEligible increasing (scaleMarks c x)
          (s'.1.map (c * ·)) s'.2 z :=
        (eligible_scaleMarks hc increasing x s'.1 s'.2 z).mpr hz
      have hterm' := hterm z
      rw [hb', hw'] at hterm'
      exact hterm' hz'
  · rintro ⟨b, hpath, hpres, hterm⟩
    refine ⟨b.map (c * ·), reflTransGen_scaleState hc increasing x hpath, hpres, ?_⟩
    intro z hz
    exact hterm z ((eligible_scaleMarks hc increasing x b w z).mp hz)

/-- Finite Find reachability is invariant under positive scaling of all edge marks. -/
lemma findReaches_scaleMarks {c : ℝ} (hc : 0 < c) (x : EdgeMarkedTree ℝ)
    (v w : Address) :
    FindReaches (scaleMarks c x) v w ↔ FindReaches x v w := by
  rw [findReaches_iff, findReaches_iff]
  exact reach_scaleMarks_aux hc true x v w

/-- Finite OFind reachability is invariant under positive scaling of all edge marks. -/
lemma ofindReaches_scaleMarks {c : ℝ} (hc : 0 < c) (x : EdgeMarkedTree ℝ)
    (v w : Address) :
    OFindReaches (scaleMarks c x) v w ↔ OFindReaches x v w := by
  rw [ofindReaches_iff, ofindReaches_iff]
  exact reach_scaleMarks_aux hc false x v w

lemma findStep_scaleMarks {c : ℝ} (hc : 0 < c) (x : EdgeMarkedTree ℝ) (v : Address) :
    findStep (scaleMarks c x) v = findStep x v := by
  by_cases h : ∃! w, FindReaches x v w
  · have h' : ∃! w, FindReaches (scaleMarks c x) v w := by
      simpa only [findReaches_scaleMarks hc] using h
    have hspec' : FindReaches (scaleMarks c x) v (findStep (scaleMarks c x) v) :=
      findStep_spec h'
    have hspec : FindReaches x v (findStep (scaleMarks c x) v) :=
      (findReaches_scaleMarks hc x v (findStep (scaleMarks c x) v)).mp hspec'
    exact (findStep_eq h hspec).symm
  · have h' : ¬∃! w, FindReaches (scaleMarks c x) v w := by
      intro h'
      exact h ((by simpa only [findReaches_scaleMarks hc] using h'))
    rw [findStep_eq_self h', findStep_eq_self h]

lemma ofindStep_scaleMarks {c : ℝ} (hc : 0 < c) (x : EdgeMarkedTree ℝ) (v : Address) :
    ofindStep (scaleMarks c x) v = ofindStep x v := by
  by_cases h : ∃! w, OFindReaches x v w
  · have h' : ∃! w, OFindReaches (scaleMarks c x) v w := by
      simpa only [ofindReaches_scaleMarks hc] using h
    have hspec' : OFindReaches (scaleMarks c x) v (ofindStep (scaleMarks c x) v) :=
      ofindStep_spec h'
    have hspec : OFindReaches x v (ofindStep (scaleMarks c x) v) :=
      (ofindReaches_scaleMarks hc x v (ofindStep (scaleMarks c x) v)).mp hspec'
    exact (ofindStep_eq h hspec).symm
  · have h' : ¬∃! w, OFindReaches (scaleMarks c x) v w := by
      intro h'
      exact h ((by simpa only [ofindReaches_scaleMarks hc] using h'))
    rw [ofindStep_eq_self h', ofindStep_eq_self h]

lemma findStep_iterate_scaleMarks {c : ℝ} (hc : 0 < c) (x : EdgeMarkedTree ℝ)
    (n : ℕ) (v : Address) :
    (findStep (scaleMarks c x))^[n] v = (findStep x)^[n] v := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih =>
      rw [Function.iterate_succ_apply, findStep_scaleMarks hc, ih,
        ← Function.iterate_succ_apply]

lemma ofindStep_iterate_scaleMarks {c : ℝ} (hc : 0 < c) (x : EdgeMarkedTree ℝ)
    (n : ℕ) (v : Address) :
    (ofindStep (scaleMarks c x))^[n] v = (ofindStep x)^[n] v := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih =>
      rw [Function.iterate_succ_apply, ofindStep_scaleMarks hc, ih,
        ← Function.iterate_succ_apply]

lemma findLabel_scaleMarks {c : ℝ} (hc : 0 < c) (k : ℕ)
    (x : EdgeMarkedTree ℝ) (u : Address) :
    findLabel k (scaleMarks c x) u = findLabel k x u := by
  simp only [findLabel, findStep_iterate_scaleMarks hc]

lemma ofindLabel_scaleMarks {c : ℝ} (hc : 0 < c) (k : ℕ)
    (x : EdgeMarkedTree ℝ) (u : Address) :
    ofindLabel k (scaleMarks c x) u = ofindLabel k x u := by
  simp only [ofindLabel, ofindStep_iterate_scaleMarks hc]

/-- The finite Find/OFind vertex labelling is invariant under positive scaling of all edge marks. -/
lemma findOFindLabel_scaleMarks {c : ℝ} (hc : 0 < c) (k k' : ℕ)
    (x : EdgeMarkedTree ℝ) (u : Address) :
    findOFindLabel k k' (scaleMarks c x) u = findOFindLabel k k' x u := by
  simp only [findOFindLabel, findLabel_scaleMarks hc, ofindLabel_scaleMarks hc]

/-! ### Scaling of marked and explored trees -/

/-- Scale the real edge coordinates of a pointed EV-labelled tree, preserving vertex labels. -/
def evScale (c : ℝ) : PointedEVTree → PointedEVTree :=
  fun q => ⟨q.rootLabel,
    pointedMapMarks (fun p : ℝ × VertexLabel => (c * p.1, p.2)) q.body⟩

lemma evScale_pointedEVShape (c : ℝ) (label : Address → Option ℤ)
    (x : EdgeMarkedTree ℝ) :
    evScale c (pointedEVShape label x) =
      pointedEVShape label (scaleMarks c x) := by
  unfold evScale pointedEVShape scaleMarks
  simp only [pointedMapMarks_shape]

/-- Positive scaling of real marks commutes with finite Find/OFind exploration. -/
lemma evScale_pointedFindOFind {c : ℝ} (hc : 0 < c) (k k' : ℕ)
    (q : PointedEdgeMarkedTree ℝ) :
    evScale c (pointedFindOFind k k' q) =
      pointedFindOFind k k' (pointedScale c q) := by
  refine Quotient.inductionOn q ?_
  intro x
  change evScale c (pointedFindOFind k k' (pointedShape x)) =
    pointedFindOFind k k' (pointedScale c (pointedShape x))
  rw [pointedFindOFind_shape, evScale_pointedEVShape, ← pointedShape_scale,
    pointedFindOFind_shape]
  congr 1
  funext u
  exact (findOFindLabel_scaleMarks hc k k' x u).symm

lemma realizationMarks_eq_mul (F : Factorization n) (c : ℝ) :
    realizationMarks F c = fun u => c * realizationMarks F 1 u := by
  funext u
  unfold realizationMarks
  cases hv : vertexAt F u with
  | none => simp
  | some vp =>
      rcases vp with ⟨v, p⟩
      cases p <;> simp

lemma realization_scale (F : Factorization n) (c : ℝ) :
    realization F c = scaleMarks c (realization F 1) := by
  unfold realization
  apply Prod.ext
  · rfl
  · exact realizationMarks_eq_mul F c

/-- Scaling the edge labels of a factorization scales its pointed edge-marked tree. -/
lemma edgeTree_scale (F : Factorization n) (c : ℝ) :
    edgeTree F c = pointedScale c (edgeTree F 1) := by
  unfold edgeTree
  rw [realization_scale]
  exact pointedShape_scale c (realization F 1)

lemma signedTree_scale (F : Factorization n) (c : ℝ) :
    signedTree F c = evScale c (signedTree F 1) := by
  unfold signedTree
  rw [realization_scale]
  exact (evScale_pointedEVShape c (addressLabel F signedLabel) (realization F 1)).symm

/-- **Scaled Corollary 2.9.** For positive `c`, the signed tree with edge labels multiplied by
`c` is the Find/OFind exploration of the correspondingly scaled edge-marked tree. -/
lemma signedTree_scale_eq_pointedFindOFind_of_corollary_2_9
    (corollary_2_9 : ∀ (n : ℕ) (_hn : 1 ≤ n) (F : Factorization n),
      signedTree F 1 = pointedFindOFind (n / 2) ((n - 1) / 2) (edgeTree F 1))
    {n : ℕ} (hn : 1 ≤ n) (F : Factorization n) {c : ℝ} (hc : 0 < c) :
    signedTree F c = pointedFindOFind (n / 2) ((n - 1) / 2) (edgeTree F c) := by
  calc
    signedTree F c = evScale c (signedTree F 1) := signedTree_scale F c
    _ = evScale c (pointedFindOFind (n / 2) ((n - 1) / 2) (edgeTree F 1)) := by
      rw [corollary_2_9 n hn F]
    _ = pointedFindOFind (n / 2) ((n - 1) / 2) (pointedScale c (edgeTree F 1)) :=
      evScale_pointedFindOFind hc _ _ _
    _ = pointedFindOFind (n / 2) ((n - 1) / 2) (edgeTree F c) := by
      rw [← edgeTree_scale F c]

/-! ### Scaling factors on pointed shapes -/

lemma scaleMarks_scaleMarks (a b : ℝ) (x : EdgeMarkedTree ℝ) :
    scaleMarks a (scaleMarks b x) = scaleMarks (a * b) x := by
  rcases x with ⟨T, m⟩
  simp only [scaleMarks]
  congr 1
  funext u
  exact (mul_assoc a b (m u)).symm

lemma pointedScale_mul (a b : ℝ) (q : PointedEdgeMarkedTree ℝ) :
    pointedScale a (pointedScale b q) = pointedScale (a * b) q := by
  refine Quotient.inductionOn q ?_
  intro x
  change pointedScale a (pointedScale b (pointedShape x)) =
    pointedScale (a * b) (pointedShape x)
  rw [← pointedShape_scale, ← pointedShape_scale, ← pointedShape_scale,
    scaleMarks_scaleMarks]

lemma pointedScale_one (q : PointedEdgeMarkedTree ℝ) :
    pointedScale 1 q = q := by
  refine Quotient.inductionOn q ?_
  intro x
  change pointedScale 1 (pointedShape x) = pointedShape x
  rw [← pointedShape_scale]
  congr 1
  rcases x with ⟨T, m⟩
  simp only [scaleMarks]
  congr 1
  funext u
  exact one_mul (m u)

lemma pointedScale_inv {c : ℝ} (hc : c ≠ 0) (q : PointedEdgeMarkedTree ℝ) :
    pointedScale c⁻¹ (pointedScale c q) = q := by
  rw [pointedScale_mul, inv_mul_cancel₀ hc, pointedScale_one]

lemma probabilityMeasure_map_map {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] (μ : ProbabilityMeasure α) {f : α → β} {g : β → γ}
    (hg : Measurable g) (hf : Measurable f) :
    (μ.map f).map g = μ.map (g ∘ f) := by
  apply Subtype.ext
  exact Measure.map_map hg hf

/-! ### Conditional Theorem 2.12 -/

/-- **Theorem 2.12**, conditional on Corollary 2.9 and Proposition 2.3. The scaled signed trees of
uniform minimal factorizations converge in distribution to the infinite Find/OFind exploration of
the independently unit-marked Poisson(1) Kesten tree. -/
theorem theorem_2_12_of
    (corollary_2_9 : ∀ (n : ℕ) (_hn : 1 ≤ n) (F : Factorization n),
      signedTree F 1 = pointedFindOFind (n / 2) ((n - 1) / 2) (edgeTree F 1))
    (proposition_2_3 : ∀ (n : ℕ) (_hn : 1 ≤ n),
      ((uniformLaw n).map fun F => edgeTree F 1 : Measure (PointedEdgeMarkedTree ℝ)) =
        uniformOn (pointedELabelledTrees n) ∧
      (conditionedShapeLaw n : Measure (PointedEdgeMarkedTree ℝ)) =
        uniformOn (pointedELabelledTrees n)) :
    Tendsto (fun m : ℕ => (uniformLaw (m + 1)).map fun F => signedTree F (1 / (m + 1 : ℝ)))
      atTop (𝓝 (kestenShapeLaw.map pointedFindOFindInfty)) := by
  have hdist : ∀ m : ℕ,
      (uniformLaw (m + 1)).map (fun F => signedTree F (1 / (m + 1 : ℝ))) =
      (scaledUniformEdgeOrderPoissonShapeLaw m).map
        (pointedFindOFind ((m + 1) / 2) (m / 2)) := by
    intro m
    let n := m + 1
    have hn : 1 ≤ n := by omega
    have hc : (0 : ℝ) < 1 / (n : ℝ) := by positivity
    have h23 := proposition_2_3 n hn
    have hmap23 : Measure.map (fun F : Factorization n => edgeTree F 1)
          (uniformLaw n : Measure (Factorization n)) =
        Measure.map (pointedScale (n : ℝ))
          (scaledUniformEdgeOrderPoissonShapeLaw (n - 1) : Measure (PointedEdgeMarkedTree ℝ)) := by
      calc
        Measure.map (fun F : Factorization n => edgeTree F 1)
              (uniformLaw n : Measure (Factorization n)) =
            ((uniformLaw n).map (fun F => edgeTree F 1) :
              Measure (PointedEdgeMarkedTree ℝ)) :=
          (ProbabilityMeasure.toMeasure_map _).symm
        _ = uniformOn (pointedELabelledTrees n) := h23.1
        _ = (conditionedShapeLaw n : Measure (PointedEdgeMarkedTree ℝ)) := h23.2.symm
        _ = Measure.map (pointedScale (n : ℝ))
              (scaledUniformEdgeOrderPoissonShapeLaw (n - 1) :
                Measure (PointedEdgeMarkedTree ℝ)) := by
          rw [conditionedShapeLaw, ProbabilityMeasure.toMeasure_map]
    let hF : Factorization n → PointedEdgeMarkedTree ℝ := fun F => edgeTree F 1
    let g : PointedEdgeMarkedTree ℝ → PointedEVTree :=
      fun q => pointedFindOFind (n / 2) ((n - 1) / 2) (pointedScale (1 / (n : ℝ)) q)
    have hF_meas : Measurable hF := Measurable.of_discrete
    have hps_meas : Measurable (pointedScale (1 / (n : ℝ))) :=
      (continuous_pointedScale _).measurable
    have hg_meas : Measurable g :=
      (measurable_pointedFindOFind (n / 2) ((n - 1) / 2)).comp hps_meas
    have hfun : (fun F : Factorization n => signedTree F (1 / (n : ℝ))) = g ∘ hF := by
      funext F
      change signedTree F (1 / (n : ℝ)) =
        pointedFindOFind (n / 2) ((n - 1) / 2)
          (pointedScale (1 / (n : ℝ)) (edgeTree F 1))
      rw [signedTree_scale_eq_pointedFindOFind_of_corollary_2_9
          corollary_2_9 hn F hc, edgeTree_scale]
    have hnreal : (n : ℝ) ≠ 0 := by positivity
    have hcomp : g ∘ pointedScale (n : ℝ) =
        pointedFindOFind (n / 2) ((n - 1) / 2) := by
      funext q
      simp only [Function.comp_apply, g]
      rw [one_div, pointedScale_inv hnreal]
    have hmeasure :
        Measure.map (fun F : Factorization n => signedTree F (1 / (n : ℝ)))
            (uniformLaw n : Measure (Factorization n)) =
          Measure.map (pointedFindOFind (n / 2) ((n - 1) / 2))
            (scaledUniformEdgeOrderPoissonShapeLaw (n - 1) :
              Measure (PointedEdgeMarkedTree ℝ)) := by
      calc
        Measure.map (fun F : Factorization n => signedTree F (1 / (n : ℝ)))
              (uniformLaw n : Measure (Factorization n)) =
            Measure.map (g ∘ hF) (uniformLaw n : Measure (Factorization n)) := by rw [hfun]
        _ = Measure.map g (Measure.map hF (uniformLaw n : Measure (Factorization n))) :=
            (Measure.map_map hg_meas hF_meas).symm
        _ = Measure.map g (Measure.map (pointedScale (n : ℝ))
              (scaledUniformEdgeOrderPoissonShapeLaw (n - 1) :
                Measure (PointedEdgeMarkedTree ℝ))) := by rw [hmap23]
        _ = Measure.map (g ∘ pointedScale (n : ℝ))
              (scaledUniformEdgeOrderPoissonShapeLaw (n - 1) :
                Measure (PointedEdgeMarkedTree ℝ)) :=
            Measure.map_map hg_meas (continuous_pointedScale _).measurable
        _ = Measure.map (pointedFindOFind (n / 2) ((n - 1) / 2))
              (scaledUniformEdgeOrderPoissonShapeLaw (n - 1) :
                Measure (PointedEdgeMarkedTree ℝ)) := by rw [hcomp]
    apply Subtype.ext
    change Measure.map (fun F : Factorization (m + 1) => signedTree F (1 / (m + 1 : ℝ)))
        (uniformLaw (m + 1) : Measure (Factorization (m + 1))) =
      Measure.map (pointedFindOFind ((m + 1) / 2) (m / 2))
        (scaledUniformEdgeOrderPoissonShapeLaw m : Measure (PointedEdgeMarkedTree ℝ))
    simpa [n] using hmeasure
  have hfun_eq : (fun m : ℕ =>
        (uniformLaw (m + 1)).map (fun F => signedTree F (1 / (m + 1 : ℝ)))) =
      (fun m : ℕ => (scaledUniformEdgeOrderPoissonShapeLaw m).map
        (pointedFindOFind ((m + 1) / 2) (m / 2))) := by
    funext m
    exact hdist m
  rw [hfun_eq]
  simpa [kestenShapeLaw] using tendsto_findOfind_shapeLaw

end MinimalFactorizationTrajectories.Proofs.Theorem212
