/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import MinimalFactorizationTrajectories.Proofs.Corollary12.Combinatorics
public import BGW.Spine.ShapeExplorationLimit
public import Mathlib.MeasureTheory.Measure.Portmanteau

/-! # Finite-ball statistics for Corollary 1.2 -/

@[expose] public section

open BGW BGW.LocallyFinite BGW.Spine Filter MeasureTheory
open MinimalFactorizationTrajectories.Proofs.Lemma26
open scoped Topology

namespace MinimalFactorizationTrajectories.Proofs.Corollary12

noncomputable section

/-- The vertex-labelled ball with the real marks forgotten. -/
def labelBall (r : ℕ) (q : PointedEVTree) : PointedEdgeMarkedPlaneTree VertexLabel :=
  pointedTruncate r (pointedMapMarks Prod.snd q.body)

theorem continuous_evBody : Continuous PointedEVTree.body := by
  apply continuous_iff_continuousAt.mpr
  intro q
  exact (tendsto_pointed_iff q.body).mpr fun r =>
    by
      have h := ((tendsto_pointedEV_iff q).mp (tendsto_id (x := 𝓝 q))).2 r
      rw [pointedEVTruncate, nhds_prod_eq] at h
      exact h.snd

theorem continuous_labelBall (r : ℕ) : Continuous (labelBall r) :=
  (continuous_pointedTruncate r).comp
    ((continuous_pointedMapMarks continuous_snd).comp continuous_evBody)

theorem discreteTopology_labelBall : DiscreteTopology (PointedEdgeMarkedPlaneTree VertexLabel) := by
  apply discreteTopology_iff_isOpen_singleton.mpr
  intro q
  change IsOpen ((Quotient.mk (pointedPlaneRepSetoid VertexLabel)) ⁻¹' {q})
  exact isOpen_discrete _

@[simp] theorem labelBall_pointedEVShape (r : ℕ) (l : Address → VertexLabel)
    (x : EdgeMarkedTree ℝ) :
    labelBall r (pointedEVShape l x) =
      pointedPlaneShape (markedTruncate r (x.1, fun u => if u = [] then none else l u)) := rfl

/-- Graph degree on a finite tree, independent of the choice of finite enumeration. -/
def planeDegree (t : PlaneTree) (u : t.Vertex) : ℕ :=
  (t.vertexGraph.neighborSet u).ncard

theorem planeDegree_iso {t s : PlaneTree} {f : t.Vertex ≃ s.Vertex}
    (hf : IsRootedPlaneTreeIso f) (u : t.Vertex) :
    planeDegree s (f u) = planeDegree t u := by
  let e : t.vertexGraph ≃g s.vertexGraph :=
    { toEquiv := f, map_rel_iff' := fun {a b} => (hf.2 a b).symm }
  exact Nat.card_congr (e.mapNeighborSet u).symm

/-- The root degree in a finite marked shape. -/
def ballRootDegree : PointedEdgeMarkedPlaneTree VertexLabel → ℕ :=
  Quotient.lift (fun x : PointedPlaneRep VertexLabel =>
    planeDegree x.1 ⟨[], PlaneTree.isVertex_nil x.1⟩) (by
      rintro x y ⟨f, hf, _⟩
      have h := planeDegree_iso hf (⟨[], PlaneTree.isVertex_nil x.1⟩ : x.1.Vertex)
      rw [hf.1] at h
      exact h.symm)

/-- A ball records the presence of label 2 at a given depth and with a given degree. -/
def ballHasTwo (d j : ℕ) : PointedEdgeMarkedPlaneTree VertexLabel → Prop :=
  Quotient.lift (fun x : PointedPlaneRep VertexLabel =>
    ∃ i : Fin (x.1.size - 1), x.2 i = some 2 ∧
      (pointedPlaneNonRootVertex x i).1.length = d ∧
      planeDegree x.1 (pointedPlaneNonRootVertex x i) = j) (by
    rintro x y h
    have forward {a b : PointedPlaneRep VertexLabel} (hab : PointedPlaneRepIso a b)
        (ha : ∃ i, a.2 i = some 2 ∧ (pointedPlaneNonRootVertex a i).1.length = d ∧
          planeDegree a.1 (pointedPlaneNonRootVertex a i) = j) :
        ∃ i, b.2 i = some 2 ∧ (pointedPlaneNonRootVertex b i).1.length = d ∧
          planeDegree b.1 (pointedPlaneNonRootVertex b i) = j := by
      obtain ⟨f, hf, hm⟩ := hab
      obtain ⟨i, hi, hd, hj⟩ := ha
      obtain ⟨k, hk, hmark⟩ := hm i
      have hv : f (pointedPlaneNonRootVertex a i) = pointedPlaneNonRootVertex b k :=
        Subtype.ext hk
      refine ⟨k, hmark.symm.trans hi, ?_, ?_⟩
      · rw [← hv, pointed_planeIso_length f hf.1 hf.2, hd]
      · rw [← hv, planeDegree_iso hf, hj]
    apply propext
    exact ⟨forward h, forward ((pointedPlaneMk_eq_iff y x).mp
      ((pointedPlaneMk_eq_iff x y).mpr h).symm)⟩)

/-- The event of seeing root degree `i` and label 2 at depth `d` with degree `j`. The
radius includes one layer beyond the vertex with label 2. -/
def twoVertexCylinder (i d j : ℕ) : Set PointedEVTree :=
  labelBall (d + 1) ⁻¹' {q | ballRootDegree q = i ∧ ballHasTwo d j q}

theorem isClopen_twoVertexCylinder (i d j : ℕ) : IsClopen (twoVertexCylinder i d j) := by
  let := discreteTopology_labelBall
  exact ⟨(isClosed_discrete _).preimage (continuous_labelBall _),
    (isOpen_discrete _).preimage (continuous_labelBall _)⟩

theorem present_snoc_iff (T : Tree) (u : Address) (a : ℕ) :
    Present T (u ++ [a]) ↔ Present T u ∧ 1 ≤ a ∧ a ≤ T.val u := by
  induction u generalizing T with
  | nil => simp [present_cons, degree]
  | cons i u ih =>
    simp only [List.cons_append, present_cons, ih, child_offspring]
    tauto

/-- At an interior vertex, the degree read in a ball is its degree in the full tree. -/
theorem planeDegree_truncate (T : Tree) {r : ℕ} (u : (truncate r T).Vertex)
    (hu : u.1.length < r) :
    planeDegree (truncate r T) u = unrootedDegree T (PlaneTree.positiveAddress u.1) := by
  classical
  let t := truncate r T
  have hp := ((pointed_isVertex_truncate_iff T r _).mp u.2).1
  let k := T.val (PlaneTree.positiveAddress u.1)
  have hc (a : ℕ) : t.IsVertex (u.1 ++ [a]) ↔ a < k := by
    rw [pointed_isVertex_truncate_iff, PlaneTree.positiveAddress, List.map_append,
      List.map_singleton, present_snoc_iff]
    simp only [PlaneTree.positiveAddress] at hp
    simp only [List.length_append, List.length_singleton]
    change (_ ∧ 1 ≤ a.succ ∧ a.succ ≤ k) ∧ _ ↔ _
    exact ⟨fun h => h.1.2.2, fun h => ⟨⟨hp, Nat.succ_pos a, h⟩, hu⟩⟩
  let f : Fin k → t.Vertex := fun a => ⟨u.1 ++ [a.val], (hc _).mpr a.isLt⟩
  have hf : Function.Injective f := by
    intro a b h
    apply Fin.ext
    have hh := congrArg Subtype.val h
    simpa [f] using hh
  let p : t.Vertex := ⟨u.1.dropLast, PlaneTree.isVertex_dropLast u.2⟩
  let P : Set t.Vertex := {v | u.1 ≠ [] ∧ v = p}
  have hset : t.vertexGraph.neighborSet u = Set.range f ∪ P := by
    ext v
    rw [SimpleGraph.mem_neighborSet, PlaneTree.vertexGraph_adj_iff, Set.mem_union]
    constructor
    · rintro ⟨_, ⟨a, ha⟩ | ⟨a, ha⟩⟩
      · exact Or.inl ⟨⟨a, (hc a).mp (ha ▸ v.2)⟩, Subtype.ext ha.symm⟩
      · right
        change u.1 ≠ [] ∧ v = p
        refine ⟨by rw [ha]; simp, Subtype.ext ?_⟩
        simp [p, ha]
    · rintro (⟨a, rfl⟩ | ⟨hne, rfl⟩)
      · refine ⟨?_, Or.inl ⟨a.val, rfl⟩⟩
        intro he
        have hlen := congrArg (fun w : t.Vertex => w.1.length) he
        simp [f] at hlen
      · have he := List.dropLast_concat_getLast hne
        refine ⟨?_, Or.inr ⟨_, he.symm⟩⟩
        intro heq
        have hl := congrArg (fun w : t.Vertex => w.1.length) heq
        simp [p] at hl
        have hpos := List.length_pos_iff.mpr hne
        omega
  have hd : Disjoint (Set.range f) P := by
    apply Set.disjoint_left.mpr
    rintro v ⟨a, rfl⟩ ⟨_, he⟩
    have hl := congrArg (fun w : t.Vertex => w.1.length) he
    simp [f, p] at hl
    omega
  have hpCard : P.ncard = if u.1 = [] then 0 else 1 := by
    by_cases hn : u.1 = []
    · simp [P, hn]
    · simp [P, hn]
  have hP : P.Finite := (Set.finite_singleton p).subset fun _ hv => hv.2
  rw [planeDegree, hset, Set.ncard_union_eq hd (Set.finite_range f) hP, Set.ncard_range_of_injective hf, hpCard]
  simp [unrootedDegree, k, degree, subtree, PlaneTree.positiveAddress]

/-- The clopen cylinder recovers the degree and depth data on raw trees. -/
theorem mem_twoVertexCylinder_pointedEVShape (x : EdgeMarkedTree ℝ)
    (l : Address → VertexLabel) (i d j : ℕ) :
    pointedEVShape l x ∈ twoVertexCylinder i d j ↔ degree x.1 = i ∧
      ∃ u, Present x.1 u ∧ u ≠ [] ∧ l u = some 2 ∧
        u.length = d ∧ unrootedDegree x.1 u = j := by
  rw [twoVertexCylinder, Set.mem_preimage, labelBall_pointedEVShape]
  let t := truncate (d + 1) x.1
  let y : EdgeMarkedPlaneTree VertexLabel :=
    markedTruncate (d + 1) (x.1, fun u => if u = [] then none else l u)
  change ballRootDegree (pointedPlaneShape y) = i ∧ ballHasTwo d j (pointedPlaneShape y) ↔ _
  have hr := planeDegree_truncate x.1 (r := d + 1)
    (⟨[], PlaneTree.isVertex_nil t⟩ : t.Vertex) (by simp)
  have hr' : ballRootDegree (pointedPlaneShape y) = degree x.1 := by
    change planeDegree t (⟨[], PlaneTree.isVertex_nil t⟩ : t.Vertex) = degree x.1
    simpa [unrootedDegree] using hr
  rw [hr']
  apply and_congr_right'
  let a : PointedPlaneRep VertexLabel := ⟨t, planeEdgeMarkVector t y.2⟩
  change (∃ k : Fin (t.size - 1), a.2 k = some 2 ∧
    (pointedPlaneNonRootVertex a k).1.length = d ∧
    planeDegree t (pointedPlaneNonRootVertex a k) = j) ↔ _
  constructor
  · rintro ⟨k, hk, hkd, hkj⟩
    let v := pointedPlaneNonRootVertex a k
    have hv := (pointed_isVertex_truncate_iff x.1 (d + 1) _).mp v.2
    have hne : PlaneTree.positiveAddress v.1 ≠ [] := by
      simpa [PlaneTree.positiveAddress, v, pointedPlaneNonRootVertex] using
        nonRootDfsAddress_ne_nil t k
    have hvd : v.1.length = d := hkd
    have hdeg := planeDegree_truncate x.1 v (by change v.1.length < d + 1; omega)
    refine ⟨PlaneTree.positiveAddress v.1, hv.1, hne, ?_, ?_, hdeg.symm.trans hkj⟩
    · change (if PlaneTree.positiveAddress v.1 = [] then none
        else l (PlaneTree.positiveAddress v.1)) = (some 2 : VertexLabel) at hk
      have hclean : (if PlaneTree.positiveAddress v.1 = [] then (none : VertexLabel)
          else l (PlaneTree.positiveAddress v.1)) = l (PlaneTree.positiveAddress v.1) :=
        ite_eq_right hne
      exact hclean.symm.trans hk
    · simpa [PlaneTree.positiveAddress] using hkd
  · rintro ⟨u, hu, hne, hl, hlen, hdeg⟩
    let w := u.map Nat.pred
    have hw : w ≠ [] := by simpa [w] using hne
    have hpos : PlaneTree.positiveAddress w = u :=
      pointed_positiveAddress_map_pred_of_present hu
    have hwd : w.length = d := by simpa [w] using hlen
    let v : t.Vertex := ⟨w, (pointed_isVertex_truncate_iff x.1 (d + 1) w).mpr
      ⟨hpos.symm ▸ hu, by omega⟩⟩
    let k := pointedPlaneIndexOfVertex v hw
    have hk : nonRootDfsAddress t k = w := nonRootDfsAddress_pointedPlaneIndexOfVertex v hw
    have hkv : pointedPlaneNonRootVertex a k = v := Subtype.ext hk
    refine ⟨k, ?_, ?_, ?_⟩
    · change (if PlaneTree.positiveAddress (nonRootDfsAddress t k) = [] then none
        else l (PlaneTree.positiveAddress (nonRootDfsAddress t k))) = (some 2 : VertexLabel)
      rw [hk, hpos]
      have hclean : (if u = [] then (none : VertexLabel) else l u) = l u := ite_eq_right hne
      exact hclean.trans hl
    · rw [hkv]
      exact hwd
    · rw [hkv, planeDegree_truncate x.1 v (by change w.length < d + 1; omega)]
      change unrootedDegree x.1 (PlaneTree.positiveAddress w) = j
      rw [hpos, hdeg]

theorem signedLabel_eq_two_iff {n : ℕ} [NeZero n] (hn : 4 ≤ n) (a : Fin n) :
    signedLabel a = 2 ↔ a = signedPoint n 2 := by
  constructor
  · intro ha
    have hav := a.isLt
    unfold signedLabel at ha
    split at ha <;> (apply Fin.ext; rw [signedPoint_two (by omega)]; change a.val = 1; omega)
  · rintro rfl
    rw [signedPoint_two (by omega)]
    exact signedLabel_one hn

/-- On the signed tree of a factorization the cylinder is the joint event for its three
trajectory statistics. -/
theorem mem_twoVertexCylinder_signedTree {n : ℕ} [NeZero n]
    (hn : 4 ≤ n) (F : Factorization n) (c : ℝ) (i d j : ℕ) :
    signedTree F c ∈ twoVertexCylinder i d j ↔
      (signedTranspositionTimes F 1).card = i ∧ (signedMovingTimes F 1).card = d ∧
        (signedTranspositionTimes F 2).card = j := by
  classical
  have hn' : 1 ≤ n := by omega
  let a := signedPoint n 2
  let u := Classical.choose (exists_present_pointAt hn' F a)
  have hu : Present (realizationTree F) u := (Classical.choose_spec
    (exists_present_pointAt hn' F a)).1
  have hp : pointAt F u = some a := (Classical.choose_spec
    (exists_present_pointAt hn' F a)).2
  have hroot : pointAt F [] = some (signedPoint n 1) := by
    rw [signedPoint_one (by omega)]
    simp [pointAt, vertexAt_nil hn' F]
  have hne : u ≠ [] := by
    intro he
    rw [he, hroot] at hp
    exact signedPoint_one_ne_two (by omega) (Option.some.inj hp)
  have hlabel (v : Address) : addressLabel F signedLabel v = some 2 ↔
      pointAt F v = some a := by
    unfold addressLabel
    cases hv : pointAt F v with
    | none => simp
    | some b =>
      exact ⟨fun h => congrArg some ((signedLabel_eq_two_iff hn b).mp (Option.some.inj h)),
        fun h => congrArg some ((signedLabel_eq_two_iff hn b).mpr (Option.some.inj h))⟩
  have hlen : (signedMovingTimes F 1).card = u.length := by
    rw [signedMovingTimes_one_card_eq_dist hn, signedPoint_one (by omega)]
    exact dist_pointAt_eq_length hn' F u a hu hp
  rw [signedTree, mem_twoVertexCylinder_pointedEVShape, signedTranspositionTimes_one_card hn',
    signedTranspositionTimes_two_card hn', hlen]
  change degree (realizationTree F) = i ∧
    (∃ v, Present (realizationTree F) v ∧ v ≠ [] ∧ addressLabel F signedLabel v = some 2 ∧
      v.length = d ∧ unrootedDegree (realizationTree F) v = j) ↔
    degree (realizationTree F) = i ∧ u.length = d ∧ unrootedDegree (realizationTree F) u = j
  apply and_congr_right'
  constructor
  · rintro ⟨v, hv, _, hl, hd, hj⟩
    have he := pointAt_injective' hn' F hv hu ((hlabel v).mp hl) hp
    subst v
    exact ⟨hd, hj⟩
  · rintro ⟨hd, hj⟩
    exact ⟨u, hu, hne, (hlabel u).mpr hp, hd, hj⟩

/-- Weak convergence gives convergence of the probabilities of clopen events. -/
theorem tendsto_measure_clopen {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {μ : ℕ → ProbabilityMeasure X} {ν : ProbabilityMeasure X}
    (h : Tendsto μ atTop (𝓝 ν)) {S : Set X} (hc : IsClopen S) :
    Tendsto (fun m => ((μ m : Measure X) S).toReal)
      atTop (𝓝 (((ν : Measure X) S).toReal)) := by
  have hlim := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp h
    (BoundedContinuousFunction.indicator S hc)
  simpa only [BoundedContinuousFunction.indicator_apply, integral_indicator hc.2.measurableSet,
    Pi.one_def, setIntegral_const, smul_eq_mul, mul_one, measureReal_def] using hlim

/-- The non-root address bearing label 2 in the infinite exploration is precisely the
first Find endpoint, provided the first step leaves the root. -/
theorem findOFindLabelInfty_eq_two_iff (x : EdgeMarkedTree ℝ)
    (hne : findStep x [] ≠ []) (u : Address) :
    findOFindLabelInfty x u = some 2 ↔ u = findStep x [] := by
  classical
  by_cases hu : ∃ n, (findStep x)^[n] [] = u
  · rw [findOFindLabelInfty, findLabelInfty, dite_eq_left hu]
    change some ((Nat.find hu : ℤ) + 1) = some 2 ↔ _
    constructor
    · intro he
      have hn : Nat.find hu = 1 := by
        have hz := Option.some.inj he
        omega
      simpa [hn] using (Nat.find_spec hu).symm
    · intro he
      have hle := Nat.find_min' hu (m := 1) (by simpa using he.symm)
      have hn : Nat.find hu = 1 := by
        by_contra hn
        have hz : Nat.find hu = 0 := by omega
        have hs := Nat.find_spec hu
        rw [hz, Function.iterate_zero, id_eq] at hs
        exact hne (he.symm.trans hs.symm)
      simp [hn]
  · rw [findOFindLabelInfty, findLabelInfty, dite_eq_right hu]
    change ofindLabelInfty x u = some 2 ↔ _
    have hne' : u ≠ findStep x [] := fun he => hu ⟨1, by simpa using he.symm⟩
    rw [iff_false_intro hne', iff_false]
    unfold ofindLabelInfty
    split
    · intro he
      have hz := Option.some.inj he
      omega
    · simp

/-- Find leaves the root under the hypotheses of the infinite exploration. -/
theorem findStep_root_ne_nil (x : EdgeMarkedTree ℝ) (hone : OneEnded x.1)
    (hI : NoInfiniteIncreasingPath x) (hD : NoInfiniteDecreasingPath x)
    (hdistinct : GenuineLabelsDistinct x) : findStep x [] ≠ [] := by
  intro he
  have hr := exists_findReaches_of_noInfiniteIncreasingPath x hI hdistinct (present_nil x.1)
  have ho := ofindStep_findStep hdistinct hr
  rw [he] at ho
  obtain ⟨z, (⟨_, hz⟩ | ⟨hz, _⟩), _⟩ :=
    findOFindInfty_label_exists_unique x hone hI hD hdistinct (present_nil x.1)
  · have hh : ∃ n, (ofindStep x)^[n + 1] [] = [] := ⟨0, by simpa using ho⟩
    rw [ofindLabelInfty, dite_eq_left hh] at hz
    contradiction
  · have hh : ∃ n, (findStep x)^[n] [] = [] := ⟨0, rfl⟩
    rw [findLabelInfty, dite_eq_left hh] at hz
    contradiction

/-- On a raw limit tree, the cylinder reads the first Find endpoint. -/
theorem mem_twoVertexCylinder_infty (x : EdgeMarkedTree ℝ)
    (hne : findStep x [] ≠ []) (i d j : ℕ) :
    pointedFindOFindInfty (pointedShape x) ∈ twoVertexCylinder i d j ↔
      degree x.1 = i ∧ (findStep x []).length = d ∧ unrootedDegree x.1 (findStep x []) = j := by
  rw [pointedFindOFindInfty_shape]
  refine (mem_twoVertexCylinder_pointedEVShape x (fun u => findOFindLabelInfty x u)
    i d j).trans ?_
  apply and_congr_right'
  constructor
  · rintro ⟨u, _, _, hl, hd, hj⟩
    rw [(findOFindLabelInfty_eq_two_iff x hne u).mp hl] at hd hj
    exact ⟨hd, hj⟩
  · rintro ⟨hd, hj⟩
    exact ⟨findStep x [], findStep_present x (present_nil x.1), hne,
      (findOFindLabelInfty_eq_two_iff x hne _).mpr rfl, hd, hj⟩

abbrev TwoVertexStatistics := ℕ × ℕ × ℕ

/-- The clopen cylinder corresponding to a triple of statistics. -/
def statisticsCylinder (s : TwoVertexStatistics) : Set PointedEVTree :=
  twoVertexCylinder s.1 s.2.1 s.2.2

/-- Trees that give precisely one triple of statistics, with value `s`. -/
def uniqueStatistics (s : TwoVertexStatistics) : Set PointedEVTree :=
  statisticsCylinder s ∩ ⋂ t : TwoVertexStatistics, ⋂ _ : t ≠ s, (statisticsCylinder t)ᶜ

theorem mem_uniqueStatistics {s : TwoVertexStatistics} {q : PointedEVTree} :
    q ∈ uniqueStatistics s ↔ ∀ t, q ∈ statisticsCylinder t ↔ t = s := by
  classical
  simp only [uniqueStatistics, Set.mem_inter_iff, Set.mem_iInter, Set.mem_compl_iff]
  constructor
  · rintro ⟨hs, h⟩ t
    exact ⟨fun ht => not_not.mp fun hne => h t hne ht, fun he => he ▸ hs⟩
  · intro h
    exact ⟨(h s).mpr rfl, fun t hne ht => hne ((h t).mp ht)⟩

theorem measurableSet_uniqueStatistics (s : TwoVertexStatistics) :
    MeasurableSet (uniqueStatistics s) := by
  exact (isClopen_twoVertexCylinder _ _ _).2.measurableSet.inter
    (.iInter fun _ => .iInter fun _ => (isClopen_twoVertexCylinder _ _ _).2.measurableSet.compl)

/-- Read the unique triple, using `(0,0,0)` when the required labels do not determine one. -/
def readStatistics (q : PointedEVTree) : TwoVertexStatistics :=
  open scoped Classical in
  if h : ∃ s, q ∈ uniqueStatistics s then h.choose else (0, 0, 0)

theorem readStatistics_eq_of_mem {q : PointedEVTree} {s : TwoVertexStatistics}
    (hs : q ∈ uniqueStatistics s) : readStatistics q = s := by
  have hex : ∃ t, q ∈ uniqueStatistics t := ⟨s, hs⟩
  rw [readStatistics, dite_eq_left hex]
  exact (mem_uniqueStatistics.mp hs _).mp ((mem_uniqueStatistics.mp hex.choose_spec _).mpr rfl)

theorem measurable_readStatistics : Measurable readStatistics := by
  classical
  apply measurable_to_countable'
  intro s
  have hset : readStatistics ⁻¹' {s} = uniqueStatistics s ∪
      (if s = (0, 0, 0) then (⋃ t, uniqueStatistics t)ᶜ else ∅) := by
    ext q
    by_cases h : ∃ t, q ∈ uniqueStatistics t
    · have he := readStatistics_eq_of_mem h.choose_spec
      have hm : q ∈ ⋃ t, uniqueStatistics t := Set.mem_iUnion.mpr h
      by_cases hs : s = (0, 0, 0)
      all_goals
        simp only [Set.mem_preimage, Set.mem_singleton_iff, he, Set.mem_union, hs,
          ite_true, ite_false, Set.mem_compl_iff, hm, not_true_eq_false, Set.mem_empty_iff_false,
          or_false]
        constructor
        · intro ht
          exact ht ▸ h.choose_spec
        · intro hq
          exact he.symm.trans (readStatistics_eq_of_mem hq)
    · have hnot (t : TwoVertexStatistics) : q ∉ uniqueStatistics t := fun ht => h ⟨t, ht⟩
      by_cases hs : s = (0, 0, 0) <;> simp [readStatistics, hnot, hs, eq_comm]
  rw [hset]
  exact (measurableSet_uniqueStatistics s).union (by
    split
    · exact (MeasurableSet.iUnion measurableSet_uniqueStatistics).compl
    · exact MeasurableSet.empty)

/-- Wherever a unique triple exists, reading the triple has singleton fiber equal to the
corresponding cylinder. -/
theorem mem_statisticsCylinder_iff {q : PointedEVTree} {s : TwoVertexStatistics}
    (h : ∃ t, q ∈ uniqueStatistics t) : q ∈ statisticsCylinder s ↔ readStatistics q = s := by
  rw [readStatistics_eq_of_mem h.choose_spec, mem_uniqueStatistics.mp h.choose_spec, eq_comm]

theorem signedTree_mem_uniqueStatistics {n : ℕ} [NeZero n] (hn : 4 ≤ n)
    (F : Factorization n) (c : ℝ) :
    signedTree F c ∈ uniqueStatistics
      ((signedTranspositionTimes F 1).card, (signedMovingTimes F 1).card,
        (signedTranspositionTimes F 2).card) := by
  rw [mem_uniqueStatistics]
  rintro ⟨i, d, j⟩
  change signedTree F c ∈ twoVertexCylinder i d j ↔ _
  rw [mem_twoVertexCylinder_signedTree hn]
  simp only [Prod.mk.injEq, eq_comm]

theorem infty_mem_uniqueStatistics (x : EdgeMarkedTree ℝ) (hne : findStep x [] ≠ []) :
    pointedFindOFindInfty (pointedShape x) ∈ uniqueStatistics
      (degree x.1, (findStep x []).length, unrootedDegree x.1 (findStep x [])) := by
  rw [mem_uniqueStatistics]
  rintro ⟨i, d, j⟩
  change pointedFindOFindInfty (pointedShape x) ∈ twoVertexCylinder i d j ↔ _
  rw [mem_twoVertexCylinder_infty x hne]
  simp only [Prod.mk.injEq, eq_comm]

theorem ae_uniqueStatistics_kesten :
    ∀ᵐ q ∂(kestenShapeLaw.map pointedFindOFindInfty).toMeasure,
      ∃ s, q ∈ uniqueStatistics s := by
  have hset : MeasurableSet (⋃ s, uniqueStatistics s) := .iUnion measurableSet_uniqueStatistics
  have he : kestenShapeLaw = (unitIidRealEdgeMarkedLaw poissonOneTreeLaw).map pointedShape := by
    simpa [kestenShapeLaw, poissonOnePointedUnitIidEdgeMarkLaw] using
      pointedUnitIidEdgeMarkLaw_eq_map_shape poissonOneTreeLaw
  suffices hh : ∀ᵐ q ∂(kestenShapeLaw.map pointedFindOFindInfty).toMeasure,
      q ∈ ⋃ s, uniqueStatistics s by
    exact hh.mono fun _ h => Set.mem_iUnion.mp h
  have hm : AEMeasurable pointedFindOFindInfty
      ((unitIidRealEdgeMarkedLaw poissonOneTreeLaw).toMeasure.map pointedShape) := by
    rw [← ProbabilityMeasure.toMeasure_map, ← he]
    exact aemeasurable_pointedFindOFindInfty_poissonOne
  rw [he, ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map,
    AEMeasurable.map_map_of_aemeasurable hm measurable_pointedShape.aemeasurable]
  apply (ae_map_iff (p := fun q => q ∈ ⋃ s, uniqueStatistics s)
    (hm.comp_aemeasurable measurable_pointedShape.aemeasurable) hset).2
  filter_upwards [ae_findOfind_total_poissonOne] with x hx
  exact Set.mem_iUnion.mpr ⟨_, infty_mem_uniqueStatistics x
    (findStep_root_ne_nil x hx.1 hx.2.1 hx.2.2.1 hx.2.2.2)⟩

/-- On a countable discrete space it suffices to check convergence of singleton probabilities. -/
theorem tendsto_probabilityMeasure_of_tendsto_singleton
    {X : Type*} [TopologicalSpace X] [DiscreteTopology X] [Countable X]
    [MeasurableSpace X] [BorelSpace X]
    {μ : ℕ → ProbabilityMeasure X} {ν : ProbabilityMeasure X}
    (h : ∀ x : X, Tendsto (fun m => μ m {x}) atTop (𝓝 (ν {x}))) :
    Tendsto μ atTop (𝓝 ν) := by
  let S : Set (Set X) := Set.range fun x : X => ({x} : Set X)
  have hS : IsPiSystem S := by
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ ⟨z, hz⟩
    obtain ⟨hx, hy⟩ := hz
    have he : x = y := (Set.mem_singleton_iff.mp hx).symm.trans (Set.mem_singleton_iff.mp hy)
    rw [← he, Set.inter_self]
    exact Set.mem_range_self x
  apply hS.tendsto_probabilityMeasure_of_tendsto_of_mem
  · rintro _ ⟨x, rfl⟩
    exact measurableSet_singleton x
  · intro U _ x hx
    exact ⟨{x}, Set.mem_range_self x, (isOpen_discrete _).mem_nhds rfl,
      Set.singleton_subset_iff.mpr hx⟩
  · rintro _ ⟨x, rfl⟩
    exact h x

/-- The joint law of root degree, depth of label 2, and degree of label 2 on the limit tree. -/
def kestenStatisticsLaw : ProbabilityMeasure TwoVertexStatistics :=
  (kestenShapeLaw.map pointedFindOFindInfty).map readStatistics

/-- Theorem 2.12 transfers to the joint law of the three finite trajectory statistics. -/
theorem tendsto_statistics_of_theorem_2_12
    (theorem_2_12 :
      Tendsto (fun m : ℕ => (uniformLaw (m + 1)).map fun F => signedTree F (1 / (m + 1 : ℝ)))
        atTop (𝓝 (kestenShapeLaw.map pointedFindOFindInfty))) :
    Tendsto (fun m : ℕ => (uniformLaw (m + 1)).map fun F =>
      ((signedTranspositionTimes F 1).card, (signedMovingTimes F 1).card,
        (signedTranspositionTimes F 2).card)) atTop (𝓝 kestenStatisticsLaw) := by
  apply tendsto_probabilityMeasure_of_tendsto_singleton
  rintro ⟨i, d, j⟩
  let s : TwoVertexStatistics := (i, d, j)
  let ν := kestenShapeLaw.map pointedFindOFindInfty
  have hν : kestenStatisticsLaw {s} = ν (statisticsCylinder s) := by
    rw [kestenStatisticsLaw, ProbabilityMeasure.map_apply
      _ measurable_readStatistics.aemeasurable (measurableSet_singleton s)]
    apply congrArg ENNReal.toNNReal
    apply measure_congr
    filter_upwards [ae_uniqueStatistics_kesten] with q hq
    exact propext (mem_statisticsCylinder_iff hq).symm
  have hlim := tendsto_measure_clopen theorem_2_12 (isClopen_twoVertexCylinder i d j)
  change Tendsto _ _ (𝓝 (ν.toMeasure (statisticsCylinder s)).toReal) at hlim
  have hlim' := NNReal.tendsto_coe.mp hlim
  change Tendsto (fun m : ℕ => ((uniformLaw (m + 1)).map fun F =>
    signedTree F (1 / (m + 1 : ℝ))) (statisticsCylinder s)) atTop
      (𝓝 (ν (statisticsCylinder s))) at hlim'
  rw [← hν] at hlim'
  apply hlim'.congr'
  filter_upwards [eventually_ge_atTop (3 : ℕ)] with m hm
  change ((uniformLaw (m + 1)).map (fun F => signedTree F (1 / (m + 1 : ℝ))))
      (twoVertexCylinder i d j) = _
  rw [ProbabilityMeasure.map_apply _ Measurable.of_discrete.aemeasurable
      (isClopen_twoVertexCylinder i d j).2.measurableSet,
    ProbabilityMeasure.map_apply _ Measurable.of_discrete.aemeasurable (measurableSet_singleton s)]
  congr 1
  ext F
  exact (mem_twoVertexCylinder_signedTree (by omega) F _ i d j).trans
    (by simp only [Set.mem_preimage, Set.mem_singleton_iff, s, Prod.mk.injEq])

/-- Read the three statistics from the first Find endpoint on a raw marked tree. -/
def rawStatistics (x : EdgeMarkedTree ℝ) : TwoVertexStatistics :=
  (degree x.1, (findStep x []).length, unrootedDegree x.1 (findStep x []))

theorem kestenStatisticsLaw_toMeasure :
    kestenStatisticsLaw.toMeasure =
      Measure.map rawStatistics (unitIidRealEdgeMarkedLaw poissonOneTreeLaw).toMeasure := by
  let μ := (unitIidRealEdgeMarkedLaw poissonOneTreeLaw).toMeasure
  have he : kestenShapeLaw = (unitIidRealEdgeMarkedLaw poissonOneTreeLaw).map pointedShape := by
    simpa [kestenShapeLaw, poissonOnePointedUnitIidEdgeMarkLaw] using
      pointedUnitIidEdgeMarkLaw_eq_map_shape poissonOneTreeLaw
  have hm : AEMeasurable pointedFindOFindInfty (μ.map pointedShape) := by
    change AEMeasurable pointedFindOFindInfty
      ((unitIidRealEdgeMarkedLaw poissonOneTreeLaw).map pointedShape).toMeasure
    rw [← he]
    exact aemeasurable_pointedFindOFindInfty_poissonOne
  simp only [kestenStatisticsLaw, he, ProbabilityMeasure.toMeasure_map]
  change ((μ.map pointedShape).map pointedFindOFindInfty).map readStatistics = _
  rw [AEMeasurable.map_map_of_aemeasurable hm measurable_pointedShape.aemeasurable,
    AEMeasurable.map_map_of_aemeasurable measurable_readStatistics.aemeasurable
      (hm.comp_aemeasurable measurable_pointedShape.aemeasurable)]
  apply Measure.map_congr
  filter_upwards [ae_findOfind_total_poissonOne] with x hx
  exact readStatistics_eq_of_mem (infty_mem_uniqueStatistics x
    (findStep_root_ne_nil x hx.1 hx.2.1 hx.2.2.1 hx.2.2.2))

end
end MinimalFactorizationTrajectories.Proofs.Corollary12
