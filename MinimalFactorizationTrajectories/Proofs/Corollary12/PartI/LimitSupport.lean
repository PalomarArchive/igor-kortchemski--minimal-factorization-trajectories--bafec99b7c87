/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import MinimalFactorizationTrajectories.Proofs.Corollary12.PartI.RealizationStat
public import MinimalFactorizationTrajectories.Proofs.Corollary12.PartI.BallStat
public import MinimalFactorizationTrajectories.Proofs.Corollary12.PartI.SignedTreeStat

/-!
# Labels of the limiting tree

On the almost-sure support of the Kesten tree, the infinite Find and OFind orbits are disjoint
injective sequences, so the vertex labelled `i` by `Find_∞ ∘ OFind_∞` is unique. This gives
finite balls on which `GoodDeg` and `GoodDist` hold.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open BGW BGW.LocallyFinite BGW.Spine
open MinimalFactorizationTrajectories
open MinimalFactorizationTrajectories.Proofs.Lemma26

namespace MinimalFactorizationTrajectories.Proofs.Corollary12.PartI

noncomputable section


lemma findStep_iterate_present (x : EdgeMarkedTree ℝ) (p : ℕ) {v : Address}
    (hv : Present x.1 v) : Present x.1 ((findStep x)^[p] v) := by
  induction p generalizing v with
  | zero => exact hv
  | succ p ih =>
      rw [Function.iterate_succ_apply']
      exact findStep_present x (ih hv)

lemma ofindStep_iterate_present (x : EdgeMarkedTree ℝ) (p : ℕ) {v : Address}
    (hv : Present x.1 v) : Present x.1 ((ofindStep x)^[p] v) := by
  induction p generalizing v with
  | zero => exact hv
  | succ p ih =>
      rw [Function.iterate_succ_apply']
      exact ofindStep_present x (ih hv)

lemma ofindStep_iterate_findStep (x : EdgeMarkedTree ℝ)
    (hI : NoInfiniteIncreasingPath x) (hdistinct : GenuineLabelsDistinct x) (v : Address)
    (hv : Present x.1 v) (p : ℕ) :
    (ofindStep x)^[p] ((findStep x)^[p] v) = v := by
  induction p generalizing v with
  | zero => rfl
  | succ p ih =>
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply']
      have hfp : Present x.1 ((findStep x)^[p] v) :=
        findStep_iterate_present x p hv
      rw [ofindStep_findStep hdistinct
        (exists_findReaches_of_noInfiniteIncreasingPath x hI hdistinct hfp)]
      exact ih v hv

lemma findStep_iterate_ofindStep (x : EdgeMarkedTree ℝ)
    (hD : NoInfiniteDecreasingPath x) (hdistinct : GenuineLabelsDistinct x) (v : Address)
    (hv : Present x.1 v) (p : ℕ) :
    (findStep x)^[p] ((ofindStep x)^[p] v) = v := by
  induction p generalizing v with
  | zero => rfl
  | succ p ih =>
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply']
      have hop : Present x.1 ((ofindStep x)^[p] v) :=
        ofindStep_iterate_present x p hv
      rw [findStep_ofindStep hdistinct
        (exists_ofindReaches_of_noInfiniteDecreasingPath x hD hdistinct hop)]
      exact ih v hv

lemma findStep_iterate_root_ne_nil (x : EdgeMarkedTree ℝ)
    (hone : OneEnded x.1) (hI : NoInfiniteIncreasingPath x)
    (hD : NoInfiniteDecreasingPath x) (hdistinct : GenuineLabelsDistinct x)
    {m : ℕ} (hm : 0 < m) : (findStep x)^[m] [] ≠ [] := by
  intro hret
  have hboth : (ofindStep x)^[m] [] = [] := by
    have h := congrArg (fun w => (ofindStep x)^[m] w) hret
    rw [ofindStep_iterate_findStep x hI hdistinct [] (present_nil x.1) m] at h
    exact h.symm
  have hfind : findLabelInfty x [] = some 1 := by
    unfold findLabelInfty
    have h : ∃ i, (findStep x)^[i] [] = [] := ⟨0, rfl⟩
    rw [dite_eq_left h]
    have hmin : Nat.find h = 0 := (Nat.find_eq_iff h).mpr ⟨rfl, fun n hn => by omega⟩
    simp [hmin]
  have hofind_some : ∃ z, ofindLabelInfty x [] = some z := by
    have h : ∃ j, (ofindStep x)^[j + 1] [] = [] := ⟨m - 1, by
      have hm1 : m - 1 + 1 = m := by omega
      rw [hm1]; exact hboth⟩
    refine ⟨-((Nat.find h : ℤ)), ?_⟩
    unfold ofindLabelInfty
    rw [dite_eq_left h]
  obtain ⟨z, hz⟩ := hofind_some
  obtain ⟨w, hdisj, _⟩ := findOFindInfty_label_exists_unique x hone hI hD hdistinct
    (present_nil x.1)
  rcases hdisj with ⟨hf, ho⟩ | ⟨hf, ho⟩
  · rw [hz] at ho
    cases ho
  · rw [hfind] at hf
    cases hf

lemma ofindStep_iterate_root_ne_nil (x : EdgeMarkedTree ℝ)
    (hone : OneEnded x.1) (hI : NoInfiniteIncreasingPath x)
    (hD : NoInfiniteDecreasingPath x) (hdistinct : GenuineLabelsDistinct x)
    {m : ℕ} (hm : 0 < m) : (ofindStep x)^[m] [] ≠ [] := by
  intro hret
  have h := congrArg (fun w => (findStep x)^[m] w) hret
  rw [findStep_iterate_ofindStep x hD hdistinct [] (present_nil x.1) m] at h
  exact findStep_iterate_root_ne_nil x hone hI hD hdistinct hm h.symm

lemma findStep_iterate_injective (x : EdgeMarkedTree ℝ)
    (hone : OneEnded x.1) (hI : NoInfiniteIncreasingPath x)
    (hD : NoInfiniteDecreasingPath x) (hdistinct : GenuineLabelsDistinct x)
    {i j : ℕ} (h : (findStep x)^[i] [] = (findStep x)^[j] []) : i = j := by
  wlog hij : i ≤ j generalizing i j
  · exact (this h.symm (by omega)).symm
  by_contra hne
  have hlt : i < j := by omega
  have hj : j = i + (j - i) := by omega
  rw [hj, Function.iterate_add_apply] at h
  have h' := congrArg (fun w => (ofindStep x)^[i] w) h
  have hpres : Present x.1 ((findStep x)^[j - i] []) :=
    findStep_iterate_present x (j - i) (present_nil x.1)
  rw [ofindStep_iterate_findStep x hI hdistinct [] (present_nil x.1) i,
    ofindStep_iterate_findStep x hI hdistinct ((findStep x)^[j - i] []) hpres i] at h'
  exact findStep_iterate_root_ne_nil x hone hI hD hdistinct (m := j - i) (by omega) h'.symm

lemma ofindStep_iterate_injective (x : EdgeMarkedTree ℝ)
    (hone : OneEnded x.1) (hI : NoInfiniteIncreasingPath x)
    (hD : NoInfiniteDecreasingPath x) (hdistinct : GenuineLabelsDistinct x)
    {i j : ℕ} (h : (ofindStep x)^[i] [] = (ofindStep x)^[j] []) : i = j := by
  wlog hij : i ≤ j generalizing i j
  · exact (this h.symm (by omega)).symm
  by_contra hne
  have hlt : i < j := by omega
  have hj : j = i + (j - i) := by omega
  rw [hj, Function.iterate_add_apply] at h
  have h' := congrArg (fun w => (findStep x)^[i] w) h
  have hpres : Present x.1 ((ofindStep x)^[j - i] []) :=
    ofindStep_iterate_present x (j - i) (present_nil x.1)
  rw [findStep_iterate_ofindStep x hD hdistinct [] (present_nil x.1) i,
    findStep_iterate_ofindStep x hD hdistinct ((ofindStep x)^[j - i] []) hpres i] at h'
  exact ofindStep_iterate_root_ne_nil x hone hI hD hdistinct (m := j - i) (by omega) h'.symm

/-- The vertex labelled `i` by `Find_∞ ∘ OFind_∞` is present. -/
lemma labelledVertex_present (x : EdgeMarkedTree ℝ) (i : ℤ) :
    Present x.1 (labelledVertex x i) := by
  unfold labelledVertex
  by_cases hi : 1 ≤ i
  · rw [ite_eq_left hi]
    exact findStep_iterate_present x _ (present_nil x.1)
  · rw [ite_eq_right hi]
    exact ofindStep_iterate_present x _ (present_nil x.1)

lemma findLabelInfty_labelledVertex (x : EdgeMarkedTree ℝ)
    (hone : OneEnded x.1) (hI : NoInfiniteIncreasingPath x)
    (hD : NoInfiniteDecreasingPath x) (hdistinct : GenuineLabelsDistinct x)
    {i : ℤ} (hi : 1 ≤ i) :
    findLabelInfty x (labelledVertex x i) = some i := by
  classical
  unfold labelledVertex
  rw [ite_eq_left hi]
  let k : ℕ := (i - 1).toNat
  have hk : (k : ℤ) = i - 1 := by
    dsimp [k]
    exact Int.toNat_of_nonneg (by omega)
  unfold findLabelInfty
  let P : ℕ → Prop := fun j => (findStep x)^[j] [] = (findStep x)^[k] []
  have hP : ∃ j, P j := ⟨k, rfl⟩
  rw [dite_eq_left hP]
  have hmax : Nat.find hP = k := by
    apply (Nat.find_eq_iff hP).mpr
    refine ⟨rfl, ?_⟩
    intro j hj hjeq
    have heq := findStep_iterate_injective x hone hI hD hdistinct hjeq
    omega
  rw [hmax]
  exact congrArg some (by omega)

lemma ofindLabelInfty_labelledVertex (x : EdgeMarkedTree ℝ)
    (hone : OneEnded x.1) (hI : NoInfiniteIncreasingPath x)
    (hD : NoInfiniteDecreasingPath x) (hdistinct : GenuineLabelsDistinct x)
    {i : ℤ} (hi : ¬ 1 ≤ i) :
    ofindLabelInfty x (labelledVertex x i) = some i := by
  classical
  unfold labelledVertex
  rw [ite_eq_right hi]
  let k : ℕ := (1 - i).toNat
  have hk : (k : ℤ) = 1 - i := by
    dsimp [k]
    exact Int.toNat_of_nonneg (by omega)
  have hk1 : 1 ≤ k := by omega
  unfold ofindLabelInfty
  let P : ℕ → Prop := fun j => (ofindStep x)^[j + 1] [] = (ofindStep x)^[k] []
  have hkstep : k - 1 + 1 = k := by omega
  have hP : ∃ j, P j := ⟨k - 1, by
    dsimp [P]
    change (ofindStep x)^[k - 1 + 1] [] = (ofindStep x)^[k] []
    rw [hkstep]⟩
  rw [dite_eq_left hP]
  have hmin : Nat.find hP = k - 1 := by
    apply (Nat.find_eq_iff hP).mpr
    refine ⟨?_, ?_⟩
    · dsimp [P]
      change (ofindStep x)^[k - 1 + 1] [] = (ofindStep x)^[k] []
      rw [hkstep]
    · intro j hj hjeq
      have heq := ofindStep_iterate_injective x hone hI hD hdistinct hjeq
      omega
  rw [hmin]
  exact congrArg some (by omega)

lemma findLabelInfty_ne_some_of_labelledVertex_ofind (x : EdgeMarkedTree ℝ)
    (hone : OneEnded x.1) (hI : NoInfiniteIncreasingPath x)
    (hD : NoInfiniteDecreasingPath x) (hdistinct : GenuineLabelsDistinct x)
    {i : ℤ} (hi : ¬ 1 ≤ i) :
    findLabelInfty x (labelledVertex x i) = none := by
  classical
  unfold findLabelInfty
  split_ifs with h
  · exfalso
    obtain ⟨j, hj⟩ := h
    unfold labelledVertex at hj
    rw [ite_eq_right hi] at hj
    let k : ℕ := (1 - i).toNat
    have hk : (k : ℤ) = 1 - i := by
      dsimp [k]
      exact Int.toNat_of_nonneg (by omega)
    have hk1 : 0 < k := by omega
    have hj' : (findStep x)^[j] [] = (ofindStep x)^[k] [] := by simpa [k] using hj
    have h' := congrArg (fun w => (ofindStep x)^[j] w) hj'
    rw [ofindStep_iterate_findStep x hI hdistinct [] (present_nil x.1) j,
      ← Function.iterate_add_apply] at h'
    exact ofindStep_iterate_root_ne_nil x hone hI hD hdistinct (m := j + k) (by omega) h'.symm
  · rfl

lemma ofindLabelInfty_ne_some_of_labelledVertex_find (x : EdgeMarkedTree ℝ)
    (hone : OneEnded x.1) (hI : NoInfiniteIncreasingPath x)
    (hD : NoInfiniteDecreasingPath x) (hdistinct : GenuineLabelsDistinct x)
    {i : ℤ} (hi : 1 ≤ i) :
    ofindLabelInfty x (labelledVertex x i) = none := by
  classical
  unfold ofindLabelInfty
  split_ifs with h
  · exfalso
    obtain ⟨j, hj⟩ := h
    unfold labelledVertex at hj
    rw [ite_eq_left hi] at hj
    let k : ℕ := (i - 1).toNat
    have hk : (k : ℤ) = i - 1 := by
      dsimp [k]
      exact Int.toNat_of_nonneg (by omega)
    have hj' : (ofindStep x)^[j + 1] [] = (findStep x)^[k] [] := by simpa [k] using hj
    have h' := congrArg (fun w => (findStep x)^[j + 1] w) hj'
    rw [findStep_iterate_ofindStep x hD hdistinct [] (present_nil x.1) (j + 1),
      ← Function.iterate_add_apply] at h'
    exact findStep_iterate_root_ne_nil x hone hI hD hdistinct (m := (j + 1) + k) (by omega) h'.symm
  · rfl

lemma findOFindLabelInfty_labelledVertex (x : EdgeMarkedTree ℝ)
    (hone : OneEnded x.1) (hI : NoInfiniteIncreasingPath x)
    (hD : NoInfiniteDecreasingPath x) (hdistinct : GenuineLabelsDistinct x) (i : ℤ) :
    findOFindLabelInfty x (labelledVertex x i) = some i := by
  unfold findOFindLabelInfty
  by_cases hi : 1 ≤ i
  · rw [findLabelInfty_labelledVertex x hone hI hD hdistinct hi,
      ofindLabelInfty_ne_some_of_labelledVertex_find x hone hI hD hdistinct hi]
    rfl
  · rw [findLabelInfty_ne_some_of_labelledVertex_ofind x hone hI hD hdistinct hi,
      ofindLabelInfty_labelledVertex x hone hI hD hdistinct hi]
    rfl

lemma eq_labelledVertex_of_findOFindLabelInfty_eq (x : EdgeMarkedTree ℝ)
    {u : Address} {i : ℤ} (hlabel : findOFindLabelInfty x u = some i) :
    u = labelledVertex x i := by
  classical
  unfold findOFindLabelInfty at hlabel
  cases hf : findLabelInfty x u with
  | some z =>
      have hzi : z = i := by
        rw [hf] at hlabel
        cases ho : ofindLabelInfty x u <;> simpa [ho] using hlabel
      subst hzi
      unfold findLabelInfty at hf
      split_ifs at hf with h
      have hz : z = (Nat.find h : ℤ) + 1 := (Option.some.inj hf).symm
      have hspec : (findStep x)^[Nat.find h] [] = u := Nat.find_spec h
      have hzpos : 1 ≤ z := by omega
      rw [← hspec]
      unfold labelledVertex
      rw [ite_eq_left hzpos]
      congr 1
      have hk : (z - 1) = (Nat.find h : ℤ) := by omega
      rw [show (z - 1) = ((Nat.find h : ℕ) : ℤ) from hk, Int.toNat_natCast]
  | none =>
      rw [hf] at hlabel
      cases ho : ofindLabelInfty x u with
      | none =>
          rw [ho] at hlabel
          simp at hlabel
      | some z =>
          rw [ho] at hlabel
          simp at hlabel
          subst z
          unfold ofindLabelInfty at ho
          split_ifs at ho with h
          have hi_eq : i = -(Nat.find h : ℤ) := (Option.some.inj ho).symm
          have hspec : (ofindStep x)^[Nat.find h + 1] [] = u := Nat.find_spec h
          have hile : ¬ 1 ≤ i := by omega
          rw [← hspec]
          unfold labelledVertex
          rw [ite_eq_right hile]
          congr 1
          have hk : 1 - i = ((Nat.find h + 1 : ℕ) : ℤ) := by omega
          rw [show 1 - i = ((Nat.find h + 1 : ℕ) : ℤ) from hk, Int.toNat_natCast]

/-- Finite plane representative of the radius-`R` ball of `pointedEVShape label x`. -/
@[reducible] noncomputable def rawTruncRep (label : Address → VertexLabel) (x : EdgeMarkedTree ℝ) (R : ℕ) :
    PointedPlaneRep (ℝ × VertexLabel) :=
  ⟨truncate R x.1,
    planeEdgeMarkVector (truncate R x.1)
      (fun u => (x.2 (PlaneTree.positiveAddress u),
        if PlaneTree.positiveAddress u = [] then none else label (PlaneTree.positiveAddress u)))⟩

lemma evPlaneDegreeOfLabel_pointedEVShape_trunc (label : Address → VertexLabel)
    (x : EdgeMarkedTree ℝ) (R : ℕ) (i : ℤ) :
    evPlaneDegreeOfLabel (pointedEVTruncate R (pointedEVShape label x)) i =
      planeDegreeOfLabel (label []) (rawTruncRep label x R) i := by
  unfold evPlaneDegreeOfLabel pointedEVShape
  rw [pointedEVTruncate_mk]
  rfl

lemma evPlaneDistOfLabels_pointedEVShape_trunc (label : Address → VertexLabel)
    (x : EdgeMarkedTree ℝ) (R : ℕ) (i : ℤ) :
    evPlaneDistOfLabels (pointedEVTruncate R (pointedEVShape label x)) i =
      planeDistOfLabels (label []) (rawTruncRep label x R) i := by
  unfold evPlaneDistOfLabels pointedEVShape
  rw [pointedEVTruncate_mk]
  rfl

lemma evPlaneGoodDeg_pointedEVShape_trunc_general (label : Address → VertexLabel)
    (x : EdgeMarkedTree ℝ) (R k : ℕ) (i : ℤ) :
    evPlaneGoodDeg R (pointedEVTruncate k (pointedEVShape label x)) i ↔
      planeGoodDeg R (label []) (rawTruncRep label x k) i := by
  unfold evPlaneGoodDeg pointedEVShape
  rw [pointedEVTruncate_mk]
  rfl

lemma evPlaneGoodDist_pointedEVShape_trunc (label : Address → VertexLabel)
    (x : EdgeMarkedTree ℝ) (R : ℕ) (i : ℤ) :
    evPlaneGoodDist (pointedEVTruncate R (pointedEVShape label x)) i ↔
      planeGoodDist (label []) (rawTruncRep label x R) i := by
  unfold evPlaneGoodDist pointedEVShape
  rw [pointedEVTruncate_mk]
  rfl

lemma planeVertexLabel_rawTruncRep (label : Address → VertexLabel) (x : EdgeMarkedTree ℝ) (R : ℕ)
    (v : (truncate R x.1).Vertex) :
    planeVertexLabel (label []) (rawTruncRep label x R) v =
      label (PlaneTree.positiveAddress v.1) := by
  unfold planeVertexLabel rawTruncRep
  by_cases hv : v.1 = []
  · simp [hv]
  · simp only [dite_eq_right hv]
    unfold planeEdgeMarkVector
    rw [nonRootDfsAddress_pointedPlaneIndexOfVertex v hv]
    have hpos : PlaneTree.positiveAddress v.1 ≠ [] := by
      intro h
      apply hv
      exact List.map_eq_nil_iff.mp h
    simp [hpos]

/-- The vertex of the radius-`R` truncation corresponding to a present address. -/
noncomputable def truncVertexOfTree (T : Tree) (R : ℕ) (u : Address) (hu : Present T u)
    (hlen : u.length ≤ R) : (truncate R T).Vertex :=
  let v := Classical.choose (PlaneTree.exists_positiveAddress_of_present hu)
  have hv : PlaneTree.positiveAddress v = u := Classical.choose_spec
    (PlaneTree.exists_positiveAddress_of_present hu)
  ⟨v, (pointed_isVertex_truncate_iff T R v).mpr ⟨by rw [hv]; exact hu, by
    have hlen' : v.length = u.length := by
      simpa [PlaneTree.positiveAddress] using congrArg List.length hv
    exact hlen'.trans_le hlen⟩⟩

lemma positiveAddress_truncVertexOfTree (T : Tree) (R : ℕ) (u : Address) (hu : Present T u)
    (hlen : u.length ≤ R) :
    PlaneTree.positiveAddress (truncVertexOfTree T R u hu hlen).1 = u := by
  classical
  unfold truncVertexOfTree
  exact Classical.choose_spec (PlaneTree.exists_positiveAddress_of_present hu)

lemma length_truncVertexOfTree (T : Tree) (R : ℕ) (u : Address) (hu : Present T u)
    (hlen : u.length ≤ R) :
    (truncVertexOfTree T R u hu hlen).1.length = u.length := by
  rw [← positiveAddress_length, positiveAddress_truncVertexOfTree]

lemma eq_truncVertexOfTree_of_planeVertexLabel_eq (label : Address → VertexLabel)
    (x : EdgeMarkedTree ℝ) (R : ℕ) (u0 : Address) (hu0 : Present x.1 u0)
    (hlen0 : u0.length ≤ R) {i : ℤ}
    (huniq : ∀ u, Present x.1 u → label u = some i → u = u0)
    (v : (truncate R x.1).Vertex)
    (hv : planeVertexLabel (label []) (rawTruncRep label x R) v = some i) :
    v = truncVertexOfTree x.1 R u0 hu0 hlen0 := by
  have hlab := planeVertexLabel_rawTruncRep label x R v
  rw [hv] at hlab
  have hvu : PlaneTree.positiveAddress v.1 = u0 := by
    apply huniq (PlaneTree.positiveAddress v.1)
    · exact ((pointed_isVertex_truncate_iff x.1 R v.1).mp v.2).1
    · exact hlab.symm
  have hposv : PlaneTree.positiveAddress v.1 =
      PlaneTree.positiveAddress (truncVertexOfTree x.1 R u0 hu0 hlen0).1 := by
    rw [hvu, positiveAddress_truncVertexOfTree]
  apply Subtype.ext
  exact (List.map_injective_iff.mpr Nat.succ_injective) hposv

lemma goodDeg_pointedEVShape_of_unique (label : Address → VertexLabel) (x : EdgeMarkedTree ℝ)
    {i : ℤ} {u0 : Address} (hu0 : Present x.1 u0) (hlabel0 : label u0 = some i)
    (huniq : ∀ u, Present x.1 u → label u = some i → u = u0) :
    GoodDeg (u0.length + 1) (pointedEVShape label x) i := by
  classical
  let R := u0.length + 1
  let w := truncVertexOfTree x.1 (R + 1) u0 hu0 (by dsimp [R]; omega)
  have hwLen : w.1.length ≤ R := by
    rw [length_truncVertexOfTree]
    dsimp [R]; omega
  have hwLab : planeVertexLabel (label []) (rawTruncRep label x (R + 1)) w = some i := by
    rw [planeVertexLabel_rawTruncRep, positiveAddress_truncVertexOfTree, hlabel0]
  unfold GoodDeg
  rw [evPlaneGoodDeg_pointedEVShape_trunc_general]
  dsimp only [rawTruncRep]
  refine ⟨w, hwLen, hwLab, ?_, ?_⟩
  · intro v _ hv
    exact eq_truncVertexOfTree_of_planeVertexLabel_eq label x (R + 1) u0 hu0
      (by dsimp [R]; omega) huniq v hv
  · intro v hvw
    have hvLen : v.1.length ≤ R := by
      rw [← positiveAddress_length v.1]
      have hpresv : Present x.1 (PlaneTree.positiveAddress v.1) :=
        ((pointed_isVertex_truncate_iff x.1 (R + 1) v.1).mp v.2).1
      have hpresw : Present x.1 (PlaneTree.positiveAddress w.1) :=
        ((pointed_isVertex_truncate_iff x.1 (R + 1) w.1).mp w.2).1
      have hadj := (trunc_vertexGraph_adj_iff_pointedParentGraph (T := x.1) (R + 1) w v
        hpresw hpresv).mp hvw
      rw [pointedParentGraph_adj_iff] at hadj
      have hposw : PlaneTree.positiveAddress w.1 = u0 := positiveAddress_truncVertexOfTree _ _ _ _ _
      have hlen := length_le_succ_of_treeAdjacent (T := x.1) hadj.2
      change (PlaneTree.positiveAddress v.1).length ≤
        (PlaneTree.positiveAddress w.1).length + 1 at hlen
      rw [hposw] at hlen
      dsimp [R] at hlen ⊢
      omega
    exact hvLen

lemma goodDist_pointedEVShape_of_unique (label : Address → VertexLabel) (x : EdgeMarkedTree ℝ)
    {i : ℤ} {u0 u1 : Address} (hu0 : Present x.1 u0) (hu1 : Present x.1 u1)
    (hlabel0 : label u0 = some i) (hlabel1 : label u1 = some (i + 1))
    (huniq0 : ∀ u, Present x.1 u → label u = some i → u = u0)
    (huniq1 : ∀ u, Present x.1 u → label u = some (i + 1) → u = u1) :
    GoodDist (max u0.length u1.length) (pointedEVShape label x) i := by
  classical
  let R := max u0.length u1.length
  unfold GoodDist
  rw [evPlaneGoodDist_pointedEVShape_trunc]
  unfold planeGoodDist
  dsimp only [rawTruncRep]
  let w0 := truncVertexOfTree x.1 R u0 hu0 (by dsimp [R]; omega)
  let w1 := truncVertexOfTree x.1 R u1 hu1 (by dsimp [R]; omega)
  have hset0 : treeVerticesWithLabel (planeVertexLabel (label []) (rawTruncRep label x R)) i = {w0} := by
    ext v
    unfold treeVerticesWithLabel
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hv
      exact eq_truncVertexOfTree_of_planeVertexLabel_eq label x R u0 hu0 (by dsimp [R]; omega)
        huniq0 v hv
    · intro hv
      subst hv
      rw [planeVertexLabel_rawTruncRep, positiveAddress_truncVertexOfTree, hlabel0]
  have hset1 : treeVerticesWithLabel (planeVertexLabel (label []) (rawTruncRep label x R)) (i + 1) = {w1} := by
    ext v
    unfold treeVerticesWithLabel
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hv
      exact eq_truncVertexOfTree_of_planeVertexLabel_eq label x R u1 hu1 (by dsimp [R]; omega)
        huniq1 v hv
    · intro hv
      subst hv
      rw [planeVertexLabel_rawTruncRep, positiveAddress_truncVertexOfTree, hlabel1]
  rw [hset0, hset1]
  simp

/-- The set of limit trees on which both a good degree radius and a good distance radius exist. -/
def LimitGood (i : ℤ) (q : PointedEVTree) : Prop :=
  (∃ R, GoodDeg R q i) ∧ (∃ R, GoodDist R q i)

lemma isOpen_setOf_exists_goodDeg (i : ℤ) : IsOpen {q : PointedEVTree | ∃ R, GoodDeg R q i} := by
  have hset : {q : PointedEVTree | ∃ R, GoodDeg R q i} =
      ⋃ R : ℕ, {q : PointedEVTree | GoodDegBool R q i = true} := by
    ext q
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    exact exists_congr fun R => goodDeg_iff_bool R q i
  rw [hset]
  exact isOpen_iUnion fun R =>
    (continuous_goodDegBool R i).isOpen_preimage _ (isOpen_discrete {true})

lemma isOpen_setOf_exists_goodDist (i : ℤ) : IsOpen {q : PointedEVTree | ∃ R, GoodDist R q i} := by
  have hset : {q : PointedEVTree | ∃ R, GoodDist R q i} =
      ⋃ R : ℕ, {q : PointedEVTree | GoodDistBool R q i = true} := by
    ext q
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    exact exists_congr fun R => goodDist_iff_bool R q i
  rw [hset]
  exact isOpen_iUnion fun R =>
    (continuous_goodDistBool R i).isOpen_preimage _ (isOpen_discrete {true})

lemma measurableSet_LimitGood (i : ℤ) : MeasurableSet {q : PointedEVTree | LimitGood i q} :=
  (isOpen_setOf_exists_goodDeg i).measurableSet.inter
    (isOpen_setOf_exists_goodDist i).measurableSet

/-- Under the Kesten pointed marked law, every signed label exists uniquely and hence lies in a
finite ball with verified degree and distance stability. -/
theorem ae_LimitGood (i : ℤ) :
    ∀ᵐ q ∂((kestenShapeLaw.map pointedFindOFindInfty :
      ProbabilityMeasure PointedEVTree) : Measure PointedEVTree), LimitGood i q := by
  let rawLaw : Measure (EdgeMarkedTree ℝ) :=
    (BGW.Spine.unitIidRealEdgeMarkedLaw BGW.Spine.poissonOneTreeLaw).toMeasure
  have hshape : (kestenShapeLaw : Measure (PointedEdgeMarkedTree ℝ)) =
      rawLaw.map BGW.Spine.pointedShape := by
    change ((BGW.Spine.pointedUnitIidEdgeMarkLaw BGW.Spine.poissonOneTreeLaw :
      ProbabilityMeasure (PointedEdgeMarkedTree ℝ)) : Measure (PointedEdgeMarkedTree ℝ)) = _
    rw [BGW.Spine.pointedUnitIidEdgeMarkLaw_eq_map_shape]
    rfl
  have h0a : AEMeasurable BGW.Spine.pointedFindOFindInfty (rawLaw.map BGW.Spine.pointedShape) := by
    have h0 : AEMeasurable BGW.Spine.pointedFindOFindInfty
        (kestenShapeLaw : Measure (PointedEdgeMarkedTree ℝ)) :=
      BGW.Spine.aemeasurable_pointedFindOFindInfty_poissonOne
    rw [hshape] at h0
    exact h0
  have hf : AEMeasurable BGW.Spine.pointedShape rawLaw :=
    BGW.Spine.measurable_pointedShape.aemeasurable
  have hmeas : AEMeasurable (fun x : EdgeMarkedTree ℝ =>
      BGW.Spine.pointedFindOFindInfty (BGW.Spine.pointedShape x)) rawLaw :=
    h0a.comp_aemeasurable' hf
  have hmap : ((kestenShapeLaw.map pointedFindOFindInfty : ProbabilityMeasure PointedEVTree) :
      Measure PointedEVTree) = rawLaw.map (fun x =>
        BGW.Spine.pointedFindOFindInfty (BGW.Spine.pointedShape x)) := by
    change Measure.map BGW.Spine.pointedFindOFindInfty
      (kestenShapeLaw : Measure (PointedEdgeMarkedTree ℝ)) = _
    rw [hshape, AEMeasurable.map_map_of_aemeasurable h0a hf]
    rfl
  rw [hmap]
  rw [ae_map_iff hmeas (measurableSet_LimitGood i)]
  filter_upwards [BGW.Spine.ae_findOfind_total_poissonOne] with x hx
  obtain ⟨hone, hI, hD, hdistinct⟩ := hx
  set label : Address → VertexLabel := findOFindLabelInfty x with hlabel_def
  have hq : BGW.Spine.pointedFindOFindInfty (BGW.Spine.pointedShape x) =
      BGW.Spine.pointedEVShape label x := by
    rw [BGW.Spine.pointedFindOFindInfty_shape]
  rw [hq]
  have huniq_all : ∀ j : ℤ, ∀ u, Present x.1 u → label u = some j →
      u = labelledVertex x j := by
    intro j u hu hlab
    exact eq_labelledVertex_of_findOFindLabelInfty_eq x hlab
  have hlab_all : ∀ j : ℤ, label (labelledVertex x j) = some j :=
    fun j => findOFindLabelInfty_labelledVertex x hone hI hD hdistinct j
  constructor
  · refine ⟨(labelledVertex x i).length + 1, ?_⟩
    exact goodDeg_pointedEVShape_of_unique label x (labelledVertex_present x i)
      (hlab_all i) (huniq_all i)
  · refine ⟨max (labelledVertex x i).length (labelledVertex x (i + 1)).length, ?_⟩
    exact goodDist_pointedEVShape_of_unique label x (labelledVertex_present x i)
      (labelledVertex_present x (i + 1)) (hlab_all i) (hlab_all (i + 1))
      (huniq_all i) (huniq_all (i + 1))

end

end MinimalFactorizationTrajectories.Proofs.Corollary12.PartI

