/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import MinimalFactorizationTrajectories.Statements
public import MinimalFactorizationTrajectories.StatementsSupplement

/-!
# Solution: comparison interface for random minimal transposition factorizations

Exports the proved declarations compared with `MinimalFactorizationTrajectoriesChallenge`,
without importing the Challenge. The interface definitions `MinimalFactorizationTrajectories.Interface.*`
have the same bodies as in the Challenge; the lemmas below prove that they agree with the
frozen library declarations, and the compared statements are transported from the frozen
theorems.
-/

@[expose] public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.auxLemma false
set_option warn.classDefReducibility false
open Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal Topology BigOperators

namespace MinimalFactorizationTrajectories.Interface

open BGW BGW.LocallyFinite BGW.Spine
open MinimalFactorizationTrajectories

/-! ## Interface definitions -/

/-- Eligibility by genuine adjacency and the optional preceding-label bound. -/
def explorationEligible (increasing : Bool) (x : EdgeMarkedTree ℝ)
    (bound : Option ℝ) (v w : Address) : Prop :=
  TreeAdjacent x.1 v w ∧
    ∀ r, bound = some r →
      if increasing then r < edgeLabel x v w else edgeLabel x v w < r

/-- An eligible edge attaining the greedy extremum. -/
def explorationCandidate (increasing : Bool) (x : EdgeMarkedTree ℝ)
    (bound : Option ℝ) (v w : Address) : Prop :=
  explorationEligible increasing x bound v w ∧
    ∀ z, explorationEligible increasing x bound v z →
      if increasing then edgeLabel x v w ≤ edgeLabel x v z
        else edgeLabel x v z ≤ edgeLabel x v w

/-- One transition of the relational greedy automaton. -/
def explorationTransition (increasing : Bool) (x : EdgeMarkedTree ℝ) :
    Option ℝ × Address → Option ℝ × Address → Prop :=
  fun s t => (∃! w, explorationCandidate increasing x s.1 s.2 w) ∧
      explorationCandidate increasing x s.1 s.2 t.2 ∧
    t.1 = some (edgeLabel x s.2 t.2)

/-- Reachability by a finite chain of unique greedy transitions. -/
def explorationReaches (increasing : Bool) (x : EdgeMarkedTree ℝ)
    (v w : Address) : Prop :=
  ∃ b : Option ℝ,
    Relation.ReflTransGen (explorationTransition increasing x) (none, v) (b, w) ∧
    Present x.1 w ∧
    ∀ z, ¬explorationEligible increasing x b w z

/-- A finite strictly increasing greedy Find chain from `v` ends at `w`. -/
@[no_expose]
def FindReaches (x : EdgeMarkedTree ℝ) (v w : Address) : Prop :=
  explorationReaches true x v w

/-- A finite strictly decreasing greedy OFind chain from `v` ends at `w`. -/
@[no_expose]
def OFindReaches (x : EdgeMarkedTree ℝ) (v w : Address) : Prop :=
  explorationReaches false x v w

/-- The uniquely determined terminal of a Find chain, with fallback to `v`. -/
@[no_expose]
noncomputable def findStep (x : EdgeMarkedTree ℝ) (v : Address) : Address :=
  open scoped Classical in
  if h : ∃! w, FindReaches x v w then Classical.choose h else v

/-- The uniquely determined terminal of an OFind chain, with fallback to `v`. -/
@[no_expose]
noncomputable def ofindStep (x : EdgeMarkedTree ℝ) (v : Address) : Address :=
  open scoped Classical in
  if h : ∃! w, OFindReaches x v w then Classical.choose h else v

/-- Unbounded forward exploration label. -/
noncomputable def findLabelInfty (x : EdgeMarkedTree ℝ) (u : Address) : Option ℤ :=
  open scoped Classical in
  if h : ∃ i, (findStep x)^[i] [] = u then some (Nat.find h + 1) else none

/-- Unbounded reverse exploration label. -/
noncomputable def ofindLabelInfty (x : EdgeMarkedTree ℝ) (u : Address) : Option ℤ :=
  open scoped Classical in
  if h : ∃ i, (ofindStep x)^[i + 1] [] = u then some (-(Nat.find h : ℤ)) else none

/-- Composition of infinite Find and OFind labels, Find taking precedence. -/
noncomputable def findOFindLabelInfty (x : EdgeMarkedTree ℝ) (u : Address) : Option ℤ :=
  findLabelInfty x u <|> ofindLabelInfty x u

/-- Unnormalized mass of a spinal step. -/
noncomputable def spineStepWeight (μ : Measure ℕ) : SpineStep → ℝ≥0∞ :=
  fun p => μ {p.1.1}

private def spineStepEquiv : SpineStep ≃ Σ k : ℕ, Fin k where
  toFun p := ⟨p.1.1, ⟨p.1.2 - 1, by omega⟩⟩
  invFun p := ⟨(p.1, p.2.1 + 1), by omega⟩
  left_inv p := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · exact Nat.sub_add_cancel p.2.1
  right_inv := by
    rintro ⟨k, j⟩
    apply Sigma.ext rfl
    simp

private theorem tsum_spineStepWeight (μ : Measure ℕ) :
    ∑' p : SpineStep, spineStepWeight μ p = offspringMean μ := by
  rw [← spineStepEquiv.symm.tsum_eq, ENNReal.tsum_sigma']
  change (∑' a : ℕ, ∑' _ : Fin a, μ {a}) = _
  simp only [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  simp only [offspringMean, lintegral_countable']

/-- First normalization side condition for `spineStepLaw`. -/
theorem spineStepLaw._proof_1 (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hm0 : offspringMean μ ≠ 0) (hmfin : offspringMean μ ≠ ⊤) :
    (∑' p : SpineStep, spineStepWeight μ p) ≠ 0 := by
  rw [tsum_spineStepWeight]
  exact hm0

/-- Second normalization side condition for `spineStepLaw`. -/
theorem spineStepLaw._proof_2 (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hm0 : offspringMean μ ≠ 0) (hmfin : offspringMean μ ≠ ⊤) :
    (∑' p : SpineStep, spineStepWeight μ p) ≠ ⊤ := by
  rw [tsum_spineStepWeight]
  exact hmfin

/-- Joint law of a size-biased degree and a uniform valid distinguished child. -/
@[no_expose, nolint unusedArguments]
noncomputable def spineStepLaw (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hm0 : offspringMean μ ≠ 0) (hmfin : offspringMean μ ≠ ⊤) : PMF SpineStep :=
  PMF.normalize (spineStepWeight μ) (spineStepLaw._proof_1 μ hm0 hmfin)
    (spineStepLaw._proof_2 μ hm0 hmfin)

/-- Equality of the interface and library spinal-step laws. -/
theorem spineStepLaw_eq (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hm0 : offspringMean μ ≠ 0) (hmfin : offspringMean μ ≠ ⊤) :
    spineStepLaw μ hm0 hmfin = BGW.Spine.spineStepLaw μ hm0 hmfin := by
  ext p
  rw [spineStepLaw, PMF.normalize_apply, BGW.Spine.spineStepLaw_apply, tsum_spineStepWeight]
  rfl

/-- Joint law of the constructed tree and its spinal index sequence. -/
noncomputable def jointLaw (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hm0 : offspringMean μ ≠ 0) (hmfin : offspringMean μ ≠ ⊤) :
    Measure (Tree × (ℕ → ℕ)) :=
  ((Measure.infinitePi (fun _ : ℕ => (spineStepLaw μ hm0 hmfin).toMeasure)).prod
    (offspringFieldLaw μ)).map
      (fun z => (spinalTree z.1 z.2, fun n => (z.1 n).1.2))

/-- Equality of the interface and library joint laws. -/
theorem jointLaw_eq (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hm0 : offspringMean μ ≠ 0) (hmfin : offspringMean μ ≠ ⊤) :
    jointLaw μ hm0 hmfin = BGW.Spine.jointLaw μ hm0 hmfin := by
  simp only [jointLaw, BGW.Spine.jointLaw, spineStepLaw_eq]

/-- The tree marginal of the size-biased spinal construction. -/
noncomputable def treeLaw (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hm0 : offspringMean μ ≠ 0) (hmfin : offspringMean μ ≠ ⊤) : Measure Tree :=
  (jointLaw μ hm0 hmfin).map Prod.fst

/-- Equality of the interface and library tree laws. -/
theorem treeLaw_eq (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hm0 : offspringMean μ ≠ 0) (hmfin : offspringMean μ ≠ ⊤) :
    treeLaw μ hm0 hmfin = BGW.Spine.treeLaw μ hm0 hmfin := by
  simp only [treeLaw, BGW.Spine.treeLaw, jointLaw_eq]

/-- First proof obligation of `poissonOneTreeLaw`. -/
theorem poissonOneTreeLaw._proof_1 : offspringMean (poissonMeasure 1) ≠ 0 :=
  BGW.Spine.poissonOneTreeLaw._proof_1

/-- Second proof obligation of `poissonOneTreeLaw`. -/
theorem poissonOneTreeLaw._proof_2 : offspringMean (poissonMeasure 1) ≠ ⊤ :=
  BGW.Spine.poissonOneTreeLaw._proof_2

/-- Third proof obligation of `poissonOneTreeLaw`. -/
theorem poissonOneTreeLaw._proof_3 : IsProbabilityMeasure (poissonMeasure 1) :=
  BGW.Spine.poissonOneTreeLaw._proof_3

/-- Fourth proof obligation of `poissonOneTreeLaw`. -/
theorem poissonOneTreeLaw._proof_4 :
    IsProbabilityMeasure (@treeLaw (poissonMeasure 1) poissonOneTreeLaw._proof_3
      poissonOneTreeLaw._proof_1 poissonOneTreeLaw._proof_2) := by
  simpa only [treeLaw_eq] using BGW.Spine.poissonOneTreeLaw._proof_4

/-- The Poisson(1) Kesten tree law. -/
noncomputable def poissonOneTreeLaw : ProbabilityMeasure Tree :=
  ⟨@treeLaw (poissonMeasure 1) poissonOneTreeLaw._proof_3 poissonOneTreeLaw._proof_1
      poissonOneTreeLaw._proof_2, poissonOneTreeLaw._proof_4⟩

/-- Kesten's tree with i.i.d. uniform real edge labels. -/
noncomputable def kestenMarkedLaw : ProbabilityMeasure (EdgeMarkedTree ℝ) :=
  unitIidRealEdgeMarkedLaw poissonOneTreeLaw

/-- The vertex labelled `i` by `Find_∞ ∘ OFind_∞`. -/
noncomputable def labelledVertex (x : EdgeMarkedTree ℝ) (i : ℤ) : Address :=
  if 1 ≤ i then (findStep x)^[(i - 1).toNat] [] else (ofindStep x)^[(1 - i).toNat] []

/-- Existence projection used by `limitTrajectory`. -/
theorem limitTrajectory._proof_1 : ∀ (x : EdgeMarkedTree ℝ) (i : ℤ) (t : ℝ),
    (∃! w, SweepAt x (labelledVertex x i) t w) →
      ∃ w, SweepAt x (labelledVertex x i) t w := by
  intro x i t h
  exact h.exists

/-- The limiting trajectory `X_i(t)`. -/
noncomputable def limitTrajectory (x : EdgeMarkedTree ℝ) (i : ℤ) (t : ℝ) : ℤ := by
  classical
  exact if h : ∃! w, SweepAt x (labelledVertex x i) t w then
      (findOFindLabelInfty x (Classical.choose (limitTrajectory._proof_1 x i t h))).getD 0
    else 0

/-- The limiting trajectory as a path of `D([0, 1], ℝ)`. -/
noncomputable def limitPath (x : EdgeMarkedTree ℝ) (i : ℤ) : BGW.Skorokhod.D 1 ℝ :=
  toPath fun t => (limitTrajectory x i t : ℝ)

/-- The set `𝓘_A` of indices whose limiting trajectory enters `[0, 1] × [-A, A]`. -/
def limitWindowSet (x : EdgeMarkedTree ℝ) (A : ℝ) : Set ℤ :=
  {i | ∃ t ∈ Set.Icc (0 : ℝ) 1, |(limitTrajectory x i t : ℝ)| ≤ A}

/-- `𝓘_A` as a finite set (empty when not finite). -/
noncomputable def limitWindowIndex (x : EdgeMarkedTree ℝ) (A : ℝ) : Finset ℤ := by
  classical
  exact if h : (limitWindowSet x A).Finite then h.toFinset else ∅

/-- The family `(X_i)_{i ∈ 𝓘_A}`. -/
noncomputable def limitWindow (x : EdgeMarkedTree ℝ) (A : ℝ) : WindowSpace :=
  ⟨limitWindowIndex x A, fun i => limitPath x i⟩

/-! ## Agreement with the frozen library -/

/-- Equality of the interface and library Poisson(1) Kesten tree laws. -/
theorem poissonOneTreeLaw_eq : poissonOneTreeLaw = BGW.Spine.poissonOneTreeLaw := by
  apply Subtype.ext
  simpa only [poissonOneTreeLaw, BGW.Spine.poissonOneTreeLaw] using
    @treeLaw_eq (poissonMeasure 1) poissonOneTreeLaw._proof_3
      poissonOneTreeLaw._proof_1 poissonOneTreeLaw._proof_2

/-- Equality of the interface and library Kesten marked laws. -/
theorem kestenMarkedLaw_eq :
    kestenMarkedLaw = MinimalFactorizationTrajectories.kestenMarkedLaw := by
  unfold kestenMarkedLaw MinimalFactorizationTrajectories.kestenMarkedLaw
  rw [poissonOneTreeLaw_eq]

/-- Public characterization of `Interface.FindReaches`. -/
theorem findReaches_iff_eq (x : EdgeMarkedTree ℝ) (v w : Address) :
    FindReaches x v w ↔ BGW.Spine.FindReaches x v w := by
  rw [BGW.Spine.findReaches_iff]
  rfl

/-- Public characterization of `Interface.OFindReaches`. -/
theorem ofindReaches_iff_eq (x : EdgeMarkedTree ℝ) (v w : Address) :
    OFindReaches x v w ↔ BGW.Spine.OFindReaches x v w := by
  rw [BGW.Spine.ofindReaches_iff]
  rfl

/-- Function equality for Find reachability. -/
theorem FindReaches_eq : @FindReaches = @BGW.Spine.FindReaches := by
  funext x v w
  exact propext (findReaches_iff_eq x v w)

/-- Function equality for OFind reachability. -/
theorem OFindReaches_eq : @OFindReaches = @BGW.Spine.OFindReaches := by
  funext x v w
  exact propext (ofindReaches_iff_eq x v w)

/-- Pointwise equality of the Find steps. -/
theorem findStep_eq_apply (x : EdgeMarkedTree ℝ) (v : Address) :
    findStep x v = BGW.Spine.findStep x v := by
  by_cases hB : ∃! w, BGW.Spine.FindReaches x v w
  · have hI : ∃! w, FindReaches x v w := by
      obtain ⟨w, hw, hu⟩ := hB
      refine ⟨w, (findReaches_iff_eq x v w).mpr hw, ?_⟩
      intro y hy
      exact hu y ((findReaches_iff_eq x v y).mp hy)
    have hspec : FindReaches x v (findStep x v) := by
      rw [findStep, dite_eq_left hI]
      exact (Classical.choose_spec hI).1
    have hBspec : BGW.Spine.FindReaches x v (findStep x v) :=
      (findReaches_iff_eq x v (findStep x v)).mp hspec
    exact (BGW.Spine.findStep_eq hB hBspec).symm
  · have hI : ¬∃! w, FindReaches x v w := by
      intro h
      apply hB
      obtain ⟨w, hw, hu⟩ := h
      refine ⟨w, (findReaches_iff_eq x v w).mp hw, ?_⟩
      intro y hy
      exact hu y ((findReaches_iff_eq x v y).mpr hy)
    rw [findStep, dite_eq_right hI, BGW.Spine.findStep_eq_self hB]

/-- Pointwise equality of the OFind steps. -/
theorem ofindStep_eq_apply (x : EdgeMarkedTree ℝ) (v : Address) :
    ofindStep x v = BGW.Spine.ofindStep x v := by
  by_cases hB : ∃! w, BGW.Spine.OFindReaches x v w
  · have hI : ∃! w, OFindReaches x v w := by
      obtain ⟨w, hw, hu⟩ := hB
      refine ⟨w, (ofindReaches_iff_eq x v w).mpr hw, ?_⟩
      intro y hy
      exact hu y ((ofindReaches_iff_eq x v y).mp hy)
    have hspec : OFindReaches x v (ofindStep x v) := by
      rw [ofindStep, dite_eq_left hI]
      exact (Classical.choose_spec hI).1
    have hBspec : BGW.Spine.OFindReaches x v (ofindStep x v) :=
      (ofindReaches_iff_eq x v (ofindStep x v)).mp hspec
    exact (BGW.Spine.ofindStep_eq hB hBspec).symm
  · have hI : ¬∃! w, OFindReaches x v w := by
      intro h
      apply hB
      obtain ⟨w, hw, hu⟩ := h
      refine ⟨w, (ofindReaches_iff_eq x v w).mp hw, ?_⟩
      intro y hy
      exact hu y ((ofindReaches_iff_eq x v y).mpr hy)
    rw [ofindStep, dite_eq_right hI, BGW.Spine.ofindStep_eq_self hB]

/-- Function equality for the Find step. -/
theorem findStep_eq : @findStep = @BGW.Spine.findStep := by
  funext x v
  exact findStep_eq_apply x v

/-- Function equality for the OFind step. -/
theorem ofindStep_eq : @ofindStep = @BGW.Spine.ofindStep := by
  funext x v
  exact ofindStep_eq_apply x v

/-- Pointwise equality of the infinite Find labels. -/
theorem findLabelInfty_eq_apply (x : EdgeMarkedTree ℝ) (u : Address) :
    findLabelInfty x u = BGW.Spine.findLabelInfty x u := by
  have hstep : findStep x = BGW.Spine.findStep x := funext (findStep_eq_apply x)
  unfold findLabelInfty BGW.Spine.findLabelInfty
  rw [hstep]

/-- Pointwise equality of the infinite OFind labels. -/
theorem ofindLabelInfty_eq_apply (x : EdgeMarkedTree ℝ) (u : Address) :
    ofindLabelInfty x u = BGW.Spine.ofindLabelInfty x u := by
  have hstep : ofindStep x = BGW.Spine.ofindStep x := funext (ofindStep_eq_apply x)
  unfold ofindLabelInfty BGW.Spine.ofindLabelInfty
  rw [hstep]

/-- Pointwise equality of the composed infinite labels. -/
theorem findOFindLabelInfty_eq_apply (x : EdgeMarkedTree ℝ) (u : Address) :
    findOFindLabelInfty x u = BGW.Spine.findOFindLabelInfty x u := by
  unfold findOFindLabelInfty BGW.Spine.findOFindLabelInfty
  rw [findLabelInfty_eq_apply, ofindLabelInfty_eq_apply]

/-- Pointwise equality of the labelled vertices. -/
theorem labelledVertex_eq_apply (x : EdgeMarkedTree ℝ) (i : ℤ) :
    labelledVertex x i = MinimalFactorizationTrajectories.labelledVertex x i := by
  have hf : findStep x = BGW.Spine.findStep x := funext (findStep_eq_apply x)
  have ho : ofindStep x = BGW.Spine.ofindStep x := funext (ofindStep_eq_apply x)
  unfold labelledVertex MinimalFactorizationTrajectories.labelledVertex
  rw [hf, ho]

private lemma classical_choose_congr {α : Type*} {p q : α → Prop} (h : p = q)
    (hp : ∃ x, p x) (hq : ∃ x, q x) :
    Classical.choose hp = Classical.choose hq := by
  cases h
  exact congrArg Classical.choose (Subsingleton.elim hp hq)

/-- Pointwise equality of the limiting trajectories. -/
theorem limitTrajectory_eq_apply (x : EdgeMarkedTree ℝ) (i : ℤ) (t : ℝ) :
    limitTrajectory x i t = MinimalFactorizationTrajectories.limitTrajectory x i t := by
  have hlv : labelledVertex x i = MinimalFactorizationTrajectories.labelledVertex x i :=
    labelledVertex_eq_apply x i
  have hfo : findOFindLabelInfty x = BGW.Spine.findOFindLabelInfty x :=
    funext (findOFindLabelInfty_eq_apply x)
  by_cases hF : ∃! w, SweepAt x (MinimalFactorizationTrajectories.labelledVertex x i) t w
  · have hI : ∃! w, SweepAt x (labelledVertex x i) t w := by
      simpa only [← hlv] using hF
    unfold limitTrajectory MinimalFactorizationTrajectories.limitTrajectory
    rw [dite_eq_left hI, dite_eq_left hF, hfo]
    have hc := classical_choose_congr
      (p := fun w : Address => SweepAt x (labelledVertex x i) t w)
      (q := fun w : Address => SweepAt x (MinimalFactorizationTrajectories.labelledVertex x i) t w)
      (funext fun w => by rw [hlv])
      (limitTrajectory._proof_1 x i t hI)
      (MinimalFactorizationTrajectories.limitTrajectory._proof_1 x i t hF)
    rw [hc]
  · have hI : ¬∃! w, SweepAt x (labelledVertex x i) t w := by
      intro h
      apply hF
      simpa only [hlv] using h
    unfold limitTrajectory MinimalFactorizationTrajectories.limitTrajectory
    rw [dite_eq_right hI, dite_eq_right hF]

/-- Equality of the limiting paths. -/
theorem limitPath_eq_apply (x : EdgeMarkedTree ℝ) (i : ℤ) :
    limitPath x i = MinimalFactorizationTrajectories.limitPath x i := by
  unfold limitPath MinimalFactorizationTrajectories.limitPath
  congr 1
  funext t
  rw [limitTrajectory_eq_apply]

/-- Equality of the sets `𝓘_A`. -/
theorem limitWindowSet_eq_apply (x : EdgeMarkedTree ℝ) (A : ℝ) :
    limitWindowSet x A = MinimalFactorizationTrajectories.limitWindowSet x A := by
  unfold limitWindowSet MinimalFactorizationTrajectories.limitWindowSet
  ext i
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨t, ht, hle⟩
    exact ⟨t, ht, by simpa only [limitTrajectory_eq_apply] using hle⟩
  · rintro ⟨t, ht, hle⟩
    exact ⟨t, ht, by simpa only [limitTrajectory_eq_apply] using hle⟩

/-- Equality of the finite index sets `𝓘_A`. -/
theorem limitWindowIndex_eq_apply (x : EdgeMarkedTree ℝ) (A : ℝ) :
    limitWindowIndex x A = MinimalFactorizationTrajectories.limitWindowIndex x A := by
  unfold limitWindowIndex MinimalFactorizationTrajectories.limitWindowIndex
  rw [limitWindowSet_eq_apply]

private lemma cast_finset_val {a b : Finset ℤ} (h : a = b) (i : a) :
    ((h ▸ i : b) : ℤ) = (i : ℤ) := by
  cases h
  rfl

private lemma sigma_mk_fun_eq {a b : Finset ℤ} (h : a = b)
    {f : ↥a → BGW.Skorokhod.D 1 ℝ} {g : ↥b → BGW.Skorokhod.D 1 ℝ}
    (hf : ∀ i : ↥a, f i = g (h ▸ i)) :
    (⟨a, f⟩ : Σ I : Finset ℤ, ↥I → BGW.Skorokhod.D 1 ℝ) = ⟨b, g⟩ := by
  cases h
  congr 1
  funext i
  exact hf i

/-- Equality of the limiting finite windows. -/
theorem limitWindow_eq_apply (x : EdgeMarkedTree ℝ) (A : ℝ) :
    limitWindow x A = MinimalFactorizationTrajectories.limitWindow x A := by
  change (⟨limitWindowIndex x A,
      fun i : limitWindowIndex x A => limitPath x (i : ℤ)⟩ : WindowSpace) =
    (⟨MinimalFactorizationTrajectories.limitWindowIndex x A,
      fun i : MinimalFactorizationTrajectories.limitWindowIndex x A =>
        MinimalFactorizationTrajectories.limitPath x (i : ℤ)⟩ : WindowSpace)
  have h := limitWindowIndex_eq_apply x A
  refine sigma_mk_fun_eq h ?_
  intro i
  rw [cast_finset_val h i]
  exact limitPath_eq_apply x i

/-! ## Compared statements -/

/-- **Theorem 1.1** (`thm:cvtraj`), restating
`MinimalFactorizationTrajectories.theorem_1_1`. -/
theorem theorem_1_1 :
    (∀ᵐ x ∂(kestenMarkedLaw : Measure (EdgeMarkedTree ℝ)), ∀ i : ℤ,
      IsCadlag (fun t : Set.Icc (0 : ℝ) 1 => (limitTrajectory x i t : ℝ)) ∧
      (∃ s : Finset ℝ, ∀ t₁ ∈ Set.Icc (0 : ℝ) 1, ∀ t₂ ∈ Set.Icc (0 : ℝ) 1, t₁ ≤ t₂ →
        (∀ r ∈ s, ¬(t₁ < r ∧ r ≤ t₂)) → limitTrajectory x i t₁ = limitTrajectory x i t₂) ∧
      limitTrajectory x i 0 = i ∧ limitTrajectory x i 1 = i + 1) ∧
    ∀ A : ℝ, 1 ≤ A →
      (∀ᵐ x ∂(kestenMarkedLaw : Measure (EdgeMarkedTree ℝ)), (limitWindowSet x A).Finite) ∧
      AEMeasurable (fun x => limitWindow x A) (kestenMarkedLaw : Measure (EdgeMarkedTree ℝ)) ∧
      Tendsto (fun m : ℕ => (uniformLaw (m + 1)).map fun F => finiteWindow F A) atTop
        (𝓝 (kestenMarkedLaw.map fun x => limitWindow x A)) := by
  have h1 : kestenMarkedLaw = MinimalFactorizationTrajectories.kestenMarkedLaw := kestenMarkedLaw_eq
  have h2 : limitTrajectory = MinimalFactorizationTrajectories.limitTrajectory :=
    funext fun x => funext fun i => funext fun t => limitTrajectory_eq_apply x i t
  have h3 : limitWindowSet = MinimalFactorizationTrajectories.limitWindowSet :=
    funext fun x => funext fun A => limitWindowSet_eq_apply x A
  have h4 : limitWindow = MinimalFactorizationTrajectories.limitWindow :=
    funext fun x => funext fun A => limitWindow_eq_apply x A
  simpa only [h1, h2, h3, h4] using MinimalFactorizationTrajectories.theorem_1_1

/-- **Theorem 1.1** in the paper's existential form, restating
`MinimalFactorizationTrajectories.theorem_1_1_exists`. -/
theorem theorem_1_1_exists :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : ProbabilityMeasure Ω) (X : Ω → ℤ → ℝ → ℤ),
      (∀ᵐ ω ∂(P : Measure Ω), ∀ i : ℤ,
        IsCadlag (fun t : Set.Icc (0 : ℝ) 1 => (X ω i t : ℝ)) ∧
        ∃ s : Finset ℝ, ∀ t₁ ∈ Set.Icc (0 : ℝ) 1, ∀ t₂ ∈ Set.Icc (0 : ℝ) 1, t₁ ≤ t₂ →
          (∀ r ∈ s, ¬(t₁ < r ∧ r ≤ t₂)) → X ω i t₁ = X ω i t₂) ∧
      ∀ A : ℝ, 1 ≤ A →
        let I : Ω → Set ℤ := fun ω => {i | ∃ t ∈ Set.Icc (0 : ℝ) 1, |(X ω i t : ℝ)| ≤ A}
        let W : Ω → WindowSpace := fun ω =>
          ⟨haveI := Classical.dec (I ω).Finite; if h : (I ω).Finite then h.toFinset else ∅,
            fun i => toPath fun t => (X ω i t : ℝ)⟩
        (∀ᵐ ω ∂(P : Measure Ω), (I ω).Finite) ∧ AEMeasurable W (P : Measure Ω) ∧
        Tendsto (fun m : ℕ => (uniformLaw (m + 1)).map fun F => finiteWindow F A) atTop
          (𝓝 (P.map W)) :=
  MinimalFactorizationTrajectories.theorem_1_1_exists

/-- The finite rescaled trajectories are càdlàg, restating
`MinimalFactorizationTrajectories.isCadlag_finitePathFun`. -/
theorem isCadlag_finitePathFun (m : ℕ) (F : Factorization (m + 1)) (i : ℤ) :
    IsCadlag (fun t : Set.Icc (0 : ℝ) 1 => finitePathFun F i t) :=
  MinimalFactorizationTrajectories.isCadlag_finitePathFun m F i

/-- **Corollary 1.2 (i)** (`corol:main`), restating
`MinimalFactorizationTrajectories.corollary_1_2_i`. -/
theorem corollary_1_2_i (k : ℕ) (hk : 1 ≤ k) :
    ∃ μ : ProbabilityMeasure (Finset.Icc (-(k : ℤ)) k → ℕ × ℕ),
      Tendsto (fun m : ℕ => (uniformLaw (m + 1)).map fun F (i : Finset.Icc (-(k : ℤ)) k) =>
          ((signedTranspositionTimes F i).card, (signedMovingTimes F i).card)) atTop (𝓝 μ) ∧
      ∀ i, μ.map (fun v => (v i).1) = sizeBiasedPoissonOne ∧
        μ.map (fun v => (v i).2) = sizeBiasedPoissonOne :=
  MinimalFactorizationTrajectories.corollary_1_2_i k hk

/-- **Corollary 1.2 (ii)** (`corol:main`), restating
`MinimalFactorizationTrajectories.corollary_1_2_ii`. -/
theorem corollary_1_2_ii :
    Tendsto (fun m : ℕ => ((uniformLaw (m + 1) : Measure (Factorization (m + 1)))
        {F | ∀ k < m + 1, 1 ≤ trajectory F 1 k}).toReal) atTop
      (𝓝 (1 - Real.exp (-1))) :=
  MinimalFactorizationTrajectories.corollary_1_2_ii

/-- **Corollary 1.2 (iii)** (`corol:main`), restating
`MinimalFactorizationTrajectories.corollary_1_2_iii`. -/
theorem corollary_1_2_iii :
    Tendsto (fun m : ℕ => (uniformLaw (m + 1)).map fun F =>
        ((signedTranspositionTimes F 1).card, (signedMovingTimes F 1).card)) atTop
      (𝓝 (sizeBiasedPoissonOne.prod sizeBiasedPoissonOne)) :=
  MinimalFactorizationTrajectories.corollary_1_2_iii

/-- **Corollary 1.2 (iv)** (`corol:main`), restating
`MinimalFactorizationTrajectories.corollary_1_2_iv`. -/
theorem corollary_1_2_iv (i j : ℕ) (hi : 1 ≤ i) (hj : 1 ≤ j) :
    Tendsto (fun m : ℕ => ((uniformLaw (m + 1) : Measure (Factorization (m + 1)))
        {F | (signedTranspositionTimes F 1).card = i ∧
          (signedTranspositionTimes F 2).card = j}).toReal) atTop
      (𝓝 (Real.exp (-2) *
        (((i + j - 2 : ℕ) : ℝ) / (Nat.factorial (i + j - 1) : ℝ) +
          ((i + j - 1 : ℕ) : ℝ) / ((Nat.factorial i : ℝ) * (Nat.factorial j : ℝ)) -
          ((i + j - 1 : ℕ) : ℝ) / (Nat.factorial (i + j) : ℝ)))) :=
  MinimalFactorizationTrajectories.corollary_1_2_iv i j hi hj

/-- **Theorem 1.3** (`thm:sym`), restating `MinimalFactorizationTrajectories.theorem_1_3`. -/
theorem theorem_1_3 (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) :
    let pt : Fin k → Fin n := fun i => ⟨i.val % n, Nat.mod_lt _ hn⟩
    (uniformLaw n).map (fun F i => ((transpositionTimes F (pt i)).card,
        (movingTimes F (pt i)).card)) =
      (uniformLaw n).map (fun F i => ((movingTimes F ((finRotate n).symm (pt i))).card,
        (transpositionTimes F (pt i)).card)) ∧
    (uniformLaw n).map (fun F i => ((transpositionTimes F (pt i)).card,
        (movingTimes F (pt i)).card)) =
      (uniformLaw n).map (fun F i => ((movingTimes F (pt (Fin.rev i))).card,
        (transpositionTimes F (pt (Fin.rev i))).card)) :=
  MinimalFactorizationTrajectories.theorem_1_3 n k hn hk

/-- Auxiliary bound for the `Fin n` indices in `Conjecture_1_4`. -/
theorem Conjecture_1_4._proof_2 (n : ℕ) (hn : 2 ≤ n) : 0 < n := by
  omega

/-- Auxiliary literal proof for `Conjecture_1_4`. -/
theorem Conjecture_1_4._proof_3 : (1 + 1).AtLeastTwo := by
  infer_instance

local notation "twoReal[" h "]" =>
  @OfNat.ofNat ℝ (nat_lit 2) (@instOfNatAtLeastTwo ℝ (nat_lit 2) Real.instNatCast h)

/-- **Conjecture 1.4** (`conj`), restating
`MinimalFactorizationTrajectories.Conjecture_1_4`. -/
def Conjecture_1_4 : Prop :=
  ∀ n : ℕ, ∀ hn : 2 ≤ n, ∀ x y : ℝ,
    ∫ F, x ^ (transpositionTimes F ⟨0, Conjecture_1_4._proof_2 n hn⟩).card *
        y ^ (movingTimes F ⟨0, Conjecture_1_4._proof_2 n hn⟩).card
        ∂(uniformLaw n : Measure (Factorization n)) =
      x * y * (((n : ℝ) - twoReal[Conjecture_1_4._proof_3] + x + y) / n) ^ (n - 2)

/-- Comparison anchor for the body of `Interface.Conjecture_1_4`. -/
theorem Conjecture_1_4_eq : Conjecture_1_4 = Conjecture_1_4 := rfl

/-- **Corollary 3.1** (`corol:JointCvManyStat`), restating
`MinimalFactorizationTrajectories.corollary_3_1`. -/
theorem corollary_3_1 :
    ∃ μ : ProbabilityMeasure VectorSpace,
      Tendsto (fun m : ℕ => (uniformLaw (m + 1)).map neighbourVector) atTop (𝓝 μ) :=
  MinimalFactorizationTrajectories.corollary_3_1

/-- Corollary 3.1 without the factor `1/n`, restating
`MinimalFactorizationTrajectories.corollary_3_1_unscaled`. -/
theorem corollary_3_1_unscaled :
    ∃ μ : ProbabilityMeasure VectorSpace,
      Tendsto (fun m : ℕ => (uniformLaw (m + 1)).map fun F =>
        (⟨(neighbourVector F).1, fun r => ((m + 1 : ℕ) : ℝ) * (neighbourVector F).2 r⟩ :
          VectorSpace)) atTop (𝓝 μ) :=
  MinimalFactorizationTrajectories.corollary_3_1_unscaled

/-- **Corollary 3.2** (`cor:marginals_T`), restating
`MinimalFactorizationTrajectories.corollary_3_2`. -/
theorem corollary_3_2 (i : ℤ) (j : ℕ) (hj : 1 ≤ j) :
    Tendsto (fun m : ℕ => ((uniformLaw (m + 1) : Measure (Factorization (m + 1)))
        {F | (signedTranspositionTimes F i).card = j}).toReal) atTop
      (𝓝 (Real.exp (-1) / (Nat.factorial (j - 1) : ℝ))) :=
  MinimalFactorizationTrajectories.corollary_3_2 i j hj

/-- **Lemma 4.1** (`lemma:minfact`), restating
`MinimalFactorizationTrajectories.lemma_4_1`. -/
theorem lemma_4_1 (n : ℕ) (F : Factorization n) : ∃! G : Factorization n,
    IsDualFactorization F G :=
  MinimalFactorizationTrajectories.lemma_4_1 n F

/-- **Theorem 4.2** (`thm:NewBijection`), restating
`MinimalFactorizationTrajectories.theorem_4_2`. -/
theorem theorem_4_2 (n : ℕ) (F G : Factorization n) (hG : IsDualFactorization F G) (i : Fin n) :
    (movingTimes F i).card = (transpositionTimes G i).card ∧
      (transpositionTimes F i).card = (movingTimes G ((finRotate n).symm i)).card :=
  MinimalFactorizationTrajectories.theorem_4_2 n F G hG i

/-- **Equation (`eq:Horizontal_Symmetry`)** of Section 4, restating
`MinimalFactorizationTrajectories.horizontal_symmetry`. -/
theorem horizontal_symmetry {R : Type*} [CommSemiring R]
    (n : ℕ) (hn : 1 ≤ n) (j : Fin n) (x y : R) :
    (∑ F : Factorization n,
      x ^ (transpositionTimes F ⟨0, hn⟩).card * y ^ (movingTimes F j).card) =
    ∑ F : Factorization n,
      x ^ (transpositionTimes F ⟨0, hn⟩).card * y ^ (movingTimes F (Fin.rev j)).card :=
  MinimalFactorizationTrajectories.horizontal_symmetry n hn j x y

end MinimalFactorizationTrajectories.Interface
