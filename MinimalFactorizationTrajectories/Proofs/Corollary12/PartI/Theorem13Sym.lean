/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import MinimalFactorizationTrajectories.Proofs.Corollary12.PartI.SignedArith
public import MinimalFactorizationTrajectories.Trajectories

/-!
# Symmetry of signed moving counts

The first part of Theorem 1.3 identifies the law of the signed moving count at `i` with the law
of the signed transposition count at `i + 1`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open MinimalFactorizationTrajectories

namespace MinimalFactorizationTrajectories.Proofs.Corollary12.PartI

noncomputable section

variable {n : ℕ}

lemma uniformLaw_signedMovingTimes_card_eq_next [NeZero n]
    (theorem_1_3 :
      ∀ (n k : ℕ) (hn : 1 ≤ n) (_hk : 1 ≤ k),
        let pt : Fin k → Fin n := fun i => ⟨i.val % n, Nat.mod_lt _ hn⟩
        (uniformLaw n).map (fun F i => ((transpositionTimes F (pt i)).card,
            (movingTimes F (pt i)).card)) =
          (uniformLaw n).map (fun F i => ((movingTimes F ((finRotate n).symm (pt i))).card,
            (transpositionTimes F (pt i)).card)) ∧
        (uniformLaw n).map (fun F i => ((transpositionTimes F (pt i)).card,
            (movingTimes F (pt i)).card)) =
          (uniformLaw n).map (fun F i => ((movingTimes F (pt (Fin.rev i))).card,
            (transpositionTimes F (pt (Fin.rev i))).card)))
    (hn : 2 ≤ n) (i : ℤ) :
    (uniformLaw n).map (fun F => (signedMovingTimes F i).card) =
      (uniformLaw n).map (fun F => (signedTranspositionTimes F (i + 1)).card) := by
  classical
  let pt : Fin n → Fin n := fun j => ⟨j.val % n, Nat.mod_lt _ (by omega)⟩
  have hpt : ∀ j, pt j = j := fun j => Fin.ext (by simp [pt, Nat.mod_eq_of_lt j.isLt])
  have h13 := (theorem_1_3 n n (by omega) (by omega)).1
  let g1 : Factorization n → Fin n → ℕ × ℕ :=
    fun F j => ((transpositionTimes F (pt j)).card, (movingTimes F (pt j)).card)
  let g2 : Factorization n → Fin n → ℕ × ℕ :=
    fun F j => ((movingTimes F ((finRotate n).symm (pt j))).card,
      (transpositionTimes F (pt j)).card)
  have hvec : (uniformLaw n).map g1 = (uniformLaw n).map g2 := by
    simpa [g1, g2] using h13
  let a := signedPoint n i
  let r := finRotate n a
  let eval : (Fin n → ℕ × ℕ) → ℕ := fun v => (v r).1
  have heval : Measurable eval := measurable_of_countable eval
  have hcomp := congrArg (fun μ : ProbabilityMeasure (Fin n → ℕ × ℕ) => μ.map eval) hvec
  have hL : ((uniformLaw n).map g1).map eval =
      (uniformLaw n).map (fun F => (signedTranspositionTimes F (i + 1)).card) := by
    apply ProbabilityMeasure.toMeasure_injective
    simp only [ProbabilityMeasure.toMeasure_map]
    rw [Measure.map_map heval (measurable_from_top (f := g1))]
    congr 1
    funext F
    simp only [Function.comp_apply, eval, g1, r, a]
    have hr : finRotate n (signedPoint n i) = signedPoint n (i + 1) :=
      (signedPoint_add_one i).symm
    rw [hr, hpt]
    rfl
  have hR : ((uniformLaw n).map g2).map eval =
      (uniformLaw n).map (fun F => (signedMovingTimes F i).card) := by
    apply ProbabilityMeasure.toMeasure_injective
    simp only [ProbabilityMeasure.toMeasure_map]
    rw [Measure.map_map heval (measurable_from_top (f := g2))]
    congr 1
    funext F
    simp only [Function.comp_apply, eval, g2, r, a]
    have hsymm : (finRotate n).symm (finRotate n (signedPoint n i)) = signedPoint n i := by simp
    rw [hpt, hsymm]
    rfl
  rw [hL, hR] at hcomp
  exact hcomp.symm

end

end MinimalFactorizationTrajectories.Proofs.Corollary12.PartI

