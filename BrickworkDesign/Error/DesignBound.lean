/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import BrickworkDesign.Error.CompletePositivity

/-!
# A conditional design bound for the periodic chain

A uniform bound on `χ²(Λ̃ e_a ‖ π)` in both parity sectors gives the relative
CP bound at depth `2*L+1` with exponent `m = n/2`. Here `Λ̃` is the transition
matrix of `(circuit (L+1)).dual`, the trace dual of the first `L+1` layers.
This is a conditional periodic-chain theorem: it does not prove the required
periodic mixing estimate. `OpenDesignBound` supplies an unconditional open-chain
bound. The manuscript's periodic appendix uses the weaker exponent `n`.
-/

noncomputable section
open MeasureTheory
open SchurWeyl.Circuits
namespace SchurWeyl.BrickworkDesign

/-- A uniform estimate on `χ²(Λ̃ e_a ‖ π)` implies the periodic relative CP bound.
Here `Λ̃` is the transition matrix of `(circuit (L+1)).dual`, the trace dual of
the first `L+1` layers. The rate and constant are `r = 2*q/(q^2+1)` and
`c = (q+1)^2/(q-1)^2`; the displayed χ² estimate remains a hypothesis. -/
theorem brickworkMoment_cp_bound_of_chiSquared_le {q m : ℕ}
    (hq : 2 ≤ q) (hm : 0 < m) (L : ℕ) :
    let Φ := fun block : Fin 2 ↪ Fin (2 * m) =>
      momentOp 2 ((haarProb (q ^ 2)).map (localGate q block))
    let circuit := fun depth : ℕ =>
      (List.ofFn fun t : Fin depth => (List.ofFn fun g : Fin m =>
        Φ ((Function.Embedding.sectR g (Fin 2)).trans
          (ringPairs m t).toEmbedding)).prod).prod
    ∀ (_hχ : ∀ a : Fin (2 * m) → Bool,
      chiSquared
        (fun x => (transitionMatrix q (circuit (L + 1)).dual x a).re)
        (fun x => (transitionMatrix q (momentOp 2 (haarProb (q ^ (2 * m)))) x a).re) ≤
          (1 + ((q : ℝ) + 1) ^ 2 / ((q : ℝ) - 1) ^ 2 *
            (2 * (q : ℝ) / ((q : ℝ) ^ 2 + 1)) ^ L) ^ m - 1),
    let ε := (1 + ((q : ℝ) + 1) ^ 2 / ((q : ℝ) - 1) ^ 2 *
      (2 * (q : ℝ) / ((q : ℝ) ^ 2 + 1)) ^ L) ^ m - 1
    let C := circuit (2 * L + 1)
    let H := momentOp 2 (haarProb (q ^ (2 * m)))
    MatrixMap.IsCompletelyPositive (C - ((1 - ε : ℝ) : ℂ) • H) ∧
      MatrixMap.IsCompletelyPositive (((1 + ε : ℝ) : ℂ) • H - C) := by
  intro Φ circuit hχ
  exact
    brickworkMoment_cp_of_chiSquared hq hm L hχ

end SchurWeyl.BrickworkDesign
