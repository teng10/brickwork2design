/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import BrickworkDesign.Error.SectorCP

/-!
# From physical half-word mixing to the periodic design bound

The remaining probabilistic input is a uniform χ² estimate for the actual
physical half-word, in both parity sectors. Given that input with exponent
`m = n / 2`, this module proves the relative CP bound for the periodic chain with
the same exponent and literal matching depth `2 * L + 1`. The manuscript states this
exponent for the open chain and the weaker exponent `n` in its appendix.

This is a conditional assembly theorem for the periodic chain. It does not
identify the periodic spin process with the physical circuit, or supply the
missing mixing estimate. `OpenDesignBound` proves the estimate, and the
unconditional bound, for the open chain.
-/

noncomputable section
open MeasureTheory
open SchurWeyl.Circuits
namespace SchurWeyl.BrickworkDesign

/-- The physical half-word χ² estimate implies the relative CP bound for the periodic chain.
The half-word is chronological: `(circuit (L + 1)).dual` is the trace dual
of the Heisenberg moment of the last `L + 1` layers, whose sector
columns evolve an input sector forward in physical time.
The rate and constant are exactly `r = 2*q/(q^2+1)` and
`c = (q+1)^2/(q-1)^2`. The sole remaining application premise is the displayed
mixing estimate. All depths count individual matching layers. -/
theorem brickworkMoment_cp_bound_of_halfWord_mixing {q m : ℕ}
    (hq : 2 ≤ q) (hm : 0 < m) (L : ℕ) :
    let Φ := fun block : Fin 2 ↪ Fin (2 * m) =>
      momentOp 2 ((haarProb (q ^ 2)).map (localGate q block))
    let circuit := fun depth : ℕ =>
      (List.ofFn fun t : Fin depth => (List.ofFn fun g : Fin m =>
        Φ ((Function.Embedding.sectR g (Fin 2)).trans
          (ringPairs m t).toEmbedding)).prod).prod
    ∀ (_hχ : ∀ a : Fin (2 * m) → Bool,
      chiSquared
        (fun x => (twoCopySectorKernel q (circuit (L + 1)).dual x a).re)
        (fun x => (twoCopySectorKernel q (momentOp 2 (haarProb (q ^ (2 * m)))) x a).re) ≤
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
