/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import BrickworkDesign.Error.OpenChainError
import BrickworkDesign.Parity.OpenCoordinates
import BrickworkDesign.Parity.OpenConvergence

/-!
# The 2-design bound for the open chain

For `q ≥ 2`, `m > 0` and `n = 2m` qudits, `2L+1` layers of independent two-site Haar gates give
relative 2-design error at most `(1 + c r^L)^m - 1`, where
`r = 2q/(q^2+1)` and `c = (q+1)^2/(q-1)^2`. The χ² estimate follows from
cumulative-parity coordinates in both parity sectors.

This module applies the random-graph convergence theorem from `Parity.OpenConvergence`.
`Paper.OpenChain` expresses the resulting bound on the optimal relative error.
-/

noncomputable section
open MeasureTheory
open SchurWeyl.Circuits
namespace SchurWeyl.BrickworkDesign

/-- The open-chain estimate on `χ²(Λ̃ e_a ‖ π)` for both input parities, with
exponent `m = n/2`. Here `Λ̃` is the transition matrix of the trace dual of the
first `L+1` layers. -/
theorem openBrickworkMoment_dual_chiSquared_le {q m : ℕ} (hq : 2 ≤ q) (hm : 0 < m) (L : ℕ)
    (a : Fin (2 * m) → Bool) :
    let Φ := fun block : Fin 2 ↪ Fin (2 * m) =>
      momentOp 2 ((haarProb (q ^ 2)).map (localGate q block))
    let circuit := fun depth : ℕ =>
      (List.ofFn fun t : Fin depth =>
        (List.ofFn fun g => Φ (openLayer m t g)).prod).prod
    chiSquared
      (fun x => (transitionMatrix q (circuit (L + 1)).dual x a).re)
      (fun x => (transitionMatrix q (momentOp 2 (haarProb (q ^ (2 * m)))) x a).re) ≤
        (1 + ((q : ℝ) + 1) ^ 2 / ((q : ℝ) - 1) ^ 2 *
          (2 * (q : ℝ) / ((q : ℝ) ^ 2 + 1)) ^ L) ^ m - 1 := by
  intro Φ circuit
  obtain ⟨p, x, rfl⟩ := exists_bitstringOfCumulativeParities hm a
  have hq' : (1 : ℝ) < q := by exact_mod_cast hq
  rw [chiSquared_openLayers_eq_cumulativeParities hq hm L p x, ← div_pow]
  exact openCumulativeParityLayers_chiSquared_le hq' m p L.bodd L x

/-- The manuscript's main-text theorem for the open chain: `2L+1` layers give relative
error at most `(1 + c r^L)^(n/2) - 1` with `n = 2m`. The appendix states the weaker
exponent `n`. -/
theorem openBrickworkMoment_cp_bound {q m : ℕ} (hq : 2 ≤ q) (hm : 0 < m) (L : ℕ) :
    let Φ := fun block : Fin 2 ↪ Fin (2 * m) =>
      momentOp 2 ((haarProb (q ^ 2)).map (localGate q block))
    let circuit := fun depth : ℕ =>
      (List.ofFn fun t : Fin depth =>
        (List.ofFn fun g => Φ (openLayer m t g)).prod).prod
    let ε := (1 + ((q : ℝ) + 1) ^ 2 / ((q : ℝ) - 1) ^ 2 *
      (2 * (q : ℝ) / ((q : ℝ) ^ 2 + 1)) ^ L) ^ m - 1
    let C := circuit (2 * L + 1)
    let H := momentOp 2 (haarProb (q ^ (2 * m)))
    MatrixMap.IsCompletelyPositive (C - ((1 - ε : ℝ) : ℂ) • H) ∧
      MatrixMap.IsCompletelyPositive (((1 + ε : ℝ) : ℂ) • H - C) := by
  intro Φ circuit
  exact
    openBrickworkMoment_cp_of_chiSquared hq hm L (openBrickworkMoment_dual_chiSquared_le hq hm L)

end SchurWeyl.BrickworkDesign
