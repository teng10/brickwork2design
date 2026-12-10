/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import BrickworkDesign.Error.OpenChainError
import BrickworkDesign.Parity.OpenCoordinates
import BrickworkDesign.Parity.OpenConvergence

/-!
# The open-chain relative-design bound

This final assembly follows the conceptual reductions of `main.tex`:

* optimal CP error is the largest χ² divergence of `Λ̃ e_a` from the Haar law;
* cumulative parities identify that divergence with the Markov chain in the `y` basis;
* the random graph and its ancestors give the uniform convergence bound.

The reusable probability arguments are in `Probability.RandomGraph`, and their
application to cumulative parities is in `Parity.OpenConvergence`.
-/

noncomputable section
open MeasureTheory
open SchurWeyl.Circuits
namespace SchurWeyl.BrickworkDesign

/-- The main theorem of main.tex for the open chain, proved along the manuscript's route:
`2L+1` layers of two-site Haar gates on `n = 2m` qudits have optimal relative error at most
`(1 + c r^L)^(n/2) - 1`, with `r = 2q/(q^2+1)` and `c = (q+1)^2/(q-1)^2`. -/
theorem openBrickworkMoment_optimal_error_le {q m : ℕ} (hq : 2 ≤ q) (hm : 0 < m) (L : ℕ) :
    let Φ := fun block : Fin 2 ↪ Fin (2 * m) =>
      momentOp 2 ((haarProb (q ^ 2)).map (localGate q block))
    let circuit := fun depth : ℕ =>
      (List.ofFn fun t : Fin depth =>
        (List.ofFn fun g => Φ (openLayer m t g)).prod).prod
    let C := circuit (2 * L + 1)
    let H := momentOp 2 (haarProb (q ^ (2 * m)))
    sInf {ε : ℝ |
      MatrixMap.IsCompletelyPositive (C - ((1 - ε : ℝ) : ℂ) • H) ∧
      MatrixMap.IsCompletelyPositive (((1 + ε : ℝ) : ℂ) • H - C)} ≤
      (1 + ((q : ℝ) + 1) ^ 2 / ((q : ℝ) - 1) ^ 2 *
        (2 * (q : ℝ) / ((q : ℝ) ^ 2 + 1)) ^ L) ^ m - 1 := by
  intro Φ circuit C H
  have hq' : (1 : ℝ) < q := by exact_mod_cast hq
  -- The optimal CP error is the largest χ² divergence of Λ̃ e_a.
  refine (openBrickworkMoment_optimal_error_eq_diagonal hq hm L).2.1.trans_le
    (csSup_le (Set.range_nonempty _) ?_)
  rintro _ ⟨a, rfl⟩
  beta_reduce
  -- Change to the cumulative parities y and apply the graph bound.
  obtain ⟨p, x, rfl⟩ := exists_bitstringOfCumulativeParities hm a
  rw [chiSquared_openLayers_eq_cumulativeParities hq hm L p x, ← div_pow]
  exact openCumulativeParityLayers_chiSquared_le hq' m p L.bodd L x

end SchurWeyl.BrickworkDesign
