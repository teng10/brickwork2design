/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The local spin update

The noisy copy rule is exactly the heat-bath update for the product of the two
incident edge weights, `q + 1` for agreeing spins and `q - 1` otherwise. This
includes coincident neighbors; no independence of their values is assumed.
-/

open scoped BigOperators

namespace SchurWeyl.BrickworkDesign

/-- Refresh a fair bit with probability `1 - ρ`, or copy either effective neighbor
with probability `ρ / 2` each. -/
noncomputable def copyRefresh (ρ : ℝ) (left right b : Bool) : ℝ :=
  (1 - ρ) / 2 + (if b = left then ρ / 2 else 0) +
    (if b = right then ρ / 2 else 0)

/-- Every choice of neighbor values gives total update weight one. -/
theorem sum_copyRefresh (ρ : ℝ) (left right : Bool) :
    ∑ b, copyRefresh ρ left right b = 1 := by
  cases left <;> cases right <;> simp [copyRefresh] <;> ring

/-- The noisy-copy weights are nonnegative for a retention probability in `[0,1]`. -/
theorem copyRefresh_nonneg {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (left right b : Bool) : 0 ≤ copyRefresh ρ left right b := by
  unfold copyRefresh
  exact add_nonneg
    (add_nonneg (div_nonneg (sub_nonneg.mpr hρ1) (by norm_num))
      (by split_ifs <;> positivity)) (by split_ifs <;> positivity)

/-- Positive edge weights for the regime relevant to the application. -/
theorem edge_weight_pos {q : ℝ} (hq : 1 < q) (b : Bool) :
    0 < (if b then q - 1 else q + 1) := by
  cases b <;> simp <;> linarith

/-- The copy/refresh update equals the two-edge conditional Gibbs distribution. -/
theorem copyRefresh_eq_spinConditional {q : ℝ} (hq : 1 < q)
    (left right b : Bool) :
    copyRefresh (2 * q / (q ^ 2 + 1)) left right b =
      ((if left ^^ b then q - 1 else q + 1) * (if b ^^ right then q - 1 else q + 1)) /
        (∑ a : Bool,
          (if left ^^ a then q - 1 else q + 1) * (if a ^^ right then q - 1 else q + 1)) := by
  have hq2 : q ^ 2 + 1 ≠ 0 := ne_of_gt (by positivity)
  have hm : q - 1 ≠ 0 := ne_of_gt (sub_pos.mpr hq)
  have hp : q + 1 ≠ 0 := ne_of_gt (by linarith)
  cases left <;> cases right <;> cases b <;>
    simp [copyRefresh] <;> field_simp <;> ring

/-- The local update satisfies detailed balance for the incident edge weight. -/
theorem copyRefresh_detailedBalance {q : ℝ} (hq : 1 < q)
    (left right b b' : Bool) :
    ((if left ^^ b then q - 1 else q + 1) * (if b ^^ right then q - 1 else q + 1)) *
        copyRefresh (2 * q / (q ^ 2 + 1)) left right b' =
      ((if left ^^ b' then q - 1 else q + 1) * (if b' ^^ right then q - 1 else q + 1)) *
        copyRefresh (2 * q / (q ^ 2 + 1)) left right b := by
  rw [copyRefresh_eq_spinConditional hq, copyRefresh_eq_spinConditional hq]
  ring

/-- Summing out the old spin preserves the unnormalized incident-edge law. -/
theorem sum_spinWeight_mul_copyRefresh {q : ℝ} (hq : 1 < q)
    (left right b' : Bool) :
    (∑ b : Bool, ((if left ^^ b then q - 1 else q + 1) * (if b ^^ right then q - 1 else q + 1)) *
      copyRefresh (2 * q / (q ^ 2 + 1)) left right b') =
      (if left ^^ b' then q - 1 else q + 1) * (if b' ^^ right then q - 1 else q + 1) := by
  simp_rw [copyRefresh_detailedBalance hq left right _ b', ← Finset.mul_sum,
    sum_copyRefresh, mul_one]

end SchurWeyl.BrickworkDesign
