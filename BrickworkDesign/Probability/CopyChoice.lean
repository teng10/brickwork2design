/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring

/-!
# Weights of the random graph choices

At each updated coordinate, the graph records whether to copy the left neighbor,
copy the right neighbor, or generate a fresh bit. These are the graph probabilities
used in the open-chain proof in cumulative parities.
They form a probability distribution when `0 ≤ ρ ≤ 1`; the normalization identities
hold for every real `ρ`.
-/

namespace SchurWeyl.BrickworkDesign

open scoped BigOperators

/-- Weights for the graph choices: `none` requests a fresh bit and `some false/true`
selects the left/right neighbor. For `0 ≤ ρ ≤ 1` their probabilities are
`1 - ρ`, `ρ / 2`, and `ρ / 2`. -/
noncomputable def copyChoiceWeight (ρ : ℝ) : Option Bool → ℝ
  | none => 1 - ρ
  | some _ => ρ / 2

/-- The three graph choices have total weight one for every real parameter. -/
theorem sum_copyChoiceWeight (ρ : ℝ) : ∑ c, copyChoiceWeight ρ c = 1 := by
  simp [copyChoiceWeight]
  ring

/-- Copy choices have nonnegative weights for `ρ ∈ [0,1]`. -/
theorem copyChoiceWeight_nonneg {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (c : Option Bool) : 0 ≤ copyChoiceWeight ρ c := by
  cases c <;> simp only [copyChoiceWeight]
  · exact sub_nonneg.mpr hρ1
  · exact div_nonneg hρ (by norm_num)

/-- The two neighbor-copy choices have total weight `ρ`. This counts a copy of a
fixed boundary value as well as a copy of a free coordinate. -/
theorem sum_copyChoiceWeight_copy (ρ : ℝ) :
    (∑ c, copyChoiceWeight ρ c * (if c.isSome then 1 else 0)) = ρ := by
  simp [copyChoiceWeight]
  ring

end SchurWeyl.BrickworkDesign
