import BrickworkDesign.Error.WeightedReversal
import Mathlib.LinearAlgebra.Matrix.Stochastic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! A nonuniform stationary law and a nonreversible kernel check the orientation of the
weighted reverse and exercise the public entrywise bound. -/

open scoped BigOperators Matrix
open SchurWeyl.BrickworkDesign

namespace BrickworkDesignTest.WeightedReversal

/-- The weighted reverse differs from the forward kernel and from the ordinary transpose.
The off-diagonal relative error is negative, so an absolute bound is essential. -/
theorem nonreversible_nonuniform :
    let π : Fin 3 → ℝ := ![1 / 2, 1 / 3, 1 / 6]
    let K : Matrix (Fin 3) (Fin 3) ℝ := !![2 / 3, 0, 1; 1 / 3, 1 / 2, 0; 0, 1 / 2, 0]
    let R : Matrix (Fin 3) (Fin 3) ℝ := !![2 / 3, 1 / 2, 0; 0, 1 / 2, 1; 1 / 3, 0, 0]
    K ∈ Matrix.colStochastic ℝ (Fin 3) ∧
      (∀ a, ∑ b, K a b * π b = π a) ∧ K ≠ R ∧ R ≠ K.transpose ∧
      (R * K) 0 1 / π 0 - 1 = -1 / 2 ∧
      (∀ a b, |(R * K) a b / π a - 1| ≤ 5 / 4) := by
  dsimp only
  let π : Fin 3 → ℝ := ![1 / 2, 1 / 3, 1 / 6]
  let K : Matrix (Fin 3) (Fin 3) ℝ := !![2 / 3, 0, 1; 1 / 3, 1 / 2, 0; 0, 1 / 2, 0]
  let R : Matrix (Fin 3) (Fin 3) ℝ := !![2 / 3, 1 / 2, 0; 0, 1 / 2, 1; 1 / 3, 0, 0]
  change K ∈ Matrix.colStochastic ℝ (Fin 3) ∧ _
  have hKsum (a : Fin 3) : ∑ x, K x a = 1 := by
    fin_cases a <;> norm_num [K, Fin.sum_univ_succ]
  refine ⟨Matrix.mem_colStochastic_iff_sum.mpr ⟨?_, hKsum⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b
    fin_cases a <;> fin_cases b <;> norm_num [K]
  · intro a
    fin_cases a <;> norm_num [K, π, Fin.sum_univ_succ]
  · intro h
    have := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M 0 1) h
    norm_num [K, R] at this
  · intro h
    have := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M 0 1) h
    norm_num [K, R, Matrix.transpose_apply] at this
  · norm_num [K, R, π, Matrix.mul_apply, Fin.sum_univ_succ]
  · intro a b
    refine abs_weighted_reverse_mul_div_sub_one_le K R π ?_ ?_ hKsum ?_ ?_ a b
    · intro i
      fin_cases i <;> norm_num [π]
    · norm_num [π, Fin.sum_univ_succ]
    · intro a b
      fin_cases a <;> fin_cases b <;> norm_num [K, R, π]
    · intro a
      fin_cases a <;> norm_num [chiSquared, K, π, Fin.sum_univ_succ]

/-- A separate invariant block may act nontrivially where the chosen reference
vanishes. Neither global weighted reversal nor positivity of every reference entry
is required by the supported factorization estimates. -/
theorem nonreversible_supported :
    let π : Fin 4 → ℝ := ![1 / 2, 1 / 3, 1 / 6, 0]
    let K : Matrix (Fin 4) (Fin 4) ℝ :=
      !![2 / 3, 0, 1, 0; 1 / 3, 1 / 2, 0, 0; 0, 1 / 2, 0, 0; 0, 0, 0, 1]
    let R : Matrix (Fin 4) (Fin 4) ℝ :=
      !![2 / 3, 1 / 2, 0, 0; 0, 1 / 2, 1, 0; 1 / 3, 0, 0, 0; 0, 0, 0, 1]
    R 3 3 ≠ π 3 / π 3 * K 3 3 ∧
      (R * K) 0 0 / π 0 - 1 = chiSquared (fun x => K x 0) π ∧
      (∀ a b, π a ≠ 0 → π b ≠ 0 → |(R * K) a b / π a - 1| ≤ 5 / 4) := by
  dsimp only
  let π : Fin 4 → ℝ := ![1 / 2, 1 / 3, 1 / 6, 0]
  let K : Matrix (Fin 4) (Fin 4) ℝ :=
    !![2 / 3, 0, 1, 0; 1 / 3, 1 / 2, 0, 0; 0, 1 / 2, 0, 0; 0, 0, 0, 1]
  let R : Matrix (Fin 4) (Fin 4) ℝ :=
    !![2 / 3, 1 / 2, 0, 0; 0, 1 / 2, 1, 0; 1 / 3, 0, 0, 0; 0, 0, 0, 1]
  change R 3 3 ≠ π 3 / π 3 * K 3 3 ∧ _
  have hs (x a : Fin 4) (ha : π a ≠ 0) (hx : π x = 0) : K x a = 0 := by
    fin_cases x <;> fin_cases a <;> norm_num [K, π] at *
  have hr (a b : Fin 4) (ha : π a ≠ 0) (hb : π b ≠ 0) :
      R a b = π a / π b * K b a := by
    fin_cases a <;> fin_cases b <;> norm_num [R, K, π] at *
  refine ⟨by norm_num [R, K, π, Matrix.cons_val_two, Matrix.cons_val_three], ?_, ?_⟩
  · exact weighted_reverse_mul_diagonal_of_support K R π hs hr 0 (by norm_num [π])
  · intro a b ha hb
    refine abs_weighted_reverse_mul_div_sub_one_le_of_support K R π ?_ ?_ ?_
      hs hr ?_ a b ha hb
    · intro i
      fin_cases i <;> norm_num [π]
    · norm_num [π, Fin.sum_univ_succ]
    · intro i hi
      fin_cases i <;> norm_num [K, π, Fin.sum_univ_succ] at *
    · intro i hi
      fin_cases i <;> norm_num [chiSquared, K, π, Fin.sum_univ_succ] at *


end BrickworkDesignTest.WeightedReversal

/-- info: 'SchurWeyl.BrickworkDesign.sq_weighted_overlap_sub_one_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SchurWeyl.BrickworkDesign.sq_weighted_overlap_sub_one_le

/-- info: 'SchurWeyl.BrickworkDesign.weighted_reverse_mul_diagonal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SchurWeyl.BrickworkDesign.weighted_reverse_mul_diagonal

/-- info: 'SchurWeyl.BrickworkDesign.abs_weighted_reverse_mul_div_sub_one_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SchurWeyl.BrickworkDesign.abs_weighted_reverse_mul_div_sub_one_le

/-- info: 'SchurWeyl.BrickworkDesign.weighted_reverse_mul_diagonal_of_support' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SchurWeyl.BrickworkDesign.weighted_reverse_mul_diagonal_of_support

/-- info: 'SchurWeyl.BrickworkDesign.abs_weighted_reverse_mul_div_sub_one_le_of_support' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SchurWeyl.BrickworkDesign.abs_weighted_reverse_mul_div_sub_one_le_of_support
