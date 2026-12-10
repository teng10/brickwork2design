/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.List.OfFn
import Mathlib.Data.Matrix.Mul
import Mathlib.Basic.Real.Basic

/-!
# Independent finite random maps

A list of independently sampled maps acts from right to left. This order agrees
with graph indices running backward from the output. Averaging over all samples
gives the product of the one-layer transition matrices.
-/

namespace SchurWeyl.BrickworkDesign

open scoped BigOperators

/-- Independent local sampling gives normalized weights on complete graphs. -/
theorem ancestor_sample_weights_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Ω : ι → Type*} [∀ i, Fintype (Ω i)]
    (w : ∀ i, Ω i → ℝ) (hw_sum : ∀ i, ∑ x, w i x = 1) (h : ℕ) :
    (∑ x : Fin h → ∀ i, Ω i, ∏ t, ∏ i, w i (x t i)) = 1 := by
  classical
  have hlocal : (∑ z : ∀ i, Ω i, ∏ i, w i (z i)) = 1 := by
    rw [← Fintype.prod_sum w]
    simp [hw_sum]
  rw [← Fintype.prod_sum (fun (_ : Fin h) (z : ∀ i, Ω i) => ∏ i, w i (z i))]
  simp [hlocal]

private theorem sum_snoc {Ω : Type*} [Fintype Ω] (h : ℕ)
    (f : (Fin (h + 1) → Ω) → ℝ) :
    (∑ g, f g) = ∑ a : Fin h → Ω, ∑ b : Ω, f (Fin.snoc a b) := by
  classical
  rw [← Equiv.sum_comp (Fin.snocEquiv (fun _ => Ω)) f, Fintype.sum_prod_type]
  exact Finset.sum_comm

/-- The averaged kernel of independently sampled finite maps is the ordinary
matrix product of their one-step kernels. The first list entry is the last
chronological map. No positivity or normalization is required. -/
theorem finite_random_maps_kernel
    {X Ω : Type*} [Fintype X] [Fintype Ω] [DecidableEq X]
    (w : ℕ → Ω → ℝ) (F : ℕ → Ω → X → X)
    (h : ℕ) (y x : X) :
    (∑ g : Fin h → Ω, (∏ t : Fin h, w t (g t)) *
      (if (List.ofFn fun t : Fin h => F t (g t)).foldr (fun k z => k z) x = y
        then 1 else 0)) =
      (List.ofFn fun t : Fin h => Matrix.of (fun y x =>
        ∑ a, w t a * (if F t a x = y then 1 else 0))).prod y x := by
  classical
  induction h generalizing y x with
  | zero => simp [Matrix.one_apply, eq_comm]
  | succ h ih =>
    rw [sum_snoc]
    simp only [Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last,
      List.ofFn_succ', List.concat_eq_append, List.foldr_concat,
      List.prod_append, List.prod_cons, List.prod_nil, mul_one]
    calc
      _ = ∑ a, w h a * ∑ g : Fin h → Ω, (∏ t : Fin h, w t (g t)) *
          (if (List.ofFn fun t : Fin h => F t (g t)).foldr (fun k z => k z)
            (F h a x) = y then 1 else 0) := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro a _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro g _
        simp [mul_comm, mul_left_comm]
      _ = ∑ a, w h a *
          (List.ofFn fun t : Fin h => Matrix.of (fun y x =>
            ∑ b, w t b * (if F t b x = y then 1 else 0))).prod y (F h a x) := by
        simp_rw [ih]
      _ = _ := by
        rw [Matrix.mul_apply]
        simp only [Matrix.of_apply, Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro a _
        simp [mul_ite, mul_comm]

end SchurWeyl.BrickworkDesign
