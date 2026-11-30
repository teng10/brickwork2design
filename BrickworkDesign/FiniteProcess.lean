/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.List.OfFn
import Mathlib.Data.Matrix.Mul
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring

/-!
# Independent finite random maps

A list of independently sampled maps acts from right to left. This order agrees
with graph indices running backward from the output. Stationarity is preserved by
the finite composition, with no extra process or kernel structure.
-/

namespace SchurWeyl.BrickworkDesign

open scoped BigOperators

private theorem stationary_test_function
    {X Ω : Type*} [Fintype X] [Fintype Ω] [DecidableEq X]
    (w : Ω → ℝ) (F : Ω → X → X) (π : X → ℝ)
    (hstat : ∀ y, (∑ a, w a * ∑ x, π x * (if F a x = y then 1 else 0)) = π y)
    (f : X → ℝ) :
    (∑ a, w a * ∑ x, π x * f (F a x)) = ∑ y, π y * f y := by
  calc
    _ = ∑ a, w a * ∑ x, ∑ y, π x * (if F a x = y then 1 else 0) * f y := by
      simp
    _ = ∑ a, ∑ y, ∑ x, w a * (π x * (if F a x = y then 1 else 0) * f y) := by
      simp_rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      exact Finset.sum_comm
    _ = ∑ y, (∑ a, w a * ∑ x, π x * (if F a x = y then 1 else 0)) * f y := by
      rw [Finset.sum_comm]
      simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
    _ = ∑ y, π y * f y := by simp_rw [hstat]

private theorem sum_snoc {Ω : Type*} [Fintype Ω] (h : ℕ)
    (f : (Fin (h + 1) → Ω) → ℝ) :
    (∑ g, f g) = ∑ a : Fin h → Ω, ∑ b : Ω, f (Fin.snoc a b) := by
  classical
  rw [← Equiv.sum_comp (Fin.snocEquiv (fun _ => Ω)) f, Fintype.sum_prod_type]
  exact Finset.sum_comm

private theorem random_sequence_test_function
    {X Ω : Type*} [Fintype X] [Fintype Ω] [DecidableEq X]
    (w : ℕ → Ω → ℝ) (F : ℕ → Ω → X → X) (π : X → ℝ)
    (hstat : ∀ t y, (∑ a, w t a * ∑ x, π x * (if F t a x = y then 1 else 0)) = π y)
    (h : ℕ) (f : X → ℝ) :
    (∑ g : Fin h → Ω, (∏ t : Fin h, w t (g t)) *
      ∑ x, π x * f ((List.ofFn fun t : Fin h => F t (g t)).foldr (fun k z => k z) x)) =
        ∑ y, π y * f y := by
  classical
  induction h with
  | zero => simp
  | succ h ih =>
    rw [sum_snoc]
    simp only [Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last,
      List.ofFn_succ', List.concat_eq_append, List.foldr_concat]
    calc
      _ = ∑ g : Fin h → Ω, (∏ t : Fin h, w t (g t)) *
          (∑ a, w h a * ∑ x, π x * f
            ((List.ofFn fun t : Fin h => F t (g t)).foldr (fun k z => k z) (F h a x))) := by
        apply Finset.sum_congr rfl
        intro g _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro a _
        simp [mul_assoc]
      _ = ∑ g : Fin h → Ω, (∏ t : Fin h, w t (g t)) * ∑ x, π x * f
          ((List.ofFn fun t : Fin h => F t (g t)).foldr (fun k z => k z) x) := by
        apply Finset.sum_congr rfl
        intro g _
        congr 1
        exact stationary_test_function (w h) (F h) π (hstat h)
          (fun z => f ((List.ofFn fun t : Fin h => F t (g t)).foldr (fun k a => k a) z))
      _ = _ := ih

/-- Independent finite random maps preserve a common stationary weight under
composition. The fold applies `F 0` last, matching reverse-time graph indices.
Per-step stationarity suffices; positivity and normalization are not needed for
this finite-sum identity. -/
theorem finite_random_maps_stationary
    {X Ω : Type*} [Fintype X] [Fintype Ω] [DecidableEq X]
    (w : ℕ → Ω → ℝ) (F : ℕ → Ω → X → X) (π : X → ℝ)
    (hstat : ∀ t y, (∑ a, w t a * ∑ x, π x * (if F t a x = y then 1 else 0)) = π y)
    (h : ℕ) (y : X) :
    (∑ g : Fin h → Ω, (∏ t : Fin h, w t (g t)) * ∑ x, π x *
      (if (List.ofFn fun t : Fin h => F t (g t)).foldr (fun k z => k z) x = y then 1 else 0)) =
        π y := by
  simpa using random_sequence_test_function w F π hstat h (fun z => if z = y then 1 else 0)

private theorem sum_noise_input_swap
    {X N : Type*} [Fintype X] [Fintype N]
    (w : ℝ) (v : N → ℝ) (π : X → ℝ) (f : N → X → ℝ) :
    (∑ n, (w * v n) * ∑ x, π x * f n x) =
      w * ∑ x, π x * ∑ n, v n * f n x := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro n _
  ring

/-- Separate independent graph and noise samples may be composed in reverse-time
order while preserving a common stationary weight. -/
theorem finite_graph_noise_stationary
    {X Ω N : Type*} [Fintype X] [Fintype Ω] [Fintype N] [DecidableEq X]
    (w : Ω → ℝ) (v : N → ℝ) (F : ℕ → Ω → N → X → X) (π : X → ℝ)
    (hstat : ∀ t y, (∑ a, w a * ∑ x, π x * ∑ n, v n *
      (if F t a n x = y then 1 else 0)) = π y)
    (h : ℕ) (y : X) :
    (∑ g : Fin h → Ω, (∏ t, w (g t)) * ∑ x, π x *
      ∑ n : Fin h → N, (∏ t, v (n t)) *
        (if (List.ofFn fun t : Fin h => F t (g t) (n t)).foldr (fun k z => k z) x = y
          then 1 else 0)) = π y := by
  classical
  have hcombined (t : ℕ) (z : X) :
      (∑ a : Ω × N, (w a.1 * v a.2) * ∑ x, π x *
        (if F t a.1 a.2 x = z then 1 else 0)) = π z := by
    rw [Fintype.sum_prod_type]
    simp_rw [sum_noise_input_swap]
    exact hstat t z
  have hp := finite_random_maps_stationary (fun _ (a : Ω × N) => w a.1 * v a.2)
    (fun t (a : Ω × N) => F t a.1 a.2) π hcombined h y
  rw [← Equiv.sum_comp (Equiv.arrowProdEquivProdArrow (Fin h) (fun _ => Ω) (fun _ => N)).symm] at hp
  simp only [Fintype.sum_prod_type, Equiv.arrowProdEquivProdArrow_symm_apply,
    Finset.prod_mul_distrib] at hp
  simpa only [sum_noise_input_swap] using hp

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

/-- Independent graph and noise samples give the product of their one-layer
averaged kernels, in output-row/input-column order. -/
theorem finite_graph_noise_kernel
    {X Ω N : Type*} [Fintype X] [Fintype Ω] [Fintype N] [DecidableEq X]
    (w : Ω → ℝ) (v : N → ℝ) (F : ℕ → Ω → N → X → X)
    (h : ℕ) (y x : X) :
    (∑ g : Fin h → Ω, (∏ t, w (g t)) *
      ∑ n : Fin h → N, (∏ t, v (n t)) *
        (if (List.ofFn fun t : Fin h => F t (g t) (n t)).foldr (fun k z => k z) x = y
          then 1 else 0)) =
      (List.ofFn fun t : Fin h => Matrix.of (fun y x =>
        ∑ a, w a * ∑ n, v n * (if F t a n x = y then 1 else 0))).prod y x := by
  classical
  have hp := finite_random_maps_kernel (fun _ (a : Ω × N) => w a.1 * v a.2)
    (fun t (a : Ω × N) => F t a.1 a.2) h y x
  rw [← Equiv.sum_comp (Equiv.arrowProdEquivProdArrow (Fin h) (fun _ => Ω) (fun _ => N)).symm] at hp
  simpa only [Fintype.sum_prod_type, Equiv.arrowProdEquivProdArrow_symm_apply,
    Finset.prod_mul_distrib, Finset.mul_sum, mul_assoc] using hp

end SchurWeyl.BrickworkDesign
