/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import BrickworkDesign.Spin.SpinSampling
import BrickworkDesign.Probability.PartialMixing
import BrickworkDesign.Probability.FiniteProcess
import Mathlib.Data.Nat.Bits

/-!
# Quantitative mixing of alternating spin layers

The χ² mixing bound for the abstract two-matching spin model on `Bool × J`,
the periodic chain's candidate for Lemmas 6 to 9. It is not connected to the
circuit: ordinary periodicity reaches only the even parity sector (see
`docs/BoundaryCorrection.md`). The open chain uses `OpenSpin` instead.
-/

namespace SchurWeyl.BrickworkDesign

open scoped BigOperators

private theorem spin_active_compl {J : Type*} [Fintype J] [DecidableEq J] (b : Bool) :
    (Finset.univ.filter fun i : Bool × J => i.1 = !b) =
      (Finset.univ.filter fun i : Bool × J => i.1 = b)ᶜ := by
  ext i
  cases b <;> cases i with | mk a j => cases a <;> simp

private theorem spin_active_compl_card {J : Type*} [Fintype J] [DecidableEq J] (b : Bool) :
    (Finset.univ.filter fun i : Bool × J => i.1 = b)ᶜ.card = Fintype.card J := by
  rw [← spin_active_compl]
  rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [Fintype.sum_prod_type]
  cases b <;> simp

private theorem spin_rate_nonneg {q : ℝ} (hq : 1 < q) : 0 ≤ 2 * q / (q ^ 2 + 1) := by
  positivity

private theorem spin_rate_le_one (q : ℝ) : 2 * q / (q ^ 2 + 1) ≤ 1 := by
  apply (div_le_one (by positivity)).2
  nlinarith [sq_nonneg (q - 1)]

private theorem spin_sample_stationary {J : Type*} [Fintype J] [DecidableEq J]
    {q : ℝ} (hq : 1 < q) (σ : J ≃ J) (phase : Bool)
    (y : Bool × J → Bool) :
    (∑ g : Bool × J → Option Bool, (∏ i, copyChoiceWeight (2 * q / (q ^ 2 + 1)) (g i)) *
      ∑ x : Bool × J → Bool,
        (bipartiteSpinWeight q σ x / ∑ z, bipartiteSpinWeight q σ z) *
        ∑ fresh : Bool × J → Bool, (∏ _i : Bool × J, (1 / 2 : ℝ)) *
          (if sampleSpinLayer σ phase g fresh x = y then 1 else 0)) =
      bipartiteSpinWeight q σ y / ∑ z, bipartiteSpinWeight q σ z := by
  calc
    _ = ∑ x : Bool × J → Bool,
        (bipartiteSpinWeight q σ x / ∑ z, bipartiteSpinWeight q σ z) *
        (∑ g : Bool × J → Option Bool, (∏ i, copyChoiceWeight (2 * q / (q ^ 2 + 1)) (g i)) *
          ∑ fresh : Bool × J → Bool, (∏ _i : Bool × J, (1 / 2 : ℝ)) *
            (if sampleSpinLayer σ phase g fresh x = y then 1 else 0)) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro g _
      apply Finset.sum_congr rfl
      intro f _
      ring
    _ = _ := by
      simp_rw [sampleSpinLayer_law]
      simpa only [mul_comm] using spinLayer_stationary hq σ phase y

private theorem spin_sampler_chiSquared_le {J : Type*} [Fintype J] [DecidableEq J]
    {q : ℝ} (hq : 1 < q) (σ : J ≃ J)
    (phase : ℕ → Bool) (hphase : ∀ t, phase (t + 1) = !(phase t))
    (h : ℕ) (x : Bool × J → Bool) :
    chiSquared (fun y =>
      ∑ g : Fin (h + 1) → Bool × J → Option Bool,
        (∏ t, ∏ i, copyChoiceWeight (2 * q / (q ^ 2 + 1)) (g t i)) *
        ∑ n : Fin (h + 1) → Bool × J → Bool,
          (∏ _t : Fin (h + 1), ∏ _i : Bool × J, (1 / 2 : ℝ)) *
            (if (List.ofFn fun t : Fin (h + 1) =>
              sampleSpinLayer σ (phase t) (g t) (n t)).foldr
                (fun f z => f z) x = y then 1 else 0))
      (fun z => bipartiteSpinWeight q σ z / ∑ a, bipartiteSpinWeight q σ a) ≤
        (1 + ((q + 1) / (q - 1)) ^ 2 * (2 * q / (q ^ 2 + 1)) ^ h) ^ Fintype.card J - 1 := by
  classical
  let A : ℕ → Finset (Bool × J) := fun t => Finset.univ.filter fun i => i.1 = phase t
  let P : ℕ → (Bool × J → Option Bool) → Bool × J → Bool × J := fun t g i =>
    if g i = some true then
      (!(phase t), if phase t then σ i.2 else σ.symm i.2) else (!(phase t), i.2)
  have hmap (t : ℕ) (g : Bool × J → Option Bool) (n : Bool × J → Bool) :
      partialCopyStep (A t) (fun _ (a : Option Bool) => a.isSome) (P t) g n =
        sampleSpinLayer σ (phase t) g n := by
    funext z
    exact (sampleSpinLayer_eq_partialCopyStep σ (phase t) g n z).symm
  have hA (t : ℕ) : A (t + 1) = (A t)ᶜ := by
    dsimp [A]
    rw [hphase, spin_active_compl]
  have hP (t : ℕ) (g : Bool × J → Option Bool) (i : Bool × J) (_hi : i ∈ A t) :
      P t g i ∈ (A t)ᶜ := by
    simp only [A, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and]
    dsimp [P]
    split_ifs <;> cases phase t <;> simp
  have hn : (∑ n : Fin (h + 1) → Bool × J → Bool,
      ∏ _t : Fin (h + 1), ∏ _i : Bool × J, (1 / 2 : ℝ)) = 1 := by
    rw [← Fintype.prod_sum (fun (_ : Fin (h + 1)) (_ : Bool × J → Bool) =>
      ∏ _i : Bool × J, (1 / 2 : ℝ))]
    simp only [sum_fairBitWeights, Finset.prod_const_one]
  have hstat := finite_graph_noise_stationary
    (fun g : Bool × J → Option Bool => ∏ i, copyChoiceWeight (2 * q / (q ^ 2 + 1)) (g i))
    (fun _ : Bool × J → Bool => ∏ _i : Bool × J, (1 / 2 : ℝ))
    (fun t => sampleSpinLayer σ (phase t))
    (fun z => bipartiteSpinWeight q σ z / ∑ a, bipartiteSpinWeight q σ a)
    (fun t => spin_sample_stationary hq σ (phase t)) (h + 1)
  have hh := chiSquared_partialCopyProcess_le
    (fun (_ : Bool × J) => copyChoiceWeight (2 * q / (q ^ 2 + 1)))
    (fun _ (a : Option Bool) => a.isSome) A P hA hP
    (Fintype.card J) (spin_active_compl_card (phase 0)) h
    (fun _ _ => ∏ _t : Fin (h + 1), ∏ _i : Bool × J, (1 / 2 : ℝ))
    (fun z => bipartiteSpinWeight q σ z / ∑ a, bipartiteSpinWeight q σ a)
    x (2 * q / (q ^ 2 + 1)) (((q + 1) / (q - 1)) ^ 2)
    (fun _ a => copyChoiceWeight_nonneg (spin_rate_nonneg hq) (spin_rate_le_one q) a)
    (fun _ => sum_copyChoiceWeight _) (fun _ => (sum_copyChoiceWeight_retained _).le)
    (spin_rate_nonneg hq) (sq_nonneg _)
    (by intro g n; positivity) (fun _ => hn)
    (fun z => (bipartiteSpinWeight_normalized_pos hq σ z).le)
    (sum_bipartiteSpinWeight_normalized hq σ)
    (bipartiteSpinWeight_normalized_flip_le hq σ)
    (by
      intro y
      simpa only [hmap, mul_ite, mul_one, mul_zero]
        using hstat y)
  simpa only [hmap, mul_ite, mul_one, mul_zero]
    using hh

/-- Alternating checkerboard layers converge in chi-square with exponent
`card J`, half the number of spins. There are `h+1` layers; `lastPhase` is the
checkerboard updated last. The result is an ordinary matrix product of the
concrete layers, with no stationarity or graphical-factorization assumptions. -/
theorem spinLayers_chiSquared_le {J : Type*} [Fintype J] [DecidableEq J]
    {q : ℝ} (hq : 1 < q) (σ : J ≃ J)
    (lastPhase : Bool) (h : ℕ) (x : Bool × J → Bool) :
    chiSquared (fun y =>
      (List.ofFn fun t : Fin (h + 1) =>
        spinLayer (2 * q / (q ^ 2 + 1)) σ (lastPhase ^^ t.val.bodd)).prod y x)
      (fun z => bipartiteSpinWeight q σ z / ∑ a, bipartiteSpinWeight q σ a) ≤
        (1 + ((q + 1) / (q - 1)) ^ 2 * (2 * q / (q ^ 2 + 1)) ^ h) ^ Fintype.card J - 1 := by
  have halt (t : ℕ) : (lastPhase ^^ (t + 1).bodd) = !(lastPhase ^^ t.bodd) := by
    rw [Nat.bodd_succ]
    cases lastPhase <;> cases t.bodd <;> rfl
  have hbound := spin_sampler_chiSquared_le hq σ
    (fun t => lastPhase ^^ t.bodd) halt h x
  have hlaw (y : Bool × J → Bool) := finite_graph_noise_kernel
    (fun g : Bool × J → Option Bool => ∏ i, copyChoiceWeight (2 * q / (q ^ 2 + 1)) (g i))
    (fun _ : Bool × J → Bool => ∏ _i : Bool × J, (1 / 2 : ℝ))
    (fun t => sampleSpinLayer σ (lastPhase ^^ t.bodd)) (h + 1) y x
  simp_rw [sampleSpinLayer_law] at hlaw
  simp only [hlaw] at hbound
  exact hbound

end SchurWeyl.BrickworkDesign
