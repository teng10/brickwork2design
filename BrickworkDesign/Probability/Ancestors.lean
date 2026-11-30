/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import BrickworkDesign.Probability.Thinning
import Mathlib.Algebra.BigOperators.Fin

/-!
# Finite independently sampled ancestor graphs

Each round independently samples every coordinate. The active coordinates
survive or disappear, then surviving coordinates map to parents and coalesce.
All coordinates in the current ancestor set are active in every modeled round.
-/

namespace SchurWeyl.BrickworkDesign

open scoped BigOperators

/-- One completely active round of thinning and parent coalescence. -/
def ancestorStep {ι : Type*} [DecidableEq ι] {Ω : ι → Type*}
    (retain : ∀ i, Ω i → Bool) (parent : (∀ i, Ω i) → ι → ι)
    (x : ∀ i, Ω i) (S : Finset ι) : Finset ι :=
  (S.filter fun i => retain i (x i)).image (parent x)

/-- The distinct ancestors after `h` rounds, with one fresh sample per round.
The parent rule may vary between rounds and depend on the whole fresh sample. -/
def ancestors {ι : Type*} [DecidableEq ι] {Ω : ι → Type*}
    (retain : ∀ i, Ω i → Bool) (parent : ℕ → (∀ i, Ω i) → ι → ι)
    (S : Finset ι) : (h : ℕ) → (Fin h → ∀ i, Ω i) → Finset ι
  | 0, _ => S
  | h + 1, x => ancestorStep retain (parent h) (x (Fin.last h))
      (ancestors retain parent S h (fun t => x t.castSucc))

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

/-- Sampling inactive coordinates does not change the one-step PGF bound. The
retention probabilities may differ between sites as long as they are at most `r`. -/
theorem ancestorStep_pgf_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Ω : ι → Type*} [∀ i, Fintype (Ω i)]
    (w : ∀ i, Ω i → ℝ) (retain : ∀ i, Ω i → Bool)
    (parent : (∀ i, Ω i) → ι → ι) (S : Finset ι) (r u : ℝ)
    (hw_nonneg : ∀ i x, 0 ≤ w i x)
    (hw_sum : ∀ i, ∑ x, w i x = 1)
    (hretain : ∀ i, ∑ x, w i x * (if retain i x then 1 else 0) ≤ r)
    (hu : 0 ≤ u) :
    (∑ x : ∀ i, Ω i, (∏ i, w i (x i)) *
      (1 + u) ^ (ancestorStep retain parent x S).card) ≤ (1 + r * u) ^ S.card := by
  classical
  let active : ∀ i, Ω i → Bool := fun i x => if i ∈ S then retain i x else false
  let ρ : ι → ℝ := fun i => ∑ x, w i x * (if active i x then 1 else 0)
  have hρ (i : ι) : 0 ≤ ρ i :=
    Finset.sum_nonneg fun x _ => mul_nonneg (hw_nonneg i x) (by split_ifs <;> norm_num)
  have hfilter (x : ∀ i, Ω i) :
      (Finset.univ.filter fun i => active i (x i)) = S.filter fun i => retain i (x i) := by
    ext i
    simp [active]
  calc
    _ ≤ ∑ x : ∀ i, Ω i, (∏ i, w i (x i)) *
        (1 + u) ^ (Finset.univ.filter fun i => active i (x i)).card := by
      apply Finset.sum_le_sum
      intro x _
      apply mul_le_mul_of_nonneg_left
      · apply pow_le_pow_right₀ (by linarith)
        rw [hfilter]
        exact Finset.card_image_le
      · exact Finset.prod_nonneg fun i _ => hw_nonneg i (x i)
    _ = ∏ i, (1 + ρ i * u) :=
      independent_retention_pgf_prod w active ρ u hw_sum fun _ => rfl
    _ ≤ ∏ i, if i ∈ S then 1 + r * u else 1 := by
      apply Finset.prod_le_prod₀
      · intro i _
        have := mul_nonneg (hρ i) hu
        linarith
      · intro i _
        by_cases hi : i ∈ S
        · have hρr : ρ i ≤ r := by simpa only [ρ, active, hi, ↓reduceIte] using hretain i
          simpa only [hi, ↓reduceIte, add_le_add_iff_left] using
            mul_le_mul_of_nonneg_right hρr hu
        · simp [ρ, active, hi]
    _ = (1 + r * u) ^ S.card := by
      rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]

private theorem sum_snoc {α : Type*} [Fintype α] (h : ℕ)
    (f : (Fin (h + 1) → α) → ℝ) :
    (∑ x, f x) = ∑ y : Fin h → α, ∑ z : α, f (Fin.snoc y z) := by
  classical
  rw [← Equiv.sum_comp (Fin.snocEquiv (fun _ => α)) f, Fintype.sum_prod_type]
  exact Finset.sum_comm

/-- The PGF of the actual finite ancestor graph after independent rounds.
All inactive samples are integrated out; no recurrence is assumed. Each site
retains its ancestry with probability at most `r`. -/
theorem ancestors_pgf_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Ω : ι → Type*} [∀ i, Fintype (Ω i)]
    (w : ∀ i, Ω i → ℝ) (retain : ∀ i, Ω i → Bool)
    (parent : ℕ → (∀ i, Ω i) → ι → ι) (S : Finset ι) (r : ℝ)
    (hw_nonneg : ∀ i x, 0 ≤ w i x)
    (hw_sum : ∀ i, ∑ x, w i x = 1)
    (hretain : ∀ i, ∑ x, w i x * (if retain i x then 1 else 0) ≤ r)
    (hr : 0 ≤ r) (h : ℕ) (c : ℝ) (hc : 0 ≤ c) :
    (∑ x : Fin h → ∀ i, Ω i, (∏ t, ∏ i, w i (x t i)) *
      (1 + c) ^ (ancestors retain parent S h x).card) ≤
        (1 + c * r ^ h) ^ S.card := by
  classical
  induction h generalizing c with
  | zero => simp [ancestors]
  | succ h ih =>
    rw [sum_snoc]
    simp only [Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last, ancestors]
    calc
      _ = ∑ x : Fin h → ∀ i, Ω i, (∏ t, ∏ i, w i (x t i)) *
          (∑ z : ∀ i, Ω i, (∏ i, w i (z i)) *
            (1 + c) ^ (ancestorStep retain (parent h) z
              (ancestors retain parent S h x)).card) := by
        apply Finset.sum_congr rfl
        intro x _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro z _
        ring
      _ ≤ ∑ x : Fin h → ∀ i, Ω i, (∏ t, ∏ i, w i (x t i)) *
          (1 + r * c) ^ (ancestors retain parent S h x).card := by
        apply Finset.sum_le_sum
        intro x _
        apply mul_le_mul_of_nonneg_left
        · exact ancestorStep_pgf_le w retain (parent h) _ r c hw_nonneg hw_sum hretain hc
        · exact Finset.prod_nonneg fun t _ => Finset.prod_nonneg fun i _ => hw_nonneg i _
      _ ≤ (1 + (r * c) * r ^ h) ^ S.card := ih (r * c) (mul_nonneg hr hc)
      _ = (1 + c * r ^ (h + 1)) ^ S.card := by congr 2; rw [pow_succ]; ring

end SchurWeyl.BrickworkDesign
