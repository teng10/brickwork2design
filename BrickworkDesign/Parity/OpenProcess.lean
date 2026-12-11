/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import BrickworkDesign.Probability.NeighborTransition
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Nat.Bits

/-!
# The Markov chain in cumulative parities on an open chain

The free cumulative parities `y_1, ..., y_{2m-1}` are indexed by
`k : Fin (2 * m - 1)`, with `k` standing for `y_{k+1}`.
`extendCumulativeParities` inserts the boundary values `y_0 = 0` and `y_{2m} = p`
for `m > 0`; it does not compute cumulative parities from an input bitstring.

A gate on the Lean sites `(k, k+1)` updates `y_{k+1}` by copying a neighbor or
generating a fresh fair bit. The manuscript's odd matching updates even `k`, and
its even matching updates odd `k`. Copying a fixed boundary value contributes no
ancestor among the free input coordinates.

This file defines the layer matrix and the unnormalized stationary weight.
`OpenConvergence` proves convergence by counting subsets of ancestors as in
`main.tex`.
-/

namespace SchurWeyl.BrickworkDesign

open scoped BigOperators

/-- Insert boundary values around the free cumulative parities: `y_0 = false` and,
for `m > 0`, `y_{2m} = p`. For `m = 0` the sole coordinate is `false`. -/
def extendCumulativeParities (m : ℕ) (p : Bool) (y : Fin (2 * m - 1) → Bool) (j : Fin (2 * m + 1)) : Bool :=
  if h0 : j.val = 0 then false
  else if hn : j.val = 2 * m then p
  else y ⟨j.val - 1, by have := j.isLt; omega⟩

/-- The unnormalized weight for `π̂`: each adjacent pair contributes `q + 1` when
its values agree and `q - 1` otherwise. The weights are positive for `q > 1`. -/
noncomputable def openCumulativeParityWeight (q : ℝ) (m : ℕ) (p : Bool)
    (y : Fin (2 * m - 1) → Bool) : ℝ :=
  ∏ j : Fin (2 * m),
    if extendCumulativeParities m p y j.castSucc ^^ extendCumulativeParities m p y j.succ then q - 1 else q + 1

/-- One open-chain layer in cumulative parities, with output rows and input columns.
For `0 ≤ ρ ≤ 1`, coordinates `k` with `k.bodd = phase` copy a neighbor or take a
fresh fair bit; other coordinates stay unchanged. The formula allows any real `ρ`. -/
noncomputable def openCumulativeParityLayer (ρ : ℝ) (m : ℕ) (p phase : Bool) :
    Matrix (Fin (2 * m - 1) → Bool) (Fin (2 * m - 1) → Bool) ℝ :=
  Matrix.of fun y x => ∏ k : Fin (2 * m - 1),
    if k.val.bodd = phase then
      neighborTransition ρ (extendCumulativeParities m p x ⟨k.val, by have := k.isLt; omega⟩)
        (extendCumulativeParities m p x ⟨k.val + 2, by have := k.isLt; omega⟩) (y k)
    else if y k = x k then 1 else 0

/-! ### Inserting the boundary values -/

/-- An extended coordinate depends only on the free coordinate it displays. -/
theorem extendCumulativeParities_congr {m : ℕ} {p : Bool} {x y : Fin (2 * m - 1) → Bool}
    (j : Fin (2 * m + 1)) (h : ∀ i : Fin (2 * m - 1), i.val + 1 = j.val → x i = y i) :
    extendCumulativeParities m p x j = extendCumulativeParities m p y j := by
  unfold extendCumulativeParities
  split_ifs with h0 hn
  · rfl
  · rfl
  · exact h _ (by simp only; omega)

/-- Inside the chain, coordinate `j` is the free coordinate `j - 1`. -/
private theorem extendCumulativeParities_of_ne {m : ℕ} {p : Bool} (x : Fin (2 * m - 1) → Bool)
    (j : Fin (2 * m + 1)) (h0 : j.val ≠ 0) (hn : j.val ≠ 2 * m) :
    extendCumulativeParities m p x j = x ⟨j.val - 1, by have := j.isLt; omega⟩ := by
  simp [extendCumulativeParities, h0, hn]

/-- Inserting the boundary values preserves each free cumulative parity. -/
theorem extendCumulativeParities_succ {m : ℕ} {p : Bool} (x : Fin (2 * m - 1) → Bool)
    (k : Fin (2 * m - 1)) :
    extendCumulativeParities m p x ⟨k.val + 1, by have := k.isLt; omega⟩ = x k := by
  have := k.isLt
  rw [extendCumulativeParities_of_ne x _ (by simp) (by simp only; omega)]
  rfl

private theorem extendCumulativeParities_update_of_ne {m : ℕ} {p : Bool} (x : Fin (2 * m - 1) → Bool)
    (k : Fin (2 * m - 1)) (b : Bool) (j : Fin (2 * m + 1)) (hj : j.val ≠ k.val + 1) :
    extendCumulativeParities m p (Function.update x k b) j = extendCumulativeParities m p x j := by
  apply extendCumulativeParities_congr
  intro i hi
  rw [Function.update_of_ne]
  rintro rfl
  exact hj hi.symm

private theorem bodd_ne_of_succ_eq {a b : ℕ} (h : a + 1 = b) : a.bodd ≠ b.bodd := by
  subst h
  rw [Nat.bodd_succ]
  cases a.bodd <;> decide

/-- The two edge weights incident to the free coordinate `k` when it takes the value `b`. -/
private noncomputable def localWeight (q : ℝ) (m : ℕ) (p : Bool) (x : Fin (2 * m - 1) → Bool)
    (k : Fin (2 * m - 1)) (b : Bool) : ℝ :=
  (if extendCumulativeParities m p x ⟨k.val, by have := k.isLt; omega⟩ ^^ b then q - 1 else q + 1) *
    (if b ^^ extendCumulativeParities m p x ⟨k.val + 2, by have := k.isLt; omega⟩ then q - 1 else q + 1)

private theorem localWeight_pos {q : ℝ} (hq : 1 < q) (m : ℕ) (p : Bool)
    (x : Fin (2 * m - 1) → Bool) (k : Fin (2 * m - 1)) (b : Bool) :
    0 < localWeight q m p x k b :=
  mul_pos (edge_weight_pos hq _) (edge_weight_pos hq _)

/-- Changing one free coordinate changes only its two incident edges. -/
private theorem openCumulativeParityWeight_update (q : ℝ) {m : ℕ} {p : Bool} (x : Fin (2 * m - 1) → Bool)
    (k : Fin (2 * m - 1)) (b : Bool) :
    openCumulativeParityWeight q m p (Function.update x k b) * localWeight q m p x k (x k) =
      openCumulativeParityWeight q m p x * localWeight q m p x k b := by
  classical
  have hk := k.isLt
  let jL : Fin (2 * m) := ⟨k.val, by omega⟩
  let jR : Fin (2 * m) := ⟨k.val + 1, by omega⟩
  have hRL : jR ≠ jL := by simp [jL, jR, Fin.ext_iff]
  have hsplit (y : Fin (2 * m - 1) → Bool) : openCumulativeParityWeight q m p y =
      (if extendCumulativeParities m p y jL.castSucc ^^ extendCumulativeParities m p y jL.succ then q - 1 else q + 1) *
        (if extendCumulativeParities m p y jR.castSucc ^^ extendCumulativeParities m p y jR.succ then q - 1 else q + 1) *
        ∏ j ∈ (Finset.univ.erase jL).erase jR,
          (if extendCumulativeParities m p y j.castSucc ^^ extendCumulativeParities m p y j.succ then q - 1 else q + 1) := by
    unfold openCumulativeParityWeight
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ jL),
      ← Finset.mul_prod_erase _ _ (Finset.mem_erase.2 ⟨hRL, Finset.mem_univ jR⟩), mul_assoc]
  have hrest : (∏ j ∈ (Finset.univ.erase jL).erase jR,
      (if extendCumulativeParities m p (Function.update x k b) j.castSucc ^^
        extendCumulativeParities m p (Function.update x k b) j.succ then q - 1 else q + 1)) =
      ∏ j ∈ (Finset.univ.erase jL).erase jR,
        (if extendCumulativeParities m p x j.castSucc ^^ extendCumulativeParities m p x j.succ then q - 1 else q + 1) := by
    apply Finset.prod_congr rfl
    intro j hj
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, ne_eq, jL, jR, Fin.ext_iff] at hj
    rw [extendCumulativeParities_update_of_ne _ _ _ _ (by simp only [Fin.val_castSucc]; omega),
      extendCumulativeParities_update_of_ne _ _ _ _ (by simp only [Fin.val_succ]; omega)]
  have hL : jL.castSucc = ⟨k.val, by omega⟩ := rfl
  have hM : jL.succ = ⟨k.val + 1, by omega⟩ := rfl
  have hM' : jR.castSucc = ⟨k.val + 1, by omega⟩ := rfl
  have hR : jR.succ = ⟨k.val + 2, by omega⟩ := rfl
  rw [hsplit, hsplit, hrest, hL, hM, hM', hR, extendCumulativeParities_succ, extendCumulativeParities_succ,
    extendCumulativeParities_update_of_ne _ _ _ _ (by simp),
    extendCumulativeParities_update_of_ne _ _ _ _ (by simp only; omega), Function.update_self]
  unfold localWeight
  ring

private theorem edge_weight_ratio {q : ℝ} (hq : 1 < q) (a b : Bool) :
    (if a then q - 1 else q + 1) ≤ ((q + 1) / (q - 1)) * (if b then q - 1 else q + 1) := by
  have hqm : 0 < q - 1 := sub_pos.mpr hq
  have hrat : 1 ≤ (q + 1) / (q - 1) := (le_div_iff₀ hqm).2 (by linarith)
  cases a <;> cases b <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · exact le_mul_of_one_le_left (by linarith) hrat
  · rw [div_mul_cancel₀ _ (ne_of_gt hqm)]
  · exact le_trans (by linarith : q - 1 ≤ q + 1) (le_mul_of_one_le_left (by linarith) hrat)
  · exact le_mul_of_one_le_left hqm.le hrat

/-- Every configuration has positive weight when `q > 1`. -/
theorem openCumulativeParityWeight_pos {q : ℝ} (hq : 1 < q) (m : ℕ) (p : Bool)
    (y : Fin (2 * m - 1) → Bool) : 0 < openCumulativeParityWeight q m p y := by
  unfold openCumulativeParityWeight
  exact Finset.prod_pos fun j _ => edge_weight_pos hq _

/-- Flipping one free coordinate changes two edges, so its odds ratio is at most
`((q+1)/(q-1))^2`. -/
theorem openCumulativeParityWeight_flip_le {q : ℝ} (hq : 1 < q) (m : ℕ) (p : Bool)
    (y : Fin (2 * m - 1) → Bool) (k : Fin (2 * m - 1)) :
    openCumulativeParityWeight q m p (Function.update y k (!(y k))) ≤
      ((q + 1) / (q - 1)) ^ 2 * openCumulativeParityWeight q m p y := by
  have hK : 0 ≤ (q + 1) / (q - 1) := div_nonneg (by linarith) (by linarith)
  have hloc : localWeight q m p y k (!(y k)) ≤
      ((q + 1) / (q - 1)) ^ 2 * localWeight q m p y k (y k) := by
    unfold localWeight
    calc
      _ ≤ ((q + 1) / (q - 1) *
            (if extendCumulativeParities m p y ⟨k.val, by have := k.isLt; omega⟩ ^^ y k
              then q - 1 else q + 1)) *
          ((q + 1) / (q - 1) *
            (if y k ^^ extendCumulativeParities m p y ⟨k.val + 2, by have := k.isLt; omega⟩
              then q - 1 else q + 1)) :=
        mul_le_mul (edge_weight_ratio hq _ _) (edge_weight_ratio hq _ _)
          (edge_weight_pos hq _).le (mul_nonneg hK (edge_weight_pos hq _).le)
      _ = _ := by ring
  refine le_of_mul_le_mul_right ?_ (localWeight_pos hq m p y k (y k))
  rw [openCumulativeParityWeight_update]
  calc
    _ ≤ openCumulativeParityWeight q m p y * (((q + 1) / (q - 1)) ^ 2 * localWeight q m p y k (y k)) :=
      mul_le_mul_of_nonneg_left hloc (openCumulativeParityWeight_pos hq m p y).le
    _ = _ := by ring

/-- Each open layer has unit column sums. -/
theorem sum_openCumulativeParityLayer (ρ : ℝ) (m : ℕ) (p phase : Bool) (x : Fin (2 * m - 1) → Bool) :
    ∑ y, openCumulativeParityLayer ρ m p phase y x = 1 := by
  classical
  simp only [openCumulativeParityLayer, Matrix.of_apply]
  rw [← Fintype.prod_sum (fun (k : Fin (2 * m - 1)) (b : Bool) => if k.val.bodd = phase then
    neighborTransition ρ (extendCumulativeParities m p x ⟨k.val, by have := k.isLt; omega⟩)
      (extendCumulativeParities m p x ⟨k.val + 2, by have := k.isLt; omega⟩) b
    else if b = x k then 1 else 0)]
  apply Finset.prod_eq_one
  intro k _
  split_ifs
  · exact sum_neighborTransition _ _ _
  · simp

/-- Exchanging the values of non-adjacent free coordinates: the weight times the
local weights of the new values is symmetric. -/
private theorem openCumulativeParityWeight_mul_prod_swap (q : ℝ) (m : ℕ) (p phase : Bool)
    (T : Finset (Fin (2 * m - 1))) (hT : ∀ k ∈ T, k.val.bodd = phase)
    (x y : Fin (2 * m - 1) → Bool) (hxy : ∀ k ∉ T, x k = y k) :
    openCumulativeParityWeight q m p x * ∏ k ∈ T, localWeight q m p x k (y k) =
      openCumulativeParityWeight q m p y * ∏ k ∈ T, localWeight q m p x k (x k) := by
  classical
  induction T using Finset.induction_on generalizing x with
  | empty =>
    have hxy' : x = y := funext fun k => hxy k (Finset.notMem_empty k)
    subst hxy'
    rfl
  | insert a T ha ih =>
    have haA : a.val.bodd = phase := hT a (Finset.mem_insert_self a T)
    have hTA : ∀ k ∈ T, k.val.bodd = phase := fun k hk => hT k (Finset.mem_insert_of_mem hk)
    let x' := Function.update x a (y a)
    have hx'y : ∀ k ∉ T, x' k = y k := by
      intro k hk
      by_cases hka : k = a
      · subst hka
        simp [x']
      · rw [show x' k = x k from Function.update_of_ne hka _ _]
        exact hxy k (by simp [hka, hk])
    have hloc (k : Fin (2 * m - 1)) (hk : k ∈ T) (b : Bool) :
        localWeight q m p x' k b = localWeight q m p x k b := by
      have h1 : k.val ≠ a.val + 1 := fun h =>
        bodd_ne_of_succ_eq h.symm (haA.trans (hTA k hk).symm)
      have h2 : k.val + 2 ≠ a.val + 1 := fun h =>
        bodd_ne_of_succ_eq (show k.val + 1 = a.val by omega) ((hTA k hk).trans haA.symm)
      unfold localWeight
      rw [extendCumulativeParities_update_of_ne _ _ _ _ h1, extendCumulativeParities_update_of_ne _ _ _ _ h2]
    have hval (k : Fin (2 * m - 1)) (hk : k ∈ T) : x' k = x k :=
      Function.update_of_ne (ne_of_mem_of_not_mem hk ha) _ _
    have hih := ih hTA x' hx'y
    have hy : ∏ k ∈ T, localWeight q m p x' k (y k) =
        ∏ k ∈ T, localWeight q m p x k (y k) :=
      Finset.prod_congr rfl fun k hk => hloc k hk (y k)
    have hx : ∏ k ∈ T, localWeight q m p x' k (x' k) =
        ∏ k ∈ T, localWeight q m p x k (x k) :=
      Finset.prod_congr rfl fun k hk => by rw [hloc k hk, hval k hk]
    rw [hy, hx] at hih
    have hone := openCumulativeParityWeight_update q (p := p) x a (y a)
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    calc
      _ = (openCumulativeParityWeight q m p x * localWeight q m p x a (y a)) *
          ∏ k ∈ T, localWeight q m p x k (y k) := by ring
      _ = localWeight q m p x a (x a) *
          (openCumulativeParityWeight q m p x' * ∏ k ∈ T, localWeight q m p x k (y k)) := by
        rw [← hone]
        ring
      _ = _ := by
        rw [hih]
        ring

/-- Each open layer satisfies detailed balance for the weight defining `π̂`. -/
theorem openCumulativeParityLayer_detailedBalance {q : ℝ} (hq : 1 < q) (m : ℕ) (p phase : Bool)
    (y x : Fin (2 * m - 1) → Bool) :
    openCumulativeParityWeight q m p x * openCumulativeParityLayer (2 * q / (q ^ 2 + 1)) m p phase y x =
      openCumulativeParityWeight q m p y * openCumulativeParityLayer (2 * q / (q ^ 2 + 1)) m p phase x y := by
  classical
  by_cases hfix : ∀ k : Fin (2 * m - 1), k.val.bodd ≠ phase → y k = x k
  · have hnb (k : Fin (2 * m - 1)) (hk : k.val.bodd = phase) (j : Fin (2 * m + 1))
        (hj : j.val = k.val ∨ j.val = k.val + 2) :
        extendCumulativeParities m p y j = extendCumulativeParities m p x j := by
      apply extendCumulativeParities_congr
      intro i hi
      apply hfix i
      rw [← hk]
      rcases hj with hj | hj
      · exact bodd_ne_of_succ_eq (hi.trans hj)
      · exact (bodd_ne_of_succ_eq (show k.val + 1 = i.val by omega)).symm
    let A := Finset.univ.filter fun k : Fin (2 * m - 1) => k.val.bodd = phase
    have hyx : openCumulativeParityLayer (2 * q / (q ^ 2 + 1)) m p phase y x =
        ∏ k ∈ A, localWeight q m p x k (y k) / ∑ a, localWeight q m p x k a := by
      rw [Finset.prod_filter]
      simp only [openCumulativeParityLayer, Matrix.of_apply]
      apply Finset.prod_congr rfl
      intro k _
      by_cases hk : k.val.bodd = phase
      · rw [ite_eq_left hk, ite_eq_left hk]
        exact neighborTransition_eq_conditionalWeight hq _ _ _
      · rw [ite_eq_right hk, ite_eq_right hk, ite_eq_left (hfix k hk)]
    have hxy : openCumulativeParityLayer (2 * q / (q ^ 2 + 1)) m p phase x y =
        ∏ k ∈ A, localWeight q m p x k (x k) / ∑ a, localWeight q m p x k a := by
      rw [Finset.prod_filter]
      simp only [openCumulativeParityLayer, Matrix.of_apply]
      apply Finset.prod_congr rfl
      intro k _
      by_cases hk : k.val.bodd = phase
      · rw [ite_eq_left hk, ite_eq_left hk, hnb k hk _ (Or.inl rfl), hnb k hk _ (Or.inr rfl)]
        exact neighborTransition_eq_conditionalWeight hq _ _ _
      · rw [ite_eq_right hk, ite_eq_right hk, ite_eq_left (hfix k hk).symm]
    rw [hyx, hxy, Finset.prod_div_distrib, Finset.prod_div_distrib, mul_div_assoc',
      mul_div_assoc', openCumulativeParityWeight_mul_prod_swap q m p phase A (by simp [A]) x y
        (by simpa [A] using fun k hk => (hfix k hk).symm)]
  · push Not at hfix
    obtain ⟨k, hk, hne⟩ := hfix
    have h1 : openCumulativeParityLayer (2 * q / (q ^ 2 + 1)) m p phase y x = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hk, hne])
    have h2 : openCumulativeParityLayer (2 * q / (q ^ 2 + 1)) m p phase x y = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hk, Ne.symm hne])
    rw [h1, h2, mul_zero, mul_zero]

/-- The unnormalized weight defining `π̂` is stationary under either open layer. -/
private theorem sum_openCumulativeParityLayer_mul_weight {q : ℝ} (hq : 1 < q) (m : ℕ) (p phase : Bool)
    (y : Fin (2 * m - 1) → Bool) :
    (∑ x, openCumulativeParityLayer (2 * q / (q ^ 2 + 1)) m p phase y x * openCumulativeParityWeight q m p x) =
      openCumulativeParityWeight q m p y := by
  calc
    _ = ∑ x, openCumulativeParityWeight q m p y * openCumulativeParityLayer (2 * q / (q ^ 2 + 1)) m p phase x y := by
      apply Finset.sum_congr rfl
      intro x _
      rw [mul_comm, openCumulativeParityLayer_detailedBalance hq]
    _ = _ := by rw [← Finset.mul_sum, sum_openCumulativeParityLayer, mul_one]

/-- The normalized distribution `π̂` is stationary under either open layer. -/
theorem openCumulativeParityLayer_stationary {q : ℝ} (hq : 1 < q) (m : ℕ) (p phase : Bool)
    (y : Fin (2 * m - 1) → Bool) :
    (∑ x, openCumulativeParityLayer (2 * q / (q ^ 2 + 1)) m p phase y x *
      (openCumulativeParityWeight q m p x / ∑ z, openCumulativeParityWeight q m p z)) =
      openCumulativeParityWeight q m p y / ∑ z, openCumulativeParityWeight q m p z := by
  simp_rw [← mul_div_assoc, ← Finset.sum_div, sum_openCumulativeParityLayer_mul_weight hq]

/-- A set of free coordinates of a single parity has at most `m` elements. -/
theorem card_le_of_bodd_eq {m : ℕ} (S : Finset (Fin (2 * m - 1))) (b : Bool)
    (hS : ∀ k ∈ S, k.val.bodd = b) : S.card ≤ m := by
  calc
    S.card ≤ (Finset.range m).card := by
      refine Finset.card_le_card_of_injOn (fun k => k.val / 2) ?_ ?_
      · intro k _
        simp only [Finset.coe_range, Set.mem_Iio]
        have := k.isLt
        omega
      · intro k₁ h₁ k₂ h₂ heq
        have e₁ := Nat.bodd_add_div2 k₁.val
        have e₂ := Nat.bodd_add_div2 k₂.val
        rw [hS k₁ h₁, Nat.div2_val] at e₁
        rw [hS k₂ h₂, Nat.div2_val] at e₂
        simp only at heq
        exact Fin.ext (by omega)
    _ = m := Finset.card_range m

end SchurWeyl.BrickworkDesign
