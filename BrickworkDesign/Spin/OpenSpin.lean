/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import BrickworkDesign.Spin.SpinSampling
import BrickworkDesign.Probability.PartialMixing
import BrickworkDesign.Probability.FiniteProcess

/-!
# The pinned spin chain of the open brickwork

In the manuscript's cumulative-parity coordinates `y_0, ..., y_{2m}` of the open
chain, the ends are pinned: `y_0 = 0`, and `y_{2m}` is the conserved total
parity `p`. The free coordinates `y_1, ..., y_{2m-1}` are indexed by
`k : Fin (2 * m - 1)`, with `k` standing for `y_{k+1}`.

A gate on the Lean sites `(k, k+1)` updates `y_{k+1}` by the copy/refresh rule
from its two neighbors `y_k` and `y_{k+2}` (the manuscript's Lemma 5). The
unshifted matching (Lean layer `0`, the manuscript's odd layer) updates the
coordinates with even `k`; the open shifted layer updates those with odd `k`.
A coordinate next to a pinned end copies the pinned value, which carries no
information about the input, so it retains its ancestry with probability `r/2`
instead of `r`.
-/

namespace SchurWeyl.BrickworkDesign

open scoped BigOperators

/-- The cumulative-parity coordinates `y_0, ..., y_{2m}` with the free values
inside and the pinned ends `y_0 = false` and `y_{2m} = p`. -/
def pinnedSpins (m : ℕ) (p : Bool) (y : Fin (2 * m - 1) → Bool) (j : Fin (2 * m + 1)) : Bool :=
  if h0 : j.val = 0 then false
  else if hn : j.val = 2 * m then p
  else y ⟨j.val - 1, by have := j.isLt; omega⟩

/-- The unnormalized law `π̂` of the pinned chain: each of the `2m` edges has
weight `q + 1` when its two coordinates agree and `q - 1` otherwise. -/
noncomputable def openSpinWeight (q : ℝ) (m : ℕ) (p : Bool)
    (y : Fin (2 * m - 1) → Bool) : ℝ :=
  ∏ j : Fin (2 * m),
    if pinnedSpins m p y j.castSucc ^^ pinnedSpins m p y j.succ then q - 1 else q + 1

/-- One open-chain layer in pinned coordinates, in output-row/input-column order.
The coordinates `k` with `k.bodd = phase` copy a neighbor or refresh; the other
coordinates are unchanged. -/
noncomputable def openSpinLayer (ρ : ℝ) (m : ℕ) (p phase : Bool) :
    Matrix (Fin (2 * m - 1) → Bool) (Fin (2 * m - 1) → Bool) ℝ :=
  Matrix.of fun y x => ∏ k : Fin (2 * m - 1),
    if k.val.bodd = phase then
      copyRefresh ρ (pinnedSpins m p x ⟨k.val, by have := k.isLt; omega⟩)
        (pinnedSpins m p x ⟨k.val + 2, by have := k.isLt; omega⟩) (y k)
    else if y k = x k then 1 else 0

/-! ### Pinned coordinates -/

/-- A pinned coordinate depends only on the free coordinate it displays. -/
private theorem pinnedSpins_congr {m : ℕ} {p : Bool} {x y : Fin (2 * m - 1) → Bool}
    (j : Fin (2 * m + 1)) (h : ∀ i : Fin (2 * m - 1), i.val + 1 = j.val → x i = y i) :
    pinnedSpins m p x j = pinnedSpins m p y j := by
  unfold pinnedSpins
  split_ifs with h0 hn
  · rfl
  · rfl
  · exact h _ (by simp only; omega)

/-- Inside the chain, the pinned coordinate `j` is the free coordinate `j - 1`. -/
private theorem pinnedSpins_of_ne {m : ℕ} {p : Bool} (x : Fin (2 * m - 1) → Bool)
    (j : Fin (2 * m + 1)) (h0 : j.val ≠ 0) (hn : j.val ≠ 2 * m) :
    pinnedSpins m p x j = x ⟨j.val - 1, by have := j.isLt; omega⟩ := by
  simp [pinnedSpins, h0, hn]

private theorem pinnedSpins_succ {m : ℕ} {p : Bool} (x : Fin (2 * m - 1) → Bool)
    (k : Fin (2 * m - 1)) :
    pinnedSpins m p x ⟨k.val + 1, by have := k.isLt; omega⟩ = x k := by
  have := k.isLt
  rw [pinnedSpins_of_ne x _ (by simp) (by simp only; omega)]
  rfl

private theorem pinnedSpins_update_of_ne {m : ℕ} {p : Bool} (x : Fin (2 * m - 1) → Bool)
    (k : Fin (2 * m - 1)) (b : Bool) (j : Fin (2 * m + 1)) (hj : j.val ≠ k.val + 1) :
    pinnedSpins m p (Function.update x k b) j = pinnedSpins m p x j := by
  apply pinnedSpins_congr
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
  (if pinnedSpins m p x ⟨k.val, by have := k.isLt; omega⟩ ^^ b then q - 1 else q + 1) *
    (if b ^^ pinnedSpins m p x ⟨k.val + 2, by have := k.isLt; omega⟩ then q - 1 else q + 1)

private theorem localWeight_pos {q : ℝ} (hq : 1 < q) (m : ℕ) (p : Bool)
    (x : Fin (2 * m - 1) → Bool) (k : Fin (2 * m - 1)) (b : Bool) :
    0 < localWeight q m p x k b :=
  mul_pos (edge_weight_pos hq _) (edge_weight_pos hq _)

/-- Changing one free coordinate changes only its two incident edges. -/
private theorem openSpinWeight_update (q : ℝ) {m : ℕ} {p : Bool} (x : Fin (2 * m - 1) → Bool)
    (k : Fin (2 * m - 1)) (b : Bool) :
    openSpinWeight q m p (Function.update x k b) * localWeight q m p x k (x k) =
      openSpinWeight q m p x * localWeight q m p x k b := by
  classical
  have hk := k.isLt
  let jL : Fin (2 * m) := ⟨k.val, by omega⟩
  let jR : Fin (2 * m) := ⟨k.val + 1, by omega⟩
  have hRL : jR ≠ jL := by simp [jL, jR, Fin.ext_iff]
  have hsplit (y : Fin (2 * m - 1) → Bool) : openSpinWeight q m p y =
      (if pinnedSpins m p y jL.castSucc ^^ pinnedSpins m p y jL.succ then q - 1 else q + 1) *
        (if pinnedSpins m p y jR.castSucc ^^ pinnedSpins m p y jR.succ then q - 1 else q + 1) *
        ∏ j ∈ (Finset.univ.erase jL).erase jR,
          (if pinnedSpins m p y j.castSucc ^^ pinnedSpins m p y j.succ then q - 1 else q + 1) := by
    unfold openSpinWeight
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ jL),
      ← Finset.mul_prod_erase _ _ (Finset.mem_erase.2 ⟨hRL, Finset.mem_univ jR⟩), mul_assoc]
  have hrest : (∏ j ∈ (Finset.univ.erase jL).erase jR,
      (if pinnedSpins m p (Function.update x k b) j.castSucc ^^
        pinnedSpins m p (Function.update x k b) j.succ then q - 1 else q + 1)) =
      ∏ j ∈ (Finset.univ.erase jL).erase jR,
        (if pinnedSpins m p x j.castSucc ^^ pinnedSpins m p x j.succ then q - 1 else q + 1) := by
    apply Finset.prod_congr rfl
    intro j hj
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, ne_eq, jL, jR, Fin.ext_iff] at hj
    rw [pinnedSpins_update_of_ne _ _ _ _ (by simp only [Fin.val_castSucc]; omega),
      pinnedSpins_update_of_ne _ _ _ _ (by simp only [Fin.val_succ]; omega)]
  have hL : jL.castSucc = ⟨k.val, by omega⟩ := rfl
  have hM : jL.succ = ⟨k.val + 1, by omega⟩ := rfl
  have hM' : jR.castSucc = ⟨k.val + 1, by omega⟩ := rfl
  have hR : jR.succ = ⟨k.val + 2, by omega⟩ := rfl
  rw [hsplit, hsplit, hrest, hL, hM, hM', hR, pinnedSpins_succ, pinnedSpins_succ,
    pinnedSpins_update_of_ne _ _ _ _ (by simp),
    pinnedSpins_update_of_ne _ _ _ _ (by simp only; omega), Function.update_self]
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
theorem openSpinWeight_pos {q : ℝ} (hq : 1 < q) (m : ℕ) (p : Bool)
    (y : Fin (2 * m - 1) → Bool) : 0 < openSpinWeight q m p y := by
  unfold openSpinWeight
  exact Finset.prod_pos fun j _ => edge_weight_pos hq _

/-- Flipping one free coordinate changes two edges, so its odds ratio is at most
`((q+1)/(q-1))^2`. -/
theorem openSpinWeight_flip_le {q : ℝ} (hq : 1 < q) (m : ℕ) (p : Bool)
    (y : Fin (2 * m - 1) → Bool) (k : Fin (2 * m - 1)) :
    openSpinWeight q m p (Function.update y k (!(y k))) ≤
      ((q + 1) / (q - 1)) ^ 2 * openSpinWeight q m p y := by
  have hK : 0 ≤ (q + 1) / (q - 1) := div_nonneg (by linarith) (by linarith)
  have hloc : localWeight q m p y k (!(y k)) ≤
      ((q + 1) / (q - 1)) ^ 2 * localWeight q m p y k (y k) := by
    unfold localWeight
    calc
      _ ≤ ((q + 1) / (q - 1) *
            (if pinnedSpins m p y ⟨k.val, by have := k.isLt; omega⟩ ^^ y k
              then q - 1 else q + 1)) *
          ((q + 1) / (q - 1) *
            (if y k ^^ pinnedSpins m p y ⟨k.val + 2, by have := k.isLt; omega⟩
              then q - 1 else q + 1)) :=
        mul_le_mul (edge_weight_ratio hq _ _) (edge_weight_ratio hq _ _)
          (edge_weight_pos hq _).le (mul_nonneg hK (edge_weight_pos hq _).le)
      _ = _ := by ring
  refine le_of_mul_le_mul_right ?_ (localWeight_pos hq m p y k (y k))
  rw [openSpinWeight_update]
  calc
    _ ≤ openSpinWeight q m p y * (((q + 1) / (q - 1)) ^ 2 * localWeight q m p y k (y k)) :=
      mul_le_mul_of_nonneg_left hloc (openSpinWeight_pos hq m p y).le
    _ = _ := by ring

/-- Each open layer has unit column sums. -/
theorem sum_openSpinLayer (ρ : ℝ) (m : ℕ) (p phase : Bool) (x : Fin (2 * m - 1) → Bool) :
    ∑ y, openSpinLayer ρ m p phase y x = 1 := by
  classical
  simp only [openSpinLayer, Matrix.of_apply]
  rw [← Fintype.prod_sum (fun (k : Fin (2 * m - 1)) (b : Bool) => if k.val.bodd = phase then
    copyRefresh ρ (pinnedSpins m p x ⟨k.val, by have := k.isLt; omega⟩)
      (pinnedSpins m p x ⟨k.val + 2, by have := k.isLt; omega⟩) b
    else if b = x k then 1 else 0)]
  apply Finset.prod_eq_one
  intro k _
  split_ifs
  · exact sum_copyRefresh _ _ _
  · simp

/-- Exchanging the values of non-adjacent free coordinates: the weight times the
local weights of the new values is symmetric. -/
private theorem openSpinWeight_mul_prod_swap (q : ℝ) (m : ℕ) (p phase : Bool)
    (T : Finset (Fin (2 * m - 1))) (hT : ∀ k ∈ T, k.val.bodd = phase)
    (x y : Fin (2 * m - 1) → Bool) (hxy : ∀ k ∉ T, x k = y k) :
    openSpinWeight q m p x * ∏ k ∈ T, localWeight q m p x k (y k) =
      openSpinWeight q m p y * ∏ k ∈ T, localWeight q m p x k (x k) := by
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
      rw [pinnedSpins_update_of_ne _ _ _ _ h1, pinnedSpins_update_of_ne _ _ _ _ h2]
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
    have hone := openSpinWeight_update q (p := p) x a (y a)
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    calc
      _ = (openSpinWeight q m p x * localWeight q m p x a (y a)) *
          ∏ k ∈ T, localWeight q m p x k (y k) := by ring
      _ = localWeight q m p x a (x a) *
          (openSpinWeight q m p x' * ∏ k ∈ T, localWeight q m p x k (y k)) := by
        rw [← hone]
        ring
      _ = _ := by
        rw [hih]
        ring

/-- Each open layer satisfies detailed balance for the pinned law. -/
theorem openSpinLayer_detailedBalance {q : ℝ} (hq : 1 < q) (m : ℕ) (p phase : Bool)
    (y x : Fin (2 * m - 1) → Bool) :
    openSpinWeight q m p x * openSpinLayer (2 * q / (q ^ 2 + 1)) m p phase y x =
      openSpinWeight q m p y * openSpinLayer (2 * q / (q ^ 2 + 1)) m p phase x y := by
  classical
  by_cases hfix : ∀ k : Fin (2 * m - 1), k.val.bodd ≠ phase → y k = x k
  · have hnb (k : Fin (2 * m - 1)) (hk : k.val.bodd = phase) (j : Fin (2 * m + 1))
        (hj : j.val = k.val ∨ j.val = k.val + 2) :
        pinnedSpins m p y j = pinnedSpins m p x j := by
      apply pinnedSpins_congr
      intro i hi
      apply hfix i
      rw [← hk]
      rcases hj with hj | hj
      · exact bodd_ne_of_succ_eq (hi.trans hj)
      · exact (bodd_ne_of_succ_eq (show k.val + 1 = i.val by omega)).symm
    let A := Finset.univ.filter fun k : Fin (2 * m - 1) => k.val.bodd = phase
    have hyx : openSpinLayer (2 * q / (q ^ 2 + 1)) m p phase y x =
        ∏ k ∈ A, localWeight q m p x k (y k) / ∑ a, localWeight q m p x k a := by
      rw [Finset.prod_filter]
      simp only [openSpinLayer, Matrix.of_apply]
      apply Finset.prod_congr rfl
      intro k _
      by_cases hk : k.val.bodd = phase
      · rw [ite_eq_left hk, ite_eq_left hk]
        exact copyRefresh_eq_spinConditional hq _ _ _
      · rw [ite_eq_right hk, ite_eq_right hk, ite_eq_left (hfix k hk)]
    have hxy : openSpinLayer (2 * q / (q ^ 2 + 1)) m p phase x y =
        ∏ k ∈ A, localWeight q m p x k (x k) / ∑ a, localWeight q m p x k a := by
      rw [Finset.prod_filter]
      simp only [openSpinLayer, Matrix.of_apply]
      apply Finset.prod_congr rfl
      intro k _
      by_cases hk : k.val.bodd = phase
      · rw [ite_eq_left hk, ite_eq_left hk, hnb k hk _ (Or.inl rfl), hnb k hk _ (Or.inr rfl)]
        exact copyRefresh_eq_spinConditional hq _ _ _
      · rw [ite_eq_right hk, ite_eq_right hk, ite_eq_left (hfix k hk).symm]
    rw [hyx, hxy, Finset.prod_div_distrib, Finset.prod_div_distrib, mul_div_assoc',
      mul_div_assoc', openSpinWeight_mul_prod_swap q m p phase A (by simp [A]) x y
        (by simpa [A] using fun k hk => (hfix k hk).symm)]
  · push Not at hfix
    obtain ⟨k, hk, hne⟩ := hfix
    have h1 : openSpinLayer (2 * q / (q ^ 2 + 1)) m p phase y x = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hk, hne])
    have h2 : openSpinLayer (2 * q / (q ^ 2 + 1)) m p phase x y = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hk, Ne.symm hne])
    rw [h1, h2, mul_zero, mul_zero]

/-- The unnormalized pinned weight is stationary under either open layer. -/
private theorem sum_openSpinLayer_mul_weight {q : ℝ} (hq : 1 < q) (m : ℕ) (p phase : Bool)
    (y : Fin (2 * m - 1) → Bool) :
    (∑ x, openSpinLayer (2 * q / (q ^ 2 + 1)) m p phase y x * openSpinWeight q m p x) =
      openSpinWeight q m p y := by
  calc
    _ = ∑ x, openSpinWeight q m p y * openSpinLayer (2 * q / (q ^ 2 + 1)) m p phase x y := by
      apply Finset.sum_congr rfl
      intro x _
      rw [mul_comm, openSpinLayer_detailedBalance hq]
    _ = _ := by rw [← Finset.mul_sum, sum_openSpinLayer, mul_one]

/-- The normalized pinned law is stationary under either open layer. -/
theorem openSpinLayer_stationary {q : ℝ} (hq : 1 < q) (m : ℕ) (p phase : Bool)
    (y : Fin (2 * m - 1) → Bool) :
    (∑ x, openSpinLayer (2 * q / (q ^ 2 + 1)) m p phase y x *
      (openSpinWeight q m p x / ∑ z, openSpinWeight q m p z)) =
      openSpinWeight q m p y / ∑ z, openSpinWeight q m p z := by
  simp_rw [← mul_div_assoc, ← Finset.sum_div, sum_openSpinLayer_mul_weight hq]

/-! ### Exact sampling of an open layer -/

/-- Whether a copy choice at `k` names a free neighbor (`some true` is the right
neighbor). Copying a pinned end retains no ancestry. -/
def openRetain (m : ℕ) (k : Fin (2 * m - 1)) : Option Bool → Bool
  | none => false
  | some false => k.val ≠ 0
  | some true => k.val + 2 < 2 * m

/-- The chosen free neighbor of `k`; a choice without a free neighbor points to a
neighbor of the opposite parity. -/
def openParent (m : ℕ) (k : Fin (2 * m - 1)) (c : Option Bool) : Fin (2 * m - 1) :=
  if h : (c = some true ∨ k.val = 0) ∧ k.val + 2 < 2 * m then ⟨k.val + 1, by omega⟩
  else ⟨k.val - 1, by have := k.isLt; omega⟩

/-- The law of the fresh bit: fair, except that a copy of a pinned end takes its value. -/
noncomputable def openFreshWeight (m : ℕ) (p : Bool) (k : Fin (2 * m - 1)) :
    Option Bool → Bool → ℝ
  | none, _ => 1 / 2
  | some false, f => if k.val = 0 then (if f = false then 1 else 0) else 1 / 2
  | some true, f => if k.val + 2 < 2 * m then 1 / 2 else (if f = p then 1 else 0)

/-- The weight of one coordinate's sample: a copy choice and a fresh bit. -/
noncomputable def openSampleWeight (ρ : ℝ) (m : ℕ) (p : Bool) (k : Fin (2 * m - 1))
    (a : Option Bool × Bool) : ℝ :=
  copyChoiceWeight ρ a.1 * openFreshWeight m p k a.1 a.2

/-- One sampled open layer, as a partial copy map. -/
def openStep (m : ℕ) (phase : Bool) (a : Fin (2 * m - 1) → Option Bool × Bool)
    (z : Fin (2 * m - 1) → Bool) : Fin (2 * m - 1) → Bool :=
  partialCopyStep (Finset.univ.filter fun k : Fin (2 * m - 1) => k.val.bodd = phase)
    (fun k a => openRetain m k a.1) (fun g k => openParent m k (g k).1) a (fun k => (a k).2) z

/-- For `m ≥ 2`, the chosen neighbor has the opposite parity. -/
theorem openParent_bodd {m : ℕ} (hm : 2 ≤ m) (k : Fin (2 * m - 1)) (c : Option Bool) :
    (openParent m k c).val.bodd = !k.val.bodd := by
  unfold openParent
  split_ifs with h
  · simp [Nat.bodd_succ]
  · have hk0 : k.val ≠ 0 := fun h0 => h ⟨Or.inr h0, by omega⟩
    obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hk0
    simp [hj, Nat.bodd_succ]

/-- For every copy choice, the fresh-bit law of a coordinate is normalized. -/
theorem sum_openFreshWeight (m : ℕ) (p : Bool) (k : Fin (2 * m - 1)) (c : Option Bool) :
    ∑ f, openFreshWeight m p k c f = 1 := by
  rcases c with _ | _ | _ <;> simp only [openFreshWeight] <;> (try split_ifs) <;> simp

private theorem openSampleWeight_nonneg {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (m : ℕ)
    (p : Bool) (k : Fin (2 * m - 1)) (a : Option Bool × Bool) :
    0 ≤ openSampleWeight ρ m p k a := by
  refine mul_nonneg (copyChoiceWeight_nonneg hρ hρ1 _) ?_
  rcases a with ⟨_ | _ | _, f⟩ <;> simp only [openFreshWeight] <;> (try split_ifs) <;> norm_num

private theorem sum_openSampleWeight (ρ : ℝ) (m : ℕ) (p : Bool) (k : Fin (2 * m - 1)) :
    ∑ a, openSampleWeight ρ m p k a = 1 := by
  simp only [openSampleWeight, Fintype.sum_prod_type, ← Finset.mul_sum, sum_openFreshWeight,
    mul_one, sum_copyChoiceWeight]

/-- A coordinate retains its ancestry with probability `ρ`, or `ρ/2` next to a pinned end. -/
private theorem openSampleWeight_retained_le {ρ : ℝ} (hρ : 0 ≤ ρ) (m : ℕ) (p : Bool)
    (k : Fin (2 * m - 1)) :
    ∑ a, openSampleWeight ρ m p k a * (if openRetain m k a.1 then 1 else 0) ≤ ρ := by
  have hc (c : Option Bool) : ∑ f, openSampleWeight ρ m p k (c, f) *
      (if openRetain m k c then 1 else 0) =
      copyChoiceWeight ρ c * (if openRetain m k c then 1 else 0) := by
    simp only [openSampleWeight]
    rw [← Finset.sum_mul, ← Finset.mul_sum, sum_openFreshWeight, mul_one]
  calc
    _ = ∑ c, copyChoiceWeight ρ c * (if openRetain m k c then 1 else 0) := by
      rw [Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun c _ => hc c
    _ ≤ ρ := by
      simp only [Fintype.sum_option, Fintype.sum_bool, openRetain, copyChoiceWeight,
        Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq]
      split_ifs <;> linarith

/-- One active coordinate of the sampler has the copy/refresh law. -/
private theorem openSample_coord_law (ρ : ℝ) (m : ℕ) (p : Bool) (x : Fin (2 * m - 1) → Bool)
    (k : Fin (2 * m - 1)) (b : Bool) :
    (∑ a : Option Bool × Bool, openSampleWeight ρ m p k a *
      (if (if openRetain m k a.1 then x (openParent m k a.1) else a.2) = b then 1 else 0)) =
      copyRefresh ρ (pinnedSpins m p x ⟨k.val, by have := k.isLt; omega⟩)
        (pinnedSpins m p x ⟨k.val + 2, by have := k.isLt; omega⟩) b := by
  have hk := k.isLt
  let S : Option Bool → ℝ := fun c => ∑ f, openFreshWeight m p k c f *
    (if (if openRetain m k c then x (openParent m k c) else f) = b then 1 else 0)
  have hsum : (∑ a : Option Bool × Bool, openSampleWeight ρ m p k a *
      (if (if openRetain m k a.1 then x (openParent m k a.1) else a.2) = b then 1 else 0)) =
      ∑ c, copyChoiceWeight ρ c * S c := by
    rw [Fintype.sum_prod_type]
    simp only [S, openSampleWeight, Finset.mul_sum, mul_assoc]
  have hnone : S none = 1 / 2 := by
    cases b <;> simp [S, openFreshWeight, openRetain]
  have hleft : S (some false) = if b = pinnedSpins m p x ⟨k.val, by omega⟩ then 1 else 0 := by
    by_cases h0 : k.val = 0
    · have hP : pinnedSpins m p x ⟨k.val, by omega⟩ = false := by simp [pinnedSpins, h0]
      rw [hP]
      cases b <;> simp [S, openFreshWeight, openRetain, h0]
    · have hP : pinnedSpins m p x ⟨k.val, by omega⟩ = x ⟨k.val - 1, by omega⟩ :=
        pinnedSpins_of_ne x _ h0 (by simp only; omega)
      have hpar : openParent m k (some false) = ⟨k.val - 1, by omega⟩ := by
        simp [openParent, h0]
      have hret : openRetain m k (some false) = true := by simp [openRetain, h0]
      rw [hP]
      simp only [S, hret, hpar, ↓reduceIte, openFreshWeight, h0, Fintype.sum_bool]
      by_cases hb : x ⟨k.val - 1, by omega⟩ = b
      · norm_num [hb]
      · simp [hb, Ne.symm hb]
  have hright : S (some true) =
      if b = pinnedSpins m p x ⟨k.val + 2, by omega⟩ then 1 else 0 := by
    by_cases h2 : k.val + 2 < 2 * m
    · have hP : pinnedSpins m p x ⟨k.val + 2, by omega⟩ = x ⟨k.val + 1, by omega⟩ :=
        pinnedSpins_of_ne x _ (by simp) (by simp only; omega)
      have hpar : openParent m k (some true) = ⟨k.val + 1, by omega⟩ := by
        simp [openParent, h2]
      have hret : openRetain m k (some true) = true := by simp [openRetain, h2]
      rw [hP]
      simp only [S, hret, hpar, ↓reduceIte, openFreshWeight, h2, Fintype.sum_bool]
      by_cases hb : x ⟨k.val + 1, by omega⟩ = b
      · norm_num [hb]
      · simp [hb, Ne.symm hb]
    · have hm0 : m ≠ 0 := by omega
      have hP : pinnedSpins m p x ⟨k.val + 2, by omega⟩ = p := by
        simp [pinnedSpins, show k.val + 2 = 2 * m by omega, hm0]
      rw [hP]
      cases b <;> cases p <;> simp [S, openFreshWeight, openRetain, h2]
  rw [hsum, Fintype.sum_option, Fintype.sum_bool, hnone, hleft, hright]
  simp only [copyChoiceWeight, copyRefresh]
  split_ifs <;> ring

/-- The finite sampler has exactly the open-layer law. -/
theorem openStep_law (ρ : ℝ) (m : ℕ) (p phase : Bool) :
    (Matrix.of fun y x => ∑ a : Fin (2 * m - 1) → Option Bool × Bool,
      (∏ k, openSampleWeight ρ m p k (a k)) *
        (if openStep m phase a x = y then 1 else 0)) = openSpinLayer ρ m p phase := by
  classical
  ext y x
  simp only [Matrix.of_apply, openSpinLayer]
  have hind (a : Fin (2 * m - 1) → Option Bool × Bool) :
      (if openStep m phase a x = y then (1 : ℝ) else 0) =
        ∏ k, if (if k.val.bodd = phase then
          (if openRetain m k (a k).1 then x (openParent m k (a k).1) else (a k).2)
          else x k) = y k then 1 else 0 := by
    rw [Fintype.prod_boole]
    simp [openStep, partialCopyStep, funext_iff]
  simp_rw [hind, ← Finset.prod_mul_distrib]
  refine (Fintype.prod_sum (fun (k : Fin (2 * m - 1)) (a : Option Bool × Bool) =>
    openSampleWeight ρ m p k a * if (if k.val.bodd = phase then
      (if openRetain m k a.1 then x (openParent m k a.1) else a.2) else x k) = y k
      then 1 else 0)).symm.trans ?_
  apply Finset.prod_congr rfl
  intro k _
  by_cases hk : k.val.bodd = phase
  · simp only [hk, ↓reduceIte]
    exact openSample_coord_law ρ m p x k (y k)
  · simp only [hk, ↓reduceIte]
    rw [← Finset.sum_mul, sum_openSampleWeight, one_mul]
    simp [eq_comm]

private theorem sum_ite_dirac {N : Type*} [Fintype N] [DecidableEq N] (P : N → Prop)
    [DecidablePred P] (n₀ : N) :
    (∑ n, if P n then (if n = n₀ then (1 : ℝ) else 0) else 0) = if P n₀ then 1 else 0 := by
  rw [Finset.sum_eq_single n₀] <;> simp_all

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

/-- Away from `m = 1`, every active coordinate has a free neighbor, and the
general partial copy/refresh bound applies with the actual exponent. -/
private theorem openSpinLayers_chiSquared_le_card {q : ℝ} (hq : 1 < q) {m : ℕ} (hm : m ≠ 1)
    (p lastPhase : Bool) (h : ℕ) (x : Fin (2 * m - 1) → Bool) :
    chiSquared (fun y =>
      (List.ofFn fun t : Fin (h + 1) =>
        openSpinLayer (2 * q / (q ^ 2 + 1)) m p (lastPhase ^^ t.val.bodd)).prod y x)
      (fun z => openSpinWeight q m p z / ∑ a, openSpinWeight q m p a) ≤
        (1 + ((q + 1) / (q - 1)) ^ 2 * (2 * q / (q ^ 2 + 1)) ^ h) ^
          (Finset.univ.filter fun k : Fin (2 * m - 1) => k.val.bodd = lastPhase)ᶜ.card - 1 := by
  classical
  have hρ0 : 0 ≤ 2 * q / (q ^ 2 + 1) := div_nonneg (by linarith) (by positivity)
  have hρ1 : 2 * q / (q ^ 2 + 1) ≤ 1 :=
    (div_le_one (by positivity)).2 (by nlinarith [sq_nonneg (q - 1)])
  have hS : 0 < ∑ a, openSpinWeight q m p a :=
    Finset.sum_pos (fun a _ => openSpinWeight_pos hq m p a) Finset.univ_nonempty
  have hstep (t : ℕ) (y : Fin (2 * m - 1) → Bool) :
      (∑ a : Fin (2 * m - 1) → Option Bool × Bool,
        (∏ k, openSampleWeight (2 * q / (q ^ 2 + 1)) m p k (a k)) *
          ∑ z, (openSpinWeight q m p z / ∑ a, openSpinWeight q m p a) *
            (if openStep m (lastPhase ^^ t.bodd) a z = y then 1 else 0)) =
        openSpinWeight q m p y / ∑ a, openSpinWeight q m p a := by
    rw [← openSpinLayer_stationary hq m p (lastPhase ^^ t.bodd) y, ← openStep_law]
    simp only [Matrix.of_apply, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro z _
    apply Finset.sum_congr rfl
    intro a _
    ring
  have hrep (y : Fin (2 * m - 1) → Bool) :
      (∑ g : Fin (h + 1) → Fin (2 * m - 1) → Option Bool × Bool,
        (∏ t, ∏ k, openSampleWeight (2 * q / (q ^ 2 + 1)) m p k (g t k)) *
          (if (List.ofFn fun t : Fin (h + 1) =>
            openStep m (lastPhase ^^ t.val.bodd) (g t)).foldr (fun f z => f z) x = y
          then 1 else 0)) =
        (List.ofFn fun t : Fin (h + 1) =>
          openSpinLayer (2 * q / (q ^ 2 + 1)) m p (lastPhase ^^ t.val.bodd)).prod y x := by
    refine (finite_random_maps_kernel
      (fun _ a => ∏ k, openSampleWeight (2 * q / (q ^ 2 + 1)) m p k (a k))
      (fun t => openStep m (lastPhase ^^ t.bodd)) (h + 1) y x).trans ?_
    simp only [openStep_law]
  refine Eq.trans_le ?_ (chiSquared_partialCopyProcess_le
    (fun k (a : Option Bool × Bool) => openSampleWeight (2 * q / (q ^ 2 + 1)) m p k a)
    (fun k (a : Option Bool × Bool) => openRetain m k a.1)
    (fun t => Finset.univ.filter fun k : Fin (2 * m - 1) => k.val.bodd = (lastPhase ^^ t.bodd))
    (fun _ g k => openParent m k (g k).1) ?_ ?_
    (Finset.univ.filter fun k : Fin (2 * m - 1) => k.val.bodd = lastPhase)ᶜ.card ?_ h
    (fun g n => if n = fun t k => (g t k).2 then 1 else 0)
    (fun z => openSpinWeight q m p z / ∑ a, openSpinWeight q m p a) x
    (2 * q / (q ^ 2 + 1)) (((q + 1) / (q - 1)) ^ 2)
    (fun k a => openSampleWeight_nonneg hρ0 hρ1 m p k a)
    (fun k => sum_openSampleWeight _ m p k)
    (fun k => openSampleWeight_retained_le hρ0 m p k) hρ0 (sq_nonneg _) ?_ ?_
    (fun z => div_nonneg (openSpinWeight_pos hq m p z).le hS.le) ?_ ?_ ?_)
  · congr 1
    funext y
    rw [← hrep y]
    apply Finset.sum_congr rfl
    intro g _
    congr 1
    rw [sum_ite_dirac]
    rfl
  · intro t
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl, Nat.bodd_succ]
    cases lastPhase <;> cases t.bodd <;> cases k.val.bodd <;> simp
  · intro t g i hi
    have hm2 : 2 ≤ m := by have := i.isLt; omega
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl] at hi ⊢
    rw [openParent_bodd hm2, hi]
    cases lastPhase <;> cases t.bodd <;> simp
  · simp
  · intro g n
    split_ifs <;> norm_num
  · intro g
    simp
  · rw [← Finset.sum_div, div_self hS.ne']
  · intro z i
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (openSpinWeight_flip_le hq m p z i) hS.le
  · intro y
    refine Eq.trans ?_ (finite_random_maps_stationary
      (fun _ a => ∏ k, openSampleWeight (2 * q / (q ^ 2 + 1)) m p k (a k))
      (fun t => openStep m (lastPhase ^^ t.bodd))
      (fun z => openSpinWeight q m p z / ∑ a, openSpinWeight q m p a) hstep (h + 1) y)
    apply Finset.sum_congr rfl
    intro g _
    congr 1
    apply Finset.sum_congr rfl
    intro z _
    congr 1
    rw [sum_ite_dirac]
    rfl

private theorem chiSquared_self {X : Type*} [Fintype X] (ν : X → ℝ) (hν : ∀ z, 0 < ν z)
    (hsum : ∑ z, ν z = 1) : chiSquared ν ν = 0 := by
  unfold chiSquared
  rw [Finset.sum_congr rfl fun z _ => by rw [sq, mul_div_assoc, div_self (hν z).ne', mul_one],
    hsum, sub_self]

/-- With `m = 1` the single free coordinate sits between the two pinned ends: the
refresh layer samples the pinned law exactly and the other layer is the identity. -/
private theorem openSpinLayers_chiSquared_le_one {q : ℝ} (hq : 1 < q) (p lastPhase : Bool)
    (h : ℕ) (x : Fin (2 * 1 - 1) → Bool) :
    chiSquared (fun y =>
      (List.ofFn fun t : Fin (h + 1) =>
        openSpinLayer (2 * q / (q ^ 2 + 1)) 1 p (lastPhase ^^ t.val.bodd)).prod y x)
      (fun z => openSpinWeight q 1 p z / ∑ a, openSpinWeight q 1 p a) ≤
        (1 + ((q + 1) / (q - 1)) ^ 2 * (2 * q / (q ^ 2 + 1)) ^ h) ^ 1 - 1 := by
  classical
  have hρ0 : 0 ≤ 2 * q / (q ^ 2 + 1) := div_nonneg (by linarith) (by positivity)
  have hρ1 : 2 * q / (q ^ 2 + 1) ≤ 1 :=
    (div_le_one (by positivity)).2 (by nlinarith [sq_nonneg (q - 1)])
  have hS : 0 < ∑ a, openSpinWeight q 1 p a :=
    Finset.sum_pos (fun a _ => openSpinWeight_pos hq 1 p a) Finset.univ_nonempty
  have hπ (z : Fin (2 * 1 - 1) → Bool) :
      0 < openSpinWeight q 1 p z / ∑ a, openSpinWeight q 1 p a :=
    div_pos (openSpinWeight_pos hq 1 p z) hS
  have hπsum : ∑ z, openSpinWeight q 1 p z / ∑ a, openSpinWeight q 1 p a = 1 := by
    rw [← Finset.sum_div, div_self hS.ne']
  have hbound : 0 ≤ (1 + ((q + 1) / (q - 1)) ^ 2 * (2 * q / (q ^ 2 + 1)) ^ h) ^ 1 - 1 := by
    rw [pow_one, add_sub_cancel_left]
    exact mul_nonneg (sq_nonneg _) (pow_nonneg hρ0 _)
  have hstoch (b : Bool) : openSpinLayer (2 * q / (q ^ 2 + 1)) 1 p b ∈
      Matrix.colStochastic ℝ (Fin (2 * 1 - 1) → Bool) := by
    refine Matrix.mem_colStochastic_iff_sum.2 ⟨fun y z => ?_, sum_openSpinLayer _ 1 p b⟩
    simp only [openSpinLayer, Matrix.of_apply]
    apply Finset.prod_nonneg
    intro k _
    split_ifs
    · exact copyRefresh_nonneg hρ0 hρ1 _ _ _
    · exact zero_le_one
    · exact le_rfl
  have hofFn (n : ℕ) (b : Fin n → Bool) :
      (List.ofFn fun t => openSpinLayer (2 * q / (q ^ 2 + 1)) 1 p (b t)).prod ∈
        Matrix.colStochastic ℝ (Fin (2 * 1 - 1) → Bool) := by
    apply list_prod_mem
    intro M hM
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hM
    exact hstoch _
  have hid : openSpinLayer (2 * q / (q ^ 2 + 1)) 1 p true = 1 := by
    ext y z
    have hk (k : Fin (2 * 1 - 1)) : k.val.bodd = false := by simp
    simp only [openSpinLayer, Matrix.of_apply, hk, Bool.false_eq_true, ↓reduceIte,
      Matrix.one_apply]
    rw [Fintype.prod_boole]
    simp [funext_iff]
  have hconst (y z z' : Fin (2 * 1 - 1) → Bool) :
      openSpinLayer (2 * q / (q ^ 2 + 1)) 1 p false y z =
        openSpinLayer (2 * q / (q ^ 2 + 1)) 1 p false y z' := by
    simp only [openSpinLayer, Matrix.of_apply]
    apply Finset.prod_congr rfl
    intro k _
    have hk0 : k.val = 0 := by have := k.isLt; omega
    have hb : k.val.bodd = false := by simp
    rw [ite_eq_left hb, ite_eq_left hb,
      pinnedSpins_congr (x := z) (y := z') ⟨k.val, by omega⟩
        (fun i hi => by simp only at hi; omega),
      pinnedSpins_congr (x := z) (y := z') ⟨k.val + 2, by omega⟩
        (fun i hi => by have := i.isLt; simp only at hi; omega)]
  have hfill (y z : Fin (2 * 1 - 1) → Bool) :
      openSpinLayer (2 * q / (q ^ 2 + 1)) 1 p false y z =
        openSpinWeight q 1 p y / ∑ a, openSpinWeight q 1 p a := by
    rw [← openSpinLayer_stationary hq 1 p false y,
      Finset.sum_congr rfl fun x _ => by rw [hconst y x z], ← Finset.mul_sum, hπsum, mul_one]
  have hcol (R : Matrix (Fin (2 * 1 - 1) → Bool) (Fin (2 * 1 - 1) → Bool) ℝ)
      (hR : R ∈ Matrix.colStochastic ℝ (Fin (2 * 1 - 1) → Bool)) :
      (fun y => (openSpinLayer (2 * q / (q ^ 2 + 1)) 1 p false * R) y x) =
        fun z => openSpinWeight q 1 p z / ∑ a, openSpinWeight q 1 p a := by
    funext y
    rw [Matrix.mul_apply]
    simp_rw [hfill y]
    rw [← Finset.mul_sum, Matrix.sum_col_of_mem_colStochastic hR, mul_one]
  rw [List.ofFn_succ, List.prod_cons]
  cases lastPhase with
  | false =>
    simp only [Fin.val_zero, Nat.bodd_zero, Bool.xor_false]
    rw [hcol _ (hofFn _ _), chiSquared_self _ hπ hπsum]
    exact hbound
  | true =>
    simp only [Fin.val_zero, Nat.bodd_zero, Bool.xor_false, hid, one_mul]
    cases h with
    | zero =>
      simp only [List.ofFn_zero, List.prod_nil, Matrix.one_apply]
      rw [chiSquared_pointMass]
      have hinv := inv_le_pow_of_boolean_flip
        (fun z => openSpinWeight q 1 p z / ∑ a, openSpinWeight q 1 p a)
        (fun z => (hπ z).le) hπsum (((q + 1) / (q - 1)) ^ 2) (sq_nonneg _)
        (fun z i => by
          rw [← mul_div_assoc]
          exact div_le_div_of_nonneg_right (openSpinWeight_flip_le hq 1 p z i) hS.le) x
      simp only [Fintype.card_fin] at hinv
      simp only [pow_zero, mul_one, pow_one]
      linarith
    | succ h =>
      rw [List.ofFn_succ, List.prod_cons]
      simp only [Fin.val_succ, Fin.val_zero, zero_add, Nat.bodd_one, Bool.xor_true,
        Bool.not_true]
      rw [hcol _ (hofFn _ _), chiSquared_self _ hπ hπsum]
      exact hbound

/-- Mixing of the pinned chain: `h+1` alternating open layers bring every point
mass within χ² divergence `(1 + c r^h)^m - 1` of the pinned law, with
`r = 2q/(q^2+1)` and `c = ((q+1)/(q-1))^2`. -/
theorem openSpinLayers_chiSquared_le {q : ℝ} (hq : 1 < q) (m : ℕ) (p lastPhase : Bool)
    (h : ℕ) (x : Fin (2 * m - 1) → Bool) :
    chiSquared (fun y =>
      (List.ofFn fun t : Fin (h + 1) =>
        openSpinLayer (2 * q / (q ^ 2 + 1)) m p (lastPhase ^^ t.val.bodd)).prod y x)
      (fun z => openSpinWeight q m p z / ∑ a, openSpinWeight q m p a) ≤
        (1 + ((q + 1) / (q - 1)) ^ 2 * (2 * q / (q ^ 2 + 1)) ^ h) ^ m - 1 := by
  rcases eq_or_ne m 1 with rfl | hm
  · exact openSpinLayers_chiSquared_le_one hq p lastPhase h x
  · refine (openSpinLayers_chiSquared_le_card hq hm p lastPhase h x).trans ?_
    have hρ0 : 0 ≤ 2 * q / (q ^ 2 + 1) := div_nonneg (by linarith) (by positivity)
    apply sub_le_sub_right
    apply pow_le_pow_right₀
      (le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (pow_nonneg hρ0 _)))
    apply card_le_of_bodd_eq _ (!lastPhase)
    intro k hk
    simp only [Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and] at hk
    cases lastPhase <;> simpa using hk

end SchurWeyl.BrickworkDesign
