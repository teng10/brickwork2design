/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import BrickworkDesign.Circuit.GateSectors
import BrickworkDesign.Circuit.OpenBrickwork
import BrickworkDesign.Spin.OpenSpin
import BrickworkDesign.Circuit.SectorDynamics

/-!
# Cumulative-parity coordinates of the open chain

The manuscript's change of variables `y_j = a_0 ⊕ ... ⊕ a_{j-1}` maps a bitstring
`a` of parity `p` to its cumulative parities, with the pinned ends `y_0 = 0` and
`y_{2m} = p`. Here it is used through its inverse `pinnedBits`, `a_i = y_i ⊕ y_{i+1}`.
In these coordinates a Haar gate on the sites `(k, k+1)` updates only `y_{k+1}`
(Lemma 5), an open layer is `openSpinLayer`, the chronological half-word is the
product of alternating open layers, and the Haar column is the pinned law.
-/

noncomputable section
open MeasureTheory
open scoped BigOperators Matrix
open SchurWeyl.Circuits
namespace SchurWeyl.BrickworkDesign

/-- The bitstring whose cumulative parities are the pinned coordinates,
`a_i = y_i ⊕ y_{i+1}`. On bitstrings of parity `p` this inverts the manuscript's
change of variables `y_j = a_0 ⊕ ... ⊕ a_{j-1}`. -/
def pinnedBits (m : ℕ) (p : Bool) (y : Fin (2 * m - 1) → Bool) : Fin (2 * m) → Bool :=
  fun i => pinnedSpins m p y i.castSucc ^^ pinnedSpins m p y i.succ

/-! ### Pinned coordinates and bitstrings -/

private theorem pinnedSpins_eq_of_free {m : ℕ} {p : Bool} {x y : Fin (2 * m - 1) → Bool}
    (j : Fin (2 * m + 1)) (h : ∀ i : Fin (2 * m - 1), i.val + 1 = j.val → x i = y i) :
    pinnedSpins m p x j = pinnedSpins m p y j := by
  unfold pinnedSpins
  split_ifs with h0 hn
  · rfl
  · rfl
  · exact h _ (by simp only; omega)

private theorem pinnedSpins_add_one {m : ℕ} (p : Bool) (y : Fin (2 * m - 1) → Bool)
    (k : Fin (2 * m - 1)) :
    pinnedSpins m p y ⟨k.val + 1, by have := k.isLt; omega⟩ = y k := by
  have := k.isLt
  unfold pinnedSpins
  rw [dite_eq_right (by simp), dite_eq_right (by simp only; omega)]
  rfl

private theorem pinnedSpins_last {m : ℕ} (hm : 0 < m) (p : Bool) (y : Fin (2 * m - 1) → Bool) :
    pinnedSpins m p y (Fin.last (2 * m)) = p := by
  unfold pinnedSpins
  rw [dite_eq_right (by simp only [Fin.val_last]; omega), dite_eq_left (Fin.val_last _)]

/-- Distinct pinned coordinates give distinct bitstrings. -/
theorem pinnedBits_injective (m : ℕ) (p : Bool) : Function.Injective (pinnedBits m p) := by
  intro y y' hyy
  have key : ∀ j (hj : j < 2 * m + 1),
      pinnedSpins m p y ⟨j, hj⟩ = pinnedSpins m p y' ⟨j, hj⟩ := by
    intro j
    induction j with
    | zero => intro hj; rfl
    | succ j ih =>
      intro hj
      have h := congrFun hyy ⟨j, by omega⟩
      change (pinnedSpins m p y ⟨j, _⟩ ^^ pinnedSpins m p y ⟨j + 1, hj⟩) =
        (pinnedSpins m p y' ⟨j, _⟩ ^^ pinnedSpins m p y' ⟨j + 1, hj⟩) at h
      rw [ih (by omega)] at h
      exact Bool.xor_right_inj.mp h
  funext k
  have h := key (k.val + 1) (by have := k.isLt; omega)
  rwa [pinnedSpins_add_one, pinnedSpins_add_one] at h

private theorem sign_xor (a b : Bool) :
    (if (a ^^ b) then (-1 : ℂ) else 1) = (if a then -1 else 1) * (if b then -1 else 1) := by
  cases a <;> cases b <;> simp

/-- The bitstring of pinned coordinates has total parity `p`. -/
theorem parity_pinnedBits {m : ℕ} (hm : 0 < m) (p : Bool) (y : Fin (2 * m - 1) → Bool) :
    (∏ i, if pinnedBits m p y i then (-1 : ℂ) else 1) = if p then -1 else 1 := by
  let Z : ℕ → Bool := fun j => if h : j < 2 * m + 1 then pinnedSpins m p y ⟨j, h⟩ else false
  let s : Bool → ℂ := fun b => if b then -1 else 1
  have hs (b : Bool) : s b * s b = 1 := by cases b <;> simp [s]
  have hZ (i : Fin (2 * m)) : pinnedBits m p y i = (Z i.val ^^ Z (i.val + 1)) := by
    simp only [Z, dite_eq_left (show i.val < 2 * m + 1 by omega),
      dite_eq_left (show i.val + 1 < 2 * m + 1 by omega)]
    rfl
  have htel : ∀ N, ∏ n ∈ Finset.range N, s (Z n) * s (Z (n + 1)) = s (Z 0) * s (Z N) := by
    intro N
    induction N with
    | zero => simp [hs]
    | succ N ih =>
      rw [Finset.prod_range_succ, ih, mul_assoc, ← mul_assoc (s (Z N)), hs, one_mul]
  have h0 : Z 0 = false := by simp [Z, pinnedSpins]
  have hN : Z (2 * m) = p := by
    simp only [Z, dite_eq_left (show 2 * m < 2 * m + 1 by omega)]
    exact pinnedSpins_last hm p y
  simp_rw [hZ, sign_xor]
  rw [Fin.prod_univ_eq_prod_range (fun n => s (Z n) * s (Z (n + 1))), htel, h0, hN]
  simp [s]

/-- Cumulative parities of a bitstring. -/
private def cumParity {n : ℕ} (a : Fin n → Bool) : ℕ → Bool
  | 0 => false
  | j + 1 => cumParity a j ^^ (if h : j < n then a ⟨j, h⟩ else false)

/-- Every bitstring arises from its total parity and its cumulative parities. -/
theorem exists_pinnedBits {m : ℕ} (hm : 0 < m) (a : Fin (2 * m) → Bool) :
    ∃ p y, pinnedBits m p y = a := by
  refine ⟨cumParity a (2 * m), fun k => cumParity a (k.val + 1), ?_⟩
  have hY (j : Fin (2 * m + 1)) :
      pinnedSpins m (cumParity a (2 * m)) (fun k => cumParity a (k.val + 1)) j =
        cumParity a j.val := by
    by_cases hn : j = Fin.last (2 * m)
    · rw [hn, pinnedSpins_last hm, Fin.val_last]
    unfold pinnedSpins
    split_ifs with h0 hn'
    · rw [h0]; rfl
    · exact absurd (Fin.ext hn') hn
    · simp only
      congr 1
      omega
  funext i
  change (pinnedSpins m _ _ i.castSucc ^^ pinnedSpins m _ _ i.succ) = a i
  rw [hY, hY, Fin.val_succ, cumParity, dite_eq_left i.isLt]
  simp


/-- A bitstring of parity `p` is the bitstring of its pinned coordinates. -/
private theorem mem_range_pinnedBits {m : ℕ} (hm : 0 < m) {p : Bool} {c : Fin (2 * m) → Bool}
    (hc : (∏ i, if c i then (-1 : ℂ) else 1) = if p then -1 else 1) :
    c ∈ Set.range (pinnedBits m p) := by
  obtain ⟨p', y, rfl⟩ := exists_pinnedBits hm c
  rw [parity_pinnedBits hm] at hc
  have hp : p' = p := by revert hc; cases p <;> cases p' <;> norm_num
  exact ⟨y, hp ▸ rfl⟩

/-- A sum supported on the bitstrings of parity `p` is a sum over pinned coordinates. -/
private theorem sum_eq_sum_pinnedBits {M : Type*} [AddCommMonoid M] {m : ℕ} (hm : 0 < m)
    (p : Bool) (f : (Fin (2 * m) → Bool) → M)
    (hf : ∀ c, (∏ i, if c i then (-1 : ℂ) else 1) ≠ (if p then -1 else 1) → f c = 0) :
    ∑ c, f c = ∑ y, f (pinnedBits m p y) :=
  (Fintype.sum_of_injective (pinnedBits m p) (pinnedBits_injective m p) _ f
    (fun c hc => hf c fun h => hc (mem_range_pinnedBits hm h)) fun _ => rfl).symm

/-! ### Lemma 5 -/

private theorem gamma_eq_copyRefresh (q : ℕ) (L R c d : Bool) :
    (if ((L ^^ c) ^^ (c ^^ R)) = ((L ^^ d) ^^ (d ^^ R)) then
      if (L ^^ c) = (c ^^ R) then
        ((q : ℂ) + if (L ^^ c) then -1 else 1) ^ 2 / (2 * ((q : ℂ) ^ 2 + 1))
      else 1 / 2
    else 0) = ((copyRefresh (2 * (q : ℝ) / ((q : ℝ) ^ 2 + 1)) L R c : ℝ) : ℂ) := by
  have hR : (q : ℝ) ^ 2 + 1 ≠ 0 := by positivity
  have hC : (q : ℂ) ^ 2 + 1 ≠ 0 := by exact_mod_cast hR
  cases L <;> cases R <;> cases c <;> cases d <;>
    simp [copyRefresh] <;> field_simp <;> ring


/-- One Haar gate on the sites `(k, k+1)`, when the neighbors `y_k` and `y_{k+2}` agree. -/
private theorem gamma_pinned {q m : ℕ} (hq : 2 ≤ q) (e : Fin 2 ↪ Fin (2 * m))
    (k : Fin (2 * m - 1)) (h0 : (e 0).val = k.val) (h1 : (e 1).val = k.val + 1) (p : Bool)
    (y x : Fin (2 * m - 1) → Bool)
    (hL : pinnedSpins m p y ⟨k.val, by have := k.isLt; omega⟩ =
      pinnedSpins m p x ⟨k.val, by have := k.isLt; omega⟩)
    (hR : pinnedSpins m p y ⟨k.val + 2, by have := k.isLt; omega⟩ =
      pinnedSpins m p x ⟨k.val + 2, by have := k.isLt; omega⟩) :
    twoCopySectorKernel q (momentOp 2 (haarProb (q ^ 2)))
        (pinnedBits m p y ∘ e) (pinnedBits m p x ∘ e) =
      ((copyRefresh (2 * (q : ℝ) / ((q : ℝ) ^ 2 + 1))
        (pinnedSpins m p x ⟨k.val, by have := k.isLt; omega⟩)
        (pinnedSpins m p x ⟨k.val + 2, by have := k.isLt; omega⟩) (y k) : ℝ) : ℂ) := by
  have hk := k.isLt
  have he0 : e 0 = ⟨k.val, by omega⟩ := Fin.ext h0
  have he1 : e 1 = ⟨k.val + 1, by omega⟩ := Fin.ext h1
  have hb (z : Fin (2 * m - 1) → Bool) :
      (pinnedBits m p z ∘ e) 0 = (pinnedSpins m p z ⟨k.val, by omega⟩ ^^ z k) ∧
        (pinnedBits m p z ∘ e) 1 = (z k ^^ pinnedSpins m p z ⟨k.val + 2, by omega⟩) := by
    rw [Function.comp_apply, Function.comp_apply, he0, he1]
    exact ⟨congrArg _ (pinnedSpins_add_one p z k),
      congrArg (· ^^ _) (pinnedSpins_add_one p z k)⟩
  rw [twoCopySectorKernel_haar_two_sites hq, (hb y).1, (hb y).2, (hb x).1, (hb x).2, hL, hR]
  exact gamma_eq_copyRefresh q _ _ _ _


/-- Disjoint gates on the sites `(start g, start g + 1)`: when the pinned coordinates
agree away from the updated ones, the kernel is the product of the local updates. -/
private theorem kernel_pinned_of_fixed {q m len : ℕ} (hq : 2 ≤ q)
    (sites : Fin len → (Fin 2 ↪ Fin (2 * m)))
    (hdisj : Pairwise fun g h => Disjoint (Set.range (sites g)) (Set.range (sites h)))
    (start : Fin len → Fin (2 * m - 1))
    (h0 : ∀ g, (sites g 0).val = (start g).val) (h1 : ∀ g, (sites g 1).val = (start g).val + 1)
    (p : Bool) (y x : Fin (2 * m - 1) → Bool)
    (hfix : ∀ j : Fin (2 * m + 1), (∀ g, j.val ≠ (start g).val + 1) →
      pinnedSpins m p y j = pinnedSpins m p x j) :
    let Φ := fun block : Fin 2 ↪ Fin (2 * m) =>
      momentOp 2 ((haarProb (q ^ 2)).map (localGate q block))
    twoCopySectorKernel q (List.ofFn fun i => Φ (sites i)).prod
        (pinnedBits m p y) (pinnedBits m p x) =
      ((∏ g, copyRefresh (2 * (q : ℝ) / ((q : ℝ) ^ 2 + 1))
        (pinnedSpins m p x ⟨(start g).val, by have := (start g).isLt; omega⟩)
        (pinnedSpins m p x ⟨(start g).val + 2, by have := (start g).isLt; omega⟩)
        (y (start g)) : ℝ) : ℂ) := by
  dsimp only
  have hss : ∀ g g', (start g).val ≠ (start g').val + 1 := by
    intro g g' heq
    have hne : g ≠ g' := by
      rintro rfl
      omega
    exact Set.disjoint_left.mp (hdisj hne) ⟨0, rfl⟩ ⟨1, Fin.ext (by rw [h0, h1, heq])⟩
  have hidle : ∀ i, (∀ g, i ∉ Set.range (sites g)) →
      pinnedBits m p y i = pinnedBits m p x i := by
    intro i hi
    change (pinnedSpins m p y i.castSucc ^^ pinnedSpins m p y i.succ) =
      (pinnedSpins m p x i.castSucc ^^ pinnedSpins m p x i.succ)
    rw [hfix i.castSucc ?_, hfix i.succ ?_]
    · intro g h
      exact hi g ⟨0, Fin.ext (by simp only [Fin.val_succ] at h; rw [h0]; omega)⟩
    · intro g h
      exact hi g ⟨1, Fin.ext (by simp only [Fin.val_castSucc] at h; rw [h1]; omega)⟩
  rw [twoCopySectorKernel_prod_momentOp_disjoint hq sites hdisj, Complex.ofReal_prod,
    ite_eq_left hidle, mul_one]
  refine Finset.prod_congr rfl fun g _ =>
    gamma_pinned hq (sites g) (start g) (h0 g) (h1 g) p y x ?_ ?_
  · exact hfix _ fun g' => hss g g'
  · exact hfix _ fun g' h => hss g' g (by simp only at h; omega)

/-- A circuit kernel that agrees with a probability vector `R` on a set `F` containing
the support of `R` agrees with it everywhere, by stochasticity. -/
private theorem re_kernel_pinned_eq {q m len : ℕ} (hq : 2 ≤ q) (hm : 0 < m)
    (sites : Fin len → (Fin 2 ↪ Fin (2 * m))) (p : Bool) (x : Fin (2 * m - 1) → Bool)
    (R : (Fin (2 * m - 1) → Bool) → ℝ) (F : (Fin (2 * m - 1) → Bool) → Prop)
    [DecidablePred F]
    (hR : ∑ y, R y = 1) (hRF : ∀ y, ¬F y → R y = 0) :
    let Φ := fun block : Fin 2 ↪ Fin (2 * m) =>
      momentOp 2 ((haarProb (q ^ 2)).map (localGate q block))
    (∀ y, F y → (twoCopySectorKernel q (List.ofFn fun i => Φ (sites i)).prod
      (pinnedBits m p y) (pinnedBits m p x)).re = R y) →
    ∀ y, (twoCopySectorKernel q (List.ofFn fun i => Φ (sites i)).prod (pinnedBits m p y)
      (pinnedBits m p x)).re = R y := by
  classical
  dsimp only
  intro hKF y
  have hst := twoCopySectorKernel_prod_momentOp_mem_colStochastic hq sites
  dsimp only at hst
  rw [Matrix.mem_colStochastic_iff_sum] at hst
  simp only [Matrix.of_apply] at hst
  let K : (Fin (2 * m - 1) → Bool) → ℝ := fun z =>
    (twoCopySectorKernel q (List.ofFn fun i =>
      momentOp 2 ((haarProb (q ^ 2)).map (localGate q (sites i)))).prod
        (pinnedBits m p z) (pinnedBits m p x)).re
  have hK1 : ∑ z, K z = 1 := by
    rw [← hst.2 (pinnedBits m p x), sum_eq_sum_pinnedBits hm p]
    intro c hc
    rw [twoCopySectorKernel_prod_momentOp_eq_zero_of_parity_ne q sites c _
      (by rwa [parity_pinnedBits hm]), Complex.zero_re]
  have hsplit : ∑ z, K z = 1 + ∑ z, if F z then 0 else K z := by
    rw [← hR, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun z _ => ?_
    by_cases hz : F z
    · simp [hz, hKF z hz, K]
    · simp [hz, hRF z hz]
  have hnn : ∀ z ∈ Finset.univ, 0 ≤ if F z then 0 else K z := fun z _ => by
    split_ifs
    exacts [le_rfl, hst.1 _ _]
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp
    (le_antisymm (by linarith) (Finset.sum_nonneg hnn)) y (Finset.mem_univ y)
  by_cases hy : F y
  · exact hKF y hy
  · rw [hRF y hy]
    simpa [hy, K] using hzero

/-- Lemma 5: a Haar gate on the sites `(k, k+1)` changes only the cumulative
parity `y_{k+1}`. It refreshes it with probability `1 - r` and copies `y_k` or
`y_{k+2}` with probability `r/2` each, `r = 2q/(q^2+1)`. -/
theorem twoCopySectorKernel_gate_pinned {q m : ℕ} (hq : 2 ≤ q) (hm : 0 < m)
    (sites : Fin 2 ↪ Fin (2 * m)) (k : Fin (2 * m - 1))
    (h0 : (sites 0).val = k.val) (h1 : (sites 1).val = k.val + 1) (p : Bool)
    (y x : Fin (2 * m - 1) → Bool) :
    (twoCopySectorKernel q (momentOp 2 ((haarProb (q ^ 2)).map (localGate q sites)))
      (pinnedBits m p y) (pinnedBits m p x)).re =
      copyRefresh (2 * (q : ℝ) / ((q : ℝ) ^ 2 + 1))
          (pinnedSpins m p x ⟨k.val, by have := k.isLt; omega⟩)
          (pinnedSpins m p x ⟨k.val + 2, by have := k.isLt; omega⟩) (y k) *
        ∏ k' : Fin (2 * m - 1), if k' = k then 1 else if y k' = x k' then 1 else 0 := by
  classical
  have hone : momentOp 2 ((haarProb (q ^ 2)).map (localGate q sites)) =
      (List.ofFn fun _ : Fin 1 =>
        momentOp 2 ((haarProb (q ^ 2)).map (localGate q sites))).prod := by
    rw [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one]
  rw [hone]
  refine re_kernel_pinned_eq hq hm (fun _ : Fin 1 => sites) p x (fun z =>
    copyRefresh (2 * (q : ℝ) / ((q : ℝ) ^ 2 + 1))
      (pinnedSpins m p x ⟨k.val, by have := k.isLt; omega⟩)
      (pinnedSpins m p x ⟨k.val + 2, by have := k.isLt; omega⟩) (z k) *
    ∏ k' : Fin (2 * m - 1), if k' = k then 1 else if z k' = x k' then 1 else 0)
    (fun z => ∀ k', k' ≠ k → z k' = x k') ?_ ?_ ?_ y
  · have hfac (z : Fin (2 * m - 1) → Bool) :
        copyRefresh (2 * (q : ℝ) / ((q : ℝ) ^ 2 + 1))
            (pinnedSpins m p x ⟨k.val, by have := k.isLt; omega⟩)
            (pinnedSpins m p x ⟨k.val + 2, by have := k.isLt; omega⟩) (z k) *
          (∏ k' : Fin (2 * m - 1), if k' = k then 1 else if z k' = x k' then 1 else 0) =
        ∏ k' : Fin (2 * m - 1), if k' = k then copyRefresh (2 * (q : ℝ) / ((q : ℝ) ^ 2 + 1))
            (pinnedSpins m p x ⟨k.val, by have := k.isLt; omega⟩)
            (pinnedSpins m p x ⟨k.val + 2, by have := k.isLt; omega⟩) (z k')
          else if z k' = x k' then 1 else 0 := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k),
        ← Finset.mul_prod_erase _ _ (Finset.mem_univ k), ite_eq_left rfl, ite_eq_left rfl,
        one_mul]
      congr 1
      refine Finset.prod_congr rfl fun k' hk' => ?_
      rw [ite_eq_right (Finset.ne_of_mem_erase hk'), ite_eq_right (Finset.ne_of_mem_erase hk')]
    simp_rw [hfac]
    rw [← Fintype.prod_sum (fun (k' : Fin (2 * m - 1)) (b : Bool) =>
      if k' = k then copyRefresh (2 * (q : ℝ) / ((q : ℝ) ^ 2 + 1))
        (pinnedSpins m p x ⟨k.val, by have := k.isLt; omega⟩)
        (pinnedSpins m p x ⟨k.val + 2, by have := k.isLt; omega⟩) b
      else if b = x k' then 1 else 0)]
    refine Finset.prod_eq_one fun k' _ => ?_
    split_ifs
    · exact sum_copyRefresh _ _ _
    · simp
  · intro z hz
    push Not at hz
    obtain ⟨k', hk', hne⟩ := hz
    rw [Finset.prod_eq_zero (Finset.mem_univ k') (by simp [hk', hne]), mul_zero]
  · intro z hz
    have hdisj : Pairwise fun g h : Fin 1 => Disjoint (Set.range ((fun _ : Fin 1 => sites) g))
        (Set.range ((fun _ : Fin 1 => sites) h)) :=
      fun g h hgh => absurd (Subsingleton.elim g h) hgh
    rw [kernel_pinned_of_fixed hq _ hdisj (fun _ => k) (fun _ => h0) (fun _ => h1) p z x,
      Complex.ofReal_re, Fin.prod_univ_one, Finset.prod_eq_one, mul_one]
    · intro k' _
      split_ifs with h1' h2'
      · rfl
      · rfl
      · exact absurd (hz k' h1') h2'
    · intro j hj
      refine pinnedSpins_eq_of_free j fun i hi => hz i fun h => hj 0 ?_
      rw [← hi, h]


/-! ### Open layers -/

private theorem finRotate_val {N : ℕ} (i : Fin N) (h : i.val + 1 < N) :
    (finRotate N i).val = i.val + 1 := by
  cases N with
  | zero => exact i.elim0
  | succ n =>
    refine coe_finRotate_of_ne_last fun hi => ?_
    rw [hi, Fin.val_last] at h
    omega

/-- Gate `g` of open layer `t` acts on the sites `2g + t % 2` and `2g + t % 2 + 1`. -/
private theorem openLayer_val (m t : ℕ) (g : Fin (if t % 2 = 0 then m else m - 1))
    (c : Fin 2) : (openLayer m t g c).val = 2 * g.val + t % 2 + c.val := by
  have hg := g.isLt
  have hc := c.isLt
  unfold openLayer ringPairs
  simp only [Function.Embedding.trans_apply, Function.Embedding.sectR_apply,
    Equiv.coe_toEmbedding, Equiv.trans_apply]
  rcases Nat.mod_two_eq_zero_or_one t with ht | ht
  · simp only [ht, pow_zero, Equiv.Perm.coe_one, id_eq, finCongr_apply, Fin.val_cast,
      finProdFinEquiv_apply_val, Fin.val_castLE]
    ring
  · have hg' : g.val < m - 1 := by split_ifs at hg <;> omega
    simp only [ht, pow_one]
    rw [finRotate_val _ (by
      simp only [finCongr_apply, Fin.val_cast, finProdFinEquiv_apply_val, Fin.val_castLE]
      omega)]
    simp only [finCongr_apply, Fin.val_cast, finProdFinEquiv_apply_val, Fin.val_castLE]
    ring

private theorem openLayer_start_lt {m t : ℕ} (g : Fin (if t % 2 = 0 then m else m - 1)) :
    2 * g.val + t % 2 < 2 * m - 1 := by
  have hg := g.isLt
  split_ifs at hg <;> omega

private theorem exists_openLayer_start {m t : ℕ} (k : Fin (2 * m - 1))
    (hk : k.val.bodd = t.bodd) :
    ∃ g : Fin (if t % 2 = 0 then m else m - 1), 2 * g.val + t % 2 = k.val := by
  have hk' := k.isLt
  have hmod : k.val % 2 = t % 2 := by
    rw [Nat.mod_two_of_bodd, Nat.mod_two_of_bodd, hk]
  refine ⟨⟨k.val / 2, ?_⟩, by simp only; omega⟩
  split_ifs <;> omega

private theorem bodd_openLayer_start (t g : ℕ) : (2 * g + t % 2).bodd = t.bodd := by
  rw [Nat.bodd_add, Nat.bodd_mul, Nat.mod_two_of_bodd t]
  cases t.bodd <;> rfl


/-- An open layer acts on cumulative parities as `openSpinLayer`: layer `t` updates
the coordinates `k` with `k.bodd = t.bodd`. -/
theorem twoCopySectorKernel_openLayer_pinned {q m : ℕ} (hq : 2 ≤ q) (hm : 0 < m)
    (t : ℕ) (p : Bool) (y x : Fin (2 * m - 1) → Bool) :
    let Φ := fun block : Fin 2 ↪ Fin (2 * m) =>
      momentOp 2 ((haarProb (q ^ 2)).map (localGate q block))
    (twoCopySectorKernel q (List.ofFn fun g => Φ (openLayer m t g)).prod
      (pinnedBits m p y) (pinnedBits m p x)).re =
      openSpinLayer (2 * (q : ℝ) / ((q : ℝ) ^ 2 + 1)) m p t.bodd y x := by
  classical
  dsimp only
  let start : Fin (if t % 2 = 0 then m else m - 1) → Fin (2 * m - 1) := fun g =>
    ⟨2 * g.val + t % 2, openLayer_start_lt g⟩
  refine re_kernel_pinned_eq hq hm (openLayer m t) p x
    (fun z => openSpinLayer (2 * (q : ℝ) / ((q : ℝ) ^ 2 + 1)) m p t.bodd z x)
    (fun z => ∀ k : Fin (2 * m - 1), k.val.bodd ≠ t.bodd → z k = x k)
    (sum_openSpinLayer _ m p _ x) ?_ ?_ y
  · intro z hz
    push Not at hz
    obtain ⟨k, hk, hne⟩ := hz
    exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hk, hne])
  · intro z hz
    rw [kernel_pinned_of_fixed hq _ (openLayer_pairwise_disjoint m t) start
      (fun g => by simp [start, openLayer_val]) (fun g => by simp [start, openLayer_val]) p z x,
      Complex.ofReal_re]
    · simp only [openSpinLayer, Matrix.of_apply]
      refine Fintype.prod_of_injective start (fun g g' h => Fin.ext (by
        simp only [start, Fin.mk.injEq] at h; omega)) _ _ (fun k hk => ?_) (fun g => ?_)
      · have hb : k.val.bodd ≠ t.bodd := fun hb => hk (by
          obtain ⟨g, hg⟩ := exists_openLayer_start k hb
          exact ⟨g, Fin.ext hg⟩)
        rw [ite_eq_right hb, ite_eq_left (hz k hb)]
      · rw [ite_eq_left (bodd_openLayer_start t g.val)]
    · intro j hj
      refine pinnedSpins_eq_of_free j fun i hi => hz i fun hb => ?_
      obtain ⟨g, hg⟩ := exists_openLayer_start i hb
      exact hj g (by simp only [start]; omega)


/-! ### The half-word -/

/-- The chronological open half-word acts on cumulative parities as the product of
alternating open layers; the last physical layer `h` is the leftmost factor. -/
theorem twoCopySectorKernel_openHalfWord_pinned {q m : ℕ} (hq : 2 ≤ q) (hm : 0 < m)
    (h : ℕ) (p : Bool) (y x : Fin (2 * m - 1) → Bool) :
    let Φ := fun block : Fin 2 ↪ Fin (2 * m) =>
      momentOp 2 ((haarProb (q ^ 2)).map (localGate q block))
    let circuit := fun depth : ℕ =>
      (List.ofFn fun t : Fin depth =>
        (List.ofFn fun g => Φ (openLayer m t.val g)).prod).prod
    (twoCopySectorKernel q (circuit (h + 1)).dual
      (pinnedBits m p y) (pinnedBits m p x)).re =
      (List.ofFn fun t : Fin (h + 1) =>
        openSpinLayer (2 * (q : ℝ) / ((q : ℝ) ^ 2 + 1)) m p
          (h.bodd ^^ t.val.bodd)).prod y x := by
  intro Φ circuit
  dsimp only [circuit, Φ]
  induction h generalizing y with
  | zero =>
    have hA : (circuit (0 + 1)).dual =
        (List.ofFn fun g => momentOp 2 ((haarProb (q ^ 2)).map
          (localGate q (openLayer m 0 g)))).prod := by
      dsimp only [circuit, Φ]
      have hs := openBrickworkMoment_succ q 2 m 0
      dsimp only at hs
      rw [hs, List.ofFn_zero, List.prod_nil, one_mul,
        dual_prod_momentOp_of_disjoint q 2 _ (openLayer_pairwise_disjoint m 0)]
    rw [hA, twoCopySectorKernel_openLayer_pinned hq hm]
    simp
  | succ h ih =>
    have hA : (circuit (h + 1 + 1)).dual =
        (List.ofFn fun g => momentOp 2 ((haarProb (q ^ 2)).map
          (localGate q (openLayer m (h + 1) g)))).prod *
          (circuit (h + 1)).dual := by
      dsimp only [circuit, Φ]
      have hs := openBrickworkMoment_succ q 2 m (h + 1)
      dsimp only at hs
      rw [hs, MatrixMap.dual_mul,
        dual_prod_momentOp_of_disjoint q 2 _ (openLayer_pairwise_disjoint m (h + 1))]
    have hre (a b : Fin (2 * m) → Bool) :
        twoCopySectorKernel q (circuit (h + 1)).dual a b =
          ((twoCopySectorKernel q (circuit (h + 1)).dual a b).re : ℂ) := by
      dsimp only [circuit, Φ]
      rw [openBrickworkMoment_dual q 2 m (h + 1)]
      exact twoCopySectorKernel_prod_momentOp_eq_re hq _ a b
    rw [hA, twoCopySectorKernel_mul_of_mem_span hq _ _ fun b => by
        rw [openBrickworkMoment_dual q 2 m (h + 1)]
        exact prod_momentOp_twoCopySector_mem_span hq _ b,
      Matrix.mul_apply, sum_eq_sum_pinnedBits hm p, Complex.re_sum, List.ofFn_succ,
      List.prod_cons, Matrix.mul_apply]
    · refine Finset.sum_congr rfl fun z _ => ?_
      rw [twoCopySectorKernel_prod_momentOp_eq_re hq _ (pinnedBits m p y), hre,
        ← Complex.ofReal_mul, Complex.ofReal_re, twoCopySectorKernel_openLayer_pinned hq hm, ih]
      simp only [Fin.val_zero, Nat.bodd_zero, Bool.xor_false, Fin.val_succ, Nat.bodd_succ,
        Bool.not_xor_not]
    · intro c hc
      rw [twoCopySectorKernel_prod_momentOp_eq_zero_of_parity_ne q _ _ c
        (by rwa [parity_pinnedBits hm, ne_comm]), zero_mul]

/-! ### The Haar column and the χ² transfer -/

/-- In cumulative parities the Haar column is the normalized pinned law `π̂`. -/
theorem twoCopySectorKernel_haarMoment_pinned {q m : ℕ} (hq : 2 ≤ q) (hm : 0 < m)
    (p : Bool) (y x : Fin (2 * m - 1) → Bool) :
    (twoCopySectorKernel q (momentOp 2 (haarProb (q ^ (2 * m))))
      (pinnedBits m p y) (pinnedBits m p x)).re =
      openSpinWeight (q : ℝ) m p y / ∑ z, openSpinWeight (q : ℝ) m p z := by
  classical
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hC : (∏ _i : Fin (2 * m), (q : ℝ) / 2) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun _ _ => by positivity
  have hT (z : Fin (2 * m - 1) → Bool) :
      (∏ i, ((q : ℝ) * (q + if pinnedBits m p z i then -1 else 1) / 2)) =
        (∏ _i : Fin (2 * m), (q : ℝ) / 2) * openSpinWeight (q : ℝ) m p z := by
    rw [openSpinWeight, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    change _ = _ * (if pinnedBits m p z i then _ - 1 else _ + 1)
    cases pinnedBits m p z i <;> simp <;> ring
  rw [twoCopySectorKernel_haarMoment_eq_parityWeight hq (by omega), ite_eq_left (by
    rw [parity_pinnedBits hm, parity_pinnedBits hm])]
  simp only [trace_twoCopySector_eq_ofReal]
  rw [← Complex.ofReal_sum, ← Complex.ofReal_div, Complex.ofReal_re, parity_pinnedBits hm,
    Finset.sum_filter, sum_eq_sum_pinnedBits hm p]
  · simp only [parity_pinnedBits hm, ite_true, hT]
    rw [← Finset.mul_sum, mul_div_mul_left _ _ hC]
  · intro c hc
    exact ite_eq_right hc

/-- The half-word χ² divergence of a physical input column equals the χ²
divergence of the pinned spin process from its cumulative parities. -/
theorem chiSquared_openHalfWord_eq {q m : ℕ} (hq : 2 ≤ q) (hm : 0 < m) (h : ℕ)
    (p : Bool) (x : Fin (2 * m - 1) → Bool) :
    let Φ := fun block : Fin 2 ↪ Fin (2 * m) =>
      momentOp 2 ((haarProb (q ^ 2)).map (localGate q block))
    let circuit := fun depth : ℕ =>
      (List.ofFn fun t : Fin depth =>
        (List.ofFn fun g => Φ (openLayer m t.val g)).prod).prod
    chiSquared
      (fun b => (twoCopySectorKernel q (circuit (h + 1)).dual
        b (pinnedBits m p x)).re)
      (fun b => (twoCopySectorKernel q (momentOp 2 (haarProb (q ^ (2 * m))))
        b (pinnedBits m p x)).re) =
    chiSquared
      (fun y => (List.ofFn fun t : Fin (h + 1) =>
        openSpinLayer (2 * (q : ℝ) / ((q : ℝ) ^ 2 + 1)) m p (h.bodd ^^ t.val.bodd)).prod y x)
      (fun z => openSpinWeight (q : ℝ) m p z / ∑ w, openSpinWeight (q : ℝ) m p w) := by
  intro Φ circuit
  dsimp only [circuit, Φ]
  unfold chiSquared
  rw [sum_eq_sum_pinnedBits hm p]
  · simp only [twoCopySectorKernel_openHalfWord_pinned hq hm,
      twoCopySectorKernel_haarMoment_pinned hq hm]
  · intro c hc
    dsimp only
    rw [twoCopySectorKernel_haarMoment hq (by omega), ite_eq_right (by
      rwa [parity_pinnedBits hm]), Complex.zero_re, div_zero]

end SchurWeyl.BrickworkDesign
