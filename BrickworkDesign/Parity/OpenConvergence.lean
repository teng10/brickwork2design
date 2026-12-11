/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import BrickworkDesign.Probability.GraphConvergence
import BrickworkDesign.Parity.OpenProcess

/-!
# Convergence of the Markov chain in the y basis

The open-chain updates admit the manuscript's decomposition into a random graph
`G` and fresh bits. Joint convexity and data processing reduce χ² to the inverse
stationary probability of the values on the ancestor set `A_G`. The one-bit flip
bound and the joint probabilities of being ancestors then give
`(1 + c r^h)^m - 1`.

This proof uses real `q > 1` and the matrices in cumulative parities; it needs no
circuit operators. It uses the transition law and stationary weights from
`OpenProcess` and the subset-counting estimate in `Probability.RandomGraph`.
-/

noncomputable section
namespace SchurWeyl.BrickworkDesign

open scoped BigOperators

/-! ### The open layers as a graph process -/

/-- Internal graph representation of the open chain. Only a retained free neighbor
is a parent; copying either fixed endpoint supplies a deterministic terminal value. -/
private theorem openCumulativeParityLayer_graph_representation {ρ : ℝ}
    (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (m : ℕ) (p lastPhase : Bool) :
    ∃ (A : ℕ → Finset (Fin (2 * m - 1)))
      (retain : Fin (2 * m - 1) → Option Bool → Bool)
      (par : Fin (2 * m - 1) → Option Bool → Fin (2 * m - 1))
      (f : Fin (2 * m - 1) → Option Bool → Bool → ℝ),
      (∀ t, A (t + 1) = (A t)ᶜ) ∧
      (∀ t i a, i ∈ A t → retain i a = true → par i a ∈ (A t)ᶜ) ∧
      (∀ i a b, 0 ≤ f i a b) ∧ (∀ i a, ∑ b, f i a b = 1) ∧
      (∀ τ, ∑ s, ∑ a, copyChoiceWeight ρ a *
        (if retain s a = true ∧ par s a = τ then 1 else 0) ≤ ρ) ∧
      (∀ t, (A t)ᶜ.card ≤ m) ∧
      (∀ t y x, openCumulativeParityLayer ρ m p (lastPhase ^^ t.bodd) y x =
        ∑ g : Fin (2 * m - 1) → Option Bool, (∏ i, copyChoiceWeight ρ (g i)) *
          ∑ ξ : Fin (2 * m - 1) → Bool, (∏ i, f i (g i) (ξ i)) *
            (if partialCopyStep (A t) retain (fun g i => par i (g i)) g ξ x = y then 1 else 0)) := by
  classical
  let A (t : ℕ) : Finset (Fin (2 * m - 1)) :=
    Finset.univ.filter fun k => k.val.bodd = (lastPhase ^^ t.bodd)
  let retain (k : Fin (2 * m - 1)) : Option Bool → Bool
    | none => false
    | some false => k.val ≠ 0
    | some true => k.val + 2 < 2 * m
  let par (k : Fin (2 * m - 1)) : Option Bool → Fin (2 * m - 1)
    | none => k
    | some false => if h : k.val = 0 then k else ⟨k.val - 1, by have := k.isLt; omega⟩
    | some true => if h : k.val + 2 < 2 * m then ⟨k.val + 1, by omega⟩ else k
  -- This is a terminal-value law. On the fresh branch its bit is always fair;
  -- a boundary-copy branch stores the fixed endpoint, with no input ancestor.
  let f (k : Fin (2 * m - 1)) : Option Bool → Bool → ℝ
    | none, _ => 1 / 2
    | some false, b => if k.val = 0 then (if b = false then 1 else 0) else 1 / 2
    | some true, b => if k.val + 2 < 2 * m then 1 / 2 else (if b = p then 1 else 0)
  have hleft (k : Fin (2 * m - 1)) (hk : k.val ≠ 0) :
      (par k (some false)).val = k.val - 1 := by simp [par, hk]
  have hright (k : Fin (2 * m - 1)) (hk : k.val + 2 < 2 * m) :
      (par k (some true)).val = k.val + 1 := by simp [par, hk]
  have hfsum (k : Fin (2 * m - 1)) (a : Option Bool) : ∑ b, f k a b = 1 := by
    rcases a with _ | _ | _ <;> simp only [f] <;> (try split_ifs) <;> simp
  refine ⟨A, retain, par, f, ?_, ?_, ?_, hfsum, ?_, ?_, ?_⟩
  · intro t
    ext k
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl,
      Nat.bodd_succ]
    cases lastPhase <;> cases t.bodd <;> cases k.val.bodd <;> simp
  · intro t k a hk ha
    simp only [A, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    rw [← hk]
    rcases a with _ | b
    · simp [retain] at ha
    · cases b
      · have hk0 : k.val ≠ 0 := by simpa [retain] using ha
        rw [hleft k hk0]
        obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hk0
        simp [hj, Nat.bodd_succ]
      · have hk2 : k.val + 2 < 2 * m := by simpa [retain] using ha
        rw [hright k hk2]
        simp [Nat.bodd_succ]
  · intro k a b
    rcases a with _ | _ | _ <;> simp only [f] <;> (try split_ifs) <;> norm_num
  · intro τ
    rw [Finset.sum_comm]
    refine (Finset.sum_le_sum fun a _ => ?_).trans_eq (sum_copyChoiceWeight_copy ρ)
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (copyChoiceWeight_nonneg hρ hρ1 a)
    rcases a with _ | b
    · simp [retain]
    · simp only [Option.isSome_some, ↓reduceIte]
      rw [Finset.sum_boole]
      refine Nat.cast_le_one.mpr (Finset.card_le_one.mpr fun s hs s' hs' => ?_)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs hs'
      obtain ⟨h1, h2⟩ := hs
      obtain ⟨h1', h2'⟩ := hs'
      have hval := congrArg Fin.val (h2.trans h2'.symm)
      cases b
      · simp only [retain, decide_eq_true_eq] at h1 h1'
        rw [hleft s h1, hleft s' h1'] at hval
        exact Fin.ext (by omega)
      · simp only [retain, decide_eq_true_eq] at h1 h1'
        rw [hright s h1, hright s' h1'] at hval
        exact Fin.ext (by omega)
  · intro t
    refine card_le_of_bodd_eq _ (!(lastPhase ^^ t.bodd)) fun k hk => ?_
    simp only [A, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and] at hk
    exact Bool.eq_not_iff.mpr hk
  · intro t y x
    have hcoord (k : Fin (2 * m - 1)) (b : Bool) :
        (∑ a, copyChoiceWeight ρ a * ∑ ξ, f k a ξ *
          (if (if retain k a then x (par k a) else ξ) = b then 1 else 0)) =
        neighborTransition ρ
          (extendCumulativeParities m p x ⟨k.val, by have := k.isLt; omega⟩)
          (extendCumulativeParities m p x ⟨k.val + 2, by have := k.isLt; omega⟩) b := by
      have hk := k.isLt
      let S : Option Bool → ℝ := fun a => ∑ ξ, f k a ξ *
        (if (if retain k a then x (par k a) else ξ) = b then 1 else 0)
      have hnone : S none = 1 / 2 := by cases b <;> simp [S, f, retain]
      have hL : S (some false) =
          if b = extendCumulativeParities m p x ⟨k.val, by omega⟩ then 1 else 0 := by
        by_cases h0 : k.val = 0
        · have hP : extendCumulativeParities m p x ⟨k.val, by omega⟩ = false := by
            simp [extendCumulativeParities, h0]
          rw [hP]
          cases b <;> simp [S, f, retain, h0]
        · have hP : extendCumulativeParities m p x ⟨k.val, by omega⟩ =
              x ⟨k.val - 1, by omega⟩ := by
            simp only [extendCumulativeParities, dite_eq_right h0,
              dite_eq_right (show k.val ≠ 2 * m by omega)]
          have hret : retain k (some false) = true := by simp [retain, h0]
          have hpar : par k (some false) = ⟨k.val - 1, by omega⟩ := by simp [par, h0]
          rw [hP]
          simp only [S, hret, hpar, ↓reduceIte, f, h0, Fintype.sum_bool]
          by_cases hb : x ⟨k.val - 1, by omega⟩ = b
          · norm_num [hb]
          · simp [hb, Ne.symm hb]
      have hR : S (some true) =
          if b = extendCumulativeParities m p x ⟨k.val + 2, by omega⟩ then 1 else 0 := by
        by_cases h2 : k.val + 2 < 2 * m
        · have hP : extendCumulativeParities m p x ⟨k.val + 2, by omega⟩ =
              x ⟨k.val + 1, by omega⟩ := by
            simp only [extendCumulativeParities, dite_eq_right (by omega : k.val + 2 ≠ 0),
              dite_eq_right (by omega : k.val + 2 ≠ 2 * m)]
            congr 1
          have hret : retain k (some true) = true := by simp [retain, h2]
          have hpar : par k (some true) = ⟨k.val + 1, by omega⟩ := by simp [par, h2]
          rw [hP]
          simp only [S, hret, hpar, ↓reduceIte, f, h2, Fintype.sum_bool]
          by_cases hb : x ⟨k.val + 1, by omega⟩ = b
          · norm_num [hb]
          · simp [hb, Ne.symm hb]
        · have hm0 : m ≠ 0 := by omega
          have hP : extendCumulativeParities m p x ⟨k.val + 2, by omega⟩ = p := by
            simp [extendCumulativeParities, show k.val + 2 = 2 * m by omega, hm0]
          rw [hP]
          cases b <;> cases p <;> simp [S, f, retain, h2]
      change (∑ a, copyChoiceWeight ρ a * S a) = _
      rw [neighborTransition_eq_sum_copyChoice]
      refine Finset.sum_congr rfl fun a _ => ?_
      rcases a with _ | a
      · rw [hnone]
        cases b <;> simp <;> ring
      · cases a
        · rw [hL]
          by_cases hb : b = extendCumulativeParities m p x ⟨k.val, by omega⟩
          · simp [hb]; ring
          · simp [hb, Ne.symm hb]
        · rw [hR]
          by_cases hb : b = extendCumulativeParities m p x ⟨k.val + 2, by omega⟩
          · simp [hb]; ring
          · simp [hb, Ne.symm hb]
    have hind (g : Fin (2 * m - 1) → Option Bool) (ξ : Fin (2 * m - 1) → Bool) :
        (if partialCopyStep (A t) retain (fun g i => par i (g i)) g ξ x = y then (1 : ℝ) else 0) =
          ∏ k, if (if k ∈ A t then (if retain k (g k) then x (par k (g k)) else ξ k)
            else x k) = y k then 1 else 0 := by
      rw [Fintype.prod_boole]
      simp [partialCopyStep, funext_iff]
    simp_rw [hind]
    symm
    calc
      _ = ∑ g : Fin (2 * m - 1) → Option Bool,
          ∏ k, copyChoiceWeight ρ (g k) * ∑ b, f k (g k) b *
            (if (if k ∈ A t then (if retain k (g k) then x (par k (g k)) else b)
              else x k) = y k then 1 else 0) := by
        refine Finset.sum_congr rfl fun g _ => ?_
        rw [Finset.prod_mul_distrib]
        congr 1
        simp_rw [← Finset.prod_mul_distrib]
        exact (Fintype.prod_sum (fun k (b : Bool) => f k (g k) b *
          (if (if k ∈ A t then (if retain k (g k) then x (par k (g k)) else b)
            else x k) = y k then 1 else 0))).symm
      _ = ∏ k, ∑ a, copyChoiceWeight ρ a * ∑ b, f k a b *
          (if (if k ∈ A t then (if retain k a then x (par k a) else b)
            else x k) = y k then 1 else 0) :=
        (Fintype.prod_sum (fun k a => copyChoiceWeight ρ a * ∑ b, f k a b *
          (if (if k ∈ A t then (if retain k a then x (par k a) else b)
            else x k) = y k then 1 else 0))).symm
      _ = openCumulativeParityLayer ρ m p (lastPhase ^^ t.bodd) y x := by
        apply Finset.prod_congr rfl
        intro k _
        by_cases hk : k.val.bodd = (lastPhase ^^ t.bodd)
        · simpa only [A, Finset.mem_filter, Finset.mem_univ, true_and, hk, ↓reduceIte] using hcoord k (y k)
        · simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, hk, ↓reduceIte,
            ← Finset.sum_mul, hfsum, one_mul, sum_copyChoiceWeight]
          simp only [eq_comm]

private theorem sum_list_prod_apply {X : Type*} [Fintype X] [DecidableEq X]
    (l : List (Matrix X X ℝ)) (hl : ∀ M ∈ l, ∀ x, ∑ y, M y x = 1) (x : X) :
    ∑ y, l.prod y x = 1 := by
  induction l generalizing x with
  | nil => simp [Matrix.one_apply]
  | cons M l ih =>
    simp only [List.prod_cons, Matrix.mul_apply]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, hl M (by simp), one_mul]
    exact ih (fun N hN => hl N (by simp [hN])) x

/-- The χ² divergence of the distribution after `h+1` layers from `π̂` is nonnegative. -/
theorem openCumulativeParityLayers_chiSquared_nonneg {q : ℝ} (hq : 1 < q) (m : ℕ) (p lastPhase : Bool)
    (h : ℕ) (x : Fin (2 * m - 1) → Bool) :
    0 ≤ chiSquared (fun y =>
      (List.ofFn fun t : Fin (h + 1) =>
        openCumulativeParityLayer (2 * q / (q ^ 2 + 1)) m p (lastPhase ^^ t.val.bodd)).prod y x)
      (fun z => openCumulativeParityWeight q m p z / ∑ a, openCumulativeParityWeight q m p a) := by
  have hS : 0 < ∑ a, openCumulativeParityWeight q m p a :=
    Finset.sum_pos (fun a _ => openCumulativeParityWeight_pos hq m p a) Finset.univ_nonempty
  have hπ (z : Fin (2 * m - 1) → Bool) : 0 < openCumulativeParityWeight q m p z / ∑ a, openCumulativeParityWeight q m p a :=
    div_pos (openCumulativeParityWeight_pos hq m p z) hS
  rw [chiSquared_eq_sum_sq _ _ hπ (sum_list_prod_apply _ (fun M hM => ?_) x)
    (by rw [← Finset.sum_div, div_self hS.ne'])]
  · exact Finset.sum_nonneg fun z _ => div_nonneg (sq_nonneg _) (hπ z).le
  · obtain ⟨t, rfl⟩ := List.mem_ofFn.mp hM
    exact sum_openCumulativeParityLayer _ m p _

/-- The estimate in main.tex: `h + 1` alternating open layers in cumulative parities
bring every point mass within χ² divergence `(1 + c r^h)^m - 1` of `π̂`,
with `r = 2q/(q^2+1)` and `c = ((q+1)/(q-1))^2`. -/
theorem openCumulativeParityLayers_chiSquared_le {q : ℝ} (hq : 1 < q) (m : ℕ)
    (p lastPhase : Bool) (h : ℕ) (x : Fin (2 * m - 1) → Bool) :
    chiSquared (fun y =>
      (List.ofFn fun t : Fin (h + 1) =>
        openCumulativeParityLayer (2 * q / (q ^ 2 + 1)) m p (lastPhase ^^ t.val.bodd)).prod y x)
      (fun z => openCumulativeParityWeight q m p z / ∑ a, openCumulativeParityWeight q m p a) ≤
        (1 + ((q + 1) / (q - 1)) ^ 2 * (2 * q / (q ^ 2 + 1)) ^ h) ^ m - 1 := by
  have hρ : 0 ≤ 2 * q / (q ^ 2 + 1) := div_nonneg (by linarith) (by positivity)
  have hρ1 : 2 * q / (q ^ 2 + 1) ≤ 1 :=
    (div_le_one (by positivity)).2 (by nlinarith [sq_nonneg (q - 1)])
  obtain ⟨A, retain, par, f, halt, hpar, hf, hfsum, hflow, hcard, hK⟩ :=
    openCumulativeParityLayer_graph_representation hρ hρ1 m p lastPhase
  have hS : 0 < ∑ a, openCumulativeParityWeight q m p a :=
    Finset.sum_pos (fun a _ => openCumulativeParityWeight_pos hq m p a) Finset.univ_nonempty
  refine chiSquared_layers_le_of_graphs
    (fun t => openCumulativeParityLayer (2 * q / (q ^ 2 + 1)) m p (lastPhase ^^ t.bodd))
    A retain par (fun _ a => copyChoiceWeight (2 * q / (q ^ 2 + 1)) a) f hK
    (fun _ a => copyChoiceWeight_nonneg hρ hρ1 a) (fun _ => sum_copyChoiceWeight _) hf hfsum
    (fun z => openCumulativeParityWeight q m p z / ∑ a, openCumulativeParityWeight q m p a)
    (fun z => div_pos (openCumulativeParityWeight_pos hq m p z) hS)
    (by rw [← Finset.sum_div, div_self hS.ne'])
    (fun _ => openCumulativeParityLayer_stationary hq m p _) _ (sq_nonneg _) ?_
    _ hρ halt hpar hflow m hcard h x
  intro z i
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (openCumulativeParityWeight_flip_le hq m p z i) hS.le

end SchurWeyl.BrickworkDesign
