/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Data.Nat.Choose.Sum
import BrickworkDesign.Probability.ChiSquared
import BrickworkDesign.Probability.FiniteProcess
import BrickworkDesign.Probability.PartialCopy

/-!
# Random graphs and ancestor bounds for partial copy processes

A graph fixes the copy/refresh choices of a Boolean process with `h + 1` layers.
The fresh-bit law may depend on the graph. Layer `0` is the last chronological layer,
so reverse ancestry starts with it.

* `graphAncestors` records the input coordinates reached by reverse ancestry.
* `graphKernel` averages the composed updates of a fixed graph over its fresh bits.
* `chiSquared_graphKernel_le` bounds the divergence by the input ancestor marginal,
  using data processing with support conditions.
* `graph_subset_ancestors_le` controls joint ancestry from the in-flow bound.
* `graph_choose_ancestors_le` and `graph_pow_ancestors_le` turn this subset bound into
  a binomial-moment bound.

These results are independent of the spin-chain geometry and circuit realization.
They implement the ancestor-marginal and ancestor-count arguments of `main.tex`.
-/

namespace SchurWeyl.BrickworkDesign

open scoped BigOperators

/-- The paper's ancestor set `A_G`: the input coordinates that reverse ancestry reaches
from the whole output of graph `G`. -/
def graphAncestors {I Ω : Type*} [Fintype I] [DecidableEq I] {h : ℕ} (A : ℕ → Finset I)
    (retain : I → Ω → Bool) (par : I → Ω → I) (G : Fin (h + 1) → I → Ω) : Finset I :=
  (List.ofFn fun t : Fin (h + 1) =>
    layerAncestors (A t) retain (fun g i => par i (g i)) (G t)).foldl (fun S f => f S)
      Finset.univ

/-- The paper's `Λ̂_G`, with rows indexed by outputs: the transition kernel of the fixed
graph `G` when only the fresh bits are random, with law `v`. Layer `0` is applied last. -/
noncomputable def graphKernel {I Ω : Type*} [Fintype I] [DecidableEq I] {h : ℕ}
    (A : ℕ → Finset I) (retain : I → Ω → Bool) (par : I → Ω → I)
    (v : (Fin (h + 1) → I → Bool) → ℝ) (G : Fin (h + 1) → I → Ω) (y x : I → Bool) : ℝ :=
  ∑ n, v n *
    if (List.ofFn fun t : Fin (h + 1) =>
        partialCopyStep (A t) retain (fun g i => par i (g i)) (G t) (n t)).foldr
          (fun f z => f z) x = y then 1 else 0

/-! ### Dependence on the ancestor marginal -/

/-- The fixed-graph kernel depends on its input only through the ancestors.
This is the paper's `Λ̂_G = Λ̂_G R_G`, for arbitrary auxiliary-bit weights. -/
theorem graphKernel_congr {I Ω : Type*} [Fintype I] [DecidableEq I] {h : ℕ}
    (A : ℕ → Finset I) (retain : I → Ω → Bool) (par : I → Ω → I)
    (v : (Fin (h + 1) → I → Bool) → ℝ) (G : Fin (h + 1) → I → Ω)
    (y : I → Bool) {z z' : I → Bool}
    (hz : ∀ i ∈ graphAncestors A retain par G, z i = z' i) :
    graphKernel A retain par v G y z = graphKernel A retain par v G y z' := by
  have hleft :
      (List.ofFn (fun t : Fin (h + 1) => t)).foldl (fun S (t : Fin (h + 1)) =>
        layerAncestors (A t) retain (fun g i => par i (g i)) (G t) S) Finset.univ =
      graphAncestors A retain par G := by
    simpa only [graphAncestors, List.map_ofFn, Function.comp_def] using
      (List.foldl_map (f := fun t : Fin (h + 1) =>
        layerAncestors (A t) retain (fun g i => par i (g i)) (G t)) (g := fun S f => f S)
        (l := List.ofFn fun t : Fin (h + 1) => t) (init := Finset.univ)).symm
  unfold graphKernel
  refine Finset.sum_congr rfl fun n _ => ?_
  have hright (z : I → Bool) :
      (List.ofFn (fun t : Fin (h + 1) => t)).foldr (fun (t : Fin (h + 1)) z =>
        partialCopyStep (A t) retain (fun g i => par i (g i)) (G t) (n t) z) z =
      (List.ofFn fun t : Fin (h + 1) =>
        partialCopyStep (A t) retain (fun g i => par i (g i)) (G t) (n t)).foldr
          (fun f z => f z) z := by
    simpa only [List.map_ofFn, Function.comp_def] using
      (List.foldr_map (f := fun t : Fin (h + 1) =>
        partialCopyStep (A t) retain (fun g i => par i (g i)) (G t) (n t))
        (g := fun f z => f z) (l := List.ofFn fun t : Fin (h + 1) => t) (init := z)).symm
  have hdep := partialCopy_fold_eqOn (fun t : Fin (h + 1) => A t) retain
    (fun _ g i => par i (g i)) G n (List.ofFn fun t : Fin (h + 1) => t)
    Finset.univ z z' (by simpa only [hleft] using hz)
  rw [← hright, ← hright, funext fun i => hdep i (Finset.mem_univ i)]

/-- The ancestor-marginal bound (`main.tex`, `lemma:upper_bound_ancestors`).
For a fixed graph `G`, the
output law of the point mass at `x` is within χ² divergence `1 / π_{A_G}(x) - 1` of the
output law of `π`, where `π_{A_G}(x)` is the `π`-mass of the inputs that agree with `x`
on the ancestors.

The proof is the paper's: the kernel factors through the ancestor marginal `R_G`, data
processing removes the kernel, and a point mass has χ² divergence
`1 / ν(a) - 1`. Data processing is used in its support form, because `R_G π` is
zero off the observed patterns and `Λ̂_G π` may vanish as well. -/
theorem chiSquared_graphKernel_le {I Ω : Type*} [Fintype I] [DecidableEq I] {h : ℕ}
    (A : ℕ → Finset I) (retain : I → Ω → Bool) (par : I → Ω → I)
    (v : (Fin (h + 1) → I → Bool) → ℝ) (G : Fin (h + 1) → I → Ω)
    (π : (I → Bool) → ℝ) (x : I → Bool)
    (hv : ∀ n, 0 ≤ v n) (hvsum : ∑ n, v n = 1) (hπ : ∀ z, 0 ≤ π z)
    (hx : 0 < ∑ z, if (fun i : graphAncestors A retain par G => z i.val) =
      (fun i => x i.val) then π z else 0) :
    chiSquared (fun y => graphKernel A retain par v G y x)
        (fun y => ∑ z, graphKernel A retain par v G y z * π z) ≤
      1 / (∑ z, if (fun i : graphAncestors A retain par G => z i.val) =
        (fun i => x i.val) then π z else 0) - 1 := by
  classical
  set S := graphAncestors A retain par G with hS
  let complete : (S → Bool) → I → Bool := fun a i => if hi : i ∈ S then a ⟨i, hi⟩ else false
  let K : (I → Bool) → (S → Bool) → ℝ := fun y a => graphKernel A retain par v G y (complete a)
  let ν : (S → Bool) → ℝ := fun a => ∑ z, if (fun i : S => z i.val) = a then π z else 0
  let μ : (S → Bool) → ℝ := fun a => if a = (fun i : S => x i.val) then 1 else 0
  have hK (z y : I → Bool) : K y (fun i : S => z i.val) = graphKernel A retain par v G y z := by
    apply graphKernel_congr
    intro i hi
    rw [← hS] at hi
    simp [complete, hi]
  have hKnonneg (y : I → Bool) (a : S → Bool) : 0 ≤ K y a :=
    Finset.sum_nonneg fun n _ => mul_nonneg (hv n) (by split_ifs <;> norm_num)
  have hKsum (a : S → Bool) : ∑ y, K y a = 1 := by
    simp only [K, graphKernel]
    rw [Finset.sum_comm]
    simpa using hvsum
  have hν (a : S → Bool) : 0 ≤ ν a :=
    Finset.sum_nonneg fun z _ => by split_ifs; exact hπ z; exact le_rfl
  have hsupport (a : S → Bool) (ha : ν a = 0) : μ a = 0 := by
    simp only [μ]
    split_ifs with h
    · subst h
      exact absurd ha (ne_of_gt hx)
    · rfl
  have hDPI := chiSquared_dataProcessing K μ ν hKnonneg hKsum hν hsupport
  rw [chiSquared_pointMass] at hDPI
  have h1 : (fun y => ∑ a, K y a * μ a) = fun y => graphKernel A retain par v G y x := by
    funext y
    simp only [μ, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    exact hK x y
  have h2 : (fun y => ∑ a, K y a * ν a) =
      fun y => ∑ z, graphKernel A retain par v G y z * π z := by
    funext y
    simp only [ν, Finset.mul_sum, mul_ite, mul_zero]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Finset.sum_ite_eq]
    simp [hK z y]
  rw [h1, h2] at hDPI
  exact hDPI

/-! ### Joint ancestry and binomial moments -/

/-- Retained coordinates of a layer have parents outside the layer, so a layer leaves its
ancestors outside its active set. -/
private theorem layerAncestors_subset_of_retained {I Ω : Type*} [Fintype I] [DecidableEq I]
    (A : Finset I) (retain : I → Ω → Bool) (par : I → Ω → I) (x : I → Ω) (S : Finset I)
    (hpar : ∀ i ∈ A, retain i (x i) = true → par i (x i) ∈ Aᶜ) :
    layerAncestors A retain (fun g i => par i (g i)) x S ⊆ Aᶜ := by
  intro j hj
  rcases Finset.mem_union.mp hj with hj | hj
  · exact Finset.mem_compl.mpr (Finset.mem_sdiff.mp hj).2
  · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
    obtain ⟨hiSA, hr⟩ := Finset.mem_filter.mp hi
    exact hpar i (Finset.mem_inter.mp hiSA).2 hr

/-- Reverse ancestry through the first chronological layer is the last step. -/
private theorem graphAncestors_snoc {I Ω : Type*} [Fintype I] [DecidableEq I] {h : ℕ}
    (A : ℕ → Finset I) (retain : I → Ω → Bool) (par : I → Ω → I)
    (G : Fin (h + 1) → I → Ω) (a : I → Ω) :
    graphAncestors A retain par (Fin.snoc G a : Fin (h + 2) → I → Ω) =
      layerAncestors (A (h + 1)) retain (fun g i => par i (g i)) a
        (graphAncestors A retain par G) := by
  rw [graphAncestors, List.ofFn_succ', List.concat_eq_append, List.foldl_concat]
  simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.val_last, Fin.val_castSucc]
  rfl

/-- Every ancestor set lies in the class `(A h)ᶜ` that the first chronological layer
leaves untouched. -/
theorem graphAncestors_subset_compl {I Ω : Type*} [Fintype I] [DecidableEq I] {h : ℕ}
    (A : ℕ → Finset I) (retain : I → Ω → Bool) (par : I → Ω → I)
    (hpar : ∀ t i a, i ∈ A t → retain i a = true → par i a ∈ (A t)ᶜ)
    (G : Fin (h + 1) → I → Ω) : graphAncestors A retain par G ⊆ (A h)ᶜ := by
  rw [graphAncestors, List.ofFn_succ', List.concat_eq_append, List.foldl_concat]
  simp only [Fin.val_last]
  exact layerAncestors_subset_of_retained (A h) retain par _ _ fun i hi hr => hpar h i _ hi hr

/-- If a set `T` of targets are all parents of retained coordinates of `S`, there is an
injective choice of children in `S`, one for each target. -/
private theorem subset_layer_le_sum {I Ω : Type*} [Fintype I] [DecidableEq I]
    (A : Finset I) (retain : I → Ω → Bool) (par : I → Ω → I) (x : I → Ω)
    (S T : Finset I) (hS : S ⊆ A) :
    (if T ⊆ layerAncestors A retain (fun g i => par i (g i)) x S then (1 : ℝ) else 0) ≤
      ∑ φ : T → I, (if Function.Injective φ then 1 else 0) *
        (∏ τ, if retain (φ τ) (x (φ τ)) = true ∧ par (φ τ) (x (φ τ)) = τ then (1 : ℝ) else 0) *
        (if Finset.univ.image φ ⊆ S then 1 else 0) := by
  classical
  have hnonneg (φ : T → I) : 0 ≤ (if Function.Injective φ then (1 : ℝ) else 0) *
      (∏ τ, if retain (φ τ) (x (φ τ)) = true ∧ par (φ τ) (x (φ τ)) = τ then (1 : ℝ) else 0) *
      (if Finset.univ.image φ ⊆ S then 1 else 0) :=
    mul_nonneg (mul_nonneg (by split_ifs <;> norm_num)
      (Finset.prod_nonneg fun τ _ => by split_ifs <;> norm_num)) (by split_ifs <;> norm_num)
  split_ifs with hT
  · have hmem (τ : T) : ∃ s, s ∈ S ∧ retain s (x s) = true ∧ par s (x s) = τ := by
      have hτ := hT τ.2
      rw [layerAncestors, Finset.mem_union] at hτ
      rcases hτ with h1 | h2
      · exact absurd (hS (Finset.mem_sdiff.mp h1).1) (Finset.mem_sdiff.mp h1).2
      · obtain ⟨s, hs, hsτ⟩ := Finset.mem_image.mp h2
        obtain ⟨hsSA, hr⟩ := Finset.mem_filter.mp hs
        exact ⟨s, (Finset.mem_inter.mp hsSA).1, hr, hsτ⟩
    choose φ hφS hφr hφp using hmem
    have hinj : Function.Injective φ := fun τ₁ τ₂ h =>
      Subtype.ext (by rw [← hφp τ₁, ← hφp τ₂, h])
    have himage : Finset.univ.image φ ⊆ S := by
      intro s hs
      obtain ⟨τ, -, rfl⟩ := Finset.mem_image.mp hs
      exact hφS τ
    have hprod : (∏ τ, if retain (φ τ) (x (φ τ)) = true ∧ par (φ τ) (x (φ τ)) = τ
        then (1 : ℝ) else 0) = 1 :=
      Finset.prod_eq_one fun τ _ => by simp [hφr τ, hφp τ]
    refine le_trans ?_ (Finset.single_le_sum (fun φ _ => hnonneg φ) (Finset.mem_univ φ))
    simp only [hinj, himage, hprod, ↓reduceIte, mul_one, le_refl]
  · exact Finset.sum_nonneg fun φ _ => hnonneg φ

/-- Distinct coordinates choose independently: a product of tests of the coordinates
`φ j`, for injective `φ`, has the product of the tests' expectations as its expectation. -/
private theorem sum_prod_comp_of_injective {I Ω J : Type*} [Fintype I] [DecidableEq I]
    [Fintype Ω] [Fintype J] (w : I → Ω → ℝ) (hwsum : ∀ i, ∑ a, w i a = 1)
    (φ : J → I) (hφ : Function.Injective φ) (f : J → Ω → ℝ) :
    (∑ x : I → Ω, (∏ i, w i (x i)) * ∏ j, f j (x (φ j))) =
      ∏ j, ∑ a, w (φ j) a * f j a := by
  classical
  have hfib (x : I → Ω) :
      ∏ j, f j (x (φ j)) = ∏ i, ∏ j ∈ Finset.univ.filter (fun j => φ j = i), f j (x i) := by
    rw [← Finset.prod_fiberwise Finset.univ φ (fun j => f j (x (φ j)))]
    refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j hj => ?_
    rw [(Finset.mem_filter.mp hj).2]
  simp_rw [hfib, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i a =>
    w i a * ∏ j ∈ Finset.univ.filter (fun j => φ j = i), f j a)]
  rw [← Finset.prod_fiberwise Finset.univ φ (fun j => ∑ a, w (φ j) a * f j a)]
  refine Finset.prod_congr rfl fun i _ => ?_
  have hone : ∀ j₁ ∈ Finset.univ.filter (fun j => φ j = i),
      ∀ j₂ ∈ Finset.univ.filter (fun j => φ j = i), j₁ = j₂ := fun j₁ h₁ j₂ h₂ =>
    hφ ((Finset.mem_filter.mp h₁).2.trans (Finset.mem_filter.mp h₂).2.symm)
  rcases (Finset.univ.filter fun j => φ j = i).eq_empty_or_nonempty with h0 | ⟨j, hj⟩
  · simp [h0, hwsum]
  · have h1 : Finset.univ.filter (fun j => φ j = i) = {j} :=
      Finset.eq_singleton_iff_unique_mem.mpr ⟨hj, fun j' hj' => hone j' hj' j hj⟩
    have hφj : φ j = i := (Finset.mem_filter.mp hj).2
    simp [h1, hφj]

/-- One reverse layer acting on active coordinates only: the targets `T` are all parents
of retained coordinates of `S` with probability at most the sum, over injective choices
of children in `S`, of the product of the edge probabilities. -/
private theorem layer_subset_prob_le {I Ω : Type*} [Fintype I] [DecidableEq I] [Fintype Ω]
    (A : Finset I) (retain : I → Ω → Bool) (par : I → Ω → I)
    (w : I → Ω → ℝ) (hw : ∀ i a, 0 ≤ w i a) (hwsum : ∀ i, ∑ a, w i a = 1)
    (S T : Finset I) (hS : S ⊆ A) :
    (∑ x : I → Ω, (∏ i, w i (x i)) *
      (if T ⊆ layerAncestors A retain (fun g i => par i (g i)) x S then 1 else 0)) ≤
      ∑ φ : T → I, (if Function.Injective φ then 1 else 0) *
        (∏ τ, ∑ a, w (φ τ) a * (if retain (φ τ) a = true ∧ par (φ τ) a = τ then 1 else 0)) *
        (if Finset.univ.image φ ⊆ S then 1 else 0) := by
  classical
  calc _ ≤ ∑ x : I → Ω, (∏ i, w i (x i)) * ∑ φ : T → I,
          (if Function.Injective φ then 1 else 0) *
          (∏ τ, if retain (φ τ) (x (φ τ)) = true ∧ par (φ τ) (x (φ τ)) = τ
            then (1 : ℝ) else 0) *
          (if Finset.univ.image φ ⊆ S then 1 else 0) :=
        Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
          (subset_layer_le_sum A retain par x S T hS)
          (Finset.prod_nonneg fun i _ => hw i (x i))
    _ = ∑ φ : T → I, (if Function.Injective φ then 1 else 0) *
          (∑ x : I → Ω, (∏ i, w i (x i)) *
            ∏ τ, if retain (φ τ) (x (φ τ)) = true ∧ par (φ τ) (x (φ τ)) = τ
              then (1 : ℝ) else 0) *
          (if Finset.univ.image φ ⊆ S then 1 else 0) := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun φ _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ => ?_
        ring
    _ = _ := by
        refine Finset.sum_congr rfl fun φ _ => ?_
        by_cases hφ : Function.Injective φ
        · rw [sum_prod_comp_of_injective w hwsum φ hφ
            (fun τ a => if retain (φ τ) a = true ∧ par (φ τ) a = τ then 1 else 0)]
        · simp only [hφ, ↓reduceIte, zero_mul]

/-- Split off the first chronological layer, which is the last reverse layer. -/
private theorem sum_layers_snoc {X : Type*} [Fintype X] (W : X → ℝ) (h : ℕ)
    (F : (Fin (h + 2) → X) → ℝ) :
    (∑ G : Fin (h + 2) → X, (∏ t, W (G t)) * F G) =
      ∑ G : Fin (h + 1) → X, (∏ t, W (G t)) * ∑ a, W a * F (Fin.snoc G a) := by
  rw [← (Fin.snocEquiv fun _ => X).sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun G _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [Fin.snocEquiv, Equiv.coe_fn_mk, Fin.prod_univ_castSucc, Fin.snoc_castSucc,
    Fin.snoc_last]
  ring

/-- The joint-ancestry estimate: `|T|` given coordinates are all ancestors
with probability at most `r^(|T| h)`. Here `r` bounds the in-flow, the total
probability that some coordinate copies a given parent. The bound holds although the
coordinates' ancestries are dependent: by induction over reverse layers, an injective
choice of children carries the targets one layer back, and distinct children choose
independently. -/
theorem graph_subset_ancestors_le {I Ω : Type*} [Fintype I] [DecidableEq I] [Fintype Ω]
    (A : ℕ → Finset I) (retain : I → Ω → Bool) (par : I → Ω → I) (w : I → Ω → ℝ) (r : ℝ)
    (halt : ∀ t, A (t + 1) = (A t)ᶜ)
    (hpar : ∀ t i a, i ∈ A t → retain i a = true → par i a ∈ (A t)ᶜ)
    (hw : ∀ i a, 0 ≤ w i a) (hwsum : ∀ i, ∑ a, w i a = 1) (hr : 0 ≤ r)
    (hflow : ∀ τ, ∑ s, ∑ a, w s a * (if retain s a = true ∧ par s a = τ then 1 else 0) ≤ r)
    (h : ℕ) (T : Finset I) :
    (∑ G : Fin (h + 1) → I → Ω, (∏ t, ∏ i, w i (G t i)) *
      (if T ⊆ graphAncestors A retain par G then 1 else 0)) ≤ r ^ (T.card * h) := by
  classical
  have hW {h' : ℕ} (G : Fin h' → I → Ω) : 0 ≤ ∏ t, ∏ i, w i (G t i) :=
    Finset.prod_nonneg fun t _ => Finset.prod_nonneg fun i _ => hw i (G t i)
  induction h generalizing T with
  | zero =>
    calc _ ≤ ∑ G : Fin 1 → I → Ω, (∏ t, ∏ i, w i (G t i)) * 1 :=
          Finset.sum_le_sum fun G _ => mul_le_mul_of_nonneg_left
            (by split_ifs <;> norm_num) (hW G)
      _ = r ^ (T.card * 0) := by
          rw [mul_zero, pow_zero]
          simpa using ancestor_sample_weights_sum (Ω := fun _ => Ω) w hwsum 1
  | succ h ih =>
    have hS (G : Fin (h + 1) → I → Ω) : graphAncestors A retain par G ⊆ A (h + 1) := by
      rw [halt h]
      exact graphAncestors_subset_compl A retain par hpar G
    have hedge (φ : T → I) : 0 ≤ ∏ τ, ∑ a, w (φ τ) a *
        (if retain (φ τ) a = true ∧ par (φ τ) a = τ then (1 : ℝ) else 0) :=
      Finset.prod_nonneg fun τ _ => Finset.sum_nonneg fun a _ =>
        mul_nonneg (hw _ a) (by split_ifs <;> norm_num)
    rw [sum_layers_snoc (fun g : I → Ω => ∏ i, w i (g i)) h]
    simp only [graphAncestors_snoc]
    calc _ ≤ ∑ G : Fin (h + 1) → I → Ω, (∏ t, ∏ i, w i (G t i)) *
          ∑ φ : T → I, (if Function.Injective φ then 1 else 0) *
            (∏ τ, ∑ a, w (φ τ) a *
              (if retain (φ τ) a = true ∧ par (φ τ) a = τ then 1 else 0)) *
            (if Finset.univ.image φ ⊆ graphAncestors A retain par G then 1 else 0) :=
          Finset.sum_le_sum fun G _ => mul_le_mul_of_nonneg_left
            (layer_subset_prob_le (A (h + 1)) retain par w hw hwsum _ T (hS G)) (hW G)
      _ = ∑ φ : T → I, (if Function.Injective φ then 1 else 0) *
            (∏ τ, ∑ a, w (φ τ) a *
              (if retain (φ τ) a = true ∧ par (φ τ) a = τ then 1 else 0)) *
            ∑ G : Fin (h + 1) → I → Ω, (∏ t, ∏ i, w i (G t i)) *
              (if Finset.univ.image φ ⊆ graphAncestors A retain par G then 1 else 0) := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun φ _ => Finset.sum_congr rfl fun G _ => ?_
          ring
      _ ≤ ∑ φ : T → I, (∏ τ, ∑ a, w (φ τ) a *
              (if retain (φ τ) a = true ∧ par (φ τ) a = τ then 1 else 0)) *
            r ^ (T.card * h) := by
          refine Finset.sum_le_sum fun φ _ => ?_
          by_cases hφ : Function.Injective φ
          · have hcard : (Finset.univ.image φ).card = T.card := by
              rw [Finset.card_image_of_injective _ hφ, Finset.card_univ, Fintype.card_coe]
            simp only [hφ, ↓reduceIte, one_mul]
            refine mul_le_mul_of_nonneg_left ?_ (hedge φ)
            simpa only [hcard] using ih (Finset.univ.image φ)
          · simp only [hφ, ↓reduceIte, zero_mul]
            exact mul_nonneg (hedge φ) (pow_nonneg hr _)
      _ = (∏ τ : T, ∑ s, ∑ a, w s a *
              (if retain s a = true ∧ par s a = τ then 1 else 0)) * r ^ (T.card * h) := by
          rw [← Finset.sum_mul, Fintype.prod_sum]
      _ ≤ r ^ T.card * r ^ (T.card * h) := by
          refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hr _)
          calc _ ≤ ∏ _τ : T, r := Finset.prod_le_prod₀
                (fun τ _ => Finset.sum_nonneg fun s _ => Finset.sum_nonneg fun a _ =>
                  mul_nonneg (hw s a) (by split_ifs <;> norm_num))
                (fun τ _ => hflow τ)
            _ = r ^ T.card := by
                rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe]
      _ = r ^ (T.card * (h + 1)) := by ring

/-- The expected number of `k`-element sets
of ancestors is at most `binom(|C|, k) r^(k h)`, where `C = (A h)ᶜ` is the class that
contains every ancestor set. -/
theorem graph_choose_ancestors_le {I Ω : Type*} [Fintype I] [DecidableEq I] [Fintype Ω]
    (A : ℕ → Finset I) (retain : I → Ω → Bool) (par : I → Ω → I) (w : I → Ω → ℝ) (r : ℝ)
    (halt : ∀ t, A (t + 1) = (A t)ᶜ)
    (hpar : ∀ t i a, i ∈ A t → retain i a = true → par i a ∈ (A t)ᶜ)
    (hw : ∀ i a, 0 ≤ w i a) (hwsum : ∀ i, ∑ a, w i a = 1) (hr : 0 ≤ r)
    (hflow : ∀ τ, ∑ s, ∑ a, w s a * (if retain s a = true ∧ par s a = τ then 1 else 0) ≤ r)
    (h k : ℕ) :
    (∑ G : Fin (h + 1) → I → Ω, (∏ t, ∏ i, w i (G t i)) *
      ((graphAncestors A retain par G).card.choose k : ℝ)) ≤
      ((A h)ᶜ.card.choose k : ℝ) * r ^ (k * h) := by
  classical
  have hcount (G : Fin (h + 1) → I → Ω) :
      ((graphAncestors A retain par G).card.choose k : ℝ) =
        ∑ T ∈ (A h)ᶜ.powersetCard k,
          (if T ⊆ graphAncestors A retain par G then (1 : ℝ) else 0) := by
    rw [Finset.sum_boole, ← Finset.card_powersetCard]
    congr 2
    ext T
    simp only [Finset.mem_powersetCard, Finset.mem_filter]
    constructor
    · rintro ⟨hT, hk⟩
      exact ⟨⟨hT.trans (graphAncestors_subset_compl A retain par hpar G), hk⟩, hT⟩
    · rintro ⟨⟨-, hk⟩, hT⟩
      exact ⟨hT, hk⟩
  calc _ = ∑ T ∈ (A h)ᶜ.powersetCard k, ∑ G : Fin (h + 1) → I → Ω,
          (∏ t, ∏ i, w i (G t i)) *
            (if T ⊆ graphAncestors A retain par G then 1 else 0) := by
        simp_rw [hcount, Finset.mul_sum]
        rw [Finset.sum_comm]
    _ ≤ ∑ _T ∈ (A h)ᶜ.powersetCard k, r ^ (k * h) := by
        refine Finset.sum_le_sum fun T hT => ?_
        have hle := graph_subset_ancestors_le A retain par w r halt hpar hw hwsum hr hflow h T
        rwa [(Finset.mem_powersetCard.mp hT).2] at hle
    _ = _ := by
        rw [Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul]

/-- The paper's ancestor-count bound (`main.tex`, `lemma:bound_ancestors_count`):
`E_G[(1 + c)^|A_G| - 1] ≤ (1 + c r^L)^(n/2) - 1` for `L + 1` alternating layers.
The geometry supplies `hcard`, the bound on eligible input coordinates. In the
open-chain application `n = 2 * m`; choosing twice the exact eligible cardinality
recovers the sharper bound for a general graph process. -/
theorem graph_pow_ancestors_le {I Ω : Type*} [Fintype I] [DecidableEq I] [Fintype Ω]
    (A : ℕ → Finset I) (retain : I → Ω → Bool) (par : I → Ω → I) (w : I → Ω → ℝ) (r : ℝ)
    (halt : ∀ t, A (t + 1) = (A t)ᶜ)
    (hpar : ∀ t i a, i ∈ A t → retain i a = true → par i a ∈ (A t)ᶜ)
    (hw : ∀ i a, 0 ≤ w i a) (hwsum : ∀ i, ∑ a, w i a = 1) (hr : 0 ≤ r)
    (hflow : ∀ τ, ∑ s, ∑ a, w s a * (if retain s a = true ∧ par s a = τ then 1 else 0) ≤ r)
    (c : ℝ) (hc : 0 ≤ c) (n L : ℕ) (hcard : (A L)ᶜ.card ≤ n / 2) :
    (∑ G : Fin (L + 1) → I → Ω, (∏ t, ∏ i, w i (G t i)) *
      ((1 + c) ^ (graphAncestors A retain par G).card - 1)) ≤
      (1 + c * r ^ L) ^ (n / 2) - 1 := by
  classical
  have hpow :
      (∑ G : Fin (L + 1) → I → Ω, (∏ t, ∏ i, w i (G t i)) *
        (1 + c) ^ (graphAncestors A retain par G).card) ≤
        (1 + c * r ^ L) ^ (A L)ᶜ.card := by
    have hexp (G : Fin (L + 1) → I → Ω) : (1 + c) ^ (graphAncestors A retain par G).card =
        ∑ k ∈ Finset.range ((A L)ᶜ.card + 1),
          ((graphAncestors A retain par G).card.choose k : ℝ) * c ^ k := by
      have hle : (graphAncestors A retain par G).card ≤ (A L)ᶜ.card :=
        Finset.card_le_card (graphAncestors_subset_compl A retain par hpar G)
      have hsub : Finset.range ((graphAncestors A retain par G).card + 1) ⊆
          Finset.range ((A L)ᶜ.card + 1) := fun k hk => by
        simp only [Finset.mem_range] at hk ⊢
        omega
      rw [add_comm 1 c, add_pow, Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun k _ => ?_
        rw [one_pow, mul_one, mul_comm]
      · intro k _ hk
        simp only [Finset.mem_range, not_lt] at hk
        rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, mul_zero]
    calc _ = ∑ k ∈ Finset.range ((A L)ᶜ.card + 1), c ^ k *
            ∑ G : Fin (L + 1) → I → Ω, (∏ t, ∏ i, w i (G t i)) *
              ((graphAncestors A retain par G).card.choose k : ℝ) := by
          simp_rw [hexp, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun G _ => ?_
          ring
      _ ≤ ∑ k ∈ Finset.range ((A L)ᶜ.card + 1), c ^ k *
            (((A L)ᶜ.card.choose k : ℝ) * r ^ (k * L)) :=
          Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left
            (graph_choose_ancestors_le A retain par w r halt hpar hw hwsum hr hflow L k)
            (pow_nonneg hc k)
      _ = (1 + c * r ^ L) ^ (A L)ᶜ.card := by
          rw [add_comm 1 (c * r ^ L), add_pow]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [one_pow, mul_one, mul_pow, ← pow_mul, mul_comm L k]
          ring
  calc
    _ = (∑ G : Fin (L + 1) → I → Ω, (∏ t, ∏ i, w i (G t i)) *
          (1 + c) ^ (graphAncestors A retain par G).card) - 1 := by
        simp only [mul_sub, mul_one, Finset.sum_sub_distrib]
        rw [ancestor_sample_weights_sum (Ω := fun _ => Ω) w hwsum (L + 1)]
    _ ≤ (1 + c * r ^ L) ^ (A L)ᶜ.card - 1 := sub_le_sub_right hpow 1
    _ ≤ _ := sub_le_sub_right
        (pow_le_pow_right₀
          (le_add_of_nonneg_right (mul_nonneg hc (pow_nonneg hr L))) hcard) 1

end SchurWeyl.BrickworkDesign
