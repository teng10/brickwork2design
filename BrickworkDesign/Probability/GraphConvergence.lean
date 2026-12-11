/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import BrickworkDesign.Probability.BooleanMarginal
import BrickworkDesign.Probability.RandomGraph

/-!
# Convergence from a random-graph representation

A layer chooses copying instructions and then auxiliary bits. Their exact local
law identifies the product of layers with a mixture of the fixed-graph kernels.
Stationarity and bounds on single-coordinate flips reduce χ² to the number of
ancestors; the general ancestor-count estimate then gives convergence.

All data are functions on finite types. The bit law may depend on the copying
instruction, allowing deterministic boundary values as well as fresh random bits.
-/

namespace SchurWeyl.BrickworkDesign

open scoped BigOperators

variable {I Ω : Type*} [Fintype I] [DecidableEq I] [Fintype Ω]

/-- The exact layer law gives the paper's decomposition into fixed-graph kernels.
This algebraic identity requires neither positivity nor normalization of the weights. -/
theorem layers_eq_sum_graphKernel
    (K : ℕ → Matrix (I → Bool) (I → Bool) ℝ) (A : ℕ → Finset I)
    (retain : I → Ω → Bool) (par : I → Ω → I)
    (w : I → Ω → ℝ) (f : I → Ω → Bool → ℝ)
    (hK : ∀ t y x, K t y x = ∑ g : I → Ω, (∏ i, w i (g i)) *
      ∑ ξ : I → Bool, (∏ i, f i (g i) (ξ i)) *
        (if partialCopyStep (A t) retain (fun g i => par i (g i)) g ξ x = y then 1 else 0))
    (h : ℕ) (y x : I → Bool) :
    (List.ofFn fun t : Fin (h + 1) => K t).prod y x =
      ∑ G : Fin (h + 1) → I → Ω, (∏ t, ∏ i, w i (G t i)) *
        graphKernel A retain par (fun ξ => ∏ t, ∏ i, f i (G t i) (ξ t i)) G y x := by
  classical
  let weight : ((I → Ω) × (I → Bool)) → ℝ :=
    fun a => (∏ i, w i (a.1 i)) * ∏ i, f i (a.1 i) (a.2 i)
  let step (t : ℕ) (a : (I → Ω) × (I → Bool)) :=
    partialCopyStep (A t) retain (fun g i => par i (g i)) a.1 a.2
  have hlocal (t : ℕ) :
      (Matrix.of fun y x => ∑ a, weight a * (if step t a x = y then 1 else 0)) = K t := by
    ext y x
    rw [Matrix.of_apply, hK, Fintype.sum_prod_type]
    simp only [weight, step, Finset.mul_sum, mul_assoc]
  have hrep := finite_random_maps_kernel (fun _ => weight) step (h + 1) y x
  simp_rw [hlocal] at hrep
  let e : (Fin (h + 1) → (I → Ω) × (I → Bool)) ≃
      (Fin (h + 1) → I → Ω) × (Fin (h + 1) → I → Bool) :=
    { toFun := fun a => (fun t => (a t).1, fun t => (a t).2)
      invFun := fun a t => (a.1 t, a.2 t)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← hrep, ← e.symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun G _ => ?_
  simp only [graphKernel, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ξ _ => ?_
  rw [← mul_assoc]
  congr 1
  simp only [e, Equiv.coe_fn_symm_mk, weight, Finset.prod_mul_distrib]

private theorem list_prod_stationary {X : Type*} [Fintype X] [DecidableEq X]
    (l : List (Matrix X X ℝ)) (π : X → ℝ)
    (hl : ∀ M ∈ l, ∀ y, ∑ x, M y x * π x = π y) (y : X) :
    ∑ x, l.prod y x * π x = π y := by
  induction l generalizing y with
  | nil => simp [Matrix.one_apply]
  | cons M l ih =>
    simp only [List.prod_cons, Matrix.mul_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    simp_rw [mul_assoc, ← Finset.mul_sum, ih (fun N hN => hl N (by simp [hN]))]
    exact hl M (by simp) y

/-- A stationary positive law with controlled coordinate flips bounds the divergence
by the expected exponential of the ancestor count. Only the mixture, rather than
each fixed graph, must preserve the reference law. -/
theorem chiSquared_layers_le_sum_ancestors
    (K : ℕ → Matrix (I → Bool) (I → Bool) ℝ) (A : ℕ → Finset I)
    (retain : I → Ω → Bool) (par : I → Ω → I)
    (w : I → Ω → ℝ) (f : I → Ω → Bool → ℝ)
    (hK : ∀ t y x, K t y x = ∑ g : I → Ω, (∏ i, w i (g i)) *
      ∑ ξ : I → Bool, (∏ i, f i (g i) (ξ i)) *
        (if partialCopyStep (A t) retain (fun g i => par i (g i)) g ξ x = y then 1 else 0))
    (hw : ∀ i a, 0 ≤ w i a) (hwsum : ∀ i, ∑ a, w i a = 1)
    (hf : ∀ i a b, 0 ≤ f i a b) (hfsum : ∀ i a, ∑ b, f i a b = 1)
    (π : (I → Bool) → ℝ) (hπ : ∀ x, 0 < π x) (hπsum : ∑ x, π x = 1)
    (hstat : ∀ t y, ∑ x, K t y x * π x = π y)
    (c : ℝ) (hc : 0 ≤ c)
    (hflip : ∀ x i, π (Function.update x i (!(x i))) ≤ c * π x)
    (h : ℕ) (x : I → Bool) :
    chiSquared (fun y => (List.ofFn fun t : Fin (h + 1) => K t).prod y x) π ≤
      (∑ G : Fin (h + 1) → I → Ω, (∏ t, ∏ i, w i (G t i)) *
        (1 + c) ^ (graphAncestors A retain par G).card) - 1 := by
  classical
  let W : (Fin (h + 1) → I → Ω) → ℝ := fun G => ∏ t, ∏ i, w i (G t i)
  let v : (Fin (h + 1) → I → Ω) → (Fin (h + 1) → I → Bool) → ℝ :=
    fun G ξ => ∏ t, ∏ i, f i (G t i) (ξ t i)
  have hW (G : Fin (h + 1) → I → Ω) : 0 ≤ W G :=
    Finset.prod_nonneg fun t _ => Finset.prod_nonneg fun i _ => hw i _
  have hWsum : ∑ G, W G = 1 :=
    ancestor_sample_weights_sum (Ω := fun _ => Ω) w hwsum (h + 1)
  have hv (G) (ξ : Fin (h + 1) → I → Bool) : 0 ≤ v G ξ :=
    Finset.prod_nonneg fun t _ => Finset.prod_nonneg fun i _ => hf i _ _
  have hvsum (G : Fin (h + 1) → I → Ω) : ∑ ξ, v G ξ = 1 := by
    rw [← Fintype.prod_sum (fun (t : Fin (h + 1)) (z : I → Bool) =>
      ∏ i, f i (G t i) (z i))]
    refine Finset.prod_eq_one fun t _ => ?_
    rw [← Fintype.prod_sum (fun (i : I) (b : Bool) => f i (G t i) b)]
    exact Finset.prod_eq_one fun i _ => hfsum i (G t i)
  have hgraph (G y z) : 0 ≤ graphKernel A retain par (v G) G y z :=
    Finset.sum_nonneg fun ξ _ => mul_nonneg (hv G ξ) (by split_ifs <;> norm_num)
  have hdec (y z : I → Bool) :
      (List.ofFn fun t : Fin (h + 1) => K t).prod y z =
        ∑ G, W G * graphKernel A retain par (v G) G y z :=
    layers_eq_sum_graphKernel K A retain par w f hK h y z
  have hstationary (y : I → Bool) :
      ∑ G, W G * ∑ z, graphKernel A retain par (v G) G y z * π z = π y := by
    rw [← list_prod_stationary (List.ofFn fun t : Fin (h + 1) => K t) π
      (fun M hM => ?_) y]
    · simp only [hdec, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun G _ => by ring
    · obtain ⟨t, rfl⟩ := List.mem_ofFn.mp hM
      exact hstat t
  calc
    _ = chiSquared (fun y => ∑ G, W G * graphKernel A retain par (v G) G y x)
          (fun y => ∑ G, W G * ∑ z, graphKernel A retain par (v G) G y z * π z) := by
        congr 1
        · funext y
          exact hdec y x
        · funext y
          exact (hstationary y).symm
    _ ≤ ∑ G, W G * chiSquared (fun y => graphKernel A retain par (v G) G y x)
          (fun y => ∑ z, graphKernel A retain par (v G) G y z * π z) := by
        refine chiSquared_mixture W _ _ hW hWsum
          (fun G y => Finset.sum_nonneg fun z _ => mul_nonneg (hgraph G y z) (hπ z).le) ?_
        intro G y hy
        have hterm := (Finset.sum_eq_zero_iff_of_nonneg
          (fun z _ => mul_nonneg (hgraph G y z) (hπ z).le)).mp hy x (Finset.mem_univ x)
        exact (mul_eq_zero.mp hterm).resolve_right (hπ x).ne'
    _ ≤ ∑ G, W G * ((1 + c) ^ (graphAncestors A retain par G).card - 1) := by
        refine Finset.sum_le_sum fun G _ => mul_le_mul_of_nonneg_left ?_ (hW G)
        refine (chiSquared_graphKernel_le A retain par (v G) G π x (hv G)
          (hvsum G) (fun z => (hπ z).le) (boolean_marginal_pos π hπ _ _)).trans ?_
        exact sub_le_sub_right (inv_boolean_marginal_le π (fun z => (hπ z).le) hπsum _ c
          hc (fun z i _ => hflip z i) _) 1
    _ = _ := by
        simp only [mul_sub, mul_one, Finset.sum_sub_distrib, hWsum]
        rfl

/-- Alternation, a bound on total incoming copying probabilities, and at most `m`
eligible input coordinates give the convergence rate `(1 + c * r^h)^m - 1`.
The `h + 1` layers include the first layer that confines ancestors to one class. -/
theorem chiSquared_layers_le_of_graphs
    (K : ℕ → Matrix (I → Bool) (I → Bool) ℝ) (A : ℕ → Finset I)
    (retain : I → Ω → Bool) (par : I → Ω → I)
    (w : I → Ω → ℝ) (f : I → Ω → Bool → ℝ)
    (hK : ∀ t y x, K t y x = ∑ g : I → Ω, (∏ i, w i (g i)) *
      ∑ ξ : I → Bool, (∏ i, f i (g i) (ξ i)) *
        (if partialCopyStep (A t) retain (fun g i => par i (g i)) g ξ x = y then 1 else 0))
    (hw : ∀ i a, 0 ≤ w i a) (hwsum : ∀ i, ∑ a, w i a = 1)
    (hf : ∀ i a b, 0 ≤ f i a b) (hfsum : ∀ i a, ∑ b, f i a b = 1)
    (π : (I → Bool) → ℝ) (hπ : ∀ x, 0 < π x) (hπsum : ∑ x, π x = 1)
    (hstat : ∀ t y, ∑ x, K t y x * π x = π y)
    (c : ℝ) (hc : 0 ≤ c)
    (hflip : ∀ x i, π (Function.update x i (!(x i))) ≤ c * π x)
    (r : ℝ) (hr : 0 ≤ r) (halt : ∀ t, A (t + 1) = (A t)ᶜ)
    (hpar : ∀ t i a, i ∈ A t → retain i a = true → par i a ∈ (A t)ᶜ)
    (hflow : ∀ τ, ∑ s, ∑ a, w s a * (if retain s a = true ∧ par s a = τ then 1 else 0) ≤ r)
    (m : ℕ) (hcard : ∀ t, (A t)ᶜ.card ≤ m) (h : ℕ) (x : I → Bool) :
    chiSquared (fun y => (List.ofFn fun t : Fin (h + 1) => K t).prod y x) π ≤
      (1 + c * r ^ h) ^ m - 1 := by
  refine (chiSquared_layers_le_sum_ancestors K A retain par w f hK hw hwsum hf hfsum
    π hπ hπsum hstat c hc hflip h x).trans (sub_le_sub_right ?_ 1)
  refine (graph_pow_ancestors_le A retain par w r halt hpar hw hwsum hr hflow c hc h).trans ?_
  exact pow_le_pow_right₀
    (le_add_of_nonneg_right (mul_nonneg hc (pow_nonneg hr h))) (hcard h)

end SchurWeyl.BrickworkDesign
