/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import BrickworkDesign.Paper.RandomGraph
import BrickworkDesign.Error.OpenSectors
import BrickworkDesign.Parity.OpenCoordinates

/-!
# The open-chain theorem along the proof in main.tex

This file proves the main theorem of main.tex for the open chain by the manuscript's own
route, as a check of that proof. In the manuscript's order:

* Eq. (5): the optimal error is the largest diagonal deviation
  (`openBrickworkMoment_optimal_error_eq_diagonal`).
* Lemma 4: each diagonal deviation is a χ² divergence of the half-word
  (`openBrickworkMoment_diagonal_eq_chiSquared`). The deviation is nonnegative, which the
  manuscript uses without comment when it drops the absolute value of Eq. (5); here this
  is `openSpinLayers_chiSquared_nonneg`, through Lemma 4's middle expression
  `chiSquared_eq_sum_sq`.
* Lemma 5: in cumulative-parity coordinates the half-word is the pinned spin chain
  (`chiSquared_openHalfWord_eq`).
* The decomposition into a random graph and random fresh bits,
  `openSpinLayers_eq_sum_graphKernel`, followed by joint convexity of χ².
* Lemma 7 for every graph (`chiSquared_graphKernel_le`) and Lemma 8 for the pinned law
  (`inv_boolean_marginal_le`): `openSpinLayers_chiSquared_le_sum_ancestors`.
* Lemma 9, by the manuscript's subset counting (`graph_pow_ancestors_le`), with the
  in-flow bound `openParent_inflow_le`: `openSpinLayers_chiSquared_le_of_graphs`.

The theorem is `openBrickworkMoment_optimal_error_le`. `Error/OpenDesignBound.lean`
proves the same bound through a generating function for the ancestor process; nothing
here uses that route.
-/

noncomputable section
open MeasureTheory
open SchurWeyl.Circuits
namespace SchurWeyl.BrickworkDesign

open scoped BigOperators

/-! ### The open chain as a partial copy process -/

/-- The free coordinates that layer `t` of the half-word updates. Layers are counted
backward from the last one, which updates the coordinates of parity `lastPhase`. -/
def openClass (m : ℕ) (lastPhase : Bool) (t : ℕ) : Finset (Fin (2 * m - 1)) :=
  Finset.univ.filter fun k : Fin (2 * m - 1) => k.val.bodd = (lastPhase ^^ t.bodd)

/-- Consecutive layers update complementary coordinates. -/
theorem openClass_succ (m : ℕ) (lastPhase : Bool) (t : ℕ) :
    openClass m lastPhase (t + 1) = (openClass m lastPhase t)ᶜ := by
  ext k
  simp only [openClass, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl,
    Nat.bodd_succ]
  cases lastPhase <;> cases t.bodd <;> cases k.val.bodd <;> simp

/-- A retained copy at an updated coordinate points to a coordinate that the layer leaves
unchanged. -/
theorem openParent_mem_compl {m : ℕ} (lastPhase : Bool) (t : ℕ) {k : Fin (2 * m - 1)}
    {c : Option Bool} (hk : k ∈ openClass m lastPhase t) (hc : openRetain m k c = true) :
    openParent m k c ∈ (openClass m lastPhase t)ᶜ := by
  have hm2 : 2 ≤ m := by
    have := k.isLt
    rcases c with _ | _ | _ <;> simp only [openRetain, decide_eq_true_eq, Bool.false_eq_true]
      at hc <;> omega
  simp only [openClass, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
  rw [openParent_bodd hm2, hk]
  cases lastPhase <;> cases t.bodd <;> simp

private theorem openParent_some_false {m : ℕ} {k : Fin (2 * m - 1)} (hk : k.val ≠ 0) :
    (openParent m k (some false)).val = k.val - 1 := by
  unfold openParent
  rw [dite_eq_right (by simp [hk])]

private theorem openParent_some_true {m : ℕ} {k : Fin (2 * m - 1)} (hk : k.val + 2 < 2 * m) :
    (openParent m k (some true)).val = k.val + 1 := by
  unfold openParent
  rw [dite_eq_left (by simp [hk])]

/-- The in-flow bound behind Lemma 9: a coordinate is chosen as a retained parent with total
probability at most `ρ`, namely `ρ/2` from its right neighbor copying left and `ρ/2` from its
left neighbor copying right. -/
theorem openParent_inflow_le {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (m : ℕ)
    (τ : Fin (2 * m - 1)) :
    ∑ s : Fin (2 * m - 1), ∑ c, copyChoiceWeight ρ c *
      (if openRetain m s c = true ∧ openParent m s c = τ then 1 else 0) ≤ ρ := by
  classical
  rw [Finset.sum_comm]
  refine (Finset.sum_le_sum fun c _ => ?_).trans_eq (sum_copyChoiceWeight_retained ρ)
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (copyChoiceWeight_nonneg hρ hρ1 c)
  rcases c with _ | b
  · simp [openRetain]
  · simp only [Option.isSome_some, ↓reduceIte]
    rw [Finset.sum_boole]
    refine Nat.cast_le_one.mpr (Finset.card_le_one.mpr fun s hs s' hs' => ?_)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs hs'
    obtain ⟨h1, h2⟩ := hs
    obtain ⟨h1', h2'⟩ := hs'
    have hval := congrArg Fin.val (h2.trans h2'.symm)
    cases b
    · simp only [openRetain, decide_eq_true_eq] at h1 h1'
      rw [openParent_some_false h1, openParent_some_false h1'] at hval
      exact Fin.ext (by omega)
    · simp only [openRetain, decide_eq_true_eq] at h1 h1'
      rw [openParent_some_true h1, openParent_some_true h1'] at hval
      exact Fin.ext (by omega)

/-! ### The random graph and the fresh bits -/

private theorem openFreshWeight_nonneg (m : ℕ) (p : Bool) (k : Fin (2 * m - 1))
    (c : Option Bool) (f : Bool) : 0 ≤ openFreshWeight m p k c f := by
  rcases c with _ | _ | _ <;> simp only [openFreshWeight] <;> (try split_ifs) <;> norm_num

private theorem sum_openFreshLaw (m : ℕ) (p : Bool) {h : ℕ}
    (G : Fin (h + 1) → Fin (2 * m - 1) → Option Bool) :
    ∑ n : Fin (h + 1) → Fin (2 * m - 1) → Bool,
      ∏ t, ∏ k, openFreshWeight m p k (G t k) (n t k) = 1 := by
  classical
  rw [← Fintype.prod_sum (fun (t : Fin (h + 1)) (z : Fin (2 * m - 1) → Bool) =>
    ∏ k, openFreshWeight m p k (G t k) (z k))]
  refine Finset.prod_eq_one fun t _ => ?_
  rw [← Fintype.prod_sum (fun (k : Fin (2 * m - 1)) (b : Bool) =>
    openFreshWeight m p k (G t k) b)]
  exact Finset.prod_eq_one fun k _ => sum_openFreshWeight m p k (G t k)

/-- main.tex, "Decomposition into a random graph and random fresh bits": the half-word
`Λ̃` is the average over graphs `G` of the fixed-graph kernels `Λ̂_G`. A graph fixes the
copy choice of every coordinate in every layer. Given the graph, the fresh bits are
independent and fair, except that a copy of a pinned end takes the pinned value. -/
theorem openSpinLayers_eq_sum_graphKernel (ρ : ℝ) (m : ℕ) (p lastPhase : Bool) (h : ℕ)
    (y x : Fin (2 * m - 1) → Bool) :
    (List.ofFn fun t : Fin (h + 1) => openSpinLayer ρ m p (lastPhase ^^ t.val.bodd)).prod y x =
      ∑ G : Fin (h + 1) → Fin (2 * m - 1) → Option Bool,
        (∏ t, ∏ k, copyChoiceWeight ρ (G t k)) *
          graphKernel (openClass m lastPhase) (openRetain m) (openParent m)
            (fun n => ∏ t, ∏ k, openFreshWeight m p k (G t k) (n t k)) G y x := by
  classical
  have hrep : (∑ g : Fin (h + 1) → Fin (2 * m - 1) → Option Bool × Bool,
        (∏ t, ∏ k, openSampleWeight ρ m p k (g t k)) *
          (if (List.ofFn fun t : Fin (h + 1) =>
            openStep m (lastPhase ^^ t.val.bodd) (g t)).foldr (fun f z => f z) x = y
          then 1 else 0)) =
        (List.ofFn fun t : Fin (h + 1) =>
          openSpinLayer ρ m p (lastPhase ^^ t.val.bodd)).prod y x := by
    refine (finite_random_maps_kernel (fun _ a => ∏ k, openSampleWeight ρ m p k (a k))
      (fun t => openStep m (lastPhase ^^ t.bodd)) (h + 1) y x).trans ?_
    simp only [openStep_law]
  let e : (Fin (h + 1) → Fin (2 * m - 1) → Option Bool × Bool) ≃
      (Fin (h + 1) → Fin (2 * m - 1) → Option Bool) × (Fin (h + 1) → Fin (2 * m - 1) → Bool) :=
    { toFun := fun g => (fun t k => (g t k).1, fun t k => (g t k).2)
      invFun := fun Gn t k => (Gn.1 t k, Gn.2 t k)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← hrep, ← e.symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun G _ => ?_
  simp only [graphKernel, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [← mul_assoc]
  congr 1
  simp only [e, Equiv.coe_fn_symm_mk, openSampleWeight, Finset.prod_mul_distrib]

/-! ### Products of stochastic kernels -/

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

private theorem list_prod_stationary {X : Type*} [Fintype X] [DecidableEq X]
    (l : List (Matrix X X ℝ)) (π : X → ℝ) (hl : ∀ M ∈ l, ∀ y, ∑ x, M y x * π x = π y)
    (y : X) : ∑ x, l.prod y x * π x = π y := by
  induction l generalizing y with
  | nil => simp [Matrix.one_apply]
  | cons M l ih =>
    simp only [List.prod_cons, Matrix.mul_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    simp_rw [mul_assoc, ← Finset.mul_sum, ih (fun N hN => hl N (by simp [hN]))]
    exact hl M (by simp) y

/-- With both arguments normalized and a positive reference, χ² is the weighted sum of
squares `∑ (μ - ν)^2 / ν`, the middle expression of Lemma 4. -/
theorem chiSquared_eq_sum_sq {X : Type*} [Fintype X] (μ ν : X → ℝ) (hν : ∀ x, 0 < ν x)
    (hμsum : ∑ x, μ x = 1) (hνsum : ∑ x, ν x = 1) :
    chiSquared μ ν = ∑ x, (μ x - ν x) ^ 2 / ν x := by
  have hx (x : X) : (μ x - ν x) ^ 2 / ν x = μ x ^ 2 / ν x - 2 * μ x + ν x := by
    have := (hν x).ne'
    field_simp
    ring
  simp only [chiSquared, hx, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    hμsum, hνsum]
  ring

/-- The χ² divergence of the half-word from the pinned law is nonnegative. -/
theorem openSpinLayers_chiSquared_nonneg {q : ℝ} (hq : 1 < q) (m : ℕ) (p lastPhase : Bool)
    (h : ℕ) (x : Fin (2 * m - 1) → Bool) :
    0 ≤ chiSquared (fun y =>
      (List.ofFn fun t : Fin (h + 1) =>
        openSpinLayer (2 * q / (q ^ 2 + 1)) m p (lastPhase ^^ t.val.bodd)).prod y x)
      (fun z => openSpinWeight q m p z / ∑ a, openSpinWeight q m p a) := by
  have hS : 0 < ∑ a, openSpinWeight q m p a :=
    Finset.sum_pos (fun a _ => openSpinWeight_pos hq m p a) Finset.univ_nonempty
  have hπ (z : Fin (2 * m - 1) → Bool) : 0 < openSpinWeight q m p z / ∑ a, openSpinWeight q m p a :=
    div_pos (openSpinWeight_pos hq m p z) hS
  rw [chiSquared_eq_sum_sq _ _ hπ (sum_list_prod_apply _ (fun M hM => ?_) x)
    (by rw [← Finset.sum_div, div_self hS.ne'])]
  · exact Finset.sum_nonneg fun z _ => div_nonneg (sq_nonneg _) (hπ z).le
  · obtain ⟨t, rfl⟩ := List.mem_ofFn.mp hM
    exact sum_openSpinLayer _ m p _

/-! ### Lemmas 7, 8 and 9 for the pinned chain -/

/-- Joint convexity of χ² over the graph decomposition, Lemma 7 for every graph, and
Lemma 8 for the pinned law: the χ² divergence of the half-word is at most the average of
`(1 + c)^{|A_G|}` over graphs, minus one, with `c = ((q+1)/(q-1))^2`. -/
theorem openSpinLayers_chiSquared_le_sum_ancestors {q : ℝ} (hq : 1 < q) (m : ℕ)
    (p lastPhase : Bool) (h : ℕ) (x : Fin (2 * m - 1) → Bool) :
    chiSquared (fun y =>
      (List.ofFn fun t : Fin (h + 1) =>
        openSpinLayer (2 * q / (q ^ 2 + 1)) m p (lastPhase ^^ t.val.bodd)).prod y x)
      (fun z => openSpinWeight q m p z / ∑ a, openSpinWeight q m p a) ≤
      (∑ G : Fin (h + 1) → Fin (2 * m - 1) → Option Bool,
        (∏ t, ∏ k, copyChoiceWeight (2 * q / (q ^ 2 + 1)) (G t k)) *
          (1 + ((q + 1) / (q - 1)) ^ 2) ^
            (graphAncestors (openClass m lastPhase) (openRetain m) (openParent m) G).card) -
        1 := by
  classical
  have hρ0 : 0 ≤ 2 * q / (q ^ 2 + 1) := div_nonneg (by linarith) (by positivity)
  have hρ1 : 2 * q / (q ^ 2 + 1) ≤ 1 :=
    (div_le_one (by positivity)).2 (by nlinarith [sq_nonneg (q - 1)])
  have hS : 0 < ∑ a, openSpinWeight q m p a :=
    Finset.sum_pos (fun a _ => openSpinWeight_pos hq m p a) Finset.univ_nonempty
  set ρ := 2 * q / (q ^ 2 + 1) with hρ
  set π : (Fin (2 * m - 1) → Bool) → ℝ :=
    fun z => openSpinWeight q m p z / ∑ a, openSpinWeight q m p a with hπ
  have hπpos (z : Fin (2 * m - 1) → Bool) : 0 < π z := div_pos (openSpinWeight_pos hq m p z) hS
  have hπsum : ∑ z, π z = 1 := by
    simp only [hπ]
    rw [← Finset.sum_div, div_self hS.ne']
  set A := openClass m lastPhase
  let w : (Fin (h + 1) → Fin (2 * m - 1) → Option Bool) → ℝ :=
    fun G => ∏ t, ∏ k, copyChoiceWeight ρ (G t k)
  let v : (Fin (h + 1) → Fin (2 * m - 1) → Option Bool) →
      (Fin (h + 1) → Fin (2 * m - 1) → Bool) → ℝ :=
    fun G n => ∏ t, ∏ k, openFreshWeight m p k (G t k) (n t k)
  have hw (G : Fin (h + 1) → Fin (2 * m - 1) → Option Bool) : 0 ≤ w G :=
    Finset.prod_nonneg fun t _ => Finset.prod_nonneg fun k _ =>
      copyChoiceWeight_nonneg hρ0 hρ1 _
  have hwsum : ∑ G, w G = 1 :=
    ancestor_sample_weights_sum (Ω := fun _ => Option Bool) (fun _ c => copyChoiceWeight ρ c)
      (fun _ => sum_copyChoiceWeight ρ) (h + 1)
  have hv (G) (n : Fin (h + 1) → Fin (2 * m - 1) → Bool) : 0 ≤ v G n :=
    Finset.prod_nonneg fun t _ => Finset.prod_nonneg fun k _ => openFreshWeight_nonneg m p k _ _
  have hvsum (G : Fin (h + 1) → Fin (2 * m - 1) → Option Bool) : ∑ n, v G n = 1 :=
    sum_openFreshLaw m p G
  have hK (G y z) : 0 ≤ graphKernel A (openRetain m) (openParent m) (v G) G y z :=
    Finset.sum_nonneg fun n _ => mul_nonneg (hv G n) (by split_ifs <;> norm_num)
  have hdec (y z : Fin (2 * m - 1) → Bool) :
      (List.ofFn fun t : Fin (h + 1) => openSpinLayer ρ m p (lastPhase ^^ t.val.bodd)).prod y z =
        ∑ G, w G * graphKernel A (openRetain m) (openParent m) (v G) G y z :=
    openSpinLayers_eq_sum_graphKernel ρ m p lastPhase h y z
  have hstat (y : Fin (2 * m - 1) → Bool) :
      ∑ G, w G * ∑ z, graphKernel A (openRetain m) (openParent m) (v G) G y z * π z = π y := by
    rw [← list_prod_stationary (List.ofFn fun t : Fin (h + 1) =>
      openSpinLayer ρ m p (lastPhase ^^ t.val.bodd)) π (fun M hM => ?_) y]
    · simp only [hdec, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun G _ => by ring
    · obtain ⟨t, rfl⟩ := List.mem_ofFn.mp hM
      exact openSpinLayer_stationary hq m p _
  have hflip (z : Fin (2 * m - 1) → Bool) (i : Fin (2 * m - 1)) :
      π (Function.update z i (!(z i))) ≤ ((q + 1) / (q - 1)) ^ 2 * π z := by
    simp only [hπ]
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (openSpinWeight_flip_le hq m p z i) hS.le
  calc
    _ = chiSquared (fun y => ∑ G, w G * graphKernel A (openRetain m) (openParent m) (v G) G y x)
          (fun y => ∑ G, w G *
            ∑ z, graphKernel A (openRetain m) (openParent m) (v G) G y z * π z) := by
        congr 1
        · funext y
          exact hdec y x
        · funext y
          exact (hstat y).symm
    _ ≤ ∑ G, w G * chiSquared (fun y => graphKernel A (openRetain m) (openParent m) (v G) G y x)
          (fun y => ∑ z, graphKernel A (openRetain m) (openParent m) (v G) G y z * π z) := by
        refine chiSquared_mixture w _ _ hw hwsum
          (fun G y => Finset.sum_nonneg fun z _ => mul_nonneg (hK G y z) (hπpos z).le) ?_
        intro G y hy
        have hterm := (Finset.sum_eq_zero_iff_of_nonneg
          (fun z _ => mul_nonneg (hK G y z) (hπpos z).le)).mp hy x (Finset.mem_univ x)
        exact (mul_eq_zero.mp hterm).resolve_right (hπpos x).ne'
    _ ≤ ∑ G, w G * ((1 + ((q + 1) / (q - 1)) ^ 2) ^
          (graphAncestors A (openRetain m) (openParent m) G).card - 1) := by
        refine Finset.sum_le_sum fun G _ => mul_le_mul_of_nonneg_left ?_ (hw G)
        refine (chiSquared_graphKernel_le A (openRetain m) (openParent m) (v G) G π x (hv G)
          (hvsum G) (fun z => (hπpos z).le) (boolean_marginal_pos π hπpos _ _)).trans ?_
        exact sub_le_sub_right (inv_boolean_marginal_le π (fun z => (hπpos z).le) hπsum _ _
          (sq_nonneg _) (fun z i _ => hflip z i) _) 1
    _ = _ := by
        simp only [mul_sub, mul_one, Finset.sum_sub_distrib, hwsum]
        rfl

/-- The pinned-chain estimate along the route of main.tex: `h + 1` alternating open layers
bring every point mass within χ² divergence `(1 + c r^h)^m - 1` of the pinned law,
with `r = 2q/(q^2+1)` and `c = ((q+1)/(q-1))^2`. Lemma 9 bounds the average over graphs. -/
theorem openSpinLayers_chiSquared_le_of_graphs {q : ℝ} (hq : 1 < q) (m : ℕ)
    (p lastPhase : Bool) (h : ℕ) (x : Fin (2 * m - 1) → Bool) :
    chiSquared (fun y =>
      (List.ofFn fun t : Fin (h + 1) =>
        openSpinLayer (2 * q / (q ^ 2 + 1)) m p (lastPhase ^^ t.val.bodd)).prod y x)
      (fun z => openSpinWeight q m p z / ∑ a, openSpinWeight q m p a) ≤
        (1 + ((q + 1) / (q - 1)) ^ 2 * (2 * q / (q ^ 2 + 1)) ^ h) ^ m - 1 := by
  have hρ0 : 0 ≤ 2 * q / (q ^ 2 + 1) := div_nonneg (by linarith) (by positivity)
  have hρ1 : 2 * q / (q ^ 2 + 1) ≤ 1 :=
    (div_le_one (by positivity)).2 (by nlinarith [sq_nonneg (q - 1)])
  refine (openSpinLayers_chiSquared_le_sum_ancestors hq m p lastPhase h x).trans
    (sub_le_sub_right ?_ 1)
  refine (graph_pow_ancestors_le (openClass m lastPhase) (openRetain m) (openParent m)
    (fun _ c => copyChoiceWeight (2 * q / (q ^ 2 + 1)) c) (2 * q / (q ^ 2 + 1))
    (openClass_succ m lastPhase) (fun t _ _ hk hc => openParent_mem_compl lastPhase t hk hc)
    (fun _ c => copyChoiceWeight_nonneg hρ0 hρ1 c) (fun _ => sum_copyChoiceWeight _) hρ0
    (openParent_inflow_le hρ0 hρ1 m) _ (sq_nonneg _) h).trans ?_
  refine pow_le_pow_right₀
    (le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (pow_nonneg hρ0 _))) ?_
  refine card_le_of_bodd_eq _ (!(lastPhase ^^ h.bodd)) fun k hk => ?_
  simp only [openClass, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and] at hk
  exact Bool.eq_not_iff.mpr hk

/-! ### The theorem -/

/-- The main theorem of main.tex for the open chain, proved along the manuscript's route:
`2L+1` layers of two-site Haar gates on `n = 2m` qudits have optimal relative error at most
`(1 + c r^L)^(n/2) - 1`, with `r = 2q/(q^2+1)` and `c = (q+1)^2/(q-1)^2`. -/
theorem openBrickworkMoment_optimal_error_le {q m : ℕ} (hq : 2 ≤ q) (hm : 0 < m) (L : ℕ) :
    let Φ := fun block : Fin 2 ↪ Fin (2 * m) =>
      momentOp 2 ((haarProb (q ^ 2)).map (localGate q block))
    let circuit := fun depth : ℕ =>
      (List.ofFn fun t : Fin depth =>
        (List.ofFn fun g => Φ (openLayer m t g)).prod).prod
    let C := circuit (2 * L + 1)
    let H := momentOp 2 (haarProb (q ^ (2 * m)))
    sInf {ε : ℝ |
      MatrixMap.IsCompletelyPositive (C - ((1 - ε : ℝ) : ℂ) • H) ∧
      MatrixMap.IsCompletelyPositive (((1 + ε : ℝ) : ℂ) • H - C)} ≤
      (1 + ((q : ℝ) + 1) ^ 2 / ((q : ℝ) - 1) ^ 2 *
        (2 * (q : ℝ) / ((q : ℝ) ^ 2 + 1)) ^ L) ^ m - 1 := by
  intro Φ circuit C H
  have hq' : (1 : ℝ) < q := by exact_mod_cast hq
  -- Eq. (5): the optimal error is the largest diagonal deviation.
  refine (openBrickworkMoment_optimal_error_eq_diagonal hq hm L).1.trans_le
    (csSup_le (Set.range_nonempty _) ?_)
  rintro _ ⟨a, rfl⟩
  beta_reduce
  -- Lemma 4: each diagonal deviation is a χ² divergence of the half-word.
  rw [openBrickworkMoment_diagonal_eq_chiSquared hq hm L a]
  -- Lemma 5: cumulative parities turn the half-word into the pinned chain.
  obtain ⟨p, x, rfl⟩ := exists_pinnedBits hm a
  rw [chiSquared_openHalfWord_eq hq hm L p x, ← div_pow,
    abs_of_nonneg (openSpinLayers_chiSquared_nonneg hq' m p L.bodd L x)]
  exact openSpinLayers_chiSquared_le_of_graphs hq' m p L.bodd L x

end SchurWeyl.BrickworkDesign
