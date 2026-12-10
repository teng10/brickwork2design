/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import BrickworkDesign.Probability.BooleanMarginal
import BrickworkDesign.Probability.FiniteProcess
import BrickworkDesign.Probability.RandomGraph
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

/-! ### Coordinates updated by each layer -/

/-- The free coordinates updated by layer `t` of the product in the `y` basis. Layers are counted
backward from the last one, which updates the coordinates of parity `lastPhase`. -/
def openUpdatedCoordinates (m : ℕ) (lastPhase : Bool) (t : ℕ) : Finset (Fin (2 * m - 1)) :=
  Finset.univ.filter fun k : Fin (2 * m - 1) => k.val.bodd = (lastPhase ^^ t.bodd)

/-- Consecutive layers update complementary coordinates. -/
theorem openUpdatedCoordinates_succ (m : ℕ) (lastPhase : Bool) (t : ℕ) :
    openUpdatedCoordinates m lastPhase (t + 1) = (openUpdatedCoordinates m lastPhase t)ᶜ := by
  ext k
  simp only [openUpdatedCoordinates, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl,
    Nat.bodd_succ]
  cases lastPhase <;> cases t.bodd <;> cases k.val.bodd <;> simp

/-- When an updated coordinate copies a free neighbor, that neighbor belongs to the
class left unchanged by the layer. -/
theorem openCopyParent_mem_compl {m : ℕ} (lastPhase : Bool) (t : ℕ) {k : Fin (2 * m - 1)}
    {c : Option Bool} (hk : k ∈ openUpdatedCoordinates m lastPhase t) (hc : openCopiesFreeNeighbor m k c = true) :
    openCopyParent m k c ∈ (openUpdatedCoordinates m lastPhase t)ᶜ := by
  have hm2 : 2 ≤ m := by
    have := k.isLt
    rcases c with _ | _ | _ <;> simp only [openCopiesFreeNeighbor, decide_eq_true_eq, Bool.false_eq_true]
      at hc <;> omega
  simp only [openUpdatedCoordinates, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
  rw [openCopyParent_bodd hm2, hk]
  cases lastPhase <;> cases t.bodd <;> simp

private theorem openCopyParent_some_false {m : ℕ} {k : Fin (2 * m - 1)} (hk : k.val ≠ 0) :
    (openCopyParent m k (some false)).val = k.val - 1 := by
  unfold openCopyParent
  rw [dite_eq_right (by simp [hk])]

private theorem openCopyParent_some_true {m : ℕ} {k : Fin (2 * m - 1)} (hk : k.val + 2 < 2 * m) :
    (openCopyParent m k (some true)).val = k.val + 1 := by
  unfold openCopyParent
  rw [dite_eq_left (by simp [hk])]

/-- The sum of probabilities of copying a given coordinate is at most `ρ`: at most
`ρ/2` comes from its right neighbor copying left and `ρ/2` from its left neighbor copying right. -/
theorem openCopyParent_totalWeight_le {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (m : ℕ)
    (τ : Fin (2 * m - 1)) :
    ∑ s : Fin (2 * m - 1), ∑ c, copyChoiceWeight ρ c *
      (if openCopiesFreeNeighbor m s c = true ∧ openCopyParent m s c = τ then 1 else 0) ≤ ρ := by
  classical
  rw [Finset.sum_comm]
  refine (Finset.sum_le_sum fun c _ => ?_).trans_eq (sum_copyChoiceWeight_copy ρ)
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (copyChoiceWeight_nonneg hρ hρ1 c)
  rcases c with _ | b
  · simp [openCopiesFreeNeighbor]
  · simp only [Option.isSome_some, ↓reduceIte]
    rw [Finset.sum_boole]
    refine Nat.cast_le_one.mpr (Finset.card_le_one.mpr fun s hs s' hs' => ?_)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs hs'
    obtain ⟨h1, h2⟩ := hs
    obtain ⟨h1', h2'⟩ := hs'
    have hval := congrArg Fin.val (h2.trans h2'.symm)
    cases b
    · simp only [openCopiesFreeNeighbor, decide_eq_true_eq] at h1 h1'
      rw [openCopyParent_some_false h1, openCopyParent_some_false h1'] at hval
      exact Fin.ext (by omega)
    · simp only [openCopiesFreeNeighbor, decide_eq_true_eq] at h1 h1'
      rw [openCopyParent_some_true h1, openCopyParent_some_true h1'] at hval
      exact Fin.ext (by omega)

/-! ### The random graph and the fresh bits -/

private theorem openFreshBitWeight_nonneg (m : ℕ) (p : Bool) (k : Fin (2 * m - 1))
    (c : Option Bool) (f : Bool) : 0 ≤ openFreshBitWeight m p k c f := by
  rcases c with _ | _ | _ <;> simp only [openFreshBitWeight] <;> (try split_ifs) <;> norm_num

private theorem sum_openFreshLaw (m : ℕ) (p : Bool) {h : ℕ}
    (G : Fin (h + 1) → Fin (2 * m - 1) → Option Bool) :
    ∑ n : Fin (h + 1) → Fin (2 * m - 1) → Bool,
      ∏ t, ∏ k, openFreshBitWeight m p k (G t k) (n t k) = 1 := by
  classical
  rw [← Fintype.prod_sum (fun (t : Fin (h + 1)) (z : Fin (2 * m - 1) → Bool) =>
    ∏ k, openFreshBitWeight m p k (G t k) (z k))]
  refine Finset.prod_eq_one fun t _ => ?_
  rw [← Fintype.prod_sum (fun (k : Fin (2 * m - 1)) (b : Bool) =>
    openFreshBitWeight m p k (G t k) b)]
  exact Finset.prod_eq_one fun k _ => sum_openFreshBitWeight m p k (G t k)

/-- The decomposition in main.tex: the product of layers in cumulative parities is
the weighted sum of the matrices `Λ̂_G` for fixed graphs. This identity holds for
every real `ρ`. For `0 ≤ ρ ≤ 1`, graph choices have product probabilities; conditional
on the graph, auxiliary bits are independent, fair except on fixed-boundary copy branches. -/
theorem openCumulativeParityLayers_eq_sum_graphKernel (ρ : ℝ) (m : ℕ) (p lastPhase : Bool) (h : ℕ)
    (y x : Fin (2 * m - 1) → Bool) :
    (List.ofFn fun t : Fin (h + 1) => openCumulativeParityLayer ρ m p (lastPhase ^^ t.val.bodd)).prod y x =
      ∑ G : Fin (h + 1) → Fin (2 * m - 1) → Option Bool,
        (∏ t, ∏ k, copyChoiceWeight ρ (G t k)) *
          graphKernel (openUpdatedCoordinates m lastPhase) (openCopiesFreeNeighbor m) (openCopyParent m)
            (fun n => ∏ t, ∏ k, openFreshBitWeight m p k (G t k) (n t k)) G y x := by
  classical
  have hrep : (∑ g : Fin (h + 1) → Fin (2 * m - 1) → Option Bool × Bool,
        (∏ t, ∏ k, openUpdateSampleWeight ρ m p k (g t k)) *
          (if (List.ofFn fun t : Fin (h + 1) =>
            sampleOpenCumulativeParityLayer m (lastPhase ^^ t.val.bodd) (g t)).foldr (fun f z => f z) x = y
          then 1 else 0)) =
        (List.ofFn fun t : Fin (h + 1) =>
          openCumulativeParityLayer ρ m p (lastPhase ^^ t.val.bodd)).prod y x := by
    refine (finite_random_maps_kernel (fun _ a => ∏ k, openUpdateSampleWeight ρ m p k (a k))
      (fun t => sampleOpenCumulativeParityLayer m (lastPhase ^^ t.bodd)) (h + 1) y x).trans ?_
    simp only [sampleOpenCumulativeParityLayer_law]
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
  simp only [e, Equiv.coe_fn_symm_mk, openUpdateSampleWeight, Finset.prod_mul_distrib]

/-! ### Products of transition matrices -/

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

/-! ### From graph decomposition to the mixing bound -/

/-- Joint convexity, the bound on the probability of the ancestor values, and the
one-bit flip bound show that the χ² divergence is at most the average of
`(1 + c)^{|A_G|}` over graphs, minus one, with `c = ((q+1)/(q-1))^2`. -/
theorem openCumulativeParityLayers_chiSquared_le_sum_ancestors {q : ℝ} (hq : 1 < q) (m : ℕ)
    (p lastPhase : Bool) (h : ℕ) (x : Fin (2 * m - 1) → Bool) :
    chiSquared (fun y =>
      (List.ofFn fun t : Fin (h + 1) =>
        openCumulativeParityLayer (2 * q / (q ^ 2 + 1)) m p (lastPhase ^^ t.val.bodd)).prod y x)
      (fun z => openCumulativeParityWeight q m p z / ∑ a, openCumulativeParityWeight q m p a) ≤
      (∑ G : Fin (h + 1) → Fin (2 * m - 1) → Option Bool,
        (∏ t, ∏ k, copyChoiceWeight (2 * q / (q ^ 2 + 1)) (G t k)) *
          (1 + ((q + 1) / (q - 1)) ^ 2) ^
            (graphAncestors (openUpdatedCoordinates m lastPhase) (openCopiesFreeNeighbor m) (openCopyParent m) G).card) -
        1 := by
  classical
  have hρ0 : 0 ≤ 2 * q / (q ^ 2 + 1) := div_nonneg (by linarith) (by positivity)
  have hρ1 : 2 * q / (q ^ 2 + 1) ≤ 1 :=
    (div_le_one (by positivity)).2 (by nlinarith [sq_nonneg (q - 1)])
  have hS : 0 < ∑ a, openCumulativeParityWeight q m p a :=
    Finset.sum_pos (fun a _ => openCumulativeParityWeight_pos hq m p a) Finset.univ_nonempty
  set ρ := 2 * q / (q ^ 2 + 1) with hρ
  set π : (Fin (2 * m - 1) → Bool) → ℝ :=
    fun z => openCumulativeParityWeight q m p z / ∑ a, openCumulativeParityWeight q m p a with hπ
  have hπpos (z : Fin (2 * m - 1) → Bool) : 0 < π z := div_pos (openCumulativeParityWeight_pos hq m p z) hS
  have hπsum : ∑ z, π z = 1 := by
    simp only [hπ]
    rw [← Finset.sum_div, div_self hS.ne']
  set A := openUpdatedCoordinates m lastPhase
  let w : (Fin (h + 1) → Fin (2 * m - 1) → Option Bool) → ℝ :=
    fun G => ∏ t, ∏ k, copyChoiceWeight ρ (G t k)
  let v : (Fin (h + 1) → Fin (2 * m - 1) → Option Bool) →
      (Fin (h + 1) → Fin (2 * m - 1) → Bool) → ℝ :=
    fun G n => ∏ t, ∏ k, openFreshBitWeight m p k (G t k) (n t k)
  have hw (G : Fin (h + 1) → Fin (2 * m - 1) → Option Bool) : 0 ≤ w G :=
    Finset.prod_nonneg fun t _ => Finset.prod_nonneg fun k _ =>
      copyChoiceWeight_nonneg hρ0 hρ1 _
  have hwsum : ∑ G, w G = 1 :=
    ancestor_sample_weights_sum (Ω := fun _ => Option Bool) (fun _ c => copyChoiceWeight ρ c)
      (fun _ => sum_copyChoiceWeight ρ) (h + 1)
  have hv (G) (n : Fin (h + 1) → Fin (2 * m - 1) → Bool) : 0 ≤ v G n :=
    Finset.prod_nonneg fun t _ => Finset.prod_nonneg fun k _ => openFreshBitWeight_nonneg m p k _ _
  have hvsum (G : Fin (h + 1) → Fin (2 * m - 1) → Option Bool) : ∑ n, v G n = 1 :=
    sum_openFreshLaw m p G
  have hK (G y z) : 0 ≤ graphKernel A (openCopiesFreeNeighbor m) (openCopyParent m) (v G) G y z :=
    Finset.sum_nonneg fun n _ => mul_nonneg (hv G n) (by split_ifs <;> norm_num)
  have hdec (y z : Fin (2 * m - 1) → Bool) :
      (List.ofFn fun t : Fin (h + 1) => openCumulativeParityLayer ρ m p (lastPhase ^^ t.val.bodd)).prod y z =
        ∑ G, w G * graphKernel A (openCopiesFreeNeighbor m) (openCopyParent m) (v G) G y z :=
    openCumulativeParityLayers_eq_sum_graphKernel ρ m p lastPhase h y z
  have hstat (y : Fin (2 * m - 1) → Bool) :
      ∑ G, w G * ∑ z, graphKernel A (openCopiesFreeNeighbor m) (openCopyParent m) (v G) G y z * π z = π y := by
    rw [← list_prod_stationary (List.ofFn fun t : Fin (h + 1) =>
      openCumulativeParityLayer ρ m p (lastPhase ^^ t.val.bodd)) π (fun M hM => ?_) y]
    · simp only [hdec, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun G _ => by ring
    · obtain ⟨t, rfl⟩ := List.mem_ofFn.mp hM
      exact openCumulativeParityLayer_stationary hq m p _
  have hflip (z : Fin (2 * m - 1) → Bool) (i : Fin (2 * m - 1)) :
      π (Function.update z i (!(z i))) ≤ ((q + 1) / (q - 1)) ^ 2 * π z := by
    simp only [hπ]
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (openCumulativeParityWeight_flip_le hq m p z i) hS.le
  calc
    _ = chiSquared (fun y => ∑ G, w G * graphKernel A (openCopiesFreeNeighbor m) (openCopyParent m) (v G) G y x)
          (fun y => ∑ G, w G *
            ∑ z, graphKernel A (openCopiesFreeNeighbor m) (openCopyParent m) (v G) G y z * π z) := by
        congr 1
        · funext y
          exact hdec y x
        · funext y
          exact (hstat y).symm
    _ ≤ ∑ G, w G * chiSquared (fun y => graphKernel A (openCopiesFreeNeighbor m) (openCopyParent m) (v G) G y x)
          (fun y => ∑ z, graphKernel A (openCopiesFreeNeighbor m) (openCopyParent m) (v G) G y z * π z) := by
        refine chiSquared_mixture w _ _ hw hwsum
          (fun G y => Finset.sum_nonneg fun z _ => mul_nonneg (hK G y z) (hπpos z).le) ?_
        intro G y hy
        have hterm := (Finset.sum_eq_zero_iff_of_nonneg
          (fun z _ => mul_nonneg (hK G y z) (hπpos z).le)).mp hy x (Finset.mem_univ x)
        exact (mul_eq_zero.mp hterm).resolve_right (hπpos x).ne'
    _ ≤ ∑ G, w G * ((1 + ((q + 1) / (q - 1)) ^ 2) ^
          (graphAncestors A (openCopiesFreeNeighbor m) (openCopyParent m) G).card - 1) := by
        refine Finset.sum_le_sum fun G _ => mul_le_mul_of_nonneg_left ?_ (hw G)
        refine (chiSquared_graphKernel_le A (openCopiesFreeNeighbor m) (openCopyParent m) (v G) G π x (hv G)
          (hvsum G) (fun z => (hπpos z).le) (boolean_marginal_pos π hπpos _ _)).trans ?_
        exact sub_le_sub_right (inv_boolean_marginal_le π (fun z => (hπpos z).le) hπsum _ _
          (sq_nonneg _) (fun z i _ => hflip z i) _) 1
    _ = _ := by
        simp only [mul_sub, mul_one, Finset.sum_sub_distrib, hwsum]
        rfl

/-- The estimate in main.tex: `h + 1` alternating open layers in cumulative parities
bring every point mass within χ² divergence `(1 + c r^h)^m - 1` of `π̂`,
with `r = 2q/(q^2+1)` and `c = ((q+1)/(q-1))^2`. The ancestor-count moment bound
controls the average over graphs. -/
theorem openCumulativeParityLayers_chiSquared_le {q : ℝ} (hq : 1 < q) (m : ℕ)
    (p lastPhase : Bool) (h : ℕ) (x : Fin (2 * m - 1) → Bool) :
    chiSquared (fun y =>
      (List.ofFn fun t : Fin (h + 1) =>
        openCumulativeParityLayer (2 * q / (q ^ 2 + 1)) m p (lastPhase ^^ t.val.bodd)).prod y x)
      (fun z => openCumulativeParityWeight q m p z / ∑ a, openCumulativeParityWeight q m p a) ≤
        (1 + ((q + 1) / (q - 1)) ^ 2 * (2 * q / (q ^ 2 + 1)) ^ h) ^ m - 1 := by
  have hρ0 : 0 ≤ 2 * q / (q ^ 2 + 1) := div_nonneg (by linarith) (by positivity)
  have hρ1 : 2 * q / (q ^ 2 + 1) ≤ 1 :=
    (div_le_one (by positivity)).2 (by nlinarith [sq_nonneg (q - 1)])
  refine (openCumulativeParityLayers_chiSquared_le_sum_ancestors hq m p lastPhase h x).trans
    (sub_le_sub_right ?_ 1)
  refine (graph_pow_ancestors_le (openUpdatedCoordinates m lastPhase) (openCopiesFreeNeighbor m) (openCopyParent m)
    (fun _ c => copyChoiceWeight (2 * q / (q ^ 2 + 1)) c) (2 * q / (q ^ 2 + 1))
    (openUpdatedCoordinates_succ m lastPhase) (fun t _ _ hk hc => openCopyParent_mem_compl lastPhase t hk hc)
    (fun _ c => copyChoiceWeight_nonneg hρ0 hρ1 c) (fun _ => sum_copyChoiceWeight _) hρ0
    (openCopyParent_totalWeight_le hρ0 hρ1 m) _ (sq_nonneg _) h).trans ?_
  refine pow_le_pow_right₀
    (le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (pow_nonneg hρ0 _))) ?_
  refine card_le_of_bodd_eq _ (!(lastPhase ^^ h.bodd)) fun k hk => ?_
  simp only [openUpdatedCoordinates, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and] at hk
  exact Bool.eq_not_iff.mpr hk

end SchurWeyl.BrickworkDesign
