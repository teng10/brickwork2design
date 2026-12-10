/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import BrickworkDesign.Circuit.HaarTransition

/-!
# Transition matrices of local Haar gates

A two-site Haar gate acts on the operators `P_a` by the paper's local matrix `Γ`
on its ordered pair and the identity on idle sites. Disjoint families give
products of these local entries. Every schedule of two-site Haar gates preserves
the span of the `P_a`, so its transition matrix is the product of the individual
transition matrices, including when gates overlap.

The single-gate proof factors entries of `P_a / 2^n` over the gate and idle sites.
Products use the Heisenberg convention, with the first gate leftmost.
-/

noncomputable section
open MeasureTheory
open scoped BigOperators Matrix
namespace SchurWeyl.Circuits

/-! ### Composition of transition matrices -/

private theorem projector_trace_ne_zero {n q : ℕ} (hq : 2 ≤ q) (a : Fin n → Bool) :
    (bitstringProjector q a).trace ≠ 0 := fun h => by
  simpa [h] using trace_bitstringProjector_re_pos hq a

private theorem trace_bitstringProjector_mul {n : ℕ} (q : ℕ) (a b : Fin n → Bool) :
    (bitstringProjector q a * bitstringProjector q b).trace =
      if a = b then (bitstringProjector q a).trace else 0 := by
  rw [bitstringProjector_mul]
  split_ifs <;> simp

/-- A matrix in the span of the P_a is the sum of its coefficients in the Π_a basis. -/
private theorem eq_sum_projector_of_mem_span {n q : ℕ} (hq : 2 ≤ q)
    {X : Matrix (Fin 2 → Fin (q ^ n)) (Fin 2 → Fin (q ^ n)) ℂ}
    (hX : X ∈ Submodule.span ℂ (Set.range fun a : Fin n → Bool => bitstringProjector q a)) :
    X = ∑ c : Fin n → Bool, (bitstringProjector q c * X).trace •
      ((bitstringProjector q c).trace⁻¹ • bitstringProjector q c) := by
  obtain ⟨α, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 hX
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [Matrix.mul_sum, Matrix.mul_smul, Matrix.trace_sum, Matrix.trace_smul,
    trace_bitstringProjector_mul, smul_eq_mul, mul_ite, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true, smul_smul]
  rw [mul_assoc, mul_inv_cancel₀ (projector_trace_ne_zero hq c), mul_one]

/-- Transition matrices compose whenever the right factor maps every P_a into the
span of the P_a. -/
theorem transitionMatrix_mul_of_mem_span {n q : ℕ} (hq : 2 ≤ q)
    (S T : MatrixMap (Fin 2 → Fin (q ^ n)) (Fin 2 → Fin (q ^ n)) ℂ)
    (hT : ∀ b : Fin n → Bool, T (bitstringProjector q b) ∈
      Submodule.span ℂ (Set.range fun a : Fin n → Bool => bitstringProjector q a)) :
    transitionMatrix q (S * T) = transitionMatrix q S * transitionMatrix q T := by
  ext a b
  rw [Matrix.mul_apply]
  have hx := eq_sum_projector_of_mem_span hq
    (X := T ((bitstringProjector q b).trace⁻¹ • bitstringProjector q b))
    (by rw [map_smul]; exact Submodule.smul_mem _ _ (hT b))
  simp only [transitionMatrix_eq_trace, Module.End.mul_apply]
  conv_lhs => rw [hx]
  simp only [map_sum, map_smul, Matrix.mul_sum, Matrix.mul_smul, Matrix.trace_sum,
    Matrix.trace_smul, smul_eq_mul]
  exact Finset.sum_congr rfl fun c _ => by ring

/-! ### Entries of a single placed gate -/

/-- Coordinates of a matrix map on a matrix. -/
private theorem apply_eq_sum_single {ι : Type*} [Fintype ι] [DecidableEq ι]
    (T : MatrixMap ι ι ℂ) (X : Matrix ι ι ℂ) (p : ι × ι) :
    T X p.1 p.2 = ∑ r : ι × ι, X r.1 r.2 * T (Matrix.single r.1 r.2 1) p.1 p.2 := by
  conv_lhs => rw [Matrix.matrix_eq_sum_single X]
  simp only [map_sum, Matrix.sum_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [show Matrix.single i j (X i j) = X i j • Matrix.single i j (1 : ℂ) by simp, map_smul,
    Matrix.smul_apply, smul_eq_mul]

/-- A matrix unit probes the two replicated gate entries in a conjugation. -/
private theorem piProd_conj_single_apply {d : ℕ} (U : Matrix.unitaryGroup (Fin d) ℂ)
    (I J R S : Fin 2 → Fin d) :
    ((Matrix.piProd fun _ : Fin 2 => star (U : Matrix (Fin d) (Fin d) ℂ)) *
        Matrix.single R S (1 : ℂ) *
          Matrix.piProd (fun _ : Fin 2 => (U : Matrix (Fin d) (Fin d) ℂ)))
        I J = star (∏ c, U (R c) (I c)) * ∏ c, U (S c) (J c) := by
  simp [Matrix.mul_apply, Matrix.single, Matrix.piProd, ite_and]

/-- The restriction of a two-copy index to the ordered pair of a gate. -/
private def restrictPair {n q : ℕ} (e : Fin 2 ↪ Fin n)
    (p : (Fin 2 → Fin (q ^ n)) × (Fin 2 → Fin (q ^ n))) :
    (Fin 2 → Fin (q ^ 2)) × (Fin 2 → Fin (q ^ 2)) :=
  (fun c => finFunctionFinEquiv (finFunctionFinEquiv.symm (p.1 c) ∘ e),
   fun c => finFunctionFinEquiv (finFunctionFinEquiv.symm (p.2 c) ∘ e))

/-- The two-copy index equal to `t` on the gate's pair and to `p` on the idle sites. -/
private def gluePair {n q : ℕ} (e : Fin 2 ↪ Fin n)
    (t : (Fin 2 → Fin (q ^ 2)) × (Fin 2 → Fin (q ^ 2)))
    (p : (Fin 2 → Fin (q ^ n)) × (Fin 2 → Fin (q ^ n))) :
    (Fin 2 → Fin (q ^ n)) × (Fin 2 → Fin (q ^ n)) :=
  (fun c => finFunctionFinEquiv (Function.extend e (finFunctionFinEquiv.symm (t.1 c))
      (finFunctionFinEquiv.symm (p.1 c))),
   fun c => finFunctionFinEquiv (Function.extend e (finFunctionFinEquiv.symm (t.2 c))
      (finFunctionFinEquiv.symm (p.2 c))))

private theorem localGate_apply' {n q : ℕ} (e : Fin 2 ↪ Fin n)
    (U : Matrix.unitaryGroup (Fin (q ^ 2)) ℂ) (x y : Fin (q ^ n)) :
    localGate q e U x y =
      U (finFunctionFinEquiv (finFunctionFinEquiv.symm x ∘ e))
        (finFunctionFinEquiv (finFunctionFinEquiv.symm y ∘ e)) *
        if ∀ i, i ∉ Set.range e →
          finFunctionFinEquiv.symm x i = finFunctionFinEquiv.symm y i then 1 else 0 := by
  simpa only [Equiv.apply_symm_apply] using
    localGate_apply q e U (finFunctionFinEquiv.symm x) (finFunctionFinEquiv.symm y)

/-- A placed gate's moment entry is the two-site Haar entry on its ordered pair,
times the delta on every idle site of both copies, rows and columns. -/
private theorem oneGate_single_apply {n q : ℕ} (e : Fin 2 ↪ Fin n)
    (r p : (Fin 2 → Fin (q ^ n)) × (Fin 2 → Fin (q ^ n))) :
    momentOp 2 ((haarProb (q ^ 2)).map (localGate q e)) (Matrix.single r.1 r.2 1) p.1 p.2 =
      momentOp 2 (haarProb (q ^ 2))
        (Matrix.single (restrictPair e r).1 (restrictPair e r).2 1)
        (restrictPair e p).1 (restrictPair e p).2 *
        if (∀ c, ∀ i ∉ Set.range e,
            finFunctionFinEquiv.symm (r.1 c) i = finFunctionFinEquiv.symm (p.1 c) i) ∧
          ∀ c, ∀ i ∉ Set.range e,
            finFunctionFinEquiv.symm (r.2 c) i = finFunctionFinEquiv.symm (p.2 c) i
        then 1 else 0 := by
  rw [momentOp_map 2 (haarProb (q ^ 2)) (localGate q e) (localGate q e).continuous.measurable,
    momentOp_apply, ← integral_mul_const]
  congr 1
  funext U
  simp only [piProd_conj_single_apply, localGate_apply', Finset.prod_mul_distrib, star_mul,
    star_prod, restrictPair, apply_ite star, star_one, star_zero, Fintype.prod_boole]
  split_ifs <;> simp_all

private theorem extend_comp_eq {α : Type*} {n : ℕ} (e : Fin 2 ↪ Fin n) {x y : Fin n → α}
    (h : ∀ i ∉ Set.range e, x i = y i) : Function.extend e (x ∘ e) y = x := by
  funext i
  by_cases hi : i ∈ Set.range e
  · obtain ⟨j, rfl⟩ := hi
    exact e.injective.extend_apply _ _ j
  · rw [Function.extend_apply' _ _ _ hi]
    exact (h i hi).symm

private theorem extend_apply_of_not_mem {α : Type*} {n : ℕ} (e : Fin 2 ↪ Fin n)
    (x : Fin 2 → α) (y : Fin n → α) {i : Fin n} (hi : i ∉ Set.range e) :
    Function.extend e x y i = y i :=
  Function.extend_apply' _ _ _ hi

private theorem restrictPair_gluePair {n q : ℕ} (e : Fin 2 ↪ Fin n)
    (t : (Fin 2 → Fin (q ^ 2)) × (Fin 2 → Fin (q ^ 2)))
    (p : (Fin 2 → Fin (q ^ n)) × (Fin 2 → Fin (q ^ n))) :
    restrictPair e (gluePair e t p) = t := by
  simp only [restrictPair, gluePair, Equiv.symm_apply_apply, Function.extend_comp e.injective,
    Equiv.apply_symm_apply]

private theorem gluePair_off {n q : ℕ} (e : Fin 2 ↪ Fin n)
    (t : (Fin 2 → Fin (q ^ 2)) × (Fin 2 → Fin (q ^ 2)))
    (p : (Fin 2 → Fin (q ^ n)) × (Fin 2 → Fin (q ^ n))) :
    (∀ c, ∀ i ∉ Set.range e, finFunctionFinEquiv.symm ((gluePair e t p).1 c) i =
        finFunctionFinEquiv.symm (p.1 c) i) ∧
      ∀ c, ∀ i ∉ Set.range e, finFunctionFinEquiv.symm ((gluePair e t p).2 c) i =
        finFunctionFinEquiv.symm (p.2 c) i := by
  simp only [gluePair, Equiv.symm_apply_apply]
  exact ⟨fun c i hi => extend_apply_of_not_mem e _ _ hi,
    fun c i hi => extend_apply_of_not_mem e _ _ hi⟩

private theorem gluePair_restrictPair {n q : ℕ} (e : Fin 2 ↪ Fin n)
    {r p : (Fin 2 → Fin (q ^ n)) × (Fin 2 → Fin (q ^ n))}
    (h : (∀ c, ∀ i ∉ Set.range e, finFunctionFinEquiv.symm (r.1 c) i =
        finFunctionFinEquiv.symm (p.1 c) i) ∧
      ∀ c, ∀ i ∉ Set.range e, finFunctionFinEquiv.symm (r.2 c) i =
        finFunctionFinEquiv.symm (p.2 c) i) :
    gluePair e (restrictPair e r) p = r := by
  simp only [gluePair, restrictPair, Equiv.symm_apply_apply, extend_comp_eq e (h.1 _),
    extend_comp_eq e (h.2 _), Equiv.apply_symm_apply]

/-- Summing against the idle-site delta is summing over the gate's own indices. -/
private theorem sum_off_eq_sum {n q : ℕ} (e : Fin 2 ↪ Fin n)
    (p : (Fin 2 → Fin (q ^ n)) × (Fin 2 → Fin (q ^ n)))
    (F : (Fin 2 → Fin (q ^ n)) × (Fin 2 → Fin (q ^ n)) → ℂ) :
    (∑ r, F r *
      if (∀ c, ∀ i ∉ Set.range e,
          finFunctionFinEquiv.symm (r.1 c) i = finFunctionFinEquiv.symm (p.1 c) i) ∧
        ∀ c, ∀ i ∉ Set.range e,
          finFunctionFinEquiv.symm (r.2 c) i = finFunctionFinEquiv.symm (p.2 c) i
      then 1 else 0) = ∑ t, F (gluePair e t p) := by
  simp_rw [mul_boole]
  rw [← Finset.sum_filter]
  refine Finset.sum_nbij' (restrictPair e) (fun t => gluePair e t p) (by simp)
    (fun t _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, gluePair_off e t p⟩)
    (fun r hr => gluePair_restrictPair e (Finset.mem_filter.mp hr).2)
    (fun t _ => restrictPair_gluePair e t p)
    (fun r hr => by rw [gluePair_restrictPair e (Finset.mem_filter.mp hr).2])

/-! ### Factoring projector entries over a gate and its idle sites -/

/-- The projector's entry factor on the idle sites of a gate. -/
private def offFactor {n q : ℕ} (e : Fin 2 ↪ Fin n) (a : Fin n → Bool)
    (p : (Fin 2 → Fin (q ^ n)) × (Fin 2 → Fin (q ^ n))) : ℂ :=
  ∏ i ∈ (Finset.univ.map e)ᶜ, (1 + (if a i then (-1 : ℂ) else 1) • 𝔽 q)
    (fun c => finFunctionFinEquiv.symm (p.1 c) i)
    (fun c => finFunctionFinEquiv.symm (p.2 c) i) / 2

private theorem not_mem_range_of_mem_compl {n : ℕ} (e : Fin 2 ↪ Fin n) {i : Fin n}
    (hi : i ∈ (Finset.univ.map e)ᶜ) : i ∉ Set.range e := by
  simpa using hi

private theorem bitstringProjector_split {n q : ℕ} (e : Fin 2 ↪ Fin n) (a : Fin n → Bool)
    (p : (Fin 2 → Fin (q ^ n)) × (Fin 2 → Fin (q ^ n))) :
    bitstringProjector q a p.1 p.2 =
      bitstringProjector q (a ∘ e) (restrictPair e p).1 (restrictPair e p).2 * offFactor e a p := by
  change matrixVec (bitstringProjector q a) p =
    matrixVec (bitstringProjector q (a ∘ e)) (restrictPair e p) * offFactor e a p
  rw [matrixVec_bitstringProjector_apply, matrixVec_bitstringProjector_apply, offFactor,
    ← Finset.prod_mul_prod_compl (Finset.univ.map e), Finset.prod_map]
  simp [restrictPair]

private theorem offFactor_gluePair {n q : ℕ} (e : Fin 2 ↪ Fin n) (a : Fin n → Bool)
    (t : (Fin 2 → Fin (q ^ 2)) × (Fin 2 → Fin (q ^ 2)))
    (p : (Fin 2 → Fin (q ^ n)) × (Fin 2 → Fin (q ^ n))) :
    offFactor e a (gluePair e t p) = offFactor e a p := by
  refine Finset.prod_congr rfl fun i hi => ?_
  have h := gluePair_off e t p
  have hi' := not_mem_range_of_mem_compl e hi
  simp only [funext fun c => h.1 c i hi', funext fun c => h.2 c i hi']

private theorem offFactor_extend {n q : ℕ} (e : Fin 2 ↪ Fin n) (a : Fin 2 → Bool)
    (b : Fin n → Bool) (p : (Fin 2 → Fin (q ^ n)) × (Fin 2 → Fin (q ^ n))) :
    offFactor e (Function.extend e a b) p = offFactor e b p := by
  refine Finset.prod_congr rfl fun i hi => ?_
  rw [extend_apply_of_not_mem e _ _ (not_mem_range_of_mem_compl e hi)]

private theorem trace_bitstringProjector_split {n q : ℕ} (e : Fin 2 ↪ Fin n) (a : Fin n → Bool) :
    (bitstringProjector q a).trace =
      (bitstringProjector q (a ∘ e)).trace *
        ∏ i ∈ (Finset.univ.map e)ᶜ, ((q : ℂ) * (q + if a i then -1 else 1) / 2) := by
  rw [trace_bitstringProjector, trace_bitstringProjector,
    ← Finset.prod_mul_prod_compl (Finset.univ.map e), Finset.prod_map]
  rfl

/-! ### The action of a single gate on P_a -/

/-- A single placed gate acts on P_a / 2^n exactly as the two-site Haar average acts
on its restriction, and leaves the idle sites unchanged. -/
private theorem oneGate_bitstringProjector_of_haar {n q : ℕ} (e : Fin 2 ↪ Fin n)
    (b : Fin n → Bool) (c : (Fin 2 → Bool) → ℂ)
    (hc : momentOp 2 (haarProb (q ^ 2)) (bitstringProjector q (b ∘ e)) =
      ∑ a, c a • bitstringProjector q a) :
    momentOp 2 ((haarProb (q ^ 2)).map (localGate q e)) (bitstringProjector q b) =
      ∑ a, c a • bitstringProjector q (Function.extend e a b) := by
  suffices h : ∀ p : (Fin 2 → Fin (q ^ n)) × (Fin 2 → Fin (q ^ n)),
      momentOp 2 ((haarProb (q ^ 2)).map (localGate q e)) (bitstringProjector q b) p.1 p.2 =
        (∑ a, c a • bitstringProjector q (Function.extend e a b)) p.1 p.2 from
    Matrix.ext fun I J => h (I, J)
  intro p
  rw [apply_eq_sum_single]
  simp_rw [oneGate_single_apply, ← mul_assoc]
  rw [sum_off_eq_sum]
  simp_rw [restrictPair_gluePair, bitstringProjector_split e b (gluePair e _ p),
    restrictPair_gluePair, offFactor_gluePair]
  have h2 := apply_eq_sum_single (momentOp 2 (haarProb (q ^ 2)))
    (bitstringProjector q (b ∘ e)) (restrictPair e p)
  rw [hc] at h2
  simp_rw [mul_right_comm _ (offFactor e b p), ← Finset.sum_mul, ← h2]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [bitstringProjector_split e (Function.extend e a b), Function.extend_comp e.injective,
    offFactor_extend, mul_assoc]

private theorem haar_two_mem_span {q : ℕ} (hq : 2 ≤ q) (b : Fin 2 → Bool) :
    momentOp 2 (haarProb (q ^ 2)) (bitstringProjector q b) ∈
      Submodule.span ℂ (Set.range fun a : Fin 2 → Bool => bitstringProjector q a) := by
  rw [haarMoment_operator_expansion hq (by norm_num : 0 < 2) (bitstringProjector q b)]
  exact Submodule.sum_mem _ fun a _ => Submodule.sum_mem _ fun _ _ =>
    Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩))

private theorem oneGate_bitstringProjector_eq {n q : ℕ} (hq : 2 ≤ q) (e : Fin 2 ↪ Fin n)
    (b : Fin n → Bool) :
    momentOp 2 ((haarProb (q ^ 2)).map (localGate q e)) (bitstringProjector q b) =
      ∑ a, ((bitstringProjector q a *
          momentOp 2 (haarProb (q ^ 2)) (bitstringProjector q (b ∘ e))).trace *
          (bitstringProjector q a).trace⁻¹) •
        bitstringProjector q (Function.extend e a b) := by
  refine oneGate_bitstringProjector_of_haar e b _ ?_
  conv_lhs => rw [eq_sum_projector_of_mem_span hq (haar_two_mem_span hq (b ∘ e))]
  simp only [smul_smul]

private theorem oneGate_mem_span {n q : ℕ} (hq : 2 ≤ q) (e : Fin 2 ↪ Fin n)
    (b : Fin n → Bool) :
    momentOp 2 ((haarProb (q ^ 2)).map (localGate q e)) (bitstringProjector q b) ∈
      Submodule.span ℂ (Set.range fun a : Fin n → Bool => bitstringProjector q a) := by
  rw [oneGate_bitstringProjector_eq hq]
  exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)

/-- Single-gate transition entries: `Γ` on its ordered pair, identity on the idle sites. -/
private theorem transitionMatrix_oneGate {n q : ℕ} (hq : 2 ≤ q) (e : Fin 2 ↪ Fin n)
    (a b : Fin n → Bool) :
    transitionMatrix q (momentOp 2 ((haarProb (q ^ 2)).map (localGate q e))) a b =
      transitionMatrix q (momentOp 2 (haarProb (q ^ 2))) (a ∘ e) (b ∘ e) *
        if ∀ i ∉ Set.range e, a i = b i then 1 else 0 := by
  simp only [transitionMatrix_eq_trace, map_smul, oneGate_bitstringProjector_eq hq,
    Matrix.mul_smul, Matrix.mul_sum, Matrix.trace_smul, Matrix.trace_sum, smul_eq_mul,
    trace_bitstringProjector_mul]
  rw [Finset.sum_eq_single (a ∘ e)]
  · by_cases hab : ∀ i ∉ Set.range e, a i = b i
    · rw [ite_eq_left (extend_comp_eq e hab).symm, ite_eq_left hab,
        trace_bitstringProjector_split e a, trace_bitstringProjector_split e b]
      have hoff :
          (∏ i ∈ (Finset.univ.map e)ᶜ, ((q : ℂ) * (q + if a i then -1 else 1) / 2)) =
            ∏ i ∈ (Finset.univ.map e)ᶜ, ((q : ℂ) * (q + if b i then -1 else 1) / 2) :=
        Finset.prod_congr rfl fun i hi => by rw [hab i (not_mem_range_of_mem_compl e hi)]
      have hτ := projector_trace_ne_zero hq b
      rw [trace_bitstringProjector_split e b] at hτ
      rw [hoff]
      generalize
        (∏ i ∈ (Finset.univ.map e)ᶜ, ((q : ℂ) * (q + if b i then -1 else 1) / 2)) = τ at hτ ⊢
      field_simp [projector_trace_ne_zero hq (a ∘ e), right_ne_zero_of_mul hτ,
        left_ne_zero_of_mul hτ]
    · rw [ite_eq_right hab, ite_eq_right fun h => hab fun i hi => by
        rw [h, extend_apply_of_not_mem e _ _ hi]]
      simp
  · intro a' _ ha'
    rw [ite_eq_right fun h => ha' (by rw [h, Function.extend_comp e.injective]), mul_zero]
  · simp

/-! ### Families and schedules -/

private theorem prod_momentOp_mem_span {n q length : ℕ} (hq : 2 ≤ q)
    (sites : Fin length → (Fin 2 ↪ Fin n)) (b : Fin n → Bool) :
    (List.ofFn fun i =>
      momentOp 2 ((haarProb (q ^ 2)).map (localGate q (sites i)))).prod (bitstringProjector q b) ∈
      Submodule.span ℂ (Set.range fun a : Fin n → Bool => bitstringProjector q a) := by
  induction length with
  | zero => exact Submodule.subset_span ⟨b, rfl⟩
  | succ length ih =>
    rw [List.ofFn_succ, List.prod_cons, Module.End.mul_apply]
    have hspan :
        Submodule.span ℂ (Set.range fun a : Fin n → Bool => bitstringProjector q a) ≤
          (Submodule.span ℂ (Set.range fun a : Fin n → Bool => bitstringProjector q a)).comap
            (momentOp 2 ((haarProb (q ^ 2)).map (localGate q (sites 0)))) :=
      Submodule.span_le.mpr (by
        rintro _ ⟨a, rfl⟩
        exact oneGate_mem_span hq (sites 0) a)
    exact hspan (ih fun i => sites i.succ)

open Classical in
/-- Disjoint-gate transition entries: the product of the local Haar coefficients `Γ` on
the ordered pairs, times the identity on the sites that no gate touches. -/
theorem transitionMatrix_prod_momentOp_disjoint {n q length : ℕ} (hq : 2 ≤ q)
    (sites : Fin length → (Fin 2 ↪ Fin n))
    (hdisj : Pairwise fun g h => Disjoint (Set.range (sites g)) (Set.range (sites h)))
    (a b : Fin n → Bool) :
    let Φ := fun block : Fin 2 ↪ Fin n => momentOp 2 ((haarProb (q ^ 2)).map (localGate q block))
    transitionMatrix q (List.ofFn fun i => Φ (sites i)).prod a b =
      (∏ g, transitionMatrix q (momentOp 2 (haarProb (q ^ 2)))
        (a ∘ sites g) (b ∘ sites g)) *
        if ∀ i, (∀ g, i ∉ Set.range (sites g)) → a i = b i then 1 else 0 := by
  dsimp only
  induction length generalizing a with
  | zero =>
    simp [transitionMatrix_one hq, Matrix.one_apply, funext_iff]
  | succ length ih =>
    have hdisj' : Pairwise fun g h : Fin length =>
        Disjoint (Set.range (sites g.succ)) (Set.range (sites h.succ)) :=
      fun g h hgh => hdisj ((Fin.succ_injective length).ne hgh)
    have hoff : ∀ (g : Fin length) {i : Fin n}, i ∈ Set.range (sites g.succ) →
        i ∉ Set.range (sites 0) :=
      fun g i hi => Set.disjoint_left.mp (hdisj (Fin.succ_ne_zero g)) hi
    rw [List.ofFn_succ, List.prod_cons, transitionMatrix_mul_of_mem_span hq _ _
      (prod_momentOp_mem_span hq _), Matrix.mul_apply]
    simp_rw [transitionMatrix_oneGate hq, ih _ hdisj']
    -- The intermediate bitstring is `b` on the first gate's pair and `a` elsewhere.
    let c₀ : Fin n → Bool := fun i => if i ∈ Set.range (sites 0) then b i else a i
    rw [Finset.sum_eq_single c₀]
    · have h0 : c₀ ∘ sites 0 = b ∘ sites 0 := funext fun j => ite_eq_left ⟨j, rfl⟩
      have hs (g : Fin length) : c₀ ∘ sites g.succ = a ∘ sites g.succ :=
        funext fun j => ite_eq_right (hoff g ⟨j, rfl⟩)
      have ha : ∀ i ∉ Set.range (sites 0), a i = c₀ i := fun i hi => (ite_eq_right hi).symm
      have hiff : (∀ i, (∀ g : Fin length, i ∉ Set.range (sites g.succ)) → c₀ i = b i) ↔
          ∀ i, (∀ g : Fin (length + 1), i ∉ Set.range (sites g)) → a i = b i := by
        constructor
        · intro h i hi
          rw [ha i (hi 0)]
          exact h i fun g => hi g.succ
        · intro h i hi
          by_cases h0i : i ∈ Set.range (sites 0)
          · exact ite_eq_left h0i
          · exact (ite_eq_right h0i).trans (h i (Fin.cases h0i hi))
      simp only [h0, hs, ite_eq_left ha, mul_one, if_congr hiff rfl rfl, Fin.prod_univ_succ]
      ring
    · intro c _ hc
      by_cases h0 : ∀ i ∉ Set.range (sites 0), a i = c i
      · by_cases h1 : ∀ i, (∀ g : Fin length, i ∉ Set.range (sites g.succ)) → c i = b i
        · refine absurd (funext fun i => ?_) hc
          by_cases hi : i ∈ Set.range (sites 0)
          · exact (h1 i fun g hg => hoff g hg hi).trans (ite_eq_left hi).symm
          · exact (h0 i hi).symm.trans (ite_eq_right hi).symm
        · rw [ite_eq_right h1, mul_zero, mul_zero]
      · rw [ite_eq_right h0, mul_zero, zero_mul]
    · simp

/-- Every schedule of two-site Haar gates, overlapping or not, maps the P_a into the
span of the P_a. -/
theorem prod_momentOp_bitstringProjector_mem_span {n q length : ℕ} (hq : 2 ≤ q)
    (sites : Fin length → (Fin 2 ↪ Fin n)) (b : Fin n → Bool) :
    let Φ := fun block : Fin 2 ↪ Fin n => momentOp 2 ((haarProb (q ^ 2)).map (localGate q block))
    (List.ofFn fun i => Φ (sites i)).prod (bitstringProjector q b) ∈
      Submodule.span ℂ (Set.range fun a : Fin n → Bool => bitstringProjector q a) :=
  prod_momentOp_mem_span hq sites b

/-- The transition matrix of any schedule of two-site Haar gates is the product of its
gates' matrices, in the Heisenberg order of the schedule. -/
theorem transitionMatrix_prod_momentOp_eq_prod {n q length : ℕ} (hq : 2 ≤ q)
    (sites : Fin length → (Fin 2 ↪ Fin n)) :
    let Φ := fun block : Fin 2 ↪ Fin n => momentOp 2 ((haarProb (q ^ 2)).map (localGate q block))
    transitionMatrix q (List.ofFn fun i => Φ (sites i)).prod =
      (List.ofFn fun i => transitionMatrix q (Φ (sites i))).prod := by
  dsimp only
  induction length with
  | zero => simp [transitionMatrix_one hq]
  | succ length ih =>
    rw [List.ofFn_succ, List.prod_cons, transitionMatrix_mul_of_mem_span hq _ _
      (prod_momentOp_mem_span hq _), ih, List.ofFn_succ, List.prod_cons]

end SchurWeyl.Circuits
