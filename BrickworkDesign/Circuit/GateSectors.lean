/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import BrickworkDesign.Circuit.HaarSectors

/-!
# Sector coefficients of disjoint local Haar gates

The manuscript's Lemma 1 for an arbitrary family of disjoint two-site gates,
covering or not: the gates act on the two-copy sectors by the local four-state
`Γ` on each ordered pair and by the identity on every idle site. Such a family
maps every sector vector into the sector span, so the sector matrices of any
schedule of two-site gates compose. A single gate is the family of length one.

The single-gate step is entrywise. A placed gate's moment entry is the two-site
Haar entry on the gate's ordered pair times a delta on the idle sites, and the
sector projector's entries factor over sites, so one gate acts on a sector as the
two-site Haar average acts on its restriction. Families and schedules then follow
by composing one gate at a time, first gate leftmost.
-/

noncomputable section
open MeasureTheory InnerProductSpace
open scoped BigOperators Matrix
namespace SchurWeyl.Circuits

/-! ### Composition of sector matrices -/

private theorem sector_trace_ofReal {n : ℕ} (q : ℕ) (a : Fin n → Bool) :
    (((LinearMap.trace ℂ (TensV (q ^ n) 2) (twoCopySector q a)).re : ℝ) : ℂ) =
      LinearMap.trace ℂ (TensV (q ^ n) 2) (twoCopySector q a) := by
  rw [trace_twoCopySector_eq_ofReal, Complex.ofReal_re]

private theorem sector_trace_ne_zero {n q : ℕ} (hq : 2 ≤ q) (a : Fin n → Bool) :
    LinearMap.trace ℂ (TensV (q ^ n) 2) (twoCopySector q a) ≠ 0 := by
  rw [← sector_trace_ofReal, Complex.ofReal_ne_zero]
  exact (trace_twoCopySector_re_pos hq a).ne'

/-- A vector in the sector span is the sum of its normalized sector coordinates. -/
private theorem eq_sum_sector_of_mem_span {n q : ℕ} (hq : 2 ≤ q)
    {x : EuclideanSpace ℂ ((Fin 2 → Fin (q ^ n)) × (Fin 2 → Fin (q ^ n)))}
    (hx : x ∈
      Submodule.span ℂ (Set.range fun a : Fin n → Bool => endVec (twoCopySector q a))) :
    x = ∑ c : Fin n → Bool, inner ℂ (endVec (twoCopySector q c)) x •
      ((LinearMap.trace ℂ (TensV (q ^ n) 2) (twoCopySector q c))⁻¹ •
        endVec (twoCopySector q c)) := by
  have h := weighted_rankOne_sum_apply_of_mem_span
    (fun a : Fin n → Bool => endVec (twoCopySector q a))
    (fun a => (LinearMap.trace ℂ (TensV (q ^ n) 2) (twoCopySector q a)).re)
    (fun a => (trace_twoCopySector_re_pos hq a).ne')
    (fun a b => by simp only [inner_endVec_twoCopySector, sector_trace_ofReal]) hx
  simp only [sector_trace_ofReal, _root_.sum_apply, _root_.smul_apply, rankOne_apply] at h
  conv_lhs => rw [← h]
  exact Finset.sum_congr rfl fun c _ => smul_comm _ _ _

/-- Sector matrices compose whenever the right factor maps sector vectors into
the sector span. -/
theorem twoCopySectorKernel_mul_of_mem_span {n q : ℕ} (hq : 2 ≤ q)
    (S T : EuclideanSpace ℂ ((Fin 2 → Fin (q ^ n)) × (Fin 2 → Fin (q ^ n))) →L[ℂ]
      EuclideanSpace ℂ ((Fin 2 → Fin (q ^ n)) × (Fin 2 → Fin (q ^ n))))
    (hT : ∀ b : Fin n → Bool, T (endVec (twoCopySector q b)) ∈
      Submodule.span ℂ (Set.range fun a : Fin n → Bool => endVec (twoCopySector q a))) :
    twoCopySectorKernel q (S * T) = twoCopySectorKernel q S * twoCopySectorKernel q T := by
  ext a b
  rw [Matrix.mul_apply]
  have hx := eq_sum_sector_of_mem_span hq (x := T ((LinearMap.trace ℂ (TensV (q ^ n) 2)
    (twoCopySector q b))⁻¹ • endVec (twoCopySector q b)))
    (by rw [map_smul]; exact Submodule.smul_mem _ _ (hT b))
  simp only [twoCopySectorKernel, Matrix.of_apply, mul_apply_eq_comp]
  conv_lhs => rw [hx]
  simp only [map_sum, map_smul, inner_sum, inner_smul_right]
  exact Finset.sum_congr rfl fun c _ => by ring

/-! ### Entries of a single placed gate -/

/-- Coordinates of a continuous linear map on a Euclidean space. -/
private theorem apply_eq_sum_single {ι : Type*} [Fintype ι] [DecidableEq ι]
    (T : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) (x : EuclideanSpace ℂ ι)
    (p : ι) :
    T x p = ∑ r, x r * T (EuclideanSpace.single r 1) p := by
  conv_lhs => rw [← (EuclideanSpace.basisFun ι ℂ).sum_repr x]
  simp [map_sum, map_smul]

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
    circuitMoment q 2 (fun _ : Fin 1 => e) (EuclideanSpace.single r 1) p =
      (∫ U, vecActOn (k := 2) U ∂haarProb (q ^ 2))
        (EuclideanSpace.single (restrictPair e r) 1) (restrictPair e p) *
        if (∀ c, ∀ i ∉ Set.range e,
            finFunctionFinEquiv.symm (r.1 c) i = finFunctionFinEquiv.symm (p.1 c) i) ∧
          ∀ c, ∀ i ∉ Set.range e,
            finFunctionFinEquiv.symm (r.2 c) i = finFunctionFinEquiv.symm (p.2 c) i
        then 1 else 0 := by
  have hM : circuitMoment q 2 (fun _ : Fin 1 => e) =
      ∫ U, vecActOn (k := 2) (localGate q e U) ∂haarProb (q ^ 2) := by
    simp [circuitMoment]
  have hint : Integrable (fun U => vecActOn (k := 2) (localGate q e U)) (haarProb (q ^ 2)) :=
    (vecActOn.continuous.comp (localGate q e).continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [hM, ContinuousLinearMap.integral_apply hint,
    eval_integral_piLp (fun i => (hint.apply_continuousLinearMap _).eval_piLp i),
    ContinuousLinearMap.integral_apply integrable_vecActOn,
    eval_integral_piLp (fun i => (integrable_vecActOn.apply_continuousLinearMap _).eval_piLp i),
    ← integral_mul_const]
  congr 1
  funext U
  simp only [vecActOn_single_apply, localGate_apply', Finset.prod_mul_distrib, star_mul,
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

/-! ### Sector factorization over a gate and its idle sites -/

/-- The sector projector's entry factor on the idle sites of a gate. -/
private def offFactor {n q : ℕ} (e : Fin 2 ↪ Fin n) (a : Fin n → Bool)
    (p : (Fin 2 → Fin (q ^ n)) × (Fin 2 → Fin (q ^ n))) : ℂ :=
  ∏ i ∈ (Finset.univ.map e)ᶜ, toEndMatrix q 2 (1 + (if a i then (-1 : ℂ) else 1) • 𝔽 q)
    (fun c => finFunctionFinEquiv.symm (p.1 c) i)
    (fun c => finFunctionFinEquiv.symm (p.2 c) i) / 2

private theorem not_mem_range_of_mem_compl {n : ℕ} (e : Fin 2 ↪ Fin n) {i : Fin n}
    (hi : i ∈ (Finset.univ.map e)ᶜ) : i ∉ Set.range e := by
  simpa using hi

private theorem endVec_twoCopySector_split {n q : ℕ} (e : Fin 2 ↪ Fin n) (a : Fin n → Bool)
    (p : (Fin 2 → Fin (q ^ n)) × (Fin 2 → Fin (q ^ n))) :
    endVec (twoCopySector q a) p =
      endVec (twoCopySector q (a ∘ e)) (restrictPair e p) * offFactor e a p := by
  rw [endVec_twoCopySector_apply, endVec_twoCopySector_apply, offFactor,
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

private theorem trace_twoCopySector_split {n q : ℕ} (e : Fin 2 ↪ Fin n) (a : Fin n → Bool) :
    LinearMap.trace ℂ (TensV (q ^ n) 2) (twoCopySector q a) =
      LinearMap.trace ℂ (TensV (q ^ 2) 2) (twoCopySector q (a ∘ e)) *
        ∏ i ∈ (Finset.univ.map e)ᶜ, ((q : ℂ) * (q + if a i then -1 else 1) / 2) := by
  rw [trace_twoCopySector, trace_twoCopySector,
    ← Finset.prod_mul_prod_compl (Finset.univ.map e), Finset.prod_map]
  rfl

/-! ### The action of a single gate on the sectors -/

/-- A single placed gate acts on a sector exactly as the two-site Haar average acts
on its restriction, and leaves the idle sites unchanged. -/
private theorem oneGate_endVec_twoCopySector {n q : ℕ} (e : Fin 2 ↪ Fin n)
    (b : Fin n → Bool) (c : (Fin 2 → Bool) → ℂ)
    (hc : (∫ U, vecActOn (k := 2) U ∂haarProb (q ^ 2)) (endVec (twoCopySector q (b ∘ e))) =
      ∑ a, c a • endVec (twoCopySector q a)) :
    circuitMoment q 2 (fun _ : Fin 1 => e) (endVec (twoCopySector q b)) =
      ∑ a, c a • endVec (twoCopySector q (Function.extend e a b)) := by
  ext p
  rw [apply_eq_sum_single]
  simp_rw [oneGate_single_apply, ← mul_assoc]
  rw [sum_off_eq_sum]
  simp_rw [restrictPair_gluePair, endVec_twoCopySector_split e b (gluePair e _ p),
    restrictPair_gluePair, offFactor_gluePair]
  have h2 := apply_eq_sum_single (∫ U, vecActOn (k := 2) U ∂haarProb (q ^ 2))
    (endVec (twoCopySector q (b ∘ e))) (restrictPair e p)
  rw [hc] at h2
  simp_rw [mul_right_comm _ (offFactor e b p), ← Finset.sum_mul, ← h2]
  simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [endVec_twoCopySector_split e (Function.extend e a b), Function.extend_comp e.injective,
    offFactor_extend, mul_assoc]

private theorem haar_two_mem_span {q : ℕ} (hq : 2 ≤ q) (b : Fin 2 → Bool) :
    (∫ U, vecActOn (k := 2) U ∂haarProb (q ^ 2)) (endVec (twoCopySector q b)) ∈
      Submodule.span ℂ (Set.range fun a : Fin 2 → Bool => endVec (twoCopySector q a)) := by
  have h' : (∫ U, vecActOn (k := 2) U ∂haarProb (q ^ 2)) (endVec (twoCopySector q b)) =
      endVec ((endVec.symm.conj (∫ U, vecActOn (k := 2) U ∂haarProb (q ^ 2)).toLinearMap)
        (twoCopySector q b)) := by
    simp only [LinearEquiv.conj_apply_apply, LinearEquiv.symm_symm, LinearEquiv.apply_symm_apply,
      ContinuousLinearMap.coe_coe]
  rw [h', haarMoment_sector_reduction hq (by norm_num : 0 < 2) (twoCopySector q b)]
  simp only [map_sum, map_smul]
  exact Submodule.sum_mem _ fun a _ => Submodule.sum_mem _ fun _ _ =>
    Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩))

private theorem oneGate_twoCopySector_eq {n q : ℕ} (hq : 2 ≤ q) (e : Fin 2 ↪ Fin n)
    (b : Fin n → Bool) :
    circuitMoment q 2 (fun _ : Fin 1 => e) (endVec (twoCopySector q b)) =
      ∑ a, (inner ℂ (endVec (twoCopySector q a))
          ((∫ U, vecActOn (k := 2) U ∂haarProb (q ^ 2)) (endVec (twoCopySector q (b ∘ e)))) *
          (LinearMap.trace ℂ (TensV (q ^ 2) 2) (twoCopySector q a))⁻¹) •
        endVec (twoCopySector q (Function.extend e a b)) := by
  refine oneGate_endVec_twoCopySector e b _ ?_
  conv_lhs => rw [eq_sum_sector_of_mem_span hq (haar_two_mem_span hq (b ∘ e))]
  simp only [smul_smul]

private theorem oneGate_mem_span {n q : ℕ} (hq : 2 ≤ q) (e : Fin 2 ↪ Fin n)
    (b : Fin n → Bool) :
    circuitMoment q 2 (fun _ : Fin 1 => e) (endVec (twoCopySector q b)) ∈
      Submodule.span ℂ (Set.range fun a : Fin n → Bool => endVec (twoCopySector q a)) := by
  rw [oneGate_twoCopySector_eq hq]
  exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)

/-- Lemma 1 for a single gate: `Γ` on its ordered pair, identity on the idle sites. -/
private theorem twoCopySectorKernel_oneGate {n q : ℕ} (hq : 2 ≤ q) (e : Fin 2 ↪ Fin n)
    (a b : Fin n → Bool) :
    twoCopySectorKernel q (circuitMoment q 2 (fun _ : Fin 1 => e)) a b =
      twoCopySectorKernel q (∫ U, vecActOn (k := 2) U ∂haarProb (q ^ 2)) (a ∘ e) (b ∘ e) *
        if ∀ i ∉ Set.range e, a i = b i then 1 else 0 := by
  simp only [twoCopySectorKernel, Matrix.of_apply, map_smul, oneGate_twoCopySector_eq hq,
    inner_smul_right, inner_sum, inner_endVec_twoCopySector]
  rw [Finset.sum_eq_single (a ∘ e)]
  · by_cases hab : ∀ i ∉ Set.range e, a i = b i
    · rw [ite_eq_left (extend_comp_eq e hab).symm, ite_eq_left hab,
        trace_twoCopySector_split e a, trace_twoCopySector_split e b]
      have hoff :
          (∏ i ∈ (Finset.univ.map e)ᶜ, ((q : ℂ) * (q + if a i then -1 else 1) / 2)) =
            ∏ i ∈ (Finset.univ.map e)ᶜ, ((q : ℂ) * (q + if b i then -1 else 1) / 2) :=
        Finset.prod_congr rfl fun i hi => by rw [hab i (not_mem_range_of_mem_compl e hi)]
      have hτ := sector_trace_ne_zero hq b
      rw [trace_twoCopySector_split e b] at hτ
      rw [hoff]
      generalize
        (∏ i ∈ (Finset.univ.map e)ᶜ, ((q : ℂ) * (q + if b i then -1 else 1) / 2)) = τ at hτ ⊢
      field_simp [sector_trace_ne_zero hq (a ∘ e), right_ne_zero_of_mul hτ,
        left_ne_zero_of_mul hτ]
    · rw [ite_eq_right hab, ite_eq_right fun h => hab fun i hi => by
        rw [h, extend_apply_of_not_mem e _ _ hi]]
      simp
  · intro a' _ ha'
    rw [ite_eq_right fun h => ha' (by rw [h, Function.extend_comp e.injective]), mul_zero]
  · simp

/-! ### Families and schedules -/

/-- The first gate of a schedule is its leftmost Heisenberg factor. -/
private theorem circuitMoment_succ_eq {n q length : ℕ}
    (sites : Fin (length + 1) → (Fin 2 ↪ Fin n)) :
    circuitMoment q 2 sites = circuitMoment q 2 (fun _ : Fin 1 => sites 0) *
      circuitMoment q 2 (fun i => sites i.succ) := by
  simp only [circuitMoment, List.ofFn_succ, List.prod_cons, List.ofFn_zero, List.prod_nil,
    mul_one]

private theorem circuitMoment_mem_span {n q length : ℕ} (hq : 2 ≤ q)
    (sites : Fin length → (Fin 2 ↪ Fin n)) (b : Fin n → Bool) :
    circuitMoment q 2 sites (endVec (twoCopySector q b)) ∈
      Submodule.span ℂ (Set.range fun a : Fin n → Bool => endVec (twoCopySector q a)) := by
  induction length with
  | zero =>
    have h1 : circuitMoment q 2 sites = 1 := by simp [circuitMoment]
    rw [h1]
    exact Submodule.subset_span ⟨b, rfl⟩
  | succ length ih =>
    rw [circuitMoment_succ_eq, mul_apply_eq_comp]
    have hspan :
        Submodule.span ℂ (Set.range fun a : Fin n → Bool => endVec (twoCopySector q a)) ≤
          (Submodule.span ℂ (Set.range fun a : Fin n → Bool =>
            endVec (twoCopySector q a))).comap (circuitMoment q 2 (fun _ : Fin 1 => sites 0)) :=
      Submodule.span_le.mpr (by
        rintro _ ⟨a, rfl⟩
        exact oneGate_mem_span hq (sites 0) a)
    exact hspan (ih fun i => sites i.succ)

open Classical in
/-- Lemma 1 for disjoint gates: the product of the local Haar coefficients `Γ` on
the ordered pairs, times the identity on the sites that no gate touches. -/
theorem twoCopySectorKernel_circuitMoment_disjoint {n q length : ℕ} (hq : 2 ≤ q)
    (sites : Fin length → (Fin 2 ↪ Fin n))
    (hdisj : Pairwise fun g h => Disjoint (Set.range (sites g)) (Set.range (sites h)))
    (a b : Fin n → Bool) :
    twoCopySectorKernel q (circuitMoment q 2 sites) a b =
      (∏ g, twoCopySectorKernel q (∫ U, vecActOn (k := 2) U ∂haarProb (q ^ 2))
        (a ∘ sites g) (b ∘ sites g)) *
        if ∀ i, (∀ g, i ∉ Set.range (sites g)) → a i = b i then 1 else 0 := by
  induction length generalizing a with
  | zero =>
    simp [circuitMoment, twoCopySectorKernel_one hq, Matrix.one_apply, funext_iff]
  | succ length ih =>
    have hdisj' : Pairwise fun g h : Fin length =>
        Disjoint (Set.range (sites g.succ)) (Set.range (sites h.succ)) :=
      fun g h hgh => hdisj ((Fin.succ_injective length).ne hgh)
    have hoff : ∀ (g : Fin length) {i : Fin n}, i ∈ Set.range (sites g.succ) →
        i ∉ Set.range (sites 0) :=
      fun g i hi => Set.disjoint_left.mp (hdisj (Fin.succ_ne_zero g)) hi
    rw [circuitMoment_succ_eq, twoCopySectorKernel_mul_of_mem_span hq _ _
      (circuitMoment_mem_span hq _), Matrix.mul_apply]
    simp_rw [twoCopySectorKernel_oneGate hq, ih _ hdisj']
    -- The intermediate sector is `b` on the first gate's pair and `a` elsewhere.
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

/-- Every schedule of two-site Haar gates, overlapping or not, maps sector vectors
into the sector span. -/
theorem circuitMoment_twoCopySector_mem_span {n q length : ℕ} (hq : 2 ≤ q)
    (sites : Fin length → (Fin 2 ↪ Fin n)) (b : Fin n → Bool) :
    circuitMoment q 2 sites (endVec (twoCopySector q b)) ∈
      Submodule.span ℂ (Set.range fun a : Fin n → Bool => endVec (twoCopySector q a)) :=
  circuitMoment_mem_span hq sites b

/-- The sector matrix of any schedule of two-site Haar gates is the product of its
gates' matrices, in the Heisenberg order of the schedule. -/
theorem twoCopySectorKernel_circuitMoment_eq_prod {n q length : ℕ} (hq : 2 ≤ q)
    (sites : Fin length → (Fin 2 ↪ Fin n)) :
    twoCopySectorKernel q (circuitMoment q 2 sites) =
      (List.ofFn fun i =>
        twoCopySectorKernel q (circuitMoment q 2 (fun _ : Fin 1 => sites i))).prod := by
  induction length with
  | zero => simp [circuitMoment, twoCopySectorKernel_one hq]
  | succ length ih =>
    rw [circuitMoment_succ_eq, twoCopySectorKernel_mul_of_mem_span hq _ _
      (circuitMoment_mem_span hq _), ih, List.ofFn_succ, List.prod_cons]

end SchurWeyl.Circuits
