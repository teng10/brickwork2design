/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import BrickworkDesign.Error.CompletePositivity
import Mathlib.Order.ConditionallyCompleteLattice.Finset

/-!
# Optimal relative design error

For a physical circuit with an operator expansion valid for every input, the
least error in the relative CP inequalities is the attained maximum relative
entrywise error on positive Haar entries. Both transition matrices vanish on
the complementary pairs.

Under the matrix factorization used in `DiagonalError`, this optimum is also
the maximum absolute diagonal relative error and the maximum column χ²
divergence of `Λ̃`. This step uses the factorization, not self-duality alone.
The generic hypotheses require a physical realization of `W.dual` and an equality
of transition matrices, rather than an equality of the underlying maps.
The trace formulas use the paper's `P_a` and trace-one `Π_a`. Periodic results
are specialized here, and open-chain results in `OpenChainError`.
-/

noncomputable section
open MeasureTheory
open scoped BigOperators Matrix Kronecker ComplexOrder MatrixOrder
open SchurWeyl.Circuits
namespace SchurWeyl.BrickworkDesign

private theorem finite_relative_error_maximum {I : Type*} [Finite I]
    (K H : I → ℝ) (hH : ∀ i, 0 ≤ H i)
    (hsupport : ∀ i, H i = 0 → K i = 0) (hpos : ∃ i, 0 < H i) :
    let S : Set ℝ := {r | ∃ i, 0 < H i ∧ r = |K i - H i| / H i}
    IsGreatest S (sSup S) ∧
      ∀ ε : ℝ, sSup S ≤ ε ↔ ∀ i, |K i - H i| ≤ ε * H i := by
  classical
  intro S
  have hfinite : S.Finite := (Set.finite_range (fun i => |K i - H i| / H i)).subset (by
    rintro r ⟨i, _, rfl⟩
    exact ⟨i, rfl⟩)
  have hne : S.Nonempty := by
    obtain ⟨i, hi⟩ := hpos
    exact ⟨_, i, hi, rfl⟩
  refine ⟨⟨hne.csSup_mem hfinite, fun r hr => le_csSup hfinite.bddAbove hr⟩, ?_⟩
  intro ε
  constructor
  · intro hε i
    by_cases hi : H i = 0
    · simp [hi, hsupport i hi]
    · have hposi : 0 < H i := lt_of_le_of_ne (hH i) (Ne.symm hi)
      exact (div_le_iff₀ hposi).mp
        ((le_csSup hfinite.bddAbove (show |K i - H i| / H i ∈ S from
          ⟨i, hposi, rfl⟩)).trans hε)
  · intro hε
    apply csSup_le hne
    rintro r ⟨i, hi, rfl⟩
    exact (div_le_iff₀ hi).mpr (hε i)


/-! ### Generic circuits -/

/-- For any physical circuit with an operator expansion valid for every input, the maximum
relative entrywise error is attained and is the least error satisfying both relative
complete-positivity inequalities. Only positive Haar entries are included: these
are precisely the equal-parity pairs. All omitted entries vanish for both
channels, so they impose no constraint and no `0 / 0` convention is used. -/
theorem prod_momentOp_optimal_error_isLeast {n q s length : ℕ}
    (hq : 2 ≤ q) (hn : 0 < n) (sites : Fin length → (Fin s ↪ Fin n)) :
    let Φ := fun block : Fin s ↪ Fin n => momentOp 2 ((haarProb (q ^ s)).map (localGate q block))
    let C := (List.ofFn fun i => Φ (sites i)).prod
    let H := momentOp 2 (haarProb (q ^ n))
    (∀ X : Matrix (Fin 2 → Fin (q ^ n)) (Fin 2 → Fin (q ^ n)) ℂ,
      C X = ∑ a : Fin n → Bool, ∑ b : Fin n → Bool,
        (transitionMatrix q C a b * (bitstringProjector q b * X).trace) •
          ((bitstringProjector q a).trace⁻¹ • bitstringProjector q a)) →
    let K := fun a b : Fin n → Bool => (transitionMatrix q C a b).re
    let J := fun a b : Fin n → Bool => (transitionMatrix q H a b).re
    let errors : Set ℝ := {r | ∃ a b, 0 < J a b ∧ r = |K a b - J a b| / J a b}
    IsGreatest errors (sSup errors) ∧
      IsLeast {ε : ℝ |
        MatrixMap.IsCompletelyPositive (C - ((1 - ε : ℝ) : ℂ) • H) ∧
        MatrixMap.IsCompletelyPositive (((1 + ε : ℝ) : ℂ) • H - C)} (sSup errors) := by
  classical
  intro Φ C H hexp K J errors
  have hJ : ∀ a b, 0 ≤ J a b := fun a b =>
    (Complex.nonneg_iff.mp (transitionMatrix_haarMoment_nonneg hq a b)).1
  have hsupp : ∀ a b, J a b = 0 → K a b = 0 := by
    intro a b hab
    have hparity : (∏ i, if a i then (-1 : ℂ) else 1) ≠
        (∏ i, if b i then (-1 : ℂ) else 1) := by
      intro heq
      exact ((transitionMatrix_haarMoment_re_ne_zero_iff hq hn a b).mpr heq) hab
    dsimp only [K]
    rw [transitionMatrix_prod_momentOp_eq_zero_of_parity_ne q sites a b hparity,
      Complex.zero_re]
  have hpos : ∃ p : (Fin n → Bool) × (Fin n → Bool), 0 < J p.1 p.2 := by
    let a : Fin n → Bool := fun _ => false
    refine ⟨(a, a), lt_of_le_of_ne (hJ a a) ?_⟩
    exact Ne.symm ((transitionMatrix_haarMoment_re_ne_zero_iff hq hn a a).mpr rfl)
  obtain ⟨hmax, hbound⟩ := finite_relative_error_maximum
    (I := (Fin n → Bool) × (Fin n → Bool))
    (fun p => K p.1 p.2) (fun p => J p.1 p.2)
    (fun p => hJ p.1 p.2) (fun p => hsupp p.1 p.2) hpos
  have herr : {r | ∃ p : (Fin n → Bool) × (Fin n → Bool),
      0 < J p.1 p.2 ∧ r = |K p.1 p.2 - J p.1 p.2| / J p.1 p.2} = errors := by
    ext r
    simp only [errors, Set.mem_ofPred_eq, Prod.exists]
  rw [herr] at hmax hbound
  refine ⟨hmax, ?_, ?_⟩
  · apply prod_momentOp_cp_of_entrywise hq hn sites hexp
    intro a b
    exact (hbound (sSup errors)).mp le_rfl (a, b)
  · intro ε hε
    apply (hbound ε).mpr
    intro p
    exact transitionMatrix_entrywise_of_cp hq _ hε p.1 p.2

private theorem scaled_projector_trace {n q : ℕ} (hq : 2 ≤ q)
    (T : MatrixMap (Fin 2 → Fin (q ^ n)) (Fin 2 → Fin (q ^ n)) ℂ) (a b : Fin n → Bool) :
    (((2 ^ n : ℂ) • bitstringProjector q a) * T ((2 ^ n : ℂ) • bitstringProjector q b)).trace =
      ((2 ^ n : ℂ) ^ 2 * (bitstringProjector q b).trace) * transitionMatrix q T a b := by
  simp only [map_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  rw [← transitionMatrix_mul_trace hq]
  ring

/-- The paper's operators `P_a = 2^n • bitstringProjector q a` give the same
relative error as the transition entries. The positive-support hypothesis also
proves positivity of the denominator in the paper's trace quotient. -/
theorem prod_momentOp_relative_error_eq_trace {n q s length : ℕ}
    (hq : 2 ≤ q) (sites : Fin length → (Fin s ↪ Fin n)) (a b : Fin n → Bool)
    (hab : 0 < (transitionMatrix q (momentOp 2 (haarProb (q ^ n))) a b).re) :
    let Φ := fun block : Fin s ↪ Fin n => momentOp 2 ((haarProb (q ^ s)).map (localGate q block))
    let P := fun c : Fin n → Bool => (2 ^ n : ℂ) • bitstringProjector q c
    let C := (List.ofFn fun i => Φ (sites i)).prod
    let H := momentOp 2 (haarProb (q ^ n))
    0 < (P a * H (P b)).trace.re ∧
      |(transitionMatrix q C a b).re - (transitionMatrix q H a b).re| /
          (transitionMatrix q H a b).re =
        ‖(P a * (C (P b) - H (P b))).trace‖ / (P a * H (P b)).trace.re := by
  intro Φ P C H
  let u := (transitionMatrix q C a b).re
  let v := (transitionMatrix q H a b).re
  let c : ℝ := (2 ^ n : ℝ) ^ 2 * (bitstringProjector q b).trace.re
  have hc : 0 < c := mul_pos (sq_pos_of_pos (pow_pos (by norm_num) _))
    (trace_bitstringProjector_re_pos hq b)
  have hscale : ((2 ^ n : ℂ) ^ 2 * (bitstringProjector q b).trace) = (c : ℂ) := by
    dsimp only [c]
    simp only [trace_bitstringProjector_eq_ofReal, Complex.ofReal_re,
      Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_ofNat]
  have hC : (P a * C (P b)).trace = ((c * u : ℝ) : ℂ) := by
    dsimp only [P]
    rw [scaled_projector_trace hq, hscale, transitionMatrix_prod_momentOp_eq_re hq sites]
    exact (Complex.ofReal_mul _ _).symm
  have hH : (P a * H (P b)).trace = ((c * v : ℝ) : ℂ) := by
    dsimp only [P]
    rw [scaled_projector_trace hq, hscale,
      Complex.eq_re_of_ofReal_le (transitionMatrix_haarMoment_nonneg hq a b)]
    exact (Complex.ofReal_mul _ _).symm
  have hdiff : (P a * (C (P b) - H (P b))).trace = ((c * (u - v) : ℝ) : ℂ) := by
    calc
      _ = (P a * C (P b)).trace - (P a * H (P b)).trace := by
        rw [mul_sub (P a), Matrix.trace_sub]
      _ = _ := by rw [hC, hH, ← Complex.ofReal_sub, ← mul_sub]
  rw [hH, hdiff, Complex.ofReal_re, Complex.norm_real, Real.norm_eq_abs,
    abs_mul, abs_of_pos hc]
  refine ⟨mul_pos hc hab, ?_⟩
  change |u - v| / v = c * |u - v| / (c * v)
  field_simp [hc.ne', show v ≠ 0 from ne_of_gt hab]

/-- For any physical circuit, the diagonal relative error in the trace-one
`Π_a = P_a / Tr(P_a)`. The denominator is positive and the complex trace norm
agrees with the absolute relative diagonal coefficient. -/
theorem prod_momentOp_diagonal_error_eq_normalized_trace {n q s length : ℕ}
    (hq : 2 ≤ q) (hn : 0 < n) (sites : Fin length → (Fin s ↪ Fin n)) (a : Fin n → Bool) :
    let Φ := fun block : Fin s ↪ Fin n => momentOp 2 ((haarProb (q ^ s)).map (localGate q block))
    let Pi_a := (bitstringProjector q a).trace⁻¹ • bitstringProjector q a
    let C := (List.ofFn fun i => Φ (sites i)).prod
    let H := momentOp 2 (haarProb (q ^ n))
    0 < (Pi_a * H Pi_a).trace.re ∧
      |(transitionMatrix q C a a).re / (transitionMatrix q H a a).re - 1| =
        ‖(Pi_a * C Pi_a).trace / (Pi_a * H Pi_a).trace - 1‖ := by
  intro Φ Pi_a C H
  let w := (bitstringProjector q a).trace
  have hwpos : 0 < w.re := trace_bitstringProjector_re_pos hq a
  have hwreal : w = (w.re : ℂ) := by
    dsimp only [w]
    simp only [trace_bitstringProjector_eq_ofReal, Complex.ofReal_re]
  have hw : w ≠ 0 := by
    intro hw
    simp only [hw, Complex.zero_re, lt_self_iff_false] at hwpos
  have htrace (T : MatrixMap (Fin 2 → Fin (q ^ n)) (Fin 2 → Fin (q ^ n)) ℂ) :
      (Pi_a * T Pi_a).trace = w⁻¹ * transitionMatrix q T a a := by
    change ((w⁻¹ • bitstringProjector q a) * T Pi_a).trace = _
    rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
    rfl
  have hJreal : transitionMatrix q H a a = ((transitionMatrix q H a a).re : ℂ) :=
    Complex.eq_re_of_ofReal_le (transitionMatrix_haarMoment_nonneg hq a a)
  have hJpos : 0 < (transitionMatrix q H a a).re := by
    refine lt_of_le_of_ne
      (Complex.nonneg_iff.mp (transitionMatrix_haarMoment_nonneg hq a a)).1 ?_
    exact Ne.symm ((transitionMatrix_haarMoment_re_ne_zero_iff hq hn a a).mpr rfl)
  constructor
  · rw [htrace, hwreal, hJreal, ← Complex.ofReal_inv, ← Complex.ofReal_mul,
      Complex.ofReal_re]
    exact mul_pos (inv_pos.mpr hwpos) hJpos
  · rw [htrace, htrace, mul_div_mul_left _ _ (inv_ne_zero hw), hJreal,
      transitionMatrix_prod_momentOp_eq_re hq sites,
      ← Complex.ofReal_div, ← Complex.ofReal_one, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs]
    simp only [Complex.ofReal_re]

/-- For a physical circuit with an expansion valid for every input and
`Λ_B = Λ_W * Λ_{W.dual}`, where `W.dual` is physical, relative CP approximation
is equivalent to a uniform bound on the column χ² divergences of `Λ_{W.dual}`.
The factorization hypothesis concerns matrices, not equality of the maps. -/
theorem prod_momentOp_cp_iff_chiSquared_le_of_factorization {n q s s' length length' : ℕ}
    (hq : 2 ≤ q) (hn : 0 < n) (sites : Fin length → (Fin s ↪ Fin n))
    {W : MatrixMap (Fin 2 → Fin (q ^ n)) (Fin 2 → Fin (q ^ n)) ℂ}
    {sitesW : Fin length' → (Fin s' ↪ Fin n)} :
    let Φ := fun block : Fin s ↪ Fin n => momentOp 2 ((haarProb (q ^ s)).map (localGate q block))
    let Ψ := fun block : Fin s' ↪ Fin n =>
      momentOp 2 ((haarProb (q ^ s')).map (localGate q block))
    let C := (List.ofFn fun i => Φ (sites i)).prod
    let H := momentOp 2 (haarProb (q ^ n))
    (∀ X : Matrix (Fin 2 → Fin (q ^ n)) (Fin 2 → Fin (q ^ n)) ℂ,
      C X = ∑ a : Fin n → Bool, ∑ b : Fin n → Bool,
        (transitionMatrix q C a b * (bitstringProjector q b * X).trace) •
          ((bitstringProjector q a).trace⁻¹ • bitstringProjector q a)) →
    W.dual = (List.ofFn fun i => Ψ (sitesW i)).prod →
    transitionMatrix q C = transitionMatrix q W * transitionMatrix q W.dual →
    ∀ ε : ℝ,
      (MatrixMap.IsCompletelyPositive (C - ((1 - ε : ℝ) : ℂ) • H) ∧
        MatrixMap.IsCompletelyPositive (((1 + ε : ℝ) : ℂ) • H - C)) ↔
        ∀ a : Fin n → Bool,
          chiSquared (fun x => (transitionMatrix q W.dual x a).re)
            (fun x => (transitionMatrix q H x a).re) ≤ ε := by
  intro Φ Ψ C H hexp hW hK ε
  constructor
  · intro hCP a
    have hentry := transitionMatrix_entrywise_of_cp hq C hCP a a
    have hpos : 0 < (transitionMatrix q H a a).re := by
      refine lt_of_le_of_ne
        (Complex.nonneg_iff.mp (transitionMatrix_haarMoment_nonneg hq a a)).1 ?_
      exact Ne.symm ((transitionMatrix_haarMoment_re_ne_zero_iff hq hn a a).mpr rfl)
    have hbound := (div_le_iff₀ hpos).mpr ((le_abs_self _).trans hentry)
    rw [sub_div, div_self hpos.ne',
      transitionMatrix_diagonal_eq_chiSquared_of_factorization hq hn hW hK] at hbound
    exact hbound
  · intro hχ
    exact prod_momentOp_cp_of_entrywise hq hn sites hexp
      (transitionMatrix_entrywise_le_of_factorization hq hn hW hK hχ)

/-- Under the hypotheses of `prod_momentOp_cp_iff_chiSquared_le_of_factorization`,
the maximum column χ² divergence is attained and is the least admissible CP error. -/
theorem prod_momentOp_chiSquared_max_isLeast_of_factorization {n q s s' length length' : ℕ}
    (hq : 2 ≤ q) (hn : 0 < n) (sites : Fin length → (Fin s ↪ Fin n))
    {W : MatrixMap (Fin 2 → Fin (q ^ n)) (Fin 2 → Fin (q ^ n)) ℂ}
    {sitesW : Fin length' → (Fin s' ↪ Fin n)} :
    let Φ := fun block : Fin s ↪ Fin n => momentOp 2 ((haarProb (q ^ s)).map (localGate q block))
    let Ψ := fun block : Fin s' ↪ Fin n =>
      momentOp 2 ((haarProb (q ^ s')).map (localGate q block))
    let C := (List.ofFn fun i => Φ (sites i)).prod
    let H := momentOp 2 (haarProb (q ^ n))
    (∀ X : Matrix (Fin 2 → Fin (q ^ n)) (Fin 2 → Fin (q ^ n)) ℂ,
      C X = ∑ a : Fin n → Bool, ∑ b : Fin n → Bool,
        (transitionMatrix q C a b * (bitstringProjector q b * X).trace) •
          ((bitstringProjector q a).trace⁻¹ • bitstringProjector q a)) →
    W.dual = (List.ofFn fun i => Ψ (sitesW i)).prod →
    transitionMatrix q C = transitionMatrix q W * transitionMatrix q W.dual →
    let χ := fun a : Fin n → Bool => chiSquared
      (fun x => (transitionMatrix q W.dual x a).re)
      (fun x => (transitionMatrix q H x a).re)
    IsGreatest (Set.range χ) (sSup (Set.range χ)) ∧
      IsLeast {ε : ℝ |
        MatrixMap.IsCompletelyPositive (C - ((1 - ε : ℝ) : ℂ) • H) ∧
        MatrixMap.IsCompletelyPositive (((1 + ε : ℝ) : ℂ) • H - C)}
        (sSup (Set.range χ)) := by
  intro Φ Ψ C H hexp hW hK χ
  have hfinite := Set.finite_range χ
  have hne := Set.range_nonempty χ
  have hmax : IsGreatest (Set.range χ) (sSup (Set.range χ)) :=
    ⟨hne.csSup_mem hfinite, fun _ h => le_csSup hfinite.bddAbove h⟩
  refine ⟨hmax, ?_, ?_⟩
  · exact (prod_momentOp_cp_iff_chiSquared_le_of_factorization hq hn sites hexp hW hK _).mpr
      (fun a => hmax.2 (Set.mem_range_self a))
  · intro ε hε
    apply csSup_le hne
    rintro _ ⟨a, rfl⟩
    exact (prod_momentOp_cp_iff_chiSquared_le_of_factorization hq hn sites hexp hW hK ε).mp hε a

/-- Under the hypotheses of `prod_momentOp_cp_iff_chiSquared_le_of_factorization`,
the optimal error equals both the maximum absolute diagonal relative error and
the maximum column χ² divergence. The transition-matrix factorization is essential. -/
theorem prod_momentOp_optimal_error_eq_diagonal_of_factorization {n q s s' length length' : ℕ}
    (hq : 2 ≤ q) (hn : 0 < n) (sites : Fin length → (Fin s ↪ Fin n))
    {W : MatrixMap (Fin 2 → Fin (q ^ n)) (Fin 2 → Fin (q ^ n)) ℂ}
    {sitesW : Fin length' → (Fin s' ↪ Fin n)} :
    let Φ := fun block : Fin s ↪ Fin n => momentOp 2 ((haarProb (q ^ s)).map (localGate q block))
    let Ψ := fun block : Fin s' ↪ Fin n =>
      momentOp 2 ((haarProb (q ^ s')).map (localGate q block))
    let C := (List.ofFn fun i => Φ (sites i)).prod
    let H := momentOp 2 (haarProb (q ^ n))
    (∀ X : Matrix (Fin 2 → Fin (q ^ n)) (Fin 2 → Fin (q ^ n)) ℂ,
      C X = ∑ a : Fin n → Bool, ∑ b : Fin n → Bool,
        (transitionMatrix q C a b * (bitstringProjector q b * X).trace) •
          ((bitstringProjector q a).trace⁻¹ • bitstringProjector q a)) →
    W.dual = (List.ofFn fun i => Ψ (sitesW i)).prod →
    transitionMatrix q C = transitionMatrix q W * transitionMatrix q W.dual →
    let χ := fun a : Fin n → Bool => chiSquared
      (fun x => (transitionMatrix q W.dual x a).re)
      (fun x => (transitionMatrix q H x a).re)
    let D := fun a : Fin n → Bool =>
      |(transitionMatrix q C a a).re / (transitionMatrix q H a a).re - 1|
    let εopt := sInf {ε : ℝ |
      MatrixMap.IsCompletelyPositive (C - ((1 - ε : ℝ) : ℂ) • H) ∧
      MatrixMap.IsCompletelyPositive (((1 + ε : ℝ) : ℂ) • H - C)}
    εopt = sSup (Set.range D) ∧ εopt = sSup (Set.range χ) ∧
      IsGreatest (Set.range D) εopt := by
  intro Φ Ψ C H hexp hW hK χ D εopt
  obtain ⟨_, hχmin⟩ := prod_momentOp_chiSquared_max_isLeast_of_factorization hq hn sites hexp hW hK
  have hopt : εopt = sSup (Set.range χ) := hχmin.csInf_eq
  have hdiag : ∀ a, D a ≤ sSup (Set.range χ) := by
    intro a
    have he := transitionMatrix_entrywise_of_cp hq _ hχmin.1 a a
    have hpos : 0 < (transitionMatrix q H a a).re := by
      refine lt_of_le_of_ne
        (Complex.nonneg_iff.mp (transitionMatrix_haarMoment_nonneg hq a a)).1 ?_
      exact Ne.symm ((transitionMatrix_haarMoment_re_ne_zero_iff hq hn a a).mpr rfl)
    have hdiv := (div_le_iff₀ hpos).mpr he
    rw [← abs_of_pos hpos, ← abs_div, abs_of_pos hpos, sub_div, div_self hpos.ne'] at hdiv
    exact hdiv
  have hχdiag (a : Fin n → Bool) : χ a ≤ D a := by
    dsimp only [χ, D]
    rw [transitionMatrix_diagonal_eq_chiSquared_of_factorization hq hn hW hK]
    exact le_abs_self _
  have hfinite := Set.finite_range D
  have hne := Set.range_nonempty D
  have heq : sSup (Set.range D) = sSup (Set.range χ) := by
    apply le_antisymm
    · apply csSup_le hne
      rintro _ ⟨a, rfl⟩
      exact hdiag a
    · apply csSup_le (Set.range_nonempty χ)
      rintro _ ⟨a, rfl⟩
      exact (hχdiag a).trans (le_csSup hfinite.bddAbove (Set.mem_range_self a))
  refine ⟨hopt.trans heq.symm, hopt, ?_⟩
  rw [hopt, ← heq]
  exact ⟨hne.csSup_mem hfinite, fun _ h => le_csSup hfinite.bddAbove h⟩

/-! ### Periodic brickwork -/

/-- The maximum relative entrywise error is attained and is the least error satisfying
both relative complete-positivity inequalities. Only positive Haar entries are
included: these are precisely the equal-parity pairs. All omitted entries vanish
for both channels, so they impose no constraint and no `0 / 0` convention is used.
The depth is positive, as required by the operator expansion from the first complete matching. -/
theorem brickworkMoment_optimal_error_isLeast {q m : ℕ}
    (hq : 2 ≤ q) (hm : 0 < m) (depth : ℕ) :
    let Φ := fun block : Fin 2 ↪ Fin (2 * m) =>
      momentOp 2 ((haarProb (q ^ 2)).map (localGate q block))
    let circuit := fun depth : ℕ =>
      (List.ofFn fun t : Fin depth => (List.ofFn fun g : Fin m =>
        Φ ((Function.Embedding.sectR g (Fin 2)).trans
          (ringPairs m t).toEmbedding)).prod).prod
    let C := circuit (depth + 1)
    let H := momentOp 2 (haarProb (q ^ (2 * m)))
    let K := fun a b : Fin (2 * m) → Bool =>
      (transitionMatrix q (circuit (depth + 1)) a b).re
    let J := fun a b : Fin (2 * m) → Bool =>
      (transitionMatrix q (momentOp 2 (haarProb (q ^ (2 * m)))) a b).re
    let errors : Set ℝ := {r | ∃ a b, 0 < J a b ∧ r = |K a b - J a b| / J a b}
    IsGreatest errors (sSup errors) ∧
      IsLeast {ε : ℝ |
        MatrixMap.IsCompletelyPositive (C - ((1 - ε : ℝ) : ℂ) • H) ∧
        MatrixMap.IsCompletelyPositive (((1 + ε : ℝ) : ℂ) • H - C)} (sSup errors) := by
  intro Φ circuit
  have hexp := brickworkMoment_operator_expansion hq m depth
  let sites := (List.ofFn fun t : Fin (depth + 1) =>
    List.ofFn fun g : Fin m => (Function.Embedding.sectR g (Fin 2)).trans
      (ringPairs m t).toEmbedding).flatten.get
  have hflat := brickworkMoment_eq_prod_momentOp q 2 m (depth + 1)
  change circuit (depth + 1) = (List.ofFn fun i => Φ (sites i)).prod at hflat
  change ∀ X, circuit (depth + 1) X =
    ∑ a : Fin (2 * m) → Bool, ∑ b : Fin (2 * m) → Bool,
      (transitionMatrix q (circuit (depth + 1)) a b * (bitstringProjector q b * X).trace) •
        ((bitstringProjector q a).trace⁻¹ • bitstringProjector q a) at hexp
  rw [hflat] at hexp ⊢
  exact prod_momentOp_optimal_error_isLeast hq (by omega) sites hexp

/-- Entrywise optimality: the infimum of admissible CP errors equals the attained finite
maximum of the relative entrywise errors on the Haar support. -/
theorem brickworkMoment_optimal_error_eq {q m : ℕ}
    (hq : 2 ≤ q) (hm : 0 < m) (depth : ℕ) :
    let Φ := fun block : Fin 2 ↪ Fin (2 * m) =>
      momentOp 2 ((haarProb (q ^ 2)).map (localGate q block))
    let circuit := fun depth : ℕ =>
      (List.ofFn fun t : Fin depth => (List.ofFn fun g : Fin m =>
        Φ ((Function.Embedding.sectR g (Fin 2)).trans
          (ringPairs m t).toEmbedding)).prod).prod
    let C := circuit (depth + 1)
    let H := momentOp 2 (haarProb (q ^ (2 * m)))
    let K := fun a b : Fin (2 * m) → Bool =>
      (transitionMatrix q (circuit (depth + 1)) a b).re
    let J := fun a b : Fin (2 * m) → Bool =>
      (transitionMatrix q (momentOp 2 (haarProb (q ^ (2 * m)))) a b).re
    let errors : Set ℝ := {r | ∃ a b, 0 < J a b ∧ r = |K a b - J a b| / J a b}
    sInf {ε : ℝ |
      MatrixMap.IsCompletelyPositive (C - ((1 - ε : ℝ) : ℂ) • H) ∧
      MatrixMap.IsCompletelyPositive (((1 + ε : ℝ) : ℂ) • H - C)} = sSup errors := by
  intro Φ circuit
  exact (brickworkMoment_optimal_error_isLeast hq hm depth).2.csInf_eq

/-- The paper's operators `P_a = 2^n • bitstringProjector q a` give the same
relative error as the transition entries. The positive-support hypothesis also
proves positivity of the denominator in the paper's trace quotient. -/
theorem brickworkMoment_relative_error_eq_trace {q m : ℕ}
    (hq : 2 ≤ q) (depth : ℕ) (a b : Fin (2 * m) → Bool)
    (hab : 0 < (transitionMatrix q (momentOp 2 (haarProb (q ^ (2 * m)))) a b).re) :
    let Φ := fun block : Fin 2 ↪ Fin (2 * m) =>
      momentOp 2 ((haarProb (q ^ 2)).map (localGate q block))
    let circuit := fun depth : ℕ =>
      (List.ofFn fun t : Fin depth => (List.ofFn fun g : Fin m =>
        Φ ((Function.Embedding.sectR g (Fin 2)).trans
          (ringPairs m t).toEmbedding)).prod).prod
    let P := fun c : Fin (2 * m) → Bool =>
      (2 ^ (2 * m) : ℂ) • bitstringProjector q c
    let C := circuit (depth + 1)
    let H := momentOp 2 (haarProb (q ^ (2 * m)))
    0 < (P a * H (P b)).trace.re ∧
      |(transitionMatrix q (circuit (depth + 1)) a b).re -
        (transitionMatrix q (momentOp 2 (haarProb (q ^ (2 * m)))) a b).re| /
          (transitionMatrix q (momentOp 2 (haarProb (q ^ (2 * m)))) a b).re =
        ‖(P a * (C (P b) - H (P b))).trace‖ / (P a * H (P b)).trace.re := by
  intro Φ circuit
  let sites := (List.ofFn fun t : Fin (depth + 1) =>
    List.ofFn fun g : Fin m => (Function.Embedding.sectR g (Fin 2)).trans
      (ringPairs m t).toEmbedding).flatten.get
  have hflat := brickworkMoment_eq_prod_momentOp q 2 m (depth + 1)
  change circuit (depth + 1) = (List.ofFn fun i => Φ (sites i)).prod at hflat
  rw [hflat]
  exact prod_momentOp_relative_error_eq_trace hq sites a b hab

/-- Relative CP approximation at odd depth is equivalent to a uniform bound on
`χ²(Λ̃ e_a ‖ π)`, where `Λ̃` comes from the trace dual of the first `L+1` layers. -/
theorem brickworkMoment_cp_iff_chiSquared_le {q m : ℕ}
    (hq : 2 ≤ q) (hm : 0 < m) (L : ℕ) (ε : ℝ) :
    let Φ := fun block : Fin 2 ↪ Fin (2 * m) =>
      momentOp 2 ((haarProb (q ^ 2)).map (localGate q block))
    let circuit := fun depth : ℕ =>
      (List.ofFn fun t : Fin depth => (List.ofFn fun g : Fin m =>
        Φ ((Function.Embedding.sectR g (Fin 2)).trans
          (ringPairs m t).toEmbedding)).prod).prod
    (let C := circuit (2 * L + 1)
    let H := momentOp 2 (haarProb (q ^ (2 * m)))
    MatrixMap.IsCompletelyPositive (C - ((1 - ε : ℝ) : ℂ) • H) ∧
      MatrixMap.IsCompletelyPositive (((1 + ε : ℝ) : ℂ) • H - C)) ↔
      ∀ a : Fin (2 * m) → Bool,
        chiSquared
          (fun x => (transitionMatrix q (circuit (L + 1)).dual x a).re)
          (fun x =>
            (transitionMatrix q (momentOp 2 (haarProb (q ^ (2 * m)))) x a).re) ≤
            ε := by
  intro Φ circuit
  have hexp := brickworkMoment_operator_expansion hq m (2 * L)
  have hK := brickworkMoment_transitionMatrix_mul_dual_self hq m L
  let sites := (List.ofFn fun t : Fin (2 * L + 1) =>
    List.ofFn fun g : Fin m => (Function.Embedding.sectR g (Fin 2)).trans
      (ringPairs m t).toEmbedding).flatten.get
  have hflat := brickworkMoment_eq_prod_momentOp q 2 m (2 * L + 1)
  change circuit (2 * L + 1) = (List.ofFn fun i => Φ (sites i)).prod at hflat
  change ∀ X, circuit (2 * L + 1) X =
    ∑ a : Fin (2 * m) → Bool, ∑ b : Fin (2 * m) → Bool,
      (transitionMatrix q (circuit (2 * L + 1)) a b * (bitstringProjector q b * X).trace) •
        ((bitstringProjector q a).trace⁻¹ • bitstringProjector q a) at hexp
  change transitionMatrix q (circuit (2 * L + 1)) = _ at hK
  rw [hflat] at hexp hK ⊢
  exact prod_momentOp_cp_iff_chiSquared_le_of_factorization hq (by omega) sites hexp
    (brickworkMoment_dual q 2 m (L + 1)) hK ε

/-- The maximum column divergence `χ²(Λ̃ e_a ‖ π)` is attained and is the least
error satisfying both relative CP inequalities at `2*L+1` matching layers. -/
theorem brickworkMoment_chiSquared_max_isLeast {q m : ℕ}
    (hq : 2 ≤ q) (hm : 0 < m) (L : ℕ) :
    let Φ := fun block : Fin 2 ↪ Fin (2 * m) =>
      momentOp 2 ((haarProb (q ^ 2)).map (localGate q block))
    let circuit := fun depth : ℕ =>
      (List.ofFn fun t : Fin depth => (List.ofFn fun g : Fin m =>
        Φ ((Function.Embedding.sectR g (Fin 2)).trans
          (ringPairs m t).toEmbedding)).prod).prod
    let C := circuit (2 * L + 1)
    let H := momentOp 2 (haarProb (q ^ (2 * m)))
    let χ := fun a : Fin (2 * m) → Bool => chiSquared
      (fun x => (transitionMatrix q (circuit (L + 1)).dual x a).re)
      (fun x => (transitionMatrix q (momentOp 2 (haarProb (q ^ (2 * m)))) x a).re)
    IsGreatest (Set.range χ) (sSup (Set.range χ)) ∧
      IsLeast {ε : ℝ |
        MatrixMap.IsCompletelyPositive (C - ((1 - ε : ℝ) : ℂ) • H) ∧
        MatrixMap.IsCompletelyPositive (((1 + ε : ℝ) : ℂ) • H - C)}
        (sSup (Set.range χ)) := by
  intro Φ circuit
  have hexp := brickworkMoment_operator_expansion hq m (2 * L)
  have hK := brickworkMoment_transitionMatrix_mul_dual_self hq m L
  let sites := (List.ofFn fun t : Fin (2 * L + 1) =>
    List.ofFn fun g : Fin m => (Function.Embedding.sectR g (Fin 2)).trans
      (ringPairs m t).toEmbedding).flatten.get
  have hflat := brickworkMoment_eq_prod_momentOp q 2 m (2 * L + 1)
  change circuit (2 * L + 1) = (List.ofFn fun i => Φ (sites i)).prod at hflat
  change ∀ X, circuit (2 * L + 1) X =
    ∑ a : Fin (2 * m) → Bool, ∑ b : Fin (2 * m) → Bool,
      (transitionMatrix q (circuit (2 * L + 1)) a b * (bitstringProjector q b * X).trace) •
        ((bitstringProjector q a).trace⁻¹ • bitstringProjector q a) at hexp
  change transitionMatrix q (circuit (2 * L + 1)) = _ at hK
  rw [hflat] at hexp hK ⊢
  exact prod_momentOp_chiSquared_max_isLeast_of_factorization hq (by omega) sites hexp
    (brickworkMoment_dual q 2 m (L + 1)) hK

/-- The optimal relative CP error equals both the attained maximum absolute
diagonal relative error and the maximum `χ²(Λ̃ e_a ‖ π)`. The proof uses the
circuit factorization `Φ = Ψ.dual * Ψ`, not self-duality alone. -/
theorem brickworkMoment_optimal_error_eq_diagonal {q m : ℕ}
    (hq : 2 ≤ q) (hm : 0 < m) (L : ℕ) :
    let Φ := fun block : Fin 2 ↪ Fin (2 * m) =>
      momentOp 2 ((haarProb (q ^ 2)).map (localGate q block))
    let circuit := fun depth : ℕ =>
      (List.ofFn fun t : Fin depth => (List.ofFn fun g : Fin m =>
        Φ ((Function.Embedding.sectR g (Fin 2)).trans
          (ringPairs m t).toEmbedding)).prod).prod
    let C := circuit (2 * L + 1)
    let H := momentOp 2 (haarProb (q ^ (2 * m)))
    let χ := fun a : Fin (2 * m) → Bool => chiSquared
      (fun x => (transitionMatrix q (circuit (L + 1)).dual x a).re)
      (fun x => (transitionMatrix q (momentOp 2 (haarProb (q ^ (2 * m)))) x a).re)
    let D := fun a : Fin (2 * m) → Bool =>
      |(transitionMatrix q (circuit (2 * L + 1)) a a).re /
        (transitionMatrix q (momentOp 2 (haarProb (q ^ (2 * m)))) a a).re - 1|
    let εopt := sInf {ε : ℝ |
      MatrixMap.IsCompletelyPositive (C - ((1 - ε : ℝ) : ℂ) • H) ∧
      MatrixMap.IsCompletelyPositive (((1 + ε : ℝ) : ℂ) • H - C)}
    εopt = sSup (Set.range D) ∧ εopt = sSup (Set.range χ) ∧
      IsGreatest (Set.range D) εopt := by
  intro Φ circuit
  have hexp := brickworkMoment_operator_expansion hq m (2 * L)
  have hK := brickworkMoment_transitionMatrix_mul_dual_self hq m L
  let sites := (List.ofFn fun t : Fin (2 * L + 1) =>
    List.ofFn fun g : Fin m => (Function.Embedding.sectR g (Fin 2)).trans
      (ringPairs m t).toEmbedding).flatten.get
  have hflat := brickworkMoment_eq_prod_momentOp q 2 m (2 * L + 1)
  change circuit (2 * L + 1) = (List.ofFn fun i => Φ (sites i)).prod at hflat
  change ∀ X, circuit (2 * L + 1) X =
    ∑ a : Fin (2 * m) → Bool, ∑ b : Fin (2 * m) → Bool,
      (transitionMatrix q (circuit (2 * L + 1)) a b * (bitstringProjector q b * X).trace) •
        ((bitstringProjector q a).trace⁻¹ • bitstringProjector q a) at hexp
  change transitionMatrix q (circuit (2 * L + 1)) = _ at hK
  rw [hflat] at hexp hK ⊢
  exact prod_momentOp_optimal_error_eq_diagonal_of_factorization hq (by omega) sites hexp
    (brickworkMoment_dual q 2 m (L + 1)) hK

/-- The diagonal relative error, using the manuscript's trace-one
`Π_a = P_a / Tr(P_a)`. The denominator is positive and the complex trace norm
agrees with the absolute relative diagonal coefficient. -/
theorem brickworkMoment_diagonal_error_eq_normalized_trace {q m : ℕ}
    (hq : 2 ≤ q) (hm : 0 < m) (depth : ℕ) (a : Fin (2 * m) → Bool) :
    let Φ := fun block : Fin 2 ↪ Fin (2 * m) =>
      momentOp 2 ((haarProb (q ^ 2)).map (localGate q block))
    let circuit := fun depth : ℕ =>
      (List.ofFn fun t : Fin depth => (List.ofFn fun g : Fin m =>
        Φ ((Function.Embedding.sectR g (Fin 2)).trans
          (ringPairs m t).toEmbedding)).prod).prod
    let Pi_a := (bitstringProjector q a).trace⁻¹ • bitstringProjector q a
    let C := circuit (depth + 1)
    let H := momentOp 2 (haarProb (q ^ (2 * m)))
    0 < (Pi_a * H Pi_a).trace.re ∧
      |(transitionMatrix q (circuit (depth + 1)) a a).re /
        (transitionMatrix q (momentOp 2 (haarProb (q ^ (2 * m)))) a a).re - 1| =
        ‖(Pi_a * C Pi_a).trace / (Pi_a * H Pi_a).trace - 1‖ := by
  intro Φ circuit
  let sites := (List.ofFn fun t : Fin (depth + 1) =>
    List.ofFn fun g : Fin m => (Function.Embedding.sectR g (Fin 2)).trans
      (ringPairs m t).toEmbedding).flatten.get
  have hflat := brickworkMoment_eq_prod_momentOp q 2 m (depth + 1)
  change circuit (depth + 1) = (List.ofFn fun i => Φ (sites i)).prod at hflat
  rw [hflat]
  exact prod_momentOp_diagonal_error_eq_normalized_trace hq (by omega) sites a

end SchurWeyl.BrickworkDesign
