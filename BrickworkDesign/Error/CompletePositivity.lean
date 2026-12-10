/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import BrickworkDesign.Error.DiagonalError
import QuantumInfo.Channels.Dual

/-!
# Relative complete positivity and transition entries

A positive operator expansion is completely positive, as follows from its Choi
matrix. Applying this fact to the circuit and Haar expansions in `P_a` and
`Π_a` turns entrywise relative bounds on `Λ` into CP-order inequalities valid
with arbitrary ancillas. Testing the CP differences on `Π_b` against
`P_a / 2^n` gives the converse.

The forward implication uses an expansion valid for every input. The converse
holds for arbitrary linear maps on matrices over two copies. `OpenChainError`
specializes these results to the open chain; the final periodic theorem here
retains a uniform bound on `χ²(Λ̃ e_a ‖ π)` as a premise.
-/

noncomputable section
open MeasureTheory
open scoped BigOperators Matrix Kronecker ComplexOrder MatrixOrder
open SchurWeyl.Circuits
namespace SchurWeyl.BrickworkDesign

/-- A finite measure-and-prepare expansion with nonnegative coefficients is
completely positive. The input effect is transposed in the Choi matrix. -/
theorem isCompletelyPositive_of_posSemidef_expansion
    {I J A B : Type*} [Fintype I] [Fintype J] [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B]
    (M : MatrixMap A B ℂ) (P : I → Matrix B B ℂ) (Q : J → Matrix A A ℂ)
    (c : I → J → ℂ) (hP : ∀ i, (P i).PosSemidef) (hQ : ∀ j, (Q j).PosSemidef)
    (hc : ∀ i j, 0 ≤ c i j)
    (hM : ∀ X, M X = ∑ i, ∑ j, (c i j * (Q j * X).trace) • P i) :
    M.IsCompletelyPositive := by
  classical
  apply (MatrixMap.choi_PSD_iff_CP_map M).2
  have heq : M.choi_matrix = ∑ i, ∑ j, c i j • (P i ⊗ₖ (Q j).transpose) := by
    ext ⟨b, a⟩ ⟨b', a'⟩
    simp only [MatrixMap.choi_matrix, hM, Matrix.sum_apply, Matrix.smul_apply,
      smul_eq_mul, Matrix.kronecker_apply, Matrix.transpose_apply]
    congr 1
    funext i
    congr 1
    funext j
    rw [Matrix.trace_mul_single]
    simp only [MulOpposite.op_one, one_smul]
    ring
  rw [heq]
  apply Matrix.posSemidef_sum
  intro i _
  apply Matrix.posSemidef_sum
  intro j _
  exact (Matrix.PosSemidef.PosSemidef_kronecker (hP i) (hQ j).transpose).smul (hc i j)

private theorem normalized_projector_posSemidef {n q : ℕ} (hq : 2 ≤ q)
    (a : Fin n → Bool) :
    ((bitstringProjector q a).trace⁻¹ • bitstringProjector q a).PosSemidef := by
  apply (bitstringProjector_posSemidef q a).smul
  rw [trace_bitstringProjector_eq_ofReal, ← Complex.ofReal_inv, Complex.zero_le_real]
  apply inv_nonneg.mpr
  have hp := trace_bitstringProjector_re_pos hq a
  rw [trace_bitstringProjector_eq_ofReal, Complex.ofReal_re] at hp
  exact hp.le

private theorem expansion_sub {I J A : Type*} [Fintype I] [Fintype J] [Fintype A]
    (M N : MatrixMap A A ℂ) (P : I → Matrix A A ℂ) (Q : J → Matrix A A ℂ)
    (c d : I → J → ℂ)
    (hM : ∀ X, M X = ∑ i, ∑ j, (c i j * (Q j * X).trace) • P i)
    (hN : ∀ X, N X = ∑ i, ∑ j, (d i j * (Q j * X).trace) • P i)
    (u v : ℂ) (X : Matrix A A ℂ) :
    (u • M - v • N) X =
      ∑ i, ∑ j, ((u * c i j - v * d i j) * (Q j * X).trace) • P i := by
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, hM, hN,
    Finset.smul_sum, smul_smul, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [← sub_smul]
  congr 1
  ring

/-- Entrywise relative bounds on the transition matrix of a physical circuit with an
operator expansion valid for every input imply both CP-order inequalities for arbitrary
ancillas. Both the periodic and the open brickwork circuits have such an
expansion. -/
theorem prod_momentOp_cp_of_entrywise {n q s length : ℕ} (hq : 2 ≤ q) (hn : 0 < n)
    (sites : Fin length → (Fin s ↪ Fin n)) {ε : ℝ} :
    let Φ := fun block : Fin s ↪ Fin n => momentOp 2 ((haarProb (q ^ s)).map (localGate q block))
    let C := (List.ofFn fun i => Φ (sites i)).prod
    let H := momentOp 2 (haarProb (q ^ n))
    (∀ X : Matrix (Fin 2 → Fin (q ^ n)) (Fin 2 → Fin (q ^ n)) ℂ,
      C X = ∑ a : Fin n → Bool, ∑ b : Fin n → Bool,
        (transitionMatrix q C a b * (bitstringProjector q b * X).trace) •
          ((bitstringProjector q a).trace⁻¹ • bitstringProjector q a)) →
    (∀ a b : Fin n → Bool,
      |(transitionMatrix q C a b).re - (transitionMatrix q H a b).re| ≤
        ε * (transitionMatrix q H a b).re) →
    MatrixMap.IsCompletelyPositive (C - ((1 - ε : ℝ) : ℂ) • H) ∧
      MatrixMap.IsCompletelyPositive (((1 + ε : ℝ) : ℂ) • H - C) := by
  classical
  intro Φ C H hexp hK
  let Q := fun a : Fin n → Bool => bitstringProjector q a
  let P := fun a : Fin n → Bool => (bitstringProjector q a).trace⁻¹ • Q a
  let c := transitionMatrix q C
  let d := transitionMatrix q H
  have hP (a : Fin n → Bool) : (P a).PosSemidef := normalized_projector_posSemidef hq a
  have hQ (a : Fin n → Bool) : (Q a).PosSemidef := bitstringProjector_posSemidef q a
  have hC (X) : C X = ∑ a, ∑ b, (c a b * (Q b * X).trace) • P a := hexp X
  have hH (X) : H X = ∑ a, ∑ b, (d a b * (Q b * X).trace) • P a :=
    haarMoment_operator_expansion hq hn X
  have hc (a b : Fin n → Bool) : c a b = ((c a b).re : ℂ) :=
    transitionMatrix_prod_momentOp_eq_re hq sites a b
  have hd (a b : Fin n → Bool) : d a b = ((d a b).re : ℂ) :=
    Complex.eq_re_of_ofReal_le (transitionMatrix_haarMoment_nonneg hq a b)
  have hlo (a b : Fin n → Bool) :
      0 ≤ c a b - ((1 - ε : ℝ) : ℂ) * d a b := by
    rw [hc, hd, ← Complex.ofReal_mul, ← Complex.ofReal_sub, Complex.zero_le_real]
    have ht := (abs_le.mp (hK a b)).1
    change -(ε * (d a b).re) ≤ (c a b).re - (d a b).re at ht
    nlinarith
  have hhi (a b : Fin n → Bool) :
      0 ≤ ((1 + ε : ℝ) : ℂ) * d a b - c a b := by
    rw [hc, hd, ← Complex.ofReal_mul, ← Complex.ofReal_sub, Complex.zero_le_real]
    have ht := (abs_le.mp (hK a b)).2
    change (c a b).re - (d a b).re ≤ ε * (d a b).re at ht
    nlinarith
  constructor
  · have hcp := isCompletelyPositive_of_posSemidef_expansion
      (1 • C - ((1 - ε : ℝ) : ℂ) • H) P Q
      (fun a b => 1 * c a b - ((1 - ε : ℝ) : ℂ) * d a b)
      hP hQ (by simpa only [one_mul] using hlo)
      (expansion_sub C H P Q c d hC hH 1 _)
    simpa only [one_smul] using hcp
  · have hcp := isCompletelyPositive_of_posSemidef_expansion
      (((1 + ε : ℝ) : ℂ) • H - 1 • C) P Q
      (fun a b => ((1 + ε : ℝ) : ℂ) * d a b - 1 * c a b)
      hP hQ (by simpa only [one_mul] using hhi)
      (expansion_sub H C P Q d c hH hC _ 1)
    simpa only [one_smul] using hcp

/-- The relative CP inequalities force every transition coefficient bound, for any
linear map on matrices over two copies. Testing each CP difference on a normalized operator Π_b and
taking its overlap with a positive projector P_a / 2^n proves the converse of
`prod_momentOp_cp_of_entrywise`, without any mixing hypothesis. -/
theorem transitionMatrix_entrywise_of_cp {n q : ℕ} (hq : 2 ≤ q)
    (T : MatrixMap (Fin 2 → Fin (q ^ n)) (Fin 2 → Fin (q ^ n)) ℂ) {ε : ℝ}
    (hCP :
      let H := momentOp 2 (haarProb (q ^ n))
      MatrixMap.IsCompletelyPositive (T - ((1 - ε : ℝ) : ℂ) • H) ∧
        MatrixMap.IsCompletelyPositive (((1 + ε : ℝ) : ℂ) • H - T)) :
    ∀ a b : Fin n → Bool,
      |(transitionMatrix q T a b).re -
          (transitionMatrix q (momentOp 2 (haarProb (q ^ n))) a b).re| ≤
        ε * (transitionMatrix q (momentOp 2 (haarProb (q ^ n))) a b).re := by
  rcases hCP with ⟨hlo, hhi⟩
  intro a b
  have hlo' := (bitstringProjector_posSemidef q a).trace_mul_nonneg
    (hlo.IsPositive (normalized_projector_posSemidef hq b))
  have hhi' := (bitstringProjector_posSemidef q a).trace_mul_nonneg
    (hhi.IsPositive (normalized_projector_posSemidef hq b))
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, Matrix.mul_sub,
    Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul,
    ← transitionMatrix_eq_trace] at hlo' hhi'
  have hl := (Complex.nonneg_iff.mp hlo').1
  have hh := (Complex.nonneg_iff.mp hhi').1
  simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero] at hl hh
  exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

/-- Entrywise relative bounds on the actual transition matrix imply both CP-order
inequalities for every positive brickwork depth and arbitrary ancillas. -/
theorem brickworkMoment_cp_of_entrywise {q m : ℕ} (hq : 2 ≤ q) (hm : 0 < m)
    (depth : ℕ) {ε : ℝ} :
    let Φ := fun block : Fin 2 ↪ Fin (2 * m) =>
      momentOp 2 ((haarProb (q ^ 2)).map (localGate q block))
    let circuit := fun depth : ℕ =>
      (List.ofFn fun t : Fin depth => (List.ofFn fun g : Fin m =>
        Φ ((Function.Embedding.sectR g (Fin 2)).trans
          (ringPairs m t).toEmbedding)).prod).prod
    ∀ (_hK : ∀ a b : Fin (2 * m) → Bool,
      |(transitionMatrix q (circuit (depth + 1)) a b).re -
          (transitionMatrix q (momentOp 2 (haarProb (q ^ (2 * m)))) a b).re| ≤
        ε * (transitionMatrix q (momentOp 2 (haarProb (q ^ (2 * m)))) a b).re),
    let C := circuit (depth + 1)
    let H := momentOp 2 (haarProb (q ^ (2 * m)))
    MatrixMap.IsCompletelyPositive (C - ((1 - ε : ℝ) : ℂ) • H) ∧
      MatrixMap.IsCompletelyPositive (((1 + ε : ℝ) : ℂ) • H - C) := by
  intro Φ circuit hK
  let sites := (List.ofFn fun t : Fin (depth + 1) =>
    List.ofFn fun g : Fin m => (Function.Embedding.sectR g (Fin 2)).trans
      (ringPairs m t).toEmbedding).flatten.get
  have hflat := brickworkMoment_eq_prod_momentOp q 2 m (depth + 1)
  change circuit (depth + 1) = (List.ofFn fun i => Φ (sites i)).prod at hflat
  have hcp := prod_momentOp_cp_of_entrywise hq (by omega) sites (ε := ε)
  dsimp only [Φ] at hflat
  dsimp only at hcp
  rw [← hflat] at hcp
  exact hcp (brickworkMoment_operator_expansion hq m depth) hK

/-- The relative CP inequalities force every physical transition coefficient bound.
Testing each CP difference on a normalized operator Π_b and taking its overlap with a
positive projector P_a / 2^n proves the converse, without any mixing hypothesis. -/
theorem brickworkMoment_entrywise_of_cp {q m : ℕ} (hq : 2 ≤ q)
    (depth : ℕ) {ε : ℝ} :
    let Φ := fun block : Fin 2 ↪ Fin (2 * m) =>
      momentOp 2 ((haarProb (q ^ 2)).map (localGate q block))
    let circuit := fun depth : ℕ =>
      (List.ofFn fun t : Fin depth => (List.ofFn fun g : Fin m =>
        Φ ((Function.Embedding.sectR g (Fin 2)).trans
          (ringPairs m t).toEmbedding)).prod).prod
    ∀ (_hCP :
      let C := circuit (depth + 1)
      let H := momentOp 2 (haarProb (q ^ (2 * m)))
      MatrixMap.IsCompletelyPositive (C - ((1 - ε : ℝ) : ℂ) • H) ∧
        MatrixMap.IsCompletelyPositive (((1 + ε : ℝ) : ℂ) • H - C)),
    ∀ a b : Fin (2 * m) → Bool,
      |(transitionMatrix q (circuit (depth + 1)) a b).re -
          (transitionMatrix q (momentOp 2 (haarProb (q ^ (2 * m)))) a b).re| ≤
        ε * (transitionMatrix q (momentOp 2 (haarProb (q ^ (2 * m)))) a b).re := by
  intro Φ circuit hCP
  exact
    transitionMatrix_entrywise_of_cp hq _ hCP

/-- For positive-depth brickwork, the manuscript's relative CP inequalities are
exactly the division-free bounds on all transition coefficients. Entries across
parity vanish; no division by a zero Haar coefficient is used. -/
theorem brickworkMoment_cp_iff_entrywise {q m : ℕ} (hq : 2 ≤ q) (hm : 0 < m)
    (depth : ℕ) (ε : ℝ) :
    let Φ := fun block : Fin 2 ↪ Fin (2 * m) =>
      momentOp 2 ((haarProb (q ^ 2)).map (localGate q block))
    let circuit := fun depth : ℕ =>
      (List.ofFn fun t : Fin depth => (List.ofFn fun g : Fin m =>
        Φ ((Function.Embedding.sectR g (Fin 2)).trans
          (ringPairs m t).toEmbedding)).prod).prod
    (let C := circuit (depth + 1)
    let H := momentOp 2 (haarProb (q ^ (2 * m)))
    MatrixMap.IsCompletelyPositive (C - ((1 - ε : ℝ) : ℂ) • H) ∧
      MatrixMap.IsCompletelyPositive (((1 + ε : ℝ) : ℂ) • H - C)) ↔
      ∀ a b : Fin (2 * m) → Bool,
        |(transitionMatrix q (circuit (depth + 1)) a b).re -
            (transitionMatrix q (momentOp 2 (haarProb (q ^ (2 * m)))) a b).re| ≤
          ε * (transitionMatrix q (momentOp 2 (haarProb (q ^ (2 * m)))) a b).re := by
  intro Φ circuit
  exact
    ⟨brickworkMoment_entrywise_of_cp hq depth, brickworkMoment_cp_of_entrywise hq hm depth⟩

/-- A uniform bound on χ²(Λ̃ e_a ‖ π) implies the manuscript's two
relative CP bounds at literal depth `2*h+1`. The mixing estimate remains the
only probabilistic premise; the operator expansion and CP comparison are discharged here. -/
theorem brickworkMoment_cp_of_chiSquared {q m : ℕ} (hq : 2 ≤ q) (hm : 0 < m)
    (h : ℕ) {ε : ℝ} :
    let Φ := fun block : Fin 2 ↪ Fin (2 * m) =>
      momentOp 2 ((haarProb (q ^ 2)).map (localGate q block))
    let circuit := fun depth : ℕ =>
      (List.ofFn fun t : Fin depth => (List.ofFn fun g : Fin m =>
        Φ ((Function.Embedding.sectR g (Fin 2)).trans
          (ringPairs m t).toEmbedding)).prod).prod
    ∀ (_hχ : ∀ b : Fin (2 * m) → Bool,
      chiSquared
        (fun x => (transitionMatrix q (circuit (h + 1)).dual x b).re)
        (fun x => (transitionMatrix q (momentOp 2 (haarProb (q ^ (2 * m)))) x b).re) ≤ ε),
    let C := circuit (2 * h + 1)
    let H := momentOp 2 (haarProb (q ^ (2 * m)))
    MatrixMap.IsCompletelyPositive (C - ((1 - ε : ℝ) : ℂ) • H) ∧
      MatrixMap.IsCompletelyPositive (((1 + ε : ℝ) : ℂ) • H - C) := by
  intro Φ circuit hχ
  exact
    brickworkMoment_cp_of_entrywise hq hm (2 * h)
      (brickworkMoment_entrywise_le_of_chiSquared hq hm h hχ)

end SchurWeyl.BrickworkDesign
