/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import BrickworkDesign.Error.SectorHalfWord
import QuantumInfo.Channels.Dual

/-!
# Physical sector bounds and relative complete positivity

A nonnegative measure-and-prepare expansion has a positive Choi matrix:
its input effects are transposed, and its output states are not. Applying
this finite fact to the full-input sector expansions of brickwork and Haar
turns coefficient bounds into the manuscript's two CP inequalities. Testing
the CP differences on normalized sectors proves the converse, giving an exact
criterion for each error parameter.

The final theorem consumes a uniform physical half-word χ² estimate. All
coordinate, sector, support and complete-positivity obligations are proved here.
`OpenDesignBound` proves the estimate for the open chain; for the periodic chain
`DesignBound` keeps it as a hypothesis.
No new circuit, channel, order or probability-law definition is introduced.
The forward bridge holds for any physical circuit with a full-input sector
expansion, and the converse for any superoperator; `OpenSectors` applies both
to the open chain.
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

set_option maxRecDepth 2048 in
private theorem matrix_sector_expansion {n q : ℕ} (T : (EuclideanSpace ℂ ((Fin 2 → Fin (q ^ n)) × (Fin 2 → Fin (q ^ n))) →L[ℂ] EuclideanSpace ℂ ((Fin 2 → Fin (q ^ n)) × (Fin 2 → Fin (q ^ n)))))
    (hT : ∀ X : Module.End ℂ (TensV (q ^ n) 2), (endVec.symm.conj T.toLinearMap) X =
      ∑ a : Fin n → Bool, ∑ b : Fin n → Bool,
        (twoCopySectorKernel q T a b *
          LinearMap.trace ℂ (TensV (q ^ n) 2) (twoCopySector q b * X)) •
          ((LinearMap.trace ℂ (TensV (q ^ n) 2) (twoCopySector q a))⁻¹ •
            twoCopySector q a)) (X : Matrix (Fin 2 → Fin (q ^ n)) (Fin 2 → Fin (q ^ n)) ℂ) :
    (toEndMatrix (q ^ n) 2).conj (endVec.symm.conj T.toLinearMap) X =
      ∑ a : Fin n → Bool, ∑ b : Fin n → Bool,
        (twoCopySectorKernel q T a b *
          (toEndMatrix (q ^ n) 2 (twoCopySector q b) * X).trace) •
          ((LinearMap.trace ℂ (TensV (q ^ n) 2) (twoCopySector q a))⁻¹ •
            toEndMatrix (q ^ n) 2 (twoCopySector q a)) := by
  rw [LinearEquiv.conj_apply_apply, hT]
  simp only [map_sum, map_smul]
  congr 1
  funext a
  congr 1
  funext b
  rw [LinearMap.trace_eq_matrix_trace ℂ (tensorBasis (q ^ n) 2)]
  rw [show LinearMap.toMatrix (tensorBasis (q ^ n) 2) (tensorBasis (q ^ n) 2)
    (twoCopySector q b * (toEndMatrix (q ^ n) 2).symm X) =
      toEndMatrix (q ^ n) 2 (twoCopySector q b) * X by
        change toEndMatrix (q ^ n) 2 _ = _
        rw [toEndMatrix_mul, LinearEquiv.apply_symm_apply]]

private theorem normalized_sector_posSemidef {n q : ℕ} (hq : 2 ≤ q)
    (a : Fin n → Bool) :
    ((LinearMap.trace ℂ (TensV (q ^ n) 2) (twoCopySector q a))⁻¹ •
      toEndMatrix (q ^ n) 2 (twoCopySector q a)).PosSemidef := by
  apply (twoCopySector_posSemidef q a).smul
  rw [trace_twoCopySector_eq_ofReal, ← Complex.ofReal_inv, Complex.zero_le_real]
  apply inv_nonneg.mpr
  have hp := trace_twoCopySector_re_pos hq a
  rw [trace_twoCopySector_eq_ofReal, Complex.ofReal_re] at hp
  exact hp.le

set_option maxRecDepth 2048 in
private theorem matrix_sector_coefficient {n : ℕ} (q : ℕ)
    (T : (EuclideanSpace ℂ ((Fin 2 → Fin (q ^ n)) × (Fin 2 → Fin (q ^ n))) →L[ℂ] EuclideanSpace ℂ ((Fin 2 → Fin (q ^ n)) × (Fin 2 → Fin (q ^ n))))) (a b : Fin n → Bool) :
    twoCopySectorKernel q T a b =
      (toEndMatrix (q ^ n) 2 (twoCopySector q a) *
        (toEndMatrix (q ^ n) 2).conj (endVec.symm.conj T.toLinearMap)
          ((LinearMap.trace ℂ (TensV (q ^ n) 2) (twoCopySector q b))⁻¹ •
            toEndMatrix (q ^ n) 2 (twoCopySector q b))).trace := by
  rw [twoCopySectorKernel_eq_trace,
    LinearMap.trace_eq_matrix_trace ℂ (tensorBasis (q ^ n) 2)]
  change (toEndMatrix (q ^ n) 2 _).trace = _
  rw [toEndMatrix_mul, LinearEquiv.conj_apply_apply (toEndMatrix (q ^ n) 2),
    ← map_smul, LinearEquiv.symm_apply_apply]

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

/-- Entrywise relative bounds on the sector matrix of a physical circuit with a
full-input sector expansion imply both CP-order inequalities for arbitrary
ancillas. Both the periodic and the open brickwork circuits have such an
expansion. -/
theorem circuitMoment_cp_of_entrywise {n q s length : ℕ} (hq : 2 ≤ q) (hn : 0 < n)
    (sites : Fin length → (Fin s ↪ Fin n))
    (hexp : ∀ X : Module.End ℂ (TensV (q ^ n) 2),
      (endVec.symm.conj (circuitMoment q 2 sites).toLinearMap) X =
        ∑ a : Fin n → Bool, ∑ b : Fin n → Bool,
          (twoCopySectorKernel q (circuitMoment q 2 sites) a b *
            LinearMap.trace ℂ (TensV (q ^ n) 2) (twoCopySector q b * X)) •
            ((LinearMap.trace ℂ (TensV (q ^ n) 2) (twoCopySector q a))⁻¹ •
              twoCopySector q a))
    {ε : ℝ}
    (hK : ∀ a b : Fin n → Bool,
      |(twoCopySectorKernel q (circuitMoment q 2 sites) a b).re -
          (twoCopySectorKernel q (∫ U, vecActOn (k := 2) U ∂haarProb (q ^ n)) a b).re| ≤
        ε * (twoCopySectorKernel q (∫ U, vecActOn (k := 2) U ∂haarProb (q ^ n)) a b).re) :
    let C := (toEndMatrix (q ^ n) 2).conj
      (endVec.symm.conj (circuitMoment q 2 sites).toLinearMap)
    let H := (toEndMatrix (q ^ n) 2).conj
      (endVec.symm.conj (∫ U, vecActOn (k := 2) U ∂haarProb (q ^ n)).toLinearMap)
    MatrixMap.IsCompletelyPositive (C - ((1 - ε : ℝ) : ℂ) • H) ∧
      MatrixMap.IsCompletelyPositive (((1 + ε : ℝ) : ℂ) • H - C) := by
  classical
  let C := (toEndMatrix (q ^ n) 2).conj
    (endVec.symm.conj (circuitMoment q 2 sites).toLinearMap)
  let H := (toEndMatrix (q ^ n) 2).conj
    (endVec.symm.conj (∫ U, vecActOn (k := 2) U ∂haarProb (q ^ n)).toLinearMap)
  let Q := fun a : Fin n → Bool => toEndMatrix (q ^ n) 2 (twoCopySector q a)
  let P := fun a : Fin n → Bool =>
    (LinearMap.trace ℂ (TensV (q ^ n) 2) (twoCopySector q a))⁻¹ • Q a
  let c := twoCopySectorKernel q (circuitMoment q 2 sites)
  let d := twoCopySectorKernel q (∫ U, vecActOn (k := 2) U ∂haarProb (q ^ n))
  have hP (a : Fin n → Bool) : (P a).PosSemidef := normalized_sector_posSemidef hq a
  have hQ (a : Fin n → Bool) : (Q a).PosSemidef := twoCopySector_posSemidef q a
  have hC (X) : C X = ∑ a, ∑ b, (c a b * (Q b * X).trace) • P a :=
    matrix_sector_expansion _ hexp X
  have hH (X) : H X = ∑ a, ∑ b, (d a b * (Q b * X).trace) • P a :=
    matrix_sector_expansion _ (haarMoment_sector_reduction hq hn) X
  have hc (a b : Fin n → Bool) : c a b = ((c a b).re : ℂ) :=
    twoCopySectorKernel_circuitMoment_eq_re hq _ a b
  have hd (a b : Fin n → Bool) : d a b = ((d a b).re : ℂ) := by
    apply Complex.ext
    · rfl
    · exact (Complex.nonneg_iff.mp (twoCopySectorKernel_haarMoment_nonneg hq a b)).2.symm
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

/-- The relative CP inequalities force every sector coefficient bound, for any
two-copy superoperator. Testing each CP difference on a normalized sector and
taking its overlap with a positive sector projector proves the converse of
`circuitMoment_cp_of_entrywise`, without any mixing hypothesis. -/
theorem twoCopySectorKernel_entrywise_of_cp {n q : ℕ} (hq : 2 ≤ q)
    (T : EuclideanSpace ℂ ((Fin 2 → Fin (q ^ n)) × (Fin 2 → Fin (q ^ n))) →L[ℂ]
      EuclideanSpace ℂ ((Fin 2 → Fin (q ^ n)) × (Fin 2 → Fin (q ^ n)))) {ε : ℝ}
    (hCP :
      let C := (toEndMatrix (q ^ n) 2).conj (endVec.symm.conj T.toLinearMap)
      let H := (toEndMatrix (q ^ n) 2).conj
        (endVec.symm.conj (∫ U, vecActOn (k := 2) U ∂haarProb (q ^ n)).toLinearMap)
      MatrixMap.IsCompletelyPositive (C - ((1 - ε : ℝ) : ℂ) • H) ∧
        MatrixMap.IsCompletelyPositive (((1 + ε : ℝ) : ℂ) • H - C)) :
    ∀ a b : Fin n → Bool,
      |(twoCopySectorKernel q T a b).re -
          (twoCopySectorKernel q (∫ U, vecActOn (k := 2) U ∂haarProb (q ^ n)) a b).re| ≤
        ε * (twoCopySectorKernel q (∫ U, vecActOn (k := 2) U ∂haarProb (q ^ n)) a b).re := by
  rcases hCP with ⟨hlo, hhi⟩
  intro a b
  have hlo' := (twoCopySector_posSemidef q a).trace_mul_nonneg
    (hlo.IsPositive (normalized_sector_posSemidef hq b))
  have hhi' := (twoCopySector_posSemidef q a).trace_mul_nonneg
    (hhi.IsPositive (normalized_sector_posSemidef hq b))
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, Matrix.mul_sub,
    Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul,
    ← matrix_sector_coefficient] at hlo' hhi'
  have hl := (Complex.nonneg_iff.mp hlo').1
  have hh := (Complex.nonneg_iff.mp hhi').1
  simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero] at hl hh
  exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

/-- Entrywise relative bounds on the actual sector matrix imply both CP-order
inequalities for every positive brickwork depth and arbitrary ancillas. -/
theorem brickworkMoment_cp_of_entrywise {q m : ℕ} (hq : 2 ≤ q) (hm : 0 < m)
    (depth : ℕ) {ε : ℝ}
    (hK : ∀ a b : Fin (2 * m) → Bool,
      |(twoCopySectorKernel q (brickworkMoment q 2 m (depth + 1)) a b).re -
          (twoCopySectorKernel q (∫ U, vecActOn (k := 2) U ∂haarProb (q ^ (2 * m))) a b).re| ≤
        ε * (twoCopySectorKernel q (∫ U, vecActOn (k := 2) U ∂haarProb (q ^ (2 * m))) a b).re) :
    let C := (toEndMatrix (q ^ (2 * m)) 2).conj
      (endVec.symm.conj (brickworkMoment q 2 m (depth + 1)).toLinearMap)
    let H := (toEndMatrix (q ^ (2 * m)) 2).conj
      (endVec.symm.conj (∫ U, vecActOn (k := 2) U ∂haarProb (q ^ (2 * m))).toLinearMap)
    MatrixMap.IsCompletelyPositive (C - ((1 - ε : ℝ) : ℂ) • H) ∧
      MatrixMap.IsCompletelyPositive (((1 + ε : ℝ) : ℂ) • H - C) := by
  have hexp := brickworkMoment_sector_reduction hq m depth
  rw [brickworkMoment_eq_circuitMoment] at hexp hK ⊢
  exact circuitMoment_cp_of_entrywise hq (by omega) _ hexp hK

/-- The relative CP inequalities force every physical sector coefficient bound.
Testing each CP difference on a normalized sector and taking its overlap with a
positive sector projector proves the converse, without any mixing hypothesis. -/
theorem brickworkMoment_entrywise_of_cp {q m : ℕ} (hq : 2 ≤ q)
    (depth : ℕ) {ε : ℝ}
    (hCP :
      let C := (toEndMatrix (q ^ (2 * m)) 2).conj
        (endVec.symm.conj (brickworkMoment q 2 m (depth + 1)).toLinearMap)
      let H := (toEndMatrix (q ^ (2 * m)) 2).conj
        (endVec.symm.conj (∫ U, vecActOn (k := 2) U ∂haarProb (q ^ (2 * m))).toLinearMap)
      MatrixMap.IsCompletelyPositive (C - ((1 - ε : ℝ) : ℂ) • H) ∧
        MatrixMap.IsCompletelyPositive (((1 + ε : ℝ) : ℂ) • H - C)) :
    ∀ a b : Fin (2 * m) → Bool,
      |(twoCopySectorKernel q (brickworkMoment q 2 m (depth + 1)) a b).re -
          (twoCopySectorKernel q (∫ U, vecActOn (k := 2) U ∂haarProb (q ^ (2 * m))) a b).re| ≤
        ε * (twoCopySectorKernel q (∫ U, vecActOn (k := 2) U ∂haarProb (q ^ (2 * m))) a b).re :=
  twoCopySectorKernel_entrywise_of_cp hq _ hCP

/-- For positive-depth brickwork, the manuscript's relative CP inequalities are
exactly the division-free bounds on all sector coefficients. Entries across
parity vanish; no division by a zero Haar coefficient is used. -/
theorem brickworkMoment_cp_iff_entrywise {q m : ℕ} (hq : 2 ≤ q) (hm : 0 < m)
    (depth : ℕ) (ε : ℝ) :
    (let C := (toEndMatrix (q ^ (2 * m)) 2).conj
      (endVec.symm.conj (brickworkMoment q 2 m (depth + 1)).toLinearMap)
    let H := (toEndMatrix (q ^ (2 * m)) 2).conj
      (endVec.symm.conj (∫ U, vecActOn (k := 2) U ∂haarProb (q ^ (2 * m))).toLinearMap)
    MatrixMap.IsCompletelyPositive (C - ((1 - ε : ℝ) : ℂ) • H) ∧
      MatrixMap.IsCompletelyPositive (((1 + ε : ℝ) : ℂ) • H - C)) ↔
      ∀ a b : Fin (2 * m) → Bool,
        |(twoCopySectorKernel q (brickworkMoment q 2 m (depth + 1)) a b).re -
            (twoCopySectorKernel q (∫ U, vecActOn (k := 2) U ∂haarProb (q ^ (2 * m))) a b).re| ≤
          ε * (twoCopySectorKernel q (∫ U, vecActOn (k := 2) U ∂haarProb (q ^ (2 * m))) a b).re :=
  ⟨brickworkMoment_entrywise_of_cp hq depth, brickworkMoment_cp_of_entrywise hq hm depth⟩

/-- A uniform physical half-word χ² estimate implies the manuscript's two
relative CP bounds at literal depth `2*h+1`. The mixing estimate remains the
only probabilistic premise; the sector and CP bridges are discharged here. -/
theorem brickworkMoment_cp_of_chiSquared {q m : ℕ} (hq : 2 ≤ q) (hm : 0 < m)
    (h : ℕ) {ε : ℝ}
    (hχ : ∀ b : Fin (2 * m) → Bool,
      chiSquared
        (fun x => (twoCopySectorKernel q (brickworkMoment q 2 m (h + 1)).adjoint x b).re)
        (fun x => (twoCopySectorKernel q (∫ U, vecActOn (k := 2) U ∂haarProb (q ^ (2 * m))) x b).re) ≤ ε) :
    let C := (toEndMatrix (q ^ (2 * m)) 2).conj
      (endVec.symm.conj (brickworkMoment q 2 m (2 * h + 1)).toLinearMap)
    let H := (toEndMatrix (q ^ (2 * m)) 2).conj
      (endVec.symm.conj (∫ U, vecActOn (k := 2) U ∂haarProb (q ^ (2 * m))).toLinearMap)
    MatrixMap.IsCompletelyPositive (C - ((1 - ε : ℝ) : ℂ) • H) ∧
      MatrixMap.IsCompletelyPositive (((1 + ε : ℝ) : ℂ) • H - C) :=
  brickworkMoment_cp_of_entrywise hq hm (2 * h)
    (brickworkMoment_entrywise_le_of_chiSquared hq hm h hχ)

end SchurWeyl.BrickworkDesign
