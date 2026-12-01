/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import BrickworkDesign.Error.OpenSectors
import BrickworkDesign.Parity.OpenCoordinates

/-!
# The 2-design bound for the open chain

The manuscript's main theorem for the open chain, without hypotheses: `2L+1`
layers of independent two-site Haar gates on `n = 2m` qudits are a relative
2-design with error at most `(1 + c r^L)^n - 1`, `r = 2q/(q^2+1)`,
`c = (q+1)^2/(q-1)^2`. The half-word mixing estimate comes from the pinned spin
chain through the cumulative-parity coordinates, in both parity sectors.

`openBrickworkMoment_choi_bound` restates the theorem with Mathlib matrices only:
by Choi's theorem, `B - A` is completely positive exactly when its Choi matrix is
positive semidefinite, and the Choi matrix is read off the vectorized moment.
-/

noncomputable section
open MeasureTheory
open scoped BigOperators Matrix ComplexOrder
open SchurWeyl.Circuits
namespace SchurWeyl.BrickworkDesign

/-- The physical half-word mixing estimate for the open chain, in both parities,
with the natural exponent `m = n/2`. -/
theorem openHalfWord_chiSquared_le {q m : ℕ} (hq : 2 ≤ q) (hm : 0 < m) (L : ℕ)
    (a : Fin (2 * m) → Bool) :
    chiSquared
      (fun x => (twoCopySectorKernel q (openBrickworkMoment q 2 m (L + 1)).adjoint x a).re)
      (fun x => (twoCopySectorKernel q (∫ U, vecActOn (k := 2) U ∂haarProb (q ^ (2 * m))) x a).re) ≤
        (1 + ((q : ℝ) + 1) ^ 2 / ((q : ℝ) - 1) ^ 2 *
          (2 * (q : ℝ) / ((q : ℝ) ^ 2 + 1)) ^ L) ^ m - 1 := by
  obtain ⟨p, x, rfl⟩ := exists_pinnedBits hm a
  have hq' : (1 : ℝ) < q := by exact_mod_cast hq
  rw [chiSquared_openHalfWord_eq hq hm L p x, ← div_pow]
  exact openSpinLayers_chiSquared_le hq' m p L.bodd L x

/-- The manuscript's theorem for the open chain: `2L+1` layers give relative error
at most `(1 + c r^L)^n - 1` with `n = 2m`. -/
theorem openBrickworkMoment_cp_bound {q m : ℕ} (hq : 2 ≤ q) (hm : 0 < m) (L : ℕ) :
    let ε := (1 + ((q : ℝ) + 1) ^ 2 / ((q : ℝ) - 1) ^ 2 *
      (2 * (q : ℝ) / ((q : ℝ) ^ 2 + 1)) ^ L) ^ (2 * m) - 1
    let C := (toEndMatrix (q ^ (2 * m)) 2).conj
      (endVec.symm.conj (openBrickworkMoment q 2 m (2 * L + 1)).toLinearMap)
    let H := (toEndMatrix (q ^ (2 * m)) 2).conj
      (endVec.symm.conj (∫ U, vecActOn (k := 2) U ∂haarProb (q ^ (2 * m))).toLinearMap)
    MatrixMap.IsCompletelyPositive (C - ((1 - ε : ℝ) : ℂ) • H) ∧
      MatrixMap.IsCompletelyPositive (((1 + ε : ℝ) : ℂ) • H - C) := by
  apply openBrickworkMoment_cp_of_chiSquared hq hm L
  intro a
  apply (openHalfWord_chiSquared_le hq hm L a).trans
  apply sub_le_sub_right
  apply pow_le_pow_right₀
  · exact le_add_of_nonneg_right (by positivity)
  · omega

/-- Physlib's Choi matrix of the matrix map behind a vectorized map `T`: entry
`((j₁, i₁), (j₂, i₂))` is entry `(j₁, j₂)` of `T` applied to `E_{i₁ i₂}`. -/
private theorem choi_matrix_conj_endVec {d k : ℕ}
    (T : EuclideanSpace ℂ ((Fin k → Fin d) × (Fin k → Fin d)) →L[ℂ]
      EuclideanSpace ℂ ((Fin k → Fin d) × (Fin k → Fin d))) :
    MatrixMap.choi_matrix ((toEndMatrix d k).conj (endVec.symm.conj T.toLinearMap)) =
      Matrix.of fun (j₁, i₁) (j₂, i₂) => T (EuclideanSpace.single (i₁, i₂) 1) (j₁, j₂) := by
  ext ⟨j₁, i₁⟩ ⟨j₂, i₂⟩
  simp only [MatrixMap.choi_matrix, Matrix.of_apply, LinearEquiv.conj_apply,
    LinearMap.comp_apply, LinearEquiv.coe_coe, endVec, LinearEquiv.symm_symm,
    LinearEquiv.trans_apply, LinearEquiv.symm_trans_apply, LinearEquiv.apply_symm_apply]
  have hv : (WithLp.linearEquiv 2 ℂ _).symm ((LinearEquiv.curry ℂ ℂ _ _).symm
      ((Matrix.ofLinearEquiv ℂ).symm (Matrix.single i₁ i₂ (1 : ℂ)))) =
        EuclideanSpace.single (i₁, i₂) 1 := by
    ext ⟨a, b⟩
    simp [EuclideanSpace.single, Prod.ext_iff]
  rw [hv]
  rfl

/-- The open-chain theorem stated with Mathlib matrices only: the Choi matrices
`J` of the brickwork moment and `J_H` of the Haar moment satisfy
`(1 - ε) J_H ≤ J ≤ (1 + ε) J_H` in the positive semidefinite order. -/
theorem openBrickworkMoment_choi_bound {q m : ℕ} (hq : 2 ≤ q) (hm : 0 < m) (L : ℕ) :
    let ε := (1 + ((q : ℝ) + 1) ^ 2 / ((q : ℝ) - 1) ^ 2 *
      (2 * (q : ℝ) / ((q : ℝ) ^ 2 + 1)) ^ L) ^ (2 * m) - 1
    let Φ := openBrickworkMoment q 2 m (2 * L + 1)
    let ΦH := ∫ U, vecActOn (k := 2) U ∂haarProb (q ^ (2 * m))
    let J := Matrix.of fun (j₁, i₁) (j₂, i₂) => Φ (EuclideanSpace.single (i₁, i₂) 1) (j₁, j₂)
    let JH := Matrix.of fun (j₁, i₁) (j₂, i₂) => ΦH (EuclideanSpace.single (i₁, i₂) 1) (j₁, j₂)
    (J - ((1 - ε : ℝ) : ℂ) • JH).PosSemidef ∧ (((1 + ε : ℝ) : ℂ) • JH - J).PosSemidef := by
  intro ε Φ ΦH J JH
  have h := openBrickworkMoment_cp_bound hq hm L
  dsimp only at h
  obtain ⟨h₁, h₂⟩ := h
  have hsub : ∀ X Y : MatrixMap (Fin 2 → Fin (q ^ (2 * m))) (Fin 2 → Fin (q ^ (2 * m))) ℂ,
      (X - Y).choi_matrix = X.choi_matrix - Y.choi_matrix := by
    intro X Y; ext ⟨_, _⟩ ⟨_, _⟩; simp [MatrixMap.choi_matrix]
  have hsmul : ∀ (a : ℂ) (X : MatrixMap (Fin 2 → Fin (q ^ (2 * m))) (Fin 2 → Fin (q ^ (2 * m))) ℂ),
      (a • X).choi_matrix = a • X.choi_matrix := by
    intro a X; ext ⟨_, _⟩ ⟨_, _⟩; simp [MatrixMap.choi_matrix]
  rw [MatrixMap.choi_PSD_iff_CP_map, hsub, hsmul, choi_matrix_conj_endVec,
    choi_matrix_conj_endVec] at h₁ h₂
  exact ⟨h₁, h₂⟩

end SchurWeyl.BrickworkDesign
