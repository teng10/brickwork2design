import BrickworkDesign.Error.SectorCP
import BrickworkDesignTest.SectorHalfWord
import Mathlib.Tactic.NormNum

open MeasureTheory

open scoped BigOperators Matrix Kronecker ComplexOrder MatrixOrder

open SchurWeyl SchurWeyl.Circuits SchurWeyl.BrickworkDesign

namespace BrickworkDesignTest.SectorCP

-- Nonreal effects distinguish transpose from adjoint; unequal diagonal weights
-- distinguish the output/input order in the Choi coordinates.
theorem nonrealMeasurePrepareCoordinates :
    let P : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.vecMulVec ![1, 2 * Complex.I] (star ![1, 2 * Complex.I])
    let Q : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.vecMulVec ![1, Complex.I] (star ![1, Complex.I])
    let M : MatrixMap (Fin 2) (Fin 2) ℂ :=
      { toFun := fun X => (Q * X).trace • P
        map_add' := by intro X Y; simp [Matrix.mul_add, Matrix.trace_add, add_smul]
        map_smul' := by intro c X; simp [Matrix.trace_smul, smul_smul] }
    M.IsCompletelyPositive ∧
      M.choi_matrix (0, 0) (1, 1) = 2 ∧
      M.choi_matrix (1, 0) (1, 0) = 4 ∧
      M (Matrix.single 0 1 1) 0 0 = Complex.I := by
  dsimp only
  constructor
  · refine isCompletelyPositive_of_posSemidef_expansion _
      (fun _ : Unit => Matrix.vecMulVec ![1, 2 * Complex.I] (star ![1, 2 * Complex.I]))
      (fun _ : Unit => Matrix.vecMulVec ![1, Complex.I] (star ![1, Complex.I]))
      (fun _ _ => 1) (fun _ => Matrix.posSemidef_vecMulVec_self_star _)
      (fun _ => Matrix.posSemidef_vecMulVec_self_star _)
      (by intro i j; norm_num) ?_
    intro X
    simp
  · norm_num [MatrixMap.choi_matrix, Matrix.trace_mul_single, Matrix.vecMulVec,
      Matrix.smul_apply, map_ofNat, Complex.conj_ofReal, Complex.conj_I, mul_assoc,
      Complex.I_mul_I]
    constructor <;> ring_nf <;> norm_num [Complex.I_sq]


-- A single two-site Haar gate has zero relative error in both parity blocks.
set_option maxRecDepth 2048 in
theorem twoSiteExactCP :
    let C := (toEndMatrix (2 ^ 2) 2).conj (endVec.symm.conj (brickworkMoment 2 2 1 1).toLinearMap)
    let G : EuclideanSpace ℂ ((Fin 2 → Fin (2 ^ 2)) × (Fin 2 → Fin (2 ^ 2))) →L[ℂ]
        EuclideanSpace ℂ ((Fin 2 → Fin (2 ^ 2)) × (Fin 2 → Fin (2 ^ 2))) :=
      ∫ U, vecActOn (d := 2 ^ 2) (k := 2) U ∂haarProb (2 ^ 2)
    let H := (toEndMatrix (2 ^ 2) 2).conj (endVec.symm.conj G.toLinearMap)
    MatrixMap.IsCompletelyPositive (C - H) ∧ MatrixMap.IsCompletelyPositive (H - C) := by
  have h := brickworkMoment_cp_of_entrywise (q := 2) (m := 1)
    (by decide) (by decide) 0 (ε := 0) (by
      intro a b
      simpa using BrickworkDesignTest.SectorHalfWord.twoSiteExactEntrywise a b)
  simpa only [sub_zero, add_zero, Complex.ofReal_one, one_smul] using h

end BrickworkDesignTest.SectorCP

/-- info: 'SchurWeyl.BrickworkDesign.isCompletelyPositive_of_posSemidef_expansion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SchurWeyl.BrickworkDesign.isCompletelyPositive_of_posSemidef_expansion

/-- info: 'SchurWeyl.BrickworkDesign.brickworkMoment_cp_of_entrywise' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SchurWeyl.BrickworkDesign.brickworkMoment_cp_of_entrywise

/-- info: 'SchurWeyl.BrickworkDesign.brickworkMoment_cp_of_chiSquared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SchurWeyl.BrickworkDesign.brickworkMoment_cp_of_chiSquared

/-- info: 'SchurWeyl.Circuits.haarMoment_sector_reduction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SchurWeyl.Circuits.haarMoment_sector_reduction
