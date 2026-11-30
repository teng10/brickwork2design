import BrickworkDesign.Circuit.Brickwork

/-! Regression tests for the application's periodic matching protocol. -/

noncomputable section
open MeasureTheory SchurWeyl SchurWeyl.Circuits

namespace BrickworkDesignTest.Brickwork

-- Three layers on two sites retain three distinct gate occurrences.
theorem threeLayerOccurrences : List.ofFn (fun i => (brickworkSchedule 1 3 i 0, brickworkSchedule 1 3 i 1)) =
    [(0, 1), (1, 0), (0, 1)] := by decide

-- Flattening preserves the layer chronology and the oriented boundary gate.
theorem fourSiteChronology : List.ofFn (fun i => (brickworkSchedule 2 2 i 0, brickworkSchedule 2 2 i 1)) =
    [(0, 1), (2, 3), (1, 2), (3, 0)] := by decide

-- Four qubits, two copies, and three literal matching layers use six fresh gates.
theorem brickworkMatrixEntries (X : Module.End ℂ (TensV (2 ^ (2 * 2)) 2))
    (i j : Fin 2 → Fin (2 ^ (2 * 2))) :
    toEndMatrix (2 ^ (2 * 2)) 2 ((endVec.symm.conj ((brickworkMoment 2 2 2 3)).toLinearMap) X) i j =
      ∫ samples : Fin (3 * 2) → Matrix.unitaryGroup (Fin (2 ^ 2)) ℂ,
        toEndMatrix (2 ^ (2 * 2)) 2 (actOn X ((List.ofFn (fun i => localGate 2 (brickworkSchedule 2 3 i) (samples i))).reverse.prod)) i j
        ∂Measure.pi (fun _ : Fin (3 * 2) => haarProb (2 ^ 2)) := by
  rw [LinearEquiv.conj_apply_apply]
  rw [LinearEquiv.symm_symm, ContinuousLinearMap.coe_coe,
    ← endVec_apply _ (i, j)]
  rw [LinearEquiv.apply_symm_apply]
  exact brickworkChannel_entry 2 2 2 3 X i j

-- Zero copies are permitted; the public sample type needs no length casts.
theorem zeroCopyEnsemble :
    (∫ samples : Fin 6 → Matrix.unitaryGroup (Fin 4) ℂ,
      vecActOn (k := 0) ((List.ofFn (fun i => localGate 2 (brickworkSchedule 2 3 i) (samples i))).reverse.prod)
      ∂Measure.pi (fun _ : Fin 6 => haarProb 4)) = brickworkMoment 2 0 2 3 :=
  integral_vecActOn_brickwork 2 0 2 3

theorem emptyBrickwork (q m : ℕ) : brickworkMoment q 0 m 0 = 1 := by simp

-- Both half-word parities use literal matching depth: two layers give three, three give five.
theorem brickworkHalfWordDepths (q k m : ℕ) :
    brickworkMoment q k m 2 * (brickworkMoment q k m 2).adjoint =
        brickworkMoment q k m 3 ∧
      brickworkMoment q k m 3 * (brickworkMoment q k m 3).adjoint =
        brickworkMoment q k m 5 :=
  ⟨brickworkMoment_mul_adjoint_self q k m 1,
    brickworkMoment_mul_adjoint_self q k m 2⟩

end BrickworkDesignTest.Brickwork

/-- info: 'SchurWeyl.Circuits.integral_vecActOn_brickwork' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SchurWeyl.Circuits.integral_vecActOn_brickwork

/-- info: 'SchurWeyl.Circuits.brickworkChannel_entry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SchurWeyl.Circuits.brickworkChannel_entry

/-- info: 'SchurWeyl.Circuits.brickworkMoment_mul_adjoint_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SchurWeyl.Circuits.brickworkMoment_mul_adjoint_self

/-- info: 'SchurWeyl.Circuits.brickworkMoment_sub_haarMoment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SchurWeyl.Circuits.brickworkMoment_sub_haarMoment

