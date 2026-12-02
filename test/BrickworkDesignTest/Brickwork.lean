import BrickworkDesign.Circuit.Brickwork

/-! Regression tests for the application's periodic matching protocol. -/

noncomputable section
open MeasureTheory SchurWeyl SchurWeyl.Circuits
open scoped Matrix

namespace BrickworkDesignTest.Brickwork

-- Three layers on two sites retain three distinct gate occurrences.
theorem threeLayerOccurrences :
    ((List.ofFn fun t : Fin 3 => List.ofFn fun g : Fin 1 =>
      (Function.Embedding.sectR g (Fin 2)).trans (ringPairs 1 t).toEmbedding).flatten.map
        fun e => (e 0, e 1)) = [(0, 1), (1, 0), (0, 1)] := by decide

-- Flattening preserves the layer chronology and the oriented boundary gate.
theorem fourSiteChronology :
    ((List.ofFn fun t : Fin 2 => List.ofFn fun g : Fin 2 =>
      (Function.Embedding.sectR g (Fin 2)).trans (ringPairs 2 t).toEmbedding).flatten.map
        fun e => (e 0, e 1)) = [(0, 1), (2, 3), (1, 2), (3, 0)] := by decide

-- Four qubits, two copies, and three literal matching layers use six fresh gates.
theorem brickworkMatrixEntries
    (X : Matrix (Fin 2 → Fin (2 ^ (2 * 2))) (Fin 2 → Fin (2 ^ (2 * 2))) ℂ)
    (i j : Fin 2 → Fin (2 ^ (2 * 2))) :
    brickworkMoment 2 2 2 3 X i j =
      ∫ samples : Fin (3 * 2) → Matrix.unitaryGroup (Fin (2 ^ 2)) ℂ,
        let U := (List.ofFn (fun i => localGate 2
          ((List.ofFn fun t : Fin 3 => List.ofFn fun g : Fin 2 =>
            (Function.Embedding.sectR g (Fin 2)).trans (ringPairs 2 t).toEmbedding).flatten.get i)
          (samples i))).reverse.prod
        let V := Matrix.piProd (fun _ : Fin 2 => U.val)
        (Vᴴ * X * V) i j
        ∂Measure.pi (fun _ : Fin (3 * 2) => haarProb (2 ^ 2)) :=
  brickworkChannel_entry 2 2 2 3 X i j

-- Zero copies are permitted; the sample type is definitionally `Fin 6`, without casts.
theorem zeroCopyEnsemble :
    momentOp 0 ((Measure.pi (fun _ : Fin 6 => haarProb 4)).map fun samples =>
      (List.ofFn (fun i => localGate 2
        ((List.ofFn fun t : Fin 3 => List.ofFn fun g : Fin 2 =>
          (Function.Embedding.sectR g (Fin 2)).trans (ringPairs 2 t).toEmbedding).flatten.get i)
        (samples i))).reverse.prod) = brickworkMoment 2 0 2 3 :=
  momentOp_brickwork 2 0 2 3

theorem emptyBrickwork (q m : ℕ) : brickworkMoment q 0 m 0 = 1 := by simp

-- Both half-word parities use literal matching depth: two layers give three, three give five.
theorem brickworkHalfWordDepths (q k m : ℕ) :
    brickworkMoment q k m 2 * (brickworkMoment q k m 2).dual =
        brickworkMoment q k m 3 ∧
      brickworkMoment q k m 3 * (brickworkMoment q k m 3).dual =
        brickworkMoment q k m 5 :=
  ⟨brickworkMoment_mul_dual_self q k m 1,
    brickworkMoment_mul_dual_self q k m 2⟩

end BrickworkDesignTest.Brickwork

/-- info: 'SchurWeyl.Circuits.momentOp_brickwork' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SchurWeyl.Circuits.momentOp_brickwork

/-- info: 'SchurWeyl.Circuits.brickworkChannel_entry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SchurWeyl.Circuits.brickworkChannel_entry

/-- info: 'SchurWeyl.Circuits.brickworkMoment_mul_dual_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SchurWeyl.Circuits.brickworkMoment_mul_dual_self

/-- info: 'SchurWeyl.Circuits.brickworkMoment_sub_haarMoment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SchurWeyl.Circuits.brickworkMoment_sub_haarMoment

