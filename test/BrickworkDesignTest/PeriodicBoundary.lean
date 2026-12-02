import BrickworkDesign.Circuit.MatchingSectors
import Mathlib.Tactic.NormNum

open scoped BigOperators Matrix
open SchurWeyl SchurWeyl.Circuits

namespace BrickworkDesignTest.PeriodicBoundary

/-- The periodic even matching can flip sites 1 and 4 of 0000.
Its pinned cumulative coordinates change at three interior sites, not one. -/
theorem periodic_pinned_cumulative_counterexample :
    let Φ := fun block : Fin 2 ↪ Fin (2 * 2) =>
      momentOp 2 ((haarProb (2 ^ 2)).map (localGate 2 block))
    let sites := fun g : Fin 2 =>
      (Function.Embedding.sectR g (Fin 2)).trans (ringPairs 2 1).toEmbedding
    twoCopySectorKernel 2 (List.ofFn fun g => Φ (sites g)).prod
        ![true, false, false, true] (fun _ => false) = (9 / 100 : ℂ) ∧
      List.scanl Bool.xor false [false, false, false, false] =
        [false, false, false, false, false] ∧
      List.scanl Bool.xor false [true, false, false, true] =
        [false, true, true, true, false] := by
  dsimp only
  constructor
  · simp_rw [twoCopySectorKernel_ringPairs (q := 2) (by decide),
      twoCopySectorKernel_haar_two_sites (q := 2) (by decide)]
    norm_num [Fin.prod_univ_two, ringPairs,
      finRotate_apply, Fin.add_def, Matrix.cons_val_two, Matrix.cons_val_three]
  · decide

/-- Ordinary differences along any finite permutation have even total parity. -/
theorem ordinary_periodic_walls_even {I : Type*} [Fintype I]
    (σ : I ≃ I) (y : I → Bool) :
    (∏ i, if y i ^^ y (σ i) then (-1 : ℂ) else 1) = 1 := by
  have hxor (u v : Bool) :
      (if u ^^ v then (-1 : ℂ) else 1) =
        (if u then (-1 : ℂ) else 1) * (if v then (-1 : ℂ) else 1) := by
    cases u <;> cases v <;> norm_num
  simp_rw [hxor, Finset.prod_mul_distrib]
  rw [Equiv.prod_comp σ (fun i => if y i then (-1 : ℂ) else 1)]
  rw [← Finset.prod_mul_distrib]
  have hs (i : I) :
      (if y i then (-1 : ℂ) else 1) * (if y i then (-1 : ℂ) else 1) = 1 := by
    cases y i <;> norm_num
  simp_rw [hs]
  simp

end BrickworkDesignTest.PeriodicBoundary
