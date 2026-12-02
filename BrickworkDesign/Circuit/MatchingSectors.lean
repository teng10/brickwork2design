/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import BrickworkDesign.Circuit.GateSectors

/-!
# Full matching kernels in two-copy sectors

The physical moment of a full matching factors into the product of its local
two-site Haar coefficients, which `HaarSectors` identifies with the manuscript's
four-state `Γ`. This is the covering case of the disjoint-gate theorem: every site
belongs to one gate, so there is no idle-site factor.

The brickwork theorem handles both ordered matchings, including the periodic
wrap and the empty register. No new operator, kernel or geometry definitions
are introduced.
-/

noncomputable section
open MeasureTheory
open scoped BigOperators Matrix
namespace SchurWeyl.Circuits

/-- A full matching's physical sector coefficient is the product of the local
Haar coefficients on its ordered pairs. Rows are outputs and columns are inputs. -/
theorem twoCopySectorKernel_prod_momentOp_matching {n m q : ℕ} (hq : 2 ≤ q)
    (e : Fin m × Fin 2 ≃ Fin n) (a b : Fin n → Bool) :
    let Φ := fun block : Fin 2 ↪ Fin n => momentOp 2 ((haarProb (q ^ 2)).map (localGate q block))
    let sites := fun g : Fin m => (Function.Embedding.sectR g (Fin 2)).trans e.toEmbedding
    twoCopySectorKernel q (List.ofFn fun g => Φ (sites g)).prod a b =
      ∏ g, twoCopySectorKernel q (momentOp 2 (haarProb (q ^ 2)))
        (fun i => a (e (g, i))) (fun i => b (e (g, i))) := by
  intro Φ sites
  have hcover : ∀ i, (∀ g, i ∉ Set.range (sites g)) → a i = b i := by
    intro i hi
    exact (hi (e.symm i).1 ⟨(e.symm i).2, e.apply_symm_apply i⟩).elim
  simpa only [ite_eq_left hcover, mul_one, Φ, sites, Function.comp_def,
    Function.Embedding.trans_apply, Function.Embedding.sectR_apply, Equiv.toEmbedding_apply] using
    twoCopySectorKernel_prod_momentOp_disjoint hq sites (pairwise_disjoint_sites e) a b

/-- Both periodic brickwork matchings factor into the manuscript's local `Γ`.
The even matching includes the ordered wrap pair; the empty register is allowed. -/
theorem twoCopySectorKernel_ringPairs {q : ℕ} (hq : 2 ≤ q)
    (m t : ℕ) (a b : Fin (2 * m) → Bool) :
    let Φ := fun block : Fin 2 ↪ Fin (2 * m) =>
      momentOp 2 ((haarProb (q ^ 2)).map (localGate q block))
    let sites := fun g : Fin m =>
      (Function.Embedding.sectR g (Fin 2)).trans (ringPairs m t).toEmbedding
    twoCopySectorKernel q (List.ofFn fun g => Φ (sites g)).prod a b =
      ∏ g, twoCopySectorKernel q (momentOp 2 (haarProb (q ^ 2)))
        (fun i => a (ringPairs m t (g, i))) (fun i => b (ringPairs m t (g, i))) :=
  twoCopySectorKernel_prod_momentOp_matching hq (ringPairs m t) a b

end SchurWeyl.Circuits
