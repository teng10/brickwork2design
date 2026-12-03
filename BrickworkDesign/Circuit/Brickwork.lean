/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LeanHaar.Circuits.Layer
import Mathlib.Tactic

/-!
# Periodic brickwork half-word identities

The geometry `ringPairs`, channel `brickworkMoment` and their basic composition
and sampling laws come from `LeanHaar.Circuits.Layer`. This file proves the
odd-depth and centered half-word identities used by the design bounds.

The index `t` starts at zero: the manuscript calls the unshifted matching "odd"
and the shifted matching "even". Moments use `O ↦ U† O U`, with the first physical
layer as the leftmost factor.

The Schrödinger direction is Physlib's trace dual `MatrixMap.dual`. Moments commute
with `ᴴ`, so on them it agrees with the Hilbert–Schmidt adjoint.
-/

namespace MatrixMap

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The trace dual reverses products. -/
theorem dual_mul (Φ Ψ : MatrixMap ι ι ℂ) : (Φ * Ψ).dual = Ψ.dual * Φ.dual := by
  apply dual_unique
  intro A B
  rw [Module.End.mul_apply, Dual.trace_eq Φ (Ψ A) B, Dual.trace_eq Ψ A (Φ.dual B),
    Module.End.mul_apply]

/-- The trace dual of the identity map is the identity. -/
theorem dual_one : (1 : MatrixMap ι ι ℂ).dual = 1 :=
  dual_unique _ _ fun _ _ => rfl

/-- The trace dual commutes with subtraction. -/
theorem dual_sub (Φ Ψ : MatrixMap ι ι ℂ) : (Φ - Ψ).dual = Φ.dual - Ψ.dual := by
  apply dual_unique
  intro A B
  simp only [LinearMap.sub_apply, Matrix.sub_mul, Matrix.mul_sub, Matrix.trace_sub,
    Dual.trace_eq]

end MatrixMap

namespace SchurWeyl.Circuits

noncomputable section
open MeasureTheory
open scoped Matrix

-- The embedding of one pair is an ordinary restriction of the covering equivalence.
local notation "matching(" m ", " t ")" => (fun g : Fin m =>
  Function.Embedding.trans (Function.Embedding.sectR g (Fin 2))
    (Equiv.toEmbedding (ringPairs m t)))

/-- The odd-depth word is the manuscript's `(odd * even)^h * odd`. -/
theorem brickworkMoment_odd (q k m h : ℕ) :
    let Φ := fun block : Fin 2 ↪ Fin (2 * m) =>
      momentOp k ((haarProb (q ^ 2)).map (localGate q block))
    brickworkMoment q k m (2 * h + 1) =
      ((List.ofFn fun g => Φ (matching(m, 0) g)).prod *
        (List.ofFn fun g => Φ (matching(m, 1) g)).prod) ^ h *
          (List.ofFn fun g => Φ (matching(m, 0) g)).prod := by
  dsimp only
  induction h with
  | zero => simp [brickworkMoment_succ]
  | succ h ih =>
    have hdepth : 2 * (h + 1) + 1 = (2 * h + 1) + 1 + 1 := by omega
    have hodd : ringPairs m (2 * h + 1 + 1) = ringPairs m 0 := by
      simp [ringPairs, Nat.add_mod]
    have e2 := brickworkMoment_succ q k m (2 * h + 1 + 1)
    have e1 := brickworkMoment_succ q k m (2 * h + 1)
    simp only [hodd, ringPairs_two_mul_add_one] at e1 e2
    rw [hdepth, e2, e1, ih, pow_succ _ h]
    simp only [mul_assoc]

private theorem prod_ofFn_add {M : Type*} [Monoid M]
    (f : ℕ → M) (a b : ℕ) :
    (List.ofFn (fun i : Fin (a + b) => f i.val)).prod =
      (List.ofFn (fun i : Fin a => f i.val)).prod *
        (List.ofFn (fun i : Fin b => f (a + i.val))).prod := by
  simp only [List.ofFn_add, List.prod_append]
  rfl

private theorem matching_prod_dual (q k m : ℕ) {length : ℕ}
    (layers : Fin length → ℕ) :
    let Φ := fun block : Fin 2 ↪ Fin (2 * m) =>
      momentOp k ((haarProb (q ^ 2)).map (localGate q block))
    ((List.ofFn (fun i => (List.ofFn fun g => Φ (matching(m, layers i) g)).prod)).prod).dual =
      (List.ofFn (fun i => (List.ofFn fun g => Φ (matching(m, layers i.rev) g)).prod)).prod := by
  intro Φ
  induction length with
  | zero => exact MatrixMap.dual_one
  | succ length ih =>
    rw [List.ofFn_succ, List.prod_cons, MatrixMap.dual_mul, List.ofFn_succ',
      List.concat_eq_append, List.prod_append, List.prod_singleton]
    simp only [Fin.rev_last, Fin.rev_castSucc]
    rw [ih, dual_prod_momentOp_of_disjoint q k _
      (pairwise_disjoint_sites (ringPairs m (layers 0)))]

/-- The first `h+1` layers form an exact half-word for depth `2*h+1`: the
palindrome is the half-word's Heisenberg moment followed by its trace dual. The
dual is the Heisenberg moment of the last `h+1` layers. -/
theorem brickworkMoment_mul_dual_self (q k m h : ℕ) :
    brickworkMoment q k m (h + 1) * (brickworkMoment q k m (h + 1)).dual =
      brickworkMoment q k m (2 * h + 1) := by
  let Φ := fun block : Fin 2 ↪ Fin (2 * m) =>
    momentOp k ((haarProb (q ^ 2)).map (localGate q block))
  have hreverse :
      (List.ofFn (fun i : Fin h =>
        (List.ofFn fun g => Φ (matching(m, h + 1 + i.val) g)).prod)).prod =
          (brickworkMoment q k m h).dual := by
    rw [brickworkMoment_layers, matching_prod_dual]
    apply congrArg (fun f : Fin h → _ => (List.ofFn f).prod)
    funext i
    have hpar : (h + 1 + i.val) % 2 = i.rev.val % 2 := by
      have hi := i.isLt
      simp only [Fin.val_rev]
      omega
    have he : ringPairs m (h + 1 + i.val) = ringPairs m i.rev.val := by
      simp only [ringPairs, hpar]
    simp only [he, Φ]
  have hlong : brickworkMoment q k m (2 * h + 1) =
      brickworkMoment q k m (h + 1) * (brickworkMoment q k m h).dual := by
    rw [brickworkMoment_layers]
    rw [show 2 * h + 1 = (h + 1) + h by omega,
      prod_ofFn_add (fun t => (List.ofFn fun g => Φ (matching(m, t) g)).prod) (h + 1) h,
      hreverse, ← brickworkMoment_layers]
  rw [hlong]
  have hdual : (brickworkMoment q k m (h + 1)).dual =
      (List.ofFn fun g => Φ (matching(m, h) g)).prod * (brickworkMoment q k m h).dual := by
    rw [brickworkMoment_succ, MatrixMap.dual_mul,
      dual_prod_momentOp_of_disjoint q k _ (pairwise_disjoint_sites (ringPairs m h))]
  rw [hdual, brickworkMoment_succ, mul_assoc,
    ← mul_assoc (List.ofFn fun g => Φ (matching(m, h) g)).prod,
    prod_momentOp_mul_self_of_disjoint q k _ (pairwise_disjoint_sites (ringPairs m h)), mul_assoc]

/-- The centered half-word square. Moments commute with `ᴴ`, so here the trace dual is
the Hilbert–Schmidt adjoint and the right side is Hilbert–Schmidt positive; this is not
a CP assertion. -/
theorem brickworkMoment_sub_haarMoment (q k m h : ℕ) :
    let H := momentOp k (haarProb (q ^ (2 * m)))
    brickworkMoment q k m (2 * h + 1) - H =
      (brickworkMoment q k m (h + 1) - H) * (brickworkMoment q k m (h + 1) - H).dual := by
  intro H
  have hright : brickworkMoment q k m (h + 1) * H = H := by
    rw [← momentOp_brickwork]
    exact momentOp_mul_haar k _
  have hleft : H * (brickworkMoment q k m (h + 1)).dual = H := by
    rw [← momentOp_brickwork, dual_momentOp]
    exact momentOp_haar_mul k _
  symm
  rw [MatrixMap.dual_sub, dual_momentOp_haar, sub_mul, mul_sub, mul_sub,
    brickworkMoment_mul_dual_self, hright, hleft, momentOp_haar_idempotent, sub_self, sub_zero]

end

end SchurWeyl.Circuits
