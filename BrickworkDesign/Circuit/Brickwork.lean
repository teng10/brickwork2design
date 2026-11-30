/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LeanHaar.Circuits.Layer
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Tactic

/-!
# Periodic brickwork geometry and moments

`ringPairs m t` describes the ordered pairs in matching layer `t` of a ring with
`2 * m` sites. Even-numbered layers use `(0,1), (2,3), ...`; odd-numbered layers
shift these pairs by one site, including the ordered boundary pair `(2*m-1,0)`.
The index `t` starts at zero: the manuscript calls the unshifted matching "odd"
and the shifted matching "even". The inverse equivalence supplies the gate
containing a site.

As in the manuscript, `brickworkMoment` composes the moments of `depth` matching
layers. Moments follow LeanHaar's Heisenberg convention `O ↦ U† O U`, so the first
physical layer is the leftmost factor. `brickworkMoment_eq_circuitMoment` identifies
it with the moment of the single circuit that lists every gate occurrence layer by
layer, with an independent Haar sample at each occurrence, including repeated
supports. The empty register and zero-depth circuit are allowed.
-/

namespace SchurWeyl.Circuits

/-- The ordered pairs in matching layer `t`, starting with the unshifted matching. -/
def ringPairs (m t : ℕ) : Fin m × Fin 2 ≃ Fin (2 * m) :=
  ((finProdFinEquiv : Fin m × Fin 2 ≃ Fin (m * 2)).trans
    (finCongr (Nat.mul_comm m 2))).trans ((finRotate (2 * m)) ^ (t % 2))

@[simp] theorem ringPairs_two_mul (m t : ℕ) : ringPairs m (2 * t) = ringPairs m 0 := by
  simp [ringPairs]

@[simp] theorem ringPairs_two_mul_add_one (m t : ℕ) :
    ringPairs m (2 * t + 1) = ringPairs m 1 := by simp [ringPairs]

-- The embedding of one pair is an ordinary restriction of the covering equivalence.
local notation "matching(" m ", " t ")" => (fun g : Fin m =>
  Function.Embedding.trans (Function.Embedding.sectR g (Fin 2))
    (Equiv.toEmbedding (ringPairs m t)))

noncomputable section
open MeasureTheory InnerProductSpace

/-- The full `k`-copy moment of a periodic circuit with `depth` matching layers: the
product of the layer moments, first physical layer leftmost. -/
def brickworkMoment (q k m depth : ℕ) :
    EuclideanSpace ℂ ((Fin k → Fin (q ^ (2 * m))) × (Fin k → Fin (q ^ (2 * m)))) →L[ℂ]
      EuclideanSpace ℂ ((Fin k → Fin (q ^ (2 * m))) × (Fin k → Fin (q ^ (2 * m)))) :=
  (List.ofFn fun t : Fin depth => circuitMoment q k matching(m, t.val)).prod

/-- The brickwork moment is the moment of the single circuit that lists every gate
occurrence, layer by layer in physical order. -/
theorem brickworkMoment_eq_circuitMoment (q k m depth : ℕ) :
    brickworkMoment q k m depth = circuitMoment q k
      (List.ofFn fun t : Fin depth => List.ofFn matching(m, t.val)).flatten.get := by
  have hget (L : List (Fin 2 ↪ Fin (2 * m))) : circuitMoment q k L.get =
      (L.map fun sites => ∫ U, vecActOn (k := k) (localGate q sites U) ∂haarProb (q ^ 2)).prod := by
    conv_rhs => rw [← List.ofFn_get L, List.map_ofFn]
    rfl
  rw [hget, List.map_flatten, List.prod_flatten, List.map_ofFn, List.map_ofFn]
  simp only [brickworkMoment, circuitMoment, List.map_ofFn, Function.comp_def]

/-- Scalar matrix entries of the physical product-Haar ensemble. -/
theorem brickworkChannel_entry (q k m depth : ℕ)
    (X : Module.End ℂ (TensV (q ^ (2 * m)) k)) (i j : Fin k → Fin (q ^ (2 * m))) :
    brickworkMoment q k m depth (endVec X) (i, j) =
      ∫ samples, toEndMatrix (q ^ (2 * m)) k (actOn X
        (List.ofFn (fun a => localGate q
          ((List.ofFn fun t : Fin depth => List.ofFn matching(m, t.val)).flatten.get a)
          (samples a))).reverse.prod) i j
        ∂Measure.pi (fun _ => haarProb (q ^ 2)) := by
  rw [brickworkMoment_eq_circuitMoment]
  exact circuitMoment_endVec_apply q k _ X i j

/-- Independent sampled gates give the compositional brickwork moment. -/
theorem integral_vecActOn_brickwork (q k m depth : ℕ) :
    (∫ samples, vecActOn (k := k)
      (List.ofFn (fun i => localGate q
        ((List.ofFn fun t : Fin depth => List.ofFn matching(m, t.val)).flatten.get i)
        (samples i))).reverse.prod
      ∂Measure.pi (fun _ => haarProb (q ^ 2))) =
      brickworkMoment q k m depth := by
  rw [brickworkMoment_eq_circuitMoment]
  exact integral_vecActOn_circuit q k _

@[simp] theorem brickworkMoment_zero (q k m : ℕ) : brickworkMoment q k m 0 = 1 := by
  simp [brickworkMoment]

/-- Evaluate the circuit by composing its successive matching-layer moments. In the
Heisenberg picture the first physical layer is the leftmost factor. -/
theorem brickworkMoment_layers (q k m depth : ℕ) :
    brickworkMoment q k m depth =
      (List.ofFn (fun t : Fin depth => circuitMoment q k matching(m, t.val))).prod := rfl

/-- The adjoint of the brickwork moment is the circuit with the reversed gate list. -/
theorem brickworkMoment_adjoint (q k m depth : ℕ) :
    (brickworkMoment q k m depth).adjoint = circuitMoment q k (fun i =>
      (List.ofFn fun t : Fin depth => List.ofFn matching(m, t.val)).flatten.get i.rev) := by
  rw [brickworkMoment_eq_circuitMoment, circuitMoment_adjoint]

/-- The moment of any matching layer is the covering-layer Weingarten expansion. -/
theorem circuitMoment_ringPairs {k : ℕ} (q m t : ℕ) (hk : k ≤ q ^ 2) :
    circuitMoment q k matching(m, t) =
      ∑ σ : Fin m → Equiv.Perm (Fin k), ∑ π : Fin m → Equiv.Perm (Fin k),
        (∏ g, (weingartenGram (q ^ 2) k)⁻¹ (σ g) (π g)) •
          rankOne ℂ (endVec (sitePerm q (fun i => σ ((ringPairs m t).symm i).1)))
            (endVec (sitePerm q (fun i => π ((ringPairs m t).symm i).1))) :=
  circuitMoment_eq_weingarten_sum q hk (ringPairs m t)

/-- A depth-two circuit: the unshifted matching acts first, so its Heisenberg
moment is the left factor. -/
theorem brickworkMoment_two (q k m : ℕ) :
    brickworkMoment q k m 2 = circuitMoment q k matching(m, 0) * circuitMoment q k matching(m, 1) := by
  rw [brickworkMoment_layers]
  simp [List.ofFn_succ]

/-- Adding one later matching layer composes its Heisenberg moment on the right. -/
theorem brickworkMoment_succ (q k m depth : ℕ) :
    brickworkMoment q k m (depth + 1) =
      brickworkMoment q k m depth * circuitMoment q k matching(m, depth) := by
  rw [brickworkMoment_layers, List.ofFn_succ', brickworkMoment_layers]
  simp only [List.concat_eq_append, List.prod_append, List.prod_singleton, Fin.val_last,
    Fin.val_castSucc]

/-- The odd-depth word is the manuscript's `(odd * even)^h * odd`. -/
theorem brickworkMoment_odd (q k m h : ℕ) :
    brickworkMoment q k m (2 * h + 1) =
      (circuitMoment q k matching(m, 0) * circuitMoment q k matching(m, 1)) ^ h *
        circuitMoment q k matching(m, 0) := by
  induction h with
  | zero => simp [brickworkMoment_succ]
  | succ h ih =>
    have hdepth : 2 * (h + 1) + 1 = (2 * h + 1) + 1 + 1 := by omega
    have hodd : ringPairs m (2 * h + 1 + 1) = ringPairs m 0 := by
      simp [ringPairs, Nat.add_mod]
    rw [hdepth, brickworkMoment_succ, brickworkMoment_succ, hodd,
      ringPairs_two_mul_add_one, ih, pow_succ]
    simp only [mul_assoc]

private theorem prod_ofFn_add {M : Type*} [Monoid M]
    (f : ℕ → M) (a b : ℕ) :
    (List.ofFn (fun i : Fin (a + b) => f i.val)).prod =
      (List.ofFn (fun i : Fin a => f i.val)).prod *
        (List.ofFn (fun i : Fin b => f (a + i.val))).prod := by
  simp only [List.ofFn_add, List.prod_append]
  rfl

private theorem matching_prod_adjoint (q k m : ℕ) {length : ℕ}
    (layers : Fin length → ℕ) :
    ((List.ofFn (fun i => circuitMoment q k matching(m, layers i))).prod).adjoint =
      (List.ofFn (fun i => circuitMoment q k matching(m, layers i.rev))).prod := by
  induction length with
  | zero => exact ContinuousLinearMap.adjoint_one
  | succ length ih =>
    rw [List.ofFn_succ, List.prod_cons, ContinuousLinearMap.mul_def,
      ContinuousLinearMap.adjoint_comp, List.ofFn_succ', List.concat_eq_append,
      List.prod_append, List.prod_singleton]
    simp only [Fin.rev_last, Fin.rev_castSucc]
    rw [ih, circuitMoment_adjoint_of_disjoint q _ (pairwise_disjoint_sites (ringPairs m (layers 0)))]
    rfl

/-- The first `h+1` layers form an exact half-word for depth `2*h+1`: the
palindrome is the half-word's Heisenberg moment followed by its adjoint. The
adjoint is the Heisenberg moment of the last `h+1` layers. -/
theorem brickworkMoment_mul_adjoint_self (q k m h : ℕ) :
    brickworkMoment q k m (h + 1) * (brickworkMoment q k m (h + 1)).adjoint =
      brickworkMoment q k m (2 * h + 1) := by
  have hreverse :
      (List.ofFn (fun i : Fin h => circuitMoment q k matching(m, h + 1 + i.val))).prod =
        (brickworkMoment q k m h).adjoint := by
    rw [brickworkMoment_layers, matching_prod_adjoint]
    apply congrArg (fun f : Fin h → _ => (List.ofFn f).prod)
    funext i
    have hpar : (h + 1 + i.val) % 2 = i.rev.val % 2 := by
      have hi := i.isLt
      simp only [Fin.val_rev]
      omega
    have he : ringPairs m (h + 1 + i.val) = ringPairs m i.rev.val := by
      simp only [ringPairs, hpar]
    rw [he]
  have hlong : brickworkMoment q k m (2 * h + 1) =
      brickworkMoment q k m (h + 1) * (brickworkMoment q k m h).adjoint := by
    rw [brickworkMoment_layers]
    rw [show 2 * h + 1 = (h + 1) + h by omega,
      prod_ofFn_add (fun t => circuitMoment q k matching(m, t)) (h + 1) h,
      hreverse, ← brickworkMoment_layers]
  rw [hlong]
  have hadj : (brickworkMoment q k m (h + 1)).adjoint =
      circuitMoment q k matching(m, h) * (brickworkMoment q k m h).adjoint := by
    rw [brickworkMoment_succ, ContinuousLinearMap.mul_def, ContinuousLinearMap.adjoint_comp,
      circuitMoment_adjoint_of_disjoint q _ (pairwise_disjoint_sites (ringPairs m h))]
    rfl
  rw [hadj, brickworkMoment_succ, mul_assoc, ← mul_assoc (circuitMoment q k matching(m, h)),
    circuitMoment_mul_self_of_disjoint q _ (pairwise_disjoint_sites (ringPairs m h)), mul_assoc]

/-- The centered half-word square gives Hilbert--Schmidt positivity, not a CP assertion. -/
theorem brickworkMoment_sub_haarMoment (q k m h : ℕ) :
    let H := ∫ U, vecActOn (k := k) U ∂haarProb (q ^ (2 * m))
    brickworkMoment q k m (2 * h + 1) - H =
      (brickworkMoment q k m (h + 1) - H) *
        (brickworkMoment q k m (h + 1) - H).adjoint := by
  let H := ∫ U, vecActOn (k := k) U ∂haarProb (q ^ (2 * m))
  have hadj : H.adjoint = H :=
    integral_vecActOn_comp_adjoint (ContinuousMonoidHom.id _)
  have hid : H * H = H := integral_vecActOn_comp_mul_self (ContinuousMonoidHom.id _)
  have hright : brickworkMoment q k m (h + 1) * H = H := by
    rw [brickworkMoment_eq_circuitMoment]
    exact circuitMoment_mul_integral_vecActOn q k _
  have hleft : H * (brickworkMoment q k m (h + 1)).adjoint = H := by
    rw [brickworkMoment_adjoint]
    exact integral_vecActOn_mul_circuitMoment q k _
  change brickworkMoment q k m (2 * h + 1) - H = _
  symm
  rw [map_sub, hadj, sub_mul, mul_sub, mul_sub,
    brickworkMoment_mul_adjoint_self, hright, hleft, hid, sub_self, sub_zero]

end

end SchurWeyl.Circuits
