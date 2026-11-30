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

`brickworkSchedule` retains every gate occurrence at the requested literal depth.
Its `brickworkMoment` uses independent Haar samples, including repeated supports.
The empty register and zero-depth circuit are allowed.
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

/-- A circuit of exactly `depth` matching layers, indexed by its `depth * m` occurrences. -/
def brickworkSchedule (m depth : ℕ) : Fin (depth * m) → (Fin 2 ↪ Fin (2 * m)) :=
  fun i => (Function.Embedding.sectR (finProdFinEquiv.symm i).2 (Fin 2)).trans
    (ringPairs m (finProdFinEquiv.symm i).1.val).toEmbedding

noncomputable section
open MeasureTheory InnerProductSpace

/-- The full `k`-copy moment of a periodic circuit at literal matching-layer depth. -/
def brickworkMoment (q k m depth : ℕ) :
    EuclideanSpace ℂ ((Fin k → Fin (q ^ (2 * m))) × (Fin k → Fin (q ^ (2 * m)))) →L[ℂ]
      EuclideanSpace ℂ ((Fin k → Fin (q ^ (2 * m))) × (Fin k → Fin (q ^ (2 * m)))) :=
  circuitMoment q k (brickworkSchedule m depth)

/-- Scalar matrix entries of the physical product-Haar ensemble. -/
theorem brickworkChannel_entry (q k m depth : ℕ)
    (X : Module.End ℂ (TensV (q ^ (2 * m)) k)) (i j : Fin k → Fin (q ^ (2 * m))) :
    brickworkMoment q k m depth (endVec X) (i, j) =
      ∫ samples, toEndMatrix (q ^ (2 * m)) k (actOn X
        (List.ofFn (fun a => localGate q (brickworkSchedule m depth a) (samples a))).reverse.prod) i j
        ∂Measure.pi (fun _ : Fin (depth * m) => haarProb (q ^ 2)) :=
  circuitMoment_endVec_apply q k _ X i j

/-- Independent sampled gates give the compositional brickwork moment. -/
theorem integral_vecActOn_brickwork (q k m depth : ℕ) :
    (∫ samples, vecActOn (k := k)
      (List.ofFn (fun i => localGate q (brickworkSchedule m depth i) (samples i))).reverse.prod
      ∂Measure.pi (fun _ : Fin (depth * m) => haarProb (q ^ 2))) =
      brickworkMoment q k m depth :=
  integral_vecActOn_circuit q k _

@[simp] theorem brickworkMoment_zero (q k m : ℕ) : brickworkMoment q k m 0 = 1 := by
  simp [brickworkMoment, circuitMoment]

private theorem reverse_prod_ofFn_mul {M : Type*} [Monoid M] {m n : ℕ}
    (f : Fin (m * n) → M) :
    (List.ofFn f).reverse.prod =
      (List.ofFn (fun i : Fin m =>
        (List.ofFn (fun j : Fin n => f (finProdFinEquiv (i, j)))).reverse.prod)).reverse.prod := by
  rw [List.ofFn_mul]
  simp only [List.reverse_flatten, List.prod_flatten, List.map_reverse, List.map_ofFn]
  congr 3
  funext i
  dsimp only [Function.comp_apply]
  congr 3
  funext j
  congr 1
  apply Fin.ext
  simp [finProdFinEquiv, Nat.add_comm, Nat.mul_comm]

/-- Evaluate the circuit by composing its successive matching-layer moments. -/
theorem brickworkMoment_layers (q k m depth : ℕ) :
    brickworkMoment q k m depth =
      (List.ofFn (fun t : Fin depth => circuitMoment q k matching(m, t.val))).reverse.prod := by
  unfold brickworkMoment circuitMoment
  rw [reverse_prod_ofFn_mul]
  simp only [brickworkSchedule, Equiv.symm_apply_apply]

/-- The moment of any matching layer is the covering-layer Weingarten expansion. -/
theorem circuitMoment_ringPairs {k : ℕ} (q m t : ℕ) (hk : k ≤ q ^ 2) :
    circuitMoment q k matching(m, t) =
      ∑ σ : Fin m → Equiv.Perm (Fin k), ∑ π : Fin m → Equiv.Perm (Fin k),
        (∏ g, (weingartenGram (q ^ 2) k)⁻¹ (σ g) (π g)) •
          rankOne ℂ (endVec (sitePerm q (fun i => σ ((ringPairs m t).symm i).1)))
            (endVec (sitePerm q (fun i => π ((ringPairs m t).symm i).1))) :=
  circuitMoment_eq_weingarten_sum q hk (ringPairs m t)

/-- A depth-two circuit is the shifted matching after the unshifted matching. -/
theorem brickworkMoment_two (q k m : ℕ) :
    brickworkMoment q k m 2 = circuitMoment q k matching(m, 1) * circuitMoment q k matching(m, 0) := by
  rw [brickworkMoment_layers]
  simp [List.ofFn_succ]

/-- Adding one matching layer composes its moment on the left. -/
theorem brickworkMoment_succ (q k m depth : ℕ) :
    brickworkMoment q k m (depth + 1) =
      circuitMoment q k matching(m, depth) * brickworkMoment q k m depth := by
  rw [brickworkMoment_layers, List.ofFn_succ', brickworkMoment_layers]
  simp only [List.concat_eq_append, List.reverse_append, List.reverse_singleton,
    List.prod_append, List.prod_singleton, Fin.val_last, Fin.val_castSucc]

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
      ringPairs_two_mul_add_one, ih, pow_succ']
    simp only [mul_assoc]

private theorem reverse_prod_ofFn_add {M : Type*} [Monoid M]
    (f : ℕ → M) (a b : ℕ) :
    (List.ofFn (fun i : Fin (a + b) => f i.val)).reverse.prod =
      (List.ofFn (fun i : Fin b => f (a + i.val))).reverse.prod *
        (List.ofFn (fun i : Fin a => f i.val)).reverse.prod := by
  simp only [List.ofFn_add, List.reverse_append, List.prod_append]
  rfl

private theorem matching_reverse_prod_adjoint (q k m : ℕ) {length : ℕ}
    (layers : Fin length → ℕ) :
    ((List.ofFn (fun i => circuitMoment q k matching(m, layers i))).reverse.prod).adjoint =
      (List.ofFn (fun i => circuitMoment q k matching(m, layers i.rev))).reverse.prod := by
  induction length with
  | zero => exact ContinuousLinearMap.adjoint_one
  | succ length ih =>
    rw [List.ofFn_succ, List.reverse_cons, List.prod_append, List.prod_singleton,
      ContinuousLinearMap.mul_def, ContinuousLinearMap.adjoint_comp,
      List.ofFn_succ', List.concat_eq_append, List.reverse_append,
      List.reverse_singleton, List.prod_append, List.prod_singleton]
    simp only [Fin.rev_last, Fin.rev_castSucc]
    rw [ih, circuitMoment_adjoint_of_disjoint q _ (pairwise_disjoint_sites (ringPairs m (layers 0)))]
    rfl

/-- The first `h+1` layers form an exact half-word for depth `2*h+1`. -/
theorem brickworkMoment_adjoint_mul_self (q k m h : ℕ) :
    (brickworkMoment q k m (h + 1)).adjoint * brickworkMoment q k m (h + 1) =
      brickworkMoment q k m (2 * h + 1) := by
  have hreverse :
      (List.ofFn (fun i : Fin h => circuitMoment q k matching(m, h + 1 + i.val))).reverse.prod =
        (brickworkMoment q k m h).adjoint := by
    rw [brickworkMoment_layers, matching_reverse_prod_adjoint]
    apply congrArg (fun f : Fin h → _ => (List.ofFn f).reverse.prod)
    funext i
    have hpar : (h + 1 + i.val) % 2 = i.rev.val % 2 := by
      have hi := i.isLt
      simp only [Fin.val_rev]
      omega
    have he : ringPairs m (h + 1 + i.val) = ringPairs m i.rev.val := by
      simp only [ringPairs, hpar]
    rw [he]
  have hlong : brickworkMoment q k m (2 * h + 1) =
      (brickworkMoment q k m h).adjoint * brickworkMoment q k m (h + 1) := by
    rw [brickworkMoment_layers]
    rw [show 2 * h + 1 = (h + 1) + h by omega,
      reverse_prod_ofFn_add (fun t => circuitMoment q k matching(m, t)) (h + 1) h,
      hreverse, ← brickworkMoment_layers]
  rw [hlong]
  have hadj : (brickworkMoment q k m (h + 1)).adjoint =
      (brickworkMoment q k m h).adjoint * circuitMoment q k matching(m, h) := by
    rw [brickworkMoment_succ, ContinuousLinearMap.mul_def, ContinuousLinearMap.adjoint_comp,
      circuitMoment_adjoint_of_disjoint q _ (pairwise_disjoint_sites (ringPairs m h))]
    rfl
  rw [hadj, brickworkMoment_succ, ← mul_assoc, mul_assoc (brickworkMoment q k m h).adjoint,
    circuitMoment_mul_self_of_disjoint q _ (pairwise_disjoint_sites (ringPairs m h)), mul_assoc]

/-- The centered half-word square gives Hilbert--Schmidt positivity, not a CP assertion. -/
theorem brickworkMoment_sub_haarMoment (q k m h : ℕ) :
    let H := ∫ U, vecActOn (k := k) U ∂haarProb (q ^ (2 * m))
    brickworkMoment q k m (2 * h + 1) - H =
      (brickworkMoment q k m (h + 1) - H).adjoint *
        (brickworkMoment q k m (h + 1) - H) := by
  let H := ∫ U, vecActOn (k := k) U ∂haarProb (q ^ (2 * m))
  have hadj : H.adjoint = H :=
    integral_vecActOn_comp_adjoint (ContinuousMonoidHom.id _)
  have hid : H * H = H := vecActOn.integral_mul_self_eq (haarProb (q ^ (2 * m)))
  have hright : (brickworkMoment q k m (h + 1)).adjoint * H = H := by
    change (circuitMoment q k (brickworkSchedule m (h + 1))).adjoint * _ = _
    rw [circuitMoment_adjoint, circuitMoment_mul_integral_vecActOn]
  have hleft : H * brickworkMoment q k m (h + 1) = H :=
    integral_vecActOn_mul_circuitMoment q k _
  change brickworkMoment q k m (2 * h + 1) - H = _
  symm
  rw [map_sub, hadj, sub_mul, mul_sub, mul_sub,
    brickworkMoment_adjoint_mul_self, hright, hleft, hid, sub_self, sub_zero]

end

end SchurWeyl.Circuits
