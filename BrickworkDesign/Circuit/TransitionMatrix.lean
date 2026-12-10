/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import BrickworkDesign.Circuit.BitstringProjectors
import BrickworkDesign.Circuit.OperatorExpansion
import BrickworkDesign.Circuit.Brickwork

/-!
# Transition matrices in the normalized operators Π_a

For a linear map `T` on matrices over two copies, `transitionMatrix q T` has
entries `Λ_T(a,b) = 2⁻ⁿ Tr(P_a T(Π_b))`, where `Π_b = P_b / Tr(P_b)`.
Rows label output bitstrings and columns label input bitstrings. For `q ≥ 2`, when `T`
preserves the span of the `P_a`, these are its coefficients in the `Π_a` basis.
For an arbitrary linear map they may be complex and need not be stochastic.

Complete matching layers supply absorption on both sides, so the operator
expansions below hold for every input matrix. The trace-dual identity is a
weighted transpose with no complex conjugation: the trace pairing is bilinear.
`CircuitStochastic` proves stochasticity, and `HaarTransition` identifies `Γ` and
the Haar stationary law. `LocalTransitions` treats embedded gates; `OperatorExpansion`
supplies the inner-product algebra. Complete positivity is treated separately.
-/

noncomputable section
open MeasureTheory
open scoped BigOperators Matrix
open InnerProductSpace

namespace SchurWeyl.Circuits

/-- The entries `Λ_T(a,b) = 2⁻ⁿ Tr(P_a T(Π_b))`, with output rows and input columns.
For `q ≥ 2`, these are coefficients in the `Π_a` basis when `T` preserves the span of the `P_a`.
For arbitrary linear maps the entries may be complex and need not be stochastic. -/
def transitionMatrix {n : ℕ} (q : ℕ)
    (T : MatrixMap (Fin 2 → Fin (q ^ n)) (Fin 2 → Fin (q ^ n)) ℂ) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  Matrix.of fun a b =>
    (bitstringProjector q a * T ((bitstringProjector q b).trace⁻¹ • bitstringProjector q b)).trace

/-! ### Vectorization bridge -/

/-- Row–column vectorization of a matrix map, used only inside proofs. -/
private abbrev vec {ι : Type*} [Fintype ι] [DecidableEq ι] (T : MatrixMap ι ι ℂ) :
    EuclideanSpace ℂ (ι × ι) →L[ℂ] EuclideanSpace ℂ (ι × ι) :=
  Matrix.toEuclideanCLM (𝕜 := ℂ) (n := ι × ι) (MatrixMap.toMatrix T)

private theorem vec_matrixVec {ι : Type*} [Fintype ι] [DecidableEq ι] (T : MatrixMap ι ι ℂ)
    (X : Matrix ι ι ℂ) : vec T (matrixVec X) = matrixVec (T X) :=
  transfer_matrixVec T X

private theorem vec_mul {ι : Type*} [Fintype ι] [DecidableEq ι] (S T : MatrixMap ι ι ℂ) :
    vec (S * T) = vec S * vec T := by
  ext1 x
  obtain ⟨X, rfl⟩ := matrixVec.surjective x
  rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, vec_matrixVec, vec_matrixVec,
    vec_matrixVec, Module.End.mul_apply]

/-- Pairing the vectorized projector with `X` gives `Tr(P_a X) / 2^n`. -/
theorem inner_matrixVec_bitstringProjector_eq_trace {n : ℕ} (q : ℕ) (a : Fin n → Bool)
    (X : Matrix (Fin 2 → Fin (q ^ n)) (Fin 2 → Fin (q ^ n)) ℂ) :
    inner ℂ (matrixVec (bitstringProjector q a)) (matrixVec X) = (bitstringProjector q a * X).trace := by
  rw [inner_matrixVec_matrixVec, (bitstringProjector_isHermitian q a).eq]

/-- The trace-form coefficient is the vectorized inner-product coefficient. -/
private theorem transitionMatrix_eq_inner {n : ℕ} (q : ℕ)
    (T : MatrixMap (Fin 2 → Fin (q ^ n)) (Fin 2 → Fin (q ^ n)) ℂ) (a b : Fin n → Bool) :
    transitionMatrix q T a b = inner ℂ (matrixVec (bitstringProjector q a))
      (vec T ((bitstringProjector q b).trace⁻¹ • matrixVec (bitstringProjector q b))) := by
  rw [← map_smul, vec_matrixVec, inner_matrixVec_bitstringProjector_eq_trace]
  rfl

private abbrev bitstringProjection {n : ℕ} (q : ℕ) :
    EuclideanSpace ℂ ((Fin 2 → Fin (q ^ n)) × (Fin 2 → Fin (q ^ n))) →L[ℂ]
      EuclideanSpace ℂ ((Fin 2 → Fin (q ^ n)) × (Fin 2 → Fin (q ^ n))) :=
  ∑ a : Fin n → Bool, (bitstringProjector q a).trace⁻¹ •
    rankOne ℂ (matrixVec (bitstringProjector q a)) (matrixVec (bitstringProjector q a))

private theorem perm_two_spectral_entry (q : ℕ) (σ : Equiv.Perm (Fin 2))
    (u v : Fin 2 → Fin q) :
    (∑ b : Bool, (if b && decide (σ = Equiv.swap 0 1) then (-1 : ℂ) else 1) *
      ((1 + (if b then (-1 : ℂ) else 1) • 𝔽 q) u v / 2)) =
      (Matrix.permMatrixHom (σ.arrowCongr (Equiv.refl (Fin q))) :
        Matrix (Fin 2 → Fin q) (Fin 2 → Fin q) ℂ) u v := by
  have h := Finset.mem_univ σ
  rw [sum_perm_k2_eq_set_id_swap] at h
  simp only [Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with rfl | rfl
  · have hne : (Equiv.refl (Fin 2)) ≠ Equiv.swap 0 1 := by decide
    simp only [hne, decide_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
      Fintype.sum_bool, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul, neg_mul, one_mul]
    have hP : (Matrix.permMatrixHom
        ((Equiv.refl (Fin 2)).arrowCongr (Equiv.refl (Fin q))) :
        Matrix (Fin 2 → Fin q) (Fin 2 → Fin q) ℂ) = 1 := map_one _
    rw [hP]
    ring
  · simp only [decide_true, Bool.and_true, Fintype.sum_bool,
      Bool.false_eq_true, ↓reduceIte, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul, neg_mul, one_mul]
    change _ = 𝔽 q u v
    ring

/-- A complete matching permutation operator is a signed sum of the projectors `P_a / 2^n`. -/
private theorem coveringPerm_eq_sum_bitstringProjector {m s n : ℕ} (q : ℕ)
    (e : Fin m × Fin s ≃ Fin n) (σ : Fin m → Equiv.Perm (Fin 2)) :
    let restrict := fun (z : Fin 2 → Fin (q ^ n)) (g : Fin m) =>
      fun c => finFunctionFinEquiv (fun a => finFunctionFinEquiv.symm (z c) (e (g, a)))
    (Matrix.piProd fun g => (Matrix.permMatrixHom
      ((σ g).arrowCongr (Equiv.refl (Fin (q ^ s)))) :
        Matrix (Fin 2 → Fin (q ^ s)) (Fin 2 → Fin (q ^ s)) ℂ)).submatrix restrict restrict =
      ∑ a : Fin n → Bool,
        (∏ i, if a i && decide (σ (e.symm i).1 = Equiv.swap 0 1) then (-1 : ℂ) else 1) •
          bitstringProjector q a := by
  classical
  intro restrict
  rw [layerPerm_eq_sitePiProd q e σ]
  ext I J
  have hE (a : Fin n → Bool) : bitstringProjector q a I J =
      ∏ i, (1 + (if a i then (-1 : ℂ) else 1) • 𝔽 q)
        (fun c => finFunctionFinEquiv.symm (I c) i)
        (fun c => finFunctionFinEquiv.symm (J c) i) / 2 :=
    matrixVec_bitstringProjector_apply q a (I, J)
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, hE,
    ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i (b : Bool) =>
    (if b && decide (σ (e.symm i).1 = Equiv.swap 0 1) then (-1 : ℂ) else 1) *
      ((1 + (if b then (-1 : ℂ) else 1) • 𝔽 q)
        (fun c => finFunctionFinEquiv.symm (I c) i)
        (fun c => finFunctionFinEquiv.symm (J c) i) / 2))]
  simp only [perm_two_spectral_entry, Matrix.submatrix_apply, Matrix.piProd, Matrix.of_apply]
  rfl


private theorem matrixVec_mem_projector_span_of_eq_sum {n : ℕ} (q : ℕ)
    (X : Matrix (Fin 2 → Fin (q ^ n)) (Fin 2 → Fin (q ^ n)) ℂ)
    (c : (Fin n → Bool) → ℂ) (h : X = ∑ a, c a • bitstringProjector q a) :
    matrixVec X ∈
      Submodule.span ℂ (Set.range fun a : Fin n → Bool => matrixVec (bitstringProjector q a)) := by
  rw [h]
  simp only [map_sum, map_smul]
  exact Submodule.sum_mem _ fun a _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)

private theorem bitstringProjection_rankOne {n q : ℕ} (hq : 2 ≤ q)
    (X Y : Matrix (Fin 2 → Fin (q ^ n)) (Fin 2 → Fin (q ^ n)) ℂ)
    (hX : matrixVec X ∈ Submodule.span ℂ
      (Set.range fun a : Fin n → Bool => matrixVec (bitstringProjector q a)))
    (hY : matrixVec Y ∈ Submodule.span ℂ
      (Set.range fun a : Fin n → Bool => matrixVec (bitstringProjector q a))) :
    bitstringProjection q * rankOne ℂ (matrixVec X) (matrixVec Y) =
        rankOne ℂ (matrixVec X) (matrixVec Y) ∧
      rankOne ℂ (matrixVec X) (matrixVec Y) * bitstringProjection q =
        rankOne ℂ (matrixVec X) (matrixVec Y) := by
  let v := fun a : Fin n → Bool => matrixVec (bitstringProjector q a)
  let w := fun a : Fin n → Bool => (bitstringProjector q a).trace.re
  have hw (a) : w a ≠ 0 := (trace_bitstringProjector_re_pos hq a).ne'
  have hi (a b) : inner ℂ (v a) (v b) = if a = b then (w a : ℂ) else 0 := by
    simp only [v, w, inner_matrixVec_bitstringProjector, trace_bitstringProjector_eq_ofReal,
      Complex.ofReal_re]
  constructor
  · simpa only [v, w, bitstringProjection, trace_bitstringProjector_eq_ofReal,
      Complex.ofReal_re] using
      weighted_rankOne_sum_mul_rankOne v w hw hi (matrixVec X) (matrixVec Y) hX
  · simpa only [v, w, bitstringProjection, trace_bitstringProjector_eq_ofReal,
      Complex.ofReal_re] using
      rankOne_mul_weighted_rankOne_sum v w hw hi (matrixVec X) (matrixVec Y) hY

private theorem bitstringProjection_covering {s n m q : ℕ} (hq : 2 ≤ q) (hs : 2 ≤ q ^ s)
    (e : Fin m × Fin s ≃ Fin n) :
    let L := vec (List.ofFn fun g : Fin m => momentOp 2 ((haarProb (q ^ s)).map
      (localGate q ((Function.Embedding.sectR g (Fin s)).trans e.toEmbedding)))).prod
    bitstringProjection q * L = L ∧ L * bitstringProjection q = L := by
  intro L
  let G := Matrix.gram ℂ (fun σ : Equiv.Perm (Fin 2) =>
    matrixVec (Matrix.permMatrixHom (σ.arrowCongr (Equiv.refl (Fin (q ^ s))))))
  let restrict := fun (z : Fin 2 → Fin (q ^ n)) (g : Fin m) =>
    fun c => finFunctionFinEquiv (fun a => finFunctionFinEquiv.symm (z c) (e (g, a)))
  let P := fun σ : Fin m → Equiv.Perm (Fin 2) =>
    (Matrix.piProd fun g => (Matrix.permMatrixHom
      ((σ g).arrowCongr (Equiv.refl (Fin (q ^ s)))) :
        Matrix (Fin 2 → Fin (q ^ s)) (Fin 2 → Fin (q ^ s)) ℂ)).submatrix restrict restrict
  have hP (σ) : matrixVec (P σ) ∈
      Submodule.span ℂ (Set.range fun a : Fin n → Bool => matrixVec (bitstringProjector q a)) :=
    matrixVec_mem_projector_span_of_eq_sum q (P σ) _
      (coveringPerm_eq_sum_bitstringProjector q e σ)
  have hL : L = ∑ σ : Fin m → Equiv.Perm (Fin 2), ∑ π : Fin m → Equiv.Perm (Fin 2),
      (∏ g, G⁻¹ (σ g) (π g)) • rankOne ℂ (matrixVec (P σ)) (matrixVec (P π)) := by
    dsimp only [L]
    ext1 x
    obtain ⟨X, rfl⟩ := matrixVec.surjective x
    rw [vec_matrixVec, prod_momentOp_eq_weingarten_sum q hs e X]
    simp only [G, P, restrict, map_sum, map_smul, _root_.sum_apply, _root_.smul_apply,
      rankOne_apply, inner_matrixVec_matrixVec, smul_smul]
  rw [hL]
  constructor
  · simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro σ _
    apply Finset.sum_congr rfl
    intro τ _
    change (bitstringProjection q).comp (_ • _) = _
    rw [ContinuousLinearMap.comp_smul]
    exact congrArg (fun A => _ • A)
      (bitstringProjection_rankOne hq (P σ) (P τ) (hP σ) (hP τ)).1
  · simp only [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro σ _
    apply Finset.sum_congr rfl
    intro τ _
    change ContinuousLinearMap.comp (_ • _) (bitstringProjection q) = _
    rw [ContinuousLinearMap.smul_comp]
    exact congrArg (fun A => _ • A)
      (bitstringProjection_rankOne hq (P σ) (P τ) (hP σ) (hP τ)).2

private theorem bitstringProjection_matching {q : ℕ} (hq : 2 ≤ q) (m t : ℕ) :
    let L := vec (List.ofFn fun g : Fin m => momentOp 2 ((haarProb (q ^ 2)).map
      (localGate q ((Function.Embedding.sectR g (Fin 2)).trans (ringPairs m t).toEmbedding)))).prod
    bitstringProjection q * L = L ∧ L * bitstringProjection q = L :=
  bitstringProjection_covering hq (by nlinarith) (ringPairs m t)

private theorem bitstringProjection_brickwork {q : ℕ} (hq : 2 ≤ q) (m depth : ℕ) :
    let Φ := fun block : Fin 2 ↪ Fin (2 * m) =>
      momentOp 2 ((haarProb (q ^ 2)).map (localGate q block))
    let circuit := fun depth : ℕ =>
      (List.ofFn fun t : Fin depth =>
        (List.ofFn fun g : Fin m => Φ ((Function.Embedding.sectR g (Fin 2)).trans
            (ringPairs m t.val).toEmbedding)).prod).prod
    bitstringProjection q * vec (circuit (depth + 1)) =
        vec (circuit (depth + 1)) ∧
      vec (circuit (depth + 1)) * bitstringProjection q =
        vec (circuit (depth + 1)) := by
  intro Φ circuit
  dsimp only [circuit, Φ]
  constructor
  · induction depth with
    | zero =>
      simpa only [brickworkMoment_succ, brickworkMoment_zero, one_mul] using
        (bitstringProjection_matching hq m 0).1
    | succ depth ih =>
      have hs := brickworkMoment_succ q 2 m (depth + 1)
      dsimp only at hs
      rw [hs, vec_mul, ← mul_assoc, ih]
  · have hs := brickworkMoment_succ q 2 m depth
    dsimp only at hs
    rw [hs, vec_mul, mul_assoc, (bitstringProjection_matching hq m depth).2]

/-- The trace dual of a brickwork moment has its last, self-dual, layer as the left factor. -/
private theorem brickworkMoment_succ_dual (q m depth : ℕ) :
    let Φ := fun block : Fin 2 ↪ Fin (2 * m) =>
      momentOp 2 ((haarProb (q ^ 2)).map (localGate q block))
    let circuit := fun depth : ℕ =>
      (List.ofFn fun t : Fin depth =>
        (List.ofFn fun g : Fin m => Φ ((Function.Embedding.sectR g (Fin 2)).trans
            (ringPairs m t.val).toEmbedding)).prod).prod
    (circuit (depth + 1)).dual =
      (List.ofFn fun g : Fin m => momentOp 2 ((haarProb (q ^ 2)).map
        (localGate q ((Function.Embedding.sectR g (Fin 2)).trans
          (ringPairs m depth).toEmbedding)))).prod *
        (circuit depth).dual := by
  intro Φ circuit
  dsimp only [circuit, Φ]
  have hs := brickworkMoment_succ q 2 m depth
  dsimp only at hs
  rw [hs, MatrixMap.dual_mul,
    dual_prod_momentOp_of_disjoint q 2 _ (pairwise_disjoint_sites (ringPairs m depth))]

private theorem bitstringProjection_brickwork_dual {q : ℕ} (hq : 2 ≤ q) (m depth : ℕ) :
    let Φ := fun block : Fin 2 ↪ Fin (2 * m) =>
      momentOp 2 ((haarProb (q ^ 2)).map (localGate q block))
    let circuit := fun depth : ℕ =>
      (List.ofFn fun t : Fin depth =>
        (List.ofFn fun g : Fin m => Φ ((Function.Embedding.sectR g (Fin 2)).trans
            (ringPairs m t.val).toEmbedding)).prod).prod
    bitstringProjection q * vec (circuit (depth + 1)).dual =
      vec (circuit (depth + 1)).dual := by
  intro Φ circuit
  dsimp only [circuit, Φ]
  rw [brickworkMoment_succ_dual, vec_mul, ← mul_assoc, (bitstringProjection_matching hq m depth).1]

private theorem permMatrix_eq_sum_bitstringProjector {n : ℕ} (q : ℕ)
    (σ : Equiv.Perm (Fin 2)) :
    (Matrix.permMatrixHom (σ.arrowCongr (Equiv.refl (Fin (q ^ n)))) :
      Matrix (Fin 2 → Fin (q ^ n)) (Fin 2 → Fin (q ^ n)) ℂ) =
      ∑ a : Fin n → Bool,
        (∏ i, if a i && decide (σ = Equiv.swap 0 1) then (-1 : ℂ) else 1) •
          bitstringProjector q a := by
  have hσ := Finset.mem_univ σ
  rw [sum_perm_k2_eq_set_id_swap] at hσ
  simp only [Finset.mem_insert, Finset.mem_singleton] at hσ
  rcases hσ with rfl | rfl
  · have hP : (Matrix.permMatrixHom ((Equiv.refl (Fin 2)).arrowCongr
        (Equiv.refl (Fin (q ^ n)))) :
        Matrix (Fin 2 → Fin (q ^ n)) (Fin 2 → Fin (q ^ n)) ℂ) = 1 :=
      map_one Matrix.permMatrixHom
    rw [hP]
    simpa [show Equiv.refl (Fin 2) ≠ Equiv.swap 0 1 by decide] using
      (sum_bitstringProjector (n := n) q).symm
  · change 𝔽 (q ^ n) = _
    rw [show 𝔽 (q ^ n) = 𝔽 (q ^ n) * (∑ a : Fin n → Bool, bitstringProjector q a) by
      rw [sum_bitstringProjector, Matrix.mul_one], Finset.mul_sum]
    simp only [swap_mul_bitstringProjector, decide_true, Bool.and_true]

private theorem bitstringProjection_haar {n q : ℕ} (hq : 2 ≤ q) (hn : 0 < n) :
    bitstringProjection q * vec (momentOp 2 (haarProb (q ^ n))) =
        vec (momentOp 2 (haarProb (q ^ n))) ∧
      vec (momentOp 2 (haarProb (q ^ n))) * bitstringProjection q =
        vec (momentOp 2 (haarProb (q ^ n))) := by
  have hd : 2 ≤ q ^ n := hq.trans (le_self_pow (by omega) (by omega))
  let P := fun σ : Equiv.Perm (Fin 2) => (Matrix.permMatrixHom
    (σ.arrowCongr (Equiv.refl (Fin (q ^ n)))) :
      Matrix (Fin 2 → Fin (q ^ n)) (Fin 2 → Fin (q ^ n)) ℂ)
  let G := Matrix.gram ℂ (fun σ => matrixVec (P σ))
  have hP (σ) : matrixVec (P σ) ∈
      Submodule.span ℂ (Set.range fun a : Fin n → Bool => matrixVec (bitstringProjector q a)) :=
    matrixVec_mem_projector_span_of_eq_sum q (P σ) _ (permMatrix_eq_sum_bitstringProjector q σ)
  have hL : vec (momentOp 2 (haarProb (q ^ n))) =
      ∑ σ : Equiv.Perm (Fin 2), ∑ τ : Equiv.Perm (Fin 2),
        G⁻¹ σ τ • rankOne ℂ (matrixVec (P σ)) (matrixVec (P τ)) := by
    ext1 x
    obtain ⟨X, rfl⟩ := matrixVec.surjective x
    rw [vec_matrixVec, momentOp_haar_eq_sum hd]
    simp only [G, P, map_sum, map_smul, _root_.sum_apply, _root_.smul_apply,
      rankOne_apply, inner_matrixVec_matrixVec, Matrix.permMatrixHom_apply,
      Matrix.conjTranspose_permMatrix, inv_inv, Matrix.mulVec, dotProduct, Finset.sum_smul, smul_smul]
    rfl
  rw [hL]
  constructor
  · simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro σ _
    apply Finset.sum_congr rfl
    intro τ _
    change (bitstringProjection q).comp (_ • _) = _
    rw [ContinuousLinearMap.comp_smul]
    exact congrArg (fun A => _ • A)
      (bitstringProjection_rankOne hq (P σ) (P τ) (hP σ) (hP τ)).1
  · simp only [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro σ _
    apply Finset.sum_congr rfl
    intro τ _
    change ContinuousLinearMap.comp (_ • _) (bitstringProjection q) = _
    rw [ContinuousLinearMap.smul_comp]
    exact congrArg (fun A => _ • A)
      (bitstringProjection_rankOne hq (P σ) (P τ) (hP σ) (hP τ)).2

/-! ### Transition coefficients -/

/-- The defining trace formula `Λ_T(a,b) = 2⁻ⁿ Tr(P_a T(Π_b))`. -/
theorem transitionMatrix_eq_trace {n : ℕ} (q : ℕ)
    (T : MatrixMap (Fin 2 → Fin (q ^ n)) (Fin 2 → Fin (q ^ n)) ℂ) (a b : Fin n → Bool) :
    transitionMatrix q T a b =
      (bitstringProjector q a * T ((bitstringProjector q b).trace⁻¹ • bitstringProjector q b)).trace :=
  rfl

/-- Multiplying a transition entry by `Tr(P_b / 2^n)` undoes the normalized input. -/
theorem transitionMatrix_mul_trace {n q : ℕ} (hq : 2 ≤ q)
    (T : MatrixMap (Fin 2 → Fin (q ^ n)) (Fin 2 → Fin (q ^ n)) ℂ) (a b : Fin n → Bool) :
    transitionMatrix q T a b * (bitstringProjector q b).trace =
      (bitstringProjector q a * T (bitstringProjector q b)).trace := by
  rw [transitionMatrix_eq_trace, map_smul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
    mul_right_comm, inv_mul_cancel₀ (trace_bitstringProjector_ne_zero hq b), one_mul]

private theorem operator_expansion {n : ℕ} (q : ℕ)
    (T : MatrixMap (Fin 2 → Fin (q ^ n)) (Fin 2 → Fin (q ^ n)) ℂ)
    (hc : bitstringProjection q * vec T = vec T ∧ vec T * bitstringProjection q = vec T)
    (X : Matrix (Fin 2 → Fin (q ^ n)) (Fin 2 → Fin (q ^ n)) ℂ) :
    T X = ∑ a : Fin n → Bool, ∑ b : Fin n → Bool,
      (transitionMatrix q T a b * (bitstringProjector q b * X).trace) •
        ((bitstringProjector q a).trace⁻¹ • bitstringProjector q a) := by
  let v := fun a : Fin n → Bool => matrixVec (bitstringProjector q a)
  let w := fun a : Fin n → Bool => (bitstringProjector q a).trace.re
  have hleft : (∑ a, (w a : ℂ)⁻¹ • rankOne ℂ (v a) (v a)) * vec T = vec T := by
    simpa only [v, w, bitstringProjection, trace_bitstringProjector_eq_ofReal,
      Complex.ofReal_re] using hc.1
  have hright : vec T * (∑ a, (w a : ℂ)⁻¹ • rankOne ℂ (v a) (v a)) = vec T := by
    simpa only [v, w, bitstringProjection, trace_bitstringProjector_eq_ofReal,
      Complex.ofReal_re] using hc.2
  have he := operator_expansion_of_compressed v w _ hleft hright (matrixVec X)
  simp only [v, w, trace_bitstringProjector_eq_ofReal, Complex.ofReal_re,
    inner_matrixVec_bitstringProjector_eq_trace] at he
  apply matrixVec.injective
  rw [← vec_matrixVec, he]
  simp only [map_sum, map_smul, transitionMatrix_eq_inner,
    trace_bitstringProjector_eq_ofReal]

/-- The exact expansion `Φ(X) = 2⁻ⁿ ∑_{a,b} Λ(a,b) Tr(P_b X) Π_a`.
It holds for every input matrix `X`; complete matching layers give absorption
on both sides. -/
theorem brickworkMoment_operator_expansion {q : ℕ} (hq : 2 ≤ q) (m depth : ℕ)
    (X : Matrix (Fin 2 → Fin (q ^ (2 * m))) (Fin 2 → Fin (q ^ (2 * m))) ℂ) :
    let Φ := fun block : Fin 2 ↪ Fin (2 * m) =>
      momentOp 2 ((haarProb (q ^ 2)).map (localGate q block))
    let circuit := fun depth : ℕ =>
      (List.ofFn fun t : Fin depth =>
        (List.ofFn fun g : Fin m => Φ ((Function.Embedding.sectR g (Fin 2)).trans
            (ringPairs m t.val).toEmbedding)).prod).prod
    circuit (depth + 1) X =
      ∑ a : Fin (2 * m) → Bool, ∑ b : Fin (2 * m) → Bool,
        (transitionMatrix q (circuit (depth + 1)) a b *
          (bitstringProjector q b * X).trace) •
          ((bitstringProjector q a).trace⁻¹ • bitstringProjector q a) := by
  intro Φ circuit
  dsimp only [circuit, Φ]
  exact operator_expansion q _ (bitstringProjection_brickwork hq m depth) X

/-- The global Haar moment has the expansion
`Φ_Haar(X) = 2⁻ⁿ ∑_{a,b} Λ_Haar(a,b) Tr(P_b X) Π_a` for every input `X`. -/
theorem haarMoment_operator_expansion {n q : ℕ} (hq : 2 ≤ q) (hn : 0 < n)
    (X : Matrix (Fin 2 → Fin (q ^ n)) (Fin 2 → Fin (q ^ n)) ℂ) :
    momentOp 2 (haarProb (q ^ n)) X =
      ∑ a : Fin n → Bool, ∑ b : Fin n → Bool,
        (transitionMatrix q (momentOp 2 (haarProb (q ^ n))) a b *
          (bitstringProjector q b * X).trace) •
          ((bitstringProjector q a).trace⁻¹ • bitstringProjector q a) :=
  operator_expansion q _ (bitstringProjection_haar hq hn) X

/-- The trace dual gives the weighted transpose
`Λ_{T.dual}(a,b) = Tr(P_a) / Tr(P_b) * Λ_T(b,a)`.
The bilinear trace pairing introduces no complex conjugation or reversibility assumption. -/
theorem transitionMatrix_dual {n q : ℕ} (hq : 2 ≤ q)
    (T : MatrixMap (Fin 2 → Fin (q ^ n)) (Fin 2 → Fin (q ^ n)) ℂ) (a b : Fin n → Bool) :
    transitionMatrix q T.dual a b =
      ((bitstringProjector q a).trace / (bitstringProjector q b).trace) *
        transitionMatrix q T b a := by
  have ha := trace_bitstringProjector_ne_zero hq a
  have hb := trace_bitstringProjector_ne_zero hq b
  simp only [transitionMatrix_eq_trace, map_smul, Matrix.mul_smul, Matrix.trace_smul,
    smul_eq_mul]
  rw [← MatrixMap.Dual.trace_eq, Matrix.trace_mul_comm]
  field_simp

/-- The identity map has the identity transition matrix. -/
@[simp] theorem transitionMatrix_one {n q : ℕ} (hq : 2 ≤ q) :
    transitionMatrix (n := n) q 1 = 1 := by
  ext a b
  rw [transitionMatrix_eq_trace, Module.End.one_apply, Matrix.mul_smul, bitstringProjector_mul,
    Matrix.trace_smul, Matrix.one_apply]
  by_cases hab : a = b
  · subst b
    simp [trace_bitstringProjector_ne_zero hq a]
  · simp [hab]

private theorem transitionMatrix_mul_of_compressed {n : ℕ} (q : ℕ)
    (S T : MatrixMap (Fin 2 → Fin (q ^ n)) (Fin 2 → Fin (q ^ n)) ℂ)
    (hc : bitstringProjection q * vec T = vec T) :
    transitionMatrix q (S * T) = transitionMatrix q S * transitionMatrix q T := by
  ext a b
  rw [Matrix.mul_apply]
  have hleft : (∑ a : Fin n → Bool, ((bitstringProjector q a).trace.re : ℂ)⁻¹ •
      rankOne ℂ (matrixVec (bitstringProjector q a)) (matrixVec (bitstringProjector q a))) * vec T =
        vec T := by
    simpa only [bitstringProjection, trace_bitstringProjector_eq_ofReal, Complex.ofReal_re] using hc
  have h := weighted_inner_mul_of_compressed (fun a => matrixVec (bitstringProjector q a))
    (fun a => (bitstringProjector q a).trace.re) (vec S) (vec T) hleft a b
  simp only [trace_bitstringProjector_eq_ofReal, Complex.ofReal_re] at h
  simp only [transitionMatrix_eq_inner, vec_mul]
  simpa only [trace_bitstringProjector_eq_ofReal] using h

/-- Appending one later matching multiplies its transition matrix on the right,
consistently with the Heisenberg circuit order. -/
theorem brickworkMoment_transitionMatrix_succ {q : ℕ} (hq : 2 ≤ q) (m depth : ℕ) :
    let Φ := fun block : Fin 2 ↪ Fin (2 * m) =>
      momentOp 2 ((haarProb (q ^ 2)).map (localGate q block))
    let circuit := fun depth : ℕ =>
      (List.ofFn fun t : Fin depth =>
        (List.ofFn fun g : Fin m => Φ ((Function.Embedding.sectR g (Fin 2)).trans
            (ringPairs m t.val).toEmbedding)).prod).prod
    let sites := fun g : Fin m =>
      (Function.Embedding.sectR g (Fin 2)).trans (ringPairs m depth).toEmbedding
    transitionMatrix q (circuit (depth + 1)) =
      transitionMatrix q (circuit depth) *
        transitionMatrix q (List.ofFn fun g => Φ (sites g)).prod := by
  intro Φ circuit
  dsimp only [circuit, Φ]
  have hs := brickworkMoment_succ q 2 m depth
  dsimp only at hs
  rw [hs]
  exact transitionMatrix_mul_of_compressed q _ _ (bitstringProjection_matching hq m depth).1

/-- Chronological evolution of transition columns: the trace dual of the Heisenberg moment
applies a newly appended matching last, so its transition matrix is the left factor. -/
theorem brickworkMoment_dual_transitionMatrix_succ {q : ℕ} (hq : 2 ≤ q) (m depth : ℕ) :
    let Φ := fun block : Fin 2 ↪ Fin (2 * m) =>
      momentOp 2 ((haarProb (q ^ 2)).map (localGate q block))
    let circuit := fun depth : ℕ =>
      (List.ofFn fun t : Fin depth =>
        (List.ofFn fun g : Fin m => Φ ((Function.Embedding.sectR g (Fin 2)).trans
            (ringPairs m t.val).toEmbedding)).prod).prod
    let sites := fun g : Fin m =>
      (Function.Embedding.sectR g (Fin 2)).trans (ringPairs m depth).toEmbedding
    transitionMatrix q (circuit (depth + 1)).dual =
      transitionMatrix q (List.ofFn fun g => Φ (sites g)).prod *
        transitionMatrix q (circuit depth).dual := by
  intro Φ circuit
  dsimp only [circuit, Φ]
  rw [brickworkMoment_succ_dual]
  cases depth with
  | zero => simp only [brickworkMoment_zero, MatrixMap.dual_one, transitionMatrix_one hq,
      mul_one]
  | succ depth =>
    exact transitionMatrix_mul_of_compressed q _ _ (bitstringProjection_brickwork_dual hq m depth)

/-- The odd-depth channel identity gives the matrix factorization
`Λ = Λ_W * Λ_{W.dual}`, where `W` is the moment of the first `h+1` layers.
Thus the right factor is the paper's `Λ̃`, with chronological column evolution. -/
theorem brickworkMoment_transitionMatrix_mul_dual_self {q : ℕ} (hq : 2 ≤ q) (m h : ℕ) :
    let Φ := fun block : Fin 2 ↪ Fin (2 * m) =>
      momentOp 2 ((haarProb (q ^ 2)).map (localGate q block))
    let circuit := fun depth : ℕ =>
      (List.ofFn fun t : Fin depth =>
        (List.ofFn fun g : Fin m => Φ ((Function.Embedding.sectR g (Fin 2)).trans
            (ringPairs m t.val).toEmbedding)).prod).prod
    transitionMatrix q (circuit (2 * h + 1)) =
      transitionMatrix q (circuit (h + 1)) *
        transitionMatrix q (circuit (h + 1)).dual := by
  intro Φ circuit
  dsimp only [circuit, Φ]
  have hw := brickworkMoment_mul_dual_self q 2 m h
  dsimp only at hw
  rw [← hw]
  exact transitionMatrix_mul_of_compressed q _ _ (bitstringProjection_brickwork_dual hq m h)

end SchurWeyl.Circuits
