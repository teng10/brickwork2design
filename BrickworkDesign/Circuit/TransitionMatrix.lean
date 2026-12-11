/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import BrickworkDesign.Circuit.BitstringProjectors
import BrickworkDesign.Circuit.Brickwork

/-!
# Transition matrices in the normalized operators Π_a

For a linear map `T` on matrices over two copies, `transitionMatrix q T` has
entries `Λ_T(a,b) = 2⁻ⁿ Tr(P_a T(Π_b))`, where `Π_b = P_b / Tr(P_b)`.
Rows label output bitstrings and columns label input bitstrings. For `q ≥ 2`, when `T`
preserves the span of the `P_a`, these are its coefficients in the `Π_a` basis.
For an arbitrary linear map they may be complex and need not be stochastic.

Complete matching layers put the ranges of a circuit and its trace dual in the
span of the `P_a`, giving operator expansions for every input matrix. The trace-dual identity is a
weighted transpose with no complex conjugation: the trace pairing is bilinear.
`CircuitStochastic` proves stochasticity, and `HaarTransition` identifies `Γ` and
the Haar stationary law. `LocalTransitions` treats embedded gates. Complete
positivity is treated separately.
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

/-- Pairing the vectorized projector with `X` gives `Tr(P_a X) / 2^n`. -/
theorem inner_matrixVec_bitstringProjector_eq_trace {n : ℕ} (q : ℕ) (a : Fin n → Bool)
    (X : Matrix (Fin 2 → Fin (q ^ n)) (Fin 2 → Fin (q ^ n)) ℂ) :
    inner ℂ (matrixVec (bitstringProjector q a)) (matrixVec X) = (bitstringProjector q a * X).trace := by
  rw [inner_matrixVec_matrixVec, (bitstringProjector_isHermitian q a).eq]

/-- Transition matrices compose whenever the right factor maps every P_a into the
span of the P_a. -/
theorem transitionMatrix_mul_of_mem_span {n q : ℕ} (hq : 2 ≤ q)
    (S T : MatrixMap (Fin 2 → Fin (q ^ n)) (Fin 2 → Fin (q ^ n)) ℂ)
    (hT : ∀ b : Fin n → Bool, T (bitstringProjector q b) ∈
      Submodule.span ℂ (Set.range fun a : Fin n → Bool => bitstringProjector q a)) :
    transitionMatrix q (S * T) = transitionMatrix q S * transitionMatrix q T := by
  ext a b
  rw [Matrix.mul_apply]
  have hx := eq_sum_bitstringProjector_of_mem_span hq
    (X := T ((bitstringProjector q b).trace⁻¹ • bitstringProjector q b))
    (by rw [map_smul]; exact Submodule.smul_mem _ _ (hT b))
  simp only [transitionMatrix_eq_trace, Module.End.mul_apply]
  conv_lhs => rw [hx]
  simp only [map_sum, map_smul, Matrix.mul_sum, Matrix.mul_smul, Matrix.trace_sum,
    Matrix.trace_smul, smul_eq_mul]
  exact Finset.sum_congr rfl fun c _ => by ring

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

/-! ### The ranges of complete layers and their products -/

private theorem covering_moment_mem_span {s n m q : ℕ} (hs : 2 ≤ q ^ s)
    (e : Fin m × Fin s ≃ Fin n)
    (X : Matrix (Fin 2 → Fin (q ^ n)) (Fin 2 → Fin (q ^ n)) ℂ) :
    (List.ofFn fun g : Fin m => momentOp 2 ((haarProb (q ^ s)).map
      (localGate q ((Function.Embedding.sectR g (Fin s)).trans e.toEmbedding)))).prod X ∈
      Submodule.span ℂ (Set.range fun a : Fin n → Bool => bitstringProjector q a) := by
  rw [prod_momentOp_eq_weingarten_sum q hs e X]
  refine Submodule.sum_mem _ fun σ _ => Submodule.sum_mem _ fun π _ =>
    Submodule.smul_mem _ _ ?_
  dsimp only
  rw [coveringPerm_eq_sum_bitstringProjector q e σ]
  exact Submodule.sum_mem _ fun a _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)

private theorem matching_moment_mem_span {q : ℕ} (hq : 2 ≤ q) (m t : ℕ)
    (X : Matrix (Fin 2 → Fin (q ^ (2 * m))) (Fin 2 → Fin (q ^ (2 * m))) ℂ) :
    (List.ofFn fun g : Fin m => momentOp 2 ((haarProb (q ^ 2)).map
      (localGate q ((Function.Embedding.sectR g (Fin 2)).trans
        (ringPairs m t).toEmbedding)))).prod X ∈
      Submodule.span ℂ (Set.range fun a : Fin (2 * m) → Bool => bitstringProjector q a) :=
  covering_moment_mem_span (by nlinarith) (ringPairs m t) X

private theorem brickwork_moment_mem_span {q : ℕ} (hq : 2 ≤ q) (m depth : ℕ)
    (X : Matrix (Fin 2 → Fin (q ^ (2 * m))) (Fin 2 → Fin (q ^ (2 * m))) ℂ) :
    let Φ := fun block : Fin 2 ↪ Fin (2 * m) =>
      momentOp 2 ((haarProb (q ^ 2)).map (localGate q block))
    let circuit := fun depth : ℕ =>
      (List.ofFn fun t : Fin depth =>
        (List.ofFn fun g : Fin m => Φ ((Function.Embedding.sectR g (Fin 2)).trans
            (ringPairs m t.val).toEmbedding)).prod).prod
    circuit (depth + 1) X ∈
      Submodule.span ℂ (Set.range fun a : Fin (2 * m) → Bool => bitstringProjector q a) := by
  intro Φ circuit
  dsimp only [circuit, Φ]
  induction depth generalizing X with
  | zero =>
    simpa only [brickworkMoment_succ, brickworkMoment_zero, one_mul] using
      matching_moment_mem_span hq m 0 X
  | succ depth ih =>
    have hs := brickworkMoment_succ q 2 m (depth + 1)
    dsimp only at hs
    rw [hs, Module.End.mul_apply]
    exact ih _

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

private theorem brickwork_dual_mem_span {q : ℕ} (hq : 2 ≤ q) (m depth : ℕ)
    (X : Matrix (Fin 2 → Fin (q ^ (2 * m))) (Fin 2 → Fin (q ^ (2 * m))) ℂ) :
    let Φ := fun block : Fin 2 ↪ Fin (2 * m) =>
      momentOp 2 ((haarProb (q ^ 2)).map (localGate q block))
    let circuit := fun depth : ℕ =>
      (List.ofFn fun t : Fin depth =>
        (List.ofFn fun g : Fin m => Φ ((Function.Embedding.sectR g (Fin 2)).trans
            (ringPairs m t.val).toEmbedding)).prod).prod
    (circuit (depth + 1)).dual X ∈
      Submodule.span ℂ (Set.range fun a : Fin (2 * m) → Bool => bitstringProjector q a) := by
  intro Φ circuit
  dsimp only [circuit, Φ]
  rw [brickworkMoment_succ_dual, Module.End.mul_apply]
  exact matching_moment_mem_span hq m depth _

private theorem haar_moment_mem_span {n q : ℕ} (hq : 2 ≤ q) (hn : 0 < n)
    (X : Matrix (Fin 2 → Fin (q ^ n)) (Fin 2 → Fin (q ^ n)) ℂ) :
    momentOp 2 (haarProb (q ^ n)) X ∈
      Submodule.span ℂ (Set.range fun a : Fin n → Bool => bitstringProjector q a) := by
  have hd : 2 ≤ q ^ n := hq.trans (le_self_pow (by omega) (by omega))
  rw [momentOp_haar_eq_sum hd]
  refine Submodule.sum_mem _ fun σ _ => Submodule.smul_mem _ _ ?_
  rw [permMatrix_eq_sum_bitstringProjector q σ]
  exact Submodule.sum_mem _ fun a _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)

/-! ### Channel expansion from the two ranges -/

private theorem operator_expansion {n q : ℕ} (hq : 2 ≤ q)
    (T : MatrixMap (Fin 2 → Fin (q ^ n)) (Fin 2 → Fin (q ^ n)) ℂ)
    (hT : ∀ X, T X ∈ Submodule.span ℂ (Set.range fun a : Fin n → Bool => bitstringProjector q a))
    (hdual : ∀ a, T.dual (bitstringProjector q a) ∈
      Submodule.span ℂ (Set.range fun b : Fin n → Bool => bitstringProjector q b))
    (X : Matrix (Fin 2 → Fin (q ^ n)) (Fin 2 → Fin (q ^ n)) ℂ) :
    T X = ∑ a : Fin n → Bool, ∑ b : Fin n → Bool,
      (transitionMatrix q T a b * (bitstringProjector q b * X).trace) •
        ((bitstringProjector q a).trace⁻¹ • bitstringProjector q a) := by
  rw [eq_sum_bitstringProjector_of_mem_span hq (hT X)]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_smul]
  congr 1
  calc
    (bitstringProjector q a * T X).trace = (T.dual (bitstringProjector q a) * X).trace := by
      rw [Matrix.trace_mul_comm, MatrixMap.Dual.trace_eq, Matrix.trace_mul_comm]
    _ = ∑ b : Fin n → Bool,
        (bitstringProjector q b * T.dual (bitstringProjector q a)).trace *
          (bitstringProjector q b).trace⁻¹ * (bitstringProjector q b * X).trace := by
      conv_lhs => rw [eq_sum_bitstringProjector_of_mem_span hq (hdual a)]
      simp only [Matrix.sum_mul, Matrix.smul_mul, Matrix.trace_sum, Matrix.trace_smul,
        smul_eq_mul, mul_assoc]
    _ = _ := by
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [← MatrixMap.Dual.trace_eq, Matrix.trace_mul_comm (T (bitstringProjector q b)),
        transitionMatrix_eq_trace, map_smul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
      ring

/-- The exact expansion `Φ(X) = 2⁻ⁿ ∑_{a,b} Λ(a,b) Tr(P_b X) Π_a`.
It holds for every input matrix `X`: complete matching layers put the ranges of
the circuit and its trace dual in the span of the `P_a`. -/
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
  exact operator_expansion hq _ (brickwork_moment_mem_span hq m depth)
    (fun a => brickwork_dual_mem_span hq m depth (bitstringProjector q a)) X

/-- The global Haar moment has the expansion
`Φ_Haar(X) = 2⁻ⁿ ∑_{a,b} Λ_Haar(a,b) Tr(P_b X) Π_a` for every input `X`. -/
theorem haarMoment_operator_expansion {n q : ℕ} (hq : 2 ≤ q) (hn : 0 < n)
    (X : Matrix (Fin 2 → Fin (q ^ n)) (Fin 2 → Fin (q ^ n)) ℂ) :
    momentOp 2 (haarProb (q ^ n)) X =
      ∑ a : Fin n → Bool, ∑ b : Fin n → Bool,
        (transitionMatrix q (momentOp 2 (haarProb (q ^ n))) a b *
          (bitstringProjector q b * X).trace) •
          ((bitstringProjector q a).trace⁻¹ • bitstringProjector q a) := by
  refine operator_expansion hq _ (haar_moment_mem_span hq hn) ?_ X
  intro a
  rw [dual_momentOp_haar]
  exact haar_moment_mem_span hq hn _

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
  exact transitionMatrix_mul_of_mem_span hq _ _
    (fun b => matching_moment_mem_span hq m depth (bitstringProjector q b))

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
    exact transitionMatrix_mul_of_mem_span hq _ _
      (fun b => brickwork_dual_mem_span hq m depth (bitstringProjector q b))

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
  exact transitionMatrix_mul_of_mem_span hq _ _
    (fun b => brickwork_dual_mem_span hq m h (bitstringProjector q b))

end SchurWeyl.Circuits
