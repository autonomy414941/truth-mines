import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Module.Equiv.Basic
import Mathlib.Tactic.Ring

/-!
# Coordinate Spaces, Polynomial Forms, and Parity Involution

Defines the characteristic-2 varieties `V_F(g_{r,k}, h_r)` of García-Lucas and Margolis
(`arXiv:2306.06957`, Problem 5.6) and Kao and Sun (`arXiv:2611.38589`) on both paired coordinates
`PairVec F r := (Fin r ⊕ Fin r) → F` and `Fin (2 * r) → F`, together with Kao and Sun's explicit
characteristic-2 linear involution `parityStepEquiv`.
-/

set_option autoImplicit false

namespace ModularIsomorphismVarieties

open scoped BigOperators CharTwo

/-- Paired coordinate space `(Fin r ⊕ Fin r) → F` representing `(x_1, y_1, ..., x_r, y_r)`. -/
abbrev PairVec (F : Type*) (r : ℕ) := (Fin r ⊕ Fin r) → F

/-- Index equivalence between `Fin (2 * r)` and `Fin r ⊕ Fin r` interleaving even and odd slots. -/
def coordIndexEquiv (r : ℕ) : Fin (2 * r) ≃ Fin r ⊕ Fin r where
  toFun idx :=
    if idx.val % 2 = 0 then Sum.inl ⟨idx.val / 2, by omega⟩
    else Sum.inr ⟨idx.val / 2, by omega⟩
  invFun
    | Sum.inl i => ⟨2 * i.val, by omega⟩
    | Sum.inr i => ⟨2 * i.val + 1, by omega⟩
  left_inv idx := by
    by_cases hEven : idx.val % 2 = 0 <;> simp only [hEven, ↓reduceIte] <;> exact Fin.ext (by dsimp; omega)
  right_inv
    | Sum.inl i => by
      have hMod : (2 * i.val) % 2 = 0 := by omega
      simp only [hMod, ↓reduceIte]
      exact congrArg Sum.inl (Fin.ext (by dsimp; omega))
    | Sum.inr i => by
      have hMod : ¬ (2 * i.val + 1) % 2 = 0 := by omega
      simp only [hMod, ↓reduceIte]
      exact congrArg Sum.inr (Fin.ext (by dsimp; omega))

/-- Canonical `F`-linear equivalence identifying `Fin (2 * r) → F` with `PairVec F r`. -/
def coordEquiv (F : Type*) [Semiring F] (r : ℕ) : (Fin (2 * r) → F) ≃ₗ[F] PairVec F r :=
  LinearEquiv.funCongrLeft F F (coordIndexEquiv r).symm

@[simp] theorem coordEquiv_apply_inl {F : Type*} [Semiring F] {r : ℕ}
    (x : Fin (2 * r) → F) (i : Fin r) :
    coordEquiv F r x (Sum.inl i) = x ⟨2 * i.val, by omega⟩ := rfl

@[simp] theorem coordEquiv_apply_inr {F : Type*} [Semiring F] {r : ℕ}
    (x : Fin (2 * r) → F) (i : Fin r) :
    coordEquiv F r x (Sum.inr i) = x ⟨2 * i.val + 1, by omega⟩ := rfl

/-! ## Polynomial forms on `PairVec F r` and `Fin (2 * r) → F` -/

/-- Hyperbolic quadratic form `f_r = ∑ i, x_i * y_i`. -/
def hyperbolicQuad {F : Type*} [Semiring F] {r : ℕ} (v : PairVec F r) : F :=
  ∑ i : Fin r, v (Sum.inl i) * v (Sum.inr i)

/-- `k`-shifted quadratic form `g_{r,k} = ∑_{i < k} (x_i^2 + y_i^2) + ∑_i x_i y_i`. -/
def shiftedQuad {F : Type*} [Semiring F] {r : ℕ} (k : ℕ) (v : PairVec F r) : F :=
  (∑ i : Fin r, if i.val < k then (v (Sum.inl i)) ^ 2 + (v (Sum.inr i)) ^ 2 else 0) +
    hyperbolicQuad v

/-- Cubic form `h_r = ∑ i, x_i * y_i * (x_i + y_i)`. -/
def cubicForm {F : Type*} [Semiring F] {r : ℕ} (v : PairVec F r) : F :=
  ∑ i : Fin r, v (Sum.inl i) * v (Sum.inr i) * (v (Sum.inl i) + v (Sum.inr i))

/-- Standard symplectic pairing `∑ i, (u_{x,i} v_{y,i} + u_{y,i} v_{x,i})`. -/
def sympForm {F : Type*} [Semiring F] {r : ℕ} (u v : PairVec F r) : F :=
  ∑ i : Fin r, (u (Sum.inl i) * v (Sum.inr i) + u (Sum.inr i) * v (Sum.inl i))

/-- Coordinatewise squaring map `u ↦ (u_j^2)_j`. -/
def coordSq {F : Type*} [Semiring F] {r : ℕ} (u : PairVec F r) : PairVec F r :=
  fun idx => (u idx) ^ 2

/-- Common zero locus `{v | q v = 0 ∧ cubicForm v = 0}` in `PairVec F r`. -/
def variety {F : Type*} [Semiring F] {r : ℕ} (q : PairVec F r → F) : Set (PairVec F r) :=
  {v | q v = 0 ∧ cubicForm v = 0}

@[simp] theorem shiftedQuad_zero {F : Type*} [Semiring F] {r : ℕ} (v : PairVec F r) :
    shiftedQuad 0 v = hyperbolicQuad v := by simp [shiftedQuad]

@[simp] theorem shiftedQuad_zero_vec {F : Type*} [Semiring F] {r : ℕ} (k : ℕ) :
    shiftedQuad k (0 : PairVec F r) = 0 := by simp [shiftedQuad, hyperbolicQuad]

theorem shiftedQuad_one_eq {F : Type*} [Semiring F] {r : ℕ} (hr : 1 ≤ r) (v : PairVec F r) :
    shiftedQuad 1 v =
      (v (Sum.inl ⟨0, hr⟩)) ^ 2 + (v (Sum.inr ⟨0, hr⟩)) ^ 2 + hyperbolicQuad v := by
  unfold shiftedQuad
  congr 1
  rw [Finset.sum_eq_single ⟨0, hr⟩]
  · simp
  · intro i _ hi
    have hNotLt : ¬ i.val < 1 := fun hlt => hi (Fin.ext (by dsimp; omega))
    simp [hNotLt]
  · exact fun hAbs => absurd (Finset.mem_univ _) hAbs

theorem map_shiftedQuad {R S : Type*} [Semiring R] [Semiring S] {r : ℕ}
    (f : R →+* S) (k : ℕ) (v : PairVec R r) :
    f (shiftedQuad k v) = shiftedQuad k (f ∘ v) := by
  unfold shiftedQuad hyperbolicQuad
  rw [map_add, map_sum, map_sum]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : i.val < k <;> simp [hi, map_add, map_pow]
  · simp [map_mul]

/-- Hyperbolic quadratic form `f_r` directly on `Fin (2 * r) → F`. -/
def evalHyperbolic {F : Type*} [Semiring F] {r : ℕ} (x : Fin (2 * r) → F) : F :=
  ∑ i : Fin r, x ⟨2 * i.val, by omega⟩ * x ⟨2 * i.val + 1, by omega⟩

/-- `k`-shifted quadratic form `g_{r,k}` directly on `Fin (2 * r) → F`. -/
def evalShifted {F : Type*} [Semiring F] {r : ℕ} (k : ℕ) (x : Fin (2 * r) → F) : F :=
  (∑ i : Fin r,
    if i.val < k then (x ⟨2 * i.val, by omega⟩) ^ 2 + (x ⟨2 * i.val + 1, by omega⟩) ^ 2 else 0) +
    evalHyperbolic x

/-- Elliptic quadratic form `g_r = g_{r,1}` directly on `Fin (2 * r) → F`. -/
def evalElliptic {F : Type*} [Semiring F] {r : ℕ} (x : Fin (2 * r) → F) : F :=
  evalShifted 1 x

/-- Cubic form `h_r` directly on `Fin (2 * r) → F`. -/
def evalCubic {F : Type*} [Semiring F] {r : ℕ} (x : Fin (2 * r) → F) : F :=
  ∑ i : Fin r,
    x ⟨2 * i.val, by omega⟩ * x ⟨2 * i.val + 1, by omega⟩ *
      (x ⟨2 * i.val, by omega⟩ + x ⟨2 * i.val + 1, by omega⟩)

/-- Common zero locus `{x | q x = 0 ∧ evalCubic x = 0}` in `Fin (2 * r) → F`. -/
def commonZeros {F : Type*} [Semiring F] {r : ℕ}
    (q : (Fin (2 * r) → F) → F) : Set (Fin (2 * r) → F) :=
  {x | q x = 0 ∧ evalCubic x = 0}

@[simp] theorem evalShifted_zero {F : Type*} [Semiring F] {r : ℕ} (x : Fin (2 * r) → F) :
    evalShifted 0 x = evalHyperbolic x := by simp [evalShifted]

theorem evalElliptic_eq {F : Type*} [Semiring F] {r : ℕ} (hr : 1 ≤ r) (x : Fin (2 * r) → F) :
    evalElliptic x = (x ⟨0, by omega⟩) ^ 2 + (x ⟨1, by omega⟩) ^ 2 + evalHyperbolic x := by
  simpa [evalElliptic, evalShifted, evalHyperbolic, shiftedQuad, hyperbolicQuad] using
    shiftedQuad_one_eq hr (coordEquiv F r x)

theorem commonZeros_evalHyperbolic_eq {F : Type*} [Semiring F] {r : ℕ} :
    commonZeros (evalHyperbolic (F := F) (r := r)) = commonZeros (evalShifted 0) := by
  ext x; simp [commonZeros]

theorem commonZeros_evalElliptic_eq {F : Type*} [Semiring F] {r : ℕ} :
    commonZeros (evalElliptic (F := F) (r := r)) = commonZeros (evalShifted 1) := rfl

@[simp] theorem shiftedQuad_coordEquiv {F : Type*} [Semiring F] {r : ℕ} (k : ℕ)
    (x : Fin (2 * r) → F) : shiftedQuad k (coordEquiv F r x) = evalShifted k x := rfl

@[simp] theorem cubicForm_coordEquiv {F : Type*} [Semiring F] {r : ℕ}
    (x : Fin (2 * r) → F) : cubicForm (coordEquiv F r x) = evalCubic x := rfl

theorem coordEquiv_image_commonZeros_evalShifted {F : Type*} [Semiring F] {r : ℕ} (k : ℕ) :
    (coordEquiv F r) '' commonZeros (evalShifted k) = variety (shiftedQuad k) := by
  ext v
  constructor
  · rintro ⟨x, hx, rfl⟩; exact hx
  · intro hv
    refine ⟨(coordEquiv F r).symm v, ?_, (coordEquiv F r).apply_symm_apply v⟩
    exact ⟨by rw [← shiftedQuad_coordEquiv, (coordEquiv F r).apply_symm_apply]; exact hv.1,
      by rw [← cubicForm_coordEquiv, (coordEquiv F r).apply_symm_apply]; exact hv.2⟩

theorem coordEquiv_image_commonZeros_evalElliptic {F : Type*} [Semiring F] {r : ℕ} :
    (coordEquiv F r) '' commonZeros (evalElliptic (F := F) (r := r)) = variety (shiftedQuad 1) :=
  coordEquiv_image_commonZeros_evalShifted 1

/-! ## Kao and Sun's characteristic-2 parity involution -/

private def blockOf {r : ℕ} : Fin r ⊕ Fin r → Fin r := Sum.elim id id

/-- Sum of the four coordinates in blocks `k` and `k + 1`. -/
def parityPairSum {F : Type*} [Semiring F] {r k : ℕ} (hk : k + 2 ≤ r) (v : PairVec F r) : F :=
  v (Sum.inl ⟨k, by omega⟩) + v (Sum.inr ⟨k, by omega⟩) +
    v (Sum.inl ⟨k + 1, by omega⟩) + v (Sum.inr ⟨k + 1, by omega⟩)

/-- Underlying function of Kao and Sun's linear involution shifting blocks `k` and `k + 1`. -/
def parityStepFun {F : Type*} [Semiring F] {r k : ℕ} (hk : k + 2 ≤ r)
    (v : PairVec F r) (idx : Fin r ⊕ Fin r) : F :=
  if (blockOf idx).val = k ∨ (blockOf idx).val = k + 1 then
    v idx + parityPairSum hk v
  else v idx

theorem parityPairSum_parityStepFun {F : Type*} [CommRing F] [CharP F 2] {r k : ℕ}
    (hk : k + 2 ≤ r) (v : PairVec F r) :
    parityPairSum hk (parityStepFun hk v) = parityPairSum hk v := by
  have hTwo : (2 : F) = 0 := CharTwo.two_eq_zero
  unfold parityPairSum parityStepFun blockOf
  simp only [Sum.elim_inl, Sum.elim_inr, id_eq, true_or, or_true, ↓reduceIte]
  set z :=
    v (Sum.inl ⟨k, by omega⟩) + v (Sum.inr ⟨k, by omega⟩) +
      v (Sum.inl ⟨k + 1, by omega⟩) + v (Sum.inr ⟨k + 1, by omega⟩)
  calc
    v (Sum.inl ⟨k, by omega⟩) + z + (v (Sum.inr ⟨k, by omega⟩) + z) +
        (v (Sum.inl ⟨k + 1, by omega⟩) + z) + (v (Sum.inr ⟨k + 1, by omega⟩) + z)
        = z + 2 * (2 * z) := by ring
    _ = z := by rw [hTwo]; ring

theorem parityStepFun_involutive {F : Type*} [CommRing F] [CharP F 2] {r k : ℕ}
    (hk : k + 2 ≤ r) : Function.Involutive (parityStepFun (F := F) hk) := by
  intro v
  have hSum := parityPairSum_parityStepFun hk v
  funext idx
  by_cases hi : (blockOf idx).val = k ∨ (blockOf idx).val = k + 1 <;>
    simp only [parityStepFun, hi, ↓reduceIte, hSum, CharTwo.add_cancel_right]

/-- Kao and Sun's explicit `F`-linear involution exchanging `shiftedQuad k` and
`shiftedQuad (k + 2)` while preserving `cubicForm`. -/
def parityStepEquiv {F : Type*} [CommRing F] [CharP F 2] {r k : ℕ}
    (hk : k + 2 ≤ r) : PairVec F r ≃ₗ[F] PairVec F r where
  toFun := parityStepFun hk
  map_add' u v := by
    have hSum : parityPairSum hk (u + v) = parityPairSum hk u + parityPairSum hk v := by
      simp only [parityPairSum, Pi.add_apply]; ring
    funext idx
    by_cases hi : (blockOf idx).val = k ∨ (blockOf idx).val = k + 1
    · simp only [parityStepFun, hi, ↓reduceIte, Pi.add_apply, hSum]; ring
    · simp only [parityStepFun, hi, ↓reduceIte, Pi.add_apply]
  map_smul' c v := by
    have hSum : parityPairSum hk (c • v) = c * parityPairSum hk v := by
      simp only [parityPairSum, Pi.smul_apply, smul_eq_mul]; ring
    funext idx
    by_cases hi : (blockOf idx).val = k ∨ (blockOf idx).val = k + 1
    · simp only [parityStepFun, hi, ↓reduceIte, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, hSum]
      ring
    · simp only [parityStepFun, hi, ↓reduceIte, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
  invFun := parityStepFun hk
  left_inv := parityStepFun_involutive hk
  right_inv := parityStepFun_involutive hk

@[simp] theorem parityStepEquiv_apply {F : Type*} [CommRing F] [CharP F 2] {r k : ℕ}
    (hk : k + 2 ≤ r) (v : PairVec F r) : parityStepEquiv hk v = parityStepFun hk v := rfl

theorem parityStepEquiv_involutive {F : Type*} [CommRing F] [CharP F 2] {r k : ℕ}
    (hk : k + 2 ≤ r) (v : PairVec F r) : parityStepEquiv hk (parityStepEquiv hk v) = v :=
  parityStepFun_involutive hk v

private theorem charTwo_add_sq {F : Type*} [CommRing F] [CharP F 2] (x y : F) :
    (x + y) ^ 2 = x ^ 2 + y ^ 2 := by
  have hTwo : (2 : F) = 0 := CharTwo.two_eq_zero
  calc (x + y) ^ 2 = x ^ 2 + y ^ 2 + 2 * (x * y) := by ring
    _ = x ^ 2 + y ^ 2 := by rw [hTwo]; ring

private theorem charTwo_quad_pair_identity {F : Type*} [CommRing F] [CharP F 2] (a b c d : F) :
    (a + (a + b + c + d)) * (b + (a + b + c + d)) +
        (c + (a + b + c + d)) * (d + (a + b + c + d)) =
      (a ^ 2 + b ^ 2) + (c ^ 2 + d ^ 2) + (a * b + c * d) := by
  have hTwo : (2 : F) = 0 := CharTwo.two_eq_zero
  set z := a + b + c + d
  have hSq : z ^ 2 = (a ^ 2 + b ^ 2) + (c ^ 2 + d ^ 2) := by
    rw [show z = (a + b) + (c + d) by ring, charTwo_add_sq, charTwo_add_sq, charTwo_add_sq]
  calc (a + z) * (b + z) + (c + z) * (d + z)
      = (a * b + c * d) + (a + b + c + d) * z + 2 * z ^ 2 := by ring
    _ = (a * b + c * d) + z ^ 2 := by rw [hTwo]; ring
    _ = (a ^ 2 + b ^ 2) + (c ^ 2 + d ^ 2) + (a * b + c * d) := by rw [hSq]; ring

private theorem charTwo_cubic_pair_identity {F : Type*} [CommRing F] [CharP F 2] (a b c d : F) :
    (a + (a + b + c + d)) * (b + (a + b + c + d)) *
        ((a + (a + b + c + d)) + (b + (a + b + c + d))) +
      (c + (a + b + c + d)) * (d + (a + b + c + d)) *
        ((c + (a + b + c + d)) + (d + (a + b + c + d))) =
      a * b * (a + b) + c * d * (c + d) := by
  have hTwo : (2 : F) = 0 := CharTwo.two_eq_zero
  set z := a + b + c + d
  have hL : (a + z) + (b + z) = a + b := by
    calc (a + z) + (b + z) = a + b + 2 * z := by ring
      _ = a + b := by rw [hTwo]; ring
  have hR : (c + z) + (d + z) = c + d := by
    calc (c + z) + (d + z) = c + d + 2 * z := by ring
      _ = c + d := by rw [hTwo]; ring
  have hSq : (a + b) ^ 2 + (c + d) ^ 2 = z ^ 2 := by
    rw [show z = (a + b) + (c + d) by ring, charTwo_add_sq (a + b) (c + d)]
  rw [hL, hR]
  calc (a + z) * (b + z) * (a + b) + (c + z) * (d + z) * (c + d)
      = a * b * (a + b) + c * d * (c + d) +
          ((a + b) ^ 2 + (c + d) ^ 2) * z + (a + b + c + d) * z ^ 2 := by ring
    _ = a * b * (a + b) + c * d * (c + d) + 2 * z ^ 3 := by rw [hSq]; ring
    _ = a * b * (a + b) + c * d * (c + d) := by rw [hTwo]; ring

private theorem sum_split_two_indices {M : Type*} [AddCommMonoid M] {r : ℕ}
    (iLow iHigh : Fin r) (hne : iLow ≠ iHigh) (f : Fin r → M) :
    ∑ i : Fin r, f i = f iLow + f iHigh + ∑ i ∈ (Finset.univ.erase iLow).erase iHigh, f i := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ iLow),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ iHigh⟩), add_assoc]

private theorem parityStepEquiv_off_block {F : Type*} [CommRing F] [CharP F 2] {r k : ℕ}
    (hk : k + 2 ≤ r) (v : PairVec F r) {i : Fin r}
    (hi : i ∈ (Finset.univ.erase (⟨k, by omega⟩ : Fin r)).erase ⟨k + 1, by omega⟩) :
    parityStepEquiv hk v (Sum.inl i) = v (Sum.inl i) ∧
      parityStepEquiv hk v (Sum.inr i) = v (Sum.inr i) ∧ (i.val < k ↔ i.val < k + 2) := by
  have hiHigh : i.val ≠ k + 1 := fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h)
  have hiLow : i.val ≠ k := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1 (Fin.ext h)
  have hNot : ¬ (i.val = k ∨ i.val = k + 1) := by omega
  refine ⟨by simp [parityStepFun, blockOf, hNot], by simp [parityStepFun, blockOf, hNot], by omega⟩

theorem shiftedQuad_parityStepEquiv {F : Type*} [CommRing F] [CharP F 2] {r k : ℕ}
    (hk : k + 2 ≤ r) (v : PairVec F r) :
    shiftedQuad k (parityStepEquiv hk v) = shiftedQuad (k + 2) v := by
  let iLow : Fin r := ⟨k, by omega⟩
  let iHigh : Fin r := ⟨k + 1, by omega⟩
  have hne : iLow ≠ iHigh := fun hEq => by have := congrArg Fin.val hEq; dsimp [iLow, iHigh] at this; omega
  unfold shiftedQuad hyperbolicQuad
  rw [sum_split_two_indices iLow iHigh hne, sum_split_two_indices iLow iHigh hne,
    sum_split_two_indices iLow iHigh hne, sum_split_two_indices iLow iHigh hne]
  have hRestSq :
      ∑ i ∈ (Finset.univ.erase iLow).erase iHigh,
          (if i.val < k then
            (parityStepEquiv hk v (Sum.inl i)) ^ 2 + (parityStepEquiv hk v (Sum.inr i)) ^ 2
          else 0) =
        ∑ i ∈ (Finset.univ.erase iLow).erase iHigh,
          (if i.val < k + 2 then (v (Sum.inl i)) ^ 2 + (v (Sum.inr i)) ^ 2 else 0) :=
    Finset.sum_congr rfl fun i hi => by
      obtain ⟨hL, hR, hLt⟩ := parityStepEquiv_off_block hk v hi
      simp only [hL, hR, hLt]
  have hRestHyp :
      ∑ i ∈ (Finset.univ.erase iLow).erase iHigh,
          parityStepEquiv hk v (Sum.inl i) * parityStepEquiv hk v (Sum.inr i) =
        ∑ i ∈ (Finset.univ.erase iLow).erase iHigh, v (Sum.inl i) * v (Sum.inr i) :=
    Finset.sum_congr rfl fun i hi => by
      obtain ⟨hL, hR, _⟩ := parityStepEquiv_off_block hk v hi
      rw [hL, hR]
  rw [hRestSq, hRestHyp]
  have hPair :
      parityStepEquiv hk v (Sum.inl iLow) * parityStepEquiv hk v (Sum.inr iLow) +
        parityStepEquiv hk v (Sum.inl iHigh) * parityStepEquiv hk v (Sum.inr iHigh) =
      ((v (Sum.inl iLow)) ^ 2 + (v (Sum.inr iLow)) ^ 2) +
        ((v (Sum.inl iHigh)) ^ 2 + (v (Sum.inr iHigh)) ^ 2) +
        (v (Sum.inl iLow) * v (Sum.inr iLow) + v (Sum.inl iHigh) * v (Sum.inr iHigh)) := by
    simpa only [parityStepEquiv_apply, parityStepFun, parityPairSum, blockOf,
      Sum.elim_inl, Sum.elim_inr, id_eq, iLow, iHigh, true_or, or_true, ↓reduceIte] using
      charTwo_quad_pair_identity (v (Sum.inl iLow)) (v (Sum.inr iLow))
        (v (Sum.inl iHigh)) (v (Sum.inr iHigh))
  have hNotLow : ¬ iLow.val < k := by dsimp [iLow]; omega
  have hNotHigh : ¬ iHigh.val < k := by dsimp [iHigh]; omega
  have hLowLt : iLow.val < k + 2 := by dsimp [iLow]; omega
  have hHighLt : iHigh.val < k + 2 := by dsimp [iHigh]; omega
  simp only [hNotLow, hNotHigh, hLowLt, hHighLt, ↓reduceIte, zero_add]
  rw [hPair]; ring

theorem cubicForm_parityStepEquiv {F : Type*} [CommRing F] [CharP F 2] {r k : ℕ}
    (hk : k + 2 ≤ r) (v : PairVec F r) :
    cubicForm (parityStepEquiv hk v) = cubicForm v := by
  let iLow : Fin r := ⟨k, by omega⟩
  let iHigh : Fin r := ⟨k + 1, by omega⟩
  have hne : iLow ≠ iHigh := fun hEq => by have := congrArg Fin.val hEq; dsimp [iLow, iHigh] at this; omega
  unfold cubicForm
  rw [sum_split_two_indices iLow iHigh hne, sum_split_two_indices iLow iHigh hne]
  have hRest :
      ∑ i ∈ (Finset.univ.erase iLow).erase iHigh,
          parityStepEquiv hk v (Sum.inl i) * parityStepEquiv hk v (Sum.inr i) *
            (parityStepEquiv hk v (Sum.inl i) + parityStepEquiv hk v (Sum.inr i)) =
        ∑ i ∈ (Finset.univ.erase iLow).erase iHigh,
          v (Sum.inl i) * v (Sum.inr i) * (v (Sum.inl i) + v (Sum.inr i)) :=
    Finset.sum_congr rfl fun i hi => by
      obtain ⟨hL, hR, _⟩ := parityStepEquiv_off_block hk v hi
      rw [hL, hR]
  rw [hRest]
  congr 1
  simpa only [parityStepEquiv_apply, parityStepFun, parityPairSum, blockOf,
    Sum.elim_inl, Sum.elim_inr, id_eq, iLow, iHigh, true_or, or_true, ↓reduceIte] using
    charTwo_cubic_pair_identity (v (Sum.inl iLow)) (v (Sum.inr iLow))
      (v (Sum.inl iHigh)) (v (Sum.inr iHigh))

theorem parityStepEquiv_image_variety {F : Type*} [CommRing F] [CharP F 2] {r k : ℕ}
    (hk : k + 2 ≤ r) :
    (parityStepEquiv (F := F) hk) '' variety (shiftedQuad k) = variety (shiftedQuad (k + 2)) := by
  ext v
  constructor
  · rintro ⟨w, hw, rfl⟩
    refine ⟨?_, by rw [cubicForm_parityStepEquiv, hw.2]⟩
    rw [← shiftedQuad_parityStepEquiv hk, parityStepEquiv_involutive, hw.1]
  · intro hv
    exact ⟨parityStepEquiv hk v,
      ⟨by rw [shiftedQuad_parityStepEquiv, hv.1], by rw [cubicForm_parityStepEquiv, hv.2]⟩,
      parityStepEquiv_involutive hk v⟩

private theorem exists_linearEquiv_add_two_mul {F : Type*} [CommRing F] [CharP F 2] {r : ℕ} :
    ∀ (k steps : ℕ), k + 2 * steps ≤ r →
      ∃ φ : PairVec F r ≃ₗ[F] PairVec F r,
        φ '' variety (shiftedQuad k) = variety (shiftedQuad (k + 2 * steps))
  | k, 0, _ => ⟨LinearEquiv.refl F _, by ext v; simp⟩
  | k, steps + 1, hBound => by
    obtain ⟨φPrev, hPrev⟩ := exists_linearEquiv_add_two_mul (F := F) (r := r) k steps (by omega)
    have hStep : (k + 2 * steps) + 2 ≤ r := by omega
    refine ⟨φPrev.trans (parityStepEquiv hStep), ?_⟩
    rw [show (φPrev.trans (parityStepEquiv hStep) : PairVec F r → PairVec F r) =
      (parityStepEquiv hStep) ∘ φPrev from rfl, Set.image_comp, hPrev,
      parityStepEquiv_image_variety hStep, show k + 2 * steps + 2 = k + 2 * (steps + 1) by omega]

/-- Two shifted varieties `variety (shiftedQuad kLeft)` and `variety (shiftedQuad kRight)` are
linearly equivalent over any characteristic-2 commutative ring whenever `kLeft % 2 = kRight % 2`. -/
theorem exists_linearEquiv_of_parity_eq {F : Type*} [CommRing F] [CharP F 2] {r kLeft kRight : ℕ}
    (hLeft : kLeft ≤ r) (hRight : kRight ≤ r) (hPar : kLeft % 2 = kRight % 2) :
    ∃ φ : PairVec F r ≃ₗ[F] PairVec F r,
      φ '' variety (shiftedQuad kLeft) = variety (shiftedQuad kRight) := by
  by_cases hLe : kLeft ≤ kRight
  · obtain ⟨φ, hφ⟩ :=
      exists_linearEquiv_add_two_mul (F := F) (r := r) kLeft ((kRight - kLeft) / 2) (by omega)
    exact ⟨φ, (show kLeft + 2 * ((kRight - kLeft) / 2) = kRight by omega) ▸ hφ⟩
  · obtain ⟨φ, hφ⟩ :=
      exists_linearEquiv_add_two_mul (F := F) (r := r) kRight ((kLeft - kRight) / 2) (by omega)
    refine ⟨φ.symm, ?_⟩
    rw [show kLeft = kRight + 2 * ((kLeft - kRight) / 2) by omega, ← hφ, Set.image_image]
    simp

end ModularIsomorphismVarieties
