module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.LinearAlgebra.Matrix.Rank

/-! Weighted orthogonal projection in matrix coordinates.

The metric on the vertex space is fixed. Compressing its inverse to a larger
column span can only increase the trace tested against a positive block. -/

@[expose] public noncomputable section

open scoped Classical
open Finset Matrix
namespace TruthMines.Results.PairedTrees

open scoped ComplexOrder

variable {A K J : Type} [Fintype A] [Fintype K] [Fintype J]

/-- Invert the restriction of the form to the column span of `Q`. -/
def restrictedInv (H : Matrix A A ℂ) (Q : Matrix A K ℂ) : Matrix A A ℂ :=
  Q * (Qᴴ * H * Q)⁻¹ * Qᴴ

theorem restrictedInv_psd {H : Matrix A A ℂ} (h : H.PosDef) (Q : Matrix A K ℂ) :
    (restrictedInv H Q).PosSemidef :=
  (h.posSemidef.conjTranspose_mul_mul_same Q).inv.mul_mul_conjTranspose_same Q

theorem restrictedInv_fix {H : Matrix A A ℂ} (h : H.PosDef) {Q : Matrix A K ℂ}
    (hq : Function.Injective Q.mulVec) : restrictedInv H Q * H * Q = Q := by
  have hp := h.conjTranspose_mul_mul_same hq
  have hi := nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp hp.isUnit)
  unfold restrictedInv
  simp only [Matrix.mul_assoc] at hi ⊢
  rw [hi, Matrix.mul_one]

theorem restrictedInv_trace {H : Matrix A A ℂ} (h : H.PosDef) {Q : Matrix A K ℂ}
    (hq : Function.Injective Q.mulVec) :
    (restrictedInv H Q * H).trace = (Fintype.card K : ℂ) := by
  have hp := h.conjTranspose_mul_mul_same hq
  have hi := nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp hp.isUnit)
  unfold restrictedInv
  simp only [Matrix.mul_assoc] at hi ⊢
  rw [trace_mul_comm, Matrix.mul_assoc, Matrix.mul_assoc, hi, trace_one]

open scoped MatrixOrder in
theorem trace_product_nonneg {X Y : Matrix A A ℂ} (hx : X.PosSemidef)
    (hy : Y.PosSemidef) : 0 ≤ (X * Y).trace := by
  have hs := (CFC.sqrt_nonneg X).posSemidef.isHermitian
  have ht := (hy.mul_mul_conjTranspose_same (CFC.sqrt X)).trace_nonneg
  rwa [hs.eq, trace_mul_cycle, ← sq, CFC.sq_sqrt X hx.nonneg] at ht

theorem restrictedInv_sub {H : Matrix A A ℂ} (h : H.PosDef)
    {Q : Matrix A K ℂ} (hq : Function.Injective Q.mulVec)
    {X : Matrix A J ℂ} (hx : Function.Injective X.mulVec)
    (hspan : ∃ C, Q * C = X) :
    (restrictedInv H Q - restrictedInv H X).PosSemidef := by
  let Z := restrictedInv H Q
  let Y := restrictedInv H X
  have hz : Zᴴ = Z := (restrictedInv_psd h Q).isHermitian.eq
  have hy : Yᴴ = Y := (restrictedInv_psd h X).isHermitian.eq
  have hzz : Z * H * Z = Z := by
    change Z * H * (Q * _ * Qᴴ) = _
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, restrictedInv_fix h hq]
    rfl
  have hyy : Y * H * Y = Y := by
    change Y * H * (X * _ * Xᴴ) = _
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, restrictedInv_fix h hx]
    rfl
  have hzy : Z * H * Y = Y := by
    have hzx : Z * H * X = X := by
      obtain ⟨C, rfl⟩ := hspan
      rw [← Matrix.mul_assoc, restrictedInv_fix h hq]
    change Z * H * (X * _ * Xᴴ) = _
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hzx]
    rfl
  have hyz : Y * H * Z = Y := by
    have ht := congrArg Matrix.conjTranspose hzy
    rwa [conjTranspose_mul, conjTranspose_mul, h.isHermitian.eq, hz, hy,
      ← Matrix.mul_assoc] at ht
  have hp := h.posSemidef.mul_mul_conjTranspose_same (Z - Y)
  rwa [conjTranspose_sub, hz, hy, Matrix.sub_mul, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.sub_mul, hzz, hyz, hzy, hyy, sub_self, sub_zero] at hp

theorem restrictedInv_trace_pos {H : Matrix A A ℂ} (h : H.PosDef)
    {Q : Matrix A K ℂ} (hq : Function.Injective Q.mulVec) [Nonempty K] :
    0 < (restrictedInv H Q).trace := by
  have hz := restrictedInv_psd h Q
  apply lt_of_le_of_ne hz.trace_nonneg
  intro he
  have heq := hz.trace_eq_zero_iff.mp he.symm
  have ht := restrictedInv_trace h hq
  rw [heq, Matrix.zero_mul, trace_zero] at ht
  exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero ht.symm

variable {P : Type} [Fintype P]

theorem injective_composite {U : Matrix A P ℂ} (hu : Uᴴ * U = 1)
    {R : Matrix P J ℂ} (hr : Function.Injective R.mulVec) :
    Function.Injective (U * R).mulVec := by
  intro u v huv
  have he := congrArg Uᴴ.mulVec huv
  change Uᴴ *ᵥ (U * R) *ᵥ u = Uᴴ *ᵥ (U * R) *ᵥ v at he
  rw [mulVec_mulVec, mulVec_mulVec, ← Matrix.mul_assoc, hu, Matrix.one_mul] at he
  exact hr he

/-- Only the tested subspace is compressed. The positive block `F` itself
need not preserve that subspace. -/
theorem block_bound {H : Matrix A A ℂ} (h : H.PosDef)
    {Q : Matrix A K ℂ} (hq : Function.Injective Q.mulVec)
    {U : Matrix A P ℂ} (hu : Uᴴ * U = 1) {F : Matrix P P ℂ} (hf : F.PosSemidef)
    {R : Matrix P J ℂ} (hr : Function.Injective R.mulVec)
    (hspan : ∃ C, Q * C = U * R) :
    ((Rᴴ * (Uᴴ * H * U) * R)⁻¹ * (Rᴴ * F * R)).trace ≤
      (restrictedInv H Q * (U * F * Uᴴ)).trace := by
  have hn := trace_product_nonneg
    (restrictedInv_sub h hq (injective_composite hu hr) hspan)
    (hf.mul_mul_conjTranspose_same U)
  rw [Matrix.sub_mul, trace_sub, sub_nonneg] at hn
  refine le_of_eq_of_le ?_ hn
  unfold restrictedInv
  simp only [← Matrix.mul_assoc]
  rw [trace_mul_comm _ Uᴴ, trace_mul_comm _ R]
  simp only [conjTranspose_mul, ← Matrix.mul_assoc, hu, Matrix.one_mul]
  simp only [Matrix.mul_assoc, hu, Matrix.one_mul]

/-- The two orientations together contribute at least the dimension of
the active port subspace, even for singular block weightings. -/
theorem pair_bound {H : Matrix A A ℂ} (h : H.PosDef)
    {Q : Matrix A K ℂ} (hq : Function.Injective Q.mulVec)
    {U V : Matrix A P ℂ} (hu : Uᴴ * U = 1) (hv : Vᴴ * V = 1)
    {F G : Matrix P P ℂ} (hf : F.PosSemidef) (hg : G.PosSemidef)
    (h₁ : Uᴴ * H * U = F + G) (h₂ : Vᴴ * H * V = G + F)
    {R : Matrix P J ℂ} (hr : Function.Injective R.mulVec)
    (hs : ∃ C, Q * C = U * R) (ht : ∃ C, Q * C = V * R) :
    (Fintype.card J : ℂ) ≤ (restrictedInv H Q * (U * F * Uᴴ)).trace +
      (restrictedInv H Q * (V * G * Vᴴ)).trace := by
  have hp := h.conjTranspose_mul_mul_same (injective_composite hu hr)
  have he : (U * R)ᴴ * H * (U * R) = Rᴴ * (F + G) * R := by
    rw [← h₁, conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  rw [he] at hp
  have hi := nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp hp.isUnit)
  have hd := add_le_add (block_bound h hq hu hf hr hs) (block_bound h hq hv hg hr ht)
  rw [h₁, h₂, add_comm G F, ← trace_add, ← Matrix.mul_add, ← Matrix.add_mul,
    ← Matrix.mul_add, hi, trace_one] at hd
  exact hd

end TruthMines.Results.PairedTrees
