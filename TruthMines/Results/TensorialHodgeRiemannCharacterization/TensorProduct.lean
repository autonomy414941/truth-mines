module

public import TruthMines.Results.TensorialHodgeRiemannCharacterization.Constructions
public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.RingTheory.TensorProduct.Finite

/-!
# Concrete Graded Tensor Product of Graded Poincaré Duality Algebras

Constructs the concrete graded Poincaré duality algebra `tensorGPDA A B` on
`A.Carrier ⊗[ℝ] B.Carrier` of formal dimension `m + n` and proves `isTensorProductGPDA_tensorGPDA`.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.TensorialHodgeRiemannCharacterization

open scoped BigOperators DirectSum TensorProduct

section GlobalPoincare

theorem poincare_global {n : ℕ} (A : GradedPoincareDualityAlgebra n)
    (x : A.Carrier) (hx : ∀ y : A.Carrier, A.deg (x * y) = 0) :
    x = 0 := by
  classical
  let d : ⨁ k : ℕ, A.piece k := DirectSum.decompose A.piece x
  have hsum : x = ∑ i ∈ d.support, ((d i : A.piece i) : A.Carrier) := by
    conv_lhs => rw [← DirectSum.Decomposition.left_inv (ℳ := A.piece) x]
    change DirectSum.coeAddMonoidHom A.piece d = _
    have hd : d = ∑ i ∈ d.support, DirectSum.lof ℝ ℕ (fun a => ↥(A.piece a)) i (d i) := by
      ext i
      by_cases hi : i ∈ d.support
      · simp [DirectSum.lof_eq_of, DirectSum.of_apply, hi]
      · simp [DirectSum.lof_eq_of, DirectSum.of_apply, hi,
          DFinsupp.notMem_support_iff.mp hi]
    conv_lhs => rw [hd]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [DirectSum.lof_eq_of]
  have hdi0 : ∀ k : ℕ, ((d k : A.piece k) : A.Carrier) = 0 := by
    intro k
    by_cases hkn : k ≤ n
    · refine A.poincare_duality.1 k hkn ((d k : A.piece k) : A.Carrier) (d k).2 fun y hy => ?_
      have hxy := hx y
      rw [hsum, Finset.sum_mul, map_sum] at hxy
      by_cases hk : k ∈ d.support
      · have hterm : ∀ i ∈ d.support,
            A.deg (((d i : A.piece i) : A.Carrier) * y) =
              if i = k then A.deg (((d k : A.piece k) : A.Carrier) * y) else 0 := by
          intro i _
          by_cases hik : i = k
          · subst hik
            simp only [↓reduceIte]
          · simp only [hik, ↓reduceIte]
            have hmem : ((d i : A.piece i) : A.Carrier) * y ∈ A.piece (i + (n - k)) :=
              SetLike.mul_mem_graded (d i).2 hy
            have hne : i + (n - k) ≠ n := by omega
            exact A.deg_vanish (i + (n - k)) hne _ hmem
        rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' d.support k] at hxy
        simpa [hk] using hxy
      · have hdk : d k = 0 := DFinsupp.notMem_support_iff.mp hk
        rw [hdk, ZeroMemClass.coe_zero, zero_mul, map_zero]
    · have hgt : n < k := by omega
      let y0 : A.Carrier := ((d k : A.piece k) : A.Carrier)
      have hmem : y0 ∈ A.piece k := (d k).2
      rw [A.vanish_gt k hgt] at hmem
      exact hmem
  rw [hsum]
  exact Finset.sum_eq_zero fun i _ => hdi0 i

end GlobalPoincare

section TensorGPDA

variable {m n : ℕ} (A : GradedPoincareDualityAlgebra m) (B : GradedPoincareDualityAlgebra n)

/-- Generating set of homogeneous pure tensors of total degree `k` in `A.Carrier ⊗[ℝ] B.Carrier`. -/
def tensorGenSet (k : ℕ) : Set (A.Carrier ⊗[ℝ] B.Carrier) :=
  {z : A.Carrier ⊗[ℝ] B.Carrier |
    ∃ (i j : ℕ) (x : A.Carrier) (y : B.Carrier),
      i + j = k ∧ x ∈ A.piece i ∧ y ∈ B.piece j ∧ x ⊗ₜ[ℝ] y = z}

/-- Homogeneous degree-`k` submodule of `A.Carrier ⊗[ℝ] B.Carrier`. -/
def tensorPiece (k : ℕ) : Submodule ℝ (A.Carrier ⊗[ℝ] B.Carrier) :=
  Submodule.span ℝ (tensorGenSet A B k)

theorem tmul_mem_tensorPiece {i j : ℕ} {x : A.Carrier} {y : B.Carrier}
    (hx : x ∈ A.piece i) (hy : y ∈ B.piece j) :
    x ⊗ₜ[ℝ] y ∈ tensorPiece A B (i + j) :=
  Submodule.subset_span ⟨i, j, x, y, rfl, hx, hy, rfl⟩

/-- Bilinear map `A.piece i →ₗ[ℝ] B.piece j →ₗ[ℝ] ⨁ k, tensorPiece A B k` sending `(u, v)` to
`u ⊗ₜ v` in degree `i + j`. -/
noncomputable def tensorLofBilin (i j : ℕ) :
    A.piece i →ₗ[ℝ] B.piece j →ₗ[ℝ] ⨁ k : ℕ, tensorPiece A B k :=
  LinearMap.mk₂ ℝ
    (fun u v =>
      DirectSum.lof ℝ ℕ (fun k => ↥(tensorPiece A B k)) (i + j)
        ⟨(u : A.Carrier) ⊗ₜ[ℝ] (v : B.Carrier), tmul_mem_tensorPiece A B u.2 v.2⟩)
    (fun u₁ u₂ v => by
      rw [← map_add]
      congr 1
      exact Subtype.ext (TensorProduct.add_tmul u₁.1 u₂.1 v.1))
    (fun c u v => by
      rw [← map_smul]
      apply congrArg (DirectSum.lof ℝ ℕ (fun k => ↥(tensorPiece A B k)) (i + j))
      apply Subtype.ext
      change (c • u.1) ⊗ₜ[ℝ] v.1 = c • (u.1 ⊗ₜ[ℝ] v.1)
      exact TensorProduct.smul_tmul' c u.1 v.1)
    (fun u v₁ v₂ => by
      rw [← map_add]
      apply congrArg (DirectSum.lof ℝ ℕ (fun k => ↥(tensorPiece A B k)) (i + j))
      exact Subtype.ext (TensorProduct.tmul_add u.1 v₁.1 v₂.1))
    (fun c u v => by
      rw [← map_smul]
      apply congrArg (DirectSum.lof ℝ ℕ (fun k => ↥(tensorPiece A B k)) (i + j))
      apply Subtype.ext
      change u.1 ⊗ₜ[ℝ] (c • v.1) = c • (u.1 ⊗ₜ[ℝ] v.1)
      exact TensorProduct.tmul_smul c u.1 v.1)

/-- Bilinear map `(⨁ i, A.piece i) →ₗ[ℝ] (⨁ j, B.piece j) →ₗ[ℝ] ⨁ k, tensorPiece A B k`. -/
noncomputable def tensorDecompBilinDS :
    (⨁ i : ℕ, A.piece i) →ₗ[ℝ] (⨁ j : ℕ, B.piece j) →ₗ[ℝ] ⨁ k : ℕ, tensorPiece A B k :=
  DirectSum.toModule ℝ ℕ _ fun i =>
    LinearMap.flip
      (DirectSum.toModule ℝ ℕ _ fun j =>
        (tensorLofBilin A B i j).flip)

@[simp]
theorem tensorDecompBilinDS_lof (i j : ℕ) (u : A.piece i) (v : B.piece j) :
    tensorDecompBilinDS A B
      (DirectSum.lof ℝ ℕ (fun a => ↥(A.piece a)) i u)
      (DirectSum.lof ℝ ℕ (fun b => ↥(B.piece b)) j v) =
    tensorLofBilin A B i j u v := by
  unfold tensorDecompBilinDS
  rw [DirectSum.toModule_lof, LinearMap.flip_apply, DirectSum.toModule_lof, LinearMap.flip_apply]

/-- Grading decomposition map `(A.Carrier ⊗[ℝ] B.Carrier) →ₗ[ℝ] ⨁ k, tensorPiece A B k`. -/
noncomputable def tensorDecomp :
    (A.Carrier ⊗[ℝ] B.Carrier) →ₗ[ℝ] ⨁ k : ℕ, tensorPiece A B k :=
  TensorProduct.lift
    ((tensorDecompBilinDS A B).compl₁₂
      (DirectSum.decomposeLinearEquiv A.piece).toLinearMap
      (DirectSum.decomposeLinearEquiv B.piece).toLinearMap)

theorem tensorDecomp_tmul_of_mem {i j : ℕ} {x : A.Carrier} {y : B.Carrier}
    (hx : x ∈ A.piece i) (hy : y ∈ B.piece j) :
    tensorDecomp A B (x ⊗ₜ[ℝ] y) =
      DirectSum.lof ℝ ℕ (fun k => ↥(tensorPiece A B k)) (i + j)
        ⟨x ⊗ₜ[ℝ] y, tmul_mem_tensorPiece A B hx hy⟩ := by
  have hdx : (DirectSum.decomposeLinearEquiv A.piece).toLinearMap x =
      DirectSum.lof ℝ ℕ (fun a => ↥(A.piece a)) i ⟨x, hx⟩ := by
    change DirectSum.decompose A.piece x = _
    simpa [DirectSum.lof_eq_of] using DirectSum.decompose_of_mem A.piece hx
  have hdy : (DirectSum.decomposeLinearEquiv B.piece).toLinearMap y =
      DirectSum.lof ℝ ℕ (fun b => ↥(B.piece b)) j ⟨y, hy⟩ := by
    change DirectSum.decompose B.piece y = _
    simpa [DirectSum.lof_eq_of] using DirectSum.decompose_of_mem B.piece hy
  unfold tensorDecomp
  rw [TensorProduct.lift.tmul, LinearMap.compl₁₂_apply, hdx, hdy, tensorDecompBilinDS_lof]
  rfl
theorem tensorDecomp_left_inv (z : A.Carrier ⊗[ℝ] B.Carrier) :
    DirectSum.coeLinearMap (tensorPiece A B) (tensorDecomp A B z) = z := by
  classical
  have hcomp :
      (DirectSum.coeLinearMap (tensorPiece A B)).comp (tensorDecomp A B) = LinearMap.id := by
    apply TensorProduct.ext'
    intro x y
    let dx : ⨁ i : ℕ, A.piece i := DirectSum.decompose A.piece x
    let dy : ⨁ j : ℕ, B.piece j := DirectSum.decompose B.piece y
    have hsum_x : x = ∑ i ∈ dx.support, ((dx i : A.piece i) : A.Carrier) := by
      conv_lhs => rw [← DirectSum.Decomposition.left_inv (ℳ := A.piece) x]
      change DirectSum.coeAddMonoidHom A.piece dx = _
      have hd : dx = ∑ i ∈ dx.support, DirectSum.lof ℝ ℕ (fun a => ↥(A.piece a)) i (dx i) := by
        ext i
        by_cases hi : i ∈ dx.support
        · simp [DirectSum.lof_eq_of, DirectSum.of_apply, hi]
        · simp [DirectSum.lof_eq_of, DirectSum.of_apply, hi,
            DFinsupp.notMem_support_iff.mp hi]
      conv_lhs => rw [hd]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [DirectSum.lof_eq_of]
    have hsum_y : y = ∑ j ∈ dy.support, ((dy j : B.piece j) : B.Carrier) := by
      conv_lhs => rw [← DirectSum.Decomposition.left_inv (ℳ := B.piece) y]
      change DirectSum.coeAddMonoidHom B.piece dy = _
      have hd : dy = ∑ j ∈ dy.support, DirectSum.lof ℝ ℕ (fun b => ↥(B.piece b)) j (dy j) := by
        ext j
        by_cases hj : j ∈ dy.support
        · simp [DirectSum.lof_eq_of, DirectSum.of_apply, hj]
        · simp [DirectSum.lof_eq_of, DirectSum.of_apply, hj,
            DFinsupp.notMem_support_iff.mp hj]
      conv_lhs => rw [hd]
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [DirectSum.lof_eq_of]
    rw [hsum_x, hsum_y]
    simp only [TensorProduct.sum_tmul, TensorProduct.tmul_sum, map_sum, LinearMap.comp_apply,
      LinearMap.id_apply]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    rw [tensorDecomp_tmul_of_mem A B (dx i).2 (dy j).2]
    simp
  exact LinearMap.congr_fun hcomp z

theorem tensorDecomp_of_mem_tensorPiece (k : ℕ) (z : A.Carrier ⊗[ℝ] B.Carrier)
    (hz : z ∈ tensorPiece A B k) :
    tensorDecomp A B z =
      DirectSum.lof ℝ ℕ (fun i => ↥(tensorPiece A B i)) k ⟨z, hz⟩ := by
  have hz' : z ∈ Submodule.span ℝ (tensorGenSet A B k) := hz
  refine Submodule.span_induction
    (p := fun w (hw : w ∈ Submodule.span ℝ (tensorGenSet A B k)) =>
      tensorDecomp A B w =
        DirectSum.lof ℝ ℕ (fun i => ↥(tensorPiece A B i)) k ⟨w, hw⟩) ?_ ?_ ?_ ?_ hz'
  · rintro _ ⟨i, j, x, y, hijk, hx, hy, rfl⟩
    subst hijk
    exact tensorDecomp_tmul_of_mem A B hx hy
  · rw [map_zero]
    exact (map_zero (DirectSum.lof ℝ ℕ (fun i => ↥(tensorPiece A B i)) k)).symm
  · intro z₁ z₂ hz₁ hz₂ ih₁ ih₂
    rw [map_add, ih₁, ih₂, ← map_add]
    rfl
  · intro c z₁ hz₁ ih
    rw [map_smul, ih, ← map_smul]
    rfl

theorem tensorDecomp_right_inv (d : ⨁ k : ℕ, tensorPiece A B k) :
    tensorDecomp A B (DirectSum.coeLinearMap (tensorPiece A B) d) = d := by
  have hcomp :
      (tensorDecomp A B).comp (DirectSum.coeLinearMap (tensorPiece A B)) = LinearMap.id := by
    refine DirectSum.linearMap_ext ℝ fun k => ?_
    apply LinearMap.ext
    intro w
    simp only [LinearMap.comp_apply, LinearMap.id_apply]
    have hcoe : DirectSum.coeLinearMap (tensorPiece A B)
        (DirectSum.lof ℝ ℕ (fun i => ↥(tensorPiece A B i)) k w) = w.1 :=
      DirectSum.coeLinearMap_of (tensorPiece A B) k w
    rw [hcoe]
    exact tensorDecomp_of_mem_tensorPiece A B k w.1 w.2
  exact LinearMap.congr_fun hcomp d

noncomputable instance tensorGradedMonoid : SetLike.GradedMonoid (tensorPiece A B) where
  one_mem := by
    change (1 : A.Carrier) ⊗ₜ[ℝ] (1 : B.Carrier) ∈ tensorPiece A B 0
    simpa using tmul_mem_tensorPiece A B (one_mem_piece_zero A) (one_mem_piece_zero B)
  mul_mem k₁ k₂ z₁ z₂ hz₁ hz₂ := by
    have hz₁' : z₁ ∈ Submodule.span ℝ (tensorGenSet A B k₁) := hz₁
    have hz₂' : z₂ ∈ Submodule.span ℝ (tensorGenSet A B k₂) := hz₂
    refine Submodule.span_induction (p := fun w _ => w * z₂ ∈ tensorPiece A B (k₁ + k₂))
      ?_ ?_ ?_ ?_ hz₁'
    · rintro _ ⟨i₁, j₁, x₁, y₁, rfl, hx₁, hy₁, rfl⟩
      refine Submodule.span_induction
        (p := fun w _ => (x₁ ⊗ₜ[ℝ] y₁) * w ∈ tensorPiece A B ((i₁ + j₁) + k₂))
        ?_ ?_ ?_ ?_ hz₂'
      · rintro _ ⟨i₂, j₂, x₂, y₂, rfl, hx₂, hy₂, rfl⟩
        have hmul : (x₁ ⊗ₜ[ℝ] y₁) * (x₂ ⊗ₜ[ℝ] y₂) = (x₁ * x₂) ⊗ₜ[ℝ] (y₁ * y₂) :=
          Algebra.TensorProduct.tmul_mul_tmul x₁ x₂ y₁ y₂
        have hdeg : (i₁ + j₁) + (i₂ + j₂) = (i₁ + i₂) + (j₁ + j₂) := by omega
        rw [hmul, hdeg]
        exact tmul_mem_tensorPiece A B
          (SetLike.mul_mem_graded hx₁ hx₂) (SetLike.mul_mem_graded hy₁ hy₂)
      · simp
      · intro u v _ _ hu hv
        rw [mul_add]
        exact add_mem hu hv
      · intro c u _ hu
        rw [mul_smul_comm]
        exact Submodule.smul_mem _ c hu
    · simp
    · intro u v _ _ hu hv
      rw [add_mul]
      exact add_mem hu hv
    · intro c u _ hu
      rw [smul_mul_assoc]
      exact Submodule.smul_mem _ c hu

noncomputable instance tensorDecomposition : DirectSum.Decomposition (tensorPiece A B) where
  decompose' := tensorDecomp A B
  left_inv := tensorDecomp_left_inv A B
  right_inv := tensorDecomp_right_inv A B

noncomputable instance tensorGradedAlgebra : GradedAlgebra (tensorPiece A B) where

/-- Product orientation functional `x ⊗ₜ y ↦ A.deg x * B.deg y` on `A.Carrier ⊗[ℝ] B.Carrier`. -/
noncomputable def tensorDeg : (A.Carrier ⊗[ℝ] B.Carrier) →ₗ[ℝ] ℝ :=
  TensorProduct.lift
    (LinearMap.mk₂ ℝ (fun x y => A.deg x * B.deg y)
      (fun x₁ x₂ y => by rw [map_add, add_mul])
      (fun c x y => by simp [mul_assoc])
      (fun x y₁ y₂ => by rw [map_add, mul_add])
      (fun c x y => by simp [mul_left_comm]))

@[simp]
theorem tensorDeg_tmul (x : A.Carrier) (y : B.Carrier) :
    tensorDeg A B (x ⊗ₜ[ℝ] y) = A.deg x * B.deg y :=
  rfl

/-- Partial pairing functional `x ⊗ₜ y ↦ A.deg (x * a) • y` used in Künneth Poincaré duality. -/
noncomputable def tensorEvalLeft (a : A.Carrier) :
    (A.Carrier ⊗[ℝ] B.Carrier) →ₗ[ℝ] B.Carrier :=
  TensorProduct.lift
    (LinearMap.mk₂ ℝ (fun x y => A.deg (x * a) • y)
      (fun x₁ x₂ y => by rw [add_mul, map_add, add_smul])
      (fun c x y => by rw [smul_mul_assoc, map_smul, smul_eq_mul, mul_smul])
      (fun x y₁ y₂ => smul_add (A.deg (x * a)) y₁ y₂)
      (fun c x y => smul_comm (A.deg (x * a)) c y))

@[simp]
theorem tensorEvalLeft_tmul (a x : A.Carrier) (y : B.Carrier) :
    tensorEvalLeft A B a (x ⊗ₜ[ℝ] y) = A.deg (x * a) • y :=
  rfl

theorem deg_tensorEvalLeft_mul (a : A.Carrier) (b : B.Carrier)
    (z : A.Carrier ⊗[ℝ] B.Carrier) :
    B.deg (tensorEvalLeft A B a z * b) = tensorDeg A B (z * (a ⊗ₜ[ℝ] b)) := by
  refine TensorProduct.inductionOn z ?_ ?_
  · intro x y
    rw [tensorEvalLeft_tmul, smul_mul_assoc, map_smul, smul_eq_mul,
      Algebra.TensorProduct.tmul_mul_tmul, tensorDeg_tmul]
  · intro z₁ z₂ ih₁ ih₂
    rw [map_add, add_mul, map_add, ih₁, ih₂, add_mul, map_add]

theorem tensorDeg_vanish (k : ℕ) (hkm : k ≠ m + n)
    (z : A.Carrier ⊗[ℝ] B.Carrier) (hz : z ∈ tensorPiece A B k) :
    tensorDeg A B z = 0 := by
  have hz' : z ∈ Submodule.span ℝ (tensorGenSet A B k) := hz
  refine Submodule.span_induction (p := fun w _ => tensorDeg A B w = 0) ?_ ?_ ?_ ?_ hz'
  · rintro _ ⟨i, j, x, y, rfl, hx, hy, rfl⟩
    rw [tensorDeg_tmul]
    by_cases him : i = m
    · subst him
      have hjn : j ≠ n := by omega
      rw [B.deg_vanish j hjn y hy, mul_zero]
    · rw [A.deg_vanish i him x hx, zero_mul]
  · exact map_zero _
  · intro u v _ _ hu hv
    rw [map_add, hu, hv, add_zero]
  · intro c u _ hu
    rw [map_smul, hu, smul_zero]

theorem tensor_poincare_global (z : A.Carrier ⊗[ℝ] B.Carrier)
    (hz : ∀ w : A.Carrier ⊗[ℝ] B.Carrier, tensorDeg A B (z * w) = 0) :
    z = 0 := by
  have heval : ∀ a : A.Carrier, tensorEvalLeft A B a z = 0 := by
    intro a
    refine poincare_global B _ fun b => ?_
    rw [deg_tensorEvalLeft_mul, hz]
  let e := Module.finBasis ℝ B.Carrier
  have hrep : ∃ f : Fin (Module.finrank ℝ B.Carrier) → A.Carrier,
      z = ∑ idx, f idx ⊗ₜ[ℝ] e idx := by
    refine TensorProduct.inductionOn z ?_ ?_
    · intro x y
      refine ⟨fun idx => (e.repr y idx) • x, ?_⟩
      conv_lhs => rw [← e.sum_repr y]
      rw [TensorProduct.tmul_sum]
      refine Finset.sum_congr rfl fun idx _ => ?_
      exact (TensorProduct.smul_tmul ((e.repr y) idx) x (e idx)).symm
    · intro z₁ z₂ ih₁ ih₂
      rcases ih₁ with ⟨f₁, rfl⟩
      rcases ih₂ with ⟨f₂, rfl⟩
      refine ⟨fun idx => f₁ idx + f₂ idx, ?_⟩
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun idx _ => ?_
      exact (TensorProduct.add_tmul (f₁ idx) (f₂ idx) (e idx)).symm
  rcases hrep with ⟨f, rfl⟩
  have hf0 : ∀ idx, f idx = 0 := by
    intro idx
    refine poincare_global A (f idx) fun a => ?_
    have h0 := heval a
    rw [map_sum] at h0
    have hsum : ∑ i, A.deg (f i * a) • e i = 0 := by
      simpa using h0
    exact Fintype.linearIndependent_iff.mp e.linearIndependent
      (fun i => A.deg (f i * a)) hsum idx
  refine Finset.sum_eq_zero fun idx _ => ?_
  rw [hf0 idx, TensorProduct.zero_tmul]

theorem tensor_poincare_graded_left (k : ℕ) (hk : k ≤ m + n)
    (z : A.Carrier ⊗[ℝ] B.Carrier) (hz : z ∈ tensorPiece A B k)
    (hpair : ∀ w ∈ tensorPiece A B (m + n - k), tensorDeg A B (z * w) = 0) :
    z = 0 := by
  classical
  refine tensor_poincare_global A B z fun w => ?_
  let dw : ⨁ j : ℕ, tensorPiece A B j := DirectSum.decompose (tensorPiece A B) w
  have hsum_w : w = ∑ j ∈ dw.support, ((dw j : tensorPiece A B j) : A.Carrier ⊗[ℝ] B.Carrier) := by
    conv_lhs => rw [← DirectSum.Decomposition.left_inv (ℳ := tensorPiece A B) w]
    change DirectSum.coeAddMonoidHom (tensorPiece A B) dw = _
    have hd : dw = ∑ j ∈ dw.support,
        DirectSum.lof ℝ ℕ (fun b => ↥(tensorPiece A B b)) j (dw j) := by
      ext j
      by_cases hj : j ∈ dw.support
      · simp [DirectSum.lof_eq_of, DirectSum.of_apply, hj]
      · simp [DirectSum.lof_eq_of, DirectSum.of_apply, hj,
          DFinsupp.notMem_support_iff.mp hj]
    conv_lhs => rw [hd]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [DirectSum.lof_eq_of]
  rw [hsum_w, Finset.mul_sum, map_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  by_cases hjk : j = m + n - k
  · subst hjk
    exact hpair _ (dw (m + n - k)).2
  · have hmem : z * ((dw j : tensorPiece A B j) : A.Carrier ⊗[ℝ] B.Carrier) ∈
        tensorPiece A B (k + j) :=
      SetLike.mul_mem_graded hz (dw j).2
    have hne : k + j ≠ m + n := by omega
    exact tensorDeg_vanish A B (k + j) hne _ hmem

/-- Concrete graded Poincaré duality algebra structure on `A.Carrier ⊗[ℝ] B.Carrier` of formal
dimension `m + n`. -/
noncomputable def tensorGPDA : GradedPoincareDualityAlgebra (m + n) where
  Carrier := A.Carrier ⊗[ℝ] B.Carrier
  commRing := inferInstance
  algebra := inferInstance
  finiteDimensional := Module.Finite.tensorProduct ℝ A.Carrier B.Carrier
  piece := tensorPiece A B
  graded := tensorGradedAlgebra A B
  connected := by
    constructor
    · apply le_antisymm
      · unfold tensorPiece
        rw [Submodule.span_le]
        rintro _ ⟨i, j, x, y, hij0, hx, hy, rfl⟩
        have hi0 : i = 0 := by omega
        have hj0 : j = 0 := by omega
        subst hi0; subst hj0
        rcases eq_smul_one_of_mem_piece_zero A hx with ⟨ca, rfl⟩
        rcases eq_smul_one_of_mem_piece_zero B hy with ⟨cb, rfl⟩
        have htmul : (ca • (1 : A.Carrier)) ⊗ₜ[ℝ] (cb • (1 : B.Carrier)) =
            (ca * cb) • (1 : A.Carrier ⊗[ℝ] B.Carrier) := by
          change (ca • (1 : A.Carrier)) ⊗ₜ[ℝ] (cb • (1 : B.Carrier)) =
            ((ca * cb) • (1 : A.Carrier)) ⊗ₜ[ℝ] (1 : B.Carrier)
          rw [← TensorProduct.smul_tmul cb (ca • (1 : A.Carrier)) (1 : B.Carrier),
            smul_smul, mul_comm cb ca]
        rw [htmul]
        exact Submodule.mem_span_singleton.mpr ⟨ca * cb, rfl⟩
      · rw [Submodule.span_singleton_le_iff_mem]
        exact (tensorGradedMonoid A B).one_mem
    · intro h10
      have hA : ∃ a : A.Carrier, A.deg a ≠ 0 := by
        by_contra h
        simp only [not_exists, not_not] at h
        have h1 : (1 : A.Carrier) = 0 :=
          poincare_global A 1 fun y => by rw [one_mul]; exact h y
        exact A.connected.2 h1
      have hB : ∃ b : B.Carrier, B.deg b ≠ 0 := by
        by_contra h
        simp only [not_exists, not_not] at h
        have h1 : (1 : B.Carrier) = 0 :=
          poincare_global B 1 fun y => by rw [one_mul]; exact h y
        exact B.connected.2 h1
      rcases hA with ⟨a, ha⟩
      rcases hB with ⟨b, hb⟩
      have hab0 : A.deg a * B.deg b = 0 := by
        have h1ab : (a ⊗ₜ[ℝ] b) = (1 : A.Carrier ⊗[ℝ] B.Carrier) * (a ⊗ₜ[ℝ] b) :=
          (one_mul _).symm
        rw [← tensorDeg_tmul A B a b, h1ab, h10, zero_mul, map_zero]
      exact mul_ne_zero ha hb hab0
  vanish_gt := by
    intro k hk
    rw [eq_bot_iff]
    unfold tensorPiece
    rw [Submodule.span_le]
    rintro _ ⟨i, j, x, y, rfl, hx, hy, rfl⟩
    by_cases him : m < i
    · have hx0 : x = 0 := by
        rw [A.vanish_gt i him] at hx
        exact hx
      rw [hx0, TensorProduct.zero_tmul]
      exact Submodule.zero_mem ⊥
    · have hjn : n < j := by omega
      have hy0 : y = 0 := by
        rw [B.vanish_gt j hjn] at hy
        exact hy
      rw [hy0, TensorProduct.tmul_zero]
      exact Submodule.zero_mem ⊥
  deg := tensorDeg A B
  deg_vanish := tensorDeg_vanish A B
  poincare_duality := by
    constructor
    · intro k hk z hz hpair
      exact tensor_poincare_graded_left A B k hk z hz hpair
    · intro k hk w hw hpair
      have hsub : m + n - (m + n - k) = k := by omega
      refine tensor_poincare_graded_left A B (m + n - k) (by omega) w hw fun z hz => ?_
      rw [hsub] at hz
      rw [mul_comm]
      exact hpair z hz

/-- Sum cone `KA ⊕ KB` inside `(tensorGPDA A B).piece 1`. -/
def tensorCone (KA : Set (A.piece 1)) (KB : Set (B.piece 1)) :
    Set ((tensorGPDA A B).piece 1) :=
  {z : (tensorGPDA A B).piece 1 |
    ∃ x ∈ KA, ∃ y ∈ KB,
      (z : (tensorGPDA A B).Carrier) = (x : A.Carrier) ⊗ₜ[ℝ] 1 + 1 ⊗ₜ[ℝ] (y : B.Carrier)}

theorem isTensorProductGPDA_tensorGPDA
    (KA : Set (A.piece 1)) (KB : Set (B.piece 1)) :
    IsTensorProductGPDA A KA B KB (tensorGPDA A B) (tensorCone A B KA KB) := by
  refine ⟨AlgEquiv.refl, ?_, ?_, ?_⟩
  · intro k
    rfl
  · intro x y
    rfl
  · ext z
    constructor <;> rintro ⟨x, hx, y, hy, hz⟩ <;> exact ⟨x, hx, y, hy, hz⟩

end TensorGPDA

end TruthMines.Results.TensorialHodgeRiemannCharacterization
