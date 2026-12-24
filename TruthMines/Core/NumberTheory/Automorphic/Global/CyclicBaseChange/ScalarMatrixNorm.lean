/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange.EllipticNorm
public import TruthMines.Core.LinearAlgebra.GeneralLinear.Basic
public import Mathlib.RingTheory.Norm.Transitivity

/-!
# Prime-degree scalar matrix norm criterion

A scalar matrix is an ordered norm over a prime-degree cyclic tensor
algebra precisely when its determinant is a scalar norm. This holds over
any nontrivial commutative base algebra, including primary power quotients.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open scoped TensorProduct
open Matrix Module Algebra Polynomial
open TruthMines.Core.NumberTheory.Automorphic.Shintani.Order
open TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange
namespace TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange.TensorNorm
variable (F E T : Type*) [Field F] [Field E] [CommRing T]
  [Algebra F E] [Algebra F T] [FiniteDimensional F E] [IsGalois F E]
open TruthMines.Core.NumberTheory.Automorphic.Shintani
/-- Multiplication by the root of X^d-u gives an actual d-dimensional
matrix d-th root of the scalar unit matrix over the original ring. -/
theorem scalar_pow_root {R : Type*} [CommRing R] [Nontrivial R]
    (d : ℕ) (hd : d ≠ 0) (u : Rˣ) :
    ∃ a : GeneralLinearGroup (Fin d) R, a^d = GeneralLinearGroup.scalar _ u := by
  let f : R[X] := X^d - C u.val
  have hf : f.Monic := monic_X_pow_sub_C _ hd
  have hdeg : f.natDegree = d := natDegree_X_pow_sub_C
  let b := (AdjoinRoot.powerBasis' hf).basis.reindex (finCongr hdeg)
  let x := AdjoinRoot.root f
  have hx : x^d = algebraMap R (AdjoinRoot f) u.val := by
    have h := (AdjoinRoot.aeval_eq (f:=f) f).trans AdjoinRoot.mk_self
    simpa [f,x,sub_eq_zero] using h
  have hxU : IsUnit x := (isUnit_pow_iff hd).mp (hx.symm ▸ u.isUnit.map (algebraMap R (AdjoinRoot f)))
  let a : GeneralLinearGroup (Fin d) R := Units.map (Algebra.leftMulMatrix b).toMonoidHom hxU.unit
  refine ⟨a,Units.ext ?_⟩
  change (Algebra.leftMulMatrix b hxU.unit.val)^d = (GeneralLinearGroup.scalar (Fin d) u).val
  rw [← map_pow,IsUnit.unit_spec,hx,AlgHom.commutes]
  rfl

/-- Repeat the actual d-dimensional power root in every diagonal block. -/
theorem scalar_pow_root_of_dvd {R : Type*} [CommRing R] [Nontrivial R]
    {d m : ℕ} (hd : d ≠ 0) (hm : d ∣ m) (u : Rˣ) :
    ∃ a : GeneralLinearGroup (Fin m) R, a^d = GeneralLinearGroup.scalar _ u := by
  obtain ⟨k,rfl⟩ := hm
  obtain ⟨x,hx⟩ := scalar_pow_root d hd u
  let e : Fin d × Fin k ≃ Fin (d*k) := finProdFinEquiv
  let f : Matrix (Fin d) (Fin d) R →+* Matrix (Fin (d*k)) (Fin (d*k)) R :=
    (Matrix.reindexRingEquiv R e).toRingHom.comp
      ((Matrix.blockDiagonalRingHom (Fin d) (Fin k) R).comp
        (RingHom.pi (fun _ : Fin k => RingHom.id (Matrix (Fin d) (Fin d) R))))
  let a := Units.map f.toMonoidHom x
  refine ⟨a,Units.ext ?_⟩
  change (f x.val)^d = (GeneralLinearGroup.scalar (Fin (d*k)) u).val
  rw [← map_pow,← Units.val_pow_eq_pow_val,hx]
  ext i j
  change Matrix.blockDiagonal (fun _ : Fin k => (GeneralLinearGroup.scalar (Fin d) u).val)
    (e.symm i) (e.symm j) = (GeneralLinearGroup.scalar (Fin (d*k)) u).val i j
  simp only [Matrix.blockDiagonal_apply,GeneralLinearGroup.scalar]
  by_cases h : i = j
  · subst j; simp
  · have he : e.symm i ≠ e.symm j := fun hh => h (e.symm.injective hh)
    by_cases h₂ : (e.symm i).2 = (e.symm j).2
    · have h₁ : (e.symm i).1 ≠ (e.symm j).1 := fun h₁ => he (Prod.ext h₁ h₂)
      simp [h,h₁,h₂]
    · simp [h,h₂]

local notation "tNorm" => TruthMines.Core.NumberTheory.Automorphic.Shintani.twistedNorm
local notation "glCoeff" => TruthMines.Core.NumberTheory.Automorphic.Shintani.glCoefficients

section ActualTensorMatrixNorm

def tensorMatrixAut (σ : Gal(E/F)) (m : ℕ) :
    MulAut (GeneralLinearGroup (Fin m) (T ⊗[F] E)) :=
  Units.mapEquiv (tensorRightAut (A:=T) σ).toRingEquiv.mapMatrix.toMulEquiv

theorem tensorUnits_cyclicNorm (σ : Gal(E/F)) (hσ : Subgroup.zpowers σ = ⊤)
    (a : (T ⊗[F] E)ˣ) :
    twistedNorm (orderUnitFrob (A:=T) σ) (orderOf σ) a =
      Units.map (algebraMap T (T ⊗[F] E)) (Units.map (Algebra.norm T) a) := by
  apply Units.ext
  exact EllipticNorm.cyclicProduct_tensorNorm T σ hσ a

theorem tensorMatrix_cyclicNorm_det (σ : Gal(E/F)) (hσ : Subgroup.zpowers σ = ⊤)
    (m : ℕ) (a : GeneralLinearGroup (Fin m) (T ⊗[F] E)) :
    GeneralLinearGroup.det (twistedNorm (tensorMatrixAut F E T σ m) (orderOf σ) a) =
      Units.map (algebraMap T (T ⊗[F] E)) (Units.map (Algebra.norm T) (GeneralLinearGroup.det a)) := by
  have hi (x : GeneralLinearGroup (Fin m) (T ⊗[F] E)) :
      GeneralLinearGroup.det (tensorMatrixAut F E T σ m x) =
        orderUnitFrob (A:=T) σ (GeneralLinearGroup.det x) := by
    exact GeneralLinearGroup.map_det (tensorRightAut (A:=T) σ).toRingHom x
  rw [twistedNorm_map_intertwining _ _ _ hi,tensorUnits_cyclicNorm F E T σ hσ]

theorem tensorMatrix_cyclicNorm_scalar (σ : Gal(E/F)) (hσ : Subgroup.zpowers σ = ⊤)
    (m : ℕ) (z : (T ⊗[F] E)ˣ) :
    twistedNorm (tensorMatrixAut F E T σ m) (orderOf σ) (GeneralLinearGroup.scalar (Fin m) z) =
      GeneralLinearGroup.map (algebraMap T (T ⊗[F] E))
        (GeneralLinearGroup.scalar (Fin m) (Units.map (Algebra.norm T) z)) := by
  have hi (x : (T ⊗[F] E)ˣ) :
      GeneralLinearGroup.scalar (Fin m) (orderUnitFrob (A:=T) σ x) =
        tensorMatrixAut F E T σ m (GeneralLinearGroup.scalar (Fin m) x) := by
    exact (TruthMines.Core.LinearAlgebra.GeneralLinear.Gn.map_scalar
      (tensorRightAut (A:=T) σ).toRingHom x).symm
  rw [← twistedNorm_map_intertwining _ _ _ hi,
    tensorUnits_cyclicNorm F E T σ hσ,
    TruthMines.Core.LinearAlgebra.GeneralLinear.Gn.map_scalar]
  rfl

/-- Scalar actual matrix norm membership in a cyclic étale algebra over
an arbitrary nontrivial commutative algebra, including primary powers. -/
theorem tensorScalar_exact_norm_iff [Nontrivial T]
    (σ : Gal(E/F)) (hσ : Subgroup.zpowers σ = ⊤)
    (hd : (Module.finrank F E).Prime) (m : ℕ) (u : Tˣ) :
    (∃ a : GeneralLinearGroup (Fin m) (T ⊗[F] E),
      twistedNorm (tensorMatrixAut F E T σ m) (orderOf σ) a =
        GeneralLinearGroup.map (algebraMap T (T ⊗[F] E))
          (GeneralLinearGroup.scalar (Fin m) u)) ↔
      u^m ∈ (Units.map (Algebra.norm T) : (T ⊗[F] E)ˣ →* Tˣ).range := by
  constructor
  · rintro ⟨a,ha⟩
    refine ⟨GeneralLinearGroup.det a,?_⟩
    have he := congrArg (GeneralLinearGroup.det (n:=Fin m) (R:=T ⊗[F] E)) ha
    rw [tensorMatrix_cyclicNorm_det F E T σ hσ,GeneralLinearGroup.map_det,
      GeneralLinearGroup.det_scalar,Fintype.card_fin] at he
    exact Units.map_injective (Algebra.TensorProduct.includeLeft_injective (R:=F) (S:=F) (A:=T) (algebraMap F E).injective) he
  · intro hu
    let d := Module.finrank F E
    have hd' : d.Prime := hd
    have horder : orderOf σ = d := cyclicNorm_cycleLength σ hσ
    by_cases h : d ∣ m
    · obtain ⟨a,ha⟩ := scalar_pow_root_of_dvd hd'.ne_zero h u
      let x := GeneralLinearGroup.map (algebraMap T (T ⊗[F] E)) a
      have hf : tensorMatrixAut F E T σ m x = x := by
        apply Units.ext
        ext i j
        change tensorRightAut (A:=T) σ (a i j ⊗ₜ[F] (1:E)) = a i j ⊗ₜ[F] (1:E)
        simp
      have hn := twistedNorm_mul_of_period (tensorMatrixAut F E T σ m) x 1 d (by simpa only [pow_one] using hf)
      have hx : twistedNorm (tensorMatrixAut F E T σ m) (orderOf σ) x = x^d := by
        rw [horder]
        simpa [twistedNorm] using hn
      exact ⟨x,by rw [hx,← map_pow,ha]⟩
    · let N := (Units.map (Algebra.norm T) : (T ⊗[F] E)ˣ →* Tˣ).range
      have hc : d.Coprime m := hd'.coprime_iff_not_dvd.mpr h
      have hdN : u^d ∈ N := by
        refine ⟨Units.map (algebraMap T (T ⊗[F] E)) u,Units.ext ?_⟩
        change Algebra.norm T (algebraMap T (T ⊗[F] E) u.val) = u.val^d
        rw [Algebra.norm_algebraMap_of_basis (Algebra.TensorProduct.basis T (IsGalois.normalBasis F E)),
          ← Module.finrank_eq_card_basis (IsGalois.normalBasis F E)]
      let q := QuotientGroup.mk' N
      have h₁ : (q u)^d = 1 := by rw [← map_pow]; exact (QuotientGroup.eq_one_iff _).mpr hdN
      have h₂ : (q u)^m = 1 := by rw [← map_pow]; exact (QuotientGroup.eq_one_iff _).mpr hu
      have ho : orderOf (q u) = 1 := Nat.eq_one_of_dvd_coprimes hc
        (orderOf_dvd_of_pow_eq_one h₁) (orderOf_dvd_of_pow_eq_one h₂)
      have huN : u ∈ N := (QuotientGroup.eq_one_iff _).mp (orderOf_eq_one_iff.mp ho)
      obtain ⟨a,ha⟩ := huN
      exact ⟨GeneralLinearGroup.scalar (Fin m) a,by rw [tensorMatrix_cyclicNorm_scalar F E T σ hσ,ha]⟩

end ActualTensorMatrixNorm
end TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange.TensorNorm
