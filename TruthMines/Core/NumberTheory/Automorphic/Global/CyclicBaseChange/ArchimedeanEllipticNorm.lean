/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange.EllipticNorm
public import TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange.FieldTransport
public import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.Complex

/-!
# Elliptic matrix norm criterion over archimedean fields

The nontrivial complex-over-real case of Arthur–Clozel I §1 Lemma 1.4
follows from the real/complex classification of finite real extensions
and the split tensor-algebra norm. Transport across field isomorphisms
and the degree-one case give the criterion for all abstract finite
archimedean field extensions.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
set_option maxHeartbeats 400000

open scoped TensorProduct
open Matrix Module Algebra Polynomial
open TruthMines.Core.NumberTheory.Automorphic.Shintani

namespace TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange

namespace RealComplexEllipticNorm
open TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange
open EllipticNorm
open scoped TensorProduct

local instance : IsAlgClosure ℝ ℂ := ⟨inferInstance,inferInstance⟩

/-- The scalar tensor norm principle for the nontrivial archimedean
extension. The third field is allowed to be any finite real extension. -/
theorem real_complex_tensorNorm_iff (D : Type*) [Field D] [Algebra ℝ D]
    [FiniteDimensional ℝ D] (z : Dˣ) :
    (∃ x : (D ⊗[ℝ] ℂ)ˣ, Algebra.norm D x.val = z.val) ↔
    ∃ y : ℂˣ, Algebra.norm ℝ y.val = Algebra.norm ℝ z.val := by
  rcases Real.nonempty_algEquiv_or D with h | h
  · obtain ⟨e⟩ := h
    let g : D ⊗[ℝ] ℂ ≃ₐ[ℝ] ℂ :=
      (Algebra.TensorProduct.congr e (AlgEquiv.refl : ℂ ≃ₐ[ℝ] ℂ)).trans
        (Algebra.TensorProduct.lid ℝ ℂ)
    have hg (x : D ⊗[ℝ] ℂ) : e (Algebra.norm D x) = Algebra.norm ℝ (g x) := by
      apply e.symm.injective
      rw [e.symm_apply_apply]
      exact Algebra.norm_eq_of_equiv_equiv e.toRingEquiv g.toRingEquiv
        (by
          apply RingHom.ext
          intro a
          change algebraMap ℝ ℂ (e a) = g (a ⊗ₜ[ℝ] (1 : ℂ))
          simp [g,Algebra.smul_def]) x
    have hz : Algebra.norm ℝ z.val = e z.val := by
      rw [← Algebra.norm_eq_of_algEquiv e z.val,Algebra.norm_self]
      rfl
    constructor
    · rintro ⟨x,hx⟩
      exact ⟨Units.map g.toMonoidHom x,(hg x.val).symm.trans ((congrArg e hx).trans hz.symm)⟩
    · rintro ⟨y,hy⟩
      let x := Units.map g.symm.toMonoidHom y
      refine ⟨x,e.injective ?_⟩
      rw [hg]
      change Algebra.norm ℝ (g (g.symm y.val)) = _
      rw [g.apply_symm_apply,hy,hz]
  · obtain ⟨e⟩ := h
    exact ⟨fun _ => ⟨Units.map e.toMonoidHom z,Algebra.norm_eq_of_algEquiv e z.val⟩,
      fun _ => tensorNorm_surj_of_embedding D e.symm.toAlgHom z⟩

/-- Arthur–Clozel I §1 Lemma 1.4 for the actual archimedean nonsplit
extension ℂ/ℝ. -/
theorem real_complex_elliptic_exact_norm_iff_det {n : ℕ}
    (u : GeneralLinearGroup (Fin n) ℝ) [Fact (Irreducible u.val.charpoly)]
    (σ : Gal(ℂ/ℝ)) (hσ : Subgroup.zpowers σ = ⊤) :
    (∃ a : GeneralLinearGroup (Fin n) ℂ, cyclicNorm σ n a = GeneralLinearGroup.map (algebraMap ℝ ℂ) u) ↔
    ∃ y : ℂˣ, Algebra.norm ℝ y.val = u.val.det := by
  let : FiniteDimensional ℝ (AdjoinRoot u.val.charpoly) :=
    (AdjoinRoot.powerBasis' u.val.charpoly_monic).finite
  let z := ellipticRootUnit u
  rw [elliptic_exact_norm_iff u σ hσ]
  exact (real_complex_tensorNorm_iff (AdjoinRoot u.val.charpoly) z).trans (by
    rw [show z.val = AdjoinRoot.root u.val.charpoly from rfl,norm_root_charpoly])

end RealComplexEllipticNorm

namespace ArchimedeanEllipticNorm
open TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange
open FieldTransport RealComplexEllipticNorm

variable {F E : Type*} [Field F] [Field E]
  [aF : Algebra ℝ F] [aE : Algebra ℝ E] [Algebra F E] [tw : IsScalarTower ℝ F E]
  [dF : FiniteDimensional ℝ F] [dE : FiniteDimensional ℝ E]

include aF aE tw dF dE in
private theorem finrank_one_of_same_dim (h : Module.finrank ℝ F = Module.finrank ℝ E) :
    Module.finrank F E = 1 := by
  let : FiniteDimensional F E := FiniteDimensional.right ℝ F E
  apply mul_left_cancel₀ (Module.finrank_pos (R:=ℝ) (M:=F)).ne'
  rw [Module.finrank_mul_finrank,mul_one,h]

include aF aE tw dF dE in
/-- The regular elliptic norm criterion for every finite archimedean
field extension, abstractly realized over the real field. -/
theorem elliptic_exact_norm_iff_det {n : ℕ}
    (u : GeneralLinearGroup (Fin n) F) (hu : Irreducible u.val.charpoly)
    (σ : Gal(E/F)) (hσ : Subgroup.zpowers σ = ⊤) :
    (∃ a : GeneralLinearGroup (Fin n) E, cyclicNorm σ n a = GeneralLinearGroup.map (algebraMap F E) u) ↔
    ∃ y : Eˣ, Algebra.norm F y.val = u.val.det := by
  let : FiniteDimensional F E := FiniteDimensional.right ℝ F E
  rcases Real.nonempty_algEquiv_or F with hF | hF
  · obtain ⟨f⟩ := hF
    rcases Real.nonempty_algEquiv_or E with hE | hE
    · obtain ⟨e⟩ := hE
      exact exactNorm_iff_det_of_finrank_one
        (finrank_one_of_same_dim (f.toLinearEquiv.finrank_eq.trans e.toLinearEquiv.finrank_eq.symm)) u σ
    · obtain ⟨e⟩ := hE
      have hf : Module.finrank ℝ F = 1 := f.toLinearEquiv.finrank_eq.trans (Module.finrank_self ℝ)
      have hsurj : Function.Surjective (algebraMap ℝ F) :=
        (Algebra.finrank_eq_one_iff_bijective_algebraMap.mp hf).surjective
      have he (a : F) : e (algebraMap F E a) = algebraMap ℝ ℂ (f a) := by
        obtain ⟨r,rfl⟩ := hsurj a
        rw [← IsScalarTower.algebraMap_apply,e.commutes,f.commutes]
        rfl
      let s : TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Square _ _ _ _ :=
        ⟨f.toRingEquiv,e.toRingEquiv,RingHom.ext fun a => (he a).symm⟩
      let t := s.gal
      have ht := square_gal_generator s σ hσ
      let u' := GeneralLinearGroup.map f.toRingEquiv.toRingHom u
      let : Fact (Irreducible u'.val.charpoly) :=
        ⟨irreducible_charpoly_of_ringEquiv f.toRingEquiv u hu⟩
      exact (exactNorm_transport_iff s σ u).trans
        ((real_complex_elliptic_exact_norm_iff_det u' (t σ) ht).trans
          (determinantNorm_transport_iff s u).symm)
  · obtain ⟨f⟩ := hF
    rcases Real.nonempty_algEquiv_or E with hE | hE
    · obtain ⟨e⟩ := hE
      have h := Module.finrank_mul_finrank ℝ F E
      rw [f.toLinearEquiv.finrank_eq,e.toLinearEquiv.finrank_eq,
        Complex.finrank_real_complex,Module.finrank_self] at h
      omega
    · obtain ⟨e⟩ := hE
      exact exactNorm_iff_det_of_finrank_one
        (finrank_one_of_same_dim (f.toLinearEquiv.finrank_eq.trans e.toLinearEquiv.finrank_eq.symm)) u σ

end ArchimedeanEllipticNorm

end TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange
