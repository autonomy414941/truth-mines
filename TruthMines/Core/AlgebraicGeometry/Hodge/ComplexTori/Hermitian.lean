module

public import TruthMines.Core.AlgebraicGeometry.Hodge.ComplexTori.Periods
public import Mathlib.LinearAlgebra.SesquilinearForm.Basic
import TruthMines.Core.AlgebraicGeometry.Hodge.ComplexScalar

/-!
# Riemann forms as Hermitian polarizations

For a complex vector space `V` and a lattice `L` in it, Riemann forms in the
sense of `ComplexTori.Periods` (real alternating forms `E` with
`E(iu, iv) = E(u, v)`, `E(v, iv) > 0`, integral on `L`) correspond bijectively
to positive definite Hermitian sesquilinear forms `H` whose imaginary part is
integral on `L`. The correspondence is `H(u, v) = E(u, iv) + i E(u, v)` in one
direction and `E(u, v) = Im H(u, v)` in the other, and both round trips are
the identity.

Hermitian sesquilinear forms use Mathlib's convention, conjugate-linear in
the first argument and linear in the second: the type
`V →ₛₗ[starRingEnd ℂ] V →ₗ[ℂ] ℂ` with `LinearMap.IsSymm`, i.e.
`conj (H u v) = H v u`.

Reference: Birkenhake–Lange, *Complex Abelian Varieties*, Ch. 2, §1 and
Ch. 4, §1.
-/

open Complex

namespace TruthMines.Core.AlgebraicGeometry.Hodge

@[expose] public section
noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V]
variable [IsScalarTower ℝ ℂ V]
variable {L : Submodule ℤ V}

/-- A positive definite Hermitian sesquilinear form on `V` whose imaginary
part takes integral values on the lattice `L`. Positivity is stated for the
real part on the diagonal; Hermitian symmetry forces the diagonal values to
be real. This is the Hermitian-form side of a polarization of the complex
torus `V ⧸ L`. -/
structure HermitianPolarization (L : Submodule ℤ V) where
  sesq : V →ₛₗ[starRingEnd ℂ] V →ₗ[ℂ] ℂ
  hermitian : sesq.IsSymm
  positive : ∀ v : V, v ≠ 0 → 0 < (sesq v v).re
  integral : ∀ u v : L, ∃ a : ℤ, (a : ℝ) = (sesq u.val v.val).im

section RiemannFormLemmas

variable (R : RiemannForm L)

omit [IsScalarTower ℝ ℂ V] in
private theorem bilin_I_right_comm (u v : V) :
    R.bilin u (I • v) = R.bilin v (I • u) := by
  rw [← R.alternating.neg_eq (I • v) u, R.bilin_smul_I_left, neg_neg]

private theorem bilin_complex_smul_left (c : ℂ) (u v : V) :
    R.bilin (c • u) v = c.re * R.bilin u v - c.im * R.bilin u (I • v) := by
  rw [DerivativeTypes.complex_smul_components, map_add, LinearMap.add_apply, map_smul, map_smul,
    LinearMap.smul_apply, LinearMap.smul_apply, R.bilin_smul_I_left]
  simp only [smul_eq_mul]
  ring

private theorem bilin_complex_smul_right (c : ℂ) (u v : V) :
    R.bilin u (c • v) = c.re * R.bilin u v + c.im * R.bilin u (I • v) := by
  calc R.bilin u (c • v) = -R.bilin (c • v) u :=
        (R.alternating.neg_eq (c • v) u).symm
    _ = -(c.re * R.bilin v u - c.im * R.bilin v (I • u)) := by
        rw [bilin_complex_smul_left]
    _ = c.re * R.bilin u v + c.im * R.bilin u (I • v) := by
        rw [← R.alternating.neg_eq v u, ← bilin_I_right_comm R u v]
        ring

end RiemannFormLemmas

/-- The sesquilinear form `H(u, v) = E(u, iv) + iE(u, v)` underlying the
Hermitian polarization associated to a Riemann form `E`. -/
def RiemannForm.toSesq (R : RiemannForm L) :
    V →ₛₗ[starRingEnd ℂ] V →ₗ[ℂ] ℂ where
  toFun u :=
    { toFun := fun v => (R.bilin u (I • v) : ℂ) + I * (R.bilin u v : ℂ)
      map_add' := by
        intro x y
        simp only [smul_add, map_add, Complex.ofReal_add]
        ring
      map_smul' := by
        intro c v
        simp only [RingHom.id_apply, smul_eq_mul]
        have hIc : I • (c • v) = (I * c) • v := (mul_smul I c v).symm
        have e1 : R.bilin u (I • (c • v)) =
            c.re * R.bilin u (I • v) - c.im * R.bilin u v := by
          rw [hIc, bilin_complex_smul_right]
          simp only [Complex.I_mul_re, Complex.I_mul_im]
          ring
        have e2 := bilin_complex_smul_right R c u v
        rw [e1, e2, Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul,
          Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_mul]
        apply Complex.ext <;>
          simp [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im] }
  map_add' := by
    intro x y
    ext v
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add,
      LinearMap.add_apply, Complex.ofReal_add]
    ring
  map_smul' := by
    intro c u
    ext v
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply,
      smul_eq_mul]
    have e1 : R.bilin (c • u) (I • v) =
        c.re * R.bilin u (I • v) + c.im * R.bilin u v := by
      rw [bilin_complex_smul_left]
      have hII : R.bilin u (I • (I • v)) = -R.bilin u v := by
        rw [smul_smul, I_mul_I, neg_one_smul, map_neg]
      rw [hII]
      ring
    have e2 := bilin_complex_smul_left R c u v
    rw [e1, e2, Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul,
      Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_mul]
    apply Complex.ext <;>
      simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
        Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, Complex.conj_re, Complex.conj_im] <;>
      ring

@[simp]
theorem RiemannForm.toSesq_apply (R : RiemannForm L) (u v : V) :
    R.toSesq u v = (R.bilin u (I • v) : ℂ) + I * (R.bilin u v : ℂ) :=
  rfl

/-- The Hermitian polarization `H(u, v) = E(u, iv) + iE(u, v)` associated to
a Riemann form `E`. -/
def RiemannForm.toHermitianPolarization (R : RiemannForm L) :
    HermitianPolarization L where
  sesq := R.toSesq
  hermitian :=
    ⟨fun u v => by
      have ha : R.bilin v (I • u) = R.bilin u (I • v) :=
        (bilin_I_right_comm R u v).symm
      have hb : R.bilin v u = -R.bilin u v :=
        (R.alternating.neg_eq u v).symm
      simp only [RiemannForm.toSesq_apply, ha, hb, Complex.ofReal_neg,
        map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
      ring⟩
  positive := by
    intro v hv
    simp only [RiemannForm.toSesq_apply, R.alternating.self_eq_zero,
      Complex.ofReal_zero, mul_zero, add_zero, Complex.ofReal_re]
    exact R.positive v hv
  integral := by
    intro u v
    obtain ⟨a, ha⟩ := R.integral u v
    refine ⟨a, ?_⟩
    simp only [RiemannForm.toSesq_apply]
    rw [ha]
    simp

@[simp]
theorem RiemannForm.toHermitianPolarization_apply (R : RiemannForm L)
    (u v : V) :
    R.toHermitianPolarization.sesq u v =
      (R.bilin u (I • v) : ℂ) + I * (R.bilin u v : ℂ) :=
  rfl

/-- The real bilinear form `E(u, v) = Im H(u, v)` underlying the Riemann
form associated to a Hermitian polarization `H`. -/
def HermitianPolarization.toBilin (H : HermitianPolarization L) :
    LinearMap.BilinForm ℝ V where
  toFun u :=
    { toFun := fun v => (H.sesq u v).im
      map_add' := by
        intro x y
        simp only [map_add, Complex.add_im]
      map_smul' := by
        intro r v
        simp only [RingHom.id_apply, smul_eq_mul]
        calc (H.sesq u (r • v)).im
            = (H.sesq u ((r : ℂ) • v)).im := by
              rw [show r • v = (r : ℂ) • v from
                RCLike.real_smul_eq_coe_smul (K := ℂ) r v]
          _ = ((r : ℂ) * H.sesq u v).im := by
              rw [map_smul, smul_eq_mul]
          _ = r * (H.sesq u v).im := by simp }
  map_add' := by
    intro x y
    ext v
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add,
      LinearMap.add_apply, Complex.add_im]
  map_smul' := by
    intro r u
    ext v
    simp only [LinearMap.coe_mk, AddHom.coe_mk, RingHom.id_apply,
      LinearMap.smul_apply, smul_eq_mul]
    calc (H.sesq (r • u) v).im
        = (H.sesq ((r : ℂ) • u) v).im := by
          rw [show r • u = (r : ℂ) • u from
            RCLike.real_smul_eq_coe_smul (K := ℂ) r u]
      _ = ((r : ℂ) * H.sesq u v).im := by
          have hr : H.sesq ((r : ℂ) • u) = (starRingEnd ℂ (r : ℂ)) • H.sesq u :=
            map_smulₛₗ _ _ _
          rw [hr, LinearMap.smul_apply, smul_eq_mul]
          simp
      _ = r * (H.sesq u v).im := by simp

@[simp]
theorem HermitianPolarization.toBilin_apply (H : HermitianPolarization L)
    (u v : V) :
    H.toBilin u v = (H.sesq u v).im :=
  rfl

/-- The Riemann form `E(u, v) = Im H(u, v)` associated to a Hermitian
polarization `H`. -/
def HermitianPolarization.toRiemannForm (H : HermitianPolarization L) :
    RiemannForm L where
  bilin := H.toBilin
  alternating := by
    intro v
    simp only [HermitianPolarization.toBilin_apply]
    have h := H.hermitian.eq v v
    have him := congrArg Complex.im h
    simp only [Complex.conj_im] at him
    linarith
  compatible := by
    intro u v
    simp only [HermitianPolarization.toBilin_apply]
    have h : H.sesq (I • u) (I • v) = H.sesq u v := by
      have h1 : H.sesq (I • u) = (starRingEnd ℂ I) • H.sesq u :=
        map_smulₛₗ _ _ _
      have h2 : H.sesq u (I • v) = I * H.sesq u v := by
        rw [map_smul, smul_eq_mul]
      rw [h1, LinearMap.smul_apply, smul_eq_mul, h2, Complex.conj_I,
        ← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul]
    rw [h]
  positive := by
    intro v hv
    simp only [HermitianPolarization.toBilin_apply]
    have h2 : H.sesq v (I • v) = I * H.sesq v v := by
      rw [map_smul, smul_eq_mul]
    rw [h2]
    simp only [Complex.I_mul_im]
    exact H.positive v hv
  integral := H.integral

@[simp]
theorem HermitianPolarization.toRiemannForm_apply
    (H : HermitianPolarization L) (u v : V) :
    H.toRiemannForm.bilin u v = (H.sesq u v).im :=
  rfl

/-- Starting from a Riemann form, passing to the associated Hermitian form
and back recovers the original bilinear form: the imaginary part of
`E(u, iv) + iE(u, v)` is `E(u, v)`. -/
theorem HermitianPolarization.toRiemannForm_toHermitianPolarization_bilin
    (R : RiemannForm L) :
    R.toHermitianPolarization.toRiemannForm.bilin = R.bilin := by
  ext u v
  simp

/-- Starting from a Hermitian polarization, passing to the associated
Riemann form and back recovers the original sesquilinear form, since
`Im H(u, iv) = Re H(u, v)`. -/
theorem RiemannForm.toHermitianPolarization_toRiemannForm_sesq
    (H : HermitianPolarization L) :
    H.toRiemannForm.toHermitianPolarization.sesq = H.sesq := by
  ext u v
  have hI : (H.sesq u (I • v)).im = (H.sesq u v).re := by
    have h2 : H.sesq u (I • v) = I * H.sesq u v := by
      rw [map_smul, smul_eq_mul]
    rw [h2]
    simp only [Complex.I_mul_im]
  simp only [RiemannForm.toHermitianPolarization_apply,
    HermitianPolarization.toRiemannForm_apply]
  rw [hI, mul_comm I ((H.sesq u v).im : ℂ)]
  exact Complex.re_add_im _

omit [IsScalarTower ℝ ℂ V] in
theorem RiemannForm.eq_of_bilin_eq {R₁ R₂ : RiemannForm L}
    (h : R₁.bilin = R₂.bilin) : R₁ = R₂ := by
  obtain ⟨b₁, a₁, c₁, p₁, i₁⟩ := R₁
  obtain ⟨b₂, a₂, c₂, p₂, i₂⟩ := R₂
  subst h
  rfl

omit [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V] in
theorem HermitianPolarization.eq_of_sesq_eq
    {H₁ H₂ : HermitianPolarization L} (h : H₁.sesq = H₂.sesq) : H₁ = H₂ := by
  obtain ⟨s₁, a₁, p₁, i₁⟩ := H₁
  obtain ⟨s₂, a₂, p₂, i₂⟩ := H₂
  subst h
  rfl

/-- **Riemann forms are Hermitian polarizations.** Riemann forms on a
lattice `L` in a complex vector space correspond bijectively to positive
definite Hermitian sesquilinear forms whose imaginary part is integral on
`L`, via `H(u, v) = E(u, iv) + iE(u, v)` and `E(u, v) = Im H(u, v)`.

Reference: Birkenhake–Lange, *Complex Abelian Varieties*, Ch. 2, §1 and
Ch. 4, §1. -/
def riemannFormEquivHermitianPolarization :
    RiemannForm L ≃ HermitianPolarization L where
  toFun := RiemannForm.toHermitianPolarization
  invFun := HermitianPolarization.toRiemannForm
  left_inv R :=
    RiemannForm.eq_of_bilin_eq
      (HermitianPolarization.toRiemannForm_toHermitianPolarization_bilin R)
  right_inv H :=
    HermitianPolarization.eq_of_sesq_eq
      (RiemannForm.toHermitianPolarization_toRiemannForm_sesq H)

end
end

end TruthMines.Core.AlgebraicGeometry.Hodge
