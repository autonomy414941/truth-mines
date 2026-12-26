module

public import Mathlib.Algebra.DualNumber
public import Mathlib.LinearAlgebra.Matrix.MvPolynomial
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.RingTheory.Localization.FractionRing

/-!
Independent infinitesimal row operations on a generic matrix, in any
characteristic. Lift the substitution into dual numbers to the field
of fractions so that even rational choices of solutions can be varied.
-/

@[expose] public section

open TrivSqZeroExt MvPolynomial

namespace TruthMines.Results.MatrixSubrank
noncomputable section

variable {K F J : Type} [Field K] [Field F]

/-- An additive map with the product rule. -/
structure Motion (F : Type) [Field F] where
  D : F →+ F
  product : ∀ a b, D (a * b) = a * D b + D a * b

theorem motion_exists {σ : Type} [Algebra (MvPolynomial σ K) F]
    [IsFractionRing (MvPolynomial σ K) F] (v : σ → F) :
    ∃ d : Motion F,
      (∀ a : K, d.D (algebraMap (MvPolynomial σ K) F (C a)) = 0) ∧
      ∀ i, d.D (algebraMap (MvPolynomial σ K) F (X i)) = v i := by
  let R := MvPolynomial σ K
  let f := algebraMap R F
  let b := (inlHom F F).comp (f.comp C)
  let a (i : σ) : DualNumber F := inl (f (X i)) + inr (v i)
  let e := eval₂Hom b a
  let p := (fstHom F F F).toRingHom
  have he : p.comp e = f := by
    refine MvPolynomial.ringHom_ext (fun x => ?_) (fun i => ?_)
    · rw [RingHom.comp_apply,eval₂Hom_C]
      rfl
    · change p (eval₂ b a (X i)) = _
      rw [eval₂_X]
      change (a i).fst = _
      simp [a]
  have hu : ∀ y : nonZeroDivisors R, IsUnit (e y) := by
    intro y
    rw [isUnit_iff_isUnit_fst]
    change IsUnit ((p.comp e) y)
    rw [he,isUnit_iff_ne_zero]
    exact IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors y.property
  let g : F →+* DualNumber F := IsLocalization.lift hu
  have hg (x : R) : g (f x) = e x := IsLocalization.lift_eq hu x
  have hpg : p.comp g = RingHom.id F := by
    apply IsLocalization.ringHom_ext (nonZeroDivisors R)
    apply RingHom.ext
    intro x
    change p (g (f x)) = f x
    rw [hg]
    exact DFunLike.congr_fun he x
  have hp (x : F) : (g x).fst = x := DFunLike.congr_fun hpg x
  let D := (sndHom F F).toAddMonoidHom.comp g.toAddMonoidHom
  have hd (x : F) : D x = (g x).snd := rfl
  refine ⟨⟨D,fun x y => ?_⟩,fun x => ?_,fun i => ?_⟩
  · rw [hd,hd,hd,map_mul,DualNumber.snd_mul,hp,hp]
  · change D (f (C x)) = 0
    rw [hd,hg,eval₂Hom_C]
    rfl
  · change D (f (X i)) = _
    rw [hd,hg]
    change (eval₂ b a (X i)).snd = _
    rw [eval₂_X]
    simp [a]

open Matrix

variable [Fintype J] [DecidableEq J]

omit [DecidableEq J] in
private theorem matrix_product (d : Motion F) (A B : Matrix J J F) :
    (A * B).map d.D = A * B.map d.D + A.map d.D * B := by
  ext i j
  simp only [map_apply,mul_apply,Matrix.add_apply,map_sum,d.product,Finset.sum_add_distrib]

omit [Fintype J] in
private theorem matrix_one (d : Motion F) : (1 : Matrix J J F).map d.D = 0 := by
  have h : d.D 1 = 0 := by
    have hh := d.product 1 1
    rw [one_mul,one_mul,mul_one] at hh
    exact add_left_cancel (hh.symm.trans (add_zero _).symm)
  ext i j
  by_cases he : i = j <;> simp [one_apply,he,h]

def Free (f : K →+* F) (G : Matrix J J F) : Prop :=
  ∀ W : Matrix J J F, ∃ d : Motion F, (∀ a, d.D (f a) = 0) ∧ G.map d.D = W

theorem dual_free {f : K →+* F} {G : Matrix J J F} (hg : Free f G) (hu : IsUnit G.det) :
    Free f G⁻¹ᵀ := by
  intro W
  obtain ⟨d,hc,hd⟩ := hg (-(G * Wᵀ * G))
  refine ⟨d,hc,?_⟩
  have he := matrix_product d G G⁻¹
  rw [mul_nonsing_inv G hu,matrix_one,hd,neg_mul,Matrix.mul_assoc (G * Wᵀ) G G⁻¹,
    mul_nonsing_inv G hu,Matrix.mul_one,← sub_eq_add_neg] at he
  have he' := congrArg (fun Z => G⁻¹ * Z) (sub_eq_zero.mp he.symm)
  change G⁻¹ * (G * (G⁻¹.map d.D)) = G⁻¹ * (G * Wᵀ) at he'
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,nonsing_inv_mul G hu,Matrix.one_mul,
    Matrix.one_mul] at he'
  change (G⁻¹.map d.D)ᵀ = W
  rw [he',transpose_transpose]

theorem generic_basis (K J : Type) [Field K] [Fintype J] [DecidableEq J] :
    ∃ (E : Type) (_ : Field E) (f : K →+* E) (G : Matrix J J E), Free f G ∧ IsUnit G.det := by
  let R := MvPolynomial (J × J) K
  let E := FractionRing R
  let g := algebraMap R E
  let G := g.mapMatrix (mvPolynomialX J J K)
  refine ⟨E,inferInstance,g.comp C,G,?_,?_⟩
  · intro W
    obtain ⟨d,hc,hd⟩ := motion_exists (K := K) (fun p : J × J => W p.1 p.2)
    exact ⟨d,hc,Matrix.ext fun i j => hd (i,j)⟩
  · rw [isUnit_iff_ne_zero,show G = _ from rfl,← RingHom.map_det]
    exact (map_ne_zero_iff g (IsFractionRing.injective R E)).mpr (det_mvPolynomialX_ne_zero J K)

end
end TruthMines.Results.MatrixSubrank
