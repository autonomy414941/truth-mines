module

public import TruthMines.Results.JacobianIntermediate.Component
public import TruthMines.Results.JacobianConsecutive.Coordinates

/-!
# Choosing transverse coordinates on the polynomial ring
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.JacobianIntermediate

open JacobianConjecture TruthMines.Core.Algebra.PlanarJacobian TruthMines.Core.Algebra.PlanarJacobian.LaurentPolyY JacobianF11 JacobianDegreeColumn JacobianConsecutive JacobianDoubleGap

noncomputable section

variable {K : Type*} [Field K]

variable {P Q H F G E Z W T U V : MvPolynomial (Fin 2) K}
variable {m n d k : ℕ} {A B : Polynomial K} {z c : K}

private theorem sheared (t : K) (F : MvPolynomial (Fin 2) K) :
    ofPoly (toPoly (shearAut (-1) t (ofPoly F)))=shearAut (-1) t (ofPoly F) :=
  ofPoly_toPoly_of_isPolynomialSupport (reg_iff.mp
    ((reg_iff.mpr (isPolynomialSupport_ofPoly F)).shear (k:=-1) (by decide) t))

def tilt (t : K) : MvPolynomial (Fin 2) K →+* MvPolynomial (Fin 2) K where
  toFun F := toPoly (shearAut (-1) t (ofPoly F))
  map_one' := by apply ofPoly_injective;rw [sheared,map_one,map_one]
  map_zero' := by apply ofPoly_injective;rw [sheared,map_zero,map_zero]
  map_add' F G := by
    apply ofPoly_injective
    rw [sheared,map_add,map_add,map_add,sheared,sheared]
  map_mul' F G := by
    apply ofPoly_injective
    rw [sheared,map_mul,map_mul,map_mul,sheared,sheared]

/-- Shear followed by the coordinate interchange. -/
def beginChart (t : K) : MvPolynomial (Fin 2) K →+* LaurentPolyY K :=
  ofPoly.comp (swapPoly.comp (tilt t))

theorem beginChart_eq (t : K) (F : MvPolynomial (Fin 2) K) :
    beginChart t F=orient t (ofPoly F) := rfl

theorem beginChart_reg (t : K) (F : MvPolynomial (Fin 2) K) :
    Regular (beginChart t F) := reg_iff.mpr (isPolynomialSupport_ofPoly _)

theorem beginChart_C (t c : K) :
    beginChart t (MvPolynomial.C c)=C c := by
  rw [beginChart_eq,orient,ofPoly_C,shearAut_C,← ofPoly_C,toPoly_ofPoly,swapPoly_C,ofPoly_C]

theorem beginChart_inj (t : K) : Function.Injective (beginChart t) := by
  intro F G h
  have e := ofPoly_injective h
  have h' := congrArg swapPoly e
  change swapPoly (swapPoly (tilt t F))=swapPoly (swapPoly (tilt t G)) at h'
  rw [swapPoly_involutive,swapPoly_involutive] at h'
  have h'' := congrArg ofPoly h'
  change ofPoly (toPoly (shearAut (-1) t (ofPoly F)))=
    ofPoly (toPoly (shearAut (-1) t (ofPoly G))) at h''
  rw [sheared,sheared] at h''
  exact ofPoly_injective ((shearAut_bijective (-1) t).1 h'')

theorem positive_not_unit {F : LaurentPolyY K} (h : PureTop n F) (hn : 0<n) :
    ¬IsUnit F := by
  intro hu
  obtain ⟨G,hg⟩ := hu.exists_right_inv
  have hp : F*G≠0 := ne_zero_of_eq_one hg
  have he := (vWeight_and_leadForm_mul 0 1 (left_ne_zero_of_mul hp) (right_ne_zero_of_mul hp)).1
  have h₁ := (vWeight_and_leadForm_mul 0 1
    (one_ne_zero : (1:LaurentPolyY K)≠0) one_ne_zero).1
  rw [one_mul] at h₁
  rw [hg] at he
  have hj : G.coeff.support.Nonempty := by
    by_contra e
    apply right_ne_zero_of_mul hp
    rw [eq_sum_support G,Finset.not_nonempty_iff_eq_empty.mp e,Finset.sum_empty]
  obtain ⟨p,hp⟩ := hj
  have h₂ := weight_le_vWeight (ρ:=0) (σ:=1) hp
  have h₃ := weight_le_vWeight (ρ:=0) (σ:=1)
    (show (0,n)∈F.coeff.support from Finsupp.mem_support_iff.mpr h.tip)
  simp only [weight,zero_mul,one_mul,zero_add] at h₂ h₃
  omega

end
end TruthMines.JacobianIntermediate
