module

public import TruthMines.Core.MeasureTheory.GaugeTheory.SUNWeylIntegration.OrbitalIntegration
public import TruthMines.Core.NumberTheory.Transcendence.Shared.Compound
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-! # Characters of the actual exterior powers of SU(N)

The existing compound-matrix representation of the exterior quotient
gives the fundamental characters. The exact characteristic-polynomial
coefficient formula identifies them with the coefficients of the native
matrix characteristic polynomial.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open scoped BigOperators Matrix
open Finset Matrix
namespace TruthMines.Core.MeasureTheory.GaugeTheory.SUNWeylCharacter

open SUNWeylIntegration CompactGraph
open Set (powersetCard)
open TruthMines.Core.NumberTheory.Transcendence

variable {N : ℕ}

/-- The ordinary (not dimension-normalized or inverse) character of an
actual continuous finite unitary matrix representation. -/
def matrixCharacter {I : Type*} [Fintype I] [DecidableEq I]
    (ρ : SUN N →* Matrix.unitaryGroup I ℂ) (hρ : Continuous ρ) : C(SUN N,ℂ) :=
  ∑ i, finiteMatrixEntry ρ hρ i i

@[simp] theorem matrixCharacter_apply {I : Type*} [Fintype I] [DecidableEq I]
    (ρ : SUN N →* Matrix.unitaryGroup I ℂ) (hρ : Continuous ρ) (g : SUN N) :
    matrixCharacter ρ hρ g = (ρ g).val.trace := by
  simp only [matrixCharacter,ContinuousMap.sum_apply,Matrix.trace,Matrix.diag,finiteMatrixEntry]
  rfl

theorem matrixCharacter_central {I : Type*} [Fintype I] [DecidableEq I]
    (ρ : SUN N →* Matrix.unitaryGroup I ℂ) (hρ : Continuous ρ) :
    CompactHarmonic.IsCentral (matrixCharacter ρ hρ) := by
  rw [isCentral_iff_conj_apply]
  intro g v
  simp only [matrixCharacter_apply,map_mul,Submonoid.coe_mul]
  rw [Matrix.trace_mul_cycle]
  have h : (ρ v⁻¹).val * (ρ v).val = 1 := by
    have he : ρ v⁻¹ * ρ v = 1 := by rw [← map_mul,inv_mul_cancel,map_one]
    exact congrArg Subtype.val he
  rw [h,one_mul]

private theorem compound_conjTranspose (r : ℕ) (A : Matrix (Fin N) (Fin N) ℂ) :
    Aᴴ.compound r = (A.compound r)ᴴ := by
  change (A.transpose.map (starRingEnd ℂ)).compound r =
    (A.compound r).transpose.map (starRingEnd ℂ)
  rw [compound_map,compound_transpose]

/-- Exterior power of the standard special-unitary representation, in
the existing ordered-subset compound coordinates. -/
def exteriorRep (N r : ℕ) :
    SUN N →* Matrix.unitaryGroup (powersetCard (Fin N) r) ℂ where
  toFun g :=
    ⟨g.val.compound r, Matrix.mem_unitaryGroup_iff.mpr (by
      change g.val.compound r * (g.val.compound r)ᴴ = 1
      rw [← compound_conjTranspose,← compound_mul,
        show g.val*g.valᴴ = 1 from Matrix.mem_unitaryGroup_iff.mp
          (Matrix.mem_specialUnitaryGroup_iff.mp g.prop).1,compound_one])⟩
  map_one' := Subtype.ext (compound_one r)
  map_mul' g h := Subtype.ext (compound_mul r g.val h.val)

@[simp] theorem exteriorRep_apply (r : ℕ) (g : SUN N) :
    (exteriorRep N r g).val = g.val.compound r := rfl

theorem continuous_exteriorRep (N r : ℕ) : Continuous (exteriorRep N r) := by
  apply Continuous.subtype_mk
  apply continuous_matrix
  intro I J
  change Continuous (fun g : SUN N => (g.val.submatrix (enumSub I) (enumSub J)).det)
  apply Continuous.matrix_det
  apply continuous_matrix
  intro i j
  exact (continuous_apply (enumSub J j)).comp ((continuous_apply (enumSub I i)).comp continuous_subtype_val)

/-- Fundamental exterior character, including the trivial exterior
powers of degree zero and degree N. -/
def exteriorCharacter (N r : ℕ) : C(SUN N,ℂ) :=
  matrixCharacter (exteriorRep N r) (continuous_exteriorRep N r)

@[simp] theorem exteriorCharacter_apply (r : ℕ) (g : SUN N) :
    exteriorCharacter N r g = (g.val.compound r).trace := matrixCharacter_apply _ _ _

theorem exteriorCharacter_central (N r : ℕ) : CompactHarmonic.IsCentral (exteriorCharacter N r) :=
  matrixCharacter_central _ _

/-- The actual exterior character on the maximal torus is the
elementary symmetric function of its native eigenvalues. -/
theorem exteriorCharacter_torus (r : ℕ) (t : Torus N) :
    exteriorCharacter N r t.val = ∑ I : powersetCard (Fin N) r, ∏ i ∈ I.val, coord t i := by
  rw [exteriorCharacter_apply,matrix_eq_diagonal t,compound_diagonal,trace_diagonal]

private def powersetEquiv (N r : ℕ) : powersetCard (Fin N) r ≃
    {s : Finset (Fin N) // s ∈ (Finset.univ : Finset (Fin N)).powersetCard r} where
  toFun s := ⟨s.val,Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,s.prop⟩⟩
  invFun s := ⟨s.val,(Finset.mem_powersetCard.mp s.prop).2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The coefficient of degree N−r of the actual characteristic
polynomial is the signed trace of the rth exterior power. -/
theorem charpoly_coeff_exteriorCharacter (r : ℕ) (hr : r ≤ N) (g : SUN N) :
    g.val.charpoly.coeff (N-r) = (-1:ℂ)^r * exteriorCharacter N r g := by
  have he := Matrix.charpoly_coeff_eq_sum_minors g.val r (by simpa using hr)
  simp only [Fintype.card_fin] at he
  rw [he,exteriorCharacter_apply,Matrix.trace]
  congr 1
  rw [← Finset.sum_attach]
  symm
  apply Fintype.sum_equiv (powersetEquiv N r)
  intro I
  change (g.val.submatrix (enumSub I) (enumSub I)).det =
    (g.val.submatrix (Subtype.val : I.val → Fin N) (Subtype.val : I.val → Fin N)).det
  exact Matrix.det_submatrix_equiv_self (enumSubEquiv I) (g.val.submatrix (Subtype.val : I.val → Fin N) (Subtype.val : I.val → Fin N))

@[simp] theorem exteriorCharacter_one (N r : ℕ) :
    exteriorCharacter N r 1 = (N.choose r : ℂ) := by
  rw [exteriorCharacter_apply]
  change ((1 : Matrix (Fin N) (Fin N) ℂ).compound r).trace = _
  rw [compound_one,trace_one,← Nat.card_eq_fintype_card,Set.powersetCard.card,
    Nat.card_fin]

end TruthMines.Core.MeasureTheory.GaugeTheory.SUNWeylCharacter
