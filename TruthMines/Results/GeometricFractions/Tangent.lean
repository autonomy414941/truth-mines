module

public import TruthMines.Results.GeometricFractions.Projective
public import TruthMines.Results.GeometricFractions.Regular
public import Mathlib.Algebra.DualNumber

/-!
# Tangent calculation for the projective substitution

Perturb the input to a unimodular fractional linear transformation by
its denominator squared times a square-zero infinitesimal. Its output
changes by precisely the infinitesimal.
-/

@[expose] public section
noncomputable section

namespace TruthMines.GeometricFractions

open Filter Finset
open scoped Polynomial PowerSeries
open scoped Classical Topology

open MvPolynomial TrivSqZeroExt
variable {R S I : Type} [CommRing R] [CommRing S]

private def liftPoint (v : I → S) (i : I) (z : S) (j : I) : TrivSqZeroExt S S :=
  ⟨v j, if j = i then z else 0⟩

private theorem first_order (f : R →+* S) (v : I → S) (i : I) (z : S)
    (P : MvPolynomial I R) :
    eval₂Hom ((inlHom S S).comp f) (liftPoint v i z) P =
      (⟨eval₂Hom f v P,z * eval₂Hom f v (pderiv i P)⟩ : TrivSqZeroExt S S) := by
  induction P using MvPolynomial.induction_on with
  | C a => apply TrivSqZeroExt.ext <;> simp
  | add p q hp hq =>
    rw [map_add,hp,hq]
    rw [map_add,map_add,map_add,mul_add]
    rfl
  | mul_X p j hp =>
    rw [map_mul,hp,eval₂Hom_X']
    apply TrivSqZeroExt.ext
    · rw [map_mul,eval₂Hom_X']
      rfl
    · change eval₂Hom f v p * (if j = i then z else 0) +
        z * eval₂Hom f v (pderiv i p) * v j = z * eval₂Hom f v (pderiv i (p * X j))
      by_cases h : j = i
      · subst j
        simp
        ring
      · simp [h,pderiv_X_of_ne h]
        ring

private theorem tangent (f : R →+* S) (A : Frame R) (v w z : S)
    (hu : (A.map f).det = 1) (hv : (A.map f).low v * w = (A.map f).high v) :
    let B := A.map ((inlHom S S).comp f)
    B.low ⟨v,(A.map f).low v ^ 2 * z⟩ * ⟨w,z⟩ = B.high ⟨v,(A.map f).low v ^ 2 * z⟩ := by
  have he : (A.map f).low v * (f A.e - f A.b * w) = 1 := by
    simp only [Frame.low,Frame.high,Frame.det,Frame.map] at *
    linear_combination hu - f A.b * hv
  apply TrivSqZeroExt.ext
  · exact hv
  · let L := (A.map f).low v
    change L*z + (0 + (f A.b * (L^2*z) + 0*v))*w = 0 + (f A.e * (L^2*z) + 0*v)
    dsimp [L,Frame.low,Frame.map] at he ⊢
    linear_combination - (f A.a + f A.b * v) * z * he

theorem partial_pull [Fintype I] (f : R →+* S) (A : I → Frame R) (v w : I → S)
    (hu : ∀ i, ((A i).map f).det = 1)
    (hv : ∀ i, ((A i).map f).low (v i) * w i = ((A i).map f).high (v i))
    {d : I → ℕ} {P : MvPolynomial I R} (hp : InBox d P) (he : eval₂Hom f w P = 0)
    (i : I) :
    ((A i).map f).low (v i) ^ 2 * eval₂Hom f v (pderiv i (pull d A P)) =
      (∏ j, ((A j).map f).low (v j) ^ d j) * eval₂Hom f w (pderiv i P) := by
  let L j := ((A j).map f).low (v j)
  let g := (inlHom S S).comp f
  let x := liftPoint v i (L i ^ 2)
  have he' (j : I) :
      ((A j).map g).low (x j) * liftPoint w i 1 j = ((A j).map g).high (x j) := by
    by_cases h : j = i
    · subst j
      simpa only [x,L,g,mul_one,liftPoint,ite_true] using tangent f (A i) (v i) (w i) 1 (hu i) (hv i)
    · simpa only [x,L,g,mul_zero,liftPoint,h,ite_false] using tangent f (A j) (v j) (w j) 0 (hu j) (hv j)
  have h := eval_pull g A x (liftPoint w i 1) he' hp
  unfold g x at h
  rw [first_order,first_order,he,one_mul] at h
  have hh := congrArg TrivSqZeroExt.snd h
  let z := ∏ j, ((A j).map g).low (x j) ^ d j
  have hz : z.fst = ∏ j, L j ^ d j := by
    change fstHom S S S z = _
    unfold z
    rw [map_prod]
    refine prod_congr rfl fun j _ => ?_
    rw [map_pow]
    rfl
  change L i ^ 2 * eval₂Hom f v _ = z.fst * eval₂Hom f w _ + z.snd * 0 at hh
  rwa [hz,mul_zero,add_zero] at hh

end TruthMines.GeometricFractions
