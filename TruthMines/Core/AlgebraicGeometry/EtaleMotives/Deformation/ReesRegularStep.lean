/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.Deformation.LinearModification
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.Deformation.NormalInitialNaturality
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.Deformation.Finiteness

/-! # Adjoining one normal direction to the extended Rees ring -/

open Polynomial
open scoped Polynomial LaurentPolynomial
@[expose] public noncomputable section
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
variable {R : Type u} [CommRing R] (J : Ideal R) (x : R)
local notation "K" => J ⊔ Ideal.span (singleton x : Set R)
local notation "uJ" => algebraMap R (extendedRees J) x
local notation "rel" => Polynomial.C (parameter J) * Polynomial.X - Polynomial.C uJ

def extendedReesIncl {I L : Ideal R} (h : I ≤ L) : extendedRees I →ₐ[R] extendedRees L :=
  Subalgebra.inclusion (fun _ hf n ↦ Ideal.pow_right_mono h n.toNat (hf n))

def extendedDirection (I : Ideal R) (a : I) : extendedRees I :=
  positiveEmbedding I ⟨Polynomial.monomial 1 a.val,reesAlgebra.monomial_mem.mpr (by simp)⟩

theorem extendedDirection_val (I : Ideal R) (a : I) :
    (extendedDirection I a).val = LaurentPolynomial.C a.val * LaurentPolynomial.T 1 :=
  Polynomial.toLaurent_C_mul_T 1 a.val

def newDirection : extendedRees K :=
  extendedDirection K ⟨x,(le_sup_right : Ideal.span (singleton x : Set R) ≤ K) (Ideal.subset_span (Set.mem_singleton x))⟩

theorem newDirection_times_parameter :
    newDirection J x * extendedReesIncl (show J ≤ K from le_sup_left) (parameter J) =
      algebraMap R (extendedRees K) x := by
  apply Subtype.ext
  change (newDirection J x).val * LaurentPolynomial.T (-1) = LaurentPolynomial.C x
  rw [newDirection,extendedDirection_val,LaurentPolynomial.mul_T_assoc]
  simp

def stepReesMap : AdjoinRoot rel →+* extendedRees K :=
  AdjoinRoot.lift (extendedReesIncl (show J ≤ K from le_sup_left)).toRingHom (newDirection J x) (by
    simp only [Polynomial.eval₂_sub,Polynomial.eval₂_mul,Polynomial.eval₂_C,Polynomial.eval₂_X,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe,AlgHom.commutes,sub_eq_zero]
    exact (mul_comm _ _).trans (newDirection_times_parameter J x))

@[simp] theorem stepReesMap_of (a : extendedRees J) :
    stepReesMap J x (AdjoinRoot.of rel a) = extendedReesIncl (show J ≤ K from le_sup_left) a := AdjoinRoot.lift_of ..

@[simp] theorem stepReesMap_root :
    stepReesMap J x (AdjoinRoot.root rel) = newDirection J x := AdjoinRoot.lift_root ..

theorem stepReesMap_surjective : Function.Surjective (stepReesMap J x) := by
  let P : Subalgebra R (extendedRees K) :=
    { (stepReesMap J x).range with
      algebraMap_mem' := fun r ↦ ⟨AdjoinRoot.of rel (algebraMap R _ r),by
        rw [stepReesMap_of,AlgHom.commutes]⟩ }
  have ho (a : extendedRees J) : extendedReesIncl (show J ≤ K from le_sup_left) a ∈ P :=
    ⟨AdjoinRoot.of rel a,stepReesMap_of J x a⟩
  have hnew : newDirection J x ∈ P := ⟨AdjoinRoot.root rel,stepReesMap_root J x⟩
  let B := (P.comap (positiveEmbedding K)).map (reesAlgebra K).val
  have h : reesAlgebra K ≤ B := by
    rw [← adjoin_monomial_eq_reesAlgebra]
    apply Algebra.adjoin_le
    rintro _ ⟨a,ha,rfl⟩
    refine ⟨⟨Polynomial.monomial 1 a,reesAlgebra.monomial_mem.mpr (by simpa using ha)⟩,?_,rfl⟩
    change extendedDirection K ⟨a,ha⟩ ∈ P
    obtain ⟨b,hb,c,hc,hea⟩ := Submodule.mem_sup.mp ha
    obtain ⟨s,hs⟩ := Ideal.mem_span_singleton.mp hc
    have e : extendedDirection K ⟨a,ha⟩ =
        extendedReesIncl (show J ≤ K from le_sup_left) (extendedDirection J ⟨b,hb⟩) +
          algebraMap R _ s * newDirection J x := by
      apply Subtype.ext
      change (extendedDirection K ⟨a,ha⟩).val =
        (extendedDirection J ⟨b,hb⟩).val + LaurentPolynomial.C s * (newDirection J x).val
      rw [newDirection,extendedDirection_val,extendedDirection_val,extendedDirection_val]
      simp only
      rw [← hea,hs,map_add,map_mul]
      ring
    rw [e]
    exact P.add_mem (ho _) (P.mul_mem (P.algebraMap_mem s) hnew)
  have hpos (p : reesAlgebra K) : positiveEmbedding K p ∈ P := by
    obtain ⟨q,hq,eq⟩ := h p.property
    exact (Subtype.ext eq : q = p) ▸ hq
  have ht : parameter K ∈ P := ho (parameter J)
  intro z
  obtain ⟨p,rfl⟩ := reesParameter_surjective K z
  change Polynomial.eval₂ _ _ p ∈ P
  induction p using Polynomial.induction_on' with
  | add a b ha hb =>
    rw [Polynomial.eval₂_add]; exact P.add_mem ha hb
  | monomial n a =>
    rw [Polynomial.eval₂_monomial]; exact P.mul_mem (hpos a) (P.pow_mem ht n)

theorem parameter_regular (I : Ideal R) : IsRegular (parameter I) := by
  apply (Commute.isRegular_iff (fun b ↦ mul_comm _ b)).mpr
  intro a b hab
  exact Subtype.ext ((LaurentPolynomial.isUnit_T (-1)).isRegular.left
    (congrArg (fun z : extendedRees I ↦ z.val) hab))

theorem stepReesMap_injective (h : IsRegular (algebraMap R (normalRing J) x)) :
    Function.Injective (stepReesMap J x) := by
  apply modification_map_injective (parameter J) uJ (parameter_regular J) _ (stepReesMap J x)
  · intro a b hab
    exact Subtype.ext (congrArg (fun z : extendedRees K ↦ z.val)
      (show extendedReesIncl (show J ≤ K from le_sup_left) a = extendedReesIncl (show J ≤ K from le_sup_left) b by
        simpa only [RingHom.comp_apply,stepReesMap_of] using hab))
  · apply (Commute.isRegular_iff (fun b ↦ mul_comm _ b)).mpr
    intro a b hab
    let e := (normalConeSpecialFiber J).symm
    have he : e (Ideal.Quotient.mk _ uJ) = algebraMap R (normalRing J) x := specialize_constant J x
    exact e.injective (h.left (by simpa only [map_mul,he] using congrArg e hab))

def stepReesEquiv (h : IsRegular (algebraMap R (normalRing J) x)) :
    AdjoinRoot rel ≃+* extendedRees K :=
  RingEquiv.ofBijective (stepReesMap J x) ⟨stepReesMap_injective J x h,stepReesMap_surjective J x⟩

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation