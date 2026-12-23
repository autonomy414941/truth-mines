import CasselsWeierstrassProductSwapScratch
import CasselsWeierstrassRationalAngularScratch

set_option autoImplicit false
noncomputable section

namespace CasselsWeierstrassProductInvolutionScratch

open WeierstrassCurve Affine Polynomial
open CasselsWeierstrassProductFieldScratch CasselsWeierstrassGenericPointScratch
open CasselsWeierstrassProductSwapScratch CasselsWeierstrassRationalAngularScratch

attribute [local instance] baseProductAlg

variable {F : Type} [Field F] (W : WeierstrassCurve.Affine F)
local notation "L" => Affine.FunctionField W
local notation "M" => Affine.FunctionField (W.baseChange (Affine.FunctionField W))

private def SwapTarget : Type := M

private instance targetField : Field (SwapTarget W) := inferInstanceAs (Field M)

private instance targetAlgebra : Algebra L (SwapTarget W) :=
  (show L →+* SwapTarget W from (firstFactor W).toRingHom).toAlgebra

private def targetInclude : M →+* SwapTarget W := RingHom.id M
private def targetForget : SwapTarget W →+* M := RingHom.id M

private def secondX : SwapTarget W := targetInclude W (secondFactor W (genericX W))
private def secondY : SwapTarget W := targetInclude W (secondFactor W (genericY W))

private theorem secondPoint_satisfies_first_model :
    ((W.baseChange L).baseChange (SwapTarget W)).Equation (secondX W) (secondY W) := by
  let f : L →+* SwapTarget W := (targetInclude W).comp (secondFactor W).toRingHom
  let i := algebraMap F L
  have hf : f.comp i = (algebraMap L (SwapTarget W)).comp i := by
    apply RingHom.ext
    intro a
    exact ((secondFactor W).commutes a).trans ((firstFactor W).commutes a).symm
  have he : (W.baseChange L).map f = (W.baseChange L).baseChange (SwapTarget W) :=
    congrArg (fun (g : F →+* SwapTarget W) => W.map g) hf
  rw [← he]
  exact (generic_equation W).map f

private theorem targetSecondX_transcendental : Transcendental L (secondX W) :=
  second_abscissa_transcendental_over_first_factor W

private def swapEvaluation : M →ₐ[L] SwapTarget W :=
  rationalEvaluation (W.baseChange L) (secondX W) (secondY W)
    (secondPoint_satisfies_first_model W) (targetSecondX_transcendental W)

private def rawProductSwap : M →+* M :=
  (targetForget W).comp (swapEvaluation W).toRingHom

private theorem rawProductSwap_second (a : L) :
    rawProductSwap W (secondFactor W a) = firstFactor W a := by
  change targetForget W (swapEvaluation W (algebraMap L M a)) = _
  rw [(swapEvaluation W).commutes a]
  rfl

def productSwapHom : M →ₐ[F] M where
  toRingHom := rawProductSwap W
  commutes' a := (rawProductSwap_second W (algebraMap F L a)).trans ((firstFactor W).commutes a)

private theorem productSwap_first_X :
    productSwapHom W (firstFactor W (genericX W)) = secondFactor W (genericX W) := by
  rw [firstFactor_X]
  change targetForget W (swapEvaluation W (genericX (W.baseChange L))) = _
  unfold swapEvaluation
  rw [rationalEvaluation_genericX]
  rfl

private theorem productSwap_first_Y :
    productSwapHom W (firstFactor W (genericY W)) = secondFactor W (genericY W) := by
  rw [firstFactor_Y]
  change targetForget W (swapEvaluation W (genericY (W.baseChange L))) = _
  unfold swapEvaluation
  rw [rationalEvaluation_genericY]
  rfl

theorem productSwap_first (a : L) :
    productSwapHom W (firstFactor W a) = secondFactor W a := by
  let S : L →ₐ[F] M := (productSwapHom W).comp (firstFactor W)
  have he : S = secondFactor W := rationalHom_ext W (productSwap_first_X W) (productSwap_first_Y W)
  change S a = secondFactor W a
  rw [he]

theorem productSwap_second (a : L) :
    productSwapHom W (secondFactor W a) = firstFactor W a :=
  rawProductSwap_second W a

theorem productSwap_involutive : Function.Involutive (productSwapHom W) := by
  let s := productSwapHom W
  let r : M →ₐ[L] M :=
    { toRingHom := s.toRingHom.comp s.toRingHom
      commutes' a := by
        change s (s (secondFactor W a)) = secondFactor W a
        exact (congrArg s (productSwap_second W a)).trans (productSwap_first W a) }
  have hx : r (genericX (W.baseChange L)) = genericX (W.baseChange L) := by
    change s (s (genericX (W.baseChange L))) = _
    rw [← firstFactor_X W,productSwap_first,productSwap_second]
  have hy : r (genericY (W.baseChange L)) = genericY (W.baseChange L) := by
    change s (s (genericY (W.baseChange L))) = _
    rw [← firstFactor_Y W,productSwap_first,productSwap_second]
  have h : r = AlgHom.id L M := rationalHom_ext (W.baseChange L) hx hy
  exact fun a => congrArg (fun e : M →ₐ[L] M => e a) h

/-- The two projections on the genuine iterated function field
are exchanged by an involutive base-field automorphism. -/
def productSwap : M ≃ₐ[F] M :=
  AlgEquiv.ofAlgHom (productSwapHom W) (productSwapHom W)
    (AlgHom.ext (productSwap_involutive W)) (AlgHom.ext (productSwap_involutive W))

/-- A function of only the first point that also depends only on
the second point is constant, as actual units in the product field. -/
theorem product_factor_intersection [CharZero F] [W.IsElliptic] (u v : Lˣ)
    (h : Units.map (firstFactor W).toMonoidHom u = Units.map (secondFactor W).toMonoidHom v) :
    ∃ c : Fˣ, Units.map (algebraMap F L).toMonoidHom c = u ∧
      Units.map (algebraMap F L).toMonoidHom c = v := by
  letI : CharZero L := (RingHom.charZero_iff (algebraMap F L).injective).mp inferInstance
  let c := coefficient W u
  have h₀ : coefficient W (Units.map (firstFactor W).toMonoidHom u) =
      Units.map (algebraMap F L).toMonoidHom c :=
    coefficient_natural W (Algebra.ofId F L) u
  have h₁ : coefficient W (Units.map (secondFactor W).toMonoidHom v) = v :=
    coefficient_constant W v
  have hv := (h₀.symm.trans (congrArg (coefficient W) h)).trans h₁
  refine ⟨c,?_,hv⟩
  apply (Units.map_injective (firstFactor W).injective)
  rw [h,← hv]
  apply Units.ext
  exact (firstFactor W).commutes c.val

#print axioms productSwap_involutive
#print axioms product_factor_intersection

end CasselsWeierstrassProductInvolutionScratch
