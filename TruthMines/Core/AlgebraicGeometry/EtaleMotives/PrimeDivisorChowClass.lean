module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.PrimeDivisorIdealFrames
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalPicardChow

/-! # Class of the prime-divisor ideal line
The ideal sheaf, rather than its dual, has divisor equal to the
negative prime cycle. A dense frame of value one and a local
equation at the height-one point give the exact sign. This supplies
the genuine inverse generators for the Picard--Chow comparison. -/
@[expose] public section
open _root_.AlgebraicGeometry CategoryTheory TopologicalSpace Opposite Order IsLocalRing WithZero
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.ChowPush
noncomputable section
universe u
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.PicardChow
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {X : Scheme.{u}} [IsIntegral X] [_root_.AlgebraicGeometry.IsNoetherian X]

theorem generic_coheight_zero : coheight (genericPoint X) = 0 := by
  apply Order.coheight_eq_zero.mpr
  intro x _
  exact Scheme.le_iff_specializes.mpr ((genericPoint_spec X).specializes (Set.mem_univ x))

theorem heightOne_specializes_heightOne {y z : X} (hy : coheight y = 1)
    (hz : coheight z = 1) (h : y ⤳ z) : z = y := by
  by_contra hn
  have hlt : z < y := lt_of_le_not_ge (Scheme.le_iff_specializes.mpr h)
    (fun hr => hn ((Scheme.le_iff_specializes.mp hr).antisymm h).eq)
  have H := Order.coheight_add_one_le hlt
  rw [hy,hz] at H
  norm_num at H

def divisorComplement (y : X) : X.Opens :=
  ⟨(closure ({y} : Set X))ᶜ,isClosed_closure.isOpen_compl⟩

theorem not_mem_divisorComplement (y : X) : y ∉ divisorComplement y :=
  fun h => h (subset_closure (Set.mem_singleton _))

theorem generic_mem_divisorComplement {y : X} (hy : coheight y = 1) :
    genericPoint X ∈ divisorComplement y := by
  intro h
  have H := specializes_iff_mem_closure.mpr h
  have he : y = genericPoint X :=
    (((genericPoint_spec X).specializes (Set.mem_univ y)).antisymm H).eq.symm
  rw [he,generic_coheight_zero] at hy
  norm_num at hy

/-- Away from its support the ideal has the dense frame with value one. -/
def primeIdealDenseFrame (y : X) (hy : coheight y = 1) :
    RationalFrame (primeDivisorIdealModule y) :=
  ⟨divisorComplement y,⟨⟨genericPoint X,generic_mem_divisorComplement hy⟩⟩,
    pointIdealFrameAway y _ (not_mem_divisorComplement y)⟩

theorem primeEquation_order_one
    (hUF : ∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x))
    {U : X.Opens} (hU : IsAffineOpen U) [Nonempty U] (y : X) (hy : coheight y = 1)
    (hyU : y ∈ U) (a : Γ(X,U)) (ha : a ≠ 0)
    (he : (hU.primeIdealOf ⟨y,hyU⟩).asIdeal = Ideal.span {a}) :
    X.ord (X.germToFunctionField U a) y = 1 := by
  let S := X.presheaf.stalk y
  letI : UniqueFactorizationMonoid S := hUF y
  letI : IsIntegrallyClosed S := inferInstance
  have hdim : ringKrullDim S = 1 := by rw [ringKrullDim_stalk_eq_coheight,hy]; rfl
  letI : IsDiscreteValuationRing S := discreteValuationRing_of_normal_dim_one S hdim
  letI : Algebra Γ(X,U) S := TopCat.Presheaf.algebra_section_stalk X.presheaf ⟨y,hyU⟩
  letI : IsLocalization.AtPrime S (hU.primeIdealOf ⟨y,hyU⟩).asIdeal :=
    hU.isLocalization_stalk ⟨y,hyU⟩
  let b := X.presheaf.germ U y hyU a
  have hb : b ≠ 0 := fun hz => ha ((germ_injective_of_isIntegral X y hyU) (hz.trans (map_zero _).symm))
  have hJ : Ideal.span {b} = maximalIdeal S := by
    have H := IsLocalization.AtPrime.map_eq_maximalIdeal (hU.primeIdealOf ⟨y,hyU⟩).asIdeal S
    rw [he,Ideal.map_span,Set.image_singleton] at H
    exact H
  have hi : Irreducible b := Ideal.irreducible_of_isMaximal_span_singleton hb (hJ ▸ maximalIdeal.isMaximal S)
  have hf : X.germToFunctionField U a ≠ 0 := (map_ne_zero_iff _ (X.germToFunctionField_injective U)).2 ha
  apply (X.ord_eq_iff hy hf).2
  change Ring.ordFrac S (X.germToFunctionField U a) = _
  rw [← X.algebraMap_germ_eq_germToFunctionField hyU]
  exact Ring.ordFrac_irreducible hi

theorem denseFrame_equation_ratio (y : X) (hy : coheight y = 1)
    {U : X.Opens} (hU : IsAffineOpen U) [Nonempty U] (hyU : y ∈ U) (a : Γ(X,U)) (ha : a ≠ 0)
    (he : (hU.primeIdealOf ⟨y,hyU⟩).asIdeal = Ideal.span {a}) :
    let b : RationalFrame (primeDivisorIdealModule y) :=
      ⟨U,⟨⟨y,hyU⟩⟩,primeDivisorFrameOfAffinePrincipal hU y hyU a ha he⟩
    (rationalFrameRatio (primeIdealDenseFrame y hy) b).val = X.germToFunctionField U a := by
  let b : RationalFrame (primeDivisorIdealModule y) :=
    ⟨U,⟨⟨y,hyU⟩⟩,primeDivisorFrameOfAffinePrincipal hU y hyU a ha he⟩
  let c := primeIdealDenseFrame y hy
  let W := c.U ⊓ b.U
  letI : Nonempty U := ⟨⟨y,hyU⟩⟩
  letI : Nonempty W := ⟨⟨genericPoint X,nonemptyPointGenericOpen c.U c.nonempty,
    nonemptyPointGenericOpen b.U b.nonempty⟩⟩
  change (rationalFrameRatio c b).val = _
  rw [rationalFrameRatio_on c b W inferInstance inf_le_left inf_le_right]
  have H := basisTransitionUnit_spec (openFrameEquiv c.frame (show W ≤ c.U from inf_le_left))
    (openFrameEquiv b.frame (show W ≤ b.U from inf_le_right))
  have H' := congrArg Subtype.val H
  change (X.presheaf.map (homOfLE (show W ≤ c.U from inf_le_left)).op 1) *
      (openFrameTransition c.frame b.frame inf_le_left inf_le_right).val =
    (X.presheaf.map (homOfLE (show W ≤ b.U from inf_le_right)).op a) * 1 at H'
  rw [map_one,one_mul,mul_one] at H'
  change X.germToFunctionField W (openFrameTransition c.frame b.frame inf_le_left inf_le_right).val = _
  rw [H']
  exact X.presheaf.germ_res_apply (homOfLE inf_le_right) (genericPoint X)
    (nonemptyPointGenericOpen W inferInstance) a

theorem rationalFrameRatio_self' {M : X.Modules} (b : RationalFrame M) :
    rationalFrameRatio b b = 1 := by
  exact mul_left_cancel (a := rationalFrameRatio b b) ((rationalFrameRatio_mul b b b).trans (mul_one _).symm)

/-- The actual divisor of the dense frame is minus the reduced
prime divisor, with coefficient one at its generic point. -/
theorem primeIdeal_denseFrame_cycle
    (hUF : ∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x))
    (y : X) (hy : coheight y = 1) :
    cartierWeilCycle X (frameSectionCartier (primeDivisorIdeal_rankOne hUF y hy)
      (primeIdealDenseFrame y hy)) = -pointBasisOne X y := by
  classical
  let hM := primeDivisorIdeal_rankOne hUF y hy
  let c := primeIdealDenseFrame y hy
  ext z
  by_cases hz : z = y
  · subst z
    obtain ⟨U,hU,_,hyU,a,ha,he⟩ := primeDivisor_affineEquation hUF hy (specializes_refl y)
    let b : RationalFrame (primeDivisorIdealModule y) :=
      ⟨U,⟨⟨y,hyU⟩⟩,primeDivisorFrameOfAffinePrincipal hU y hyU a ha he⟩
    letI : Nonempty U := ⟨⟨y,hyU⟩⟩
    have hr : (rationalFrameRatio c b).val = X.germToFunctionField U a :=
      denseFrame_equation_ratio y hy hU hyU a ha he
    have ho : X.ord (rationalFrameRatio c b).val y = 1 := hr ▸ primeEquation_order_one hUF hU y hy hyU a ha he
    have H := rationalFrameRatio_mul c b c
    rw [rationalFrameRatio_self'] at H
    have H' := congrArg (fun q : X.functionFieldˣ => X.ord q.val y) H
    rw [Units.val_mul, X.ord_mul (rationalFrameRatio c b).ne_zero
      (rationalFrameRatio b c).ne_zero,ho] at H'
    have h1 := X.ord_mul (x := y) (f := 1) (g := 1) one_ne_zero one_ne_zero
    rw [mul_one] at h1
    change 1 + X.ord (rationalFrameRatio b c).val y = X.ord 1 y at H'
    change cartierOrder X (frameSectionCartier hM c) y = _
    rw [cartierOrder, frameSectionCartier_eval hM b c hyU, cartierGermOrder_principal]
    rw [show (-pointBasisOne X y : AlgebraicCycle X ℤ) y = -1 by simp [pointBasisOne_apply]]
    omega
  · by_cases hcod : coheight z = 1
    · have hzC : z ∈ c.U := by
        intro H
        exact hz (heightOne_specializes_heightOne hy hcod (specializes_iff_mem_closure.mpr H))
      change cartierOrder X (frameSectionCartier hM c) z = _
      rw [cartierOrder, frameSectionCartier_eval hM c c hzC,
        rationalFrameRatio_self',map_one,map_one]
      simp [pointBasisOne_apply,Ne.symm hz]
    · obtain ⟨U,hu,q,hq⟩ := cartierOrder_local X (frameSectionCartier hM c) z
      change cartierOrder X (frameSectionCartier hM c) z = _
      rw [hq z hu, X.ord_eq_zero_of_coheight_neq_one hcod]
      simp [pointBasisOne_apply,Ne.symm hz]

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.PicardChow
