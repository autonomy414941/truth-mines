module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.LFunction.CyclotomicCoordinate
import Mathlib.Data.ZMod.Units
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap

/-!
# Iwasawa coordinates and Amice Mellin transforms on `ℤ_[p]ˣ`

Translating the principal-unit cyclotomic coordinate `x ↦ γ^x` to each finite residue
coset in `(ZMod (p ^ depth p))ˣ` (`depth p = 1` for odd `p`, `depth 2 = 2`) decomposes
`ℤ_[p]ˣ` into finitely many clopen copies of `ℤ_[p]` (`residueHomeomorph`,
`compactSpace_units`). Transporting an arbitrary `p`-adic measure `μ : D(ℤ_[p]ˣ, R)`
onto each residue chart (`residueMeasure`) yields the convergent Amice power-series
expansion of the Mellin transform of `μ` at every continuous multiplicative character
`κ : ℤ_[p]ˣ →* R` into a complete nonarchimedean normed `ℤ_[p]`-algebra `R`
(`hasSum_residueAmice`, `mellin_eq_sum_residueAmice`).

## References

* B. Mazur, J. Tate, and J. Teitelbaum, *On p-adic analogues of the conjectures of
  Birch and Swinnerton-Dyer*, Invent. Math. 84 (1986), §§I.11–I.13.
* L. C. Washington, *Introduction to Cyclotomic Fields*, 2nd ed., GTM 83, Springer (1997),
  §§7.1, 12.1.
* Y. Amice, *Interpolation p-adique*, Bull. Soc. Math. France 92 (1964), 117–180.
* P. Colmez, *Fonctions d'une variable p-adique*, Astérisque 330 (2010), §II.2.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open Filter Set
open scoped Topology

namespace TruthMines.Core.NumberTheory.EllipticArithmetic.CyclotomicCoordinate

variable (p : ℕ) [Fact p.Prime]

/-- Residue labels for the cosets of the standard principal subgroup. -/
abbrev ResidueUnits := (ZMod (p ^ depth p))ˣ

/-- Ordinary reduction of units at the cyclotomic depth. -/
abbrev unitReduction : ℤ_[p]ˣ →* ResidueUnits p :=
  Units.map (PadicInt.toZModPow (p := p) (depth p)).toMonoidHom

private instance residueNeZero : NeZero (p^depth p) :=
  ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩

private theorem representative_isUnit (a : ResidueUnits p) :
    IsUnit (((a : ZMod (p^depth p)).val : ℕ) : ℤ_[p]) := by
  apply PadicInt.isUnit_iff.mpr
  apply PadicInt.norm_natCast_eq_one_iff.mpr
  rw [(Fact.out : p.Prime).coprime_iff_not_dvd]
  apply (ZMod.isUnit_natCast_iff_not_dvd_pow (Fact.out : p.Prime) (depth_pos p)).mp
  simpa only [ZMod.natCast_zmod_val] using a.isUnit

/-- The least natural representative gives a section of unit reduction as a map of sets. -/
@[no_expose] def representative (a : ResidueUnits p) : ℤ_[p]ˣ :=
  (representative_isUnit p a).unit

@[simp] theorem representative_val (a : ResidueUnits p) :
    ((representative p a : ℤ_[p]ˣ) : ℤ_[p]) = ((a : ZMod (p^depth p)).val : ℕ) := by
  unfold representative
  exact IsUnit.unit_spec _

@[simp] theorem unitReduction_representative (a : ResidueUnits p) :
    unitReduction p (representative p a) = a := by
  apply Units.ext
  change PadicInt.toZModPow (depth p) ((representative p a : ℤ_[p]ˣ) : ℤ_[p]) = _
  rw [representative_val, map_natCast, ZMod.natCast_zmod_val]

/-- A unit coset indexed by its own finite reduction. -/
def residueFiber (a : ResidueUnits p) : Set ℤ_[p]ˣ := {u | unitReduction p u = a}

theorem residueFiber_mem_iff (a : ResidueUnits p) (u : ℤ_[p]ˣ) :
    u ∈ residueFiber p a ↔ ‖(u : ℤ_[p]) - (representative p a : ℤ_[p])‖ ≤
      (p : ℝ) ^ (-(depth p : ℤ)) := by
  rw [PadicInt.norm_le_pow_iff_mem_span_pow, ← PadicInt.ker_toZModPow, RingHom.mem_ker,
    map_sub, sub_eq_zero]
  have hr := congrArg Units.val (unitReduction_representative p a)
  change PadicInt.toZModPow (depth p) (representative p a : ℤ_[p]) = _ at hr
  rw [hr]
  exact ⟨fun h ↦ congrArg Units.val h, fun h ↦ Units.ext h⟩

theorem isClopen_residueFiber (a : ResidueUnits p) : IsClopen (residueFiber p a) := by
  have hclosed : residueFiber p a = {u : ℤ_[p]ˣ |
    ‖(u : ℤ_[p]) - (representative p a : ℤ_[p])‖ ≤ (p : ℝ) ^ (-(depth p : ℤ))} :=
    Set.ext (residueFiber_mem_iff p a)
  have hopen : residueFiber p a = {u : ℤ_[p]ˣ |
    ‖(u : ℤ_[p]) - (representative p a : ℤ_[p])‖ < (p : ℝ) ^ (-(depth p : ℤ) + 1)} := by
    ext u
    rw [residueFiber_mem_iff, Set.mem_ofPred_eq, PadicInt.norm_le_pow_iff_norm_lt_pow_add_one]
  exact ⟨hclosed ▸ (isClosed_le (by fun_prop) continuous_const),
    hopen ▸ (isOpen_lt (by fun_prop) continuous_const)⟩

private theorem translate_mem (a : ResidueUnits p) (x : principalUnits p) :
    representative p a * x.val ∈ residueFiber p a := by
  have hx : unitReduction p x.val = 1 := x.property
  change unitReduction p (representative p a * x.val) = a
  rw [map_mul, unitReduction_representative, hx, mul_one]

private theorem divide_mem (a : ResidueUnits p) (u : residueFiber p a) :
    (representative p a)⁻¹ * u.val ∈ principalUnits p := by
  have hu : unitReduction p u.val = a := u.property
  change unitReduction p ((representative p a)⁻¹ * u.val) = 1
  rw [map_mul, map_inv, unitReduction_representative, hu, inv_mul_cancel]

/-- Translate principal units onto the specified residue coset, with continuous inverse. -/
@[no_expose] def translateResidue (a : ResidueUnits p) :
    principalUnits p ≃ₜ residueFiber p a where
  toFun x := ⟨representative p a * x.val,translate_mem p a x⟩
  invFun u := ⟨(representative p a)⁻¹ * u.val,divide_mem p a u⟩
  left_inv _ := Subtype.ext (inv_mul_cancel_left _ _)
  right_inv _ := Subtype.ext (mul_inv_cancel_left _ _)
  continuous_toFun := (continuous_const.mul continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_const.mul continuous_subtype_val).subtype_mk _

/-- The Iwasawa parameterization x ↦ âγˣ on the specified unit coset. -/
@[no_expose] def residueHomeomorph (a : ResidueUnits p) : ℤ_[p] ≃ₜ residueFiber p a :=
  (show ℤ_[p] ≃ₜ Multiplicative ℤ_[p] from Homeomorph.refl _).trans
    ((principalHomeomorph p).trans (translateResidue p a))

@[simp] theorem residueHomeomorph_val (a : ResidueUnits p) (x : ℤ_[p]) :
    (residueHomeomorph p a x).val = representative p a * generatorUnit p x := by
  unfold residueHomeomorph
  rw [Homeomorph.trans_apply, Homeomorph.trans_apply]
  change representative p a * (principalHomeomorph p (Multiplicative.ofAdd x)).val = _
  rw [principalHomeomorph_val]
  rfl


/-- The clopen residue charts are a finite compact cover of the unit group. -/
theorem compactSpace_units : CompactSpace ℤ_[p]ˣ := by
  have hc : (⋃ a : ResidueUnits p, residueFiber p a) = univ := by
    ext u
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    exact ⟨unitReduction p u, rfl⟩
  refine ⟨hc ▸ isCompact_iUnion (fun a : ResidueUnits p ↦ ?_)⟩
  exact isCompact_iff_compactSpace.mpr (residueHomeomorph p a).compactSpace

section Mellin

open scoped AbstractMeasure PowerSeries BigOperators

variable {R : Type*} [NormedCommRing R]

/-- Transport a test function to one residue coset and extend by zero. -/
@[no_expose] def residueTest (a : ResidueUnits p) (f : C(ℤ_[p], R)) : C(ℤ_[p]ˣ, R) := by
  classical
  let g : ℤ_[p]ˣ → R :=
    fun u ↦ if hu : u ∈ residueFiber p a then f ((residueHomeomorph p a).symm ⟨u,hu⟩) else 0
  refine ⟨g, ?_⟩
  have hs := isClopen_residueFiber p a
  have h_on : ContinuousOn g (residueFiber p a) := by
    rw [continuousOn_iff_continuous_domRestrict]
    convert f.continuous.comp (residueHomeomorph p a).symm.continuous using 1
    funext y
    simp [g, y.property]
  have h_off : ContinuousOn g (residueFiber p a)ᶜ := by
    refine (continuousOn_const (c := (0 : R))).congr ?_
    intro u hu
    have hu' : u ∉ residueFiber p a := hu
    simp [g, hu']
  rw [continuous_iff_continuousAt]
  intro u
  by_cases hu : u ∈ residueFiber p a
  · exact (h_on u hu).continuousAt (hs.2.mem_nhds hu)
  · exact (h_off u hu).continuousAt (hs.1.isOpen_compl.mem_nhds hu)

@[simp] theorem residueTest_apply_mem (a : ResidueUnits p) (f : C(ℤ_[p], R))
    (u : ℤ_[p]ˣ) (hu : u ∈ residueFiber p a) :
    residueTest p a f u = f ((residueHomeomorph p a).symm ⟨u,hu⟩) := by
  classical
  unfold residueTest
  simp [hu]

@[simp] theorem residueTest_apply_notMem (a : ResidueUnits p) (f : C(ℤ_[p], R))
    (u : ℤ_[p]ˣ) (hu : u ∉ residueFiber p a) : residueTest p a f u = 0 := by
  classical
  unfold residueTest
  simp [hu]

/-- The zero extension of a residue test is a contraction for the supremum norm. -/
@[no_expose] def residueTestCLM (a : ResidueUnits p) : C(ℤ_[p], R) →L[R] C(ℤ_[p]ˣ, R) := by
  classical
  letI := compactSpace_units p
  let L : C(ℤ_[p], R) →ₗ[R] C(ℤ_[p]ˣ, R) :=
    { toFun := residueTest p a
      map_add' := fun f g ↦ ContinuousMap.ext fun x ↦ by
        by_cases h : x ∈ residueFiber p a <;>
          simp [h]
      map_smul' := fun r f ↦ ContinuousMap.ext fun x ↦ by
        by_cases h : x ∈ residueFiber p a <;>
          simp [h] }
  refine L.mkContinuous 1 ?_
  intro f
  rw [one_mul]
  apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
  intro u
  change ‖residueTest p a f u‖ ≤ ‖f‖
  by_cases h : u ∈ residueFiber p a
  · rw [residueTest_apply_mem _ _ _ _ h]
    exact f.norm_coe_le_norm _
  · simp [h]

@[simp] theorem residueTestCLM_apply (a : ResidueUnits p) (f : C(ℤ_[p], R)) :
    residueTestCLM p a f = residueTest p a f := by
  unfold residueTestCLM
  rfl

/-- The original measure restricted to one coset and transported to its Iwasawa coordinate. -/
@[no_expose] def residueMeasure (μ : D(ℤ_[p]ˣ, R)) (a : ResidueUnits p) : D(ℤ_[p], R) :=
  AbstractMeasure.toCLMEquiv.symm ((AbstractMeasure.toCLMEquiv μ).comp (residueTestCLM p a))

@[simp] theorem residueMeasure_apply (μ : D(ℤ_[p]ˣ, R)) (a : ResidueUnits p) (f : C(ℤ_[p], R)) :
    residueMeasure p μ a f = μ (residueTest p a f) := by
  unfold residueMeasure
  simp

/-- Restrict a multiplicative character to the cyclotomic principal subgroup. -/
def principalCharacter (κ : ℤ_[p]ˣ →* R) : AddChar ℤ_[p] R :=
  AddChar.toMonoidHomEquiv.symm (κ.comp ((principalUnits p).subtype.comp (principalHom p)))

@[simp] theorem principalCharacter_apply (κ : ℤ_[p]ˣ →* R) (x : ℤ_[p]) :
    principalCharacter p κ x = κ (generatorUnit p x) := by
  unfold principalCharacter
  rw [AddChar.toMonoidHomEquiv_symm_apply]
  change κ ((principalHom p (Multiplicative.ofAdd x)).val) = κ (generatorUnit p x)
  congr 1
  exact Units.ext (val_principalHom p (Multiplicative.ofAdd x))

theorem continuous_principalCharacter (κ : ℤ_[p]ˣ →* R) (hκ : Continuous κ) :
    Continuous (principalCharacter p κ) := by
  have hfun : (principalCharacter p κ : ℤ_[p] → R) = κ ∘ generatorUnit p :=
    funext (principalCharacter_apply p κ)
  rw [hfun]
  exact hκ.comp (continuous_generatorUnit p)


/-- The principal character, bundled as a continuous test function. -/
def principalTest (κ : ℤ_[p]ˣ →* R) (hκ : Continuous κ) : C(ℤ_[p], R) :=
  ⟨principalCharacter p κ, continuous_principalCharacter p κ hκ⟩

/-- A continuous multiplicative character on the units is the sum of its extended coset tests. -/
private theorem character_partition (κ : ℤ_[p]ˣ →* R) (hκ : Continuous κ) :
    (⟨κ,hκ⟩ : C(ℤ_[p]ˣ, R)) =
      ∑ a : ResidueUnits p, κ (representative p a) • residueTest p a (principalTest p κ hκ) := by
  classical
  ext u
  simp only [ContinuousMap.sum_apply, ContinuousMap.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single (unitReduction p u)]
  · let hu : u ∈ residueFiber p (unitReduction p u) := rfl
    rw [residueTest_apply_mem _ _ _ _ hu]
    let x := (residueHomeomorph p (unitReduction p u)).symm ⟨u,hu⟩
    change κ u = κ (representative p (unitReduction p u)) * principalCharacter p κ x
    rw [principalCharacter_apply, ← map_mul, ← residueHomeomorph_val]
    exact congrArg (fun z : residueFiber p (unitReduction p u) ↦ κ z.val)
      ((residueHomeomorph p (unitReduction p u)).apply_symm_apply ⟨u,hu⟩).symm
  · intro a _ ha
    have hn : u ∉ residueFiber p a := fun he ↦ ha he.symm
    rw [residueTest_apply_notMem _ _ _ _ hn, mul_zero]
  · intro ha
    exact (ha (Finset.mem_univ _)).elim

variable [Algebra ℤ_[p] R] [IsUltrametricDist R] [CompleteSpace R] [IsBoundedSMul ℤ_[p] R]

/-- A residue component evaluates as its convergent Amice series at the cyclotomic parameter. -/
theorem hasSum_residueAmice (μ : D(ℤ_[p]ˣ, R)) (a : ResidueUnits p) (κ : ℤ_[p]ˣ →* R)
    (hκ : Continuous κ) :
    HasSum (fun n ↦ (residueMeasure p μ a).amiceTransform.coeff n *
      (κ (generatorUnit p 1) - 1)^n) (residueMeasure p μ a (principalTest p κ hκ)) := by
  simpa only [principalTest, principalCharacter_apply] using
    (hasSum_amiceTransform_character p (residueMeasure p μ a) (principalCharacter p κ)
      (continuous_principalCharacter p κ hκ))

/-- The Iwasawa power-series formula for the Mellin transform on all p-adic units.
It includes p = 2 and every continuous multiplicative character into a complete
nonarchimedean coefficient ring. The unit-coset sum is finite; each inner
power series converges by the continuous character hypothesis. -/
theorem mellin_eq_sum_residueAmice (μ : D(ℤ_[p]ˣ, R)) (κ : ℤ_[p]ˣ →* R) (hκ : Continuous κ) :
    μ ⟨κ,hκ⟩ = ∑ a : ResidueUnits p, κ (representative p a) *
      (∑' n : ℕ, (residueMeasure p μ a).amiceTransform.coeff n * (κ (generatorUnit p 1) - 1)^n) := by
  classical
  rw [character_partition p κ hκ]
  rw [← AbstractMeasure.coe_toCLMEquiv μ (∑ a : ResidueUnits p, κ (representative p a) •
    residueTest p a (principalTest p κ hκ)), map_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [(AbstractMeasure.toCLMEquiv μ).map_smul, smul_eq_mul, AbstractMeasure.coe_toCLMEquiv,
    ← residueMeasure_apply, (hasSum_residueAmice p μ a κ hκ).tsum_eq]

end Mellin
end TruthMines.Core.NumberTheory.EllipticArithmetic.CyclotomicCoordinate
