import CasselsWeierstrassAnyTranslationNaturalityScratch
import CasselsWeierstrassAngularNaturalityScratch
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

set_option autoImplicit false
noncomputable section

namespace CasselsWeierstrassRationalAngularScratch

open WeierstrassCurve Affine
open CasselsWeierstrassFunctionFieldMapScratch CasselsWeierstrassAngularScratch
open CasselsWeierstrassInfinityValuationScratch
open scoped Classical WithZero

variable {K F : Type} [Field K] [Field F] [Algebra K F]
variable (W : WeierstrassCurve.Affine K) [W.IsElliptic]
local notation "V" => W.baseChange F
local notation "L" => Affine.FunctionField V

private theorem normalize_coeff_map {T : Type} [Field T] [Algebra K T]
    (g : F →ₐ[K] T) (f : Lˣ) :
    functionFieldMap W g (normalize V f) =
      normalize (W.baseChange T) (Units.map (functionFieldMap W g).toMonoidHom f) := by
  have ht : functionFieldMap W g (parameter V) = parameter (W.baseChange T) := by
    simp only [parameter,map_div₀,functionFieldMap_X,functionFieldMap_Y]
  change functionFieldMap W g
    ((f : L) * parameter V ^ WithZero.log (infinityValuation V (f : L))) =
    functionFieldMap W g (f : L) * parameter (W.baseChange T) ^
      WithZero.log (infinityValuation (W.baseChange T) (functionFieldMap W g (f : L)))
  rw [map_mul,map_zpow₀,ht,CasselsWeierstrassAnyTranslationNaturalityScratch.infinity_functionFieldMap]

local instance : (W.baseChange F).IsElliptic := inferInstanceAs (W.map (algebraMap K F)).IsElliptic

/-- The angular component at the genuine origin descends to the given
characteristic-zero coefficient field. Descent uses the actual
absolute Galois fixed-field theorem, with the original function-field
embedding and preserved orders. -/
theorem existsUnique_rational_normalized_residue [CharZero F] (f : Lˣ) :
    ∃! c : F, infinityValuation V (normalize V f - algebraMap F L c) < 1 := by
  let T := AlgebraicClosure F
  let ι : F →ₐ[K] T := IsScalarTower.toAlgHom K F T
  let V' := W.baseChange T
  letI : V'.IsElliptic := inferInstanceAs (W.map (algebraMap K T)).IsElliptic
  let z := Units.map (functionFieldMap W ι).toMonoidHom f
  let c := angularValue V' z
  have hc (s : Gal(T/F)) : s c = c := by
    let σ := (s.restrictScalars K).toAlgHom
    have h : σ.comp ι = ι := AlgHom.ext fun a => s.commutes a
    have hcomp : (functionFieldMap W σ).comp (functionFieldMap W ι) = functionFieldMap W ι :=
      (functionFieldMap_comp W ι σ).symm.trans (congrArg (functionFieldMap W) h)
    have hf : Units.map (functionFieldMap W σ).toMonoidHom z = z :=
      Units.ext (DFunLike.congr_fun hcomp (f : L))
    have ht := CasselsWeierstrassAngularNaturalityScratch.angularCoefficient_natural
      (F := T) (T := T) W σ z
    have he : angularCoefficient V' z = Units.map σ (angularCoefficient V' z) :=
      (congrArg (angularCoefficient V') hf).symm.trans ht
    exact congrArg Units.val he.symm
  obtain ⟨a,ha⟩ := (InfiniteGalois.mem_bot_iff_fixed c).mpr hc
  have hV : infinityValuation V (normalize V f - algebraMap F L a) < 1 := by
    rw [← CasselsWeierstrassAnyTranslationNaturalityScratch.infinity_functionFieldMap W ι,
      map_sub,normalize_coeff_map,functionFieldMap_coefficient]
    change infinityValuation V' (normalize V' z - algebraMap T _ (algebraMap F T a)) < 1
    have ha' : algebraMap F T a = c := ha
    rw [ha']
    exact angularValue_spec V' z
  refine ⟨a,hV,fun b hb => ?_⟩
  by_contra h
  have hn : a-b ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
  let D := infinityValuation V
  have h₁ : D (algebraMap F L (a-b)) = 1 := infinity_constant V hn
  have h₂ : D (algebraMap F L (a-b)) < 1 := by
    rw [map_sub,show algebraMap F L a - algebraMap F L b =
      (normalize V f - algebraMap F L b) - (normalize V f - algebraMap F L a) by abel]
    exact (D.map_sub _ _).trans_lt (max_lt_iff.mpr ⟨hb,hV⟩)
  exact (lt_irrefl (1 : ℤᵐ⁰)) (h₁ ▸ h₂)

variable [CharZero F]

def value (f : Lˣ) : F :=
  Classical.choose (ExistsUnique.exists (existsUnique_rational_normalized_residue W f))

theorem value_spec (f : Lˣ) :
    infinityValuation V (normalize V f - algebraMap F L (value W f)) < 1 :=
  Classical.choose_spec (ExistsUnique.exists (existsUnique_rational_normalized_residue W f))

theorem value_unique (f : Lˣ) (c : F)
    (hc : infinityValuation V (normalize V f - algebraMap F L c) < 1) :
    value W f = c :=
  (existsUnique_rational_normalized_residue W f).unique (value_spec W f) hc

private theorem value_ne_zero (f : Lˣ) : value W f ≠ 0 := by
  intro h
  have hv := value_spec W f
  rw [h,map_zero,sub_zero,infinity_normalize] at hv
  exact (lt_irrefl _) hv

private theorem value_mul (f g : Lˣ) :
    value W (f*g) = value W f * value W g := by
  let D := infinityValuation V
  let a := algebraMap F L (value W f)
  let b := algebraMap F L (value W g)
  let x := normalize V f
  let y := normalize V g
  have h₁ : D ((x-a)*y) < 1 := by
    rw [map_mul,show D y = 1 from infinity_normalize V g,mul_one]
    exact value_spec W f
  have h₂ : D (a*(y-b)) < 1 := by
    rw [map_mul]
    calc
      _ ≤ 1 * D (y-b) := mul_le_mul_of_nonneg_right (infinity_constant_le_one V _) zero_le
      _ < 1 := by rw [one_mul]; exact value_spec W g
  apply value_unique
  rw [CasselsWeierstrassAngularScratch.normalize_mul,map_mul]
  change D (x*y-a*b) < 1
  rw [show x*y-a*b = (x-a)*y+a*(y-b) by ring]
  exact (D.map_add _ _).trans_lt (max_lt_iff.mpr ⟨h₁,h₂⟩)

/-- The actual angular retraction is defined before passage to
the algebraic closure, including for finite completions. -/
def coefficient : Lˣ →* Fˣ where
  toFun f := Units.mk0 (value W f) (value_ne_zero W f)
  map_one' := by
    apply Units.ext
    apply value_unique
    rw [CasselsWeierstrassAngularScratch.normalize_one]
    change infinityValuation V ((1 : L) - algebraMap F L (1 : F)) < 1
    rw [map_one,sub_self,map_zero]
    exact zero_lt_one
  map_mul' f g := Units.ext (value_mul W f g)

theorem coefficient_constant (a : Fˣ) :
    coefficient W (Units.map (algebraMap F L) a) = a := by
  apply Units.ext
  apply value_unique
  rw [normalize_constant,sub_self,map_zero]
  exact zero_lt_one

theorem coefficient_natural {T : Type} [Field T] [CharZero T] [Algebra K T]
    (g : F →ₐ[K] T) (f : Lˣ) :
    coefficient W (Units.map (functionFieldMap W g).toMonoidHom f) =
      Units.map g (coefficient W f) := by
  apply Units.ext
  change value W _ = g (value W f)
  apply value_unique
  rw [← normalize_coeff_map W g f,← functionFieldMap_coefficient,← map_sub,
    CasselsWeierstrassAnyTranslationNaturalityScratch.infinity_functionFieldMap]
  exact value_spec W f

#print axioms existsUnique_rational_normalized_residue
#print axioms coefficient_natural
#print axioms coefficient_constant

end CasselsWeierstrassRationalAngularScratch
