import CasselsWeierstrassPointResidueScratch

set_option autoImplicit false
noncomputable section

namespace CasselsWeierstrassAngularScratch

open WeierstrassCurve Affine
open CasselsWeierstrassGenericPointScratch CasselsWeierstrassTranslationScratch
open CasselsWeierstrassTranslatedOrderScratch CasselsWeierstrassInfinityValuationScratch
open CasselsWeierstrassPointResidueScratch
open scoped Classical WithZero

variable {F : Type} [Field F]
variable (W : WeierstrassCurve.Affine F)
local notation "L" => W.FunctionField
local notation "v" => infinityValuation W

def parameter : L := genericX W/genericY W

private theorem parameter_ne_zero : parameter W ≠ 0 := by
  exact (map_ne_zero v).mp (by rw [parameter,infinity_parameter]; exact WithZero.exp_ne_zero)

def normalize (f : Lˣ) : L :=
  (f : L) * parameter W ^ WithZero.log (v (f : L))

@[simp]
theorem infinity_normalize (f : Lˣ) : v (normalize W f) = 1 := by
  have hf : v (f : L) ≠ 0 := (map_ne_zero v).mpr f.ne_zero
  let n : ℤ := WithZero.log (v (f : L))
  have hneg : n • (-1 : ℤ) = -n := by simp
  have hh : WithZero.exp (-1 : ℤ) ^ n = (v (f : L))⁻¹ := by
    rw [← WithZero.exp_zsmul,hneg,WithZero.exp_neg]
    exact congrArg Inv.inv (WithZero.exp_log hf)
  change v ((f : L) * (parameter W)^n) = 1
  rw [map_mul,map_zpow₀,parameter,infinity_parameter,hh,mul_inv_cancel₀ hf]

@[simp]
theorem normalize_one : normalize W (1 : Lˣ) = 1 := by
  simp [normalize,WithZero.log_one]

theorem normalize_mul (f g : Lˣ) : normalize W (f*g) = normalize W f * normalize W g := by
  have hf : v (f : L) ≠ 0 := (map_ne_zero v).mpr f.ne_zero
  have hg : v (g : L) ≠ 0 := (map_ne_zero v).mpr g.ne_zero
  simp only [normalize,Units.val_mul,map_mul,WithZero.log_mul hf hg,
    zpow_add₀ (parameter_ne_zero W)]
  ring

@[simp]
theorem normalize_constant (a : Fˣ) :
    normalize W (Units.map (algebraMap F L) a) = algebraMap F L (a : F) := by
  change algebraMap F L (a : F) * parameter W ^ WithZero.log (v (algebraMap F L (a : F))) = _
  rw [infinity_constant W a.ne_zero,WithZero.log_one,zpow_zero,mul_one]

variable [IsAlgClosed F] [W.IsElliptic]

private theorem valuationAtPoint_zero_apply (f : L) : valuationAtPoint W (0 : W.Point) f = v f := by
  change v (translationHom W 0 f) = _
  rw [translationHom_zero]
  rfl

theorem existsUnique_normalized_residue (f : Lˣ) :
    ∃! c : F, v (normalize W f - algebraMap F L c) < 1 := by
  have h₀ : valuationAtPoint W (0 : W.Point) (normalize W f) ≤ 1 := by
    rw [valuationAtPoint_zero_apply,infinity_normalize]
  simpa only [valuationAtPoint_zero_apply] using existsUnique_residue W 0 (normalize W f) h₀

def angularValue (f : Lˣ) : F :=
  Classical.choose (ExistsUnique.exists (existsUnique_normalized_residue W f))

theorem angularValue_spec (f : Lˣ) :
    v (normalize W f - algebraMap F L (angularValue W f)) < 1 :=
  Classical.choose_spec (ExistsUnique.exists (existsUnique_normalized_residue W f))

theorem angularValue_unique (f : Lˣ) (c : F)
    (hc : v (normalize W f - algebraMap F L c) < 1) :
    angularValue W f = c :=
  (existsUnique_normalized_residue W f).unique (angularValue_spec W f) hc

private theorem angularValue_ne_zero (f : Lˣ) : angularValue W f ≠ 0 := by
  intro h
  have hv := angularValue_spec W f
  rw [h,map_zero,sub_zero,infinity_normalize] at hv
  exact (lt_irrefl _) hv

private theorem angularValue_mul (f g : Lˣ) :
    angularValue W (f*g) = angularValue W f * angularValue W g := by
  let a := algebraMap F L (angularValue W f)
  let b := algebraMap F L (angularValue W g)
  let x := normalize W f
  let y := normalize W g
  have h₁ : v ((x-a)*y) < 1 := by
    rw [map_mul,show v y = 1 from infinity_normalize W g,mul_one]
    exact angularValue_spec W f
  have h₂ : v (a*(y-b)) < 1 := by
    rw [map_mul]
    calc
      _ ≤ 1 * v (y-b) := mul_le_mul_of_nonneg_right (infinity_constant_le_one W _) zero_le
      _ < 1 := by rw [one_mul]; exact angularValue_spec W g
  apply angularValue_unique
  rw [normalize_mul,map_mul]
  change v (x*y-a*b) < 1
  rw [show x*y-a*b = (x-a)*y+a*(y-b) by ring]
  exact ((infinityValuation W).map_add _ _).trans_lt (max_lt_iff.mpr ⟨h₁,h₂⟩)

/-- Angular component at the genuine Weierstrass origin for the
rational parameter x/y. This is multiplicative on every nonzero
function, not only on functions regular at the origin. -/
def angularCoefficient : Lˣ →* Fˣ where
  toFun f := Units.mk0 (angularValue W f) (angularValue_ne_zero W f)
  map_one' := by
    apply Units.ext
    apply angularValue_unique
    rw [normalize_one]
    change v ((1 : L) - algebraMap F L (1 : F)) < 1
    rw [map_one,sub_self,map_zero]
    exact zero_lt_one
  map_mul' f g := Units.ext (angularValue_mul W f g)

@[simp]
theorem angularCoefficient_constant (a : Fˣ) :
    angularCoefficient W (Units.map (algebraMap F L) a) = a := by
  apply Units.ext
  apply angularValue_unique
  rw [normalize_constant,sub_self,map_zero]
  exact zero_lt_one

/-- For a nonzero function with zero order, angular evaluation is
ordinary residue at the origin. -/
theorem angularCoefficient_of_valuation_one (f : Lˣ) (h : v (f : L) = 1) :
    v ((f : L) - algebraMap F L (angularCoefficient W f : F)) < 1 := by
  have hh := angularValue_spec W f
  rwa [normalize, h, WithZero.log_one,zpow_zero,mul_one] at hh

#print axioms angularCoefficient
#print axioms angularCoefficient_constant
#print axioms angularCoefficient_of_valuation_one

end CasselsWeierstrassAngularScratch
