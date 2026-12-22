import CasselsUnramifiedUniformizerNormScratch
import Mathlib.Data.ZMod.Basic

open TruthMines.Core.NumberTheory.Arith.Local
open IsLocalRing IsDiscreteValuationRing CasselsRelativeLocalCharacterScratch
open CasselsPadicCyclicH2SizeScratch CasselsUnramifiedUniformizerNormScratch

noncomputable section
set_option autoImplicit false

namespace CasselsUnramifiedRelativeInvariantScratch

section Valuation

variable {B : Type} [NormedField B] [IsUltrametricDist B]
variable [IsDiscreteValuationRing (integers B)]
variable (τ : integers B) (hτ : Irreducible τ)

omit [IsDiscreteValuationRing (integers B)] in
include hτ in
private theorem uniformizer_norm_pos : 0 < ‖(τ : B)‖ :=
  norm_pos_iff.2 (fun h => hτ.ne_zero (Subtype.ext h))

omit [IsDiscreteValuationRing (integers B)] in
include hτ in
private theorem uniformizer_norm_ne_one : ‖(τ : B)‖ ≠ 1 :=
  fun h => hτ.not_isUnit (isUnit_iff_norm.2 h)

/-- Integer valuation of an actual field unit, normalized by a DVR
uniformizer. No valuation proxy is put in the Brauer class type. -/
def normalizedOrder (x : Bˣ) : ℤ :=
  (exists_norm_zpow hτ x.ne_zero).choose

theorem normalizedOrder_spec (x : Bˣ) :
    ‖(x : B)‖ = ‖(τ : B)‖ ^ normalizedOrder τ hτ x :=
  (exists_norm_zpow hτ x.ne_zero).choose_spec

theorem normalizedOrder_eq_of_norm (x : Bˣ) (i : ℤ)
    (hi : ‖(x : B)‖ = ‖(τ : B)‖ ^ i) : normalizedOrder τ hτ x = i :=
  (zpow_right_inj₀ (uniformizer_norm_pos τ hτ) (uniformizer_norm_ne_one τ hτ)).1
    ((normalizedOrder_spec τ hτ x).symm.trans hi)

def normalizedOrderHom : Bˣ →* Multiplicative ℤ where
  toFun x := Multiplicative.ofAdd (normalizedOrder τ hτ x)
  map_one' := congrArg Multiplicative.ofAdd (normalizedOrder_eq_of_norm τ hτ 1 0 (by simp))
  map_mul' x y := congrArg Multiplicative.ofAdd (normalizedOrder_eq_of_norm τ hτ (x*y)
    (normalizedOrder τ hτ x + normalizedOrder τ hτ y) (by
      rw [Units.val_mul,norm_mul,normalizedOrder_spec τ hτ x,normalizedOrder_spec τ hτ y,
        zpow_add₀ (uniformizer_norm_pos τ hτ).ne']))

def normalizedOrderMod (n : ℕ) : Bˣ →* Multiplicative (ZMod n) where
  toFun x := Multiplicative.ofAdd (normalizedOrder τ hτ x : ZMod n)
  map_one' := by
    change (normalizedOrder τ hτ 1 : ZMod n) = 0
    have h : normalizedOrder τ hτ 1 = 0 := normalizedOrder_eq_of_norm τ hτ 1 0 (by simp)
    rw [h,Int.cast_zero]
  map_mul' x y := by
    change (normalizedOrder τ hτ (x*y) : ZMod n) = _ + _
    have h : normalizedOrder τ hτ (x*y) = normalizedOrder τ hτ x + normalizedOrder τ hτ y :=
      congrArg Multiplicative.toAdd ((normalizedOrderHom τ hτ).map_mul x y)
    rw [h,Int.cast_add]
    rfl

theorem normalizedOrderMod_surjective (n : ℕ) : Function.Surjective (normalizedOrderMod τ hτ n) := by
  intro v
  obtain ⟨j,hj⟩ := ZMod.intCast_surjective (Multiplicative.toAdd v)
  let a : Bˣ := Units.mk0 (τ : B) (fun h => hτ.ne_zero (Subtype.ext h))
  have ha : normalizedOrder τ hτ (a^j) = j := normalizedOrder_eq_of_norm τ hτ _ _ (by
    rw [Units.val_zpow_eq_zpow_val,norm_zpow]
    rfl)
  refine ⟨a^j,?_⟩
  exact congrArg Multiplicative.ofAdd ((congrArg (fun x : ℤ => (x : ZMod n)) ha).trans hj)

end Valuation

section LocalNorm

variable {B T : Type} [NontriviallyNormedField B] [CompleteSpace B] [IsUltrametricDist B]
variable [NormedField T] [IsUltrametricDist T] [NormedAlgebra B T]
variable [FiniteDimensional B T] [IsGalois B T] [IsCyclic Gal(T/B)]
variable [IsDiscreteValuationRing (integers B)] [IsDiscreteValuationRing (integers T)]

variable (τ : integers B) (hτ : Irreducible τ)
variable (hm : (maximalIdeal (integers B)).map (algebraMap (integers B) (integers T)) =
  maximalIdeal (integers T))

omit [IsCyclic Gal(T/B)] in
include hm in
theorem unramified_fieldNorm_order (u : Tˣ) :
    (Module.finrank B T : ℤ) ∣ normalizedOrder τ hτ (Units.map (Algebra.norm B) u) := by
  let τ' := algebraMap (integers B) (integers T) τ
  have hτM := (irreducible_iff_uniformizer τ).1 hτ
  have hτ' : Irreducible τ' := (irreducible_iff_uniformizer τ').2 (by
    rw [← hm,hτM,Ideal.map_span,Set.image_singleton])
  obtain ⟨j,hj⟩ := exists_norm_zpow hτ' u.ne_zero
  have hN : ‖(↑(Units.map (Algebra.norm B) u) : B)‖ =
      ‖(τ : B)‖ ^ ((Module.finrank B T : ℤ)*j) := by
    have hsame : ‖τ'‖ = ‖τ‖ := norm_algebraMap_integers τ
    change ‖Algebra.norm B (u : T)‖ = _
    rw [norm_fieldNorm_eq_pow,hj,hsame,mul_comm,zpow_mul,zpow_natCast]
    rfl
  exact ⟨j,normalizedOrder_eq_of_norm τ hτ _ _ hN⟩

include hm in
private theorem unramified_normRange_le_mod_kernel :
    (Units.map (Algebra.norm B (S := T))).range ≤
      (normalizedOrderMod τ hτ (Module.finrank B T)).ker := by
  rintro x ⟨y,rfl⟩
  change (normalizedOrder τ hτ (Units.map (Algebra.norm B) y) : ZMod (Module.finrank B T)) = 0
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 (unramified_fieldNorm_order τ hτ hm y)

variable (g : Gal(T/B)) (hg : ∀ s, s ∈ Subgroup.zpowers g)

/-- The valuation-based finite unramified invariant, on the actual
native H² norm quotient. -/
def unramifiedRelativeValClass :
    Multiplicative (relativeH2 B T) →* Multiplicative (ZMod (Module.finrank B T)) :=
  (exists_unique_relative_evaluation B T g hg (normalizedOrderMod τ hτ (Module.finrank B T))
    (unramified_normRange_le_mod_kernel (T := T) τ hτ hm)).exists.choose

theorem unramifiedRelativeValClass_apply (x : Bˣ) :
    unramifiedRelativeValClass τ hτ hm g hg (relativeClassMul B T g hg x) =
      normalizedOrderMod τ hτ (Module.finrank B T) x :=
  (exists_unique_relative_evaluation B T g hg (normalizedOrderMod τ hτ (Module.finrank B T))
    (unramified_normRange_le_mod_kernel (T := T) τ hτ hm)).exists.choose_spec x

theorem unramifiedRelativeValClass_surjective :
    Function.Surjective (unramifiedRelativeValClass τ hτ hm g hg) := by
  intro z
  obtain ⟨x,hx⟩ := normalizedOrderMod_surjective τ hτ (Module.finrank B T) z
  exact ⟨relativeClassMul B T g hg x,(unramifiedRelativeValClass_apply τ hτ hm g hg x).trans hx⟩

theorem unramifiedRelativeValClass_bijective
    (hsize : Nat.card (relativeH2 B T) = Module.finrank B T) :
    Function.Bijective (unramifiedRelativeValClass τ hτ hm g hg) := by
  let n := Module.finrank B T
  let : NeZero n := ⟨Module.finrank_pos.ne'⟩
  let : Finite (relativeH2 B T) := Nat.finite_of_card_ne_zero (hsize ▸ Module.finrank_pos.ne')
  apply (unramifiedRelativeValClass_surjective τ hτ hm g hg).bijective_of_nat_card_le
  change Nat.card (relativeH2 B T) ≤ Nat.card (ZMod n)
  rw [hsize,Nat.card_zmod]

include hm g hg in
/-- Norms from the actual unramified extension are exactly the units
whose normalized exponent is a multiple of the extension degree. -/
theorem unramified_norm_iff_order_dvd
    (hsize : Nat.card (relativeH2 B T) = Module.finrank B T) (x : Bˣ) :
    x ∈ (Units.map (Algebra.norm B (S := T))).range ↔
      (Module.finrank B T : ℤ) ∣ normalizedOrder τ hτ x := by
  refine ⟨?_,?_⟩
  · rintro ⟨y,rfl⟩
    exact unramified_fieldNorm_order τ hτ hm y
  · intro hx
    rw [← relativeClassMul_ker B T g hg]
    change relativeClassMul B T g hg x = 1
    apply (unramifiedRelativeValClass_bijective τ hτ hm g hg hsize).1
    rw [map_one,unramifiedRelativeValClass_apply]
    exact congrArg Multiplicative.ofAdd ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 hx)

end LocalNorm

#print axioms normalizedOrderHom
#print axioms unramifiedRelativeValClass_bijective
#print axioms unramified_norm_iff_order_dvd

end CasselsUnramifiedRelativeInvariantScratch
