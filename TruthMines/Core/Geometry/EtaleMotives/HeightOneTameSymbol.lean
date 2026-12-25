/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Geometry.EtaleMotives.DiscreteTameSymbol
public import TruthMines.Core.Geometry.EtaleMotives.DivisorialResidueOrder
public import Mathlib.RingTheory.KrullDimension.LocalRing
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed

/-! # Genuine tame symbols at height-one points of a normal surface
The source is the fraction field of the original surface and the target is the
actual residue field of the divisor (not an arbitrarily chosen field model). -/

@[expose] public noncomputable section
open Function WithZero IsLocalRing Module
open scoped Classical
namespace TruthMines.Core.Geometry.EtaleMotives.DivisorTame
universe u v
variable {A : Type u} [CommRing A] [IsDomain A] [IsNoetherianRing A] [IsIntegrallyClosed A]
variable {F : Type v} [Field F] [Algebra A F] [IsFractionRing A F]
variable (p : PrimeSpectrum A) (hp : p.asIdeal.height = 1)
local notation "T" => Localization.AtPrime (PrimeSpectrum.asIdeal p)
local notation "κ" => Ideal.ResidueField (PrimeSpectrum.asIdeal p)

include hp in
/-- A height-one local ring of a Noetherian normal domain is a DVR; no regularity
assumption on the codimension-two closed point is required. -/
theorem discreteValuationRing : IsDiscreteValuationRing T := by
  have hd : ringKrullDim T = 1 := by rw [IsLocalization.AtPrime.ringKrullDim_eq_height p.asIdeal T,hp]; rfl
  have hnf := (ringKrullDim_eq_one_iff_of_isLocalRing_isDomain.mp hd).1
  have : IsIntegrallyClosed T := isIntegrallyClosed_of_isLocalization T _ p.asIdeal.primeCompl_le_nonZeroDivisors
  have : Ring.KrullDimLE 1 T := Ring.krullDimLE_iff.mpr hd.le
  have : IsDedekindDomain T := { ‹IsIntegrallyClosed T› with
    maximalOfPrime := fun hI hI' ↦ Ring.krullDimLE_one_iff_of_isPrime_bot.mp ‹_› _ hI hI' }
  exact ((IsDiscreteValuationRing.TFAE T hnf).out 3 1).mp ‹_›

/-- The height-one localized ring acts on the actual fraction field of A. -/
local instance fieldAlgebra : Algebra T F :=
  (IsLocalization.lift (M := p.asIdeal.primeCompl) (g := algebraMap A F)
    (fun x ↦ isUnit_iff_ne_zero.mpr ((map_ne_zero_iff _ (IsFractionRing.injective A F)).mpr
      (fun h ↦ x.prop (h ▸ p.asIdeal.zero_mem))))).toAlgebra

local instance tameTower : IsScalarTower A T F :=
  IsScalarTower.of_algebraMap_eq (fun x ↦ (IsLocalization.lift_eq _ x).symm)

local instance tameFraction : IsFractionRing T F :=
  IsFractionRing.isFractionRing_of_isDomain_of_isLocalization p.asIdeal.primeCompl T F

/-- Genuine tame residue, including its sign, for nonzero rational functions on
the original normal scheme. -/
def symbol (x y : Fˣ) : κˣ :=
  letI := discreteValuationRing p hp
  DiscreteTame.symbol T x y

theorem symbol_mul_left (x y z : Fˣ) : symbol p hp (x*y) z = symbol p hp x z * symbol p hp y z := by
  letI := discreteValuationRing p hp
  exact DiscreteTame.symbol_mul_left T x y z

theorem symbol_mul_right (x y z : Fˣ) : symbol p hp x (y*z) = symbol p hp x y * symbol p hp x z := by
  letI := discreteValuationRing p hp
  exact DiscreteTame.symbol_mul_right T x y z

variable [IsLocalRing A] (hd : ringKrullDim A = 2)

/-- Integer order on the residue field of the integral closed curve. The local
surface need only be normal at height one, not necessarily regular at its center. -/
def residueOrder (x : κˣ) : ℤ := by
  have := surfacePrimeQuotient_krullDimLE hd p hp
  exact WithZero.log (Ring.ordFrac (A ⧸ p.asIdeal) (x : κ))

theorem residueOrder_mul (x y : κˣ) :
    residueOrder p hp hd (x*y) = residueOrder p hp hd x + residueOrder p hp hd y := by
  have := surfacePrimeQuotient_krullDimLE hd p hp
  unfold residueOrder; dsimp only
  rw [Units.val_mul,map_mul,WithZero.log_mul ((map_ne_zero _).mpr x.ne_zero) ((map_ne_zero _).mpr y.ne_zero)]

theorem residueOrder_div (x y : κˣ) :
    residueOrder p hp hd (x/y) = residueOrder p hp hd x - residueOrder p hp hd y := by
  have := surfacePrimeQuotient_krullDimLE hd p hp
  unfold residueOrder; dsimp only
  rw [Units.val_div_eq_div_val,map_div₀,WithZero.log_div ((map_ne_zero _).mpr x.ne_zero) ((map_ne_zero _).mpr y.ne_zero)]

theorem residueOrder_zpow (x : κˣ) (n : ℤ) :
    residueOrder p hp hd (x^n) = n*residueOrder p hp hd x := by
  have := surfacePrimeQuotient_krullDimLE hd p hp
  unfold residueOrder; dsimp only
  simp [Units.val_zpow_eq_zpow_val,map_zpow₀,WithZero.log_zpow,zsmul_eq_mul]

theorem residueOrder_pow (x : κˣ) (n : ℕ) :
    residueOrder p hp hd (x^n) = (n:ℤ)*residueOrder p hp hd x := by
  simpa only [zpow_natCast] using residueOrder_zpow p hp hd x (n:ℤ)

theorem residueOrder_neg_one : residueOrder p hp hd (-1) = 0 := by
  have := surfacePrimeQuotient_krullDimLE hd p hp
  unfold residueOrder; dsimp only
  rw [show ((-1 : κˣ) : κ) = algebraMap (A ⧸ p.asIdeal) κ (-1) by simp,
    Ring.ordFrac_of_isUnit (isUnit_one.neg),WithZero.log_one]

theorem residueOrder_of_ring {x : A} (hx : x ∉ p.asIdeal) :
    residueOrder p hp hd (Units.mk0 (algebraMap A κ x) (fun h ↦ hx (Ideal.algebraMap_residueField_eq_zero.mp h))) =
      ((Ring.ord (A ⧸ p.asIdeal) (Ideal.Quotient.mk p.asIdeal x)).toNat : ℤ) := by
  have := surfacePrimeQuotient_krullDimLE hd p hp
  let y := Ideal.Quotient.mk p.asIdeal x
  have hy : y ≠ 0 := fun h ↦ hx (Ideal.Quotient.eq_zero_iff_mem.mp h)
  change WithZero.log (Ring.ordFrac (A ⧸ p.asIdeal) (algebraMap (A ⧸ p.asIdeal) κ y)) = _
  have H := Ring.ordMonoidWithZeroHom_eq_coe (A ⧸ p.asIdeal) (mem_nonZeroDivisors_iff_ne_zero.mpr hy)
    (ENat.natCast_toNat (Ring.ord_ne_top (mem_nonZeroDivisors_iff_ne_zero.mpr hy))).symm
  rw [Ring.ordFrac_eq_ord _ hy,H]
  rfl

/-- Evaluate the residue of a unit in the height-one localization by an actual
fraction. Both ordinary orders are measured on the prime divisor A/p. -/
theorem residueOrder_of_presentation (u : Tˣ) (a b : A)
    (ha : a ∉ p.asIdeal) (hb : b ∉ p.asIdeal)
    (he : algebraMap A T a = algebraMap A T b*(u:T)) :
    residueOrder p hp hd ((Units.map (residue T).toMonoidHom) u) =
      ((Ring.ord (A ⧸ p.asIdeal) (Ideal.Quotient.mk p.asIdeal a)).toNat : ℤ) -
      ((Ring.ord (A ⧸ p.asIdeal) (Ideal.Quotient.mk p.asIdeal b)).toNat : ℤ) := by
  let unit (r : A) (hr : r ∉ p.asIdeal) := Units.mk0 (algebraMap A κ r)
    (fun h ↦ hr (Ideal.algebraMap_residueField_eq_zero.mp h))
  have e : unit a ha = unit b hb * (Units.map (residue T).toMonoidHom) u := by
    apply Units.ext
    change algebraMap A κ a = algebraMap A κ b*(residue T (u:T))
    rw [IsScalarTower.algebraMap_apply A T κ a,he,map_mul,←IsScalarTower.algebraMap_apply A T κ b]
    rfl
  have H := congrArg (residueOrder p hp hd) e
  rw [residueOrder_mul,residueOrder_of_ring p hp hd ha,residueOrder_of_ring p hp hd hb] at H
  omega

/-- The integer contribution of a single height-one divisor, using the order
on the actual (possibly singular) quotient of the surface. -/
def contribution (x y : Fˣ) : ℤ := residueOrder p hp hd (symbol p hp x y)

theorem contribution_mul_left (x y z : Fˣ) :
    contribution p hp hd (x*y) z = contribution p hp hd x z + contribution p hp hd y z := by
  simp only [contribution,symbol_mul_left,residueOrder_mul]

theorem contribution_mul_right (x y z : Fˣ) :
    contribution p hp hd x (y*z) = contribution p hp hd x y + contribution p hp hd x z := by
  simp only [contribution,symbol_mul_right,residueOrder_mul]

/-- A nonzero regular function as a unit of the original function field. -/
def regularFunction {D : Type*} [CommRing D] {K : Type*} [Field K] [Algebra D K] [IsFractionRing D K]
    (a : D) (ha : a ≠ 0) : Kˣ := Units.mk0 (algebraMap D K a) ((map_ne_zero_iff _ (IsFractionRing.injective D K)).mpr ha)

/-- The sign of the genuine tame symbol has order zero, and its two unit
parts give exactly the two cross terms, even on a singular residue curve. -/
theorem contribution_on_uniformizerPowers (a b : A) (ha : a ≠ 0) (hb : b ≠ 0)
    (π : T) (hπ : Irreducible π) (u v : Tˣ) (i j : ℕ)
    (ea : algebraMap A T a = (u:T)*π^i) (eb : algebraMap A T b = (v:T)*π^j) :
    contribution p hp hd (regularFunction (K := F) a ha) (regularFunction b hb) =
      (j:ℤ)*residueOrder p hp hd ((Units.map (residue T).toMonoidHom) u) -
      (i:ℤ)*residueOrder p hp hd ((Units.map (residue T).toMonoidHom) v) := by
  letI := discreteValuationRing p hp
  let t := regularFunction (K := F) π hπ.ne_zero
  have ht : DiscreteTame.order T t = 1 := by
    change WithZero.log (Ring.ordFrac T (algebraMap T F π)) = _
    rw [Ring.ordFrac_irreducible hπ,WithZero.log_exp]
  let e := Units.map (algebraMap T F).toMonoidHom
  have hEq (c : A) (hc : c ≠ 0) (w : Tˣ) (n : ℕ) (ec : algebraMap A T c = (w:T)*π^n) :
      regularFunction (K := F) c hc = e w*t^n := by
    apply Units.ext
    change algebraMap A F c = algebraMap T F (w:T)*(algebraMap T F π)^n
    rw [IsScalarTower.algebraMap_apply A T F c,ec,map_mul,map_pow]
  change residueOrder p hp hd (DiscreteTame.symbol T _ _) = _
  rw [hEq a ha u i ea,hEq b hb v j eb,DiscreteTame.symbol_on_uniformizerPowers T t ht]
  rw [residueOrder_div,residueOrder_mul,residueOrder_zpow,residueOrder_neg_one,
    residueOrder_pow,residueOrder_pow]
  ring

/-- Extend the flag term by zero outside codimension one. -/
def flagTerm (x y : Fˣ) : ℤ :=
  if h : p.asIdeal.height = 1 then contribution p h hd x y else 0

theorem flagTerm_mul_left (x y z : Fˣ) :
    flagTerm p hd (x*y) z = flagTerm p hd x z + flagTerm p hd y z := by
  by_cases h : p.asIdeal.height = 1 <;> simp [flagTerm,h,contribution_mul_left]

theorem flagTerm_mul_right (x y z : Fˣ) :
    flagTerm p hd x (y*z) = flagTerm p hd x y + flagTerm p hd x z := by
  by_cases h : p.asIdeal.height = 1 <;> simp [flagTerm,h,contribution_mul_right]

theorem flagTerm_regular_zero {a b : A} (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : a*b ∉ p.asIdeal) :
    flagTerm p hd (regularFunction (K := F) a ha) (regularFunction b hb) = 0 := by
  classical
  by_cases hp' : p.asIdeal.height = 1
  · rw [flagTerm,dif_pos hp']
    letI := discreteValuationRing p hp'
    have H (c : A) (hc : c ≠ 0) (hc' : c ∉ p.asIdeal) :
        DiscreteTame.order T (regularFunction (K := F) c hc) = 0 := by
      change WithZero.log (Ring.ordFrac T (algebraMap A F c)) = 0
      rw [IsScalarTower.algebraMap_apply A T F c,Ring.ordFrac_of_isUnit
        ((IsLocalization.AtPrime.isUnit_to_map_iff T p.asIdeal c).mpr hc'),WithZero.log_one]
    change residueOrder p hp' hd (DiscreteTame.symbol T _ _) = 0
    rw [DiscreteTame.symbol_of_orders_zero T _ _ (H a ha (fun h ↦ hab (p.asIdeal.mul_mem_right b h)))
      (H b hb (fun h ↦ hab (p.asIdeal.mul_mem_left a h)))]
    simp [residueOrder]
  · simp [flagTerm,hp']

theorem flagTerm_div_left (x y z : Fˣ) :
    flagTerm p hd (x/y) z = flagTerm p hd x z - flagTerm p hd y z := by
  have H := flagTerm_mul_left p hd (x/y) y z
  rw [div_mul_cancel] at H
  omega

theorem flagTerm_div_right (x y z : Fˣ) :
    flagTerm p hd x (y/z) = flagTerm p hd x y - flagTerm p hd x z := by
  have H := flagTerm_mul_right p hd x (y/z) z
  rw [div_mul_cancel] at H
  omega

theorem flagTerm_localUnits (x y : Fˣ) (hx : isLocalFractionUnit p (x:F))
    (hy : isLocalFractionUnit p (y:F)) : flagTerm p hd x y = 0 := by
  classical
  have present (z : Fˣ) (hz : isLocalFractionUnit p (z:F)) :
      ∃ (a b : A) (ha : a ≠ 0) (hb : b ≠ 0), z = regularFunction a ha / regularFunction b hb ∧
        a ∉ p.asIdeal ∧ b ∉ p.asIdeal := by
    obtain ⟨a,b,ha,hb,e,h⟩ := avoid_primes_fraction (z:F) z.ne_zero ({p} : Set (PrimeSpectrum A))
      (Set.finite_singleton _) (fun q hq ↦ (Set.mem_singleton_iff.mp hq) ▸ hz)
    exact ⟨a,b,ha,hb,Units.ext (by simpa only [Units.val_div_eq_div_val,regularFunction,Units.val_mk0] using e.symm),h p (Set.mem_singleton _)⟩
  obtain ⟨a,b,ha,hb,ex,ap,bp⟩ := present x hx
  obtain ⟨c,d,hc,hd',ey,cp,dp⟩ := present y hy
  rw [ex,ey,flagTerm_div_left,flagTerm_div_right,flagTerm_div_right]
  have H (f g : A) (hf : f ≠ 0) (hg : g ≠ 0) (hf' : f ∉ p.asIdeal) (hg' : g ∉ p.asIdeal) :=
    flagTerm_regular_zero (F := F) p hd hf hg (p.isPrime.mul_notMem hf' hg')
  rw [H a c ha hc ap cp,H a d ha hd' ap dp,H b c hb hc bp cp,H b d hb hd' bp dp]
  norm_num

end TruthMines.Core.Geometry.EtaleMotives.DivisorTame
