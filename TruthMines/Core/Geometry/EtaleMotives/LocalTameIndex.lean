/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Geometry.EtaleMotives.ClearedTameIndex
public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal

/-! # Intrinsic residue-field order on each branch
No denominator choices occur in the statement of the local symbol computation.
All functions are evaluated in the actual residue field of the codimension-one point. -/

@[expose] public noncomputable section
open Function Module WithZero
open scoped Classical
namespace TruthMines.Core.Geometry.EtaleMotives.CurveBranch
open PeriodicIndex
universe u v
variable {R : Type v} [CommRing R] [IsNoetherianRing R] [Ring.KrullDimLE 1 R]
variable (P : minimalPrimes R)
attribute [local instance] minimalPrime_instance
local notation "V" => Localization.AtPrime P.val
local notation "κ" => Ideal.ResidueField (Subtype.val P)
local notation "Q" => R ⧸ (Subtype.val P)
local instance branchQuotientDim : Ring.KrullDimLE 1 Q := Ring.krullDimLE_iff.mpr
  ((ringKrullDim_le_of_surjective (Ideal.Quotient.mk P.val) Ideal.Quotient.mk_surjective).trans
    (Ring.krullDimLE_iff.mp ‹Ring.KrullDimLE 1 R›))

/-- Signed order on the integral closed branch of an element of its true
residue field. Our theorems use this only on nonzero residues. -/
def branchResidueOrder (x : κ) : ℤ := WithZero.log (Ring.ordFrac Q x)

theorem branchResidueOrder_mul {x y : κ} (hx : x ≠ 0) (hy : y ≠ 0) :
    branchResidueOrder P (x*y) = branchResidueOrder P x + branchResidueOrder P y := by
  unfold branchResidueOrder
  rw [map_mul,WithZero.log_mul ((map_ne_zero _).mpr hx) ((map_ne_zero _).mpr hy)]

theorem branchResidueOrder_map {x : R} (hx : x ∉ P.val) :
    branchResidueOrder P (algebraMap R κ x) =
      ((Ring.ord Q (Ideal.Quotient.mk P.val x)).toNat : ℤ) := by
  let y : Q := Ideal.Quotient.mk P.val x
  have hy : y ≠ 0 := fun h ↦ hx (Ideal.Quotient.eq_zero_iff_mem.mp h)
  change WithZero.log (Ring.ordFrac Q (algebraMap Q κ y)) = _
  have H := Ring.ordMonoidWithZeroHom_eq_coe Q (mem_nonZeroDivisors_iff_ne_zero.mpr hy)
    (ENat.natCast_toNat (Ring.ord_ne_top (mem_nonZeroDivisors_iff_ne_zero.mpr hy))).symm
  rw [Ring.ordFrac_eq_ord Q hy,H]
  rfl

section Localization
variable {A : Type u} [CommRing A]
variable (g : A →+* R) (hg : Surjective g)
local instance tprime : (Ideal.comap g P.val).IsPrime := P.property.isPrime.comap g
local notation "C" => Ideal.comap g (Subtype.val P)
local notation "T" => Localization.AtPrime C
local notation "B" => latticeModule (ModuleCat.of R R) P

/-- The residue at the generic point of the curve from the ambient height-one
localization, without identifying two abstractly defined fraction fields. -/
def ambientBranchResidue : T →+* κ :=
  (algebraMap V κ).comp (Localization.localRingHom C P.val g rfl)

@[simp] theorem ambientBranchResidue_map (x : A) :
    ambientBranchResidue P g (algebraMap A T x) = algebraMap R κ (g x) := by
  simp only [ambientBranchResidue,RingHom.comp_apply,Localization.localRingHom_to_map]
  exact (IsScalarTower.algebraMap_apply R V κ (g x)).symm

/-- Clearing finitely many (here two) denominators in the local ring is legitimate
even when the ambient ring has zero divisors. -/
private theorem commonDenominators (u v : T) :
    ∃ (d U W : A), g d ∉ P.val ∧ algebraMap A T U = algebraMap A T d*u ∧
      algebraMap A T W = algebraMap A T d*v := by
  let p := C
  obtain ⟨⟨u₀,s⟩,hu⟩ := IsLocalization.surj p.primeCompl u
  obtain ⟨⟨v₀,t⟩,hv⟩ := IsLocalization.surj p.primeCompl v
  dsimp at hu hv
  refine ⟨(s:A)*t,u₀*t,v₀*s,p.primeCompl.mul_mem s.prop t.prop,?_,?_⟩
  · simp only [map_mul,←hu]; ring
  · simp only [map_mul,←hv]; ring

/-- Evaluate an ambient local unit by any fraction presentation, with no
common-factor assumptions on numerators lying on different branches. -/
theorem branchResidueOrder_of_presentation (x : T) (hx : IsUnit x) (e d : A)
    (he' : g e ∉ P.val) (hd : g d ∉ P.val)
    (he : algebraMap A T e = algebraMap A T d*x) :
    branchResidueOrder P (ambientBranchResidue P g x) =
      ((Ring.ord Q (Ideal.Quotient.mk P.val (g e))).toNat : ℤ) -
      ((Ring.ord Q (Ideal.Quotient.mk P.val (g d))).toNat : ℤ) := by
  have hd' := (IsLocalization.AtPrime.isUnit_to_map_iff T C d).mpr hd
  rw [←branchResidueOrder_map P he', ←branchResidueOrder_map P hd,
    ←ambientBranchResidue_map P g e,he,map_mul,branchResidueOrder_mul P
      (hd'.map (ambientBranchResidue P g)).ne_zero (hx.map (ambientBranchResidue P g)).ne_zero,
    ambientBranchResidue_map]
  abel

include hg in
/-- Intrinsic generic computation when the local parameter is represented by
an element of the ambient ring; the units can be arbitrary local units. -/
theorem herbrand_localUnits (a b π₀ : A) (i j : ℕ) (hn : 0 < i+j)
    (hk : RingHom.ker g = Ideal.span {a*b})
    (hπ : algebraMap A T π₀ ∈ nonZeroDivisors T) (u v : T) (hu : IsUnit u) (hv : IsUnit v)
    (ha : algebraMap A T a = u*(algebraMap A T π₀)^i)
    (hb : algebraMap A T b = v*(algebraMap A T π₀)^j)
    (h : ∀ z : B, (g a*g b) • z = 0)
    (hf : ∀ k, IsFiniteLength R ((scalarComplex (g a) (g b) B h).homology k)) :
    herbrand (g a) (g b) B h = ((Ring.ord T (algebraMap A T π₀)).toNat : ℤ) *
      ((i : ℤ)*branchResidueOrder P (ambientBranchResidue P g v) -
       (j : ℤ)*branchResidueOrder P (ambientBranchResidue P g u)) := by
  obtain ⟨d,U,W,hd,eu,ev⟩ := commonDenominators P g u v
  have hd' := (IsLocalization.AtPrime.isUnit_to_map_iff T C d).mpr hd
  have hu' : g U ∉ P.val := (IsLocalization.AtPrime.isUnit_to_map_iff T C U).mp (eu ▸ hd'.mul hu)
  have hv' : g W ∉ P.val := (IsLocalization.AtPrime.isUnit_to_map_iff T C W).mp (ev ▸ hd'.mul hv)
  have H := herbrand_clearedUnits g hg P a b π₀ d U W i j hn hk hπ u v hu hv ha hb hd hu' hv' eu ev h hf
  dsimp only at H
  rwa [←branchResidueOrder_of_presentation P g v hv W d hv' hd ev,
    ←branchResidueOrder_of_presentation P g u hu U d hu' hd eu] at H

/-- Orders of nonzero residues turn powers into integer multiples. -/
theorem branchResidueOrder_pow {x : κ} (hx : x ≠ 0) (n : ℕ) :
    branchResidueOrder P (x^n) = (n : ℤ)*branchResidueOrder P x := by
  induction n with
  | zero => simp [branchResidueOrder]
  | succ n ih => rw [pow_succ,branchResidueOrder_mul P (pow_ne_zero _ hx) hx,ih]; push_cast; ring

include hg in
/-- The local scalar index is the *negative* order of the tame unit, weighted
by the length of the local parameter. The parameter lives in the actual
ambient localized ring; it is not required to come from a global element. -/
theorem herbrand_localParameter (a b : A) (π u v : T) (i j : ℕ) (hn : 0 < i+j)
    (hk : RingHom.ker g = Ideal.span {a*b}) (hπ : π ∈ nonZeroDivisors T)
    (hu : IsUnit u) (hv : IsUnit v)
    (ha : algebraMap A T a = u*π^i) (hb : algebraMap A T b = v*π^j)
    (h : ∀ z : B, (g a*g b) • z = 0)
    (hf : ∀ k, IsFiniteLength R ((scalarComplex (g a) (g b) B h).homology k)) :
    herbrand (g a) (g b) B h = ((Ring.ord T π).toNat : ℤ) *
      ((i : ℤ)*branchResidueOrder P (ambientBranchResidue P g v) -
       (j : ℤ)*branchResidueOrder P (ambientBranchResidue P g u)) := by
  let p := C
  obtain ⟨⟨π₀,s⟩,hs⟩ := IsLocalization.surj p.primeCompl π
  dsimp at hs
  let w : Tˣ := ((IsLocalization.AtPrime.isUnit_to_map_iff T C (s : A)).mpr s.prop).unit
  have hw : (w : T) = algebraMap A T (s : A) := IsUnit.unit_spec _
  have hπ₀ : algebraMap A T π₀ = π*(w : T) := by rw [hw,hs]
  have hπ₀' : algebraMap A T π₀ ∈ nonZeroDivisors T := hπ₀ ▸ (nonZeroDivisors T).mul_mem hπ w.isUnit.mem_nonZeroDivisors
  let fixU (x : T) (n : ℕ) := x*((↑(w⁻¹) : T)^n)
  have cancel (x : T) (n : ℕ) : fixU x n*(w:T)^n = x := by
    simp [fixU,mul_assoc,←mul_pow]
  have e (x : T) (n : ℕ) : fixU x n*(algebraMap A T π₀)^n = x*π^n := by
    rw [hπ₀,mul_pow,show fixU x n*(π^n*(w:T)^n)= (fixU x n*(w:T)^n)*π^n by ring,cancel]
  have hfix (x : T) (hx : IsUnit x) (n : ℕ) : IsUnit (fixU x n) := hx.mul (w⁻¹.isUnit.pow n)
  have ord (x : T) (hx : IsUnit x) (n : ℕ) :
      branchResidueOrder P (ambientBranchResidue P g x) =
        branchResidueOrder P (ambientBranchResidue P g (fixU x n)) +
        (n : ℤ)*branchResidueOrder P (ambientBranchResidue P g (w:T)) := by
    have hh := congrArg (fun y ↦ branchResidueOrder P (ambientBranchResidue P g y)) (cancel x n)
    simp only [map_mul,map_pow] at hh
    rw [branchResidueOrder_mul P ((hfix x hx n).map _).ne_zero
      (pow_ne_zero n (w.isUnit.map (ambientBranchResidue P g)).ne_zero),
      branchResidueOrder_pow P (w.isUnit.map (ambientBranchResidue P g)).ne_zero] at hh
    exact hh.symm
  have H := herbrand_localUnits P g hg a b π₀ i j hn hk hπ₀' (fixU u i) (fixU v j)
    (hfix u hu i) (hfix v hv j) (ha.trans (e u i).symm) (hb.trans (e v j).symm) h hf
  have horder : Ring.ord T (algebraMap A T π₀) = Ring.ord T π := by
    rw [hπ₀,Ring.ord_mul_of_isUnit_right w.isUnit]
  rw [H,horder,ord u hu i,ord v hv j]
  ring

end Localization
end TruthMines.Core.Geometry.EtaleMotives.CurveBranch
