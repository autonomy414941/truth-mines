/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.BranchLocalFactorization

/-! # Computing the actual branch index after clearing local denominators
The weights and the orders are measured in the ambient height-one localization
and on the integral closed branch, respectively. The rank of a residue-field
extension and regularity of the reduced branch are not assumed. -/

@[expose] public noncomputable section
open Function Module
open scoped Classical
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.CurveBranch
open PeriodicIndex
universe u v
variable {A : Type u} {R : Type v} [CommRing A] [CommRing R]
variable (g : A →+* R) (hg : Surjective g) (P : minimalPrimes R)
attribute [local instance] minimalPrime_instance
local instance tamePrime : (Ideal.comap g P.val).IsPrime := P.property.isPrime.comap g
local notation "C" => Ideal.comap g (Subtype.val P)
local notation "T" => Localization.AtPrime C
local notation "V" => Localization.AtPrime P.val
local notation "B" => latticeModule (ModuleCat.of R R) P

variable [IsNoetherianRing R] [Ring.KrullDimLE 1 R]

include hg in
/-- If locally a = uπ^i and b = vπ^j, this computes the signed branch index
using any common denominator d for the two unit factors. U,V,d are ordinary
elements and their orders are taken on the actual integral component R/P. -/
theorem herbrand_clearedUnits (a b π₀ d U W : A) (i j : ℕ) (hn : 0 < i+j)
    (hk : RingHom.ker g = Ideal.span {a*b})
    (hπ : algebraMap A T π₀ ∈ nonZeroDivisors T)
    (u v : T) (hu : IsUnit u) (hv : IsUnit v)
    (ha : algebraMap A T a = u*(algebraMap A T π₀)^i)
    (hb : algebraMap A T b = v*(algebraMap A T π₀)^j)
    (hd : g d ∉ P.val) (hU : g U ∉ P.val) (hW : g W ∉ P.val)
    (eu : algebraMap A T U = algebraMap A T d * u)
    (ev : algebraMap A T W = algebraMap A T d * v)
    (h : ∀ z : B, (g a*g b) • z = 0)
    (hf : ∀ k, IsFiniteLength R ((scalarComplex (g a) (g b) B h).homology k)) :
    let ord := fun x : A ↦ ((Ring.ord (R ⧸ P.val) (Ideal.Quotient.mk P.val (g x))).toNat : ℤ)
    herbrand (g a) (g b) B h = ((Ring.ord T (algebraMap A T π₀)).toNat : ℤ) *
      ((i : ℤ)*(ord W-ord d) - (j : ℤ)*(ord U-ord d)) := by
  let π := algebraMap A T π₀
  let l : T →+* V := Localization.localRingHom C P.val g rfl
  have comm (x : A) : l (algebraMap A T x) = algebraMap R V (g x) :=
    Localization.localRingHom_to_map C P.val g rfl x
  have ht : algebraMap A T (a*b) = (u*v)*π^(i+j) := by rw [map_mul,ha,hb,pow_add]; ring
  obtain ⟨hs,hker⟩ := localPrincipalSurjection g hg P (a*b) hk
  have hker' : RingHom.ker l = Ideal.span {π^(i+j)} := by
    rw [hker,ht,Ideal.span_singleton_mul_left_unit (hu.mul hv)]
  obtain ⟨hz,h₁⟩ := firstHomology_of_regularPowerQuotient P l hs π hπ (g π₀)
    (comm π₀) (i+j) hn hker'
  have hscaled : ∀ y : B, ((g d*g a)*(g d*g b)) • y = 0 := by
    intro y
    rw [show (g d*g a)*(g d*g b) = (g d)^2*(g a*g b) by ring,mul_smul,h,smul_zero]
  have scaled {x e : A} {v : T} {n : ℕ} (hx : algebraMap A T x = v*π^n)
      (he : algebraMap A T e = algebraMap A T d * v) (z : B) :
      (g d*g x) • z = (g e*(g π₀)^n) • z := by
    apply action_of_equal_local P
    simp only [map_mul,map_pow,← comm]
    rw [hx,he]
    simp only [map_mul,map_pow]
    change _ = _ * (l π)^n
    ring
  have ex := herbrand_congr_action (h := hscaled)
    (h' := perturbedAnnihilator B (g π₀) (g U) (g W) i j hz)
    B (scaled ha eu) (scaled hb ev)
  rw [branchHerbrand_commonDenominator P (g a) (g b) (g d) hd h hf hscaled,
    branchHerbrand_powers P (g π₀) (g U) (g W) i j hn hz h₁ hU hW] at ex
  let wt := fun r : R ↦ localComponentLength (componentPrime P) (scalarOp r B).range
  have weight (x : A) (z : T) (n m : ℕ) (hnm : n+m=i+j) (hz : IsUnit z)
      (hx : algebraMap A T x = z*π^n) : wt (g x) = m • Ring.ord T π := by
    exact branchWeight_of_local_factorization g hg P (a*b) x hk π (u*v) z n m hπ
      (hu.mul hv) hz (by rw [hnm]; exact ht) hx
  have wa := weight a u i j rfl hu ha
  have wb := weight b v j i (Nat.add_comm _ _) hv hb
  have wp (n m : ℕ) (e : n+m=i+j) : wt ((g π₀)^n) = m • Ring.ord T π := by
    rw [←map_pow]
    exact weight (π₀^n) 1 n m e isUnit_one (by rw [map_pow,one_mul])
  change _ + (((wt (g b)).toNat : ℤ)-((wt (g a)).toNat : ℤ))*_ =
    ((wt ((g π₀)^j)).toNat : ℤ)*_ - ((wt ((g π₀)^i)).toNat : ℤ)*_ at ex
  rw [wa,wb,wp i j rfl,wp j i (Nat.add_comm _ _)] at ex
  simp only [nsmul_eq_mul,ENat.toNat_mul,ENat.toNat_natCast,Nat.cast_mul] at ex
  dsimp only
  change _ = ((Ring.ord T π).toNat : ℤ)*_
  linarith only [ex]

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.CurveBranch
