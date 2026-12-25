/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology.SemilinearGaloisAcyclic
public import TruthMines.Core.NumberTheory.Arith.Galois
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.Algebra.Module.ZMod

/-!
# The Artin–Schreier exact sequence

The prime-field inclusion and Frobenius minus identity on the additive
group of a separably closed field form a short exact sequence of
prime-field modules.
-/

@[expose] public noncomputable section

open CategoryTheory Polynomial
open TruthMines.Core.NumberTheory.Transcendence
open TruthMines.Core.NumberTheory.EllipticArithmetic.ContinuousCohomology

namespace TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology

variable (p : ℕ) [Fact p.Prime] (L : Type) [Field L] [CharP L p]

local instance primeExpChar : ExpChar L p := ExpChar.prime (Fact.out : p.Prime)
local instance primeFieldAlgebra : Algebra (ZMod p) L := ZMod.algebra L p

/-- The actual prime-subfield inclusion. -/
abbrev artinSchreierInclusion : ZMod p →ₗ[ZMod p] L :=
  Algebra.linearMap (ZMod p) L

/-- The Artin–Schreier additive operation, linear over the prime field. -/
def artinSchreierDifference : L →ₗ[ZMod p] L :=
  (frobenius L p).toAddMonoidHom.toZModLinearMap p - LinearMap.id

@[simp] theorem artinSchreierDifference_apply (x : L) :
    artinSchreierDifference p L x = x^p-x := rfl

theorem artinSchreierInclusion_injective :
    Function.Injective (artinSchreierInclusion p L) :=
  (algebraMap (ZMod p) L).injective

private theorem artinSchreier_fixed_iff (x : L) :
    x^p = x ↔ ∃ a : ZMod p, algebraMap (ZMod p) L a = x := by
  constructor
  · intro hx
    let f : (ZMod p)[X] := X^p-X
    have hs : f.Splits := GaloisField.splits_zmod_X_pow_sub_X p
    have hn : f ≠ 0 := by
      exact FiniteField.X_pow_card_sub_X_ne_zero (ZMod p) (Fact.out : p.Prime).one_lt
    have hr : x ∈ (f.map (algebraMap (ZMod p) L)).roots := by
      apply (Polynomial.mem_roots (Polynomial.map_ne_zero hn)).2
      simp [f, Polynomial.IsRoot, hx]
    rw [hs.roots_map_of_injective (algebraMap (ZMod p) L).injective] at hr
    obtain ⟨a,_,ha⟩ := Multiset.mem_map.mp hr
    exact ⟨a,ha⟩
  · rintro ⟨a,rfl⟩
    rw [← map_pow,ZMod.pow_card]

/-- The Artin–Schreier kernel is exactly the image of the prime field. -/
theorem artinSchreier_exact :
    Function.Exact (artinSchreierInclusion p L) (artinSchreierDifference p L) := by
  intro x
  change x^p-x = 0 ↔ ∃ a : ZMod p, algebraMap (ZMod p) L a = x
  rw [sub_eq_zero,artinSchreier_fixed_iff]

variable [IsSepClosed L]

/-- Every Artin–Schreier equation has a solution in a separably closed field. -/
theorem artinSchreierDifference_surjective :
    Function.Surjective (artinSchreierDifference p L) := by
  intro a
  obtain ⟨x,hx⟩ := IsSepClosed.exists_root_C_mul_X_pow_add_C_mul_X_add_C'
    p p (1 : L) (-1) (-a) (dvd_refl p) (Fact.out : p.Prime).two_le (neg_ne_zero.mpr one_ne_zero)
  refine ⟨x,?_⟩
  change x^p-x = a
  apply sub_eq_zero.mp
  simpa only [one_mul,neg_mul,one_mul,sub_eq_add_neg] using hx

section AdditiveGalois

variable (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω] [IsGalois K Ω]

/-- The additive group of an arbitrary Galois extension has locally
constant orbit maps for the Krull topology. -/
theorem additiveGaloisOrbit_locallyConstant (a : Rep.ofAlgebraAut K Ω) :
    IsLocallyConstant (fun g : Ω ≃ₐ[K] Ω => (Rep.ofAlgebraAut K Ω).ρ g a) := by
  change Ω at a
  change IsLocallyConstant (fun g : Ω ≃ₐ[K] Ω => g a)
  apply (IsLocallyConstant.iff_eventually_eq _).2
  intro g
  have ha : IsAlgebraic K a := Algebra.IsAlgebraic.isAlgebraic _
  exact eventually_krull_apply_eq ha g

/-- Additive Hilbert 90 in every positive degree for an arbitrary Galois
extension, in the existing native continuous cohomology. -/
theorem additiveGaloisCohomology_succ_subsingleton (n : ℕ) :
    Subsingleton (continuousCohomology (n+1) (discreteTopRep (Rep.ofAlgebraAut K Ω))) := by
  letI : Module Ω (Rep.ofAlgebraAut K Ω).V := inferInstanceAs (Module Ω Ω)
  apply semilinearGaloisCohomology_succ_subsingleton (Rep.ofAlgebraAut K Ω) _ n
  intro g x a
  change Ω at a
  change g (x*a) = g x * g a
  exact map_mul g _ _

end AdditiveGalois

end TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology
