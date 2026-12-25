module

public import Mathlib.RingTheory.Smooth.AdicCompletion
public import Mathlib.RingTheory.Etale.Field
public import TruthMines.Core.NumberTheory.PadicHodge.GaloisPeriod

/-!
# The embedding of `ℚ̄_p` in `B_dR⁺`

The ring `B_dR⁺` is a complete `ℚ_p`-algebra with residue field `ℂ_p`. Since `ℚ̄_p / ℚ_p` is
separable and algebraic, there is exactly one homomorphism of `ℚ_p`-algebras `ℚ̄_p → B_dR⁺` which
lifts the inclusion `ℚ̄_p → ℂ_p` through `θ` (`algebraicSection`, `eq_algebraicSection`). By
uniqueness it commutes with the absolute Galois group of `ℚ_p` (`smul_algebraicSection`).

## Reference

* J.-M. Fontaine, *Le corps des périodes p-adiques*, Astérisque 223 (1994), 59–101.
-/

@[expose] public section

namespace TruthMines.Core.NumberTheory.PadicHodge

open Ideal IsLocalRing

section Lift

variable {k A C L : Type*} [Field k] [CommRing A] [Algebra k A] [CommRing C] [Algebra k C]
  [Field L] [Algebra k L] [Algebra.IsSeparable k L]

/-- Two homomorphisms from a separable algebraic extension to a complete ring agree if they agree
modulo the ideal. -/
theorem algHom_ext_of_isAdicComplete (I : Ideal A) [IsAdicComplete I A] (θ : A →ₐ[k] C)
    (hθ : RingHom.ker θ = I) {f g : L →ₐ[k] A} (h : ∀ x, θ (f x) = θ (g x)) : f = g := by
  have := Algebra.FormallyEtale.of_isSeparable k L
  refine Algebra.FormallyUnramified.ext_of_iInf (I := I) (eq_bot_iff.2 fun x hx =>
    eq_zero_of_forall_mem_pow I fun n => (Submodule.mem_iInf _).1 hx (n + 1)) ?_
  intro x
  rw [Ideal.Quotient.eq, ← hθ, RingHom.mem_ker, map_sub, sub_eq_zero]
  exact h x

/-- A separable algebraic extension of `k` in the quotient of a complete `k`-algebra lifts. -/
theorem exists_algHom_comp_eq_of_isAdicComplete (I : Ideal A) [IsAdicComplete I A] (θ : A →ₐ[k] C)
    (hθ : RingHom.ker θ = I) (hsurj : Function.Surjective θ) (j : L →ₐ[k] C) :
    ∃ s : L →ₐ[k] A, θ.comp s = j := by
  have := Algebra.FormallyEtale.of_isSeparable k L
  subst hθ
  let e := Ideal.quotientKerAlgEquivOfSurjective hsurj
  obtain ⟨s, hs⟩ := Algebra.FormallySmooth.exists_mkₐ_comp_eq_of_isAdicComplete
    (I := RingHom.ker θ) (e.symm.toAlgHom.comp j)
  refine ⟨s, AlgHom.ext fun x => ?_⟩
  have h1 := congrArg e (DFunLike.congr_fun hs x)
  simpa [e] using h1

end Lift

section PadicComplex

open TruthMines.Core.NumberTheory.Arith.Local
open scoped TruthMines.Core.NumberTheory.Arith.Local

variable (p : ℕ) [Fact p.Prime]

local notation "B⁺" => BDeRhamPlus (integers ℂ_[p]) p

/-- Fontaine's map `θ : B_dR⁺ → ℂ_p` as a homomorphism of `ℚ_p`-algebras. -/
noncomputable def thetaDeRhamAlgHom : B⁺ →ₐ[ℚ_[p]] ℂ_[p] :=
  { thetaDeRham (integers ℂ_[p]) p ℂ_[p] with
    commutes' := thetaDeRham_algebraMap_padic }

/-- The kernel of `θ` is the maximal ideal of `B_dR⁺`. -/
theorem ker_thetaDeRhamAlgHom : RingHom.ker (thetaDeRhamAlgHom p) = maximalIdeal B⁺ :=
  ker_thetaDeRham_eq_maximalIdeal ℂ_[p] (fontaineTheta_integers_surjective p ℂ_[p])

theorem thetaDeRhamAlgHom_surjective : Function.Surjective (thetaDeRhamAlgHom p) :=
  thetaDeRham_surjective ℂ_[p] (fontaineTheta_integers_surjective p ℂ_[p])

/-- The inclusion `ℚ̄_p → ℂ_p` lifts to `B_dR⁺`. -/
theorem exists_algebraicSection :
    ∃ s : Qpbar p →ₐ[ℚ_[p]] B⁺,
      (thetaDeRhamAlgHom p).comp s = IsScalarTower.toAlgHom ℚ_[p] (Qpbar p) ℂ_[p] :=
  exists_algHom_comp_eq_of_isAdicComplete (maximalIdeal B⁺) _ (ker_thetaDeRhamAlgHom p)
    (thetaDeRhamAlgHom_surjective p) _

/-- The embedding `ℚ̄_p → B_dR⁺` which lifts the inclusion `ℚ̄_p → ℂ_p`. -/
noncomputable def algebraicSection : Qpbar p →ₐ[ℚ_[p]] B⁺ := (exists_algebraicSection p).choose

variable {p}

@[simp]
theorem thetaDeRham_algebraicSection (x : Qpbar p) :
    thetaDeRham (integers ℂ_[p]) p ℂ_[p] (algebraicSection p x) =
      algebraMap (Qpbar p) ℂ_[p] x :=
  DFunLike.congr_fun (exists_algebraicSection p).choose_spec x

/-- The embedding `ℚ̄_p → B_dR⁺` is the only homomorphism of `ℚ_p`-algebras which lifts
`ℚ̄_p → ℂ_p`. -/
theorem eq_algebraicSection {s : Qpbar p →ₐ[ℚ_[p]] B⁺}
    (hs : ∀ x, thetaDeRham (integers ℂ_[p]) p ℂ_[p] (s x) = algebraMap (Qpbar p) ℂ_[p] x) :
    s = algebraicSection p :=
  algHom_ext_of_isAdicComplete (maximalIdeal B⁺) (thetaDeRhamAlgHom p) (ker_thetaDeRhamAlgHom p)
    fun x => (hs x).trans (thetaDeRham_algebraicSection x).symm

/-- The absolute Galois group of `ℚ_p` acts on `B_dR⁺` by `ℚ_p`-linear maps. -/
theorem smul_algebraMap_bDeRhamPlus (g : GQp p) (a : ℚ_[p]) :
    g • algebraMap ℚ_[p] B⁺ a = algebraMap ℚ_[p] B⁺ a :=
  bDeRhamPlusMap_algebraMap _ a

/-- The embedding `ℚ̄_p → B_dR⁺` commutes with the absolute Galois group of `ℚ_p`. -/
theorem smul_algebraicSection (g : GQp p) (x : Qpbar p) :
    g • algebraicSection p x = algebraicSection p (g x) := by
  let s : Qpbar p →ₐ[ℚ_[p]] B⁺ :=
    { (MulSemiringAction.toRingHom (GQp p) B⁺ g).comp
        ((algebraicSection p : Qpbar p →+* B⁺).comp ((g⁻¹ : GQp p) : Qpbar p →+* Qpbar p)) with
      commutes' := fun a => by
        change g • algebraicSection p ((g⁻¹ : GQp p) (algebraMap ℚ_[p] (Qpbar p) a)) = _
        rw [AlgEquiv.commutes, AlgHom.commutes, smul_algebraMap_bDeRhamPlus] }
  have hs : s = algebraicSection p := eq_algebraicSection fun y => by
    change thetaDeRham (integers ℂ_[p]) p ℂ_[p] (g • algebraicSection p ((g⁻¹ : GQp p) y)) = _
    rw [thetaDeRham_smul_cp, thetaDeRham_algebraicSection, ← algebraMap_gqp_apply]
    exact congrArg _ (smul_inv_smul g y)
  have h1 := DFunLike.congr_fun hs (g x)
  rw [← h1]
  change _ = g • algebraicSection p ((g⁻¹ : GQp p) (g x))
  exact congrArg (fun y => g • algebraicSection p y) (inv_smul_smul g x).symm

end PadicComplex

end TruthMines.Core.NumberTheory.PadicHodge
