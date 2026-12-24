module

public import TruthMines.Core.NumberTheory.PadicHodge.GaloisKummer

/-!
# Naturality of Kummer theory under changes of exponent

The transition from μ_(nm) to μ_n is the m-th power on actual roots of
unity. The Kummer isomorphisms commute with this transition and with
reduction of the quotient of units.
-/

@[expose] public noncomputable section

namespace TruthMines.Core.NumberTheory.PadicHodge

open CategoryTheory groupCohomology
open TruthMines.Core.NumberTheory.EllipticArithmetic.ContinuousCohomology

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false

variable {K L : Type} [Field K] [Field L] [Algebra K L]

/-- The power transition between the actual root-of-unity groups. -/
def rootsPower (n m : ℕ) : rootsOfUnity (n*m) L →* rootsOfUnity n L where
  toFun u := ⟨(u : Lˣ)^m, by
    change ((u : Lˣ)^m)^n = 1
    calc
      ((u : Lˣ)^m)^n = (u : Lˣ)^(m*n) := (pow_mul _ _ _).symm
      _ = (u : Lˣ)^(n*m) := congrArg (fun r => (u : Lˣ)^r) (Nat.mul_comm _ _)
      _ = 1 := u.prop⟩
  map_one' := Subtype.ext (one_pow _)
  map_mul' x y := Subtype.ext (mul_pow _ _ _)

@[simp]
theorem rootsPower_val (n m : ℕ) (u : rootsOfUnity (n*m) L) :
    (rootsPower n m u : Lˣ) = (u : Lˣ)^m := rfl

theorem rootsPower_surjective [IsSepClosed L] (n m : ℕ) (hm : (m : L) ≠ 0) :
    Function.Surjective (rootsPower (L := L) n m) := by
  intro u
  obtain ⟨b,hb⟩ := exists_unit_pow_eq m hm (u : Lˣ)
  have h : b^(n*m) = 1 := by rw [Nat.mul_comm, pow_mul, hb]; exact u.prop
  exact ⟨⟨b,h⟩, Subtype.ext hb⟩

/-- The equivariant map of representations induced by raising roots to a power. -/
def rootsPowerRepHom (n m : ℕ) : rootsRep K L (n*m) ⟶ rootsRep K L n :=
  Rep.ofHom {
    toLinearMap := (rootsPower (L := L) n m).toAdditive.toIntLinearMap
    isIntertwining' := fun g => by
      apply LinearMap.ext
      intro u
      apply Subtype.ext
      change (g • (show rootsOfUnity (n*m) L from u).val)^m =
        g • (show rootsOfUnity (n*m) L from u).val^m
      exact (smul_pow' _ _ _).symm
  }

@[simp]
theorem rootsPowerRepHom_apply (n m : ℕ) (u : rootsRep K L (n*m)) :
    ((show rootsOfUnity n L from (rootsPowerRepHom (K := K) n m).hom u) : Lˣ) =
      (show rootsOfUnity (n*m) L from u).val ^ m := rfl

theorem rootsPowerRepHom_surjective [IsSepClosed L] (n m : ℕ) (hm : (m : L) ≠ 0) :
    Function.Surjective (rootsPowerRepHom (K := K) (L := L) n m).hom :=
  rootsPower_surjective n m hm

/-- Reduction of the power quotient. -/
def unitPowerReduction (K : Type) [Field K] (n m : ℕ) :
    (Additive Kˣ ⧸ unitPowerSubmodule K (n*m)) →ₗ[ℤ]
      (Additive Kˣ ⧸ unitPowerSubmodule K n) :=
  (unitPowerSubmodule K (n*m)).mapQ _ LinearMap.id (by
    intro x hx
    obtain ⟨z,hz⟩ := hx
    change ∃ w : Additive Kˣ, (n : ℤ) • w = x
    refine ⟨(m : ℤ) • z, ?_⟩
    rw [← mul_smul, ← Nat.cast_mul]
    exact hz)

@[simp]
theorem unitPowerReduction_mk (K : Type) [Field K] (n m : ℕ) (a : Additive Kˣ) :
    unitPowerReduction K n m (Submodule.Quotient.mk a) = Submodule.Quotient.mk a := rfl

variable [IsGalois K L]

theorem rootCocycle_power (n m : ℕ) (b : Lˣ)
    (hb : ∀ g : Gal(L/K), g • b^(n*m) = b^(n*m))
    (hc : ∀ g : Gal(L/K), g • (b^m)^n = (b^m)^n) :
    mapCocycles₁ (MonoidHom.id (Gal(L/K))) (rootsPowerRepHom (K := K) n m)
      (rootCocycle (n*m) b hb).val = (rootCocycle n (b^m) hc).val := by
  ext g
  apply Subtype.ext
  change (g • b / b)^m = g • b^m / b^m
  rw [div_pow, smul_pow']

theorem rootClass_power (n m : ℕ) (b : Lˣ)
    (hb : ∀ g : Gal(L/K), g • b^(n*m) = b^(n*m))
    (hc : ∀ g : Gal(L/K), g • (b^m)^n = (b^m)^n) :
    mapContinuous (MonoidHom.id (Gal(L/K))) continuous_id (rootsPowerRepHom (K := K) n m)
      (rootClass (n*m) b hb) = rootClass n (b^m) hc := by
  apply Subtype.ext
  change groupCohomology.map _ _ 1 (H1π _ (rootCocycle (n*m) b hb).val) =
    H1π _ (rootCocycle n (b^m) hc).val
  rw [H1π_comp_map_apply, rootCocycle_power]

variable [IsSepClosed L]

theorem kummerClasses_power (n m : ℕ) (hn : (n : L) ≠ 0) (hnm : ((n*m : ℕ) : L) ≠ 0)
    (a : Additive Kˣ) :
    mapContinuous (MonoidHom.id (Gal(L/K))) continuous_id (rootsPowerRepHom (K := K) n m)
      (kummerClasses (n*m) hnm a) = kummerClasses n hn a := by
  let b := chosenRoot (L := L) (n*m) hnm a.toMul
  have hb : b^(n*m) = baseUnits a.toMul := chosenRoot_pow _ _ _
  have hc : (b^m)^n = baseUnits (L := L) a.toMul := by rw [← pow_mul, Nat.mul_comm, hb]
  have hfix (g : Gal(L/K)) : g • (b^m)^n = (b^m)^n := by rw [hc, galois_smul_baseUnits]
  change mapContinuous _ _ _ (kummerClasses _ _ (Additive.ofMul a.toMul)) =
    kummerClasses _ _ (Additive.ofMul a.toMul)
  rw [kummerClasses_apply_of_root _ _ a.toMul b hb (chosenRoot_fixed _ _ _),
    kummerClasses_apply_of_root _ _ a.toMul (b^m) hc hfix, rootClass_power]

theorem kummerConnecting_power (n m : ℕ) (hn : (n : L) ≠ 0) (hnm : ((n*m : ℕ) : L) ≠ 0)
    (a : Additive Kˣ) :
    nativeCoeffMap (rootsPowerRepHom (K := K) n m) (kummerConnecting (n*m) hnm a) =
      kummerConnecting n hn a := by
  apply (discreteH1Comparison _ (roots_rep_orbit_locallyConstant n)).injective
  rw [discreteH1Comparison_natural _ (roots_rep_orbit_locallyConstant (n*m)) _]
  change mapContinuous _ _ _ ((discreteH1Comparison _ _)
    ((discreteH1Comparison _ _).symm (kummerClasses (n*m) hnm a))) =
    (discreteH1Comparison _ _) ((discreteH1Comparison _ _).symm (kummerClasses n hn a))
  simp only [LinearEquiv.apply_symm_apply]
  exact kummerClasses_power n m hn hnm a

/-- The Kummer isomorphism is compatible with all changes of exponent n ← nm. -/
theorem kummerEquiv_power (n m : ℕ) (hn : (n : L) ≠ 0) (hnm : ((n*m : ℕ) : L) ≠ 0)
    (x : Additive Kˣ ⧸ unitPowerSubmodule K (n*m)) :
    nativeCoeffMap (rootsPowerRepHom (K := K) n m) (kummerEquiv (n*m) hnm x) =
      kummerEquiv n hn (unitPowerReduction K n m x) := by
  obtain ⟨a,rfl⟩ := (unitPowerSubmodule K (n*m)).mkQ_surjective x
  change nativeCoeffMap _ (kummerEquiv _ _ (Submodule.Quotient.mk a)) =
    kummerEquiv _ _ (unitPowerReduction _ _ _ (Submodule.Quotient.mk a))
  rw [kummerEquiv_mk, unitPowerReduction_mk, kummerEquiv_mk]
  exact kummerConnecting_power n m hn hnm a

end TruthMines.Core.NumberTheory.PadicHodge
