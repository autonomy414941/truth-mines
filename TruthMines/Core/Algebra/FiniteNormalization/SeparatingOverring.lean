/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.RingTheory.DedekindDomain.IntegralClosure
public import Mathlib.RingTheory.NoetherNormalization
public import Mathlib.FieldTheory.PurelyInseparable.PerfectClosure
public import Mathlib.Algebra.Polynomial.Eval.Subring

/-! # Descent of integral-closure finiteness through finite separating overrings
Finite coefficient lists need only a finite extension of constants, even over an imperfect field. -/
@[expose] public noncomputable section
open Algebra Function Polynomial Module
namespace TruthMines.Core.Algebra.FiniteNormalization

/-- Bound an integral closure by embedding it in a finite normalized overring.
The formula does not require separability or even flatness of the lower map. -/
theorem finite_of_normalized_overring {R S L Ω : Type*}
    [CommRing R] [IsNoetherianRing R] [CommRing S] [Field L] [Field Ω]
    [Algebra R S] [Module.Finite R S] [Algebra R L] [Algebra R Ω]
    [Algebra S Ω] [IsScalarTower R S Ω] (ι : L →ₐ[R] Ω)
    [Module.Finite S (integralClosure S Ω)] : Module.Finite R (integralClosure R L) := by
  let C := integralClosure S Ω
  letI : Algebra R C := ((algebraMap S C).comp (algebraMap R S)).toAlgebra
  letI : IsScalarTower R S C := IsScalarTower.of_algebraMap_eq (fun _ ↦ rfl)
  letI : Module.Finite R C := Module.Finite.trans S C
  let f : integralClosure R L →ₗ[R] C :=
    { toFun := fun t ↦ ⟨ι t, IsIntegral.tower_top (t.prop.map ι)⟩
      map_add' := fun x y ↦ Subtype.ext (map_add ι (x:L) (y:L))
      map_smul' := fun r x ↦ Subtype.ext (by
        change ι (r • (x:L)) = algebraMap S Ω (algebraMap R S r) * ι x
        rw [map_smul,Algebra.smul_def,←IsScalarTower.algebraMap_apply]) }
  exact Module.Finite.of_injective f (fun _ _ h ↦ Subtype.ext (ι.injective (congrArg Subtype.val h)))

/-- A finite change of normal coefficient ring making the fraction extension
separable suffices. This is the descent step in the imperfect-field proof. -/
theorem finite_of_separating_overring {R S K L E : Type*}
    [CommRing R] [IsNoetherianRing R] [CommRing S] [IsDomain S] [IsIntegrallyClosed S]
    [Field K] [Field L] [Field E] [Algebra R S] [Module.Finite R S]
    [Algebra S K] [IsFractionRing S K] [Algebra K E] [Algebra S E] [IsScalarTower S K E]
    [FiniteDimensional K E] [Algebra.IsSeparable K E] [Algebra R L] [Algebra R E]
    [IsScalarTower R S E] (ι : L →ₐ[R] E) : Module.Finite R (integralClosure R L) := by
  haveI := IsNoetherianRing.of_finite R S
  haveI : Module.Finite S (integralClosure S E) := IsIntegralClosure.finite S K E _
  exact finite_of_normalized_overring (S := S) ι

/-- Over an imperfect ground field, removing the inseparable exponent requires
only roots of the finitely many coefficients of a separable equation. -/
theorem separable_of_frobenius_coefficients {K E : Type*} [Field K] [Field E]
    [Algebra K E] (p e : ℕ) [ExpChar K p] [ExpChar E p] (z : E) (g : K[X])
    (hg : g.Separable) (hcoeff : ∀ i, g.coeff i ∈ (iterateFrobenius K p e).range)
    (hz : aeval (z^(p^e)) g = 0) : IsSeparable K z := by
  obtain ⟨f,hf⟩ := (Polynomial.mem_map_range (iterateFrobenius K p e)).mpr hcoeff
  change f.map (iterateFrobenius K p e) = g at hf
  have hsep : f.Separable := (Polynomial.separable_map _).mp (by rw [hf]; exact hg)
  have hh : (iterateFrobenius E p e).comp (aeval z).toRingHom =
      (aeval (z^(p^e))).toRingHom.comp (Polynomial.mapRingHom (iterateFrobenius K p e)) := by
    apply Polynomial.ringHom_ext
    · intro a
      simp [iterateFrobenius_def]
    · simp [iterateFrobenius_def]
  have he := RingHom.congr_fun hh f
  change (aeval z f)^(p^e) = aeval (z^(p^e)) (f.map (iterateFrobenius K p e)) at he
  rw [hf,hz] at he
  exact hsep.of_dvd (minpoly.dvd K z (eq_zero_of_pow_eq_zero he))

/-- A single Frobenius exponent suffices for any chosen finite set of algebraic
generators. It does not require the constant field to be perfect. -/
theorem exists_separable_power_finset {K E : Type*} [Field K] [Field E]
    [Algebra K E] [Algebra.IsAlgebraic K E] (p : ℕ) [ExpChar K p] (S : Finset E) :
    ∃ n : ℕ, ∀ z ∈ S, IsSeparable K (z^(p^n)) := by
  classical
  let k := separableClosure K E
  haveI : ExpChar k p := expChar_of_injective_algebraMap (algebraMap K k).injective p
  have h (z : E) : ∃ n : ℕ, z^(p^n) ∈ k := by
    obtain ⟨n,h⟩ := IsPurelyInseparable.pow_mem k p z
    rcases h with ⟨a,ha⟩
    exact ⟨n,ha ▸ a.prop⟩
  choose m hm using h
  refine ⟨S.sup m,fun z hz ↦ ?_⟩
  have le := Finset.le_sup (f := m) hz
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le le
  have hq := k.toSubalgebra.pow_mem (hm z) (p^j : ℕ)
  rw [←pow_mul,←pow_add,←hj] at hq
  exact mem_separableClosure_iff.mp hq

/-- Although k^(1/q)/k can have infinite degree, a finite coefficient list only
needs a finite subextension of the algebraic closure. -/
theorem finite_constant_root_extension (k Ω : Type*) [Field k] [Field Ω]
    [Algebra k Ω] [Algebra.IsAlgebraic k Ω] (p e : ℕ) [ExpChar Ω p] [PerfectRing Ω p]
    (S : Finset k) : ∃ T : IntermediateField k Ω, FiniteDimensional k T ∧
      ∀ a ∈ S, ∃ b : T, b^(p^e) = algebraMap k T a := by
  classical
  let root := fun a : k ↦ (iterateFrobeniusEquiv Ω p e).symm (algebraMap k Ω a)
  let U := S.image root
  let T := IntermediateField.adjoin k (U : Set Ω)
  refine ⟨T,IntermediateField.finiteDimensional_adjoin (fun z _ ↦
    (Algebra.IsAlgebraic.isAlgebraic (R := k) z).isIntegral),?_⟩
  intro a ha
  refine ⟨⟨root a,IntermediateField.subset_adjoin k _ (Finset.mem_image.mpr ⟨a,ha,rfl⟩)⟩,?_⟩
  apply Subtype.ext
  change (iterateFrobeniusEquiv Ω p e) ((iterateFrobeniusEquiv Ω p e).symm _) = _
  exact RingEquiv.apply_symm_apply _ _

end TruthMines.Core.Algebra.FiniteNormalization
