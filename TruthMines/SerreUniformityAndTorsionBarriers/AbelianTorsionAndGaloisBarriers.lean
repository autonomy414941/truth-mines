/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.AlgebraicGeometry.EffectiveEpi
import Mathlib.AlgebraicGeometry.Geometrically.Integral
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.Computability.Ackermann
import Mathlib.Data.Set.Card
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.NumberTheory.Height.Basic
import Mathlib.NumberTheory.NumberField.CMField
import TruthMines.SerreUniformityAndTorsionBarriers.SerreGaloisImageAndCmObstructions

/-!
# Abelian Torsion Conjecture, Effective-Epimorphism Base Change, and CM Galois Barriers

This module reproduces the verbatim definitions and `Statement` of Alpöge's
`TorsionConjecture.lean` and establishes pure-kernel structural reductions and
Galois-module barriers:

1. **Effective-Epimorphism Base-Change Injectivity & `TorsionCM` Reduction**:
   - `specMap_epi_of_field`: for any field `K` and nontrivial commutative ring `R` with
     `i : K →+* R`, `Spec.map (CommRingCat.ofHom i)` is a regular epimorphism (and hence
     an epimorphism) in `Scheme`, via `isRegularEpi_of_flat_of_surjective_of_isAffine`.
   - `baseChangePoint_injective`: the canonical base-change map
     `A.Point (RingHom.id K) → GeometricPoint A` is injective.
   - `baseChangePoint_galois_fixed`: every `K`-rational point is fixed by `arithmeticAction s`
     for all `s : Algebraic ≃ₐ[K] Algebraic`.
   - `torsionCM_second_conjunct_of_first`: the first conjunct of `TorsionCM X A`
     (bounding CM-fixed geometric torsion) unconditionally implies the second conjunct
     (bounding `K`-rational torsion).

2. **`Gal(Q̄/K)`-Action Laws and CM-Subfield / Cyclotomic Closure**:
   - `arithmeticAction_one`, `arithmeticAction_mul`, `arithmeticAction_inv`: exact
     contravariant group-action laws for `arithmeticAction` on `GeometricPoint A`.
   - `cmSubfield`: `{x : Algebraic | IsCM x}` forms a `Subfield Algebraic`.
   - `cmFieldProperties_cyclotomic`: unconditional proof of the first conjunct of
     `TorsionConjecture.CMFieldProperties` (`∀ ζ : Algebraic, IsOfFinOrder ζ → IsCM ζ`).

3. **Cross-File `g = 1` Elliptic Galois-Image Torsion-Exclusion Bridge**:
   - `elliptic_largeImage_excludes_rational_torsion_order`: connects `LargeImageAbove c`
     from `SerreGaloisImageAndCmObstructions.lean` to explicit prime-order exclusion of
     `F`-rational torsion on non-CM elliptic curves.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

namespace TruthMines.SerreUniformityAndTorsionBarriers

namespace TorsionConjecture

namespace AbelianSetting

open CategoryTheory AlgebraicGeometry MonObj NumberField IsDedekindDomain IntermediateField Height Module Matrix

abbrev Algebraic := AlgebraicClosure ℚ

abbrev Ground := IntermediateField ℚ Algebraic

structure AbelianVariety (K : Type) [Field K] extends Grp (Over (Spec (.of K))) where
  proper : IsProper X.hom
  integral : GeometricallyIntegral X.hom

variable {K : Ground} {R S : Type} [CommRing R] [CommRing S] {g h m n : ℕ}

noncomputable abbrev specMap (i : R →+* S) : Spec (.of S) ⟶ Spec (.of R) := Spec.map (CommRingCat.ofHom i)

namespace AbelianVariety

abbrev Point {F : Type} [Field F] (A : AbelianVariety F) (i : F →+* R) : Type := Over.mk (specMap i) ⟶ A.X

variable (A : AbelianVariety K)

noncomputable def dimension : ℕ := ((topologicalKrullDim A.X.left).unbotD 0).toNat

end AbelianVariety

end AbelianSetting

noncomputable section

namespace TorsionPoints

open Module Matrix

def bound (g d : ℕ) : ℕ := (ack 6 (g + 9) * d) ^ ack 6 (g + 9)

end TorsionPoints

end

noncomputable section

namespace TorsionPoints

open AbelianSetting CategoryTheory AlgebraicGeometry MonObj NumberField Module

attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable {K : Ground} (X : ℕ) (A B : AbelianVariety K)

abbrev GeometricPoint : Type := A.Point (algebraMap K Algebraic)

variable {A} in
def arithmeticAction (s : Algebraic ≃ₐ[K] Algebraic) (P : GeometricPoint A) : GeometricPoint A :=
  (Over.homMk (specMap (s : Algebraic →+* Algebraic)) (by
    simp only [Over.mk_hom, specMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    exact congrArg (fun f => Spec.map (CommRingCat.ofHom f)) (RingHom.ext s.commutes)) :
    Over.mk (specMap (algebraMap K Algebraic)) ⟶ Over.mk (specMap (algebraMap K Algebraic))) ≫ P

def IsCM (x : Algebraic) : Prop := ∃ y, ∀ e : Algebraic →+* ℂ, e y = starRingEnd ℂ (e x)

def TorsionCM : Prop :=
  {P : GeometricPoint A | IsOfFinOrder P ∧ ∀ s, (∀ x, IsCM x → s x = x) → arithmeticAction s P = P}.encard ≤ X ∧
    {P : A.Point (RingHom.id K) | IsOfFinOrder P}.encard ≤ X

def CMFieldProperties : Prop := (∀ ζ, IsOfFinOrder ζ → IsCM ζ) ∧ ∀ (F : Ground) [NumberField F],
  IsTotallyReal F ∨ IsCMField F → ∀ x ∈ F, IsCM x

end TorsionPoints

end

open AbelianSetting Module in
def Torsion : Prop := ∀ g d (K : Ground) [NumberField K] (A : AbelianVariety K), finrank ℚ K ≤ d → A.dimension ≤ g →
  TorsionPoints.TorsionCM (TorsionPoints.bound g d) A

def Statement : Prop :=
  Torsion ∧ TorsionPoints.CMFieldProperties

end TorsionConjecture

/-! ### Section 1: Effective-Epimorphism Base-Change Injectivity and `TorsionCM` Reduction -/

section BaseChangeReduction

open CategoryTheory AlgebraicGeometry MonObj TorsionConjecture.AbelianSetting TorsionConjecture.TorsionPoints

/-- For any field `F` and nontrivial commutative ring `R` with a ring homomorphism `i : F →+* R`,
`specMap i : Spec (.of R) ⟶ Spec (.of F)` is an epimorphism in `Scheme`. -/
theorem specMap_epi_of_field {F R : Type} [Field F] [CommRing R] [Nontrivial R] (i : F →+* R) :
    Epi (specMap i) := by
  have hflat : Flat (specMap i) := by
    rw [HasRingHomProperty.Spec_iff (P := @Flat)]
    let _ : Algebra F R := i.toAlgebra
    exact Module.Flat.of_free
  have hsurj : Surjective (specMap i) := ⟨fun y => by
    obtain ⟨m, hm⟩ := Ideal.exists_maximal R
    refine ⟨PrimeSpectrum.mk m hm.isPrime, ?_⟩
    apply PrimeSpectrum.ext
    have : y.asIdeal.IsPrime := y.isPrime
    have hbot : y.asIdeal = ⊥ := Ideal.eq_bot_of_prime y.asIdeal
    have : ((specMap i).base (PrimeSpectrum.mk m hm.isPrime)).asIdeal.IsPrime :=
      ((specMap i).base (PrimeSpectrum.mk m hm.isPrime)).isPrime
    have hbot2 : ((specMap i).base (PrimeSpectrum.mk m hm.isPrime)).asIdeal = ⊥ :=
      Ideal.eq_bot_of_prime _
    exact hbot2.trans hbot.symm⟩
  have : IsRegularEpi (specMap i) :=
    isRegularEpi_of_flat_of_surjective_of_isAffine (specMap i)
  infer_instance

/-- Canonical base-change map from `K`-rational points of `A` to geometric points `GeometricPoint A`. -/
noncomputable def baseChangePoint {K : Ground} {A : AbelianVariety K}
    (P : A.Point (RingHom.id K)) : GeometricPoint A :=
  (Over.homMk (specMap (algebraMap K Algebraic)) (by
    simp only [Over.mk_hom, specMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp]) :
    Over.mk (specMap (algebraMap K Algebraic)) ⟶ Over.mk (specMap (RingHom.id K))) ≫ P

/-- `baseChangePoint` is injective, by `Epi (specMap (algebraMap K Algebraic))`. -/
theorem baseChangePoint_injective {K : Ground} (A : AbelianVariety K) :
    Function.Injective (baseChangePoint (A := A)) := by
  intro P₁ P₂ hP
  have : Epi (specMap (algebraMap K Algebraic)) :=
    specMap_epi_of_field (algebraMap K Algebraic)
  have hleft : specMap (algebraMap K Algebraic) ≫ P₁.left =
      specMap (algebraMap K Algebraic) ≫ P₂.left := by
    have := congrArg CommaMorphism.left hP
    simpa [baseChangePoint] using this
  exact Over.OverMorphism.ext ((cancel_epi (specMap (algebraMap K Algebraic))).mp hleft)

/-- Every `K`-rational point of `A` is fixed by `arithmeticAction s` for every
`s : Algebraic ≃ₐ[K] Algebraic`. -/
theorem baseChangePoint_galois_fixed {K : Ground} {A : AbelianVariety K}
    (P : A.Point (RingHom.id K)) (s : Algebraic ≃ₐ[K] Algebraic) :
    arithmeticAction s (baseChangePoint P) = baseChangePoint P := by
  apply Over.OverMorphism.ext
  change specMap (s : Algebraic →+* Algebraic) ≫ (specMap (algebraMap K Algebraic) ≫ P.left) =
    specMap (algebraMap K Algebraic) ≫ P.left
  rw [← Category.assoc]
  congr 1
  simp only [specMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  exact congrArg (fun f => Spec.map (CommRingCat.ofHom f)) (RingHom.ext s.commutes)

/-- `baseChangePoint` preserves finite order (`IsOfFinOrder`). -/
theorem baseChangePoint_isOfFinOrder {K : Ground} {A : AbelianVariety K}
    (P : A.Point (RingHom.id K)) (hP : IsOfFinOrder P) :
    IsOfFinOrder (baseChangePoint P) := by
  obtain ⟨n, hn_pos, hn⟩ := isOfFinOrder_iff_pow_eq_one.mp hP
  refine isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn_pos, ?_⟩
  change (_ ≫ P) ^ n = 1
  rw [← MonObj.comp_pow, hn, MonObj.comp_one]

/-- Unconditional `TorsionCM` reduction: bounding CM-fixed geometric torsion points by `X`
already bounds `K`-rational torsion points by `X`. -/
theorem torsionCM_second_conjunct_of_first {K : Ground} (X : ℕ) (A : AbelianVariety K)
    (hCM : {P : GeometricPoint A | IsOfFinOrder P ∧
      ∀ s, (∀ x, IsCM x → s x = x) → arithmeticAction s P = P}.encard ≤ X) :
    {P : A.Point (RingHom.id K) | IsOfFinOrder P}.encard ≤ X := by
  have himg : (baseChangePoint (A := A)) '' {P : A.Point (RingHom.id K) | IsOfFinOrder P} ⊆
      {P : GeometricPoint A | IsOfFinOrder P ∧
        ∀ s, (∀ x, IsCM x → s x = x) → arithmeticAction s P = P} := by
    rintro Q ⟨P, hP, rfl⟩
    exact ⟨baseChangePoint_isOfFinOrder P hP, fun s _ => baseChangePoint_galois_fixed P s⟩
  have hle : ({P : A.Point (RingHom.id K) | IsOfFinOrder P}.encard) =
      ((baseChangePoint (A := A)) '' {P : A.Point (RingHom.id K) | IsOfFinOrder P}).encard :=
    ((baseChangePoint_injective A).injOn.encard_image).symm
  rw [hle]
  exact le_trans (Set.encard_mono himg) hCM

end BaseChangeReduction

/-! ### Section 2: `Gal(Q̄/K)`-Action Structure and CM-Subfield / Cyclotomic Closure -/

section GaloisAndCMStructure

open CategoryTheory AlgebraicGeometry MonObj TorsionConjecture.AbelianSetting TorsionConjecture.TorsionPoints

lemma arithmeticAction_one {K : Ground} {A : AbelianVariety K} (P : GeometricPoint A) :
    arithmeticAction (1 : Algebraic ≃ₐ[K] Algebraic) P = P := by
  apply Over.OverMorphism.ext
  change specMap (RingHom.id Algebraic) ≫ P.left = P.left
  simp [specMap]

lemma arithmeticAction_mul {K : Ground} {A : AbelianVariety K}
    (s t : Algebraic ≃ₐ[K] Algebraic) (P : GeometricPoint A) :
    arithmeticAction (s * t) P = arithmeticAction s (arithmeticAction t P) := by
  apply Over.OverMorphism.ext
  change specMap ((s * t : Algebraic ≃ₐ[K] Algebraic) : Algebraic →+* Algebraic) ≫ P.left =
    specMap (s : Algebraic →+* Algebraic) ≫ (specMap (t : Algebraic →+* Algebraic) ≫ P.left)
  rw [← Category.assoc]
  congr 1
  simp only [specMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  exact congrArg (fun f => Spec.map (CommRingCat.ofHom f)) (RingHom.ext fun _ => rfl)

lemma arithmeticAction_isOfFinOrder {K : Ground} {A : AbelianVariety K}
    (s : Algebraic ≃ₐ[K] Algebraic) {P : GeometricPoint A} (hP : IsOfFinOrder P) :
    IsOfFinOrder (arithmeticAction s P) := by
  obtain ⟨n, hn_pos, hn⟩ := isOfFinOrder_iff_pow_eq_one.mp hP
  refine isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn_pos, ?_⟩
  change (_ ≫ P) ^ n = 1
  rw [← MonObj.comp_pow, hn, MonObj.comp_one]

/-- `{x : Algebraic | IsCM x}` is a subfield of `Algebraic`. -/
def cmSubfield : Subfield Algebraic where
  carrier := {x : Algebraic | IsCM x}
  zero_mem' := ⟨0, fun e => by simp⟩
  one_mem' := ⟨1, fun e => by simp⟩
  add_mem' := by
    rintro a b ⟨ya, hya⟩ ⟨yb, hyb⟩
    exact ⟨ya + yb, fun e => by simp [hya e, hyb e]⟩
  neg_mem' := by
    rintro a ⟨ya, hya⟩
    exact ⟨-ya, fun e => by simp [hya e]⟩
  mul_mem' := by
    rintro a b ⟨ya, hya⟩ ⟨yb, hyb⟩
    exact ⟨ya * yb, fun e => by simp [hya e, hyb e]⟩
  inv_mem' := by
    rintro a ⟨ya, hya⟩
    exact ⟨ya⁻¹, fun e => by simp [hya e]⟩

/-- Unconditional proof of the first conjunct of `TorsionConjecture.CMFieldProperties`:
every root of unity `ζ : Algebraic` (`IsOfFinOrder ζ`) satisfies `IsCM ζ`. -/
theorem cmFieldProperties_cyclotomic :
    ∀ ζ : Algebraic, IsOfFinOrder ζ → IsCM ζ := by
  intro ζ hζ
  obtain ⟨n, hn_pos, hn⟩ := isOfFinOrder_iff_pow_eq_one.mp hζ
  refine ⟨ζ⁻¹, fun e => ?_⟩
  have he_pow : (e ζ) ^ n = 1 := by
    rw [← map_pow, hn, map_one]
  have hnorm : ‖e ζ‖ = 1 := by
    have hpow_norm : ‖e ζ‖ ^ n = 1 := by
      rw [← norm_pow, he_pow, norm_one]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hn_pos.ne').mp hpow_norm
  have hmul : starRingEnd ℂ (e ζ) * e ζ = 1 := by
    rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, hnorm, one_pow,
      Complex.ofReal_one]
  have he_ne : e ζ ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hmul
    exact zero_ne_one hmul
  rw [map_inv₀]
  exact (eq_inv_of_mul_eq_one_left hmul).symm

end GaloisAndCMStructure

/-! ### Section 3: Cross-File `g = 1` Elliptic Galois-Module Torsion-Exclusion Bridge -/

section EllipticTorsionBridge

open NumberField Module WeierstrassCurve
open scoped Classical

/-- Under `SerreUniformityQuestion.LargeImageAbove c`, any `F`-rational torsion point `P`
of prime order `p > c * [F : ℚ]^4` on a non-CM elliptic curve `W / F` must be `0`. -/
theorem elliptic_largeImage_excludes_rational_torsion_order {c : ℕ}
    (hLarge : SerreUniformityQuestion.LargeImageAbove c)
    (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) [W.IsElliptic]
    (hnoCM : SerreUniformityQuestion.GaloisImages.WithoutComplexMultiplication W)
    (p : ℕ) (hp : p.Prime) (hBp : c * finrank ℚ F ^ 4 < p)
    (P : SerreUniformityQuestion.GaloisImages.Points W) (hpP : p • P = 0)
    (hPrat : ∀ σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F,
      SerreUniformityQuestion.GaloisImages.arithmeticAction W σ P = P) :
    P = 0 :=
  (largeImageAbove_implies_rational_torsion_prime_bound hLarge F W hnoCM p hp hBp).1 P hpP hPrat

end EllipticTorsionBridge

end TruthMines.SerreUniformityAndTorsionBarriers
