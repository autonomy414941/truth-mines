/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Intertwining.Smooth.Parameters

/-! # Translations on compact levels and their rational dependence -/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.NumberTheory.Automorphic.Intertwining.Smooth

noncomputable section

section

open Matrix MeasureTheory Metric Filter Topology Polynomial
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.Intertwining
open TruthMines.Core.LinearAlgebra.GeneralLinear


variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
variable (v : FinPlace K) {i j : Fin n}
local notation "Fv" => Place.Completion (Place.fin v)
local notation "Gv" => FinitePlaceGL n v
local notation "Kv" => finitePlaceIntegralSubgroup n v
local notation "Bv" => upperBorel (F := Fv) n
local notation "q" => v.asIdeal.absNorm

/-- The compact right stabilizer is open, directly by smoothness of the genuine model. -/
def compactStabilizer (ψ : compactPictureSpace (n := n) v) : OpenSubgroup Kv := by
  let α : Fin n → ℂˣ := fun _ => 1
  let f := compactExtend v α ψ
  refine ⟨rightFunctionStabilizer ψ.val,?_⟩
  have he : (rightFunctionStabilizer ψ.val : Set Kv) =
      (Subtype.val : Kv → Gv) ⁻¹' {u | unramifiedPrincipalSeries v α u f = f} := by
    ext u
    constructor
    · intro hu
      exact compactExtend_fixed_right v α ψ u hu
    · intro hu k
      have h := congrArg (fun x : UnramifiedPrincipalSeriesSpace v α => x.val.val k.val) hu
      change (compactExtend v α ψ).val.val (k*u).val = (compactExtend v α ψ).val.val k.val at h
      simpa only [compactExtend_at_compact] using h
  change IsOpen (rightFunctionStabilizer ψ.val : Set Kv)
  rw [he]
  exact (unramifiedPrincipalSeries_isSmooth v α f).preimage continuous_subtype_val

def compactStabilizerElement (ψ : compactPictureSpace (n := n) v) :
    rightLevel v (compactStabilizer v ψ) := by
  refine ⟨ψ,?_⟩
  intro a u hu
  change ∀ k : Kv, ψ.val (k*u) = ψ.val k at hu
  exact hu a

def ambientOpenLevel (U : OpenSubgroup Kv) : OpenSubgroup Gv := by
  refine ⟨U.toSubgroup.map (Kv).subtype,?_⟩
  change IsOpen (Subtype.val '' (U : Set Kv))
  exact (finitePlaceIntegralSubgroup_isOpen n v).isOpenMap_subtype_val _ U.isOpen

def compactConjugationHom (g : Gv) : Kv →* Gv where
  toFun u := g⁻¹*u.val*g
  map_one' := by simp
  map_mul' u w := by
    change g⁻¹*(u.val*w.val)*g = (g⁻¹*u.val*g)*(g⁻¹*w.val*g)
    group

/-- A single open group works for the translated vector for every inducing parameter. -/
def shiftedLevel (g : Gv) (U : OpenSubgroup Kv) : OpenSubgroup Kv :=
  ⟨(ambientOpenLevel v U).toSubgroup.comap (compactConjugationHom v g),
    (ambientOpenLevel v U).isOpen.preimage
      ((continuous_const.mul continuous_subtype_val).mul_const g)⟩

def compactTranslation (α : Fin n → ℂˣ) (g : Gv) :
    compactPictureSpace (n := n) v →ₗ[ℂ] compactPictureSpace (n := n) v :=
  ((compactPictureEquiv v α).toLinearMap.comp (unramifiedPrincipalSeries v α g)).comp
    (compactPictureEquiv v α).symm.toLinearMap

@[simp] theorem compactTranslation_apply (α : Fin n → ℂˣ) (g : Gv)
    (ψ : compactPictureSpace (n := n) v) (u : Kv) :
    (compactTranslation v α g ψ).val u = (compactExtend v α ψ).val.val (u.val*g) := rfl

def compactTranslationAtLevel (α : Fin n → ℂˣ) (g : Gv) (U : OpenSubgroup Kv)
    (ψ : rightLevel v U) : rightLevel v (shiftedLevel v g U) := by
  refine ⟨compactTranslation v α g ψ.val,?_⟩
  intro a u hu
  change u ∈ (ambientOpenLevel v U).toSubgroup.comap (compactConjugationHom v g) at hu
  obtain ⟨w,hwU,hw⟩ := hu
  have hf := compactExtend_fixed_right v α ψ.val w (fun k => ψ.property k w hwU)
  have he := congrArg (fun f : UnramifiedPrincipalSeriesSpace v α =>
    f.val.val (a.val*g)) hf
  change (compactExtend v α ψ.val).val.val (a.val*g*w.val) =
    (compactExtend v α ψ.val).val.val (a.val*g) at he
  have hp : (a*u).val*g = a.val*g*w.val := by
    change a.val*u.val*g = a.val*g*w.val
    rw [show w.val = g⁻¹*u.val*g from hw]
    group
  simpa only [compactTranslation_apply,hp] using he

theorem parameterCurve_normalizedCharacter (S : Set ℂ) (hS : ∀ t ∈ S, t ≠ 0)
    (α : Fin n → ℂˣ) (e : Fin n → ℕ) (b : Bv) :
    RationalOn S (fun t => (normalizedUnramifiedCharacter v (parameterCurve α e t) b : ℂ)) := by
  have hprod := RationalOn.finset_prod (Finset.univ : Finset (Fin n))
    (fun a t => (parameterCurve α e t a : ℂ) ^ v.ord (upperBorelDiagonal n b a))
    (fun a _ => (parameterCurve_coordinate S hS α e a).zpow
      (fun _ _ => Units.ne_zero _) (v.ord (upperBorelDiagonal n b a)))
  apply (hprod.mul (RationalOn.const (D := S) (borelHalfModulus v n b : ℂ))).congr
  intro t _
  simp [normalizedUnramifiedCharacter,unramifiedBorelCharacter,Units.val_zpow_eq_zpow_val]

/-- The full local group acts rationally on parameterized compact vectors; the
open output level is independent of the parameter and of the vector. -/
theorem compactTranslation_rational (S : Set ℂ) (hS : ∀ t ∈ S, t ≠ 0)
    (α : Fin n → ℂˣ) (e : Fin n → ℕ) (g : Gv) (U : OpenSubgroup Kv)
    (ψ : ℂ → rightLevel v U)
    (hψ : ∀ c : Kv ⧸ U.toSubgroup, RationalOn S (fun t => rightLevelEval v U (ψ t) c))
    (c : Kv ⧸ (shiftedLevel v g U).toSubgroup) :
    RationalOn S (fun t => rightLevelEval v (shiftedLevel v g U)
      (compactTranslationAtLevel v (parameterCurve α e t) g U (ψ t)) c) := by
  obtain ⟨b,hb,k,hk,he⟩ := finitePlace_iwasawa n v (c.out.val*g)
  let b' : Bv := ⟨b,hb⟩
  let k' : Kv := ⟨k,hk⟩
  have hp : c.out.val*g = b'.val*k'.val := he
  apply ((parameterCurve_normalizedCharacter v S hS α e b').mul
    (hψ (QuotientGroup.mk k'))).congr
  intro t _
  rw [rightLevelEval_at_rep]
  change _ = (compactTranslation v (parameterCurve α e t) g (ψ t).val).val c.out
  rw [compactTranslation_apply,hp,compactExtend_at_bk]

/-- The normalized rational root operator preserves the chosen open right level. -/
def normalizedRootAtLevel (h : IsSimpleRoot i j) (U : OpenSubgroup Kv) (L : ℕ)
    (hL : StableCompactLevel v h U L) (ψ : rightLevel v U) (z : ℂ) : rightLevel v U :=
  ⟨rootNormalizedCompactVector v h U L hL ψ.val ψ.property z,fun g u hu =>
    congrArg (fun p : ℂ[X] => p.eval z/(1-(q : ℂ)⁻¹*z))
      (rootNumerator_right_integral_level v h U L hL ψ.val ψ.property g u hu)⟩

@[simp] theorem normalizedRootAtLevel_apply (h : IsSimpleRoot i j) (U : OpenSubgroup Kv)
    (L : ℕ) (hL : StableCompactLevel v h U L) (ψ : rightLevel v U) (z : ℂ) (g : Kv) :
    (normalizedRootAtLevel v h U L hL ψ z).val.val g =
      rootNormalizedAt v h ψ.val g L z := rfl

theorem normalizedRootAtLevel_rational (h : IsSimpleRoot i j) (U : OpenSubgroup Kv) (L : ℕ)
    (hL : StableCompactLevel v h U L) (S : Set ℂ) (ψ : ℂ → rightLevel v U)
    (hψ : ∀ c : Kv ⧸ U.toSubgroup, RationalOn S (fun t => rightLevelEval v U (ψ t) c))
    (r : ℂ → ℂ) (hr : RationalOn S r) (hd : ∀ t ∈ S, 1-(q : ℂ)⁻¹*r t ≠ 0)
    (c : Kv ⧸ U.toSubgroup) :
    RationalOn S (fun t => rightLevelEval v U (normalizedRootAtLevel v h U L hL (ψ t) (r t)) c) := by
  have hden : RationalOn S (fun t => 1-(q : ℂ)⁻¹*r t) := by
    apply ((RationalOn.const (D := S) 1).add
      ((RationalOn.const (D := S) (-((q : ℂ)⁻¹))).mul hr)).congr
    intro t _
    ring
  exact (rightLevel_polynomial_evaluation v U S ψ r hr hψ
    (rootNumeratorLinear v h U L hL c.out)).div hden hd

end

section

open Matrix MeasureTheory Filter Topology Polynomial
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.Intertwining


variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
variable (v : FinPlace K) {i j : Fin n}
local notation "Fv" => Place.Completion (Place.fin v)
local notation "Gv" => FinitePlaceGL n v
local notation "Kv" => finitePlaceIntegralSubgroup n v
local notation "q" => v.asIdeal.absNorm
local notation "s" => Equiv.swap i j

private theorem compactTranslation_compactPictureEquiv (α : Fin n → ℂˣ) (g : Gv)
    (f : UnramifiedPrincipalSeriesSpace v α) :
    compactTranslation v α g (compactPictureEquiv v α f) =
      compactPictureEquiv v α (unramifiedPrincipalSeries v α g f) := by
  simp [compactTranslation,LinearMap.comp_apply]

private theorem compactExtend_compactTranslation (α : Fin n → ℂˣ) (g : Gv)
    (ψ : compactPictureSpace (n:=n) v) :
    compactExtend v α (compactTranslation v α g ψ) = unramifiedPrincipalSeries v α g (compactExtend v α ψ) := by
  change (compactPictureEquiv v α).symm (compactTranslation v α g ψ) =
    unramifiedPrincipalSeries v α g ((compactPictureEquiv v α).symm ψ)
  simp [compactTranslation,LinearMap.comp_apply]

theorem normalizedRootAtLevel_eq_preexisting (h : IsSimpleRoot i j) (U : OpenSubgroup Kv)
    (L : ℕ) (hL : StableCompactLevel v h U L) (ψ : rightLevel v U) (α : Fin n → ℂˣ)
    (hr : ‖(α i : ℂ)/α j‖ < 1) :
    let z := (α i : ℂ)/α j
    (normalizedRootAtLevel v h U L hL ψ z).val =
      (gindikinKarpelevichFactor v z)⁻¹ •
        compactPictureEquiv v (weylTwist s α)
          (fullSimpleIntertwiningMap v α h hr (compactExtend v α ψ.val)) := by
  dsimp
  apply Subtype.ext
  funext g
  change rootNormalizedAt v h ψ.val g L ((α i : ℂ)/α j) =
    (gindikinKarpelevichFactor v ((α i : ℂ)/α j))⁻¹ *
      fullSimpleIntegral v α h (compactExtend v α ψ.val) g.val
  rw [rootNormalizedAt_eq_integral v h U L hL ψ.val ψ.property g α hr,div_eq_mul_inv,mul_comm]

private theorem normalizedRoot_translation_small (h : IsSimpleRoot i j)
    (U : OpenSubgroup Kv) (L : ℕ) (hL : StableCompactLevel v h U L)
    (g : Gv) (M : ℕ) (hM : StableCompactLevel v h (shiftedLevel v g U) M)
    (ψ : rightLevel v U) (α : Fin n → ℂˣ) (hr : ‖(α i : ℂ)/α j‖ < 1) :
    let z := (α i : ℂ)/α j
    normalizedRootAtLevel v h (shiftedLevel v g U) M hM
      (compactTranslationAtLevel v α g U ψ) z =
      compactTranslationAtLevel v (weylTwist s α) g U (normalizedRootAtLevel v h U L hL ψ z) := by
  dsimp
  apply Subtype.ext
  change (normalizedRootAtLevel v h (shiftedLevel v g U) M hM
    (compactTranslationAtLevel v α g U ψ) ((α i : ℂ)/α j)).val =
    compactTranslation v (weylTwist s α) g
      (normalizedRootAtLevel v h U L hL ψ ((α i : ℂ)/α j)).val
  rw [normalizedRootAtLevel_eq_preexisting v h _ M hM _ _ hr,
    normalizedRootAtLevel_eq_preexisting v h U L hL _ _ hr,map_smul]
  congr 1
  rw [compactTranslation_compactPictureEquiv]
  change compactPictureEquiv v (weylTwist s α)
    (fullSimpleIntertwiningMap v α h hr (compactExtend v α (compactTranslation v α g ψ.val))) = _
  rw [compactExtend_compactTranslation,(fullSimpleIntertwiningMap v α h hr).isIntertwining]

private theorem denominator_ne_of_generic (α : Fin n → ℂˣ) (hg : GenericParameter v α)
    (h : IsSimpleRoot i j) :
    1-(q : ℂ)⁻¹*((α i : ℂ)/α j) ≠ 0 := by
  have hq : (q : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.zero_lt_one.trans (NumberField.HeightOneSpectrum.one_lt_absNorm v)).ne'
  intro hz
  apply hg i j h.lt.ne
  have hh := sub_eq_zero.mp hz
  calc
    (α i : ℂ)/α j = (q : ℂ)*((q : ℂ)⁻¹*((α i : ℂ)/α j)) := by
      rw [← mul_assoc,mul_inv_cancel₀ hq,one_mul]
    _ = q := by rw [← hh,mul_one]

private theorem parameterCurve_weylTwist (α : Fin n → ℂˣ) (e : Fin n → ℕ)
    (t : ℂ) (w : Equiv.Perm (Fin n)) :
    parameterCurve (weylTwist w α) (e ∘ w.symm) t = weylTwist w (parameterCurve α e t) := by
  funext k
  by_cases ht : t ≠ 0 <;> simp [parameterCurve,weylTwist,ht]

/-- Rational continuation of the true compact intertwining relation applies to
every element of the local group, not only to the maximal compact subgroup. -/
theorem normalizedRoot_translation_generic (h : IsSimpleRoot i j)
    (U : OpenSubgroup Kv) (L : ℕ) (hL : StableCompactLevel v h U L)
    (g : Gv) (M : ℕ) (hM : StableCompactLevel v h (shiftedLevel v g U) M)
    (ψ : rightLevel v U) (α : Fin n → ℂˣ) (hα : GenericParameter v α) :
    let z := (α i : ℂ)/α j
    normalizedRootAtLevel v h (shiftedLevel v g U) M hM
      (compactTranslationAtLevel v α g U ψ) z =
      compactTranslationAtLevel v (weylTwist s α) g U (normalizedRootAtLevel v h U L hL ψ z) := by
  let A := parameterCurve α descentExponents
  let r (t : ℂ) : ℂ := (A t i : ℂ)/A t j
  let S : Set ℂ := {t | t ≠ 0 ∧ GenericParameter v (A t)}
  have hS (t : ℂ) (ht : t ∈ S) : t ≠ 0 := ht.1
  have hden (t : ℂ) (ht : t ∈ S) : 1-(q : ℂ)⁻¹*r t ≠ 0 :=
    denominator_ne_of_generic v (A t) ht.2 h
  have hr : RationalOn S r := parameterCurve_ratio S hS α descentExponents i j
  let f (t : ℂ) := normalizedRootAtLevel v h (shiftedLevel v g U) M hM
    (compactTranslationAtLevel v (A t) g U ψ) (r t)
  let f' (t : ℂ) := compactTranslationAtLevel v (weylTwist s (A t)) g U
    (normalizedRootAtLevel v h U L hL ψ (r t))
  have hf (c : Kv ⧸ (shiftedLevel v g U).toSubgroup) :
      RationalOn S (fun t => rightLevelEval v (shiftedLevel v g U) (f t) c) :=
    normalizedRootAtLevel_rational v h (shiftedLevel v g U) M hM S _
      (fun d => compactTranslation_rational v S hS α descentExponents g U (fun _ => ψ)
        (fun u => RationalOn.const (rightLevelEval v U ψ u)) d) r hr hden c
  have hf' (c : Kv ⧸ (shiftedLevel v g U).toSubgroup) :
      RationalOn S (fun t => rightLevelEval v (shiftedLevel v g U) (f' t) c) := by
    have hx := compactTranslation_rational v S hS (weylTwist s α)
      (descentExponents ∘ (Equiv.swap i j).symm) g U
      (fun t => normalizedRootAtLevel v h U L hL ψ (r t))
      (fun u => normalizedRootAtLevel_rational v h U L hL S (fun _ => ψ)
        (fun d => RationalOn.const (rightLevelEval v U ψ d)) r hr hden u) c
    simpa only [f',A,parameterCurve_weylTwist] using hx
  obtain ⟨ε,hε,hcut⟩ := exists_full_curve_chamber v α
  let D : Set ℂ := {t | t ≠ 0 ∧ ‖t‖ < ε}
  have hDS : D ⊆ S := fun t ht => ⟨ht.1,(hcut t ht.1 ht.2).2⟩
  have h1 : (1:ℂ) ∈ S := by
    refine ⟨one_ne_zero,?_⟩
    simpa only [A,parameterCurve_one] using hα
  have he (t : ℂ) (ht : t ∈ D) : f t = f' t := by
    have hq : 1 < (q : ℝ) := by
      exact_mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm v)
    exact normalizedRoot_translation_small v h U L hL g M hM ψ (A t)
      (((hcut t ht.1 ht.2).1 i j h.lt).trans (inv_lt_one_of_one_lt₀ hq))
  have hfin : f 1 = f' 1 := by
    apply rightLevelEval_injective
    funext c
    exact (hf c).unique_from (hf' c) (puncturedDisk_infinite ε hε) hDS
      (fun t ht => congrArg (fun w => rightLevelEval v (shiftedLevel v g U) w c) (he t ht)) 1 h1
  simpa only [f,f',A,r,parameterCurve_one] using hfin

end

end

end TruthMines.Core.NumberTheory.Automorphic.Intertwining.Smooth
