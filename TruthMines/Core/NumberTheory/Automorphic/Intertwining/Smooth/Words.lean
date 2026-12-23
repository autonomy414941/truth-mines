/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Intertwining.Smooth.Simple

/-! # Reduced words and the normalized smooth Weyl map -/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.NumberTheory.Automorphic.Intertwining.Smooth

noncomputable section

section

open Matrix MeasureTheory Polynomial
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

theorem genericParameter_weylTwist {α : Fin n → ℂˣ} (hα : GenericParameter v α)
    (w : Equiv.Perm (Fin n)) : GenericParameter v (weylTwist w α) := by
  intro i j hij
  exact hα (w.symm i) (w.symm j) (w.symm.injective.ne hij)

/-- The precise split-pole condition for an individual normalized Weyl map.
Unrelated root hyperplanes do not impose conditions on this map. -/
def WeylPoleFree (w : Equiv.Perm (Fin n)) (α : Fin n → ℂˣ) : Prop :=
  ∀ p : WeylInversion w, inversionRootRatio w α p ≠ (q : ℂ)

theorem GenericParameter.weylPoleFree {α : Fin n → ℂˣ} (hα : GenericParameter v α)
    (w : Equiv.Perm (Fin n)) : WeylPoleFree v w α := by
  intro p
  exact hα (w.symm p.val.2) (w.symm p.val.1) p.property.2.ne

theorem WeylPoleFree.of_chamber {w : Equiv.Perm (Fin n)} {α : Fin n → ℂˣ}
    (hc : SphericalIntertwiningChamber w α) : WeylPoleFree v w α :=
  fun p => rootRatio_ne_q_of_norm_lt v _ (hc p)

theorem weylPoleFree_step (w : Equiv.Perm (Fin n)) (h : IsSimpleRoot i j)
    (ha : w.symm i < w.symm j) (α : Fin n → ℂˣ) (hp : WeylPoleFree v (s*w) α) :
    WeylPoleFree v w α ∧ (weylTwist w α i : ℂ)/weylTwist w α j ≠ (q : ℂ) := by
  constructor
  · intro p
    simpa only [inversionRatio_step_inl w h ha α p] using
      hp (simpleMulInversionEquiv w h ha (Sum.inl p))
  · simpa only [inversionRatio_step_inr w h ha α ()] using
      hp (simpleMulInversionEquiv w h ha (Sum.inr ()))

def wordAtLevel (U : OpenSubgroup Kv) (α : Fin n → ℂˣ) {w : Equiv.Perm (Fin n)}
    (W : ReducedSimpleWord w) (ψ : rightLevel v U) : rightLevel v U :=
  match W with
  | .one => ψ
  | @ReducedSimpleWord.step _ w a b h _ P =>
    normalizedRootAtLevel v h U (rootCutoffLevel v h U) (rootCutoffLevel_spec v h U)
      (wordAtLevel U α P ψ) ((weylTwist w α a : ℂ) / weylTwist w α b)

theorem wordAtLevel_rational (U : OpenSubgroup Kv) (S : Set ℂ) (hS : ∀ t ∈ S, t ≠ 0)
    (α : Fin n → ℂˣ) (e : Fin n → ℕ)
    {w : Equiv.Perm (Fin n)} (W : ReducedSimpleWord w)
    (hgen : ∀ t ∈ S, WeylPoleFree v w (parameterCurve α e t)) (ψ : rightLevel v U)
    (c : Kv ⧸ U.toSubgroup) :
    RationalOn S (fun t => rightLevelEval v U (wordAtLevel v U (parameterCurve α e t) W ψ) c) := by
  induction W generalizing c with
  | one =>
    change RationalOn S (fun _ => rightLevelEval v U ψ c)
    exact RationalOn.const _
  | @step w i j h ha P ih =>
    let z (t : ℂ) := (weylTwist w (parameterCurve α e t) i : ℂ) /
      weylTwist w (parameterCurve α e t) j
    have hz : RationalOn S z := parameterCurve_ratio S hS α e (w.symm i) (w.symm j)
    have hpole (t : ℂ) (ht : t ∈ S) : 1-(q : ℂ)⁻¹*z t ≠ 0 :=
      simplePoleDen_ne_zero v (z t) (weylPoleFree_step v w h ha _ (hgen t ht)).2
    exact normalizedRootAtLevel_rational v h U (rootCutoffLevel v h U)
      (rootCutoffLevel_spec v h U) S (fun t => wordAtLevel v U (parameterCurve α e t) P ψ)
      (ih (fun t ht => (weylPoleFree_step v w h ha _ (hgen t ht)).1)) z hz hpole c

def sphericalRootProduct (w : Equiv.Perm (Fin n)) (α : Fin n → ℂˣ) : ℂ :=
  ∏ p : WeylInversion w, gindikinKarpelevichFactor v (inversionRootRatio w α p)

private theorem sphericalRootProduct_step (w : Equiv.Perm (Fin n)) (h : IsSimpleRoot i j)
    (ha : w.symm i < w.symm j) (α : Fin n → ℂˣ) :
    sphericalRootProduct v (s*w) α =
      sphericalRootProduct v w α * gindikinKarpelevichFactor v ((weylTwist w α i : ℂ) /
        (weylTwist w α j : ℂ)) :=
  inversionRatio_product_step w h ha α (gindikinKarpelevichFactor v)

theorem wordAtLevel_agrees_haarintegral (U : OpenSubgroup Kv) (α : Fin n → ℂˣ)
    {w : Equiv.Perm (Fin n)} (W : ReducedSimpleWord w)
    (hc : SphericalIntertwiningChamber w α) (ψ : rightLevel v U) :
    (wordAtLevel v U α W ψ).val =
      (sphericalRootProduct v w α)⁻¹ • compactPictureEquiv v (weylTwist w α)
        (fullStandardIntertwiningMap v α w hc (compactExtend v α ψ.val)) := by
  induction W with
  | one =>
    have := weylInversion_one_isEmpty n
    simp only [wordAtLevel,sphericalRootProduct,Fintype.prod_empty,inv_one,one_smul,
      fullStandardIntertwiningMap_at_one]
    change ψ.val = compactPictureEquiv v α ((compactPictureEquiv v α).symm ψ.val)
    simp
  | @step w i j h ha P ih =>
    let hp := sphericalIntertwiningChamber_step α w h ha hc
    let β := weylTwist w α
    let r : ℂ := (β i : ℂ)/β j
    let wψ := wordAtLevel v U α P ψ
    change (normalizedRootAtLevel v h U (rootCutoffLevel v h U) (rootCutoffLevel_spec v h U)
      wψ r).val = _
    rw [normalizedRootAtLevel_eq_preexisting v h U _ _ wψ β hp.2]
    have hh : compactExtend v β wψ.val =
        (sphericalRootProduct v w α)⁻¹ •
          fullStandardIntertwiningMap v α w hp.1 (compactExtend v α ψ.val) := by
      change (compactPictureEquiv v β).symm wψ.val = _
      change (compactPictureEquiv v β).symm (wordAtLevel v U α P ψ).val = _
      rw [ih hp.1,map_smul,LinearEquiv.symm_apply_apply]
    rw [hh,map_smul,map_smul,smul_smul]
    rw [sphericalRootProduct_step v w h ha α,_root_.mul_inv_rev]
    rw [fullStandardIntertwiningMap_comp_step v α w h ha hc]
    rfl

/-- Every reduced word is the same rationally normalized map on each compact
level, by equality with one actual Haar integral in a common chamber. -/
theorem wordAtLevel_independent (U : OpenSubgroup Kv) (α : Fin n → ℂˣ)
    {w : Equiv.Perm (Fin n)} (hα : WeylPoleFree v w α) (W W' : ReducedSimpleWord w)
    (ψ : rightLevel v U) : wordAtLevel v U α W ψ = wordAtLevel v U α W' ψ := by
  let A := parameterCurve α descentExponents
  let S : Set ℂ := {t | t ≠ 0 ∧ WeylPoleFree v w (A t)}
  have hS (t : ℂ) (ht : t ∈ S) : t ≠ 0 := ht.1
  have hgen (t : ℂ) (ht : t ∈ S) : WeylPoleFree v w (A t) := ht.2
  obtain ⟨ε,hε,hcut⟩ := exists_full_curve_chamber v α
  let D : Set ℂ := {t | t ≠ 0 ∧ ‖t‖ < ε}
  have hDS : D ⊆ S := fun t ht => ⟨ht.1,((hcut t ht.1 ht.2).2).weylPoleFree v w⟩
  have h1 : (1 : ℂ) ∈ S := by
    refine ⟨one_ne_zero,?_⟩
    simpa only [A,parameterCurve_one] using hα
  have hD (t : ℂ) (ht : t ∈ D) : wordAtLevel v U (A t) W ψ = wordAtLevel v U (A t) W' ψ := by
    have hq : 1 < (q : ℝ) := by
      exact_mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm v)
    have hc : SphericalIntertwiningChamber w (A t) := by
      intro p
      exact ((hcut t ht.1 ht.2).1 _ _ p.property.2).trans (inv_lt_one_of_one_lt₀ hq)
    apply Subtype.ext
    rw [wordAtLevel_agrees_haarintegral v U (A t) W hc ψ,
      wordAtLevel_agrees_haarintegral v U (A t) W' hc ψ]
  apply rightLevelEval_injective
  funext c
  have hh := (wordAtLevel_rational v U S hS α descentExponents W hgen ψ c).unique_from
    (wordAtLevel_rational v U S hS α descentExponents W' hgen ψ c)
    (puncturedDisk_infinite ε hε) hDS
    (fun t ht => congrArg (fun f => rightLevelEval v U f c) (hD t ht)) 1 h1
  simpa only [parameterCurve_one] using hh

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
local notation "s" => Equiv.swap i j

/-- Compose the actual normalized simple intertwining maps along a reduced word. -/
def normalizedWordMap (α : Fin n → ℂˣ)
    {w : Equiv.Perm (Fin n)} (W : ReducedSimpleWord w) :
    WeylPoleFree v w α → (unramifiedPrincipalSeries v α).IntertwiningMap
      (unramifiedPrincipalSeries v (weylTwist w α)) :=
  match W with
  | .one => fun _ => Representation.IntertwiningMap.id (unramifiedPrincipalSeries v α)
  | .step w h ha P => fun hp =>
    let hs := weylPoleFree_step v w h ha α hp
    (genuineNormalizedSimple v h (weylTwist w α) hs.2).comp (normalizedWordMap α P hs.1)

private theorem normalizedWordMap_compact (U : OpenSubgroup Kv) (α : Fin n → ℂˣ)
    {w : Equiv.Perm (Fin n)} (W : ReducedSimpleWord w) (hα : WeylPoleFree v w α)
    (ψ : rightLevel v U) :
    compactPictureEquiv v (weylTwist w α) (normalizedWordMap v α W hα (compactExtend v α ψ.val)) =
      (wordAtLevel v U α W ψ).val := by
  induction W with
  | one =>
    change compactPictureEquiv v α ((compactPictureEquiv v α).symm ψ.val) = ψ.val
    simp
  | @step w i j h ha P ih =>
    let b := weylTwist w α
    let c := weylTwist (Equiv.swap i j) b
    let hs := weylPoleFree_step v w h ha α hα
    change compactPictureEquiv v c
      (genuineNormalizedSimple v h b hs.2 (normalizedWordMap v α P hs.1 (compactExtend v α ψ.val))) = _
    rw [genuineNormalizedSimple_compact,ih hs.1]
    exact rootCompactFn_from_level v h _ U _ _ (wordAtLevel v U α P ψ)

theorem normalizedWordMap_independent (α : Fin n → ℂˣ)
    {w : Equiv.Perm (Fin n)} (hα : WeylPoleFree v w α) (W W' : ReducedSimpleWord w) :
    normalizedWordMap v α W hα = normalizedWordMap v α W' hα := by
  apply DFunLike.ext _ _
  intro f
  let E := compactPictureEquiv v α
  let ψ := E f
  let U := compactStabilizer v ψ
  let f' := compactStabilizerElement v ψ
  have hf : compactExtend v α f'.val = f := E.symm_apply_apply f
  apply (compactPictureEquiv v (weylTwist w α)).injective
  calc
    _ = (wordAtLevel v U α W f').val :=
      (congrArg (fun f₀ => compactPictureEquiv v (weylTwist w α)
        (normalizedWordMap v α W hα f₀)) hf.symm).trans (normalizedWordMap_compact v U α W hα f')
    _ = (wordAtLevel v U α W' f').val :=
      congrArg Subtype.val (wordAtLevel_independent v U α hα W W' f')
    _ = _ :=
      (normalizedWordMap_compact v U α W' hα f').symm.trans
        (congrArg (fun f₀ => compactPictureEquiv v (weylTwist w α)
          (normalizedWordMap v α W' hα f₀)) hf)

def chosenReducedWord (w : Equiv.Perm (Fin n)) : ReducedSimpleWord w :=
  Classical.choice (reducedSimpleWord_exists w)

/-- The genuine normalized smooth Weyl intertwiner on the nonpole domain
for the particular Weyl element, independent of the reduced word. -/
def normalizedWeylMapOn (α : Fin n → ℂˣ) (w : Equiv.Perm (Fin n))
    (hα : WeylPoleFree v w α) : (unramifiedPrincipalSeries v α).IntertwiningMap
      (unramifiedPrincipalSeries v (weylTwist w α)) :=
  normalizedWordMap v α (chosenReducedWord w) hα

/-- The same operator on the uniform parameter domain for the full Weyl action. -/
def normalizedWeylMap (α : Fin n → ℂˣ) (hα : GenericParameter v α) (w : Equiv.Perm (Fin n)) :
    (unramifiedPrincipalSeries v α).IntertwiningMap
      (unramifiedPrincipalSeries v (weylTwist w α)) :=
  normalizedWeylMapOn v α w (hα.weylPoleFree v w)

theorem normalizedWeylMap_one (α : Fin n → ℂˣ) (hα : GenericParameter v α) :
    normalizedWeylMap v α hα (1 : Equiv.Perm (Fin n)) =
      Representation.IntertwiningMap.id (unramifiedPrincipalSeries v α) :=
  normalizedWordMap_independent v α (hα.weylPoleFree v 1) (chosenReducedWord 1) ReducedSimpleWord.one

theorem normalizedWeylMap_step (α : Fin n → ℂˣ) (hα : GenericParameter v α)
    (w : Equiv.Perm (Fin n)) (h : IsSimpleRoot i j) (ha : w.symm i < w.symm j) :
    normalizedWeylMap v α hα (s*w) =
      (genuineNormalizedSimple v h (weylTwist w α) ((genericParameter_weylTwist v hα w) i j h.lt.ne)).comp
        (normalizedWeylMap v α hα w) :=
  normalizedWordMap_independent v α (hα.weylPoleFree v (s*w)) (chosenReducedWord (s*w))
    (ReducedSimpleWord.step w h ha (chosenReducedWord w))

/-- The actual Haar formula on the entire chamber for this Weyl element;
noninverted roots are not subject to any genericity hypothesis. -/
theorem normalizedWeylMap_eq_integral (α : Fin n → ℂˣ)
    (w : Equiv.Perm (Fin n)) (hc : SphericalIntertwiningChamber w α)
    (f : UnramifiedPrincipalSeriesSpace v α) :
    normalizedWeylMapOn v α w (WeylPoleFree.of_chamber v hc) f =
      (sphericalRootProduct v w α)⁻¹ • (fullStandardIntertwiningMap v α w hc f) := by
  let ψ := compactPictureEquiv v α f
  let U := compactStabilizer v ψ
  let f' := compactStabilizerElement v ψ
  let W := chosenReducedWord w
  let hα := WeylPoleFree.of_chamber v hc
  have hf : compactExtend v α f'.val = f := (compactPictureEquiv v α).symm_apply_apply f
  apply (compactPictureEquiv v (weylTwist w α)).injective
  change compactPictureEquiv v (weylTwist w α) (normalizedWordMap v α W hα f) = _
  have hh : compactPictureEquiv v (weylTwist w α) (normalizedWordMap v α W hα f) =
      (wordAtLevel v U α W f').val :=
    (congrArg (fun f₀ => compactPictureEquiv v (weylTwist w α)
      (normalizedWordMap v α W hα f₀)) hf.symm).trans (normalizedWordMap_compact v U α W hα f')
  rw [hh,wordAtLevel_agrees_haarintegral v U α W hc f',hf,map_smul]

/-- The fixed compact coordinates of the individual nonpole operator. -/
def normalizedWeylCompactOn (α : Fin n → ℂˣ) (w : Equiv.Perm (Fin n))
    (hα : WeylPoleFree v w α) : compactPictureSpace (n := n) v →ₗ[ℂ] compactPictureSpace (n := n) v :=
  ((compactPictureEquiv v (weylTwist w α)).toLinearMap.comp
    (normalizedWeylMapOn v α w hα).toLinearMap).comp (compactPictureEquiv v α).symm.toLinearMap

/-- Parameter-independent compact coordinates make full Weyl composition a
literal equality of linear maps on one space. -/
def normalizedWeylCompact (α : Fin n → ℂˣ) (hα : GenericParameter v α)
    (w : Equiv.Perm (Fin n)) : compactPictureSpace (n := n) v →ₗ[ℂ] compactPictureSpace (n := n) v :=
  normalizedWeylCompactOn v α w (hα.weylPoleFree v w)

theorem normalizedWeylCompact_step (α : Fin n → ℂˣ) (hα : GenericParameter v α)
    (w : Equiv.Perm (Fin n)) (h : IsSimpleRoot i j) (ha : w.symm i < w.symm j) :
    normalizedWeylCompact v α hα (s*w) =
      (rootCompactLinear v h ((weylTwist w α i : ℂ)/weylTwist w α j)).comp
        (normalizedWeylCompact v α hα w) := by
  apply LinearMap.ext
  intro f
  change compactPictureEquiv v (weylTwist (s*w) α)
    (normalizedWeylMap v α hα (s*w) ((compactPictureEquiv v α).symm f)) =
      rootCompactLinear v h ((weylTwist w α i : ℂ)/weylTwist w α j)
        (compactPictureEquiv v (weylTwist w α)
          (normalizedWeylMap v α hα w ((compactPictureEquiv v α).symm f)))
  rw [normalizedWeylMap_step v α hα w h ha]
  exact genuineNormalizedSimple_compact v h (weylTwist w α)
    ((genericParameter_weylTwist v hα w) i j h.lt.ne) _

/-- Its finite-level representative is the continued word on precisely that
level, with no change to the fixed compact identification. -/
theorem normalizedWeylCompact_at_level (U : OpenSubgroup Kv)
    (α : Fin n → ℂˣ) (w : Equiv.Perm (Fin n)) (hα : WeylPoleFree v w α)
    (ψ : rightLevel v U) :
    normalizedWeylCompactOn v α w hα ψ.val =
      (wordAtLevel v U α (chosenReducedWord w) ψ).val := by
  exact normalizedWordMap_compact v U α (chosenReducedWord w) hα ψ

end

end

end TruthMines.Core.NumberTheory.Automorphic.Intertwining.Smooth
