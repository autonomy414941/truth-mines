/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Intertwining.Smooth.Covariance

/-! # The normalized simple operator on genuine smooth vectors -/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.NumberTheory.Automorphic.Intertwining.Smooth

noncomputable section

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

private theorem levelVector_ext {U : OpenSubgroup Kv} {f g : rightLevel v U}
    (h : ∀ k, f.val.val k = g.val.val k) : f = g :=
  Subtype.ext (Subtype.ext (funext h))

/-- At each fixed compact level the coherent normalized operator is linear. -/
def rootLinearAtLevel (h : IsSimpleRoot i j) (U : OpenSubgroup Kv)
    (L : ℕ) (hL : StableCompactLevel v h U L) (z : ℂ) : rightLevel v U →ₗ[ℂ] rightLevel v U where
  toFun ψ := normalizedRootAtLevel v h U L hL ψ z
  map_add' f g := by
    apply levelVector_ext v
    intro k
    change rootNormalizedAt v h (f+g).val k L z =
      rootNormalizedAt v h f.val k L z + rootNormalizedAt v h g.val k L z
    have hh := (rootNumeratorLinear v h U L hL k).map_add f g
    change rootNumerator v h (f+g).val k L =
      rootNumerator v h f.val k L + rootNumerator v h g.val k L at hh
    simp only [rootNormalizedAt,hh,eval_add,add_div]
  map_smul' c f := by
    apply levelVector_ext v
    intro k
    change rootNormalizedAt v h (c • f).val k L z = c*rootNormalizedAt v h f.val k L z
    have hh := (rootNumeratorLinear v h U L hL k).map_smul c f
    change rootNumerator v h (c • f.val) k L = c • rootNumerator v h f.val k L at hh
    simp only [rootNormalizedAt]
    change (rootNumerator v h (c • f.val) k L).eval z / (1-(q : ℂ)⁻¹*z) =
      c * ((rootNumerator v h f.val k L).eval z / (1-(q : ℂ)⁻¹*z))
    rw [hh,Polynomial.smul_eq_C_mul,eval_mul,eval_C,mul_div_assoc]

def rootCutoffLevel (h : IsSimpleRoot i j) (U : OpenSubgroup Kv) : ℕ :=
  Classical.choose (existsStableCompactLevel v h U)

theorem rootCutoffLevel_spec (h : IsSimpleRoot i j) (U : OpenSubgroup Kv) :
    StableCompactLevel v h U (rootCutoffLevel v h U) :=
  Classical.choose_spec (existsStableCompactLevel v h U)

def rootCompactFn (h : IsSimpleRoot i j) (z : ℂ)
    (ψ : compactPictureSpace (n := n) v) : compactPictureSpace (n := n) v :=
  let U := compactStabilizer v ψ
  (normalizedRootAtLevel v h U (rootCutoffLevel v h U) (rootCutoffLevel_spec v h U)
    (compactStabilizerElement v ψ) z).val

theorem rootCompactFn_from_level (h : IsSimpleRoot i j) (z : ℂ) (U : OpenSubgroup Kv)
    (L : ℕ) (hL : StableCompactLevel v h U L) (ψ : rightLevel v U) :
    rootCompactFn v h z ψ.val = (normalizedRootAtLevel v h U L hL ψ z).val := by
  apply Subtype.ext
  funext g
  let U₀ := compactStabilizer v ψ.val
  let ψ₀ := compactStabilizerElement v ψ.val
  have hEq := rootNumerator_independent_level v h U₀ U (rootCutoffLevel v h U₀) L
    (rootCutoffLevel_spec v h U₀) hL ψ.val ψ₀.property ψ.property g
  change rootNormalizedAt v h ψ.val g (rootCutoffLevel v h U₀) z =
    rootNormalizedAt v h ψ.val g L z
  rw [rootNormalizedAt,rootNormalizedAt,hEq]

def rootCompactLinear (h : IsSimpleRoot i j) (z : ℂ) :
    compactPictureSpace (n := n) v →ₗ[ℂ] compactPictureSpace (n := n) v where
  toFun := rootCompactFn v h z
  map_add' f g := by
    let U := compactStabilizer v f ⊓ compactStabilizer v g
    let f' : rightLevel v U := ⟨f,fun a u hu =>
      (compactStabilizerElement v f).property a u hu.1⟩
    let g' : rightLevel v U := ⟨g,fun a u hu =>
      (compactStabilizerElement v g).property a u hu.2⟩
    let L := rootCutoffLevel v h U
    have hL := rootCutoffLevel_spec v h U
    change rootCompactFn v h z (f'+g').val =
      rootCompactFn v h z f'.val + rootCompactFn v h z g'.val
    rw [rootCompactFn_from_level v h z U L hL (f'+g'),
      rootCompactFn_from_level v h z U L hL f',
      rootCompactFn_from_level v h z U L hL g']
    exact congrArg Subtype.val ((rootLinearAtLevel v h U L hL z).map_add f' g')
  map_smul' c f := by
    let U := compactStabilizer v f
    let f' := compactStabilizerElement v f
    let L := rootCutoffLevel v h U
    have hL := rootCutoffLevel_spec v h U
    change rootCompactFn v h z (c•f').val = c • rootCompactFn v h z f'.val
    rw [rootCompactFn_from_level v h z U L hL (c•f'),
      rootCompactFn_from_level v h z U L hL f']
    exact congrArg Subtype.val ((rootLinearAtLevel v h U L hL z).map_smul c f')

theorem rootCompactLinear_translation (h : IsSimpleRoot i j) (α : Fin n → ℂˣ)
    (hα : (α i : ℂ)/α j ≠ (q : ℂ)) (g : Gv) (ψ : compactPictureSpace (n := n) v) :
    let z := (α i : ℂ)/α j
    rootCompactLinear v h z (compactTranslation v α g ψ) =
      compactTranslation v (weylTwist s α) g (rootCompactLinear v h z ψ) := by
  dsimp
  let z := (α i : ℂ)/α j
  let U := compactStabilizer v ψ
  let ψ' := compactStabilizerElement v ψ
  let U' := shiftedLevel v g U
  let M := rootCutoffLevel v h U'
  let L := rootCutoffLevel v h U
  have hM := rootCutoffLevel_spec v h U'
  have hL := rootCutoffLevel_spec v h U
  let F := compactTranslationAtLevel v α g U ψ'
  change rootCompactFn v h z F.val =
    compactTranslation v (weylTwist s α) g (rootCompactFn v h z ψ'.val)
  rw [rootCompactFn_from_level v h z U' M hM F,rootCompactFn_from_level v h z U L hL ψ']
  exact congrArg Subtype.val (normalizedRoot_translation_nonpole v h U L hL g M hM ψ' α hα)

/-- The rationally continued, spherically normalized simple standard intertwiner
on all vectors of the original smooth normalized principal series. -/
def genuineNormalizedSimple (h : IsSimpleRoot i j) (α : Fin n → ℂˣ)
    (hα : (α i : ℂ)/α j ≠ (q : ℂ)) :
    (unramifiedPrincipalSeries v α).IntertwiningMap
      (unramifiedPrincipalSeries v (weylTwist s α)) :=
  let E := compactPictureEquiv v α
  let E' := compactPictureEquiv v (weylTwist s α)
  let L := (E'.symm.toLinearMap.comp
    (rootCompactLinear v h ((α i : ℂ)/α j))).comp E.toLinearMap
  L.intertwiningMap_of_isIntertwiningMap (unramifiedPrincipalSeries v α)
    (unramifiedPrincipalSeries v (weylTwist s α)) (by
      intro g f
      have he : E (unramifiedPrincipalSeries v α g f) = compactTranslation v α g (E f) := by
        simp [E,compactTranslation,LinearMap.comp_apply]
      let z := (α i : ℂ)/α j
      change E'.symm (rootCompactLinear v h z (E (unramifiedPrincipalSeries v α g f))) =
        unramifiedPrincipalSeries v (weylTwist s α) g (E'.symm (rootCompactLinear v h z (E f)))
      rw [he,rootCompactLinear_translation v h α hα g (E f)]
      simp [E',compactTranslation,LinearMap.comp_apply,z])

theorem genuineNormalizedSimple_compact (h : IsSimpleRoot i j) (α : Fin n → ℂˣ)
    (hα : (α i : ℂ)/α j ≠ (q : ℂ)) (f : UnramifiedPrincipalSeriesSpace v α) :
    compactPictureEquiv v (weylTwist s α) (genuineNormalizedSimple v h α hα f) =
      rootCompactLinear v h ((α i : ℂ)/α j) (compactPictureEquiv v α f) := by
  change (compactPictureEquiv v (weylTwist s α)) ((compactPictureEquiv v (weylTwist s α)).symm
    (rootCompactLinear v h ((α i : ℂ)/α j) (compactPictureEquiv v α f))) = _
  simp

/-- Agreement on the genuine unramified convergence domain, over the whole
representation and at every argument, with the originally integrated map. -/
theorem genuineNormalizedSimple_eq_integral (h : IsSimpleRoot i j) (α : Fin n → ℂˣ)
    (hr : ‖(α i : ℂ)/α j‖ < 1) (f : UnramifiedPrincipalSeriesSpace v α) :
    genuineNormalizedSimple v h α (rootRatio_ne_q_of_norm_lt v _ hr) f =
      (gindikinKarpelevichFactor v ((α i : ℂ)/α j))⁻¹ • fullSimpleIntertwiningMap v α h hr f := by
  apply (compactPictureEquiv v (weylTwist s α)).injective
  rw [genuineNormalizedSimple_compact,map_smul]
  let ψ := compactPictureEquiv v α f
  let U := compactStabilizer v ψ
  let ψ' := compactStabilizerElement v ψ
  let L := rootCutoffLevel v h U
  have hL := rootCutoffLevel_spec v h U
  change rootCompactFn v h ((α i : ℂ)/α j) ψ'.val = _
  rw [rootCompactFn_from_level v h _ U L hL ψ',
    normalizedRootAtLevel_eq_preexisting v h U L hL ψ' α hr]
  change (gindikinKarpelevichFactor v ((α i : ℂ)/α j))⁻¹ •
    compactPictureEquiv v (weylTwist s α)
      (fullSimpleIntertwiningMap v α h hr ((compactPictureEquiv v α).symm (compactPictureEquiv v α f))) = _
  simp

end

end

end TruthMines.Core.NumberTheory.Automorphic.Intertwining.Smooth
