/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Intertwining.Smooth.RootExpansion
public import Mathlib.Topology.Algebra.OpenSubgroup
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! # Compact right levels and normalized root polynomials -/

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
open scoped Topology


variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
variable (v : FinPlace K) {i j : Fin n}
local notation "Fv" => Place.Completion (Place.fin v)
local notation "Gv" => FinitePlaceGL n v
local notation "Kv" => finitePlaceIntegralSubgroup n v
local notation "Bv" => upperBorel (F := Fv) n
local notation "q" => v.asIdeal.absNorm
local notation "s" => Equiv.swap i j

theorem puncturedDisk_infinite (ε : ℝ) (hε : 0 < ε) :
    ({z : ℂ | z ≠ 0 ∧ ‖z‖ < ε} : Set ℂ).Infinite := by
  let f (k : ℕ) : ℂ := ((ε*(1/2 : ℝ)^(k+1) : ℝ) : ℂ)
  have hd : StrictAnti (fun k : ℕ => (1/2 : ℝ)^k) :=
    pow_right_strictAnti₀ (by norm_num) (by norm_num)
  have hi : Function.Injective f := by
    intro a b hab
    have he : ε*(1/2 : ℝ)^(a+1) = ε*(1/2 : ℝ)^(b+1) := Complex.ofReal_injective hab
    exact Nat.add_right_cancel (hd.injective (mul_left_cancel₀ hε.ne' he))
  apply (Set.infinite_range_of_injective hi).mono
  rintro _ ⟨k,rfl⟩
  have hp : 0 < ε*(1/2 : ℝ)^(k+1) := mul_pos hε (by positivity)
  constructor
  · change (((ε*(1/2:ℝ)^(k+1):ℝ):ℂ)) ≠ 0
    exact_mod_cast hp.ne'
  · change ‖(((ε*(1/2:ℝ)^(k+1):ℝ):ℂ))‖ < ε
    rw [Complex.norm_real,Real.norm_of_nonneg hp.le]
    apply mul_lt_of_lt_one_right hε
    simpa only [pow_zero] using hd (Nat.zero_lt_succ k)

theorem rootRatio_ne_q_of_norm_lt (z : ℂ) (hz : ‖z‖ < 1) : z ≠ (q : ℂ) := by
  intro h
  have hq : 1 ≤ (q : ℝ) := by
    exact_mod_cast (Nat.zero_lt_one.trans (NumberField.HeightOneSpectrum.one_lt_absNorm v))
  rw [h,Complex.norm_natCast] at hz
  exact hz.not_ge hq

/-- The split simple-root denominator is nonzero when its parameter avoids the pole. -/
theorem simplePoleDen_ne_zero (z : ℂ) (hz : z ≠ (q : ℂ)) : 1-(q : ℂ)⁻¹*z ≠ 0 := by
  have hq : (q : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.zero_lt_one.trans (NumberField.HeightOneSpectrum.one_lt_absNorm v)).ne'
  intro h
  apply hz
  have he := sub_eq_zero.mp h
  calc
    z = (q : ℂ)*((q : ℂ)⁻¹*z) := by rw [← mul_assoc,mul_inv_cancel₀ hq,one_mul]
    _ = _ := by rw [←he,mul_one]

theorem simplePoleDen_ne_zero_of_norm_lt (z : ℂ) (hz : ‖z‖ < 1) :
    1-(q : ℂ)⁻¹*z ≠ 0 :=
  simplePoleDen_ne_zero v z (rootRatio_ne_q_of_norm_lt v z hz)

theorem polyUnique_of_small_normalized (p p' : ℂ[X])
    (h : ∀ z : ℂ, z ≠ 0 → ‖z‖ < 1 →
      p.eval z/(1-(q : ℂ)⁻¹*z) = p'.eval z/(1-(q : ℂ)⁻¹*z)) :
    p = p' := by
  apply p.eq_of_infinite_eval_eq p'
  apply (puncturedDisk_infinite 1 zero_lt_one).mono
  intro z hz
  have hd := simplePoleDen_ne_zero_of_norm_lt v z hz.2
  exact mul_right_cancel₀ hd ((div_eq_div_iff hd hd).1 (h z hz.1 hz.2))

def oneRootParameter (i : Fin n) (z : ℂ) (hz : z ≠ 0) (a : Fin n) : ℂˣ :=
  if a = i then Units.mk0 z hz else 1

theorem oneRootParameter_ratio (h : IsSimpleRoot i j) (z : ℂ) (hz : z ≠ 0) :
    (oneRootParameter i z hz i : ℂ)/oneRootParameter i z hz j = z := by
  simp [oneRootParameter,h.lt.ne']

theorem rootNormalizedAt_oneRoot (h : IsSimpleRoot i j)
    (U : OpenSubgroup Kv) (L : ℕ) (hL : StableCompactLevel v h U L)
    (ψ : compactPictureSpace (n := n) v) (hψ : ∀ a u : Kv, u ∈ U → ψ.val (a*u) = ψ.val a)
    (g : Kv) (z : ℂ) (hz : z ≠ 0) (hr : ‖z‖ < 1) :
    rootNormalizedAt v h ψ g L z =
      fullSimpleIntegral v (oneRootParameter i z hz) h
        (compactExtend v (oneRootParameter i z hz) ψ) g.val / gindikinKarpelevichFactor v z := by
  have hα : ‖(oneRootParameter i z hz i : ℂ)/oneRootParameter i z hz j‖ < 1 := by
    simpa only [oneRootParameter_ratio h z hz] using hr
  simpa only [oneRootParameter_ratio h z hz] using
    (rootNormalizedAt_eq_integral v h U L hL ψ hψ g (oneRootParameter i z hz) hα)

theorem rootNumerator_independent_level (h : IsSimpleRoot i j)
    (U U' : OpenSubgroup Kv) (L L' : ℕ) (hL : StableCompactLevel v h U L)
    (hL' : StableCompactLevel v h U' L') (ψ : compactPictureSpace (n := n) v)
    (hψ : ∀ a u : Kv, u ∈ U → ψ.val (a*u) = ψ.val a)
    (hψ' : ∀ a u : Kv, u ∈ U' → ψ.val (a*u) = ψ.val a) (g : Kv) :
    rootNumerator v h ψ g L = rootNumerator v h ψ g L' := by
  apply polyUnique_of_small_normalized v
  intro z hz hr
  change rootNormalizedAt v h ψ g L z = rootNormalizedAt v h ψ g L' z
  rw [rootNormalizedAt_oneRoot v h U L hL ψ hψ g z hz hr,
    rootNormalizedAt_oneRoot v h U' L' hL' ψ hψ' g z hz hr]

theorem rootNumerator_left_integral (h : IsSimpleRoot i j)
    (U : OpenSubgroup Kv) (L : ℕ) (hL : StableCompactLevel v h U L)
    (ψ : compactPictureSpace (n := n) v) (hψ : ∀ a u : Kv, u ∈ U → ψ.val (a*u) = ψ.val a)
    (b : Bv) (hb : b.val ∈ Kv) (g : Kv) :
    rootNumerator v h ψ ((⟨b.val,hb⟩ : Kv)*g) L = rootNumerator v h ψ g L := by
  apply polyUnique_of_small_normalized v
  intro z hz hr
  change rootNormalizedAt v h ψ ((⟨b.val,hb⟩ : Kv)*g) L z = rootNormalizedAt v h ψ g L z
  rw [rootNormalizedAt_oneRoot v h U L hL ψ hψ _ z hz hr,
    rootNormalizedAt_oneRoot v h U L hL ψ hψ g z hz hr]
  change fullSimpleIntegral v _ h _ (b.val*g.val) / gindikinKarpelevichFactor v z = _
  rw [fullSimpleIntegral_left,
    normalizedUnramifiedCharacter_apply_integral _ _ b hb,Units.val_one,one_mul]

theorem compactExtend_fixed_right (α : Fin n → ℂˣ) (ψ : compactPictureSpace (n := n) v)
    (u : Kv) (hu : ∀ a : Kv, ψ.val (a*u) = ψ.val a) :
    unramifiedPrincipalSeries v α u.val (compactExtend v α ψ) = compactExtend v α ψ := by
  apply Subtype.ext
  apply Subtype.ext
  funext g
  obtain ⟨b,hb,k,hk,rfl⟩ := finitePlace_iwasawa n v g
  let b' : Bv := ⟨b,hb⟩
  let k' : Kv := ⟨k,hk⟩
  change (compactExtend v α ψ).val.val (b'.val*k'.val*u.val) =
    (compactExtend v α ψ).val.val (b'.val*k'.val)
  rw [mul_assoc]
  change (compactExtend v α ψ).val.val (b'.val*(k'*u).val) =
    (compactExtend v α ψ).val.val (b'.val*k'.val)
  rw [compactExtend_at_bk,compactExtend_at_bk,hu]

theorem rootNumerator_right_integral_level (h : IsSimpleRoot i j)
    (U : OpenSubgroup Kv) (L : ℕ) (hL : StableCompactLevel v h U L)
    (ψ : compactPictureSpace (n := n) v) (hψ : ∀ a u : Kv, u ∈ U → ψ.val (a*u) = ψ.val a)
    (g u : Kv) (hu : u ∈ U) :
    rootNumerator v h ψ (g*u) L = rootNumerator v h ψ g L := by
  apply polyUnique_of_small_normalized v
  intro z hz hr
  change rootNormalizedAt v h ψ (g*u) L z = rootNormalizedAt v h ψ g L z
  rw [rootNormalizedAt_oneRoot v h U L hL ψ hψ _ z hz hr,
    rootNormalizedAt_oneRoot v h U L hL ψ hψ g z hz hr]
  change fullSimpleIntegral v _ h _ (g.val*u.val) / gindikinKarpelevichFactor v z = _
  rw [fullSimpleIntegral_right v _ h _ g.val u.val
    (compactExtend_fixed_right v _ ψ u (fun a => hψ a u hu))]

/-- Actual compact-picture continuation, with its field expression used only where
the simple-root denominator is nonzero. -/
def rootNormalizedCompactVector (h : IsSimpleRoot i j)
    (U : OpenSubgroup Kv) (L : ℕ) (hL : StableCompactLevel v h U L)
    (ψ : compactPictureSpace (n := n) v) (hψ : ∀ a u : Kv, u ∈ U → ψ.val (a*u) = ψ.val a)
    (z : ℂ) : compactPictureSpace (n := n) v := by
  refine ⟨(fun g => rootNormalizedAt v h ψ g L z),⟨?_,?_⟩⟩
  · apply (IsLocallyConstant.iff_exists_open _).2
    intro g
    refine ⟨(fun k : Kv => g⁻¹*k) ⁻¹' (U : Set Kv),U.isOpen.preimage
      (continuous_const.mul continuous_id),by simp,?_⟩
    intro g' hg'
    change g⁻¹*g' ∈ U at hg'
    have ht := rootNumerator_right_integral_level v h U L hL ψ hψ g (g⁻¹*g') hg'
    have ht' : rootNumerator v h ψ g' L = rootNumerator v h ψ g L := by
      simpa only [← mul_assoc,mul_inv_cancel,one_mul] using ht
    unfold rootNormalizedAt
    rw [ht']
  · intro b hb g
    exact congrArg (fun p : ℂ[X] => p.eval z/(1-(q : ℂ)⁻¹*z))
      (rootNumerator_left_integral v h U L hL ψ hψ b hb g)

end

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

def rightLevel (U : OpenSubgroup Kv) : Submodule ℂ (compactPictureSpace (n := n) v) where
  carrier := { f | ∀ k u : Kv, u ∈ U → f.val (k*u) = f.val k }
  zero_mem' := by simp
  add_mem' {f g} hf hg := by
    intro a u hu
    change f.val (a*u) + g.val (a*u) = f.val a + g.val a
    rw [hf a u hu,hg a u hu]
  smul_mem' c f hf := by
    intro a u hu
    change c • f.val (a*u) = c • f.val a
    rw [hf a u hu]

def rightLevelEval (U : OpenSubgroup Kv) :
    rightLevel v U →ₗ[ℂ] ((Kv ⧸ U.toSubgroup) → ℂ) where
  toFun f c := f.val.val c.out
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem rightLevelEval_at_rep (U : OpenSubgroup Kv) (f : rightLevel v U) (g : Kv) :
    rightLevelEval v U f (QuotientGroup.mk g) = f.val.val g := by
  change f.val.val ((QuotientGroup.mk g : Kv ⧸ U.toSubgroup).out) = _
  obtain ⟨u,hu⟩ := QuotientGroup.mk_out_eq_mul U.toSubgroup g
  rw [hu]
  exact f.property g u.val u.property

theorem rightLevelEval_injective (U : OpenSubgroup Kv) : Function.Injective (rightLevelEval v U) := by
  intro f g he
  apply Subtype.ext
  apply Subtype.ext
  funext k
  have hk := congrFun he (QuotientGroup.mk k)
  simpa only [rightLevelEval_at_rep] using hk

def rightLevelEvalRetraction (U : OpenSubgroup Kv) :
    ((Kv ⧸ U.toSubgroup) → ℂ) →ₗ[ℂ] rightLevel v U := by
  exact LinearMap.leftInverse (K := ℂ) (V := rightLevel v U)
    (V' := (Kv ⧸ U.toSubgroup) → ℂ) (rightLevelEval v U)

@[simp] theorem rightLevelEvalRetraction_apply (U : OpenSubgroup Kv) (f : rightLevel v U) :
    rightLevelEvalRetraction v U (rightLevelEval v U f) = f := by
  change (rightLevelEval v U).leftInverse ((rightLevelEval v U) f) = f
  exact (rightLevelEval v U).leftInverse_apply_of_inj
    (LinearMap.ker_eq_bot.2 (rightLevelEval_injective v U)) f

private theorem compactExtend_add (α : Fin n → ℂˣ) (f g : compactPictureSpace (n := n) v) :
    compactExtend v α (f+g) = compactExtend v α f + compactExtend v α g :=
  (compactPictureEquiv v α).symm.map_add f g

private theorem compactExtend_smul (α : Fin n → ℂˣ) (c : ℂ) (f : compactPictureSpace (n := n) v) :
    compactExtend v α (c • f) = c • compactExtend v α f :=
  (compactPictureEquiv v α).symm.map_smul c f

private theorem fullSimpleIntegral_add (h : IsSimpleRoot i j) (α : Fin n → ℂˣ)
    (hr : ‖(α i : ℂ)/α j‖ < 1) (f g : UnramifiedPrincipalSeriesSpace v α) (x : Gv) :
    fullSimpleIntegral v α h (f+g) x = fullSimpleIntegral v α h f x + fullSimpleIntegral v α h g x := by
  have hh := (fullSimpleIntertwiningMap v α h hr).map_add f g
  exact congrArg (fun z : UnramifiedPrincipalSeriesSpace v (weylTwist (Equiv.swap i j) α) => z.val.val x) hh

private theorem fullSimpleIntegral_smul (h : IsSimpleRoot i j) (α : Fin n → ℂˣ)
    (hr : ‖(α i : ℂ)/α j‖ < 1) (c : ℂ) (f : UnramifiedPrincipalSeriesSpace v α) (x : Gv) :
    fullSimpleIntegral v α h (c • f) x = c * fullSimpleIntegral v α h f x := by
  have hh := (fullSimpleIntertwiningMap v α h hr).map_smul c f
  exact congrArg (fun z : UnramifiedPrincipalSeriesSpace v (weylTwist (Equiv.swap i j) α) => z.val.val x) hh

/-- On each open compact level the full numerator is linear with polynomial values. -/
def rootNumeratorLinear (h : IsSimpleRoot i j) (U : OpenSubgroup Kv) (L : ℕ)
    (hL : StableCompactLevel v h U L) (g : Kv) : rightLevel v U →ₗ[ℂ] ℂ[X] where
  toFun f := rootNumerator v h f.val g L
  map_add' f f' := by
    apply polyUnique_of_small_normalized v
    intro z hz hr
    rw [Polynomial.eval_add,add_div]
    change rootNormalizedAt v h (f+f').val g L z =
      rootNormalizedAt v h f.val g L z + rootNormalizedAt v h f'.val g L z
    rw [rootNormalizedAt_oneRoot v h U L hL _ (f+f').property g z hz hr,
      rootNormalizedAt_oneRoot v h U L hL _ f.property g z hz hr,
      rootNormalizedAt_oneRoot v h U L hL _ f'.property g z hz hr]
    change fullSimpleIntegral v _ h (compactExtend v _ (f.val+f'.val)) g.val /
        gindikinKarpelevichFactor v z = _
    have hα : ‖(oneRootParameter i z hz i : ℂ)/oneRootParameter i z hz j‖ < 1 := by
      simpa only [oneRootParameter_ratio h z hz] using hr
    rw [compactExtend_add, fullSimpleIntegral_add v h _ hα,add_div]
  map_smul' c f := by
    apply polyUnique_of_small_normalized v
    intro z hz hr
    simp only [RingHom.id_apply,Polynomial.smul_eq_C_mul,eval_mul,eval_C,mul_div_assoc]
    change rootNormalizedAt v h (c • f).val g L z = c * rootNormalizedAt v h f.val g L z
    rw [rootNormalizedAt_oneRoot v h U L hL _ (c • f).property g z hz hr,
      rootNormalizedAt_oneRoot v h U L hL _ f.property g z hz hr]
    change fullSimpleIntegral v _ h (compactExtend v _ (c • f.val)) g.val /
        gindikinKarpelevichFactor v z = _
    have hα : ‖(oneRootParameter i z hz i : ℂ)/oneRootParameter i z hz j‖ < 1 := by
      simpa only [oneRootParameter_ratio h z hz] using hr
    rw [compactExtend_smul, fullSimpleIntegral_smul v h _ hα,mul_div_assoc]

end

end

end TruthMines.Core.NumberTheory.Automorphic.Intertwining.Smooth
