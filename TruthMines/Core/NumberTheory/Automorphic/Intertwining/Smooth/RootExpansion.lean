/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Intertwining.GindikinKarpelevich
public import Mathlib.Topology.Algebra.OpenSubgroup
import Mathlib.Topology.Compactness.Compact
public import TruthMines.Core.NumberTheory.Automorphic.Intertwining.Smooth.Standard
public import TruthMines.Core.NumberTheory.Automorphic.Intertwining.Smooth.CompactPicture
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # Simple-root shells and the compact vector tail -/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.NumberTheory.Automorphic.Intertwining.Smooth

noncomputable section

section

open Matrix Filter Topology
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.Intertwining
open TruthMines.Core.LinearAlgebra.GeneralLinear

open scoped Topology

variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
variable (v : FinPlace K) (α : Fin n → ℂˣ)
variable {i j : Fin n}
local notation "Fv" => Place.Completion (Place.fin v)
local notation "Gv" => FinitePlaceGL n v
local notation "Kv" => finitePlaceIntegralSubgroup n v
local notation "s" => Equiv.swap i j
local notation "Bv" => upperBorel (F := Fv) n

private theorem transvectionContinuous {a b : Fin n} (hab : a ≠ b) :
    Continuous (fun x : Fv => GeneralLinearGroup.transvection a b hab x) := by
  have h₁ : Continuous (fun x : Fv => Matrix.transvection a b x) := by
    apply continuous_matrix
    intro i₀ j₀
    simp only [Matrix.transvection, Matrix.add_apply, Matrix.single_apply]
    by_cases he : a = i₀ ∧ b = j₀
    · simp only [he]
      exact continuous_const.add continuous_id
    · simp only [he, ite_false, add_zero]
      exact continuous_const
  exact Units.continuous_iff.mpr ⟨h₁, h₁.comp continuous_neg⟩

def lowerIntegral (h : IsSimpleRoot i j)
    (x : Place.subring (Place.fin v)) : Kv :=
  ⟨GeneralLinearGroup.transvection j i h.lt.ne' x.val,
    transvection_mem_integralSubgroup _ h.lt.ne' x.property⟩

theorem lowerIntegral_continuous (h : IsSimpleRoot i j) :
    Continuous (lowerIntegral v h) := by
  apply Continuous.subtype_mk
  exact (transvectionContinuous v h.lt.ne').comp continuous_subtype_val

/-- The exact scalar on the nonintegral root cell for an arbitrary induced vector. -/
theorem fullSimpleKernel_nonintegral_factor (h : IsSimpleRoot i j)
    (f : UnramifiedPrincipalSeriesSpace v α) (g : Gv) (x : Fvˣ) :
    f.val.val (Gn.perm Fv s * (upperTransvection h.lt (x : Fv)).val * g) =
      ((v.asIdeal.absNorm : ℂ) ^ v.ord x * ((α i : ℂ) / α j) ^ (-v.ord x)) *
      f.val.val (GeneralLinearGroup.transvection j i h.lt.ne' (x : Fv)⁻¹ * g) := by
  let b : Bv := diagonalInBorel (rankOneDiagonal i j x) * upperTransvection h.lt (-(x : Fv))
  rw [Gn.perm_mul_transvection h.lt x]
  change f.val.val ((b.val *
    GeneralLinearGroup.transvection j i h.lt.ne' (x : Fv)⁻¹) * g) = _
  rw [mul_assoc]
  have hh := f.val.property b (GeneralLinearGroup.transvection j i h.lt.ne' (x : Fv)⁻¹ * g)
  change f.val.val (b.val * _) = (normalizedUnramifiedCharacter v α b : ℂ) * _ at hh
  rw [hh]
  have hb : upperBorelDiagonal n b = rankOneDiagonal i j x := by simp [b]
  rw [normalizedUnramifiedCharacter_eq_of_diagonal_eq v α b
    (diagonalInBorel (rankOneDiagonal i j x)) (by simpa using hb)]
  change (↑(unramifiedBorelCharacter v α (diagonalInBorel (rankOneDiagonal i j x))) : ℂ) *
    (borelHalfModulus v n (diagonalInBorel (rankOneDiagonal i j x)) : ℂ) * _ = _
  rw [unramifiedBorelCharacter_rankOneDiagonal v h.lt, borelHalfModulus_rankOneDiagonal v h,
    Units.val_zpow_eq_zpow_val, Units.val_div_eq_div_val]
  ac_rfl

/-- Every open compact level gives simultaneous small-left-translation invariance of
all its right-invariant functions. The neighborhood is independent of the vector. -/
theorem uniformRightLevel_conjugate (U : OpenSubgroup Kv) :
    ∀ᶠ z in 𝓝 (1 : Kv), ∀ k : Kv, k⁻¹*z*k ∈ U := by
  have : CompactSpace Kv :=
    isCompact_iff_compactSpace.mp (finitePlaceIntegralSubgroup_isCompact n v)
  have hp (k : Kv) (_ : k ∈ (Set.univ : Set Kv)) :
      ∀ᶠ p : Kv × Kv in 𝓝 ((1 : Kv),k), p.2⁻¹*p.1*p.2 ∈ U := by
    have hcont : Continuous (fun p : Kv × Kv => p.2⁻¹*p.1*p.2) :=
      (continuous_snd.inv.mul continuous_fst).mul continuous_snd
    have hone : k⁻¹ * 1 * k ∈ U := by simp
    exact hcont.continuousAt.eventually (U.isOpen.mem_nhds hone)
  have hu : ∀ᶠ z : Kv in 𝓝 1, ∀ k ∈ (Set.univ : Set Kv), k⁻¹*z*k ∈ U :=
    isCompact_univ.eventually_forall_of_forall_eventually
      (P := fun (z k : Kv) => k⁻¹*z*k ∈ U) hp
  filter_upwards [hu] with z hz k
  exact hz k (Set.mem_univ k)

private theorem uniformRightLevel_eventuallyLower (U : OpenSubgroup Kv) (h : IsSimpleRoot i j) :
    ∀ᶠ z in 𝓝 (0 : Place.subring (Place.fin v)), ∀ k : Kv, k⁻¹*lowerIntegral v h z*k ∈ U := by
  have hz : lowerIntegral v h (0 : Place.subring (Place.fin v)) = 1 := by
    apply Subtype.ext
    apply Units.ext
    change Matrix.transvection j i (0 : Fv) = 1
    exact Matrix.transvection_zero (R := Fv) j i
  have ht : Tendsto (lowerIntegral v h) (𝓝 0) (𝓝 (1 : Kv)) := by
    have hc := (lowerIntegral_continuous v h).continuousAt (x := 0)
    change Tendsto (lowerIntegral v h) _ _ at hc
    rw [hz] at hc
    exact hc
  exact ht.eventually (uniformRightLevel_conjugate v U)

/-- Regardless of the actual compact vector, shell angular factors sufficiently near
the identity are invisible to its shared open right level. -/
theorem uniformRightLevel_lowerValue (U : OpenSubgroup Kv) (h : IsSimpleRoot i j) :
    ∀ᶠ z in 𝓝 (0 : Place.subring (Place.fin v)), ∀ k : Kv, ∀ ψ : Kv → ℂ,
      (∀ (a : Kv) (u : Kv), u ∈ U → ψ (a*u) = ψ a) → ψ (lowerIntegral v h z*k) = ψ k := by
  filter_upwards [uniformRightLevel_eventuallyLower v U h] with z hz k ψ hψ
  have hh := hψ k (k⁻¹*lowerIntegral v h z*k) (hz k)
  simpa [← mul_assoc] using hh

end

section

open Matrix MeasureTheory MeasureTheory.Measure Metric Filter Topology
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.Intertwining
open TruthMines.Core.LinearAlgebra.GeneralLinear

open scoped ENNReal Topology

variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
variable (v : FinPlace K) (α : Fin n → ℂˣ)
variable {i j : Fin n}
local notation "Fv" => Place.Completion (Place.fin v)
local notation "Gv" => FinitePlaceGL n v
local notation "Kv" => finitePlaceIntegralSubgroup n v
local notation "O" => Place.subring (Place.fin v)
local notation "q" => v.asIdeal.absNorm
local notation "μ" => unitAdditiveHaar v
local notation "r" => ((α i : ℂ) / (α j : ℂ))
local notation "s" => Equiv.swap i j

def angularShellConstant (h : IsSimpleRoot i j)
    (f : UnramifiedPrincipalSeriesSpace v α) (g : Gv) (k : ℕ) : ℂ :=
  ∫ x in simpleRootCell v (k+1),
    f.val.val (GeneralLinearGroup.transvection j i h.lt.ne' (x : Fv)⁻¹ * g) ∂μ

private theorem shellNormLarge (k : ℕ) {x : Fv} (hx : x ∈ simpleRootCell v (k+1)) :
    1 < ‖x‖ := by
  simp only [simpleRootCell,mem_sphere,dist_zero_right] at hx
  have hm : StrictMono (fun k : ℕ => v.step ^ k) := pow_right_strictMono₀ v.one_lt_step
  rw [hx]
  simpa only [pow_zero] using hm (Nat.zero_lt_succ k)

private theorem fullRootCellValue (h : IsSimpleRoot i j)
    (f : UnramifiedPrincipalSeriesSpace v α) (g : Gv) (k : ℕ)
    {x : Fv} (hx : x ∈ simpleRootCell v (k+1)) :
    fullSimpleKernel v α h f g x =
      ((q : ℂ) ^ (-((k+1 : ℕ) : ℤ)) * r ^ (k+1)) *
      f.val.val (GeneralLinearGroup.transvection j i h.lt.ne' (x : Fv)⁻¹ * g) := by
  have hl := shellNormLarge v k hx
  have hn : x ≠ 0 := by rintro rfl; exact (not_lt_of_ge zero_le_one) (norm_zero (E := Fv) ▸ hl)
  let a := Units.mk0 x hn
  have ha : v.ord a = -((k+1 : ℕ) : ℤ) := by
    rw [v.ord_eq_iff, neg_neg, zpow_natCast]
    change ‖x‖ = v.step ^ (k+1)
    simpa only [simpleRootCell,mem_sphere,dist_zero_right] using hx
  have hh := fullSimpleKernel_nonintegral_factor v α h f g a
  rw [ha,neg_neg,zpow_natCast] at hh
  exact hh

theorem fullRootCell_setIntegral (h : IsSimpleRoot i j)
    (f : UnramifiedPrincipalSeriesSpace v α) (g : Gv) (k : ℕ) :
    (∫ x in simpleRootCell v (k+1), fullSimpleKernel v α h f g x ∂μ) =
      ((q : ℂ) ^ (-((k+1 : ℕ) : ℤ)) * r ^ (k+1)) * angularShellConstant v α h f g k := by
  rw [setIntegral_congr_fun (simpleRootCell_measurable v _) (g :=
    fun x => ((q : ℂ) ^ (-((k+1 : ℕ) : ℤ)) * r ^ (k+1)) *
      f.val.val (GeneralLinearGroup.transvection j i h.lt.ne' (x : Fv)⁻¹ * g))
    (fun _ hx => fullRootCellValue v α h f g k hx)]
  exact integral_const_mul _ _

/-- A compact support level fixes all sufficiently small angular transvections, including
after varying the evaluation point throughout the whole hyperspecial subgroup. -/
theorem uniformRightLevel_lowerStable (U : OpenSubgroup Kv) (h : IsSimpleRoot i j) :
    ∃ L : ℕ, ∀ k ≥ L, ∀ x ∈ simpleRootCell v (k+1),
      ∃ y : O, y.val = x⁻¹ ∧ ∀ g : Kv, ∀ ψ : Kv → ℂ,
      (∀ (a : Kv) (u : Kv), u ∈ U → ψ (a*u) = ψ a) → ψ (lowerIntegral v h y*g) = ψ g := by
  obtain ⟨ε,hε,hB⟩ := Metric.eventually_nhds_iff.mp (uniformRightLevel_lowerValue v U h)
  have hm : v.step⁻¹ < 1 := inv_lt_one_of_one_lt₀ v.one_lt_step
  obtain ⟨L,hL⟩ := exists_pow_lt_of_lt_one hε hm
  refine ⟨L,fun k hk x hx => ?_⟩
  let y : O := ⟨x⁻¹,Local.mem_integers.mpr (by
    rw [norm_inv]
    exact inv_le_one_of_one_le₀ (shellNormLarge v k hx).le)⟩
  refine ⟨y,rfl,hB ?_⟩
  change dist (x⁻¹) (0:Fv) < ε
  rw [dist_zero_right,norm_inv]
  have hxn : ‖x‖ = v.step ^ (k+1) := by
    simpa only [simpleRootCell,mem_sphere,dist_zero_right] using hx
  rw [hxn, ← inv_pow]
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le (show L ≤ k+1 by omega)
  rw [hd,pow_add]
  have hn : 0 ≤ v.step⁻¹ := inv_nonneg.mpr v.step_pos.le
  exact (mul_le_of_le_one_right (pow_nonneg hn _) (pow_le_one₀ hn hm.le)).trans_lt hL

private theorem fullRootCell_tail (h : IsSimpleRoot i j)
    (f : UnramifiedPrincipalSeriesSpace v α) (g : Gv) (k : ℕ)
    (ht : ∀ x ∈ simpleRootCell v (k+1),
      f.val.val (GeneralLinearGroup.transvection j i h.lt.ne' (x : Fv)⁻¹ * g) = f.val.val g) :
    (∫ x in simpleRootCell v (k+1), fullSimpleKernel v α h f g x ∂μ) =
      (1 - (q : ℂ)⁻¹) * r ^ (k+1) * f.val.val g := by
  rw [fullRootCell_setIntegral,angularShellConstant,
    setIntegral_congr_fun (simpleRootCell_measurable v _) (g := fun _ => f.val.val g) ht,
    setIntegral_const,simpleRootCell_real_succ v k, Complex.real_smul,Complex.ofReal_mul,
    Complex.ofReal_pow,Complex.ofReal_sub,Complex.ofReal_one,
    Complex.ofReal_inv,Complex.ofReal_natCast,_root_.zpow_neg,zpow_natCast]
  have hq : (q : ℂ) ≠ 0 := by exact_mod_cast (Nat.zero_lt_one.trans (NumberField.HeightOneSpectrum.one_lt_absNorm v)).ne'
  field_simp [pow_ne_zero _ hq]

/-- The actual full-vector root integral is the finite angular shell polynomial
plus a geometric tail. No spherical-invariance hypothesis is used. -/
theorem fullSimpleIntegral_finiteShells (h : IsSimpleRoot i j)
    (hr : ‖r‖ < 1) (f : UnramifiedPrincipalSeriesSpace v α) (g : Gv) (L : ℕ)
    (ht : ∀ k ≥ L, ∀ x ∈ simpleRootCell v (k+1),
      f.val.val (GeneralLinearGroup.transvection j i h.lt.ne' (x : Fv)⁻¹ * g) = f.val.val g) :
    fullSimpleIntegral v α h f g =
      (∫ x in simpleRootCell v 0, fullSimpleKernel v α h f g x ∂μ) +
      (∑ k ∈ Finset.range L, ((q : ℂ) ^ (-((k+1 : ℕ) : ℤ)) * r ^ (k+1)) *
        angularShellConstant v α h f g k) +
      (1 - (q : ℂ)⁻¹) * r ^ (L+1) / (1-r) * f.val.val g := by
  let b (k : ℕ) := ∫ x in simpleRootCell v k, fullSimpleKernel v α h f g x ∂μ
  have hi : IntegrableOn (fullSimpleKernel v α h f g) (⋃ k, simpleRootCell v k) μ := by
    rw [simpleRootCell_iUnion v,integrableOn_univ]
    exact fullSimpleKernel_integrable v α h hr f g
  have hs := hasSum_integral_iUnion (simpleRootCell_measurable v) (simpleRootCell_pairwise v) hi
  rw [simpleRootCell_iUnion v,setIntegral_univ] at hs
  have hb : Summable b := hs.summable
  have hb' : Summable (fun k => b (k+1)) := (summable_nat_add_iff 1).2 hb
  have htail (k : ℕ) : b (k+L+1) =
      ((1 - (q : ℂ)⁻¹) * r ^ (L+1) * f.val.val g) * r^k := by
    rw [show b (k+L+1) = (1 - (q : ℂ)⁻¹) * r ^ (k+L+1) * f.val.val g
      from fullRootCell_tail v α h f g (k+L) (ht _ (by omega))]
    rw [show k+L+1 = (L+1)+k by omega,pow_add]
    ring
  calc
    fullSimpleIntegral v α h f g = ∑' k, b k := hs.tsum_eq.symm
    _ = b 0 + ∑' k, b (k+1) := hb.tsum_eq_zero_add
    _ = b 0 + ((∑ k ∈ Finset.range L, b (k+1)) + ∑' k, b (k+L+1)) :=
      congrArg (fun z : ℂ => b 0+z) (hb'.sum_add_tsum_nat_add L).symm
    _ = _ := by
      simp_rw [htail]
      rw [tsum_mul_left,tsum_geometric_of_norm_lt_one hr]
      have hf (k : ℕ) := fullRootCell_setIntegral v α h f g k
      have hfs : (∑ k ∈ Finset.range L, b (k+1)) =
          (∑ k ∈ Finset.range L, ((q : ℂ) ^ (-((k+1 : ℕ) : ℤ)) * r ^ (k+1)) *
            angularShellConstant v α h f g k) :=
        Finset.sum_congr rfl fun k _ => hf k
      rw [hfs]
      simp only [b,div_eq_mul_inv]
      ring

end

section

open Matrix MeasureTheory MeasureTheory.Measure Metric
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.Intertwining
open TruthMines.Core.LinearAlgebra.GeneralLinear

open scoped ENNReal

open Polynomial

variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
variable (v : FinPlace K) {i j : Fin n}
local notation "Fv" => Place.Completion (Place.fin v)
local notation "Kv" => finitePlaceIntegralSubgroup n v
local notation "q" => v.asIdeal.absNorm
local notation "μ" => unitAdditiveHaar v
local notation "s" => Equiv.swap i j

def unitCell (h : IsSimpleRoot i j) (ψ : compactPictureSpace (n := n) v) (g : Kv) : ℂ :=
  ∫ x in simpleRootCell v 0, fullSimpleKernel v (fun _ => 1) h
    (compactExtend v (fun _ => 1) ψ) g.val x ∂μ

def angularCell (h : IsSimpleRoot i j) (ψ : compactPictureSpace (n := n) v) (g : Kv) (k : ℕ) : ℂ :=
  angularShellConstant v (fun _ => 1) h (compactExtend v (fun _ => 1) ψ) g.val k

theorem unitCell_eq (h : IsSimpleRoot i j) (ψ : compactPictureSpace (n := n) v)
    (g : Kv) (α : Fin n → ℂˣ) :
    (∫ x in simpleRootCell v 0, fullSimpleKernel v α h (compactExtend v α ψ) g.val x ∂μ) =
      unitCell v h ψ g := by
  unfold unitCell
  apply setIntegral_congr_fun (simpleRootCell_measurable v _)
  intro x hx
  have hx' : ‖x‖ ≤ 1 := by
    simpa only [simpleRootCell,mem_closedBall,dist_zero_right] using hx
  let u : Kv := ⟨Gn.perm Fv s * (upperTransvection h.lt x).val,
    (Kv).mul_mem (perm_mem_finitePlaceIntegralSubgroup v _)
      (transvection_mem_integralSubgroup (Place.fin v).subring h.lt.ne (Local.mem_integers.mpr hx'))⟩
  change (compactExtend v α ψ).val.val (u*g).val = (compactExtend v (fun _ => 1) ψ).val.val (u*g).val
  rw [compactExtend_at_compact,compactExtend_at_compact]

theorem angularCell_eq (h : IsSimpleRoot i j) (ψ : compactPictureSpace (n := n) v)
    (g : Kv) (α : Fin n → ℂˣ) (k : ℕ) :
    angularShellConstant v α h (compactExtend v α ψ) g.val k = angularCell v h ψ g k := by
  unfold angularCell angularShellConstant
  apply setIntegral_congr_fun (simpleRootCell_measurable v _)
  intro x hx
  have hs : ‖x‖ = v.step ^ (k+1) := by
    simpa only [simpleRootCell,mem_sphere,dist_zero_right] using hx
  have hm : StrictMono (fun k : ℕ => v.step ^ k) := pow_right_strictMono₀ v.one_lt_step
  have hl : 1 < ‖x‖ := by
    rw [hs]
    simpa only [pow_zero] using hm (Nat.zero_lt_succ k)
  let u : Kv := lowerIntegral v h ⟨x⁻¹,Local.mem_integers.mpr (by
    rw [norm_inv]
    exact inv_le_one_of_one_le₀ hl.le)⟩
  change (compactExtend v α ψ).val.val (u*g).val = (compactExtend v (fun _ => 1) ψ).val.val (u*g).val
  rw [compactExtend_at_compact,compactExtend_at_compact]

/-- All coefficients come from angular integrals of the parameter-independent compact
vector; normalizing the spherical line leaves just one pole factor per simple root. -/
def rootNumerator (h : IsSimpleRoot i j) (ψ : compactPictureSpace (n := n) v)
    (g : Kv) (L : ℕ) : ℂ[X] :=
  (1-X) * (C (unitCell v h ψ g) + ∑ k ∈ Finset.range L,
    C ((q : ℂ) ^ (-((k+1 : ℕ) : ℤ)) * angularCell v h ψ g k) * X^(k+1)) +
    C ((1-(q : ℂ)⁻¹) * ψ.val g) * X^(L+1)

def rootNormalizedAt (h : IsSimpleRoot i j) (ψ : compactPictureSpace (n := n) v)
    (g : Kv) (L : ℕ) (z : ℂ) : ℂ :=
  (rootNumerator v h ψ g L).eval z / (1-(q : ℂ)⁻¹*z)

def StableCompactLevel (h : IsSimpleRoot i j) (U : OpenSubgroup Kv) (L : ℕ) : Prop :=
  ∀ k ≥ L, ∀ x ∈ simpleRootCell v (k+1),
    ∃ y : Place.subring (Place.fin v), y.val = x⁻¹ ∧ ∀ g : Kv, ∀ ψ : Kv → ℂ,
      (∀ (a : Kv) (u : Kv), u ∈ U → ψ (a*u) = ψ a) → ψ (lowerIntegral v h y*g) = ψ g

theorem existsStableCompactLevel (h : IsSimpleRoot i j) (U : OpenSubgroup Kv) :
    ∃ L, StableCompactLevel v h U L :=
  uniformRightLevel_lowerStable v U h

theorem rootNormalizedAt_eq_integral (h : IsSimpleRoot i j) (U : OpenSubgroup Kv) (L : ℕ)
    (hL : StableCompactLevel v h U L) (ψ : compactPictureSpace (n := n) v)
    (hψ : ∀ a u : Kv, u ∈ U → ψ.val (a*u) = ψ.val a)
    (g : Kv) (α : Fin n → ℂˣ) (hr : ‖(α i : ℂ) / α j‖ < 1) :
    let z := (α i : ℂ)/α j
    rootNormalizedAt v h ψ g L z =
      fullSimpleIntegral v α h (compactExtend v α ψ) g.val / gindikinKarpelevichFactor v z := by
  dsimp
  let z : ℂ := (α i : ℂ)/α j
  let f := compactExtend v α ψ
  have htail (k : ℕ) (hk : L ≤ k) (x : Fv) (hx : x ∈ simpleRootCell v (k+1)) :
      f.val.val (GeneralLinearGroup.transvection j i h.lt.ne' x⁻¹ * g.val) = f.val.val g.val := by
    obtain ⟨y,hy,hh⟩ := hL k hk x hx
    change (compactExtend v α ψ).val.val
      (GeneralLinearGroup.transvection j i h.lt.ne' x⁻¹ * g.val) =
        (compactExtend v α ψ).val.val g.val
    rw [← hy]
    change (compactExtend v α ψ).val.val (lowerIntegral v h y*g).val =
      (compactExtend v α ψ).val.val g.val
    rw [compactExtend_at_compact,compactExtend_at_compact]
    exact hh g ψ.val hψ
  rw [fullSimpleIntegral_finiteShells v α h hr f g.val L htail]
  change rootNormalizedAt v h ψ g L z = _
  rw [rootNormalizedAt,rootNumerator]
  simp only [eval_add,eval_mul,eval_sub,eval_one,eval_X,eval_C,eval_finsetSum,eval_pow]
  simp only [f,unitCell_eq,angularCell_eq,compactExtend_at_compact]
  have hz : 1-z ≠ 0 := by
    intro hz
    have he : z=1 := (sub_eq_zero.mp hz).symm
    change ‖z‖ < 1 at hr
    simp [he] at hr
  have hq : 1 ≤ (q : ℝ) := by exact_mod_cast (Nat.zero_lt_one.trans (NumberField.HeightOneSpectrum.one_lt_absNorm v))
  have hzq : 1-(q : ℂ)⁻¹*z ≠ 0 := by
    intro hzero
    have hh : 1 = (q : ℂ)⁻¹*z := sub_eq_zero.mp hzero
    have hn := congrArg norm hh
    rw [norm_one,norm_mul,norm_inv,Complex.norm_natCast] at hn
    have ha : (q : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hq
    have hb : ‖z‖ < 1 := hr
    exact hb.not_ge (hn ▸ (mul_le_of_le_one_left (norm_nonneg z) ha))
  rw [gindikinKarpelevichFactor]
  unfold z at hz hzq ⊢
  generalize ((α i : ℂ)/(α j : ℂ)) = Z at hz hzq ⊢
  have hs : (∑ k ∈ Finset.range L, ((q : ℂ)^(-((k+1:ℕ):ℤ)) * angularCell v h ψ g k) * Z^(k+1)) =
      (∑ k ∈ Finset.range L, ((q : ℂ)^(-((k+1:ℕ):ℤ)) * Z^(k+1)) * angularCell v h ψ g k) :=
    Finset.sum_congr rfl (fun k _ => by ring)
  rw [hs]
  let A := unitCell v h ψ g + ∑ k ∈ Finset.range L,
    ((q : ℂ)^(-((k+1:ℕ):ℤ)) * Z^(k+1)) * angularCell v h ψ g k
  change ((1-Z)*A + ((1-(q : ℂ)⁻¹)*ψ.val g)*Z^(L+1)) / (1-(q : ℂ)⁻¹*Z) =
    (A + (1-(q : ℂ)⁻¹)*Z^(L+1)/(1-Z)*ψ.val g) / ((1-(q : ℂ)⁻¹*Z)/(1-Z))
  field_simp [hz,hzq]

end

end

end TruthMines.Core.NumberTheory.Automorphic.Intertwining.Smooth
