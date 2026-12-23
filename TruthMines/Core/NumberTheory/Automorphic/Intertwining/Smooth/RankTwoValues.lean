/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Intertwining.Smooth.RankTwoLevels
public import TruthMines.Core.NumberTheory.Automorphic.Intertwining.Smooth.Simple
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! # Rank-two Haar calibration on the two Iwahori cells -/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.NumberTheory.Automorphic.Intertwining.Smooth

noncomputable section

section

open Matrix MeasureTheory MeasureTheory.Measure Metric Filter Topology Polynomial
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.Intertwining
open TruthMines.Core.LinearAlgebra.GeneralLinear
open scoped ENNReal Classical


variable {K : Type*} [Field K] [NumberField K]
variable (v : FinPlace K)
local notation "Fv" => Place.Completion (Place.fin v)
local notation "G₂" => FinitePlaceGL 2 v
local notation "K₂" => finitePlaceIntegralSubgroup 2 v
local notation "O" => Place.subring (Place.fin v)
local notation "q" => v.asIdeal.absNorm
local notation "μ" => unitAdditiveHaar v

abbrev V₁ := rightLevel v (rankTwoOpenLevel v 1)

def flagValues (ψ : V₁ v) : Fin 2 → ℂ := ![ψ.val.val 1, ψ.val.val (compactSwap v)]

private theorem flag_value_in_level (ψ : V₁ v) (g : K₂) (hg : g ∈ rankTwoOpenLevel v 1) :
    ψ.val.val g = ψ.val.val 1 := by simpa using ψ.property 1 g hg

private theorem flag_value_other_cell (ψ : V₁ v) (g : K₂) (hg : g ∉ rankTwoOpenLevel v 1) :
    ψ.val.val g = ψ.val.val (compactSwap v) := by
  obtain ⟨b,x,hb,h⟩ := factorRankTwoNonFirst v g hg
  have hg' : g = (⟨b.val,hb⟩ : K₂)*((compactSwap v)*(upperIntegral v x)) := Subtype.ext h
  rw [hg',ψ.val.property.2,ψ.property _ _ (upperIntegral_mem_firstLevel v x)]

theorem flagValues_injective : Function.Injective (flagValues v) := by
  intro ψ φ he
  have h₀ : ψ.val.val 1 = φ.val.val 1 := congrFun he 0
  have h₁ : ψ.val.val (compactSwap v) = φ.val.val (compactSwap v) := congrFun he 1
  apply Subtype.ext
  apply Subtype.ext
  funext g
  by_cases hg : g ∈ rankTwoOpenLevel v 1
  · rw [flag_value_in_level v ψ g hg,flag_value_in_level v φ g hg,h₀]
  · rw [flag_value_other_cell v ψ g hg,flag_value_other_cell v φ g hg,h₁]

private theorem swap_upper_swap (x : O) :
    compactSwap v * upperIntegral v x * compactSwap v = lowerIntegral v rankTwoSimple x := by
  apply Subtype.ext
  apply Units.ext
  ext a b
  fin_cases a <;> fin_cases b <;>
    change (((Gn.perm Fv (Equiv.swap (0:Fin 2) 1)).val *
      Matrix.transvection (0:Fin 2) 1 x.val) * (Gn.perm Fv (Equiv.swap (0:Fin 2) 1)).val) _ _ =
      Matrix.transvection 1 0 x.val _ _ <;>
    simp [Matrix.mul_apply,Fin.sum_univ_two,Gn.perm_apply,Matrix.transvection,Matrix.one_apply,
      Matrix.single_apply]

private theorem squareSwap : compactSwap v * compactSwap v = 1 := by
  apply Subtype.ext
  change Gn.perm Fv (Equiv.swap (0:Fin 2) 1) * Gn.perm Fv (Equiv.swap (0:Fin 2) 1) = 1
  rw [← map_mul, show Equiv.swap (0:Fin 2) 1 * Equiv.swap (0:Fin 2) 1 = 1 by
    exact Equiv.ext (fun a => Equiv.swap_apply_self _ _ a),map_one]

private theorem unitKernel_one (ψ : V₁ v) (α : Fin 2 → ℂˣ)
    (x : Fv) (hx : ‖x‖ ≤ 1) :
    fullSimpleKernel v α rankTwoSimple (compactExtend v α ψ.val) 1 x =
      ψ.val.val (compactSwap v) := by
  let y : O := ⟨x,Local.mem_integers.mpr hx⟩
  rw [fullSimpleKernel,mul_one]
  change (compactExtend v α ψ.val).val.val ((compactSwap v)*(upperIntegral v y)).val = _
  rw [compactExtend_at_compact,ψ.property _ _ (upperIntegral_mem_firstLevel v y)]

private theorem unitKernel_swap (ψ : V₁ v) (α : Fin 2 → ℂˣ)
    (x : Fv) (hx : ‖x‖ ≤ 1) :
    fullSimpleKernel v α rankTwoSimple (compactExtend v α ψ.val) (compactSwap v).val x =
      if ‖x‖ < 1 then ψ.val.val 1 else ψ.val.val (compactSwap v) := by
  let y : O := ⟨x,Local.mem_integers.mpr hx⟩
  change (compactExtend v α ψ.val).val.val
      ((compactSwap v)*(upperIntegral v y)*(compactSwap v)).val = _
  rw [swap_upper_swap,compactExtend_at_compact]
  by_cases hlt : ‖x‖ < 1
  · rw [ite_eq_left hlt]
    apply flag_value_in_level
    rw [lowerIntegral_mem_level_iff,pow_one]
    exact smallerThanOne_norm_le_step_inv v hlt
  · rw [ite_eq_right hlt]
    apply flag_value_other_cell
    intro h
    have hh := (lowerIntegral_mem_level_iff v y 1).1 h
    rw [pow_one] at hh
    exact hlt (hh.trans_lt (inv_lt_one_of_one_lt₀ v.one_lt_step))

private theorem unitIntegral_one (ψ : V₁ v) (α : Fin 2 → ℂˣ) :
    (∫ x in simpleRootCell v 0, fullSimpleKernel v α rankTwoSimple
      (compactExtend v α ψ.val) 1 x ∂μ) = ψ.val.val (compactSwap v) := by
  rw [setIntegral_congr_fun (simpleRootCell_measurable v _) (g := fun _ => ψ.val.val (compactSwap v))
    (fun x hx => unitKernel_one v ψ α x (by simpa only [simpleRootCell,mem_closedBall,dist_zero_right] using hx)),
    setIntegral_const,simpleRootCell,measureReal_def,unitAdditiveHaar_closedBall_one,ENNReal.toReal_one,one_smul]

private theorem unitIntegral_swap (ψ : V₁ v) (α : Fin 2 → ℂˣ) :
    (∫ x in simpleRootCell v 0, fullSimpleKernel v α rankTwoSimple
      (compactExtend v α ψ.val) (compactSwap v).val x ∂μ) =
      (q : ℂ)⁻¹*ψ.val.val 1 + (1-(q : ℂ)⁻¹)*ψ.val.val (compactSwap v) := by
  let f := fullSimpleKernel v α rankTwoSimple (compactExtend v α ψ.val) (compactSwap v).val
  have he : simpleRootCell v 0 = ball (0:Fv) 1 ∪ sphere (0:Fv) 1 := by
    ext x
    simp only [simpleRootCell,mem_closedBall,dist_zero_right,Set.mem_union,mem_ball,mem_sphere]
    exact le_iff_lt_or_eq
  have hdis : Disjoint (ball (0:Fv) 1) (sphere (0:Fv) 1) := Set.disjoint_left.mpr (by
    intro x hx hy
    rw [mem_ball,dist_zero_right] at hx
    rw [mem_sphere,dist_zero_right] at hy
    exact (lt_irrefl 1 (hy ▸ hx)))
  have hb (x : Fv) (hx : x ∈ ball (0:Fv) 1) : f x = ψ.val.val 1 := by
    rw [mem_ball,dist_zero_right] at hx
    unfold f
    rw [unitKernel_swap v ψ α x hx.le,ite_eq_left hx]
  have hs (x : Fv) (hx : x ∈ sphere (0:Fv) 1) : f x = ψ.val.val (compactSwap v) := by
    rw [mem_sphere,dist_zero_right] at hx
    unfold f
    rw [unitKernel_swap v ψ α x hx.le,ite_eq_right (by rw [hx]; exact lt_irrefl 1)]
  have hi : IntegrableOn f (ball (0:Fv) 1) μ := by
    refine (integrableOn_congr_fun hb measurableSet_ball).2 (integrableOn_const ?_)
    exact ne_of_lt ((measure_mono ball_subset_closedBall).trans_lt
      (by rw [unitAdditiveHaar_closedBall_one]; exact ENNReal.one_lt_top))
  have hj : IntegrableOn f (sphere (0:Fv) 1) μ := by
    refine (integrableOn_congr_fun hs isClosed_sphere.measurableSet).2 (integrableOn_const ?_)
    exact ne_of_lt ((measure_mono sphere_subset_closedBall).trans_lt
      (by rw [unitAdditiveHaar_closedBall_one]; exact ENNReal.one_lt_top))
  change (∫ x in simpleRootCell v 0, f x ∂μ) = _
  rw [he,setIntegral_union hdis isClosed_sphere.measurableSet hi hj,
    setIntegral_congr_fun measurableSet_ball hb,setIntegral_congr_fun isClosed_sphere.measurableSet hs,
    setIntegral_const,setIntegral_const,measureReal_def,measureReal_def,
    unitAdditiveHaar_openBall_one,unitAdditiveHaar_sphere_one,ENNReal.toReal_inv,ENNReal.toReal_natCast]
  have hq : (1 : ℝ≥0∞) ≥ (q : ℝ≥0∞)⁻¹ :=
    ENNReal.inv_le_one.mpr (by exact_mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm v).le)
  rw [ENNReal.toReal_sub_of_le hq (by simp),ENNReal.toReal_one,ENNReal.toReal_inv,ENNReal.toReal_natCast,
    Complex.real_smul,Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_natCast,
    Complex.ofReal_sub,Complex.ofReal_one,Complex.ofReal_inv,Complex.ofReal_natCast]

private theorem lowerTailCompact (k : ℕ) {x : Fv} (hx : x ∈ simpleRootCell v (k+1)) :
    ∃ y : O, y.val = x⁻¹ ∧ lowerIntegral v rankTwoSimple y ∈ rankTwoOpenLevel v 1 := by
  have hx₁ : ‖x‖ = v.step^(k+1) := by
    simpa only [simpleRootCell,mem_sphere,dist_zero_right] using hx
  have hi := pow_right_strictMono₀ v.one_lt_step
  have hx₂ : 1 < ‖x‖ := by rw [hx₁]; simpa only [pow_zero] using hi (Nat.zero_lt_succ k)
  let y : O := ⟨x⁻¹,Local.mem_integers.mpr (by rw [norm_inv]; exact inv_le_one_of_one_le₀ hx₂.le)⟩
  refine ⟨y,rfl,?_⟩
  rw [lowerIntegral_mem_level_iff,pow_one]
  change ‖x⁻¹‖ ≤ v.step⁻¹
  rw [norm_inv,hx₁]
  have hp := hi.monotone (show 1 ≤ k+1 by omega)
  rw [pow_one] at hp
  exact inv_anti₀ v.step_pos hp

private theorem lowerTail_one (ψ : V₁ v) (α : Fin 2 → ℂˣ)
    (k : ℕ) (x : Fv) (hx : x ∈ simpleRootCell v (k+1)) :
    (compactExtend v α ψ.val).val.val
      (GeneralLinearGroup.transvection (1:Fin 2) 0 rankTwoSimple.lt.ne' x⁻¹ * 1) =
      (compactExtend v α ψ.val).val.val 1 := by
  obtain ⟨y,hy,hm⟩ := lowerTailCompact v k hx
  rw [←hy,mul_one]
  change (compactExtend v α ψ.val).val.val (lowerIntegral v rankTwoSimple y).val =
    (compactExtend v α ψ.val).val.val (1 : K₂).val
  rw [compactExtend_at_compact,compactExtend_at_compact]
  exact flag_value_in_level v ψ _ hm

private theorem lowerTail_swap (ψ : V₁ v) (α : Fin 2 → ℂˣ)
    (k : ℕ) (x : Fv) (hx : x ∈ simpleRootCell v (k+1)) :
    (compactExtend v α ψ.val).val.val
      (GeneralLinearGroup.transvection (1:Fin 2) 0 rankTwoSimple.lt.ne' x⁻¹ * (compactSwap v).val) =
      (compactExtend v α ψ.val).val.val (compactSwap v).val := by
  obtain ⟨y,hy,_⟩ := lowerTailCompact v k hx
  rw [←hy]
  change (compactExtend v α ψ.val).val.val
    ((lowerIntegral v rankTwoSimple y)*(compactSwap v)).val =
    (compactExtend v α ψ.val).val.val (compactSwap v).val
  rw [← swap_upper_swap v y,mul_assoc,squareSwap,mul_one,
    compactExtend_at_compact,compactExtend_at_compact,ψ.property _ _ (upperIntegral_mem_firstLevel v y)]

theorem smallIntegral_two_values (ψ : V₁ v) (α : Fin 2 → ℂˣ)
    (hr : ‖(α 0 : ℂ)/α 1‖ < 1) :
    let r := (α 0 : ℂ)/α 1
    fullSimpleIntegral v α rankTwoSimple (compactExtend v α ψ.val) 1 =
      ψ.val.val (compactSwap v) + (1-(q : ℂ)⁻¹)*r/(1-r)*ψ.val.val 1 ∧
    fullSimpleIntegral v α rankTwoSimple (compactExtend v α ψ.val) (compactSwap v).val =
      (q : ℂ)⁻¹*ψ.val.val 1 + (1-(q : ℂ)⁻¹)*ψ.val.val (compactSwap v) +
        (1-(q : ℂ)⁻¹)*r/(1-r)*ψ.val.val (compactSwap v) := by
  dsimp
  constructor
  · rw [fullSimpleIntegral_finiteShells v α rankTwoSimple hr _ 1 0 (fun k _ => lowerTail_one v ψ α k),
      unitIntegral_one]
    change _ + _ + _ * (compactExtend v α ψ.val).val.val (1 : K₂).val = _
    simp only [Finset.range_zero,Finset.sum_empty,add_zero,zero_add,pow_one,compactExtend_at_compact]
  · rw [fullSimpleIntegral_finiteShells v α rankTwoSimple hr _ (compactSwap v).val 0
      (fun k _ => lowerTail_swap v ψ α k),unitIntegral_swap]
    simp only [Finset.range_zero,Finset.sum_empty,add_zero,zero_add,pow_one,compactExtend_at_compact]

end

section

open Matrix Polynomial


/-- The two coordinates are evaluation at the two Iwahori cells 1 and s. -/
def rankOneTwoValues (q r : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := fun i j =>
  (if i = 0 then (if j = 0 then (q-1)*r else q*(1-r))
  else (if j = 0 then 1-r else q-1)) / (q-r)

theorem rankOneTwoValues_at_one (q : ℂ) (hq₁ : q ≠ 1) :
    rankOneTwoValues q 1 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rankOneTwoValues,sub_ne_zero.mpr hq₁]

theorem rankOneTwoValues_inverse (q r : ℂ) (hq : q ≠ 0) (hr : r ≠ 0)
    (hp : r ≠ q) (hz : r ≠ q⁻¹) :
    rankOneTwoValues q r * rankOneTwoValues q r⁻¹ = 1 := by
  have h₁ : q-r ≠ 0 := sub_ne_zero.mpr hp.symm
  have h₂ : q-r⁻¹ ≠ 0 := by
    intro h
    exact hz (by simpa only [inv_inv] using (congrArg Inv.inv (sub_eq_zero.mp h)).symm)
  have h₃ : q*r-1 ≠ 0 := by
    intro h
    apply hz
    calc
      r = (q*r)*q⁻¹ := by field_simp
      _ = _ := by rw [sub_eq_zero.mp h,one_mul]
  have h₄ : -1+r*q ≠ 0 := by convert h₃ using 1; ring
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [rankOneTwoValues,Matrix.mul_apply,Fin.sum_univ_two,Matrix.one_apply] <;>
    field_simp [hq,hr,h₁,h₂,h₃,h₄] <;> ring_nf <;>
    field_simp [hq,hr,h₁,h₂,h₃,h₄] <;> ring

end

section

open Matrix MeasureTheory Polynomial
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.Intertwining


variable {K : Type*} [Field K] [NumberField K]
variable (v : FinPlace K)
local notation "K₂" => finitePlaceIntegralSubgroup 2 v
local notation "q" => v.asIdeal.absNorm
local notation "H₁" => rankTwoOpenLevel v 1

private theorem rankTwoPoleDen (z : ℂ) (hz : z ≠ (q : ℂ)) : 1-(q : ℂ)⁻¹*z ≠ 0 := by
  have hq : (q : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.zero_lt_one.trans (NumberField.HeightOneSpectrum.one_lt_absNorm v)).ne'
  intro h
  apply hz
  have he := sub_eq_zero.mp h
  calc
    z = (q : ℂ)*((q : ℂ)⁻¹*z) := by rw [← mul_assoc,mul_inv_cancel₀ hq,one_mul]
    _ = _ := by rw [←he,mul_one]

private theorem nonpole_small (z : ℂ) (hz : ‖z‖ < 1) :
    1-z ≠ 0 ∧ z ≠ (q : ℂ) := by
  constructor
  · intro h
    have h' : z=1 := (sub_eq_zero.mp h).symm
    simp [h'] at hz
  · intro h
    rw [h,Complex.norm_natCast] at hz
    have hq : 1 < (q : ℝ) := by exact_mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm v)
    exact hq.not_gt hz

theorem numerator_at_first (L : ℕ) (hL : StableCompactLevel v rankTwoSimple H₁ L)
    (ψ : rightLevel v H₁) :
    rootNumerator v rankTwoSimple ψ.val 1 L =
      C ((1-(q : ℂ)⁻¹)*ψ.val.val 1)*X + C (ψ.val.val (compactSwap v))*(1-X) := by
  apply polyUnique_of_small_normalized v
  intro z hz hr
  change rootNormalizedAt v rankTwoSimple ψ.val 1 L z = _
  rw [rootNormalizedAt_oneRoot v rankTwoSimple H₁ L hL ψ.val ψ.property 1 z hz hr]
  let α := oneRootParameter (0 : Fin 2) z hz
  have hα : (α 0 : ℂ)/α 1 = z := oneRootParameter_ratio rankTwoSimple z hz
  have hI := smallIntegral_two_values v ψ α (hα ▸ hr)
  rw [hα] at hI
  change fullSimpleIntegral v α rankTwoSimple (compactExtend v α ψ.val) 1 /
    gindikinKarpelevichFactor v z = _
  rw [hI.1,gindikinKarpelevichFactor]
  simp only [eval_add,eval_mul,eval_C,eval_X,eval_sub,eval_one]
  obtain ⟨hd,hq⟩ := nonpole_small v z hr
  field_simp [hd,rankTwoPoleDen v z hq]
  ring

theorem numerator_at_second (L : ℕ) (hL : StableCompactLevel v rankTwoSimple H₁ L)
    (ψ : rightLevel v H₁) :
    rootNumerator v rankTwoSimple ψ.val (compactSwap v) L =
      C ((q : ℂ)⁻¹*ψ.val.val 1)*(1-X) + C ((1-(q : ℂ)⁻¹)*ψ.val.val (compactSwap v)) := by
  apply polyUnique_of_small_normalized v
  intro z hz hr
  change rootNormalizedAt v rankTwoSimple ψ.val (compactSwap v) L z = _
  rw [rootNormalizedAt_oneRoot v rankTwoSimple H₁ L hL ψ.val ψ.property (compactSwap v) z hz hr]
  let α := oneRootParameter (0 : Fin 2) z hz
  have hα : (α 0 : ℂ)/α 1 = z := oneRootParameter_ratio rankTwoSimple z hz
  have hI := smallIntegral_two_values v ψ α (hα ▸ hr)
  rw [hα] at hI
  change fullSimpleIntegral v α rankTwoSimple (compactExtend v α ψ.val) (compactSwap v).val /
    gindikinKarpelevichFactor v z = _
  rw [hI.2,gindikinKarpelevichFactor]
  simp only [eval_add,eval_mul,eval_C,eval_X,eval_sub,eval_one]
  obtain ⟨hd,hq⟩ := nonpole_small v z hr
  field_simp [hd,rankTwoPoleDen v z hq]
  ring

theorem normalizedRoot_flag_matrix (L : ℕ) (hL : StableCompactLevel v rankTwoSimple H₁ L)
    (ψ : rightLevel v H₁) (z : ℂ) (hz : z ≠ q) :
    flagValues v (normalizedRootAtLevel v rankTwoSimple H₁ L hL ψ z) =
      rankOneTwoValues q z *ᵥ flagValues v ψ := by
  have hq : (q : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.zero_lt_one.trans (NumberField.HeightOneSpectrum.one_lt_absNorm v)).ne'
  have hd := rankTwoPoleDen v z hz
  have hqz : (q : ℂ)-z ≠ 0 := sub_ne_zero.mpr hz.symm
  have hds : 1-(q : ℂ)⁻¹*z = ((q : ℂ)-z)/(q : ℂ) := by field_simp [hq]
  funext k
  fin_cases k
  · change rootNormalizedAt v rankTwoSimple ψ.val 1 L z =
      (rankOneTwoValues q z *ᵥ flagValues v ψ) 0
    rw [rootNormalizedAt,numerator_at_first v L hL]
    rw [Matrix.mulVec_apply,dotProduct,Fin.sum_univ_two]
    simp only [eval_add,eval_mul,eval_C,eval_X,eval_sub,eval_one]
    rw [hds]
    simp [Matrix.row,rankOneTwoValues,flagValues]
    field_simp [hq,hd,hqz]
  · change rootNormalizedAt v rankTwoSimple ψ.val (compactSwap v) L z =
      (rankOneTwoValues q z *ᵥ flagValues v ψ) 1
    rw [rootNormalizedAt,numerator_at_second v L hL]
    rw [Matrix.mulVec_apply,dotProduct,Fin.sum_univ_two]
    simp only [eval_add,eval_mul,eval_C,eval_X,eval_sub,eval_one]
    rw [hds]
    simp [Matrix.row,rankOneTwoValues,flagValues]
    field_simp [hq,hd,hqz]

/-- The actual normalized simple continuation has exact inverse on the
Iwahori-fixed space, not just on its spherical line. -/
theorem normalizedRoot_inverse_firstLevel (L : ℕ) (hL : StableCompactLevel v rankTwoSimple H₁ L)
    (ψ : rightLevel v H₁) (z : ℂ) (hz : z ≠ 0) (h₁ : z ≠ q) (h₂ : z ≠ (q : ℂ)⁻¹) :
    normalizedRootAtLevel v rankTwoSimple H₁ L hL
      (normalizedRootAtLevel v rankTwoSimple H₁ L hL ψ z) z⁻¹ = ψ := by
  have hq : (q : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.zero_lt_one.trans (NumberField.HeightOneSpectrum.one_lt_absNorm v)).ne'
  have h' : z⁻¹ ≠ (q : ℂ) := by
    intro h
    exact h₂ (by simpa only [inv_inv] using congrArg Inv.inv h)
  have h₂' : z⁻¹ ≠ (q : ℂ)⁻¹ := by
    intro h
    exact h₁ (by simpa only [inv_inv] using congrArg Inv.inv h)
  apply flagValues_injective v
  have hm' := rankOneTwoValues_inverse q z⁻¹ hq (inv_ne_zero hz) h' h₂'
  rw [inv_inv] at hm'
  rw [normalizedRoot_flag_matrix v L hL _ _ h',normalizedRoot_flag_matrix v L hL ψ z h₁,
    Matrix.mulVec_mulVec,hm']
  simp

end

end

end TruthMines.Core.NumberTheory.Automorphic.Intertwining.Smooth
