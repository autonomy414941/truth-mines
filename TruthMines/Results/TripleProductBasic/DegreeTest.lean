/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.Projection
public import TruthMines.Results.TripleProductBasic.SpectralRows
public import TruthMines.Results.TripleProductBasic.Witness
import Mathlib.Analysis.Fourier.AddCircle

/-!
# Extracting degree blocks on a circle in the convergence cone
-/

noncomputable section

namespace TruthMines.Results.TripleProductBasic

open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.RankinSelberg
open MeasureTheory Finset
open Geometry
open scoped Classical ENNReal

variable {K : Type} [Field K] [NumberField K] (v : FinPlace K)

namespace Fourier

namespace Canonical

/-!
## Extracting a degree from an absolutely summable Laurent series

No analytic continuation is used. A single circle in the open cone suffices.
-/

private lemma fourier_power (j : ℤ) (z : AddCircle (1 : ℝ)) :
    fourier j z = (z.toCircle : ℂ) ^ j := by
  rw [fourier_apply,AddCircle.toCircle_zsmul,Circle.coe_zpow]

private lemma character_mean (a : ℂ) (w j : ℤ) :
    (∫ z : AddCircle (1 : ℝ), fourier (-w) z * fourier j z * a ∂AddCircle.haarAddCircle) =
    if j = w then a else 0 := by
  rw [integral_mul_const]
  have he := congrFun (fourierCoeff_fourier (T := (1 : ℝ)) j) w
  simp only [fourierCoeff,smul_eq_mul,Pi.single_apply] at he
  rw [he]
  by_cases h : j = w
  · simp [h]
  · simp [h,Ne.symm h]

public lemma degree_zero {ι : Type} [Countable ι] (d : ι → ℤ) (c : ι → ℂ)
    (h : ∀ z : ℂ, ‖z‖ = 1 → HasSum (fun i => z ^ d i * c i) 0)
    (w : ℤ) (s : Finset ι) (hs : ∀ i ∈ s, d i = w)
    (hz : ∀ i ∉ s, d i = w → c i = 0) :
    ∑ i ∈ s, c i = 0 := by
  let μ := AddCircle.haarAddCircle (T := (1 : ℝ))
  let F (i : ι) (z : AddCircle (1 : ℝ)) := fourier (-w) z * fourier (d i) z * c i
  have h₀ : HasSum c 0 := by simpa only [one_zpow,one_mul] using h 1 norm_one
  have ht (i : ι) (z : AddCircle (1 : ℝ)) : ‖F i z‖ = ‖c i‖ := by
    simp only [F,norm_mul,fourier_apply,Circle.norm_coe,one_mul]
  have hi (i : ι) : Integrable (F i) μ := by
    have hc : Continuous (F i) :=
      ((fourier _).continuous.mul (fourier _).continuous).mul continuous_const
    exact (integrable_const ‖c i‖).mono' hc.aestronglyMeasurable
      (Filter.Eventually.of_forall fun z => (ht i z).le)
  have hm : Summable (fun i => ∫ z, ‖F i z‖ ∂μ) := by
    simpa only [ht,integral_const,probReal_univ,one_smul] using
      (show Summable (fun i => ‖c i‖) from h₀.summable.norm)
  have ha (z : AddCircle (1 : ℝ)) : (∑' i, F i z) = 0 := by
    simpa only [F,fourier_power,mul_assoc,mul_zero] using
      ((h z.toCircle (Circle.norm_coe _)).mul_left (fourier (-w) z)).tsum_eq
  have he := (hasSum_integral_of_summable_integral_norm hi hm).tsum_eq
  rw [tsum_eq_sum (s := s)] at he
  · simp only [ha,integral_zero] at he
    refine Eq.trans ?_ he
    refine sum_congr rfl fun i h' => ?_
    exact ((character_mean (c i) w (d i)).trans (ite_eq_left (hs i h'))).symm
  · intro i hi'
    unfold F μ
    rw [character_mean]
    split
    · exact hz _ hi' ‹_›
    · rfl

/-!
## A circle in the absolute cone for each choice of inverse Satake roots
-/

@[expose] public def along (D : Roots) (z : ℂ) : Parameters := ⟨z^2,fun _ => z,D⟩

public lemma along_Z (D : Roots) {z : ℂ} (hz : z ≠ 0) (i : B) :
    (along D z).Z (rootQ v) i = z / rootQ v := by
  simp only [Parameters.Z,along,prod_const,card_univ,show Fintype.card B = 3 from rfl]
  have hn := Complex.ofReal_ne_zero.mpr (root_pos v).ne'
  field_simp

public lemma along_monomial (D : Roots) {z : ℂ} (hz : z ≠ 0) (s : Label) (n : ℤ) :
    monomial (along D z) s n = z ^ charge s n := by
  simp only [monomial,along,Fin.prod_univ_three,← zpow_ofNat z 2,← zpow_mul,
    ← zpow_add₀ hz,charge,Fin.sum_univ_three]

public lemma circle_exists (D : Roots) :
    ∃ t : ℂ, t ≠ 0 ∧ ∀ z : ℂ, ‖z‖ = 1 → (along D (z*t)).integralCone (rootQ v) := by
  let R := ‖D‖ + 1
  have hR : 1 ≤ R := le_add_of_nonneg_left (norm_nonneg _)
  have hR' : 0 < R := zero_lt_one.trans_le hR
  let u := 1 / (16 * R)
  have hu : 0 < u := by unfold u; positivity
  have hub : u * R = 1/16 := by unfold u; field_simp
  have hu' : u ≤ 1/16 := by rw [← hub]; exact le_mul_of_one_le_right hu.le hR
  let t := u^3 / R^3
  have ht : 0 < t := by unfold t; positivity
  have ht' : t * R^3 = u^3 := div_mul_cancel₀ _ (pow_ne_zero _ hR'.ne')
  refine ⟨t,Complex.ofReal_ne_zero.mpr ht.ne',fun z hz => ?_⟩
  have hw : ‖z * (t : ℂ)‖ = t := by
    rw [norm_mul,hz,one_mul,Complex.norm_of_nonneg ht.le]
  have hn : z * (t : ℂ) ≠ 0 := norm_ne_zero_iff.mp (hw.trans_ne ht.ne')
  refine ⟨fun _ => hn,‖D‖,R^2,u,1/2,norm_nonneg _,?_,?_,hu,by norm_num,by norm_num,
    ?_,?_,?_,?_⟩
  · exact (show ‖D‖ < R from lt_add_one _).trans_le (by nlinarith)
  · exact fun i j => (norm_le_pi_norm (D i) j).trans (norm_le_pi_norm D i)
  · exact (pow_le_pow_left₀ hu.le hu' 6).trans (by norm_num)
  · simp only [along,norm_pow,hw]
    rw [show (R^2)^3 = (R^3)^2 by ring,← mul_pow,ht']
    ring
  · intro i
    simp only [along,hw]
    calc
      _ ≤ t * R^3 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR (by decide)) ht.le
      _ = u^3 := ht'
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right hu' (sq_nonneg u),sq_nonneg u]
  · intro i
    rw [along_Z v D hn,norm_div,hw,Complex.norm_of_nonneg (root_pos v).le,
      div_mul_cancel₀ _ (root_pos v).ne']
    calc
      _ = t * R^3 * R := by ring
      _ = u^2 * (u*R) := by rw [ht']; ring
      _ ≤ _ := by rw [hub]; nlinarith [mul_le_mul_of_nonneg_left hu' hu.le]

/-!
## Testing the difference of two sections by normalized Whittaker inputs
-/

section

variable {v} {ξ : Scale v} {α : Satake} {W : Functions v}
  {P : Parameters} {f g : Section v} {t : Base × ℤ}

public lemma zeta_support (hf : supported v f) (hw : unramified v ξ α W)
    (h : ¬ active t) : zeta v ξ f P α W t = 0 := by
  rw [zeta]
  by_cases hn : weight v P α W t.1 t.2 = 0
  · rw [hn,zero_mul]
  · have he (w y d) : f t.1 w y d = 0 := by
      by_contra hz
      exact h ⟨(hf _ _ _ _ hz).1,weight_support v P hw hn⟩
    simp only [orbital,he,zero_mul,integral_zero,mul_zero]

public lemma zeta_tag (hc : P.cone (rootQ v))
    (hD : ∀ i j, P.D i j = (α i j : ℂ)⁻¹) (hw : unramified v ξ α W) (ha : active t) :
    zeta v ξ f P α W t = spectrum v P W (tag t).1 (tag t).2 *
      observation v ξ f t.1 (tag t).2 := by
  rw [zeta,weight_formula _ _ hc hD hw ha.1 ha.2,observation]
  simp only [tag,orderAt,frequency,add_sub_cancel_right,mul_assoc]

@[expose] public def matched (ξ : Scale v) (f g : Section v) : Prop :=
  ∀ (α : Satake) (W : Functions v), unramified v ξ α W → (∀ i, W i 1 = 1) →
    ∀ P : Parameters, (∀ i j, P.D i j = (α i j : ℂ)⁻¹) → IsOfFinOrder P.D →
      P.integralCone (rootQ v) →
      HasSum (fun t => zeta v ξ f P α W t - zeta v ξ g P α W t) 0

@[expose] public def gapAt (ξ : Scale v) (f g : Section v) (t : Base × ℤ) : ℂ :=
  observation v ξ f t.1 (tag t).2 - observation v ξ g t.1 (tag t).2

@[expose] public def testTerm (ξ : Scale v) (f g : Section v) (D : Roots) (t : Base × ℤ) : ℂ :=
  if active t then schursAt D (rows (tag t).1 (tag t).2) * gapAt ξ f g t else 0

public lemma test_term (hf : Admissible f) (hg : Admissible g)
    (hw : unramified v ξ α W) (h1 : ∀ i, W i 1 = 1)
    {D : Roots} (hD : ∀ i j, D i j = (α i j : ℂ)⁻¹)
    {z : ℂ} (hz : z ≠ 0) (hc : (along D z).integralCone (rootQ v)) (t : Base × ℤ) :
    zeta v ξ f (along D z) α W t - zeta v ξ g (along D z) α W t =
    z ^ degreeAt t.1 t.2 * testTerm ξ f g D t := by
  by_cases h : active t
  · rw [zeta_tag (smaller_cone v hc) hD hw h,zeta_tag (smaller_cone v hc) hD hw h,
      ← mul_sub,spectrum,along_monomial _ hz,testTerm,ite_eq_left h,gapAt]
    simp only [tag,charge_eq,h1,prod_const_one,mul_one,mul_assoc]
    rfl
  · rw [zeta_support hf.support hw h,zeta_support hg.support hw h,
      testTerm,ite_eq_right h,mul_zero,sub_self]

public lemma countable_base : Countable Base := by
  let e (x : Base) := (x.T,x.κ,x.a,x.b)
  apply Function.Injective.countable (f := e)
  intro x y h
  cases x
  cases y
  simp only [e,Prod.mk.injEq] at h
  obtain ⟨rfl,rfl,rfl,rfl⟩ := h
  rfl

end

/-!
## A finite identity of characters for every weighted degree
-/

section

attribute [local instance] countable_base

variable {v} {ξ : Scale v} {f g : Section v} {D : Roots}

public lemma block_zero (hf : Admissible f) (hg : Admissible g)
    (he : matched ξ f g) (hD : IsOfFinOrder D) (w : ℤ) :
    ∑ t ∈ blockAt w, testTerm ξ f g D t = 0 := by
  have hn (i j) : D i j ≠ 0 := by
    obtain ⟨n,hp,he⟩ := isOfFinOrder_iff_pow_eq_one.mp hD
    have ht : D i j ^ n = 1 := by
      simpa only [Pi.pow_apply,Pi.one_apply] using congrFun (congrFun he i) j
    intro hz
    rw [hz,zero_pow hp.ne'] at ht
    exact zero_ne_one ht
  let α : Satake := fun i j => (Units.mk0 (D i j) (hn i j))⁻¹
  have hα (i j) : D i j = (α i j : ℂ)⁻¹ := by simp [α,Units.val_inv_eq_inv_val]
  obtain ⟨W,hw,h1⟩ := normalized_inputs v ξ α
  obtain ⟨a,ha,hc⟩ := circle_exists v D
  let d (t : Base × ℤ) := degreeAt t.1 t.2
  let c (t : Base × ℤ) := a ^ d t * testTerm ξ f g D t
  have hz (z : ℂ) (hz : ‖z‖ = 1) : HasSum (fun t => z ^ d t * c t) 0 := by
    have hn : z*a ≠ 0 := mul_ne_zero (norm_ne_zero_iff.mp (hz.trans_ne one_ne_zero)) ha
    refine (he α W hw h1 (along D (z*a)) hα hD (hc z hz)).congr_fun fun t => ?_
    rw [test_term hf hg hw h1 hα hn (hc z hz),mul_zpow,mul_assoc]
  have ht (t : Base × ℤ) (hn : t ∉ blockAt w) (hd : d t = w) : c t = 0 := by
    have h : ¬active t := fun h => hn (mem_block.mpr ⟨h.1,h.2,hd⟩)
    simp [c,testTerm,h]
  have h := degree_zero d c hz w (blockAt w) (fun _ ht => (mem_block.mp ht).2.2) ht
  apply mul_left_cancel₀ (zpow_ne_zero w ha)
  rw [mul_zero,mul_sum,← h]
  apply sum_congr rfl
  intro t ht
  unfold c d
  rw [(mem_block.mp ht).2.2]

public lemma block_schurs (hf : Admissible f) (hg : Admissible g)
    (he : matched ξ f g) (hD : IsOfFinOrder D) (w : ℤ) :
    ∑ t ∈ blockAt w, schursAt D (rows (tag t).1 (tag t).2) * gapAt ξ f g t = 0 := by
  rw [← block_zero hf hg he hD w]
  apply sum_congr rfl
  intro t ht
  obtain ⟨hi,hd,_⟩ := mem_block.mp ht
  rw [testTerm,ite_eq_left (show active t from ⟨hi,hd⟩)]

end

end Canonical

end Fourier

end TruthMines.Results.TripleProductBasic
