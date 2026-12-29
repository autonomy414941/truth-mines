/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.ProfileBounds
public import TruthMines.Results.TripleProductBasic.Statement.Quotient
public import TruthMines.Results.TripleProductBasic.Support
public import TruthMines.Results.TripleProductBasic.Torus

/-!
# Absolute integration of chart slices
-/

noncomputable section

namespace TruthMines.Results.TripleProductBasic

open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Automorphic.Whittaker.Spherical
open MeasureTheory
open scoped Classical

variable {K : Type} [Field K] [NumberField K] (v : FinPlace K)

/-!
## Compact slices and Fubini on the product measure

Smoothness and compact support at fixed orders give joint
integrability. Fubini then transfers the uniform L¹ estimates
through the three integrations.
-/

section

open IsUltrametricDist

variable {v} (x : Base) {f : Section v}

public lemma slice_compact (hs : supported v f) : HasCompactSupport (onChart v f x) := by
  have hc : IsCompact (box v x.b) :=
    isCompact_univ_pi fun _ => isCompact_closedBall _ _
  apply HasCompactSupport.intro
    ((isCompact_univ (X := Angles v)).prod (hc.prod
      (isCompact_closedBall (0 : LocalField v) 1)))
  rintro ⟨w,y,d⟩ hn
  by_contra h
  obtain ⟨_,hd,hy⟩ := hs x w y d h
  apply hn
  refine ⟨Set.mem_univ _,(mem_box v _ y).mpr ?_,?_⟩
  · intro i
    have hi := hy i
    rw [norm_mul,norm_power,zpow_neg,← div_eq_mul_inv,zpow_natCast,
      div_le_iff₀ (pow_pos v.step_pos _),one_mul] at hi
    exact hi
  · simpa using hd

public lemma slice_integrable (hs : supported v f) (hm : smooth v f) :
    Integrable (onChart v f x) (volume v) := by
  have hc : Continuous (onChart v f x) := (hm x).continuous
  let : SecondCountableTopology (Angular v) :=
    (Units.isEmbedding_val₀.comp (Topology.IsEmbedding.subtypeVal
      (p := fun u => u ∈ Place.subgroup (Place.fin v)))).secondCountableTopology
  unfold volume tensorHaar angularHaar angles
  exact hc.integrable_of_hasCompactSupport (slice_compact x hs)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

public lemma split_domain {f : Domain v → E} (hf : Integrable f (volume v)) :
    (∫ a, f a ∂volume v) =
      ∫ w, ∫ y, ∫ d, f (w,y,d) ∂unitAdditiveHaar v ∂tensorHaar v ∂angularHaar v := by
  let : IsProbabilityMeasure (angularHaar v) := isProbabilityMeasure_iff.mpr (angular_univ v)
  let : SigmaFinite (tensorHaar v) := by unfold tensorHaar; infer_instance
  unfold volume at *
  rw [integral_prod _ hf]
  apply integral_congr_ae
  filter_upwards [hf.prod_right_ae] with w hw
  exact integral_prod _ hw

public lemma shift_integral (f : Angular v → Angles v → Triple v → LocalField v → E)
    (c : Triple v) {g : Variables v → E} (hg : Integrable g (localMeasures v))
    (he : ∀ a, g a = f a.1 a.2.1 (a.2.2.1 + c) a.2.2.2) :
    (∫ a, g a ∂localMeasures v) =
      ∫ z, ∫ w, ∫ y, ∫ d, f z w y d ∂unitAdditiveHaar v ∂tensorHaar v
        ∂angularHaar v ∂angles v := by
  let : IsProbabilityMeasure (angles v) := isProbabilityMeasure_iff.mpr (angle_univ v)
  let : IsProbabilityMeasure (angularHaar v) := isProbabilityMeasure_iff.mpr (angular_univ v)
  let : SigmaFinite (tensorHaar v) := by unfold tensorHaar; infer_instance
  let : SFinite (volume v) := by unfold volume; infer_instance
  let : (tensorHaar v).IsAddRightInvariant := by unfold tensorHaar; infer_instance
  unfold localMeasures at *
  rw [integral_prod _ hg]
  apply integral_congr_ae
  filter_upwards [hg.prod_right_ae] with z hz
  rw [split_domain hz]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun w => by
    simp only [he]
    exact integral_add_right_eq_self (fun y => ∫ d, f z w y d ∂unitAdditiveHaar v) c

end

/-!
## Integrability on the product measure

Smoothness and compact support at fixed orders give joint
integrability. Fubini then transfers the uniform L¹ estimates
through the three integrations.
-/

section

open IsUltrametricDist

variable (A : Weights) (x : Base)

public lemma norm_estimate :
    fiberNorm v (basic v A) x ≤ ∑ a ∈ pool x, a.val.expense v A := by
  let : IsProbabilityMeasure (angularHaar v) := isProbabilityMeasure_iff.mpr (angular_univ v)
  let : SigmaFinite (tensorHaar v) := by unfold tensorHaar; infer_instance
  have hi := (slice_integrable x (basic_support v A) (basic_smooth v A)).norm
  unfold volume at hi
  rw [fiberNorm,volume,integral_prod _ hi]
  let C := ∑ a ∈ pool x, a.val.expense v A
  have he : (∫ _ : Angles v, C ∂angularHaar v) = C := by simp
  refine le_trans ?_ he.le
  apply integral_mono_of_nonneg _ (integrable_const _)
  · filter_upwards [hi.prod_right_ae] with w hw
    rw [integral_prod _ hw]
    have hj (a : Atom) (_ha : a ∈ pool x) := a.val.row_bound_int v A
    apply (integral_mono_of_nonneg _ (integrable_finsetSum _ hj)
      (Filter.Eventually.of_forall (bound_last_norm v A x w))).trans
    · rw [integral_finsetSum _ hj]
      exact le_of_eq (Finset.sum_congr rfl fun a _ => a.val.row_bound_eq v A)
    · exact Filter.Eventually.of_forall fun _ => integral_nonneg fun _ => norm_nonneg _
  · exact Filter.Eventually.of_forall fun _ => integral_nonneg fun _ => norm_nonneg _

end

/-!
## Cancellation of the absolute volume factors

After integrating absolute values only a factor two and the square
root per column order need to be paid in addition to the spectral
bounds. This is uniform in the allocating table.
-/

section

open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.RankinSelberg
open Finset

variable {χ : Scale v} {P : Parameters} {α : Satake} {W : Functions v}

private lemma paid (r : Raw) (A : Weights) :
    r.point.density v * r.expense v A ≤ 2 * (rootQ v ^ size r.point.T * rootQ v ^ (-(size r.1.l : ℤ))) := by
  have he := congrArg norm (volume_cancel v r)
  simp only [norm_mul,norm_prod,norm_one] at he
  rw [Base.density,Raw.expense,Raw.amplitude,norm_mul,norm_prod,norm_mul,norm_pow,
    Complex.norm_of_nonneg (root_positive v).le]
  have hs : ‖r.modulator A‖ * rootQ v ^ r.shift ≤
      rootQ v ^ size r.point.T * rootQ v ^ (-(size r.1.l : ℤ)) := by
    rw [r.column_sum,pow_add,zpow_neg,zpow_natCast,
      mul_inv_cancel_right₀ (pow_ne_zero _ (root_positive v).ne')]
    exact mul_le_of_le_one_left (pow_nonneg (root_positive v).le _) (r.modulator_bound A)

  apply le_trans _ (mul_le_mul_of_nonneg_left hs (by norm_num))
  conv_rhs => rw [← mul_one (2 * _),← he]
  exact le_of_eq (by ring)

namespace Parameters

@[expose] public def budget (P : Parameters) (R : ℝ) (x : Base) (p : ℤ) : ℝ :=
  (‖P.X‖ * R ^ 3) ^ p *
    ∏ i, ((‖P.Y i‖ * R) ^ x.κ i * (‖P.Z (rootQ v) i‖ * rootQ v * R ^ 2) ^ x.T i)

public lemma budget_eq (P : Parameters) {R : ℝ} (hr : 0 < R) (x : Base) (p : ℤ) :
    P.budget v R x p =
      ‖P.X‖ ^ p * (∏ i, ‖P.Y i‖ ^ x.κ i * ‖P.Z (rootQ v) i‖ ^ x.T i) *
      (∏ i, R ^ (p + x.κ i + 2 * x.T i : ℤ)) * rootQ v ^ size x.T := by
  have he : (R ^ 3) ^ p = (R ^ p) ^ 3 := by
    rw [← zpow_ofNat R 3,← zpow_mul,zpow_mul',zpow_ofNat]
  simp only [budget,mul_zpow,he,mul_pow,prod_mul_distrib,prod_pow_eq_pow_sum,size,
    zpow_add₀ hr.ne',zpow_mul,zpow_ofNat,zpow_natCast,prod_const,card_univ]
  rw [show Fintype.card B = 3 from rfl]
  ring

end Parameters

public lemma expense_bound (hD : ∀ i j, P.D i j = (α i j : ℂ)⁻¹)
    (hw : unramified v χ α W) {ρ R : ℝ} (hρ : 0 ≤ ρ) (hr : ρ < R)
    (hb : ∀ i j, ‖P.D i j‖ ≤ ρ) :
    ∃ C ≥ 0, ∀ (r : Raw) (p : ℤ) (A : Weights), r.anchor → r.point.dominant p →
      ‖weight v P α W r.point p‖ * r.expense v A ≤
        C * (P.budget v R r.point p * rootQ v ^ (-(size r.1.l : ℤ))) := by
  obtain ⟨C,hC,hbnd⟩ := radial_bound v hD hw hρ hr hb
  refine ⟨C * 2,by positivity,?_⟩
  intro r p A ha hd
  have hR := hρ.trans_lt hr
  rw [weight,norm_mul,norm_zpow,norm_prod]
  simp only [norm_mul]
  rw [prod_mul_distrib,← mul_assoc,mul_assoc]
  have he : 0 ≤ r.expense v A := by
    unfold Raw.expense
    exact mul_nonneg (prod_nonneg (fun _ _ => norm_nonneg _)) (by positivity)
  have hf : 0 ≤ ∏ i, ‖P.Y i ^ r.point.κ i‖ * ‖P.Z (rootQ v) i ^ r.point.T i‖ :=
    prod_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hx := mul_nonneg (zpow_nonneg (norm_nonneg P.X) p) hf
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (hbnd r.point p (r.integral ha.1) hd) he) hx).trans
  rw [Parameters.budget_eq v P hR]
  have hp := prod_nonneg (s := univ) (fun (i : B) _ =>
    (zpow_pos hR (p + r.point.κ i + 2 * r.point.T i : ℤ)).le)
  have hu := mul_le_mul_of_nonneg_left (paid v r A)
    (mul_nonneg hx (mul_nonneg hC hp))
  simp only [norm_pow] at *
  convert hu using 1 <;> ring

end

end TruthMines.Results.TripleProductBasic
