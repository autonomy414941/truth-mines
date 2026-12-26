module

public import TruthMines.Results.NegativeSimplex.Correlation

/-!
# The cost of displacing a Gaussian pair
-/

@[expose] public section

open ProbabilityTheory MeasureTheory Filter Set Real Topology
open scoped RealInnerProductSpace ENNReal

noncomputable section

namespace TruthMines.Results.NegativeSimplex

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

local notation "γ" => stdGaussian E

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : Ω → E} {t : ℝ}

variable (ht : t^2 < 1) (hX : MeasurePreserving X P (stdGaussian E))
include ht hX

local notation "Q" => link P X t

private theorem shifted_cross (ht0 : 0 ≤ t) {d : Ω → ℝ} (hd : MemLp d 2 P)
    (md : Measurable d) {m : ℝ} (hm : (∫ y, d y ∂P) = m) :
    (∫ z, d z.1 * d z.2 ∂Q) ≤ m^2 + t * (∫ y, (d y-m)^2 ∂P) := by
  have := link_prob ht hX
  have hi := hd.integrable (by norm_num)
  have hc : MemLp (fun y => d y - m) 2 P := hd.sub (memLp_const _)
  have hz : (∫ y, d y - m ∂P) = 0 := by
    rw [integral_sub hi (integrable_const _), hm]
    simp
  have hh := link_maximal ht ht0 hX hc hz
  have he (z : Ω × Ω) : (d z.1-m) * (d z.2-m) =
      d z.1 * d z.2 - m * (d z.1 + d z.2) + m^2 := by ring
  have h1 : Integrable (fun z => d z.1) Q :=
    (link_fst ht hX).integrable_comp_of_integrable hi
  have h2 : Integrable (fun z => d z.2) Q :=
    (link_snd ht hX).integrable_comp_of_integrable hi
  simp_rw [he] at hh
  rw [integral_add ((link_mul ht hX hd hd).sub' ((h1.fun_add h2).const_mul _)) (integrable_const _),
    integral_sub (link_mul ht hX hd hd) ((h1.fun_add h2).const_mul _), integral_const_mul,
    integral_add h1 h2, expect_map (link_fst ht hX) md, expect_map (link_snd ht hX) md,
    hm, integral_const, probReal_univ, one_smul] at hh
  linarith

omit ht hX in
private theorem shifted_square {d : Ω → ℝ} (hd : MemLp d 2 P) {m : ℝ}
    (hm : (∫ y, d y ∂P) = m) :
    (∫ y, d y ^ 2 ∂P) = m^2 + (∫ y, (d y-m)^2 ∂P) := by
  have hi := (hd.integrable (by norm_num)).const_mul (2*m)
  simp_rw [show ∀ x : ℝ, (x-m)^2 = x^2 - 2*m*x + m^2 from fun x => by ring]
  rw [integral_add (hd.integrable_sq.sub' hi) (integrable_const _),
    integral_sub hd.integrable_sq hi, integral_const_mul, hm]
  simp
  ring

private theorem component (ht0 : 0 ≤ t) (a : E) {d : Ω → ℝ} (hd : MemLp d 2 P)
    (md : Measurable d) {m : ℝ} (hm : (∫ y, d y ∂P) = m) :
    let u := fun x => ⟪a,X x⟫
    let B := fun z : Ω × Ω =>
      2*t*(d z.1 * u z.2 + u z.1 * d z.2 + d z.1 * d z.2) +
      t^2*((2*(d z.1 * u z.1) + d z.1^2) + (2*(d z.2 * u z.2) + d z.2^2))
    Integrable B Q ∧
      (∫ z, B z ∂Q) ≤ 2*t*(1+t)*m^2 + 4*t^2*(∫ y, (d y-m)^2 ∂P) := by
  intro u B
  have hu : MemLp u 2 P := (projection_lp a (by norm_num)).comp_measurePreserving hX
  have h1 := link_mul ht hX hd hu
  have h2 := link_mul ht hX hu hd
  have h3 := link_mul ht hX hd hd
  let g (x : Ω) := 2*(d x*u x) + d x^2
  have hi : Integrable g P := ((show Integrable (fun y => d y * u y) P from hd.integrable_mul hu).const_mul 2).fun_add hd.integrable_sq
  have mu : Measurable u := (show Measurable (fun x => ⟪a,x⟫) by fun_prop).comp hX.measurable
  have mg : Measurable g := (measurable_const.mul (md.mul mu)).add (md.pow_const _)
  have h4 : Integrable (fun z => g z.1) Q := (link_fst ht hX).integrable_comp_of_integrable (g := g) hi
  have h5 : Integrable (fun z => g z.2) Q := (link_snd ht hX).integrable_comp_of_integrable (g := g) hi
  have ha := ((h1.fun_add h2).fun_add h3).const_mul (2*t)
  have hb := (h4.fun_add h5).const_mul (t^2)
  refine ⟨ha.fun_add hb, ?_⟩
  have hl : (∫ z, d z.1 * u z.2 ∂Q) = -t * ∫ z, d z * u z ∂P :=
    link_linear ht hX hd a
  change (∫ z, 2*t*(d z.1 * u z.2 + u z.1 * d z.2 + d z.1 * d z.2) +
    t^2*(g z.1 + g z.2) ∂Q) ≤ _
  rw [integral_add ha hb, integral_const_mul, integral_const_mul,
    integral_add (h1.fun_add h2) h3, integral_add h1 h2, integral_add h4 h5, link_symm ht hX hu hd,
    hl, expect_map (link_fst ht hX) mg, expect_map (link_snd ht hX) mg]
  have hg : (∫ y, g y ∂P) = 2 * (∫ y, d y*u y ∂P) + (m^2 + ∫ y, (d y-m)^2 ∂P) := by
    unfold g
    rw [integral_add ((show Integrable (fun y => d y * u y) P from hd.integrable_mul hu).const_mul 2) hd.integrable_sq, integral_const_mul,
      shifted_square hd hm]
  rw [hg]
  linarith [mul_le_mul_of_nonneg_left (shifted_cross ht hX ht0 hd md hm) ht0]

private def inc (t : ℝ) (x y v w : ℝ) :=
  2*t*(v*y + x*w + v*w) + t^2*((2*(v*x) + v^2) + (2*(w*y) + w^2))

open Finset

omit ht hX [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem delta_eq {κ : Type*} [Fintype κ] (b : OrthonormalBasis κ ℝ E)
    (x y v w : E) (t : ℝ) :
    energy t (x+v) (y+w) - energy t x y =
      -(∑ i, inc t ⟪b i,x⟫ ⟪b i,y⟫ ⟪b i,v⟫ ⟪b i,w⟫) / (2*(1-t^2)) := by
  have he (r s : E) : (∑ i, ⟪b i,r⟫ * ⟪b i,s⟫) = ⟪r,s⟫ := by
    conv_lhs => arg 2; ext i; rw [real_inner_comm r (b i)]
    exact b.sum_inner_mul_inner _ _
  simp only [energy, inc, sum_add_distrib, ← mul_sum, he, b.sum_sq_inner_right,
    inner_add_left, inner_add_right, norm_add_sq_real]
  rw [real_inner_comm v x, real_inner_comm w y, ← sub_div]
  congr 1
  ring

/-- The expected log-density loss sees the squared norm of the mean at order t.
The cost of the centered displacement is charged only at order t². -/
theorem drift_bound (ht0 : 0 ≤ t) {D : Ω → E} (hD : MemLp D 2 P)
    (mD : Measurable D) {m : E} (hm : ∀ a : E, (∫ y, ⟪a,D y⟫ ∂P) = ⟪a,m⟫) :
    let H := fun z : Ω × Ω =>
      energy t (X z.1 + D z.1) (X z.2 + D z.2) - energy t (X z.1) (X z.2)
    Integrable H Q ∧
      -(t/(1-t)) * ‖m‖^2 - 2*t^2/(1-t^2) * (∫ y, ‖D y-m‖^2 ∂P) ≤ (∫ z, H z ∂Q) := by
  intro H
  let b := stdOrthonormalBasis ℝ E
  let B i (z : Ω × Ω) := inc t ⟪b i,X z.1⟫ ⟪b i,X z.2⟫ ⟪b i,D z.1⟫ ⟪b i,D z.2⟫
  let C i y := (⟪b i,D y⟫ - ⟪b i,m⟫)^2
  have hB (i) : Integrable (B i) Q ∧ (∫ z, B i z ∂Q) ≤
      2*t*(1+t)*⟪b i,m⟫^2 + 4*t^2*(∫ y, C i y ∂P) :=
    component ht hX ht0 (b i) (hD.const_inner (b i)) (by fun_prop) (hm _)
  have hc (i) : Integrable (C i) P :=
    (show MemLp (fun y => ⟪b i,D y⟫ - ⟪b i,m⟫) 2 P from
      (hD.const_inner (b i)).sub (memLp_const _)).integrable_sq
  have hh := sum_le_sum (s := univ) (fun i _ => (hB i).2)
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, b.sum_sq_inner_right,
    ← integral_finsetSum _ (fun i _ => hc i)] at hh
  have he (y : Ω) : ∑ i, C i y = ‖D y-m‖^2 := by
    simp only [C, ← inner_sub_right, b.sum_sq_inner_right]
  simp_rw [he] at hh
  have hu : H = fun z => -(∑ i, B i z) / (2*(1-t^2)) := funext fun _ => delta_eq b ..
  rw [hu]
  refine ⟨(integrable_finsetSum _ (fun i _ => (hB i).1)).neg.div_const _, ?_⟩
  rw [integral_div, integral_neg, integral_finsetSum _ (fun i _ => (hB i).1)]
  refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right (neg_le_neg hh)
    (by have := sub_pos.mpr ht; positivity))
  have h₁ : 0 < 1-t := by nlinarith
  have h₂ : 0 < 1-t^2 := sub_pos.mpr ht
  field_simp
  ring
