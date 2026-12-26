module

public import TruthMines.Results.NegativeSimplex.Condition
public import TruthMines.Results.NegativeSimplex.Displacement

/-!
# A transport lower bound for negative Gaussian noise stability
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

private theorem tangent {Y : Ω → E}
    (hi : Integrable (fun z : Ω × Ω => kernel t (Y z.1) (Y z.2)) (P.prod P))
    {H : Ω × Ω → ℝ} (hH : Integrable H Q)
    (he : ∀ z, H z = energy t (Y z.1) (Y z.2) - energy t (X z.1) (X z.2))
    {b : ℝ} (hb : b ≤ ∫ z, H z ∂Q) :
    exp b ≤ ∫ z : Ω × Ω, kernel t (Y z.1) (Y z.2) ∂P.prod P := by
  have := link_prob ht hX
  let L (z : Ω × Ω) := exp b * (H z + (1-b))
  have hl : Integrable L Q := (hH.add (integrable_const _)).const_mul _
  have h₁ : exp b ≤ ∫ z, L z ∂Q := by
    unfold L
    rw [integral_const_mul, integral_add hH (integrable_const _),
      integral_const, probReal_univ, one_smul]
    exact le_mul_of_one_le_right (exp_pos _).le (by linarith)
  rw [link_integral ht hX] at h₁
  refine h₁.trans (integral_mono (link_integrable ht hX hl) hi (fun z => ?_))
  have h₂ : L z ≤ exp (H z) := by
    calc
      _ ≤ exp b * exp (H z - b) := mul_le_mul_of_nonneg_left
        (by linarith [add_one_le_exp (H z-b)]) (exp_pos _).le
      _ = _ := by rw [← exp_add]; congr 1; ring
  refine (mul_le_mul_of_nonneg_left h₂ (kernel_pos ht (X z.1) (X z.2)).le).trans (le_of_eq ?_)
  rw [he, kernel, kernel, mul_assoc, ← exp_add, add_sub_cancel]

/-- Every coupling gives a lower bound. Center before measuring its cost. -/
theorem transportation (ht0 : 0 ≤ t) {f : E → ℝ} (hf : Cell f) {Y : Ω → E}
    (hY : MeasurePreserving Y P (law f)) :
    mass f ^ 2 * exp (-(t/(1-t)) * ‖center f‖^2 -
      2*t^2/(1-t^2) * (∫ y, ‖Y y-X y-center f‖^2 ∂P)) ≤ cross (-t) f f := by
  let D (x : Ω) := Y x - X x
  have hx : MemLp X 2 P := (IsGaussian.memLp_two_id (μ := γ)).comp_measurePreserving hX
  have hy : MemLp Y 2 P := hf.law_lp.comp_measurePreserving hY
  have hd : MemLp D 2 P := hy.sub hx
  have md : Measurable D := hY.measurable.sub hX.measurable
  have hm (a : E) : (∫ y, ⟪a,D y⟫ ∂P) = ⟪a,center f⟫ := by
    have mg : Measurable (fun x => ⟪a,x⟫) := by fun_prop
    simp_rw [D, inner_sub_right]
    rw [integral_sub ((hy.const_inner a).integrable (by norm_num))
      ((hx.const_inner a).integrable (by norm_num)), expect_map hY mg, expect_map hX mg,
      projection_mean, hf.law_center, sub_zero]
  have h := drift_bound ht hX ht0 hd md hm
  let k := fun z : E × E => kernel t z.1 z.2
  have mk : Measurable k := by unfold k kernel energy; fun_prop
  have hi : Integrable (fun z : Ω × Ω => kernel t (Y z.1) (Y z.2)) (P.prod P) :=
    (hY.prod hY).integrable_comp_of_integrable (g := k) (hf.law_pair ht).1
  have hh := tangent ht hX hi h.1 (fun z => by simp [D]) h.2
  have he : (∫ z : Ω × Ω, kernel t (Y z.1) (Y z.2) ∂P.prod P) =
      cross (-t) f f / mass f^2 :=
    (expect_map (hY.prod hY) mk).trans (hf.law_pair ht).2
  have hp : 0 < mass f := by
    by_contra! hz
    have hmz := hz.antisymm hf.mass_nonneg
    have hw := (hY.measure_preimage (s := univ) MeasurableSet.univ.nullMeasurableSet).symm
    simp [law, weight, hmz] at hw
  rw [he, le_div_iff₀ (by positivity), mul_comm] at hh
  exact hh
