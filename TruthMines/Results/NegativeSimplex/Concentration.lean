module

public import TruthMines.Results.NegativeSimplex.Envelope
public import TruthMines.Results.NegativeSimplex.GlobalLower

/-!
# Exponential concentration at the extreme-value scale
-/

@[expose] public section

open ProbabilityTheory MeasureTheory Filter Set Real Topology
open scoped RealInnerProductSpace ENNReal

noncomputable section

namespace TruthMines.Results.NegativeSimplex

open Quantization
variable {ι : Type*} [Fintype ι] [Nonempty ι]
local notation "q" => (Fintype.card ι : ℝ)
local notation "μ" => maxLaw ι

theorem dens_mass : (∫ x, dens ι x) = 1 := by
  simpa [dens] using (maxLaw_density (ι := ι) (fun _ => 1)).symm

theorem dens_int : Integrable (dens ι) := by
  by_contra hn
  exact one_ne_zero (dens_mass.symm.trans (integral_undef hn))

private theorem dens_tail :
    let f := fun x => dens ι x * (3+2*q*(1-Phi x))
    Integrable f ∧ (∫ x, f x) ≤ 5 := by
  intro f
  have hq : 0 < q := by positivity
  have he : f = fun x => (3+2*q)*dens ι x - (2*q*q/(q+1))*dens (Option ι) x := by
    funext x
    have hh : others (Option ι) x = others ι x * Phi x := by
      unfold others
      rw [Fintype.card_option, Nat.add_sub_cancel, ← pow_succ, Nat.sub_add_cancel
        Fintype.card_pos]
    unfold f dens
    rw [hh, Fintype.card_option, Nat.cast_add, Nat.cast_one]
    field_simp
    ring
  rw [he]
  have hi := (dens_int (ι := ι)).const_mul (3+2*q)
  have hj := (dens_int (ι := Option ι)).const_mul (2*q*q/(q+1))
  refine ⟨hi.sub hj, ?_⟩
  rw [integral_sub hi hj, integral_const_mul, integral_const_mul, dens_mass, dens_mass]
  field_simp
  linarith

theorem size_moment {a : ℝ} (h : Scale a q) (hq : 3 ≤ q) :
    let f := fun x => exp (size a x/6)
    Integrable f μ ∧ (∫ x, f x ∂μ) ≤ 14 := by
  intro f
  let g x := dens ι x * f x
  have ha := h.pos
  have hi := dens_tail (ι := ι)
  have hj := (bell_int.comp_div (by norm_num : (2:ℝ) ≠ 0)).const_mul (9/4)
  have hk := ((laplace_mass (half_pos ha)).1.comp_sub_right a).const_mul a
  have h₀ (x) : 0 ≤ g x := mul_nonneg (dens_nonneg _) (exp_pos _).le
  have hg : Integrable g := by
    refine Integrable.mono' ((hi.1.fun_add hj).fun_add hk) (by unfold g f dens others size; fun_prop)
      (ae_of_all _ fun x => ?_)
    rw [norm_eq_abs, abs_of_nonneg (h₀ _)]
    exact envelope_dens h hq x
  have he : (∫ x, f x ∂μ) = ∫ x, g x := maxLaw_density _
  have hp : 0 < ∫ x, g x := by
    refine integral_pos_of_integrable_nonneg_nonzero (x := 0)
      (by unfold g f dens others size; fun_prop) hg h₀ ?_
    have := bell_pos 0
    have := Phi_pos 0
    unfold g dens f others
    positivity
  refine ⟨?_, ?_⟩
  · by_contra hn
    exact hp.ne' (he.symm.trans (integral_undef hn))
  rw [he]
  refine (integral_mono hg ((hi.1.fun_add hj).fun_add hk) (envelope_dens h hq)).trans ?_
  rw [integral_add (hi.1.fun_add hj) hk, integral_add hi.1 hj, integral_const_mul (9/4),
    Measure.integral_comp_div, bell_mass, smul_eq_mul, abs_of_pos (by norm_num : (0:ℝ) < 2),
    integral_const_mul a, integral_sub_right_eq_self (fun x => exp (-(a/2)*|x|)) a,
    (laplace_mass (half_pos ha)).2, show a*(2/(a/2)) = 4 by field_simp; ring]
  linarith [hi.2]

theorem scale_gap {a : ℝ} (h : Scale a q) (hq : 3 ≤ q) : a^2 - price ι ^ 2 ≤ 36 := by
  let f (x : ℝ) := a*(a-x)/6
  have ha := h.pos
  have hi : Integrable (fun x : ℝ => x) μ := maxLaw_lp.integrable (by norm_num)
  have he : Integrable f μ :=
    (((integrable_const a).sub' hi).const_mul a).div_const 6
  have hh (x : ℝ) : exp (f x) ≤ exp (size a x/6) := by
    unfold f
    rw [exp_le_exp, size]
    linarith [sq_nonneg (x-a), mul_le_mul_of_nonneg_left (neg_le_abs (x-a)) ha.le]
  have hw := size_moment h hq
  have hk : Integrable (fun x => exp (f x)) μ := Integrable.mono' hw.1
    (by unfold f; fun_prop) (ae_of_all _ fun x => by
      rw [norm_eq_abs, abs_of_pos (exp_pos _)]; exact hh x)
  have hl := (exp_average he hk).trans ((integral_mono hk hw.1 hh).trans hw.2)
  have hu : 14 ≤ exp 3 := by
    rw [show (3:ℝ) = (12:ℕ)*(1/4 : ℝ) by norm_num, exp_nat_mul]
    exact le_trans (by norm_num : (14:ℝ) ≤ (1/4+1 : ℝ)^12)
      (pow_le_pow_left₀ (by norm_num) (add_one_le_exp _) _)
  have hn := exp_le_exp.mp (hl.trans hu)
  unfold f at hn
  rw [integral_div, integral_const_mul, integral_sub (integrable_const a) hi, integral_const,
    probReal_univ, one_smul, maxLaw_mean] at hn
  linarith [sq_nonneg (a-price ι)]

variable [Nontrivial ι]

theorem radius_relation :
    0 ≤ radiusSq ι ∧ radiusSq ι - price ι^2 = radiusSq ι/q := by
  have h := shape_pos (ι := ι)
  refine ⟨div_nonneg (sq_nonneg _) h.le, ?_⟩
  have he : radiusSq ι * (1-q⁻¹) = price ι^2 := div_mul_cancel₀ _ h.ne'
  rw [div_eq_mul_inv]
  linarith

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

theorem Partition.uniform_lower {A : ι → E → ℝ} (h : Partition A)
    (hq : 3 ≤ q) {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1/107) :
    exp (-rate t * radiusSq ι - 9000*t^2) ≤ q * agreement (-t) A := by
  obtain ⟨a,ha⟩ := scale_exists hq
  refine le_trans (exp_le_exp.mpr ?_) (h.exp_lower ha ht hu)
  have hr := radius_relation (ι := ι)
  have hle : a^2 - radiusSq ι ≤ 36 := by
    linarith [scale_gap ha hq, div_nonneg hr.1 (by positivity : 0 ≤ q)]
  have he := mul_le_mul_of_nonneg_left hle (fee_nonneg (show t^2 < 1 by nlinarith))
  linarith [fee_le ht (by linarith), sq_nonneg t]
