module

public import TruthMines.Results.NeumannCount.OverlapBound
public import Mathlib.Probability.Independence.Basic

/-!
# From a Hilbert kernel estimate to finite matrices

Use independent samples. Distinct indices have the product law, while the
diagonal correction is only linear in the sample size. This avoids assumptions
on compact operators, existence of eigenfunctions, or boundary regularity.
-/

open MeasureTheory ProbabilityTheory Finset
@[expose] public noncomputable section
namespace TruthMines.Results.NeumannCount

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

private lemma pair_law {n : ℕ} {i j : Fin n} (hne : i ≠ j) :
    MeasurePreserving (fun p : Fin n → X => (p i,p j))
      (Measure.pi fun _ => μ) (μ.prod μ) := by
  let m : Fin n → Measure X := fun _ => μ
  have hi := measurePreserving_eval m i
  have hj := measurePreserving_eval m j
  have ha : iIndepFun (fun (i : Fin n) (p : Fin n → X) => p i) (Measure.pi m) :=
    iIndepFun_pi (μ := m) (X := fun _ => id) (fun _ => aemeasurable_id)
  refine ⟨by fun_prop, ?_⟩
  have h := (ha.indepFun hne).map_prod_eq_prod_map_map hi.measurable.aemeasurable
    hj.measurable.aemeasurable
  exact h.trans (congrArg₂ Measure.prod hi.map_eq hj.map_eq)

private lemma double_average {h : X × X → ℝ} (hh : Integrable h (μ.prod μ))
    (hd : Integrable (fun x => h (x,x)) μ) (h0 : 0 ≤ h) (n : ℕ) :
    let ν := Measure.pi (fun _ : Fin n => μ)
    let B := fun p : Fin n → X => ∑ i, ∑ j, h (p i,p j)
    Integrable B ν ∧
    (∫ p, B p ∂ν) ≤ n * ((n:ℝ) * (∫ a, h a ∂μ.prod μ) + ∫ x, h (x,x) ∂μ) := by
  intro ν B
  have hp (i j : Fin n) : Integrable (fun p : Fin n → X => h (p i,p j)) ν ∧
      (∫ p, h (p i,p j) ∂ν) ≤
        (∫ a, h a ∂μ.prod μ) + if j = i then ∫ x, h (x,x) ∂μ else 0 := by
    by_cases he : j = i
    · subst j
      have hm := measurePreserving_eval (fun _ : Fin n => μ) i
      refine ⟨hm.integrable_comp_of_integrable hd, ?_⟩
      rw [ite_eq_left rfl]
      exact (measure_integral hm hd).le.trans (le_add_of_nonneg_left (integral_nonneg h0))
    · rw [ite_eq_right he, add_zero]
      exact ⟨(pair_law (Ne.symm he)).integrable_comp_of_integrable hh,
        (measure_integral (pair_law (Ne.symm he)) hh).le⟩
  have hrow (i : Fin n) : Integrable (fun p : Fin n → X => ∑ j, h (p i,p j)) ν :=
    integrable_finsetSum _ fun j _ => (hp i j).1
  refine ⟨integrable_finsetSum _ fun i _ => hrow i, ?_⟩
  unfold B
  rw [integral_finsetSum _ (fun i _ => hrow i)]
  simp_rw [integral_finsetSum _ (fun j _ => (hp _ j).1)]
  refine le_trans (sum_le_sum fun i _ => sum_le_sum fun j _ => (hp i j).2) ?_
  simp [sum_add_distrib, mul_add]

/-- A strict averaged quadratic trace certificate has a finite witness. -/
theorem finite_sample {g : X → ℝ} {h : X × X → ℝ} (hg : Integrable g μ)
    (hh : Integrable h (μ.prod μ)) (hd : Integrable (fun x => h (x,x)) μ)
    (h0 : 0 ≤ h) {t k : ℝ} (ht : 0 < t)
    (hgap : k < 2*t*(∫ x, g x ∂μ) - t^2*(∫ a, h a ∂μ.prod μ)) :
    ∃ (n : ℕ) (p : Fin n → X) (s : ℝ), 0 < s ∧
      k < 2*s*(∑ i, g (p i)) - s^2*(∑ i, ∑ j, h (p i,p j)) := by
  let G := ∫ x, g x ∂μ
  let H := ∫ a, h a ∂μ.prod μ
  let D := ∫ x, h (x,x) ∂μ
  let δ := 2*t*G-t^2*H-k
  have hδ : 0 < δ := sub_pos.mpr hgap
  have hD : 0 ≤ D := integral_nonneg (fun _ => h0 _)
  obtain ⟨n, hn⟩ := exists_nat_gt (t^2*D/δ)
  have hn0 : (0:ℝ) < n := lt_of_le_of_lt (by positivity) hn
  have he := (div_lt_iff₀ hδ).mp hn
  let ν := Measure.pi (fun _ : Fin n => μ)
  let A (p : Fin n → X) := ∑ i, g (p i)
  let B (p : Fin n → X) := ∑ i, ∑ j, h (p i,p j)
  have hi (i : Fin n) : Integrable (fun p : Fin n → X => g (p i)) ν :=
    (measurePreserving_eval (fun _ : Fin n => μ) i).integrable_comp_of_integrable hg
  have hA : Integrable A ν := integrable_finsetSum _ fun i _ => hi i
  have hAi : (∫ p, A p ∂ν) = n*G := by
    unfold A
    rw [integral_finsetSum _ (fun i _ => hi i)]
    have hi' (i : Fin n) : (∫ p, g (p i) ∂ν) = G :=
      measure_integral (measurePreserving_eval (fun _ : Fin n => μ) i) hg
    simp [hi']
  obtain ⟨hB, hBi⟩ := double_average hh hd h0 n
  let s := t/(n:ℝ)
  have hs : 0 < s := div_pos ht hn0
  have htarget : k < 2*s*(n*G) - s^2*((n:ℝ)*(n*H+D)) := by
    unfold s
    field_simp
    unfold δ at he
    linarith
  by_contra! hfail
  have hf : (∫ p, 2*s*A p - s^2*B p ∂ν) ≤ ∫ _ : Fin n → X, k ∂ν :=
    integral_mono ((hA.const_mul _).sub (hB.const_mul _)) (integrable_const _) fun p =>
      hfail n p s hs
  rw [integral_sub (hA.const_mul _) (hB.const_mul _), integral_const_mul, integral_const_mul,
    hAi, integral_const, probReal_univ, one_smul] at hf
  exact htarget.not_ge ((sub_le_sub_left (mul_le_mul_of_nonneg_left hBi (sq_nonneg s)) _).trans hf)

end TruthMines.Results.NeumannCount
