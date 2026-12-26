module

public import TruthMines.Results.SparseGap.Moments
public import Mathlib.Analysis.Polynomial.MahlerMeasure

/-!
# Comparing regularized logarithms via moments

Approximate log(r² + |f|²) uniformly by a polynomial in |f|².
The elementary geometric estimate leaves an error A² / (N r⁴), where
A bounds r² + |f|² and N is the degree of the approximation.
-/

@[expose] public noncomputable section

namespace TruthMines.Results.SparseGap

open Finset Real MeasureTheory Polynomial

def avg (f : ℝ → ℝ) : ℝ := (2*π)⁻¹ * ∫ t in (0 : ℝ)..(2*π), f t

def smooth (r : ℝ) (f : ℝ → ℂ) (t : ℝ) := log (r^2 + ‖f t‖^2)

lemma smooth_cont {r : ℝ} (hr : 0 < r) {f : ℝ → ℂ} (hf : Continuous f) :
    Continuous (smooth r f) := by
  unfold smooth
  apply Continuous.log (by fun_prop)
  intro x
  positivity

lemma avg_mono {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) (h : ∀ t, f t ≤ g t) :
    avg f ≤ avg g :=
  mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on (by positivity)
    (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _) (fun t _ ↦ h t)) (by positivity)

lemma avg_add {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    avg (fun t ↦ f t + g t) = avg f + avg g := by
  rw [avg,intervalIntegral.integral_add (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _),
    mul_add,avg,avg]

lemma avg_mul (u : ℝ) (f : ℝ → ℝ) : avg (fun t ↦ u * f t) = u * avg f := by
  rw [avg,intervalIntegral.integral_const_mul,avg,mul_left_comm]

lemma avg_const (u : ℝ) : avg (fun _ ↦ u) = u := by
  rw [avg,intervalIntegral.integral_const,sub_zero,smul_eq_mul,inv_mul_cancel_left₀ (by positivity)]

private lemma avg_close {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    {ε : ℝ} (h : ∀ t, |f t - g t| ≤ ε) : |avg f - avg g| ≤ ε := by
  have ha : avg f ≤ avg (fun t ↦ g t + ε) := avg_mono (g := fun t ↦ g t + ε) hf (hg.add (continuous_const (y := ε)))
    (fun t ↦ by linarith [(abs_le.mp (h t)).2])
  have hb : avg g ≤ avg (fun t ↦ f t + ε) := avg_mono (g := fun t ↦ f t + ε) hg (hf.add (continuous_const (y := ε)))
    (fun t ↦ by linarith [(abs_le.mp (h t)).1])
  rw [avg_add hg continuous_const,avg_const] at ha
  rw [avg_add hf continuous_const,avg_const] at hb
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private def taylor (N : ℕ) (r A : ℝ) : ℝ[X] :=
  C (log A) - ∑ i ∈ range N, C ((i+1 : ℝ)⁻¹) *
    (1 - C (A⁻¹) * (C (r^2) + X)) ^ (i+1)

private lemma taylor_degree (N : ℕ) (r A : ℝ) : (taylor N r A).natDegree ≤ N := by
  unfold taylor
  apply (natDegree_sub_le _ _).trans
  refine max_le (by simp) (natDegree_sum_le_of_forall_le _ _ fun i hi ↦ ?_)
  apply (natDegree_C_mul_le _ _).trans
  apply natDegree_pow_le.trans
  have h : (1 - C (A⁻¹) * (C (r^2) + X)).natDegree ≤ 1 := by
    refine (natDegree_sub_le _ _).trans (max_le (by simp) ?_)
    exact (natDegree_C_mul_le _ _).trans ((natDegree_add_le _ _).trans (by simp))
  simpa using (Nat.mul_le_mul (show i + 1 ≤ N from mem_range.mp hi) h)

private lemma tail {N : ℕ} (hN : 0 < N) {x : ℝ} (hx : 0 ≤ x) (hx' : x < 1) :
    x ^ (N+1) / (1-x) ≤ 1 / (N * (1-x)^2) := by
  have hsum : (N : ℝ)*x^(N+1) ≤ ∑ j ∈ range N, x^j := by
    simpa using sum_le_sum (s := range N) fun j hj ↦
      pow_le_pow_of_le_one hx hx'.le (Nat.le_succ_of_le (mem_range.mp hj).le)
  have he := mul_le_mul_of_nonneg_right hsum (sub_nonneg.mpr hx'.le)
  rw [geom_sum_mul_neg] at he
  have hd : 0 < 1-x := by linarith
  field_simp
  nlinarith only [he, pow_nonneg hx N]

private lemma taylor_close {N : ℕ} (hN : 0 < N) {r A u : ℝ} (hr : 0 < r) (hu : 0 ≤ u)
    (hb : r^2 + u ≤ A) :
    |log (r^2 + u) - (taylor N r A).eval u| ≤ A^2 / (N * r^4) := by
  have hv : 0 < r^2 + u := by positivity
  have hA := hv.trans_le hb
  let x := 1 - A⁻¹ * (r^2 + u)
  have he : 1 - x = (r^2 + u) / A := by unfold x; rw [sub_sub_cancel,div_eq_inv_mul]
  have hx : 0 ≤ x := by linarith [(div_le_one hA).mpr hb]
  have hx' : x < 1 := by linarith [div_pos hv hA]
  have ha := abs_log_sub_add_sum_range_le (x := x) (by rwa [abs_of_nonneg hx]) N
  rw [abs_of_nonneg hx] at ha
  have hd := ha.trans (tail hN hx hx')
  rw [he, log_div hv.ne' hA.ne'] at hd
  have hf : (taylor N r A).eval u =
      log A - ∑ i ∈ range N, x ^ (i+1) / ((i : ℝ)+1) := by
    simp only [taylor,eval_sub,eval_C,eval_finsetSum,eval_mul,eval_pow,eval_one,eval_add,
      eval_X,x,div_eq_inv_mul]
  rw [hf,show log (r^2+u) - (log A - ∑ i ∈ range N, x^(i+1)/((i:ℝ)+1)) =
    (∑ i ∈ range N, x^(i+1)/((i:ℝ)+1)) + (log (r^2+u)-log A) by ring]
  refine hd.trans ?_
  have hrr := pow_le_pow_left₀ (sq_nonneg r) (le_add_of_nonneg_right (a := r^2) hu) 2
  field_simp
  nlinarith


variable {ι : Type*} [Fintype ι] {a b : ι → ℕ} {c : ι → ℂ} {N : ℕ}

private lemma integral_poly (a : ι → ℕ) (c : ι → ℂ) (p : ℝ[X]) :
    avg (fun t ↦ p.eval (‖wave univ a c t‖^2)) =
      (2*π)⁻¹ * ∑ n ∈ p.support, p.coeff n *
        ∫ t in (0 : ℝ)..(2*π), (‖wave univ a c t‖^2)^n := by
  simp only [avg, eval_eq_sum, sum_def]
  rw [intervalIntegral.integral_finsetSum]
  · simp only [intervalIntegral.integral_const_mul]
  · intro i _
    exact Continuous.intervalIntegrable (by fun_prop) _ _

private lemma poly_match (h : Matches N a b) (c : ι → ℂ)
    {p : ℝ[X]} (hp : p.natDegree ≤ N) :
    avg (fun t ↦ p.eval (‖wave univ a c t‖^2)) =
    avg (fun t ↦ p.eval (‖wave univ b c t‖^2)) := by
  rw [integral_poly,integral_poly]
  congr 1
  refine sum_congr rfl fun n hn ↦ ?_
  rw [even_moment h c ((le_natDegree_of_ne_zero (mem_support_iff.mp hn)).trans hp)]

private lemma taylor_mean (a : ι → ℕ) {r A : ℝ} (hr : 0 < r)
    (hb : ∀ t, r^2 + ‖wave univ a c t‖^2 ≤ A) (hN : 0 < N) :
    |avg (smooth r (wave univ a c)) -
      avg (fun t ↦ (taylor N r A).eval (‖wave univ a c t‖^2))| ≤ A^2 / (N * r^4) :=
  avg_close (smooth_cont hr (wave_cont _ _ _))
    ((taylor N r A).continuous.comp ((wave_cont _ _ _).norm.pow 2)) fun t ↦
      taylor_close hN hr (sq_nonneg _) (hb t)

theorem smooth_match (h : Matches N a b) (hc : ∀ i, ‖c i‖ ≤ 1) {r A : ℝ}
    (hr : 0 < r) (hA : r^2 + (Fintype.card ι : ℝ)^2 ≤ A) (hN : 0 < N) :
    |avg (smooth r (wave univ a c)) - avg (smooth r (wave univ b c))| ≤
      2 * (A^2 / (N * r^4)) := by
  have hb (w : ι → ℕ) (t : ℝ) : r^2 + ‖wave univ w c t‖^2 ≤ A := by
    refine le_trans (add_le_add le_rfl (pow_le_pow_left₀ (norm_nonneg _)
      (norm_wave_le univ w hc t) 2)) ?_
    simpa using hA
  have hu := taylor_mean a hr (hb a) hN
  have hv := taylor_mean b hr (hb b) hN
  rw [poly_match h c (taylor_degree N r A)] at hu
  rw [abs_le] at hu hv ⊢
  constructor <;> linarith


end TruthMines.Results.SparseGap
