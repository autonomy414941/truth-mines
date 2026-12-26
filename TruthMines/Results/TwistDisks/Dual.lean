module

public import TruthMines.Results.TwistDisks.Levels
public import TruthMines.Results.HybridDensity.Reflection
public import TruthMines.Results.HybridDensity.Growth

@[expose] public noncomputable section

namespace TruthMines.Results.TwistDisks

open HybridDensity Complex Finset MeasureTheory
open scoped Classical

/-! # Finite Fourier transforms on the reflected side -/

open scoped ComplexConjugate

variable {F : Family 3} {ε : ℝ}

/-- One Fourier transform for each conductor and parity. -/
def block (q : ℕ) (b : Bool) :=
  (level q).filter (fun x => decide x.χ.Even = b)

def spectral (F : Family 3) : Prop :=
  ∀ x y : Twist, x.q = y.q → (x.χ.Even ↔ y.χ.Even) →
    F.conductor x = F.conductor y ∧ F.shift x = F.shift y

def dual (F : Family 3) (m : ℕ) (w : ℂ) (x : Twist) :=
  F.root x * x.χ m * conj (F.L x w)

private theorem dual_series (hf : F.Admissible) (ha : ∀ x, x ∈ F.twists)
    (S : Finset Twist) (m : ℕ) {w : ℂ} (hw : 1 < w.re) :
    HasSum (fun n => (∑ x ∈ S, F.root x * x.χ m * conj (x.χ n)) *
      conj (LSeries.term (fun k => F.a k) w n)) (∑ x ∈ S, dual F m w x) := by
  let f (x : Twist) (n : ℕ) :=
    F.root x * x.χ m * conj (LSeries.term (fun k => F.a k * x.χ k) w n)
  have hs : HasSum (fun n => ∑ x ∈ S, f x n) (∑ x ∈ S, dual F m w x) :=
    hasSum_sum (f := f) fun x _ => ((hf.series x (ha x) w hw).map
      conj (Complex.continuous_conj)).mul_left _
  refine hs.congr_fun fun n => ?_
  rw [sum_mul]
  refine sum_congr rfl fun x _ => ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp [f]
  simp only [f,LSeries.term_of_ne_zero hn,map_div₀,map_mul]
  ring

theorem dual_bound (hf : F.Admissible) (ha : ∀ x, x ∈ F.twists)
    (h : RootCancellation F.root) (hε : 0 < ε) :
    ∃ D : ℝ, 0 < D ∧ ∀ q : ℕ, 0 < q → ∀ b m, ∀ w : ℂ, w.re = 1+ε →
      ‖∑ x ∈ block q b, dual F m w x‖ ≤ D * (q:ℝ)^(1/2+ε) := by
  obtain ⟨C,hC,hc⟩ := h ε hε
  let g (n : ℕ) := (‖F.a n‖^2+1)/(n:ℝ)^(1+ε)
  have hg : Summable g := by
    simpa only [g,add_div] using (hf.second ε hε).add
      (Real.summable_one_div_nat_rpow.mpr (by linarith : 1 < 1+ε))
  have h₀ : 0 ≤ ∑' n, g n := tsum_nonneg fun n => by unfold g; positivity
  refine ⟨C*((∑' n, g n)+1),by positivity,fun q hq b m w hw => ?_⟩
  have he := dual_series hf ha (block q b) m (by linarith : 1 < w.re)
  refine le_trans (he.norm_le_of_bounded (hg.hasSum.mul_left
    (C*(q:ℝ)^(1/2+ε))) ?_) ?_
  · intro n
    rw [norm_mul,norm_conj]
    refine mul_le_mul (hc q hq b m n) ?_ (norm_nonneg _) (by positivity)
    rw [LSeries.norm_term_eq]
    by_cases hn : n = 0
    · rw [ite_eq_left hn]
      unfold g
      positivity
    rw [ite_eq_right hn]
    exact div_le_div_of_nonneg_right (by nlinarith [sq_nonneg (‖F.a n‖-1)]
      : ‖F.a n‖ ≤ ‖F.a n‖^2+1) (by positivity) |>.trans (le_of_eq (by rw [hw]))
  rw [mul_right_comm]
  gcongr
  linarith

end TruthMines.Results.TwistDisks
