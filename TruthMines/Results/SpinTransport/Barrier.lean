module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# An exponential majorant for the word hierarchy

We only need locality at each fixed time. The spatial decay rate is allowed
to deteriorate exponentially with time, so that whenever the majorant is
below the trivial bound two, its derivative pays for all the longer words.
-/

open Filter Real
@[expose] public noncomputable section
namespace TruthMines.Results.SpinTransport

def speed := 4 * exp 2

def barrier (R k : ℕ) (s : ℝ) := 2 * exp (k - R * exp (-speed * s))

theorem barrier_trivial {R k : ℕ} {s : ℝ} (h : R * exp (-speed * s) ≤ k) :
    2 ≤ barrier R k s := by
  simpa only [barrier, mul_one] using mul_le_mul_of_nonneg_left
    (one_le_exp_iff.mpr (sub_nonneg.mpr h)) (show (0:ℝ) ≤ 2 by norm_num)

private lemma derivative (R k : ℕ) (s : ℝ) :
    HasDerivAt (barrier R k) (barrier R k s * speed * (R * exp (-speed * s))) s := by
  have hh := ((((hasDerivAt_id' s).const_mul (-speed)).exp.const_mul (R:ℝ)).const_sub
    (k:ℝ)).exp.const_mul 2
  convert hh using 1 <;> unfold barrier <;> ring

private lemma below {R k : ℕ} {s : ℝ} (hs : 0 ≤ s)
    (h : (k:ℝ) ≤ (R+1:ℕ) * exp (-speed * s)) :
    4*k*barrier R (k+1) s ≤ barrier (R+1) k s * speed * ((R+1:ℕ) * exp (-speed * s)) := by
  have hv : 0 < speed := by unfold speed; positivity
  have he : exp (-speed*s) ≤ 1 := exp_le_one_iff.mpr (by nlinarith)
  have hc : barrier R (k+1) s ≤ barrier (R+1) k s * exp 2 := by
    unfold barrier
    rw [mul_assoc, ← exp_add]
    push_cast
    gcongr
    linarith
  refine (mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ 4*(k:ℝ))).trans ?_
  calc
    _ = barrier (R+1) k s * speed * k := by unfold speed; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h (by unfold barrier; positivity)

private lemma compare {f g f' g' : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t) (h₀ : f 0 ≤ g 0)
    (hf : ∀ s, HasDerivAt f (f' s) s) (hg : ∀ s, HasDerivAt g (g' s) s)
    (hle : ∀ s ∈ Set.Ioo 0 t, f' s ≤ g' s) : f t ≤ g t := by
  rcases ht.eq_or_lt with he | hp
  · rwa [← he]
  obtain ⟨s,hs,h⟩ := exists_hasDerivAt_eq_slope (fun s => g s - f s) (fun s => g' s - f' s)
    hp (continuous_iff_continuousAt.mpr (fun x => ((hg x).sub (hf x)).continuousAt)).continuousOn
    (fun s _ => (hg s).sub (hf s))
  rw [eq_div_iff (by linarith)] at h
  linarith only [h, h₀, mul_nonneg (sub_nonneg.mpr (hle s hs)) (sub_nonneg.mpr ht)]

theorem barrier_step {f g : ℝ → ℝ} {R k : ℕ} {t : ℝ} (ht : 0 ≤ t) (ht' : |f t| ≤ 2)
    (h₀ : f 0 = 0) (hf : ∀ s, HasDerivAt f (g s) s)
    (hg : ∀ s ∈ Set.Ioo 0 t, |g s| ≤ 4*k*barrier R (k+1) s) :
    |f t| ≤ barrier (R+1) k t := by
  rcases le_total ((R+1:ℕ) * exp (-speed * t)) (k:ℝ) with h | h
  · exact ht'.trans (barrier_trivial h)
  have he (s : ℝ) (hs : s ∈ Set.Ioo 0 t) :
      |g s| ≤ barrier (R+1) k s * speed * ((R+1:ℕ) * exp (-speed * s)) := by
    apply (hg s hs).trans (below hs.1.le (h.trans ?_))
    have hv : 0 < speed := by unfold speed; positivity
    gcongr _ * exp ?_
    exact mul_le_mul_of_nonpos_left hs.2.le (show -speed ≤ 0 by linarith)
  have hnn : 0 ≤ barrier (R+1) k 0 := by unfold barrier; positivity
  refine abs_le.mpr ⟨neg_le.mp ?_, compare ht (h₀.le.trans hnn) hf (derivative _ _)
    (fun s hs => (le_abs_self _).trans (he s hs))⟩
  exact compare (f := fun s => -f s) (f' := fun s => -g s) ht
    (by simpa only [h₀,neg_zero] using hnn) (fun s => (hf s).neg) (derivative _ _)
    (fun s hs => (neg_le_abs _).trans (he s hs))

theorem barrier_small (t : ℝ) {ε : ℝ} (he : 0 < ε) : ∃ R : ℕ, barrier R 1 t < ε := by
  have ht := tendsto_natCast_atTop_atTop (R := ℝ)
  have ha := ht.atTop_mul_const (exp_pos (-speed*t))
  have hb := Real.tendsto_exp_atBot.comp (show Tendsto (fun n : ℕ => 1-(n:ℝ)*exp (-speed*t)) atTop atBot from by
    apply tendsto_atBot.mpr
    intro b
    filter_upwards [ha.eventually (eventually_ge_atTop (1-b))] with x hx
    linarith)
  have hc := (hb.const_mul 2).eventually (gt_mem_nhds (show (2:ℝ)*0 < ε by simpa))
  simpa only [barrier, Nat.cast_one, Function.comp_apply] using hc.exists

end TruthMines.Results.SpinTransport
