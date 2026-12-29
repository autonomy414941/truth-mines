module

public import TruthMines.Results.PositiveTwists.GammaReal

/-! # Horizontal bounds stable under products and affine changes of scale -/

@[expose] public section

noncomputable section

namespace TruthMines.Results.PositiveTwists

open Filter Topology Set MeasureTheory Complex DirichletCharacter TruthMines.Core.NumberTheory.Analytic TruthMines.Core.NumberTheory.Analytic.DirichletAFE
open scoped ComplexConjugate

namespace Growth

open scoped Classical

variable {q : ℕ} {s z : ℂ} {ℓ : Nat.Primes}

def gauge (x : ℝ) := (1+|x|) * (1+Real.log (1+|x|))

theorem one_plus (x : ℝ) : 1 ≤ 1+|x| := by simp

theorem gauge_large (x : ℝ) : 1+|x| ≤ gauge x :=
  le_mul_of_one_le_right (by positivity)
    (le_add_of_nonneg_right (Real.log_nonneg (one_plus x)))

theorem gauge_ge (x : ℝ) : 1 ≤ gauge x := (one_plus _).trans (gauge_large _)

theorem gauge_pos (x : ℝ) : 0 < gauge x := zero_lt_one.trans_le (gauge_ge _)

theorem gauge_scale {x y L : ℝ} (hL : 1 ≤ L) (he : 1+|y| ≤ L * (1+|x|)) :
    gauge y ≤ L * (1+Real.log L) * gauge x := by
  have hp := zero_lt_one.trans_le hL
  have h := Real.log_le_log (by positivity) he
  rw [Real.log_mul hp.ne' (by positivity)] at h
  have hx := Real.log_nonneg (one_plus x)
  have hy := Real.log_nonneg (one_plus y)
  have hl := Real.log_nonneg hL
  have ht : 1+Real.log (1+|y|) ≤ (1+Real.log L)*(1+Real.log (1+|x|)) := by
    linarith [mul_nonneg hl hx]
  unfold gauge
  exact (mul_le_mul he ht (by positivity) (by positivity)).trans_eq (by ring)

def Bound (f : ℂ → ℝ) : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ s : ℂ, 1/2 ≤ s.re → f s ≤ Real.exp (K * gauge s.re)

variable {f g : ℂ → ℝ}

theorem Bound.mono (h : Bound f) (he : ∀ s : ℂ, 1/2 ≤ s.re → g s ≤ f s) : Bound g := by
  obtain ⟨K,hK,hf⟩ := h
  exact ⟨K,hK,fun s hs => (he s hs).trans (hf _ hs)⟩

theorem Bound.mul (hf : Bound f) (hg : Bound g) (hn : ∀ z : ℂ, 1/2 ≤ z.re → 0 ≤ g z) :
    Bound (fun s => f s * g s) := by
  obtain ⟨K,hK,hf⟩ := hf
  obtain ⟨L,hL,hg⟩ := hg
  refine ⟨K+L, by positivity, ?_⟩
  intro s hs
  rw [add_mul, Real.exp_add]
  exact mul_le_mul (hf s hs) (hg s hs) (hn _ hs) (Real.exp_pos _).le

theorem Bound.pow (hf : Bound f) (n : ℕ) (hn : ∀ z, 0 ≤ f z) :
    Bound (fun s => f s ^ n) := by
  obtain ⟨K,hK,hf⟩ := hf
  refine ⟨n*K, by positivity, ?_⟩
  intro s hs
  rw [mul_assoc, Real.exp_nat_mul]
  exact pow_le_pow_left₀ (hn s) (hf s hs) _

theorem Bound.constant (K : ℝ) : Bound (fun _ => K) := by
  refine ⟨|K|,abs_nonneg _,?_⟩
  intro s _
  have hh := le_mul_of_one_le_right (abs_nonneg K) (gauge_ge s.re)
  linarith [le_abs_self K, Real.add_one_le_exp (|K| * gauge s.re)]

theorem Bound.alt (hf : Bound f) (hg : Bound g) {w : ℂ → ℝ}
    (he : ∀ s : ℂ, 1/2 ≤ s.re → w s ≤ f s ∨ w s ≤ g s) : Bound w := by
  obtain ⟨K,hK,hf⟩ := hf
  obtain ⟨L,hL,hg⟩ := hg
  refine ⟨K+L, by positivity, ?_⟩
  intro s hs
  rcases he s hs with hx|hx
  · exact (hx.trans (hf s hs)).trans (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hL) (gauge_pos _).le))
  exact (hx.trans (hg s hs)).trans (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hK) (gauge_pos _).le))

end Growth

end TruthMines.Results.PositiveTwists
