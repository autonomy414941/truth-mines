module

public import TruthMines.Results.PositiveTwists.Diagonal

/-! # Logarithmic growth and translation of regularized prime correlations -/

@[expose] public section

noncomputable section

namespace TruthMines.Results.PositiveTwists

open Filter Topology Set MeasureTheory
open scoped ComplexConjugate

namespace Rows

variable {ι : Type} {D : Rows ι} {L A : ℝ}

variable {C M : ℝ} {H : ι → ι → ℂ → ℂ} {f g : ι → ℝ → ℂ} {ε : ℝ}


/-- The argument of H is shifted so that the original pole is at zero. -/
structure Kernels (D : Rows ι) (C M : ℝ) (H : ι → ι → ℂ → ℂ) : Prop where
  log_coeff : 1 ≤ C
  analytic : ∀ i j z, -(11/40 : ℝ) < z.re → DifferentiableAt ℂ (H i j) z
  sym : ∀ i j z, -(11/40 : ℝ) < z.re →
    H (D.dual i) (D.dual j) (conj z) = conj (H i j z)
  size : ∀ i j z, -(11/40 : ℝ) < z.re →
    ‖H i j z‖ ≤ C * (1 + D.q i + D.q j + Real.log (1 + |z.im|)) + M

theorem pair_height (D : Rows ι) (hL : 1 ≤ L) (i j : ι) (x y : ℝ) :
    1 + D.q i + D.q j + Real.log (1 + |x-y|) ≤
      D.height L i x + D.height 1 j y := by
  have he := D.height_add L i x (-y)
  rw [← sub_eq_add_neg, abs_neg] at he
  unfold height at *
  linarith

private theorem absorb {x y : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y)
    (hC : 1 ≤ C) (hm : M ≤ x) : C * (x+y) + M ≤ 3 * C * x * y := by
  have hu : x ≤ x*y := le_mul_of_one_le_right (by linarith) hy
  have hv : y ≤ x*y := le_mul_of_one_le_left (by linarith) hx
  have hw : M ≤ C*(x*y) := hm.trans (hu.trans
    (le_mul_of_one_le_left (by positivity) hC))
  linarith only [hw, mul_le_mul_of_nonneg_left hu (zero_le_one.trans hC),
    mul_le_mul_of_nonneg_left hv (zero_le_one.trans hC)]

theorem translated_arg {z w : ℂ} (hz : -(3/20 : ℝ) < z.re) (hw : |w.re| = 1/8) :
    -(11/40 : ℝ) < (z-w).re := by
  rw [Complex.sub_re]
  linarith [le_abs_self w.re]

theorem Kernels.translated (h : D.Kernels C M H) (hL : 1 ≤ L) (hm : M ≤ L)
    (i : ι) {z : ℂ} (hz : -(3/20 : ℝ) < z.re) :
    D.KernelBound (3*C*D.height L i z.im) (fun j w => H i j (z-w)) := by
  have hc (j : ι) (v : ℝ → ℂ) (hv : Continuous v) (h0 : ∀ t, |(v t).re| = 1/8) :
      Continuous (fun t => H i j (z - v t)) := by
    refine continuous_iff_continuousAt.mpr fun t => ?_
    exact (h.analytic i j _ (translated_arg hz (h0 t))).continuousAt.comp (f := fun t => z - v t)
      ((continuous_const.sub hv).continuousAt (x := t))
  have hc1 := h.log_coeff
  have hh := D.height_one hL i z.im
  refine ⟨by positivity, fun j => hc j _ (line_cont _) (by intro; norm_num),
    fun j => hc j _ (line_cont _).neg (by intro; norm_num), ?_⟩
  intro j w hw
  refine (h.size i j _ (translated_arg hz hw)).trans ?_
  rw [Complex.sub_im]
  exact (add_le_add_left (mul_le_mul_of_nonneg_left (D.pair_height hL i j z.im w.im)
    (zero_le_one.trans hc1)) M).trans
      (absorb hh (D.height_one le_rfl j _) hc1 (hm.trans (D.height_ge _ _ _)))

theorem KernelBound.weaken {R S : ℝ} {k : ι → ℂ → ℂ}
    (h : D.KernelBound R k) (hs : R ≤ S) : D.KernelBound S k :=
  ⟨h.pos.trans hs, h.cont, h.neg, fun i z hz =>
    (h.size i z hz).trans (mul_le_mul_of_nonneg_right hs (D.hpos le_rfl i z.im).le)⟩

variable [Countable ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]

def transform (D : Rows ι) (H : ι → ι → ℂ → ℂ)
    (f : ι → ℝ → ℂ) (i : ι) (z : ℂ) :=
  D.layer f (fun j w => H i j (z-w))

theorem Kernels.holo (h : D.Kernels C M H) (hL : 1 ≤ L) (hm : M ≤ L)
    (hf : D.Boundary f) (i : ι) {z : ℂ} (hz : -(3/20 : ℝ) < z.re) :
    DifferentiableAt ℂ (D.transform H f i) z := by
  let U := {w : ℂ | -(3/20 : ℝ) < w.re ∧ |w.im-z.im| < 1}
  have hU : U ∈ 𝓝 z := inter_mem
    ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hz)
    ((isOpen_lt (Complex.continuous_im.sub continuous_const).abs continuous_const).mem_nhds
      (by simp : |z.im-z.im| < 1))
  exact layer_diff hf hU (K := fun u j w => H i j (u-w))
    (R := 3*C*(2 * D.height L i z.im))
    (fun u hu => (h.translated hL hm i hu.1).weaken
      (mul_le_mul_of_nonneg_left (D.height_close hL i hu.2.le)
        (by have := h.log_coeff; positivity)))
    (fun j w hw u hu => (h.analytic _ _ _ (translated_arg hu.1 hw)).comp u
      (differentiableAt_id.sub_const w))

theorem Kernels.conjugate (h : D.Kernels C M H) (hL : 1 ≤ L) (hm : M ≤ L)
    (hf : D.Boundary f) (i : ι) {z : ℂ} (hz : -(3/20 : ℝ) < z.re) :
    D.transform H f (D.dual i) (conj z) = conj (D.transform H f i z) := by
  apply layer_conj hf (h.translated hL hm i hz)
    (h.translated hL hm (D.dual i) (z := conj z) (by simpa using hz))
  intro j w hw
  simpa only [map_sub] using h.sym i j _ (translated_arg hz hw)

end Rows

end TruthMines.Results.PositiveTwists
