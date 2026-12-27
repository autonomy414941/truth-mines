module

public import Scratch15.HalfPlane

/-! A single real estimate on the number-field coefficients gives an
actual zero-free branch. No complex continuation is assumed. -/
@[expose] public section

noncomputable section
set_option autoImplicit false
open Filter Set Topology
open TruthMines.Core.NumberTheory.EllipticArithmetic

namespace Projection.Abel

variable {F : Type} [Field F] [NumberField F] {W : WeierstrassCurve F}
  {r : ℕ} {δ C : ℝ}

def primePolygon (W : WeierstrassCurve F) := polygon (Euler.jump W)

def branch (A : ℂ → ℂ) (s : ℂ) := Complex.exp (A (s-1))

theorem translate_frequently (y : ℝ) :
    Tendsto (fun x : ℝ => ((x+y:ℝ):ℂ)) (𝓝[>] 0) (𝓝[≠] (y:ℂ)) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
  · have ht : ContinuousAt (fun x : ℝ => ((x+y:ℝ):ℂ)) 0 := by fun_prop
    simpa using ht.continuousWithinAt (s:=Ioi 0) |>.tendsto
  · filter_upwards [self_mem_nhdsWithin] with x hx
    have h : x ≠ 0 := (show 0 < x from hx).ne'
    simpa using h

theorem analytic_branch {A : ℂ → ℂ} {f : ℂ → ℂ}
    (hA : ∀ z : ℂ, 0 < z.re → HasDerivAt A (f z) z) :
    AnalyticOnNhd ℂ (branch A) {s | 1 < s.re} := by
  apply DifferentiableOn.analyticOnNhd _ (isOpen_lt continuous_const Complex.continuous_re)
  intro s hs
  have h : 0 < (s-1).re := by simpa [sub_pos] using hs
  exact ((hA _ h).comp s ((hasDerivAt_id' s).sub_const 1)).cexp.differentiableAt.differentiableWithinAt

theorem HasPower.real_agreement (h : HasPower (primePolygon W) r δ C)
    {A : ℂ → ℂ} (h₀ : A 6 = Complex.log (W.LSeries 7))
    (hA : ∀ z : ℂ, 0 < z.re → HasDerivAt A (laplace (primePolygon W) z) z) :
    ∀ u : ℝ, 5 < u → W.LSeries (1+u) = Complex.exp (A u) := by
  let B (z : ℂ) := W.LSeries (1+z) / Complex.exp (A z)
  have hd (x : ℝ) (hx : x ∈ Ioi (5:ℝ)) :
      HasDerivAt (fun u : ℝ => B u) 0 x := by
    change 5 < x at hx
    have hr : 3/2 < (1+(x:ℂ)).re := by simp; linarith
    have hl := (LFunction.analyticOnNhd_numberField_LSeries W _ hr).differentiableAt.hasDerivAt
    have hn := LFunction.weierstrassLSeries_ne_zero W hr
    have he := HasPower.euler (W:=W) h hx.le
    rw [logDeriv_apply, div_eq_iff hn] at he
    have h1 := hl.comp (x:ℂ) ((hasDerivAt_id' (x:ℂ)).const_add 1)
    have h2 := (hA (x:ℂ) (by simp; linarith)).cexp
    have h3 := (h1.div h2 (Complex.exp_ne_zero _)).comp_ofReal
    rw [he, show laplace (polygon (Euler.jump W)) ↑x = laplace (primePolygon W) ↑x from rfl] at h3
    convert h3 using 1
    · rfl
    · simp only [Function.comp_apply]
      ring
  intro u hu
  have hB := isOpen_Ioi.is_const_of_deriv_eq_zero (f:=fun u : ℝ => B u)
    (convex_Ioi (5:ℝ)).isPreconnected
    (fun x hx => (hd _ hx).differentiableAt.differentiableWithinAt)
    (fun x hx => (hd _ hx).deriv)
    (show u ∈ Ioi (5:ℝ) from hu) (show (6:ℝ) ∈ Ioi 5 by norm_num)
  have hn := LFunction.weierstrassLSeries_ne_zero W (show 3/2 < (7:ℂ).re by norm_num)
  unfold B at hB
  rw [show ((6:ℝ):ℂ) = 6 by norm_num, show (1:ℂ)+6 = 7 by norm_num, h₀, Complex.exp_log hn,
    div_self hn, div_eq_one_iff_eq (Complex.exp_ne_zero _)] at hB
  exact hB

theorem HasPower.make_branch (h : HasPower (primePolygon W) r δ C) :
    ∃ A, Germ.RightBranch W (branch A) ∧
      ∀ z : ℂ, 0 < z.re → HasDerivAt A (laplace (primePolygon W) z) z := by
  obtain ⟨A,h₀,hA⟩ := (primitive_right (f:=laplace (primePolygon W))
    (fun _ hz => HasPower.analytic h hz)).with_val_at 6 (Complex.log (W.LSeries 7))
  have ha := analytic_branch hA
  have hreal := h.real_agreement h₀ hA
  refine ⟨A, ⟨?_,fun z hz => ⟨ha _ hz,Complex.exp_ne_zero _⟩⟩,hA⟩
  let U : Set ℂ := {s | 3/2 < s.re}
  have hU : IsPreconnected U :=
    (convex_halfSpace_gt Complex.reLm.isLinear (3/2)).isPreconnected
  have hB : AnalyticOnNhd ℂ (branch A) U :=
    ha.mono (fun z hz => lt_trans (by norm_num : (1:ℝ)<3/2) hz)
  have hfg : ∃ᶠ z in 𝓝[≠] ((7:ℝ):ℂ), branch A z = W.LSeries z := by
    apply (translate_frequently 7).frequently
    refine Eventually.frequently ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    have h : 5 < x+6 := by linarith [show 0 < x from hx]
    rw [show ((x+7:ℝ):ℂ) = 1+((x+6:ℝ):ℂ) by push_cast;ring, hreal _ h]
    simp [branch]
  exact fun s hs => hB.eqOn_of_preconnected_of_frequently_eq
    (LFunction.analyticOnNhd_numberField_LSeries W) hU
    (by change 3/2 < ((7:ℝ):ℂ).re;norm_num) hfg hs

end Projection.Abel
