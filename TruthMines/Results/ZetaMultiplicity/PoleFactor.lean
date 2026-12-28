module

public import TruthMines.Results.ZetaMultiplicity.Growth
import Mathlib.Tactic.Linarith

/-!
# An auxiliary factor for the poles at zero and one

Using an idele of module `exp 1` makes this factor independent of the
number field. Its zeros lie on the two edges of the strip. Applying the
same counting theorem with degree zero makes their total negligible.
-/

@[expose] public noncomputable section

open TruthMines.Core.NumberTheory TruthMines.Core.NumberTheory.Transcendence Arith CFT Thesis Idele NumberField
open Filter Real Topology

namespace TruthMines.ZetaMultiplicity

/-- The factor arising from two differences in the Tate integral. -/
def poleFactor (s : ℂ) : ℂ := (1 - Complex.exp (-s)) * (1 - Complex.exp (-(s - 1)))

variable {K : Type*} [Field K] [NumberField K]

theorem denom_eq {a : Idele K} (ha : moduleCharacter a = Real.exp 1) :
    Tate.denom (1 : Hecke K) a = poleFactor := by
  have he (s : ℂ) : Tate.delta (1 : Hecke K) a s = 1 - Complex.exp (-s) := by
    simp only [Tate.delta, Hecke.zetaTwist_apply, Hecke.one_apply,
      Complex.cpow_def_of_ne_zero (show (moduleCharacter a⁻¹ : ℂ) ≠ 0 by
        exact_mod_cast (moduleCharacter_pos _).ne'),
      ← Complex.ofReal_log (moduleCharacter_pos _).le]
    change 1 - (1 : ℂ) * _ = _
    rw [one_mul, map_inv, ha, Real.log_inv, Real.log_exp]
    simp
  funext s
  rw [Tate.denom, poleFactor, he, he]

theorem poleFactor_analytic (s : ℂ) : AnalyticAt ℂ poleFactor s := by
  unfold poleFactor
  fun_prop

private lemma exp_ne {z : ℂ} (hz : z.re ≠ 0) : 1 - Complex.exp (-z) ≠ 0 := by
  intro he
  have hn := congrArg (fun w : ℂ => ‖w‖) (sub_eq_zero.mp he)
  simp [Complex.norm_exp] at hn
  rw [← Real.exp_zero, Real.exp_injective.eq_iff] at hn
  exact hz (neg_eq_zero.mp hn.symm)

theorem poleFactor_ne {s : ℂ} (h₀ : s.re ≠ 0) (h₁ : s.re ≠ 1) : poleFactor s ≠ 0 :=
  mul_ne_zero (exp_ne h₀) (exp_ne (by simp [sub_eq_zero, h₁]))

theorem poleFactor_bound {R : ℝ} (hR : 1 ≤ R) {s : ℂ} (hs : |s.re| ≤ 5 * R) :
    ‖poleFactor s‖ ≤ exp (4 * scale (6 * R)) := by
  have hg := scale_ge hR
  have hn : 1 ≤ scale (6 * R) := by linarith
  have h (z : ℂ) (hz : -z.re ≤ 6 * R) :
      ‖1 - Complex.exp (-z)‖ ≤ exp (2 * scale (6 * R)) := by
    apply (norm_sub_le ..).trans
    rw [norm_one, Complex.norm_exp, Complex.neg_re, two_mul, exp_add]
    have he := add_one_le_exp (scale (6 * R))
    have ht := exp_le_exp.mpr (hz.trans hg)
    nlinarith
  have hl := (abs_le.mp hs).1
  rw [poleFactor, norm_mul, show 4 * scale (6 * R) = 2 * scale (6 * R) + 2 * scale (6 * R)
    by ring, exp_add]
  exact mul_le_mul (h s (by linarith)) (h (s - 1) (by simp; linarith)) (norm_nonneg _) (exp_pos _).le

theorem poleFactor_limit :
    Tendsto (fun x : ℝ => log ‖poleFactor x‖ / scale x) atTop (𝓝 0) := by
  have h : Tendsto (fun x : ℝ => Complex.exp (-(x : ℂ))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Complex.ofReal_exp, Complex.ofReal_neg, Complex.ofReal_zero]
      using (Complex.continuous_ofReal.tendsto 0).comp
        (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot (G := ℝ)))
  have ht := h.comp (tendsto_atTop_add_const_right atTop (-1) tendsto_id)
  have he : Tendsto (fun x : ℝ => poleFactor x) atTop (𝓝 1) := by
    simpa only [Function.comp_def, id_eq, Complex.ofReal_add, Complex.ofReal_neg,
      Complex.ofReal_one, sub_zero, one_mul, poleFactor, sub_eq_add_neg, neg_zero, add_zero]
      using ((tendsto_const_nhds (x := (1 : ℂ))).sub h).mul
        ((tendsto_const_nhds (x := (1 : ℂ))).sub ht)
  exact (he.norm.log (by simp)).div_atTop scale_top

theorem poleFactor_strip : StripFunction poleFactor 0 where
  analytic := poleFactor_analytic
  base := poleFactor_ne (by simp) (by norm_num)
  growth := growth_of_bound (poleFactor_ne (by simp) (by norm_num)) 4 fun _ hR _ hz =>
    poleFactor_bound hR (real_bound hR hz)
  strip s he := by
    by_contra ht
    exact poleFactor_ne (by intro h; exact ht ⟨h.ge, h.le.trans zero_le_one⟩)
      (by intro h; exact ht ⟨zero_le_one.trans h.ge, h.le⟩) he
  nonneg := le_rfl
  rate := by rw [zero_div]; exact poleFactor_limit

end TruthMines.ZetaMultiplicity
