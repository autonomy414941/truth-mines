module

public import Scratch15.PrincipalParts
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Integrate on a disk and match the prescribed germ by a nonzero constant. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter Topology Set Metric
open scoped Classical

namespace Projection.Monodromy

variable {Q L : ℂ → ℂ} {c : ℂ}

def shell (s : Finset ℂ) (n : ℂ → ℤ) : ℂ → ℂ :=
  ∏ a ∈ s, (fun w => (w-a)^n a)

theorem shell_meromorphic (s : Finset ℂ) (n : ℂ → ℤ) :
    Meromorphic (shell s n) := fun _ =>
  MeromorphicAt.prod fun i _ => MeromorphicAt.zpow (by fun_prop) _

theorem shell_regular {s : Finset ℂ} (n : ℂ → ℤ) (hc : c ∉ s) :
    AnalyticAt ℂ (shell s n) c ∧ shell s n c ≠ 0 ∧ logDeriv (shell s n) c = ppSum s n c := by
  have h (a : ℂ) (ha : a ∈ s) : c - a ≠ 0 :=
    sub_ne_zero.mpr fun e => hc (e.symm ▸ ha)
  have ha (a : ℂ) (ha : a ∈ s) : AnalyticAt ℂ (fun w : ℂ => (w - a)^n a) c :=
    AnalyticAt.zpow (f := fun w => w-a) (by fun_prop) (h a ha)
  have hn (a : ℂ) (ha : a ∈ s) : (c-a)^n a ≠ 0 := zpow_ne_zero _ (h a ha)
  refine ⟨s.analyticAt_prod ha, ?_, ?_⟩
  · rw [shell, Finset.prod_apply]
    exact Finset.prod_ne_zero_iff.mpr hn
  · unfold shell ppSum
    rw [logDeriv_prod (f := fun a w => (w-a)^n a) hn
      (fun a h => (ha a h).differentiableAt), Finset.sum_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [logDeriv_fun_zpow (f := fun w => w-a) (by fun_prop)]
    simp [logDeriv_apply, div_eq_mul_inv]

theorem germ_multiple {F : ℂ → ℂ} (hl : AnalyticAt ℂ L c) (hl' : L c ≠ 0)
    (hf : AnalyticAt ℂ F c) (hf' : F c ≠ 0) (he : logDeriv L =ᶠ[𝓝 c] logDeriv F) :
    ∃ a : ℂ, a ≠ 0 ∧ L =ᶠ[𝓝 c] a • F := by
  obtain ⟨r, hr, hs⟩ := Metric.mem_nhds_iff.mp (hl.eventually_analyticAt.and
    (hf.eventually_analyticAt.and ((hl.continuousAt.eventually_ne hl').and
      ((hf.continuousAt.eventually_ne hf').and he))))
  have h (w : ℂ) (hw : w ∈ ball c r) : AnalyticAt ℂ L w ∧ AnalyticAt ℂ F w ∧
      L w ≠ 0 ∧ F w ≠ 0 ∧ logDeriv L w = logDeriv F w := hs hw
  obtain ⟨a, ha, he'⟩ := (logDeriv_eqOn_iff (f:=L) (g:=F) (s:=ball c r)
    (fun w hw => (h w hw).1.differentiableAt.differentiableWithinAt)
    (fun w hw => (h w hw).2.1.differentiableAt.differentiableWithinAt)
    isOpen_ball (convex_ball c r).isPreconnected
    (fun w hw => (h w hw).2.2.2.1) (fun w hw => (h w hw).2.2.1)).mp
    (fun w hw => (h w hw).2.2.2.2)
  exact ⟨a, ha, he'.eventuallyEq_of_mem (ball_mem_nhds _ hr)⟩

theorem IntegralParts.disk (hq : IntegralParts Q) (hl : AnalyticAt ℂ L c) (hl' : L c ≠ 0)
    (he : logDeriv L =ᶠ[𝓝 c] Q) {r : ℝ} (hr : 0 < r) :
    ∃ F, MeromorphicNFOn F (ball c r) ∧ L =ᶠ[𝓝 c] F := by
  obtain ⟨s,n,g,hg,hs⟩ := hq.subtract_disk c r
  have hc : c ∈ ball c r := mem_ball_self hr
  have hqc : AnalyticAt ℂ Q c := (hl.deriv.div hl hl').congr he
  obtain ⟨G, _, hG⟩ := hg.differentiableOn.isExactOn_ball.with_val_at c 0
  have HG : AnalyticOnNhd ℂ G (ball c r) :=
    DifferentiableOn.analyticOnNhd
      (fun w hw => (hG w hw).differentiableAt.differentiableWithinAt) isOpen_ball
  let F := (fun w => Complex.exp (G w)) * shell s n
  have hF (w : ℂ) (hw : w ∈ ball c r) (hq : AnalyticAt ℂ Q w) :
      AnalyticAt ℂ F w ∧ F w ≠ 0 ∧ logDeriv F w = Q w := by
    obtain ⟨hn, he'⟩ := hs w hw hq
    obtain ⟨ha, hb, he''⟩ := shell_regular n hn
    have hn' := Complex.exp_ne_zero (G w)
    refine ⟨(HG w hw).cexp'.mul ha, mul_ne_zero hn' hb, ?_⟩
    have hh := (hG w hw).cexp
    unfold F
    rw [logDeriv_mul w hn' hb hh.differentiableAt ha.differentiableAt, he'',
      logDeriv_apply, hh.deriv, mul_div_cancel_left₀ _ hn', he', sub_add_cancel]
  obtain ⟨a, _, heF⟩ := germ_multiple hl hl' (hF c hc hqc).1 (hF c hc hqc).2.1
    (he.trans (by
      filter_upwards [isOpen_ball.mem_nhds hc, hqc.eventually_analyticAt]
        with w hw hw'
      exact (hF w hw hw').2.2.symm))
  have hm : MeromorphicOn (a • F) (ball c r) := by
    intro w hw
    exact MeromorphicAt.const_smul
      ((HG w hw).cexp'.meromorphicAt.mul (shell_meromorphic s n w)) a
  refine ⟨_, meromorphicNFOn_toMeromorphicNFOn (a • F) _, ?_⟩
  have hn := toMeromorphicNFOn_eq_toMeromorphicNFAt_on_nhds hm hc
  rw [toMeromorphicNFAt_eq_self.mpr (hl.congr heF).meromorphicNFAt] at hn
  exact heF.trans hn.symm

end Projection.Monodromy
