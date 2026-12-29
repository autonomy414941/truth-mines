module

public import TruthMines.Results.ZetaMultiplicity.Kernel
public import Mathlib.Analysis.Calculus.LogDeriv
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.ContDiff.CPolynomial
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Tactic.FieldSimp

/-! # Taylor coefficients of the logarithmic derivative with alternating signs -/

@[expose] public noncomputable section

open Complex Filter Finset
open scoped Topology

namespace TruthMines.ZetaMultiplicity

/-- A point at which the logarithmic derivative is regular. -/
structure Clear (f : ℂ → ℂ) (z : ℂ) : Prop where
  analytic : AnalyticAt ℂ f z
  ne : f z ≠ 0

/-- The coefficient of `x^n` in the logarithmic derivative at `s-x`. -/
def jet (n : ℕ) (f : ℂ → ℂ) (s : ℂ) : ℂ :=
  (-1) ^ n / (n.factorial : ℂ) * iteratedDeriv n (logDeriv f) s

variable {f g : ℂ → ℂ} {s : ℂ}

theorem Clear.mul (hf : Clear f s) (hg : Clear g s) : Clear (f * g) s :=
  ⟨hf.analytic.mul hg.analytic, mul_ne_zero hf.ne hg.ne⟩

theorem Clear.zpow (hf : Clear f s) (k : ℤ) : Clear (f ^ k) s :=
  ⟨hf.analytic.zpow hf.ne, zpow_ne_zero _ hf.ne⟩

theorem Clear.logDeriv (hf : Clear f s) : AnalyticAt ℂ (_root_.logDeriv f) s :=
  hf.analytic.deriv.div hf.analytic hf.ne

theorem Clear.eventually (hf : Clear f s) : ∀ᶠ z in 𝓝 s, Clear f z := by
  filter_upwards [hf.analytic.eventually_analyticAt, hf.analytic.continuousAt.eventually_ne hf.ne]
    with z ha hn using ⟨ha, hn⟩

theorem jet_congr (h : f =ᶠ[𝓝 s] g) (n : ℕ) : jet n f s = jet n g s := by
  have he : logDeriv f =ᶠ[𝓝 s] logDeriv g := logDeriv_congr_nhds h
  rw [jet, jet, he.iteratedDeriv_eq n]

theorem jet_mul (hf : Clear f s) (hg : Clear g s) (n : ℕ) :
    jet n (f * g) s = jet n f s + jet n g s := by
  have h : logDeriv (f * g) =ᶠ[𝓝 s] logDeriv f + logDeriv g := by
    filter_upwards [hf.eventually, hg.eventually] with z ha hb
    exact logDeriv_mul _ ha.ne hb.ne ha.analytic.differentiableAt hb.analytic.differentiableAt
  rw [jet, h.iteratedDeriv_eq, iteratedDeriv_add hf.logDeriv.contDiffAt hg.logDeriv.contDiffAt,
    mul_add, jet, jet]

theorem jet_zpow (hf : Clear f s) (k : ℤ) (n : ℕ) :
    jet n (f ^ k) s = k * jet n f s := by
  have h : logDeriv (f ^ k) =ᶠ[𝓝 s] fun z => k * logDeriv f z := by
    filter_upwards [hf.eventually] with z hz using logDeriv_fun_zpow hz.analytic.differentiableAt k
  rw [jet, h.iteratedDeriv_eq, iteratedDeriv_const_mul _ hf.logDeriv.contDiffAt, jet, mul_left_comm]

theorem jet_shift (f : ℂ → ℂ) (s a : ℂ) (n : ℕ) :
    jet n (fun z => f (z + a)) s = jet n f (s + a) := by
  have h : logDeriv (fun z => f (z + a)) = fun z => logDeriv f (z + a) := by
    ext1 z
    rw [logDeriv_apply, deriv_comp_add_const, logDeriv_apply]
  rw [jet, h, iteratedDeriv_comp_add_const, jet]

@[simp] theorem jet_const (c : ℂ) (n : ℕ) (s : ℂ) : jet n (fun _ => c) s = 0 := by
  simp [jet, logDeriv_const]

private lemma reciprocal (n : ℕ) {z : ℂ} (hz : z ≠ 0) :
    iteratedDeriv n (fun x : ℂ => x⁻¹) z = (-1)^n * n.factorial * (z⁻¹)^(n+1) := by
  induction n generalizing z with
  | zero => simp
  | succ n ih =>
    have he : iteratedDeriv n (fun x : ℂ => x⁻¹) =ᶠ[𝓝 z]
        fun x => (-1)^n * (n.factorial : ℂ) * (x⁻¹)^(n+1) := by
      filter_upwards [eventually_ne_nhds hz] with x hx using ih hx
    have hd := (((hasDerivAt_id' z).inv hz).pow (n+1)).const_mul ((-1)^n * (n.factorial : ℂ))
    rw [iteratedDeriv_succ, he.deriv_eq, Nat.factorial_succ]
    refine hd.deriv.trans ?_
    simp only [Pi.inv_apply]
    push_cast
    simp only [pow_succ, div_eq_mul_inv]
    ring

theorem jet_linear (n : ℕ) {ρ : ℂ} (h : s ≠ ρ) :
    jet n (fun x => x - ρ) s = ((s - ρ)⁻¹) ^ (n + 1) := by
  have he : logDeriv (fun x : ℂ => x - ρ) = fun x => (x - ρ)⁻¹ := by
    ext1 x
    rw [logDeriv_apply, (hasDerivAt_id' x |>.sub_const ρ).deriv, one_div]
  rw [jet, he, iteratedDeriv_comp_sub_const n (fun x : ℂ => x⁻¹)]
  dsimp only
  rw [reciprocal n (sub_ne_zero.mpr h)]
  have hn : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  have h1 : (-1 : ℂ)^n * (-1)^n = 1 := by rw [← mul_pow]; simp
  rw [← mul_assoc, div_mul_eq_mul_div, ← mul_assoc, h1, one_mul, div_self hn, one_mul]

end TruthMines.ZetaMultiplicity
