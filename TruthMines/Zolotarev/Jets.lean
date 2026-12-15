module

public import TruthMines.FourierTransport.Order
public import TruthMines.CramerWold.Pairing
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.Taylor

/-!
# Growth of the lower derivatives of an anchored test
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.Zolotarev

open TruthMines.EvenSlicing TruthMines.Core.OrthogonalHaar TruthMines.MomentSlicing
open scoped InnerProductSpace
open scoped FourierTransform SchwartzMap
open TruthMines.CramerWold
open TruthMines.Core.TransportDual TruthMines.WeakSlicing TruthMines.FourierTransport
open Finset
open scoped ContDiff

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Test functions with derivative of order `p` bounded in operator norm. -/
structure Smooth (f : E → ℝ) (p : ℕ) (L : ℝ) : Prop where
  regular : ContDiff ℝ ∞ f
  bound : ∀ x, ‖iteratedFDeriv ℝ p f x‖ ≤ L

/-- Subtracting a Taylor polynomial amounts to using these tests when mixed
moments below the test order agree. -/
structure Anchored (f : E → ℝ) (p : ℕ) (L : ℝ) : Prop extends Smooth f p L where
  vanish : ∀ i < p, iteratedFDeriv ℝ i f 0 = 0

variable {p n i : ℕ} {f : E → ℝ} {L : ℝ}

lemma Smooth.nonneg (h : Smooth f p L) : 0 ≤ L := (norm_nonneg _).trans (h.bound 0)

lemma Anchored.jet (h : Anchored f p L) (hn : i + n = p) (x : E) :
    ‖iteratedFDeriv ℝ i f x‖ ≤ L * ‖x‖^n / n.factorial := by
  induction n generalizing i x with
  | zero =>
    subst p
    simpa using h.bound x
  | succ n ih =>
    let F := iteratedFDeriv ℝ i f
    let u : ℝ → E := fun t => t • x
    have hu : Continuous u := by unfold u; fun_prop
    have hf : Differentiable ℝ F := h.regular.differentiable_iteratedFDeriv (mod_cast ENat.natCast_lt_top i)
    have hc : Continuous (fderiv ℝ F) := by
      have hh := h.regular.continuous_iteratedFDeriv (m := i+1) (by simp)
      rw [iteratedFDeriv_succ_eq_comp_left] at hh
      simpa only [Function.comp_def,LinearIsometryEquiv.apply_symm_apply] using
        (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (i+1) => E) ℝ).continuous.comp hh
    have hd (t : ℝ) : HasDerivAt u x t := by
      simpa [u] using (hasDerivAt_id' t).smul_const x
    have eq : (∫ t in (0:ℝ)..1, fderiv ℝ F (u t) x) = F x := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := F ∘ u)]
      · simp [Function.comp_apply,F,u,h.vanish i (by omega)]
      · exact fun t _ => ((hf _).hasFDerivAt).comp_hasDerivAt t (hd t)
      · exact ((hc.comp hu).clm_apply continuous_const).intervalIntegrable _ _
    change ‖F x‖ ≤ _
    rw [← eq]
    let B := L * ‖x‖^(n+1) / n.factorial
    have hb (t : ℝ) (ht : t ∈ Ioc (0:ℝ) 1) :
        ‖fderiv ℝ F (u t) x‖ ≤ B * t^n := by
      have e := ih (i := i+1) (by omega) (u t)
      rw [iteratedFDeriv_succ_eq_comp_left,Function.comp_apply,LinearIsometryEquiv.norm_map] at e
      refine ((fderiv ℝ F (u t)).le_opNorm x).trans
        ((mul_le_mul_of_nonneg_right e (norm_nonneg x)).trans_eq ?_)
      rw [show u t = t • x from rfl,norm_smul,Real.norm_of_nonneg ht.1.le,mul_pow]
      unfold B
      ring
    refine (intervalIntegral.norm_integral_le_of_norm_le zero_le_one
      (ae_of_all _ hb) (by exact (by fun_prop : Continuous (fun t : ℝ => B * t^n)).intervalIntegrable _ _)).trans_eq ?_
    rw [intervalIntegral.integral_const_mul,integral_pow,Nat.factorial_succ]
    simp only [one_pow,zero_pow (Nat.succ_ne_zero n),sub_zero,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
    unfold B
    rw [div_mul_eq_div_div]
    ring

lemma Anchored.value (h : Anchored f p L) (x : E) :
    |f x| ≤ L * ‖x‖^p / p.factorial := by
  simpa only [norm_iteratedFDeriv_zero,Real.norm_eq_abs] using h.jet (zero_add p) x

end TruthMines.Zolotarev
