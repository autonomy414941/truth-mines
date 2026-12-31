module

public import TruthMines.Results.Zolotarev.ScalarBands

/-!
# High-order differences of scalar tests
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.Zolotarev

open TruthMines.EvenSlicing TruthMines.Core.Analysis.SlicedTransport TruthMines.Core.MeasureTheory.OrthogonalHaar
open TruthMines.MomentSlicing hiding loss
open scoped InnerProductSpace
open scoped FourierTransform SchwartzMap
open TruthMines.CramerWold (gap massBeyond axis)
open TruthMines.Core.Analysis.TransportDual TruthMines.FourierTransport TruthMines.Core.Analysis.FourierTransport
open Finset
open scoped ContDiff

open TruthMines.WeightedFourier
open TruthMines.SlicingSharpness hiding axis

namespace Plates

open TruthMines.Core.Probability.ProbabilityMixtures
open TruthMines.SlicingSharpness renaming axis → along, noise → jitter, band → strata

variable {d : ℕ} [NeZero d] {u : Space d} {g : ℝ → ℝ} {R h L B : ℝ}

lemma signal_int (R h : ℝ) (k : ℕ) (u : Space d) (hg : Continuous g)
    {f : Space d → ℝ} (hf : Continuous f) :
    Integrable (fun z => signal R h k u g (f z)) (jitter d) :=
  Inside.int (noise_norm d) ((signal_cont R h k u hg).comp hf)

lemma signal_step (R h : ℝ) (k : ℕ) (u : Space d) (hg : Continuous g) (t b : ℝ) :
    signal R h k u (fun x => g (x+b) - g x) t =
      signal R h k u g (t+b) - signal R h k u g t := by
  have ha (a : Bool) (t : ℝ) :
      Integrable (fun x => g (⟪x,u⟫ + t)) (strata d R h k a) :=
    (band_inside ..).int (by fun_prop)
  simp only [signal,read,add_assoc,integral_sub (ha _ _) (ha _ _)]
  ring

omit [NeZero d] in
lemma jitter_abs {f : Space d → ℝ} (hb : ∀ z, |f z| ≤ B) :
    |∫ z, f z ∂jitter d| ≤ B := by
  simpa [Real.norm_eq_abs] using norm_integral_le_of_norm_le_const
    (μ := jitter d) (f := f) (C := B) (ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact hb z)

lemma signal_power (R h : ℝ) (k : ℕ) (u : Space d)
    (hg : Smooth g (k+1) L) (t : ℝ) :
    |signal R h k u g t| ≤ L * |h * coord u|^(k+1) := by
  induction k generalizing t g L with
  | zero =>
    simp only [signal,read,strata,integral_dirac,start,Bool.false_eq_true,↓reduceIte,
      along,real_inner_smul_left,Nat.zero_add,pow_one]
    rw [abs_sub_comm]
    have he := hg.difference (R * coord u + t) (h * coord u) 0
    simpa [diff,Real.norm_eq_abs,coord,add_mul,add_right_comm,add_assoc,add_comm] using he
  | succ k ih =>
    have hc := hg.regular.continuous
    rw [signal_succ R h k u hc,← neg_sub,abs_div,abs_neg,
      ← integral_sub (signal_int R h k u hc (by fun_prop)) (signal_int R h k u hc (by fun_prop))]
    simp only [← signal_step R h k u hc]
    have hi := jitter_abs (d := d) (fun z => ih (hg.step (h*coord u)) (t + ⟪lateral R z,u⟫))
    rw [Real.norm_eq_abs,mul_assoc,← pow_succ'] at hi
    exact (div_le_self (abs_nonneg _) (by norm_num)).trans hi

lemma signal_trivial {k : ℕ} (hg : Continuous g) (hb : ∀ t, |signal R h k u g t| ≤ B)
    (t : ℝ) : |signal R h (k+1) u g t| ≤ B := by
  rw [signal_succ R h k u hg,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  have he (f : Space d → ℝ) := jitter_abs (d := d) (fun z => hb (f z))
  refine (div_le_iff₀ (by norm_num : (0:ℝ) < 2)).mpr ((abs_sub ..).trans ?_)
  rw [mul_two]
  exact add_le_add (he _) (he _)

end Plates

end TruthMines.Zolotarev
