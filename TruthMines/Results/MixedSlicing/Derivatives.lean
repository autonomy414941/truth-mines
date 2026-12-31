module

public import TruthMines.Results.MixedSlicing.Rays

/-!
# Differentiating a weighted frequency ray twice
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open TruthMines.Core.Analysis.GeometricBand (scale)
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.MixedSlicing

open TruthMines.EvenSlicing TruthMines.Core.Analysis.SlicedTransport TruthMines.Core.MeasureTheory.OrthogonalHaar TruthMines.MomentSlicing
open scoped InnerProductSpace
open scoped FourierTransform SchwartzMap
open TruthMines.CramerWold
open TruthMines.Core.Analysis.TransportDual TruthMines.WeakSlicing TruthMines.FourierTransport
open Finset
open TruthMines.CriticalFourierDisk
open scoped ContDiff

variable {d n k : ℕ} {a s t u x y r L B R : ℝ} {e : Space d}
variable {f g h : ℝ → ℂ} {F : 𝓢(Space d,ℂ)} {C D : ℝ}

lemma smul_deriv (x : ℝ) (e : Space d) :
    HasDerivAt (fun y : ℝ => y • e) e x := by
  simpa only [one_smul] using (hasDerivAt_id' x).smul_const e

lemma along_deriv (F : 𝓢(Space d,ℂ)) (e : Space d) (x : ℝ) :
    HasDerivAt (along F e) (first F e x) x :=
  (F.differentiable _).hasFDerivAt.comp_hasDerivAt x (smul_deriv x e)

lemma first_deriv (F : 𝓢(Space d,ℂ)) (e : Space d) (x : ℝ) :
    HasDerivAt (first F e) (second F e x) x := by
  have he := ((SchwartzMap.fderivCLM ℝ _ _ F).differentiable _).hasFDerivAt.comp_hasDerivAt x
    (smul_deriv x e)
  have hc := he.clm_apply (hasDerivAt_const x e)
  rw [map_zero,add_zero] at hc
  exact hc

def slope (k : ℕ) (f g : ℝ → ℂ) (x : ℝ) :=
  (k:ℂ) * weightedRay (k-1) f x + weightedRay k g x

def acceleration (k : ℕ) (f g h : ℝ → ℂ) (x : ℝ) :=
  (k:ℂ) * slope (k-1) f g x + slope k g h x

lemma power_deriv (hf : HasDerivAt f (g x) x) (k : ℕ) :
    HasDerivAt (weightedRay k f) (slope k f g x) x := by
  have he : HasDerivAt (fun y : ℝ => (y:ℂ)) 1 x := by
    simpa using (hasDerivAt_id' x).ofReal_comp
  have ha := (he.fun_pow k).mul hf
  rw [mul_one,mul_assoc (k:ℂ)] at ha
  exact ha

lemma slope_deriv (hf : HasDerivAt f (g x) x) (hg : HasDerivAt g (h x) x) (k : ℕ) :
    HasDerivAt (slope k f g) (acceleration k f g h x) x :=
  ((power_deriv hf (k-1)).const_mul (k:ℂ)).add (power_deriv hg k)

def bill (k : ℕ) (B C : ℝ) := ‖(k:ℂ)‖ * B + C

lemma Trace.slope (hf : Trace n f B) (hg : Trace n g C) (hk : k ≤ n) :
    Damped (MixedSlicing.slope k f g) (bill k B C) :=
  ((hf.bound _ (by omega : k-1 ≤ n)).scale k).add (hg.bound k hk)

lemma Trace.second (hf : Trace n f B) (hg : Trace n g C) (hh : Trace n h D) (hk : k ≤ n) :
    Damped (acceleration k f g h) (bill k (bill (k-1) B C) (bill k C D)) :=
  ((hf.slope hg (by omega : k-1 ≤ n)).scale k).add (hg.slope hh hk)

end TruthMines.MixedSlicing
