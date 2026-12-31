module

public import TruthMines.Results.MixedSlicing.Wave
public import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Differentiating a half-line transform in physical space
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
variable {f g h : ℝ → ℂ} {F G : 𝓢(Space d,ℂ)} {C D : ℝ}

lemma Damped.osc_cont (hf : Damped f B) : Continuous (MixedSlicing.osc f) :=
  continuous_of_dominated (F := fun s t => f t * MixedSlicing.wave s t) (μ := volume.restrict (Set.Ioi 0))
    (fun s => (hf.wave s).cont.aestronglyMeasurable)
    (fun s => ae_of_all _ (hf.wave s).bound) (shade_int.const_mul B).integrableOn
    (ae_of_all _ fun t => by unfold MixedSlicing.wave; fun_prop)

lemma Damped.osc_deriv (hf : Damped f B) (hg : Damped g C) (h : ∀ t, g t = f t * frequency t)
    (s : ℝ) : HasDerivAt (MixedSlicing.osc f) (MixedSlicing.osc g s) s := by
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun s t => f t * MixedSlicing.wave s t)
    (F' := fun s t => g t * MixedSlicing.wave s t)
    (μ := volume.restrict (Set.Ioi 0)) (x₀ := s) univ_mem
    (Eventually.of_forall fun x => (hf.wave x).cont.aestronglyMeasurable)
    (hf.wave s).int.integrableOn (hg.wave s).cont.aestronglyMeasurable
    (ae_of_all _ fun t x _ => (hg.wave x).bound t) (shade_int.const_mul C).integrableOn
    (ae_of_all _ fun t x _ => ?_)).2
  simp_rw [h t,wave_comm _ t]
  rw [mul_right_comm (f t),mul_assoc]
  exact (wave_deriv t x).const_mul _

def ridge (F : 𝓢(Space d,ℂ)) (e : Space d) :=
  osc (weightedRay (d-1) (along F e))

def ridgeGrad (F : 𝓢(Space d,ℂ)) (e : Space d) (s : ℝ) :=
  frequency 1 * osc (weightedRay d (along F e)) s

lemma ridge_deriv (hd : 1 ≤ d) (he : ‖e‖ = 1) (F : 𝓢(Space d,ℂ)) (s : ℝ) :
    HasDerivAt (ridge F e) (ridgeGrad F e s) s := by
  obtain ⟨B,C,D,h⟩ := traces F d
  have ha := (h e he).1
  have hh (t : ℝ) :
      frequency 1 * weightedRay d (along F e) t =
        weightedRay (d-1) (along F e) t * frequency t := by
    unfold frequency weightedRay
    rw [show (t:ℂ)^d = (t:ℂ)^(d-1) * (t:ℂ) by rw [← pow_succ,Nat.sub_add_cancel hd]]
    push_cast
    ring
  have hi := (ha.bound _ (Nat.sub_le d 1)).osc_deriv
    ((ha.bound d le_rfl).scale (frequency 1)) hh s
  simpa only [ridge,ridgeGrad,osc,mul_assoc,integral_const_mul] using hi

lemma ridge_cont (he : ‖e‖ = 1) (F : 𝓢(Space d,ℂ)) : Continuous (ridge F e) := by
  obtain ⟨B,C,D,h⟩ := traces F d
  exact ((h e he).1.bound (d-1) (Nat.sub_le ..)).osc_cont

lemma ridgeGrad_cont (he : ‖e‖ = 1) (F : 𝓢(Space d,ℂ)) : Continuous (ridgeGrad F e) := by
  obtain ⟨B,C,D,h⟩ := traces F d
  exact continuous_const.mul ((h e he).1.bound d le_rfl).osc_cont

end TruthMines.MixedSlicing
