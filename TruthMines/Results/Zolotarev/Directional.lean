module

public import TruthMines.Results.Zolotarev.Jets
public import TruthMines.Results.CramerWold.Smoothing

/-!
# Plancherel estimates using directional derivatives
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.Zolotarev

open TruthMines.EvenSlicing TruthMines.Core.Analysis.SlicedTransport TruthMines.Core.MeasureTheory.OrthogonalHaar TruthMines.MomentSlicing
open scoped InnerProductSpace
open scoped FourierTransform SchwartzMap
open TruthMines.CramerWold
open TruthMines.Core.Analysis.TransportDual TruthMines.WeakSlicing
open Finset
open scoped ContDiff

open LineDeriv

variable {d n : ℕ} {R L : ℝ} {v : Space d}

def repeatDeriv (v : Space d) (f : 𝓢(Space d, ℂ)) : ℕ → 𝓢(Space d, ℂ)
  | 0 => f
  | n+1 => ∂_{v} (repeatDeriv v f n)

lemma repeat_succ (v : Space d) (f : 𝓢(Space d, ℂ)) (n : ℕ) :
    repeatDeriv v f (n+1) = repeatDeriv v (∂_{v} f) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [repeatDeriv,ih]; rfl

lemma repeat_bound (f : 𝓢(Space d, ℂ)) (hv : ‖v‖ ≤ 1) (n : ℕ) (x : Space d) :
    ‖repeatDeriv v f n x‖ ≤ ‖iteratedFDeriv ℝ n f x‖ := by
  induction n generalizing f with
  | zero => rw [norm_iteratedFDeriv_zero,repeatDeriv]
  | succ n ih =>
    rw [repeat_succ]
    refine (ih _).trans ?_
    have he : ⇑(∂_{v} f : 𝓢(Space d, ℂ)) = fun y => fderiv ℝ (⇑f) y v :=
      funext (SchwartzMap.lineDerivOp_apply_eq_fderiv v f)
    rw [he,← norm_iteratedFDeriv_fderiv]
    have hc : ContDiff ℝ ∞ (fderiv ℝ (⇑f)) := (f.smooth ⊤).fderiv_right (by simp)
    exact (norm_iteratedFDeriv_clm_apply_const hc.contDiffAt (by simp)).trans
      (mul_le_of_le_one_left (norm_nonneg _) hv)

lemma repeat_support (f : 𝓢(Space d, ℂ)) (hs : ∀ x, R < ‖x‖ → f x = 0)
    (v : Space d) (n : ℕ) (x : Space d) (hx : R < ‖x‖) : repeatDeriv v f n x = 0 := by
  induction n generalizing x with
  | zero => exact hs x hx
  | succ n ih =>
    rw [repeatDeriv,SchwartzMap.lineDerivOp_apply_eq_fderiv]
    have he : ⇑(repeatDeriv v f n) =ᶠ[𝓝 x] fun _ => 0 :=
      (continuous_norm.continuousAt.eventually (lt_mem_nhds hx)).mono (fun y hy => ih y hy)
    simp [he.fderiv_eq (𝕜 := ℝ)]

def ray (f : 𝓢(Space d, ℂ)) (n : ℕ) (v ξ : Space d) :=
  ((2 * π * |⟪ξ,v⟫|)^n * ‖𝓕 f ξ‖)^2

lemma ray_eq (f : 𝓢(Space d, ℂ)) (v : Space d) (n : ℕ) (ξ : Space d) :
    ray f n v ξ = ‖𝓕 (repeatDeriv v f n) ξ‖^2 := by
  unfold ray
  congr 1
  induction n with
  | zero => simp [repeatDeriv]
  | succ n ih =>
    have hi : Function.HasTemperateGrowth (inner ℝ · v) := by fun_prop
    rw [repeatDeriv,SchwartzMap.fourier_lineDerivOp_eq,smul_apply,
      SchwartzMap.smulLeftCLM_apply_apply hi,pow_succ',mul_assoc,ih]
    simp only [norm_smul,norm_mul,Complex.norm_real,Complex.norm_I,Complex.norm_ofNat,
      Real.norm_of_nonneg Real.pi_pos.le,Real.norm_eq_abs]
    ring

lemma ray_int (f : 𝓢(Space d, ℂ)) (n : ℕ) (v : Space d) : Integrable (ray f n v) := by
  exact (square_int (𝓕 (repeatDeriv v f n))).congr (ae_of_all _ fun ξ => (ray_eq ..).symm)

lemma ray_bound {f : Space d → ℝ} (h : Smooth f n L) (hR : 0 < R)
    (hs : vanishes f R) (hv : ‖v‖ ≤ 1) :
    (∫ ξ, ray (pack (supp hs) h.regular) n v ξ) ≤ L^2 * ((2*R)^d * unitVolume (Space d)) := by
  simp_rw [ray_eq]
  rw [SchwartzMap.integral_norm_sq_fourier]
  apply compact_sq _ hR
  · intro x
    refine (repeat_bound _ hv n x).trans ?_
    refine (Complex.ofRealCLM.norm_iteratedFDeriv_comp_left h.regular.contDiffAt (by simp :
      (n:WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))).trans ?_
    refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans (h.bound x)
    exact Complex.ofRealCLM.opNorm_le_bound zero_le_one (fun z => by simp)
  exact repeat_support _ (fun x hx => by simp [hs x hx]) v n

end TruthMines.Zolotarev
