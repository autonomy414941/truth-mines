module

public import TruthMines.Results.MixedSlicing.Uniform

/-!
# Integrable majorants for radial square energies
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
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

lemma roots {X : Type*} [MeasurableSpace X] {μ : Measure X} {u v : X → ℝ}
    (hu : ∀ x, 0 ≤ u x) (hv : ∀ x, 0 ≤ v x) (hi : Integrable u μ) (hj : Integrable v μ) :
    Integrable (fun x => √(u x) * √(v x)) μ ∧
    (∫ x, √(u x) * √(v x) ∂μ) ≤ √(∫ x, u x ∂μ) * √(∫ x, v x ∂μ) := by
  have two {w : X → ℝ} (hw : ∀ x, 0 ≤ w x) (hk : Integrable w μ) :
      MemLp (fun x => √(w x)) 2 μ := by
    refine (memLp_two_iff_integrable_sq_norm
      (continuous_sqrt.comp_aestronglyMeasurable hk.aestronglyMeasurable)).mpr ?_
    simpa only [Real.norm_eq_abs,sq_abs,Real.sq_sqrt (hw _)] using hk
  refine ⟨(two hu hi).integrable_mul (two hv hj),?_⟩
  have he := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (f := fun x => √(u x)) (g := fun x => √(v x)) (ae_of_all _ fun _ => sqrt_nonneg _)
    (ae_of_all _ fun _ => sqrt_nonneg _) (by simpa using two hu hi) (by simpa using two hv hj)
  simpa only [← Real.sqrt_eq_rpow,Real.rpow_two,Real.sq_sqrt (hu _),Real.sq_sqrt (hv _)] using he

def rayPower (k : ℕ) (F : 𝓢(Space d,ℂ)) (e : Space d) (t : ℝ) :=
  |t|^k * ‖F (t • e)‖^2

def rayEnergy (k : ℕ) (F : 𝓢(Space d,ℂ)) (e : Space d) :=
  ∫ t in Set.Ioi (0 : ℝ), rayPower k F e t

lemma rayPower_nn (k : ℕ) (F : 𝓢(Space d,ℂ)) (e : Space d) (t : ℝ) :
    0 ≤ rayPower k F e t := by unfold rayPower; positivity

lemma rayEnergy_nn (k : ℕ) (F : 𝓢(Space d,ℂ)) (e : Space d) : 0 ≤ rayEnergy k F e :=
  integral_nonneg (rayPower_nn k F e)

lemma rayPower_bound (k : ℕ) (F : 𝓢(Space d,ℂ)) :
    ∃ B, 0 ≤ B ∧ ∀ {e}, ‖e‖ = 1 → ∀ t, rayPower k F e t ≤ B * shade t := by
  obtain ⟨B,hB,h⟩ := majorant F k
  refine ⟨B^2,sq_nonneg _,fun {e} he t => ?_⟩
  have h0 := h he (Nat.zero_le k) t
  rw [pow_zero,one_mul] at h0
  have hf := h0.trans (mul_le_of_le_one_right hB (shade_le t))
  rw [rayPower,sq,sq,← mul_assoc,mul_right_comm B]
  exact mul_le_mul (h he (le_refl k) t) hf (norm_nonneg _) (mul_nonneg hB (shade_pos _).le)

lemma rayPower_int (k : ℕ) (F : 𝓢(Space d,ℂ)) (he : ‖e‖ = 1) :
    IntegrableOn (rayPower k F e) (Set.Ioi 0) := by
  obtain ⟨B,_,h⟩ := rayPower_bound k F
  refine ((shade_int.const_mul B).mono' (by unfold rayPower; fun_prop)
    (ae_of_all _ fun t => ?_)).integrableOn
  rw [Real.norm_of_nonneg (rayPower_nn ..)]
  exact h he t

lemma rayEnergy_bound (k : ℕ) (F : 𝓢(Space d,ℂ)) :
    ∃ B, ∀ {e}, ‖e‖ = 1 → rayEnergy k F e ≤ B := by
  obtain ⟨B,hB,h⟩ := rayPower_bound k F
  exact ⟨B * shadeMass, fun {e} he =>
    (integral_mono (rayPower_int k F he) (shade_int.const_mul B).integrableOn (h he)).trans
      ((setIntegral_le_integral (shade_int.const_mul B)
        (ae_of_all _ fun t => mul_nonneg hB (shade_pos t).le)).trans_eq (integral_const_mul _ _))⟩

end TruthMines.MixedSlicing
