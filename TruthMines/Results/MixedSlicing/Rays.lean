module

public import TruthMines.Results.MixedSlicing.Decay

/-!
# Schwartz functions and their first two derivatives on all unit rays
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

def along (F : 𝓢(Space d,ℂ)) (e : Space d) (x : ℝ) := F (x • e)

def first (F : 𝓢(Space d,ℂ)) (e : Space d) (x : ℝ) := fderiv ℝ F (x • e) e

def second (F : 𝓢(Space d,ℂ)) (e : Space d) (x : ℝ) :=
  fderiv ℝ (fderiv ℝ F) (x • e) e e

lemma majorant {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : 𝓢(Space d,E)) (n : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {e : Space d}, ‖e‖ = 1 → ∀ {k : ℕ}, k ≤ n → ∀ x : ℝ,
      |x|^k * ‖F (x • e)‖ ≤ B * shade x := by
  let C := (2:ℝ)^(n+2) *
    (Finset.Iic (n+2,0)).sup (fun m => SchwartzMap.seminorm ℝ m.1 m.2) F
  have hc (ξ : Space d) : (1+‖ξ‖)^(n+2) * ‖F ξ‖ ≤ C := by
    simpa [C] using SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ)
      (m := (n+2,0)) (k := n+2) (n := 0) le_rfl le_rfl F ξ
  refine ⟨C,(show 0 ≤ (1+‖(0:Space d)‖)^(n+2) * ‖F 0‖ by positivity).trans
    (hc 0),fun {e} he k hk x => ?_⟩
  have hh := hc (x • e)
  rw [norm_smul,he,Real.norm_eq_abs,mul_one,pow_add,mul_right_comm] at hh
  rw [shade,← div_eq_mul_inv,le_div_iff₀ (by positivity)]
  have hw : |x|^k ≤ (1+|x|)^n :=
    (pow_le_pow_left₀ (abs_nonneg _) (le_add_of_nonneg_left zero_le_one) k).trans
      (pow_le_pow_right₀ (le_add_of_nonneg_right (abs_nonneg _)) hk)
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hw (norm_nonneg _))
    (sq_nonneg _)).trans hh

def weightedRay (k : ℕ) (f : ℝ → ℂ) (x : ℝ) := (x : ℂ)^k * f x

structure Trace (n : ℕ) (f : ℝ → ℂ) (B : ℝ) : Prop where
  bound : ∀ k ≤ n, Damped (weightedRay k f) B

lemma trace_of {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : 𝓢(Space d,E)) (n : ℕ) (f : Space d → ℝ → ℂ)
    (hc : ∀ e, Continuous (f e))
    (hb : ∀ e, ‖e‖ = 1 → ∀ x, ‖f e x‖ ≤ ‖F (x • e)‖) :
    ∃ B : ℝ, ∀ e, ‖e‖ = 1 → Trace n (f e) B := by
  obtain ⟨B,hB,h⟩ := majorant F n
  refine ⟨B,fun e he => ⟨fun k hk =>
    ⟨(Complex.continuous_ofReal.pow _).mul (hc e),hB,fun x => ?_⟩⟩⟩
  rw [weightedRay,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left (hb e he x) (by positivity)).trans (h he hk x)

lemma traces (F : 𝓢(Space d,ℂ)) (n : ℕ) :
    ∃ B C D : ℝ, ∀ e, ‖e‖ = 1 →
      Trace n (along F e) B ∧ Trace n (first F e) C ∧ Trace n (second F e) D := by
  let G := SchwartzMap.fderivCLM ℝ _ _ F
  let H := SchwartzMap.fderivCLM ℝ _ _ G
  obtain ⟨B,hB⟩ := trace_of F n (along F) (fun e => by unfold along; fun_prop)
    (fun e _ x => le_rfl)
  obtain ⟨C,hC⟩ := trace_of G n (first F) (fun e => by
    change Continuous (fun x : ℝ => G (x • e) e)
    fun_prop) (fun e he x => by
      change ‖G (x • e) e‖ ≤ _
      simpa only [he,mul_one] using (G (x • e)).le_opNorm e)
  obtain ⟨D,hD⟩ := trace_of H n (second F) (fun e => by
    change Continuous (fun x : ℝ => H (x • e) e e)
    fun_prop) (fun e he x => by
      refine ((H (x • e) e).le_opNorm e).trans ?_
      rw [he,mul_one]
      simpa only [he,mul_one] using (H (x • e)).le_opNorm e)
  exact ⟨B,C,D,fun e he => ⟨hB e he,hC e he,hD e he⟩⟩

end TruthMines.MixedSlicing
