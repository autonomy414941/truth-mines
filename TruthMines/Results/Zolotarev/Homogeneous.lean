module

public import TruthMines.Results.Zolotarev.Symmetry
public import Mathlib.Analysis.Calculus.ContDiff.CPolynomial

/-!
# Extracting a prescribed jet by a homogeneous polynomial
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.Zolotarev

open TruthMines.EvenSlicing TruthMines.Core.MeasureTheory.OrthogonalHaar
open TruthMines.MomentSlicing hiding loss
open scoped InnerProductSpace
open scoped FourierTransform SchwartzMap
open TruthMines.CramerWold (gap massBeyond axis)
open TruthMines.Core.Analysis.TransportDual TruthMines.FourierTransport
open Finset
open scoped ContDiff

open TruthMines.WeightedFourier
open TruthMines.SlicingSharpness hiding axis

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {n p : ℕ}

abbrev Tensor (n : ℕ) (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  ContinuousMultilinearMap ℝ (fun _ : Fin n => E) ℝ

def diagonal (T : Tensor n E) (x : E) := T fun _ => x

def Symmetric (T : Tensor n E) : Prop :=
  ∀ v : Fin n → E, ∀ σ : Equiv.Perm (Fin n), T (v ∘ σ) = T v

lemma diagonal_smooth (T : Tensor n E) : ContDiff ℝ ∞ (diagonal T) :=
  (ContinuousMultilinearMap.contDiff T).comp (by fun_prop : ContDiff ℝ ∞ fun x : E => fun _ : Fin n => x)

lemma diagonal_bound (T : Tensor n E) (x : E) : |diagonal T x| ≤ ‖T‖ * ‖x‖^n := by
  simpa [diagonal,Real.norm_eq_abs] using T.le_opNorm (fun _ => x)

lemma diagonal_derivative {T : Tensor n E} (h : Symmetric T) (x : E) :
    iteratedFDeriv ℝ n (diagonal T) x = (n.factorial:ℝ) • T := by
  ext v
  unfold diagonal
  rw [T.iteratedFDeriv_comp_diagonal]
  have he (σ : Equiv.Perm (Fin n)) : T (fun i => v (σ i)) = T v := h v σ
  simp [he,Fintype.card_perm]

lemma diagonal_eq {T S : Tensor n E} (hT : Symmetric T) (hS : Symmetric S)
    (he : diagonal T = diagonal S) : T = S := by
  have hh := diagonal_derivative hT 0
  rw [he,diagonal_derivative hS] at hh
  exact smul_right_injective (Tensor n E) (by positivity : (n.factorial:ℝ) ≠ 0) hh.symm

lemma high {T : Tensor n E} (h : Symmetric T) (hp : n < p) :
    iteratedFDeriv ℝ p (diagonal T) = 0 := by
  induction p, hp using Nat.le_induction with
  | base =>
    rw [iteratedFDeriv_succ_eq_comp_left,show iteratedFDeriv ℝ n (diagonal T) =
      fun _ => (n.factorial:ℝ) • T from funext (diagonal_derivative h)]
    ext x
    simp
  | succ p _ ih =>
    rw [iteratedFDeriv_succ_eq_comp_left,ih]
    ext x
    simp

def coefficient (f : E → ℝ) (n : ℕ) : Tensor n E :=
  (n.factorial:ℝ)⁻¹ • iteratedFDeriv ℝ n f 0

lemma coeff_symmetric {f : E → ℝ} (h : ContDiff ℝ ∞ f) (n : ℕ) :
    Symmetric (coefficient f n) := by
  intro v σ
  simp only [coefficient,smul_apply,symmetric h 0 v σ]

lemma extract {f : E → ℝ} (h : ContDiff ℝ ∞ f) (n : ℕ) :
    iteratedFDeriv ℝ n (diagonal (coefficient f n)) 0 = iteratedFDeriv ℝ n f 0 := by
  rw [diagonal_derivative (coeff_symmetric h n),coefficient,smul_inv_smul₀ (by positivity)]

end TruthMines.Zolotarev
