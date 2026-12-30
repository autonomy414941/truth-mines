module

public import TruthMines.Results.Zolotarev.Commutation

/-!
# Symmetry of all derivatives of a smooth map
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

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} {f : E → ℝ}

open Equiv (swap)

private lemma swap0 {E α : Type} [DecidableEq α] {a b c : α} (ha : a ≠ b) (hc : a ≠ c)
    (v : α → E) : v ∘ swap a c = ((v ∘ swap b c) ∘ swap a b) ∘ swap b c := by
  funext i
  simp only [Function.comp_apply]
  congr 1
  symm
  apply Equiv.swap_apply_eq_iff.mpr
  rw [Equiv.swap_apply_def a c, Equiv.swap_apply_def a b]
  simp only [Equiv.swap_apply_eq_iff,Equiv.swap_apply_of_ne_of_ne ha hc,Equiv.swap_apply_left]
  split_ifs <;> simp [Equiv.swap_apply_of_ne_of_ne ha hc]

lemma symmetric_swap (h : ContDiff ℝ ∞ f) (n : ℕ) (x : E) (v : Fin n → E)
    (a b : Fin n) : iteratedFDeriv ℝ n f x (v ∘ swap a b) = iteratedFDeriv ℝ n f x v := by
  induction n generalizing x with
  | zero => exact Fin.elim0 a
  | succ n ih =>
    have ht (w : Fin (n+1) → E) (i j : Fin n) :
        iteratedFDeriv ℝ (n+1) f x (w ∘ swap i.succ j.succ) =
          iteratedFDeriv ℝ (n+1) f x w := by
      have he : Fin.tail (w ∘ swap i.succ j.succ) = Fin.tail w ∘ swap i j := by
        funext k
        simp only [Fin.tail,Function.comp_apply,Equiv.swap_apply_def,Fin.succ_inj]
        split_ifs <;> rfl
      rw [head h,head h,he,Function.comp_apply,Equiv.swap_apply_of_ne_of_ne
        (Fin.succ_ne_zero i).symm (Fin.succ_ne_zero j).symm]
      simp_rw [ih]
    have hz (j : Fin n) : iteratedFDeriv ℝ (n+1) f x (v ∘ swap 0 j.succ) =
        iteratedFDeriv ℝ (n+1) f x v := by
      cases n with
      | zero => exact Fin.elim0 j
      | succ m =>
        rw [swap0 (Fin.succ_ne_zero (0 : Fin (m+1))).symm (Fin.succ_ne_zero j).symm,
          ht,swap_first h,ht]
    cases a using Fin.cases <;> cases b using Fin.cases
    · simp
    · exact hz _
    · rw [Equiv.swap_comm]; exact hz _
    · exact ht _ _ _

lemma symmetric (h : ContDiff ℝ ∞ f) (x : E) (v : Fin n → E) (σ : Equiv.Perm (Fin n)) :
    iteratedFDeriv ℝ n f x (v ∘ σ) = iteratedFDeriv ℝ n f x v := by
  induction σ using Equiv.Perm.swap_induction_on generalizing v with
  | one => rfl
  | swap_mul σ i j _ ih =>
    exact (ih (v ∘ swap i j)).trans (symmetric_swap h n x v i j)

end TruthMines.Zolotarev
