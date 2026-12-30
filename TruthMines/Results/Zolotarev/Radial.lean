module

public import TruthMines.Results.Zolotarev.Quadratic

/-!
# Radial transition functions with dimension-free estimates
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
open TruthMines.Core.Analysis.TransportDual TruthMines.WeakSlicing TruthMines.FourierTransport
open Finset
open scoped ContDiff

variable {d n p : ℕ} {R P A : ℝ} {x : Space d}

lemma recurrence (hR : 0 < R) (hP : 0 < P) (hA : 0 ≤ A) (hn : (n:ℝ) ≤ P) :
    n * (A * (2*P) * (16*P/R)^(n-1)) * (2 / R^2) +
      (A * (2*P) * (16*P/R)^n) * (4/R) ≤ A * (16*P/R)^(n+1) := by
  let B := 16*P/R
  have hb : 0 < B := by unfold B; positivity
  have eq : (n:ℝ)*B^(n-1) = n*B^n/B := by
    cases n with
    | zero => simp
    | succ k =>
      rw [Nat.add_sub_cancel,pow_succ]
      field_simp
  have he : (n:ℝ)*B^(n-1) ≤ P*B^n/B := by rw [eq]; gcongr
  calc
    _ = (n*B^(n-1)) * (A * (2*P) * (2/R^2)) + (A*(2*P)*B^n)*(4/R) := by
      unfold B; ring
    _ ≤ (P*B^n/B) * (A * (2*P) * (2/R^2)) + (A*(2*P)*B^n)*(4/R) := by gcongr
    _ = A * B^n * (33/4*P/R) := by
      unfold B
      field_simp
      ring
    _ ≤ A * B^n * (16*P/R) := by gcongr; norm_num
    _ = _ := by unfold B; ring

lemma radial_bound {u : ℝ → ℝ} (hu : ContDiff ℝ ∞ u) (hR : 0 < R)
    (hx : ‖x‖ ≤ 2*R) (hP : 0 < P) (hA : 0 ≤ A) (hn : (n:ℝ) ≤ P)
    (hb : ∀ j ≤ n, ∀ t, |iteratedDeriv j u t| ≤ A * (2*P)^j) :
    ‖iteratedFDeriv ℝ n (u ∘ quad R) x‖ ≤ A * (16*P/R)^n := by
  induction n using Nat.strong_induction_on generalizing u A with
  | h n ih =>
    cases n with
    | zero =>
      simpa [norm_iteratedFDeriv_zero] using hb 0 le_rfl (quad R x)
    | succ n =>
      have hd := (contDiff_infty_iff_deriv.mp hu).2
      have hh (i : ℕ) (hi : i ≤ n) :
          ‖iteratedFDeriv ℝ i (deriv u ∘ quad R) x‖ ≤ A * (2*P) * (16*P/R)^i := by
        refine ih i (by omega) hd (by positivity)
          ((Nat.cast_le.mpr (show i ≤ n+1 by omega)).trans hn) ?_
        intro j hj t
        have h := hb (j+1) (by omega) t
        rw [iteratedDeriv_succ',pow_succ',← mul_assoc] at h
        exact h
      rw [← norm_iteratedFDeriv_fderiv,quad_chain hu]
      refine (mul_gradient (hd.comp (quad_smooth R)) hR hx n).trans
        (le_trans ?_ (recurrence hR hP hA (n := n) ((Nat.cast_le.mpr (Nat.le_succ n)).trans hn)))
      gcongr
      · exact hh _ (Nat.sub_le ..)
      · exact hh _ le_rfl

/-- Smooth cutoff on a ball. Bounds up to order `p` depend on the target
order but are uniform in the ambient dimension. -/
structure Cutoff (χ : Space d → ℝ) (p : ℕ) (R : ℝ) : Prop where
  regular : ContDiff ℝ ∞ χ
  unit : ∀ x, |χ x| ≤ 1
  inner : ∀ x, ‖x‖ ≤ R → χ x = 1
  outer : ∀ x, 2*R < ‖x‖ → χ x = 0
  deriv : ∀ i ≤ p, ∀ x, ‖x‖ ≤ 2*R → ‖iteratedFDeriv ℝ i χ x‖ ≤ (16*p/R)^i

lemma cutoff (d : ℕ) (hp : 0 < p) (hR : 0 < R) :
    ∃ χ : Space d → ℝ, Cutoff χ p R := by
  have hp' : 0 < (p:ℝ) := by exact_mod_cast hp
  obtain ⟨u,hu,hb,h₁,h₀⟩ := scalar_window_aux (P := p) (by exact_mod_cast hp) p
  refine ⟨u ∘ quad R,hu.comp (quad_smooth R),?_,?_,?_,?_⟩
  · intro x
    simpa using hb 0 (Nat.zero_le _) (quad R x)
  · intro x hx
    apply h₁ _ (by unfold quad; positivity)
    rw [mul_inv_cancel₀ hp'.ne',quad,inv_mul_eq_div]
    have h := (div_le_one (sq_pos_of_pos hR)).mpr (pow_le_pow_left₀ (norm_nonneg x) hx 2)
    linarith
  · intro x hx
    apply h₀
    rw [quad,inv_mul_eq_div,le_div_iff₀ (sq_pos_of_pos hR)]
    nlinarith
  intro i hi x hx
  simpa only [one_mul] using radial_bound (n := i) hu hR hx hp' zero_le_one
    (Nat.cast_le.mpr hi) (fun j hj t => by simpa using hb j (hj.trans hi) t)

end TruthMines.Zolotarev
