module

public import TruthMines.Results.Zolotarev.Jets

/-!
# Finite differences and stable extrapolation to zero
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.Zolotarev

open TruthMines.EvenSlicing TruthMines.Core.MeasureTheory.OrthogonalHaar TruthMines.MomentSlicing
open scoped InnerProductSpace
open scoped FourierTransform SchwartzMap
open TruthMines.CramerWold
open TruthMines.Core.Analysis.TransportDual TruthMines.WeakSlicing TruthMines.Core.Analysis.FourierTransport
open Finset
open scoped ContDiff

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {p n : ℕ} {f : E → ℝ} {L : ℝ}

lemma Smooth.step (h : Smooth f (n+1) L) (v : E) :
    Smooth (fun x => f (x + v) - f x) n (L * ‖v‖) := by
  have hc : ContDiff ℝ ∞ (fun x => f (x + v)) :=
    h.regular.comp (contDiff_id.add contDiff_const)
  refine ⟨hc.sub h.regular,fun x => ?_⟩
  change ‖iteratedFDeriv ℝ n ((fun x => f (x + v)) - f) x‖ ≤ _
  rw [iteratedFDeriv_sub (hc.of_le (by simp)) (h.regular.of_le (by simp)),Pi.sub_apply,
    iteratedFDeriv_comp_add_right]
  have hd : Differentiable ℝ (iteratedFDeriv ℝ n f) :=
    h.regular.differentiable_iteratedFDeriv (mod_cast ENat.natCast_lt_top n)
  have he (y : E) : ‖fderiv ℝ (iteratedFDeriv ℝ n f) y‖ ≤ L := by
    rw [norm_fderiv_iteratedFDeriv]
    exact h.bound y
  simpa only [add_sub_cancel_left] using (convex_univ (𝕜 := ℝ) (E := E)).norm_image_sub_le_of_norm_fderiv_le
    (fun y _ => hd y) (fun y _ => he y) (mem_univ x) (mem_univ (x+v))

def diff (u : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, k => u k
  | n+1, k => diff u n (k+1) - diff u n k

lemma diff_step (u : ℕ → ℝ) (n k : ℕ) :
    diff u (n+1) k = diff (fun j => u (j+1) - u j) n k := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih => rw [diff,ih,ih]; rfl

theorem Smooth.difference (h : Smooth f p L) (x v : E) (k : ℕ) :
    |diff (fun j => f (x + (j:ℝ) • v)) p k| ≤ L * ‖v‖^p := by
  induction p generalizing f L with
  | zero =>
    simpa [diff,norm_iteratedFDeriv_zero] using h.bound (x + (k:ℝ) • v)
  | succ n ih =>
    rw [diff_step]
    simpa only [Nat.cast_add,Nat.cast_one,add_smul,one_smul,add_assoc,pow_succ',
      mul_assoc] using ih (h.step v)

variable {u : ℕ → ℝ} {B : ℝ}

lemma diff_le (k : ℕ) (h : ∀ j ∈ Finset.Icc k (k+n), |u j| ≤ B) :
    |diff u n k| ≤ 2^n * B := by
  induction n generalizing k with
  | zero => simpa [diff] using h k (by simp)
  | succ n ih =>
    rw [diff]
    refine (abs_sub _ _).trans ((add_le_add (ih (k+1) ?_) (ih k ?_)).trans_eq ?_)
    case refine_3 => ring
    all_goals
      intro j hj
      apply h
      simp only [Finset.mem_Icc] at *
      omega

/-- Bounded differences of order `p` and values on the integer interval
`[p,2p]` control the extrapolation error with exponential cost in `p`. -/
theorem extrapolate (hB : 0 ≤ B)
    (hval : ∀ j ∈ Finset.Icc p (2*p), |u j| ≤ B)
    (hdiff : ∀ k ≤ p, |diff u p k| ≤ B) :
    |u 0| ≤ 8^p * B := by
  have he (n k : ℕ) (hn : n ≤ p) (hk : k ≤ p) :
      |diff u n k| ≤ 2^(p-n+(p-k)) * (2^p * B) := by
    induction m : p-n+(p-k) using Nat.strong_induction_on generalizing n k
    rename_i m he
    by_cases h : n = p
    · subst n
      exact (hdiff k hk).trans ((le_mul_of_one_le_left hB (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))).trans
        (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))))
    by_cases h' : k = p
    · subst k
      refine (diff_le p (n := n) (B := B) ?_).trans ?_
      · intro j hj
        apply hval
        simp only [Finset.mem_Icc] at *
        omega
      refine (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hn) hB).trans ?_
      exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))
    have ha := he (p-n+(p-(k+1))) (by omega) n (k+1) hn (by omega) rfl
    have hb := he (p-(n+1)+(p-k)) (by omega) (n+1) k (by omega) hk rfl
    subst m
    have hc : diff u n k = diff u n (k+1) - diff u (n+1) k := by rw [diff]; ring
    rw [hc]
    refine (abs_sub _ _).trans ((add_le_add ha hb).trans_eq ?_)
    rw [show p-n+(p-k) = p-n+(p-(k+1))+1 by omega,
      show p-(n+1)+(p-k) = p-n+(p-(k+1)) by omega,pow_succ]
    ring
  have hh := he 0 0 (Nat.zero_le p) (Nat.zero_le p)
  simpa only [diff,Nat.sub_zero,pow_add,← mul_assoc,← mul_pow,show (2:ℝ)*2*2=8 by norm_num] using hh

end TruthMines.Zolotarev
