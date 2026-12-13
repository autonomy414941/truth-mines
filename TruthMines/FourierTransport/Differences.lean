module

public import TruthMines.FourierTransport.Boxes
public import TruthMines.FourierTransport.Alignment

/-!
# Finite differences with geometrically increasing steps
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.FourierTransport

open TruthMines.EvenSlicing TruthMines.Core.OrthogonalHaar TruthMines.MomentSlicing
open scoped InnerProductSpace
open scoped FourierTransform SchwartzMap
open TruthMines.CramerWold

open TruthMines.Core.ProbabilityMixtures

namespace Sharp

variable {d : ℕ} {h : ℝ}

lemma wave_estimate (v ξ : Space d) :
    ‖1 - Complex.exp (↑⟪v,ξ⟫ * Complex.I)‖ ≤ ‖v‖ * ‖ξ‖ := by
  rw [norm_sub_rev,mul_comm _ Complex.I]
  simpa only [Real.norm_eq_abs] using
    (Real.norm_exp_I_mul_ofReal_sub_one_le (x := ⟪v,ξ⟫)).trans
      (by rw [Real.norm_eq_abs]; exact abs_real_inner_le_norm v ξ)

lemma next_order (P : Pair d) (v ξ : Space d) :
    ‖(attach P P.flip v).diff ξ‖ ≤ ‖P.diff ξ‖ * (‖v‖ * ‖ξ‖) := by
  have he : (attach P P.flip v).diff ξ =
      P.diff ξ * (1 - Complex.exp (↑⟪v,ξ⟫ * Complex.I))/2 := by
    rw [attach_diff,flip_diff]
    ring
  rw [he,norm_div,Complex.norm_ofNat,norm_mul]
  exact (div_le_self (by positivity) (by norm_num)).trans
    (mul_le_mul_of_nonneg_left (wave_estimate v ξ) (norm_nonneg _))

variable (d : ℕ) [NeZero d]

theorem differences (hh : 0 < h) (k : ℕ) :
    ∃ P : Pair d, Aligned P h ∧ Good P h (fun _ => 2^(k+1) * h) ∧
      ∀ ξ, ‖P.diff ξ‖ ≤ (2^(k+1) * h * ‖ξ‖)^(k+1) := by
  induction k with
  | zero =>
    let v := step (fun _ => h) (0:Fin d)
    have hv : ‖v‖ = h := by simp [v,step,abs_of_pos hh]
    refine ⟨⟨atom 0,atom v⟩,aligned_atom hv,⟨?_,?_,?_⟩,?_⟩
    · intro x hx i
      obtain rfl : x = 0 := hx
      simp
      linarith
    · intro x hx i
      obtain rfl : x = v := hx
      by_cases hi : i = 0
      · subst i
        simp [step,v,hh.le,two_mul]
      simp [v,step,EuclideanSpace.single,hi]
      linarith
    · intro x hx y hy
      obtain rfl : x = 0 := hx
      obtain rfl : y = v := hy
      simp [hv]
    intro ξ
    simp only [Pair.diff,atom,charFun_dirac,inner_zero_left,Complex.ofReal_zero,zero_mul,
      Complex.exp_zero,Nat.zero_add,pow_one]
    refine (wave_estimate _ _).trans ?_
    rw [hv]
    nlinarith [norm_nonneg ξ]
  | succ k ih =>
    obtain ⟨P,hm,hP,hF⟩ := ih
    let R : ℝ := 2^(k+1) * h
    let b : Fin d → ℝ := fun _ => R
    let i : Fin d := 0
    have hr : 0 < R := by unfold R; positivity
    have he : 2^(k+1+1)*h = 2*R := by unfold R; rw [pow_succ]; ring
    rw [he]
    refine ⟨attach P P.flip (step b i),hm.attach hm.flip _, (hP.attach hP.flip hh.le i).mono ?_,?_⟩
    · intro j
      change expand b i j ≤ 2*R
      unfold expand b
      split <;> linarith
    intro ξ
    refine (next_order P _ _).trans ?_
    rw [show ‖step b i‖ = R by simp [step,b,abs_of_pos hr],pow_succ _ (k+1)]
    have hk : R * ‖ξ‖ ≤ 2*R*‖ξ‖ := by nlinarith [norm_nonneg ξ]
    exact mul_le_mul ((hF ξ).trans (pow_le_pow_left₀ (by positivity) hk _)) hk
      (by positivity) (by positivity)

end Sharp

end TruthMines.FourierTransport
