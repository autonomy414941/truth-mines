module

public import TruthMines.Results.Composition.Collision

/-!
# Translation averaging of the prefix Fourier moment
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.Composition

open Finset Function Real
open scoped Classical

open EvenSums TruthMines.Core.InformationTheory.SubsetSum

variable {A : Type} {q n s : ℕ}

section

variable [NeZero q]

theorem balanced_add (v : Tuple s (Fin q)) (d : Fin q) :
    balanced (fun j ↦ v j + d) ↔ balanced v := by
  constructor
  · intro h
    funext c
    simpa only [half,tally,add_left_inj] using! congrFun h (c+d)
  · intro h
    funext c
    obtain ⟨z,rfl⟩ := (Equiv.addRight d).surjective c
    change tally _ (z+d) = tally _ (z+d)
    simpa only [half,tally,add_left_inj] using! congrFun h z

variable [Fintype A]

theorem shift_energy (s : ℕ) (f : A → Column q n) (m : Column q n) :
    energy s (expand (fun x ↦ f x + m)) = energy s (expand f) := by
  simp only [energy,hits,match_iff,Pi.add_apply,balanced_add]

theorem shift_amp (f : A → Column q n) (t : Points s (n*q)) :
    ∑ m : Column q n, amp (expand (fun x ↦ f x + m)) t =
      (Fintype.card A : ℂ) * amp (expand (id : Column q n → Column q n)) t := by
  unfold amp
  rw [sum_comm]
  have he (x : A) : ∑ m : Column q n, char (expand (fun y ↦ f y + m) x) t =
      ∑ m : Column q n, char (expand id m) t :=
    Equiv.sum_comp (Equiv.addLeft (f x)) (fun m ↦ char (expand id m) t)
  simp_rw [he,sum_const,card_univ,nsmul_eq_mul]

end

theorem prefix_bound [Fintype A] (hq : 2 ≤ q) (s : ℕ) (f : A → Column q n) :
    (Fintype.card A : ℝ)^(2*s) ≤ inverseChance q s ^ n * energy s (expand f) := by
  let _ : NeZero q := ⟨by omega⟩
  let N := (Fintype.card (Column q n) : ℝ)
  have hn : N = (q:ℝ)^n := by simp [N,Column]
  have hp : 0 < N := by rw [hn]; exact pow_pos (Nat.cast_pos.mpr (by omega)) n
  have hc := ties_pos hq s
  have hj := sum_le_sum (s := (univ : Finset (Points s (n*q)))) (fun t _ ↦
    moment_jensen (fun m : Column q n ↦ amp (expand (fun x ↦ f x + m)) t) (2*s))
  rw [← mul_sum, ← mul_sum,sum_comm (s := univ) (t := (univ : Finset (Column q n)))
    (f := fun t m ↦ ‖amp (expand (fun x ↦ f x + m)) t‖^(2*s))] at hj
  simp_rw [shift_amp,norm_mul,Complex.norm_natCast,mul_pow,← mul_sum,← fourier,shift_energy,
    uniform_energy,sum_const,card_univ,nsmul_eq_mul] at hj
  have he : N * ((Fintype.card A : ℝ)^(2*s) * (volume s (n*q) * ((ties q s).card : ℝ)^n)) ≤
      N * (N^(2*s) * (volume s (n*q) * energy s (expand f))) :=
    hj.trans_eq (mul_left_comm _ _ _)
  have hh := le_of_mul_le_mul_left he hp
  rw [hn, ← pow_mul, Nat.mul_comm n (2*s), pow_mul (q:ℝ) (2*s) n] at hh
  apply le_of_mul_le_mul_left _ (volume_pos s (n*q))
  unfold inverseChance
  rw [div_pow, div_mul_eq_mul_div, mul_div_assoc', le_div_iff₀ (pow_pos hc n)]
  linarith

end TruthMines.Results.Composition
