module

public import TruthMines.Core.InformationTheory.DeletionChannel.Trace

/-!
# One lattice step of binomial smoothing
-/

@[expose] public section

namespace TruthMines.Results.AverageTrace

noncomputable section

open TruthMines.Core.InformationTheory.FiniteExperiment TruthMines.Core.InformationTheory.DeletionChannel.Trace Finset Real

variable {n : ℕ} (p : Parameter)

lemma size_bias (n : ℕ) (g : ℕ → ℝ) :
    (bin p (n+1)).E (fun i => (i:ℝ) * g i) =
      ((n:ℝ)+1) * rate p * (bin p n).E (fun i => g (i+1)) := by
  induction n generalizing g with
  | zero => simp [bin_step,bin_zero]
  | succ n ih =>
    rw [bin_step, ih]
    simp only [Nat.cast_add,Nat.cast_one,add_mul,one_mul,Experiment.add]
    rw [ih (fun i => g (i+1)),bin_step]
    ring

def variance (n : ℕ) := ((n:ℝ)+1) * rate p * p.d

lemma variance_pos (n : ℕ) : 0 < variance p n :=
  mul_pos (mul_pos (by positivity) (rate_pos p)) p.pos

/-- A discrete integration by parts identity. -/
lemma bin_score (n : ℕ) (g : ℕ → ℝ) :
    (bin p (n+1)).E (fun i => ((i:ℝ) - ((n:ℝ)+1)*rate p) * g i) =
      variance p n * ((bin p n).E (fun i => g (i+1)) - (bin p n).E g) := by
  simp only [sub_mul,Experiment.sub,Experiment.mul]
  rw [size_bias,bin_step p n g]
  unfold variance rate
  ring

lemma bin_variance (n : ℕ) :
    (bin p (n+1)).E (fun i => ((i:ℝ) - ((n:ℝ)+1)*rate p)^2) = variance p n := by
  simp only [sq]
  rw [bin_score, ← Experiment.sub]
  simp only [Nat.cast_add, Nat.cast_one, sub_sub_sub_cancel_right,
    add_sub_cancel_left,Experiment.point_const,mul_one]

lemma abs_integral {α : Type} (P : Experiment α) (f : α → ℝ) :
    |P.E f| ≤ P.E (fun x => |f x|) := by
  refine abs_le.mpr ⟨?_,P.mono fun _ => le_abs_self _⟩
  rw [← eneg]
  exact P.mono fun _ => neg_abs_le _

/-- Smoothing of a bounded test by independent retention counts. Only the values
on the support enlarged by one lattice site need to be bounded. -/
lemma smooth_one {R a : ℝ} (hR : 0 ≤ R) (ha : 0 ≤ a)
    (hv : 4 * R^2 ≤ variance p n) (g : ℕ → ℝ) (hg : ∀ i ≤ n+1, |g i| ≤ a) :
    2 * R * |(bin p n).E (fun i => g (i+1)) - (bin p n).E g| ≤ a := by
  let X := fun i : ℕ => (i:ℝ) - ((n:ℝ)+1)*rate p
  let P := bin p (n+1)
  have he : 4 * R * P.E (fun i => |X i|) ≤ 2 * variance p n := by
    calc
      _ = P.E (fun i => 4 * R * |X i|) := (P.mul _ _).symm
      _ ≤ P.E (fun i => (X i)^2 + 4*R^2) := P.mono fun i => by
        nlinarith [sq_nonneg (|X i| - 2*R),sq_abs (X i)]
      _ ≤ _ := by
        rw [P.add,P.const,show P.E (fun i => X i ^ 2) = variance p n from bin_variance p n]
        linarith
  have hb : |P.E (fun i => X i * g i)| ≤ P.E (fun i => |X i|) * a := by
    refine (abs_integral _ _).trans ?_
    rw [← emul_right]
    apply P.mono_mass
    intro i hi
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hg _ (bin_le hi)) (abs_nonneg _)
  unfold P X at hb
  rw [bin_score,abs_mul,abs_of_pos (variance_pos p n)] at hb
  apply le_of_mul_le_mul_left _ (show 0 < 2 * variance p n by have := variance_pos p n; positivity)
  unfold P X at he
  linarith only [mul_le_mul_of_nonneg_left hb (show 0 ≤ 4 * R by positivity),
    mul_le_mul_of_nonneg_right he ha]

end

end TruthMines.Results.AverageTrace
