module

public import TruthMines.Results.AverageTrace.Score

/-!
# Forward differences in the size of one binomial population
-/

@[expose] public section

namespace TruthMines.Results.DegreeTrace

noncomputable section

open TruthMines.Core.InformationTheory.FiniteExperiment TruthMines.Core.InformationTheory.DeletionChannel.Trace Finset Real AverageTrace
open TruthMines.Core.InformationTheory.FiniteExperiment.Tests
open scoped Nat

variable {p : Parameter} {i j k l m n N R M r s d t u a b L B : ℕ}
variable {c δ ε E X Y : ℝ} {S T : Finset ℕ} {x y : List ℕ}

def delta : ℕ → (ℕ → ℝ) → ℕ → ℝ
  | 0, f => f
  | r+1, f => fun b => delta r f (b+1) - delta r f b

def kernel (p : Parameter) (B j : ℕ) (g : ℕ → ℝ) :=
  delta j (fun n => (bin p n).E g) B

lemma bin_add (p : Parameter) (L B : ℕ) (g : ℕ → ℝ) :
    (bin p (L+B)).E g = (bin p L).E (fun x => (bin p B).E fun y => g (x+y)) := by
  induction L generalizing g with
  | zero => simp [bin_zero]
  | succ L ih =>
    rw [Nat.succ_add,bin_step,ih,ih,bin_step]
    simp only [Nat.succ_add]

lemma kernel_add (p : Parameter) (L B j : ℕ) (g : ℕ → ℝ) :
    kernel p (L+B) j g = (bin p L).E (fun x => kernel p B j (fun y => g (x+y))) := by
  unfold kernel
  induction j generalizing B with
  | zero => exact bin_add p L B g
  | succ j ih =>
    simp only [delta,Nat.add_assoc,ih,Experiment.sub]

lemma kernel_step (p : Parameter) (L B j : ℕ) (g : ℕ → ℝ) :
    kernel p (L+B) (j+1) g = rate p *
      ((bin p L).E (fun x => kernel p B j (fun y => g (x+1+y))) -
        (bin p L).E (fun x => kernel p B j (fun y => g (x+y)))) := by
  change kernel p (L+B+1) j g - kernel p (L+B) j g = _
  rw [show L+B+1 = L+1+B by omega,kernel_add,kernel_add,bin_step]
  unfold rate
  ring

lemma kernel_sum {α : Type} (p : Parameter) (B j : ℕ) (s : Finset α)
    (g : ℕ → α → ℝ) :
    kernel p B j (fun i => ∑ a ∈ s, g i a) = ∑ a ∈ s, kernel p B j (fun i => g i a) := by
  unfold kernel
  induction j generalizing B with
  | zero => exact Experiment.sum _ _ _
  | succ j ih => simp only [delta,ih,sum_sub_distrib]

lemma kernel_mul (p : Parameter) (B j : ℕ) (g : ℕ → ℝ) (c : ℝ) :
    kernel p B j (fun i => c*g i) = c * kernel p B j g := by
  unfold kernel
  induction j generalizing B with
  | zero => exact Experiment.mul _ _ _
  | succ j ih => simp only [delta,ih,mul_sub]

lemma kernel_sub (p : Parameter) (B j : ℕ) (g h : ℕ → ℝ) :
    kernel p B j (fun i => g i - h i) = kernel p B j g - kernel p B j h := by
  unfold kernel
  induction j generalizing B with
  | zero => exact Experiment.sub _ _ _
  | succ j ih => simp only [delta,ih]; ring

/-- Each increment consumes one independent smoothing block of L vertices. -/
structure Smooth (p : Parameter) (L : ℕ) (δ : ℝ) : Prop where
  pos : 0 < δ
  room : 4*(1/(2*δ))^2 ≤ variance p L

lemma Smooth.bound {g : ℕ → ℝ} (h : Smooth p L δ) (hg : ∀ i, |g i| ≤ X) (hx : 0 ≤ X)
    (hb : j*L ≤ B) :
    |kernel p B j g| ≤ δ^j*X := by
  induction j generalizing B g X with
  | zero =>
    rw [pow_zero,one_mul]
    exact abs_mean (bin p B) fun x _ => hg x
  | succ j ih =>
    have hδ := h.pos
    let b := B-L
    have hu : j*L ≤ b := by rw [Nat.succ_mul] at hb; unfold b; omega
    have he : B = L+b := by rw [Nat.succ_mul] at hb; unfold b; omega
    rw [he,kernel_step,abs_mul,abs_of_pos (rate_pos p)]
    refine (mul_le_of_le_one_left (abs_nonneg _) (rate_lt p).le).trans ?_
    have ht := smooth_one p (by positivity) (show 0 ≤ δ^j * X by positivity) h.room
      (fun x => kernel p b j (fun y => g (x+y)))
      (fun x _ => ih (fun i => hg (x+i)) hx hu)
    rw [show 2*(1/(2*δ)) = 1/δ by ring,one_div,inv_mul_le_iff₀ hδ] at ht
    rw [pow_succ',mul_assoc]
    exact ht

end

end TruthMines.Results.DegreeTrace
