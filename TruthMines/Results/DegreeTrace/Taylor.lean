module

public import TruthMines.Results.DegreeTrace.Differences

/-!
# A discrete Taylor formula with a uniform remainder
-/

@[expose] public section

namespace TruthMines.Results.DegreeTrace

noncomputable section

open TruthMines.Core.InformationTheory.FiniteExperiment TruthMines.Core.InformationTheory.DeletionChannel.Trace Finset Real AverageTrace
open TruthMines.Core.InformationTheory.FiniteExperiment.Tests
open scoped Nat

variable {p : Parameter} {i j k l m n N R M r s d t u a b L B : ℕ}
variable {c δ ε E X Y : ℝ} {S T : Finset ℕ} {x y : List ℕ}

def approx (f : ℕ → ℝ) (B r d a : ℕ) :=
  ∑ j ∈ range d, (a.choose j:ℝ) * delta (r+j) f B

lemma approx_step (f : ℕ → ℝ) (B r d a : ℕ) :
    approx f B r (d+1) (a+1) = approx f B r (d+1) a + approx f B (r+1) d a := by
  unfold approx
  rw [sum_range_succ',sum_range_succ' (n := d)]
  simp only [Nat.choose_zero_right,Nat.cast_one,one_mul,Nat.choose_succ_succ,
    Nat.cast_add,add_mul,sum_add_distrib]
  simp only [← Nat.add_assoc r _ 1, Nat.add_right_comm r _ 1]
  ring

lemma taylor_remainder (f : ℕ → ℝ) (a : ℕ)
    (hu : ∀ b ≥ B, |delta (r+d) f b| ≤ X) :
    |delta r f (B+a) - approx f B r d a| ≤ (a.choose d:ℝ)*X := by
  induction a generalizing d r with
  | zero =>
    cases d with
    | zero => simpa [approx] using hu B le_rfl
    | succ d =>
      simp only [approx,sum_range_succ',Nat.choose_zero_succ,Nat.cast_zero,zero_mul,
        sum_const_zero,zero_add,Nat.choose_zero_right,Nat.cast_one,one_mul,Nat.add_zero,
        sub_self,abs_zero,le_refl]
  | succ a ih =>
    cases d with
    | zero =>
      simpa [approx] using hu (B+(a+1)) (by omega)
    | succ d =>
      have h₁ := ih (r := r) (d := d+1) hu
      have h₂ := ih (r := r+1) (d := d) (by rwa [show r+1+d = r+(d+1) by omega])
      rw [approx_step,Nat.choose_succ_succ,Nat.cast_add,add_mul,add_comm
        ((a.choose d:ℝ)*X)]
      rw [show delta r f (B+(a+1)) - (approx f B r (d+1) a + approx f B (r+1) d a) =
        (delta r f (B+a)-approx f B r (d+1) a) +
        (delta (r+1) f (B+a)-approx f B (r+1) d a) by simp only [delta,Nat.add_assoc]; ring]
      exact (abs_add_le _ _).trans (add_le_add h₁ h₂)

lemma Smooth.taylor {g : ℕ → ℝ} (h : Smooth p L δ) (hg : bounded g)
    (hb : d*L ≤ B) (a : ℕ) :
    |(bin p (B+a)).E g - ∑ j ∈ range d, (a.choose j:ℝ) * kernel p B j g| ≤
      (a.choose d:ℝ)*δ^d := by
  have hh (b : ℕ) (hu : B ≤ b) :
      |kernel p b d g| ≤ δ^d := by
    simpa using h.bound hg zero_le_one (hb.trans hu)
  simpa only [approx,Nat.zero_add,delta,kernel] using
    (taylor_remainder (r := 0) (d := d) (fun n => (bin p n).E g) a
      (by simpa only [Nat.zero_add,kernel] using hh))

end

end TruthMines.Results.DegreeTrace
