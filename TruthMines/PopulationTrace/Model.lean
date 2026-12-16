module

public import TruthMines.CircularTrace.Isolate
public import TruthMines.SyncTrace.Mean
public import TruthMines.AverageTrace.Counts

/-!
# The deletion channel applied to a fresh independent draw
-/

@[expose] public section

namespace TruthMines.PopulationTrace

noncomputable section

open LargeAlphabetDeletion hiding prob channel
open RepeatChannel hiding rate
open Finset Real MultiTrace AverageTrace CircularTrace
open scoped ComplexConjugate

variable {p : Parameter} {i j k l m n N R M r s d t u a b : ℕ}
variable {c δ ε E H B L K A S X Y : ℝ} {z v q w α β γ : ℂ}
variable {x y : Bits} {f g : Signal}

/-- The probability simplex on the binary words of length n. -/
structure Population (n : ℕ) where
  mass : Bits → ℝ
  nonneg : ∀ x, 0 ≤ mass x
  support : ∀ x, x.length ≠ n → mass x = 0
  normalized : ∑ x ∈ words 2 n, mass x = 1

instance : Inhabited (Population n) where
  default := {
    mass := fun x => if x = List.replicate n 0 then 1 else 0
    nonneg := fun _ => ite_nonneg zero_le_one le_rfl
    support := fun x h => ite_eq_right (by intro he; simp [he] at h)
    normalized := by simp }

def Sparse (P : Population n) (l : ℕ) :=
  ((words 2 n).filter fun x => 0 < P.mass x).card ≤ l

def tv (P Q : Population n) : ℝ :=
  (∑ x ∈ words 2 n, |P.mass x - Q.mass x|)/2

def draw (P : Population n) : Experiment Bits where
  E f := ∑ x ∈ words 2 n, P.mass x * f x
  const c := by rw [← sum_mul,P.normalized,one_mul]
  mono h := sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h _) (P.nonneg _)
  add f g := by simp only [mul_add,sum_add_distrib]
  mul c f := by rw [mul_sum]; exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
  finite := ⟨words 2 n,fun _ _ h => sum_congr rfl fun x hx => by rw [h x hx]⟩

/-- Each observation draws a new source word and deletes its bits independently. -/
def channel (p : Parameter) (P : Population n) : Experiment Bits :=
  (draw P).bind (trace p)

lemma channel_mean (p : Parameter) (P : Population n) (F : Bits → ℝ) :
    (channel p P).E F = ∑ x ∈ words 2 n, P.mass x * (trace p x).E F := rfl

end

end TruthMines.PopulationTrace
