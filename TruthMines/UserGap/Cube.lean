module

public import TruthMines.ManyAdder.Uniform
public import TruthMines.ManyAdder.Tilt
public import TruthMines.IntegerAdder.Packing

/-!
# Constant columns and the fair binomial benchmark
-/

@[expose] public section

noncomputable section

namespace TruthMines.UserGap

open Finset Function Real
open scoped Classical

open ManyAdder TruthMines.Core.InformationTheory

variable {h : ℕ}

def flat (h : ℕ) (b : Bool) : Word h := fun _ ↦ b

def swap (s x : Word h) : Word h := fun i ↦ s i ^^ x i

theorem swap_comm (s x : Word h) : swap s x = swap x s := by
  funext i
  exact Bool.xor_comm ..

theorem swap_self (s x : Word h) : swap s (swap s x) = x := by
  funext i
  simp [swap]

def signs (s : Word h) : Equiv.Perm (Word h) := ⟨swap s,swap s,swap_self s,swap_self s⟩

def spin (b : Bool) : ℝ := if b then -1 else 1

theorem spin_sq (b : Bool) : spin b ^ 2 = 1 := by cases b <;> norm_num [spin]

theorem spin_swap (s x : Word h) (i : Fin h) :
    spin (swap s x i) = spin (s i) * spin (x i) := by
  unfold swap
  cases s i <;> cases x i <;> norm_num [spin]

theorem count_sum (x : Word h) : (count x).val = ∑ i, (x i).toNat :=
  output_val (n := 1) (fun i _ ↦ x i) 0

def flag (x : Word h) : ℝ :=
  (if x = flat h false then 1 else 0) + (if x = flat h true then 1 else 0)

theorem flag_flat (hh : 0 < h) (b : Bool) : flag (flat h b) = 1 := by
  have hn : flat h false ≠ flat h true := fun e ↦ Bool.false_ne_true (congrFun e ⟨0,hh⟩)
  cases b <;> simp [flag,hn,Ne.symm hn]

def q (h : ℕ) : ℝ := 2 / 2^h

theorem q_pos (h : ℕ) : 0 < q h := by unfold q; positivity

theorem q_le (hh : 1 ≤ h) : q h ≤ 1 := by
  rw [q, div_le_one (by positivity)]
  simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hh

def U (h : ℕ) : Law (Word h) := Law.uniform _

theorem uniform (f : Word h → ℝ) :
    (U h).mean f = (2^h : ℝ)⁻¹ * ∑ x, f x := by
  simp [U,Law.uniform,Law.mean,Word,mul_sum]

theorem mean_swap (f : Word h → ℝ) (x : Word h) :
    (U h).mean (fun s ↦ f (swap s x)) = (U h).mean f := by
  rw [uniform,uniform]
  simp only [swap_comm _ x]
  rw [show (∑ s, f (swap x s)) = ∑ s, f s from Equiv.sum_comp (signs x) f]

theorem mean_flag (x : Word h) : (U h).mean (fun s ↦ flag (swap s x)) = q h := by
  rw [mean_swap,uniform]
  norm_num [flag,q,sum_add_distrib,div_eq_mul_inv,mul_comm]

/-- Shannon entropy in nats of the integer sum of h independent fair bits. -/
def benchmark (h : ℕ) := -∑ k : Count h, bin (1/2) k * log (bin (1/2) k)

def loss (h : ℕ) := h * log 2 - benchmark h

def score (k : Count h) := log (bin (1/2) k)

theorem fair_bin (k : Count h) : bin (1/2) k = ways k * (2^h : ℝ)⁻¹ := by
  rw [bin, term, show (1:ℝ)-1/2 = 1/2 by norm_num, ← pow_add,
    Nat.add_sub_of_le (Nat.le_of_lt_succ k.isLt), one_div, inv_pow]

theorem bin_score (k : Count h) : score k = log (ways k) - h * log 2 := by
  rw [score, fair_bin,log_mul (ways_pos _).ne' (by positivity),log_inv,log_pow,sub_eq_add_neg]

theorem mean_score : (U h).mean (fun s ↦ score (count s)) = -benchmark h := by
  rw [benchmark, neg_neg, uniform]
  have he (s : Word h) :
      score (count s) = ∑ k, if count s = k then score k else 0 := by simp
  rw [sum_congr rfl fun s _ ↦ he s, sum_comm, mul_sum]
  exact sum_congr rfl fun k _ ↦ by rw [count_ways,score,fair_bin]; ring

theorem loss_formula (h : ℕ) :
    loss h = (2^h : ℝ)⁻¹ * ∑ k : Count h, ways k * log (ways k) := by
  have he : ∑ k : Count h, bin (1/2) k * score k = -benchmark h := by
    rw [benchmark,neg_neg]; rfl
  simp only [bin_score,mul_sub,sum_sub_distrib,← sum_mul,sum_bin,one_mul] at he
  rw [loss, mul_sum]
  have hh : ∑ k : Count h, bin (1/2) k * log (ways k) =
      ∑ k : Count h, (2^h:ℝ)⁻¹ * (ways k * log (ways k)) := by
    exact sum_congr rfl fun k _ ↦ by rw [fair_bin]; ring
  linarith

end TruthMines.UserGap
