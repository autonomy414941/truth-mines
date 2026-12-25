module

public import TruthMines.Results.UserGap.Spectrum

/-!
# A distribution over orientations isolating the two constant columns
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.UserGap

open Finset Function Real
open scoped Classical

open TruthMines.Core.InformationTheory TruthMines.Core.InformationTheory.BinaryAdder
open TruthMines.Core.InformationTheory.ExponentialPacking

theorem mean_mean {A B : Type} [Fintype A] [Fintype B] (p : Law A) (q : Law B)
    (f : A → B → ℝ) :
    p.mean (fun a ↦ q.mean (f a)) = q.mean (fun b ↦ p.mean (fun a ↦ f a b)) := by
  simp only [Law.mean,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ mul_left_comm ..

variable {h : ℕ}

private def test (x s : Word h) := score (count (swap s x)) + benchmark h

private theorem centered (x : Word h) : (U h).mean (test x) = 0 := by
  unfold test
  rw [Law.add, mean_swap (fun z ↦ score (count z)), mean_score, Law.const, neg_add_cancel]

private theorem weighted_test (v x : Word h) (hv : v ≠ flat h false) :
    (U h).mean (fun s ↦ chi v s * test x s) = -price v * chi v x := by
  have he : (U h).mean (fun s ↦ chi v s * score (count (swap s x))) =
      (U h).mean (fun s ↦ chi v s * score (count s)) * chi v x := by
    rw [← mean_swap (fun s ↦ chi v s * score (count (swap s x))) x, ← Law.rmul]
    exact Law.congr _ fun s _ ↦ by
      rw [chi_swap, swap_comm (swap _ _),swap_comm s x, swap_self]
      ring
  simp only [test,mul_add,Law.add,Law.rmul,he,chi_uniform,ite_eq_right hv,zero_mul,add_zero,
    price,neg_neg]

def correction (v s : Word h) : ℝ :=
  if v = flat h false then 0
  else if chi v (flat h true) = 1 then 2 / price v * (1-chi v s) else 0

theorem correction_nonneg (v s : Word h) : 0 ≤ correction v s := by
  unfold correction
  split_ifs with h₀ he
  · exact le_rfl
  · apply mul_nonneg (div_nonneg (by norm_num) (price_pos h₀ he).le)
    rcases chi_cases v s with e|e <;> norm_num [e]
  exact le_rfl

private theorem recover (v x : Word h) :
    (U h).mean (fun s ↦ correction v s * test x s) =
      (1+chi v (flat h true))*chi v x - (if v=flat h false then 2 else 0) := by
  by_cases hv : v = flat h false
  · subst v
    norm_num [correction,chi,flat]
  rcases chi_cases v (flat h true) with he|he
  · have hp := price_pos hv he
    simp only [correction,ite_eq_right hv,he,ite_true,mul_assoc,sub_mul,one_mul,
      Law.mul,Law.sub,centered,weighted_test _ _ hv]
    field_simp
    ring
  norm_num [correction,hv,he]

def density (s : Word h) := 1+(U h).mean (fun v ↦ correction v s)

theorem density_ge (s : Word h) : 1 ≤ density s :=
  le_add_of_nonneg_right ((U h).mean_nonneg fun v ↦ correction_nonneg v s)

theorem total_pos (h : ℕ) : 0 < (U h).mean density :=
  zero_lt_one.trans_le ((U h).le_mean fun s _ ↦ density_ge s)

def orientations (h : ℕ) : Law (Word h) where
  w s := ((U h).mean density)⁻¹ * ((U h).w s * density s)
  nonneg s := mul_nonneg (inv_nonneg.mpr (total_pos _).le)
    (mul_nonneg ((U h).nonneg s) (zero_le_one.trans (density_ge s)))
  total := by rw [← mul_sum]; exact inv_mul_cancel₀ (total_pos h).ne'

def gain (h : ℕ) := ((U h).mean density)⁻¹

theorem gain_pos (h : ℕ) : 0 < gain h := inv_pos.mpr (total_pos h)

private theorem density_test (x : Word h) :
    (U h).mean (fun s ↦ density s * test x s) = flag x-q h := by
  have he : (U h).mean (fun v ↦ if v = flat h false then 2 else 0) = q h := by
    rw [uniform]
    simp [q,div_eq_mul_inv,mul_comm]
  simp only [density,add_mul,one_mul,Law.add,centered,zero_add,← Law.rmul]
  rw [mean_mean (U h) (U h) (fun s v ↦ correction v s * test x s)]
  simp only [recover, Law.sub, chi_flip_test, he]

theorem orientation_mean (x : Word h) :
    (orientations h).mean (fun s ↦ score (count (swap s x))) =
      -benchmark h + gain h*(flag x-q h) := by
  have he : (orientations h).mean (test x) = gain h*(flag x-q h) := by
    rw [← density_test]
    simp only [Law.mean,orientations,gain,mul_sum,mul_assoc]
  unfold test at he
  rw [Law.add,Law.const] at he
  linarith

end TruthMines.Results.UserGap
