import TruthMines.SquarefulTriples.ParityClasses

/-!
# Transferring both terms and the remainder to each parity class
-/

open Filter Finset Real Topology

noncomputable section

namespace SquarefulTriples.Hyperbola

variable {d : ℕ} {t : ℝ}

def lead (e : Bool) (d : ℕ) := firstCoeff d * parity e (1/2)

def nextTerm (e : Bool) (d : ℕ) := nextCoeff d * parity e (1/3)

def sideError (e : Bool) (d : ℕ) (t : ℝ) :=
  total (side e d) t - lead e d * t^((1:ℝ)/2) - nextTerm e d * t^((1:ℝ)/3)

def sizeCap (d : ℕ) := 20*majorant * weight mainWeight d

def errorCap (d : ℕ) := 20*majorant * weight errorWeight d

lemma sizeCap_pos (d : ℕ) : 0 < sizeCap d :=
  mul_pos (mul_pos (by norm_num) majorant_pos) (main_pos d)

lemma errorCap_pos (d : ℕ) : 0 < errorCap d :=
  mul_pos (mul_pos (by norm_num) majorant_pos) (error_pos d)

lemma sizeCap_le (d : ℕ) : sizeCap d ≤ errorCap d :=
  mul_le_mul_of_nonneg_left (main_bound d) (mul_pos (by norm_num) majorant_pos).le

lemma even_error (hd : 0 < d) (hc : Nat.Coprime 2 d) (ht : 0 ≤ t) :
    sideError true d t = discrepancy (2*d) (2*t) := by
  rw [sideError,even_total,lead,nextTerm,discrepancy]
  simp only [parity,↓reduceIte,firstCoeff,nextCoeff,
    weight_mul _ Nat.prime_two hd hc,mul_rpow (by norm_num : (0:ℝ) ≤ 2) ht]
  ring

lemma odd_error (hd : 0 < d) (hc : Nat.Coprime 2 d) (t : ℝ) :
    sideError false d t = discrepancy d t - discrepancy (2*d) t := by
  rw [sideError,odd_total hc,lead,nextTerm,discrepancy,discrepancy]
  simp only [parity,Bool.false_eq_true,↓reduceIte,firstCoeff,nextCoeff,
    weight_mul _ Nat.prime_two hd hc]
  ring

lemma error_bound (hd : Squarefree d) (hc : Nat.Coprime 2 d) (e : Bool) (ht : 0 ≤ t) :
    |sideError e d t| ≤ errorCap d * t^((1:ℝ)/5) := by
  have hd' := Nat.pos_of_ne_zero hd.ne_zero
  have h₂ : Squarefree (2*d) :=
    Nat.squarefree_mul_iff.mpr ⟨hc,Nat.prime_two.squarefree,hd⟩
  have hh := errorWeight_pos Nat.prime_two.pos
  have hm := majorant_pos
  have hu := error_pos d
  cases e
  · rw [odd_error hd' hc,errorCap]
    refine (abs_sub _ _).trans ((add_le_add (controlled hd t ht) (controlled h₂ t ht)).trans ?_)
    rw [weight_mul _ Nat.prime_two hd' hc]
    have he := mul_le_mul_of_nonneg_right
      (show 1 + errorWeight 2 ≤ 20 by linarith [error_two])
      (show 0 ≤ majorant * weight errorWeight d * t^((1:ℝ)/5) by positivity)
    linarith only [he]
  · rw [even_error hd' hc ht,errorCap]
    refine (controlled h₂ (2*t) (by positivity)).trans ?_
    rw [weight_mul _ Nat.prime_two hd' hc,mul_rpow (by norm_num) ht]
    have he := mul_le_mul_of_nonneg_right
      (mul_le_mul error_two (two_scale (show (1:ℝ)/5 ≤ 1 by norm_num))
        (by positivity) (by norm_num))
      (show 0 ≤ majorant * weight errorWeight d * t^((1:ℝ)/5) by positivity)
    linarith only [he]

lemma side_bound (hd : Squarefree d) (hc : Nat.Coprime 2 d) (e : Bool) (ht : 0 ≤ t) :
    total (side e d) t ≤ sizeCap d * t^((1:ℝ)/2) := by
  have hm := majorant_pos
  have hu := main_pos d
  unfold sizeCap
  cases e
  · rw [odd_total hc]
    refine (sub_le_self _ (total_nonneg _ _)).trans ((multiple_bound hd ht).trans ?_)
    gcongr; linarith
  · have h₂ : Squarefree (2*d) :=
      Nat.squarefree_mul_iff.mpr ⟨hc,Nat.prime_two.squarefree,hd⟩
    rw [even_total]
    refine (multiple_bound h₂ (by positivity : 0 ≤ 2*t)).trans ?_
    rw [weight_mul _ Nat.prime_two (Nat.pos_of_ne_zero hd.ne_zero) hc,
      mul_rpow (by norm_num) ht]
    have he := mul_le_mul_of_nonneg_right
      (mul_le_mul main_two (two_scale (show (1:ℝ)/2 ≤ 1 by norm_num))
        (by positivity) (by norm_num))
      (show 0 ≤ majorant * weight mainWeight d * t^((1:ℝ)/2) by positivity)
    linarith [show 0 ≤ majorant * weight mainWeight d * t^((1:ℝ)/2) by positivity]

end SquarefulTriples.Hyperbola
