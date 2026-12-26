module

public import TruthMines.Results.DihedralPoints.PowerClass

/-!
# An effective uniform asymptotic for the signed generalized Fermat equation
-/

@[expose] public section

open TruthMines.Core.NumberTheory.Campana Finset Real

noncomputable section

namespace DihedralPoints

variable {f : Form} {k : ℕ} {X B : ℝ}

def signedMass (k : ℕ) (f : Form) :=
  ∑ p ∈ reps f k, contribution k p.1 p.2

lemma signedMass_nonneg (k : ℕ) (f : Form) : 0 ≤ signedMass k f :=
  sum_nonneg fun _ hp => contribution_nonneg (admissible_rep hp)

lemma signedMass_pos (hk : 0 < k) (h : (signed f k B).Nonempty) :
    0 < signedMass k f := by
  obtain ⟨α,hα⟩ := h
  have hh := (mem_signed f).mp hα
  obtain ⟨p,hp,ha⟩ := (unique_rep hk hh).exists
  exact sum_pos' (fun _ hu => contribution_nonneg (admissible_rep hu))
    ⟨p,hp,contribution_pos hk (admissible_rep hp) ⟨α,mem_points.mpr ⟨hh,ha⟩⟩⟩

theorem signed_error (f : Form) (hk : 0 < k) (hX : 1 ≤ X) :
    |(#(signed f k (X^(2*k))) : ℝ) - signedMass k f * X^2| ≤
      9 * cost * (base f : ℝ)^degree k * X^(3/2 : ℝ) := by
  rw [signed_sum f hk,Nat.cast_sum,signedMass,sum_mul,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum
    (fun _ hp => power_class_error hk (admissible_rep hp) hX)).trans ?_)
  rw [sum_const,nsmul_eq_mul]
  have hc := Nat.cast_le (α := ℝ) |>.mpr (reps_bound f k)
  simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at hc
  have hp := cost_pos
  have hx := lt_of_lt_of_le zero_lt_one hX
  refine (mul_le_mul_of_nonneg_right hc (by positivity)).trans_eq ?_
  rw [degree,pow_add]
  ring

end DihedralPoints
