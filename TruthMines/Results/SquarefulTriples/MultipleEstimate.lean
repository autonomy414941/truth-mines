module

public import TruthMines.Results.SquarefulTriples.MultipleBound

/-!
# A uniform two-term asymptotic for squareful multiples

First induct on the squarefree modulus, then on a dyadic upper bound
for the height. The second induction retains the third-power correction,
which contributes to both of the main terms.
-/

open Filter Finset Real Topology

@[expose] public noncomputable section

namespace SquarefulTriples.Hyperbola

variable {p d : ℕ} {t : ℝ}

def Controlled (d : ℕ) :=
  ∀ t : ℝ, 0 ≤ t → |discrepancy d t| ≤ majorant * weight errorWeight d * t^((1:ℝ)/5)

lemma controlled_one : Controlled 1 := by
  intro t ht
  rw [discrepancy,firstCoeff,nextCoeff,weight_one,weight_one,weight_one,mul_one,mul_one,mul_one]
  refine (squareful_estimate ht).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  unfold majorant
  linarith [leading_pos,second_neg]

lemma discrepancy_small (d : ℕ) (ht : 0 ≤ t) (hu : t < 1) :
    |discrepancy d t| ≤ majorant * weight errorWeight d * t^((1:ℝ)/5) := by
  rw [discrepancy,total_small _ hu,zero_sub]
  rcases ht.eq_or_lt with rfl|hx
  · norm_num
  have hh := (coeffs_bound d).trans (mul_le_mul_of_nonneg_left (main_bound d) majorant_pos.le)
  refine (abs_sub _ _).trans ?_
  rw [abs_neg,abs_mul,abs_mul,abs_of_pos (by positivity : 0 < t^((1:ℝ)/2)),
    abs_of_pos (by positivity : 0 < t^((1:ℝ)/3))]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hh (by positivity))
  rw [add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left
    (rpow_le_rpow_of_exponent_ge hx hu.le (by norm_num)) (abs_nonneg _))
    (mul_le_mul_of_nonneg_left
      (rpow_le_rpow_of_exponent_ge hx hu.le (by norm_num)) (abs_nonneg _))

lemma controlled_prime (hp : p.Prime) (hc : p.Coprime d) (hd : 0 < d)
    (hu : Controlled d) : Controlled (p*d) := by
  intro t ht
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt t (by norm_num : (1:ℝ) < 2)
  induction n generalizing t with
  | zero => rw [pow_zero] at hn; exact discrepancy_small _ ht hn
  | succ n ih =>
    have hh : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
    have hh' : (2:ℝ) ≤ (p:ℝ)^3 := hh.trans (le_self_pow₀ (by linarith) (by decide))
    have ht' : t/(p:ℝ)^3 < 2^n := by
      rw [div_lt_iff₀ (by positivity)]
      rw [pow_succ] at hn
      exact hn.trans_le (mul_le_mul_of_nonneg_left hh' (by positivity))
    have h₁ := hu (t/(p:ℝ)^2) (by positivity)
    have h₂ := hu (t/(p:ℝ)^3) (by positivity)
    have h₃ := ih _ (by positivity) ht'
    rw [discrepancy_step hp hc hd ht]
    refine (abs_sub _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans
      ((add_le_add (add_le_add h₁ h₂) h₃).trans ?_))
    rw [decay_scale _ _ ht,decay_scale _ _ ht,weight_mul _ hp hd hc]
    push_cast
    rw [show (2:ℝ)*(1/5) = 2/5 by norm_num,show (3:ℝ)*(1/5) = 3/5 by norm_num]
    have he := mul_le_mul_of_nonneg_left (errorWeight_step hp)
      (show 0 ≤ majorant * weight errorWeight d * t^((1:ℝ)/5) from
        mul_nonneg (mul_pos majorant_pos (error_pos d)).le (by positivity))
    linarith only [he]

lemma controlled (hd : Squarefree d) : Controlled d :=
  induction_sqfree controlled_one
    (fun _ _ hp hc h => controlled_prime hp hc (Nat.pos_of_ne_zero h.ne_zero)) hd

theorem multiple_estimate (hd : Squarefree d) (ht : 0 ≤ t) :
    |total (multiple d) t - firstCoeff d * t^((1:ℝ)/2) - nextCoeff d * t^((1:ℝ)/3)| ≤
      majorant * weight errorWeight d * t^((1:ℝ)/5) := controlled hd t ht

end SquarefulTriples.Hyperbola
