import TruthMines.SpinTransport.SumRule

/-!
# Power-law obstruction to diffusion in the isotropic quantum Heisenberg chain

For the open-chain thermodynamic limit at infinite temperature, let `C(x,t)`
denote the Pauli z-spin two-point function. At arbitrarily late dyadic times
the second moment of the positive part of `C(d,t)+C(-d,t)` grows at least as
fast as `t^(6/5) / (2^50 (log₂ t)^2)`. In particular a diffusive absolute second moment is
impossible. The argument does not imply a lower bound for the signed second
moment or identify the conjectural stationary KPZ scaling function.

The proof combines the bilocal conserved-charge idea of Prosen
(Phys. Rev. E 89, 012142, 2014) with a geometric estimate for independently
moving the two factors, inspired by OpenAI's *Euclidean geometry in the
asymptotic spectrum of tensors* (2026, Family 379). Here all costs are
concrete tracial Hilbert norms. The four-strip estimate is proved in
`Shift` and the high-moment product estimate in `Product`.
-/

noncomputable section
namespace TruthMines.SpinTransport

variable {t : ℝ}

/-- The symmetrized correlation is summed over nonnegative distances.
Take its positive part after combining the two directions. -/
def positiveMoment (t : ℝ) :=
  ∑' d : ℕ, (d:ℝ)^2 * max (shell t d) 0

private lemma moment_sum (ht : 0 < t) :
    HasSum (fun d : ℕ => (d:ℝ)^2 * max (shell t d) 0) (positiveMoment t) := by
  refine Summable.hasSum (Summable.of_nonneg_of_le ?_ ?_ (shell_summable ht.le 2))
  · intro d
    exact mul_nonneg (sq_nonneg _) (le_max_right _ _)
  · intro d
    exact mul_le_mul_of_nonneg_left (max_le (le_abs_self _) (abs_nonneg _)) (sq_nonneg _)

private lemma variance_le_moment (ht : 0 < t) (k l : ℕ) :
    variance t k l ≤ 4*l*positiveMoment t := by
  refine hasSum_le ?_ (variance_formula ht k l) ((moment_sum ht).mul_left (4*(l:ℝ)))
  intro d
  obtain ⟨hl,hu⟩ := weight_cost k l d
  calc
    _ ≤ 2 * ((weight k l 0 - weight k l d) * max (shell t d) 0) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (le_max_left ..) hl) (by norm_num)
    _ ≤ 2 * ((2*l*(d:ℝ)^2) * max (shell t d) 0) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hu (le_max_right ..)) (by norm_num)
    _ = _ := by ring

private lemma late {j r : ℕ} (hr : 100 ≤ r) (ht : gain r ^ 2 < 16 * 2^j) : r < j := by
  have hb : (2:ℝ)^52 * (r:ℝ)^2 ≤ 2^r := by
    clear ht
    induction r, hr using Nat.le_induction with
    | base => norm_num
    | succ r hr ih =>
      have hr' : (100:ℝ) ≤ r := by exact_mod_cast hr
      rw [Nat.cast_succ, pow_succ _ r]
      nlinarith only [ih, hr', mul_self_le_mul_self (by norm_num : (0:ℝ) ≤ 100) hr',
        show 0 ≤ ((r:ℝ)-100)^2 by positivity]
  have hl : (16:ℝ)*2^r ≤ gain r ^ 2 := by
    have hr' : 0 < (r:ℝ) := by exact_mod_cast (show 0 < r by omega)
    rw [gain, div_pow, le_div_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right hb (show (0:ℝ) ≤ 2^r by positivity)]
  by_contra! h
  exact not_lt.mpr (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) h)
    (by norm_num : (0:ℝ) ≤ 16)) (hl.trans_lt ht)

/-- At every large scale `r`, a dyadic time `t=2^j` in `(2^r,2^(10r)]` has
positive second moment at least `t * 2^(2r) / (2^50 r²)`. This implies the
stated exponent since `2^(2r) ≥ t^(1/5)` and `r ≤ log₂ t`. -/
theorem superdiffusive_moment {r : ℕ} (hr : 100 ≤ r) :
    ∃ j : ℕ, r < j ∧ j ≤ 10*r ∧
      (2^r:ℝ)^2 * 2^j ≤ 2^50 * (r:ℝ)^2 * positiveMoment (2^j) := by
  obtain ⟨j,k,l,hj,ht,hl,hf⟩ := bulk_fast hr
  refine ⟨j,late hr ht,hj,?_⟩
  have hh : (gain r)^2 * 2^j ≤ 4 * positiveMoment (2^j) := by
    apply (mul_le_mul_iff_left₀ (show (0:ℝ) < l by exact_mod_cast hl)).mp
    exact hf.trans ((variance_le_moment (by positivity) k l).trans_eq (by ring))
  rw [← gain_mul hr (rfl : (2:ℝ)^r = 2^r)]
  linarith only [mul_le_mul_of_nonneg_right hh (show 0 ≤ (2^24 * (r:ℝ))^2 by positivity)]

end TruthMines.SpinTransport
