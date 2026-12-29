module

public import TruthMines.Results.EFunctions.ShiftHeight

/-!
# Comparing the size of the projected and actual jets

The factorial for the polynomial degree is the leading cost. The
auxiliary order can be chosen independently of all losses proportional
to the number of derivatives taken at 1.
-/

@[expose] public section
noncomputable section

namespace TruthMines.EFunctions

open PowerSeries Filter Finset
open scoped Nat

variable {N t k R U C d : ℕ} {L G : ℝ} {F : Fin d → Series} {p : Fin d → Poly}

lemma degree_factorial (N : ℕ) :
    ∀ᶠ t : ℕ in atTop, (↑((N*t)!) : ℝ) ≤ (t:ℝ)^((N+1)*t) := by
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_ge_atTop ((N:ℝ)^N))] with t ht
  calc
    _ ≤ ((N:ℝ)*t)^(N*t) := by exact_mod_cast Nat.factorial_le_pow (N*t)
    _ = (t:ℝ)^(N*t) * ((N:ℝ)^N)^t := by rw [mul_pow,pow_mul (N:ℝ),mul_comm]
    _ ≤ _ := by
      rw [add_mul,one_mul,pow_add]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ht _) (by positivity)

lemma projected_size (N C d : ℕ) (hL : 1 ≤ L) :
    ∀ᶠ t : ℕ in atTop, ∀ k ≤ 3*t,
      (d:ℝ) * (2^k * ((↑((N*t)!) : ℝ) * (L^t * Real.exp 1)) * (t:ℝ)^(C*t)) ≤
        (t:ℝ)^((N+C+6)*t) := by
  let A := (d+1:ℝ)*2^3*(L*Real.exp 1)
  have he : 1 ≤ Real.exp 1 := Real.one_le_exp_iff.mpr zero_le_one
  filter_upwards [degree_factorial N,eventually_gt_atTop 0,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop A)] with t ht ht' ha
  intro k hk
  have ht1 : 1 ≤ (t:ℝ) := by exact_mod_cast ht'
  have hd : (d:ℝ) ≤ (d+1:ℝ)^t :=
    (le_add_of_nonneg_right zero_le_one).trans (le_self_pow₀ (by simp) ht'.ne')
  calc
    _ ≤ (d+1:ℝ)^t * (2^(3*t) * ((t:ℝ)^((N+1)*t) * (L^t * (Real.exp 1)^t)) * (t:ℝ)^(C*t)) := by
      have hh := le_self_pow₀ he ht'.ne'
      gcongr; norm_num
    _ = A^t * ((t:ℝ)^((N+1)*t) * (t:ℝ)^(C*t)) := by
      simp only [A, mul_pow, ← pow_mul]; ring
    _ ≤ (t:ℝ)^t * ((t:ℝ)^((N+1)*t) * (t:ℝ)^(C*t)) := by
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by unfold A; positivity) ha _)
        (by positivity)
    _ ≤ _ := by
      rw [← pow_add,← pow_add]
      exact pow_le_pow_right₀ ht1 (by nlinarith)

lemma analytic_size (U : ℕ) (hL : 1 ≤ L) (hG : 1 ≤ G) :
    ∀ᶠ t : ℕ in atTop, ∀ k ≤ 3*t,
      (t:ℝ)^(U+k) * (G * L^t * G^k) * Real.exp (t*G) ≤ (t:ℝ)^(5*t) := by
  let A := G * L * G^3 * Real.exp G
  filter_upwards [eventually_gt_atTop 0,eventually_ge_atTop U,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop A)] with t ht hu ha
  intro k hk
  have ht1 : 1 ≤ (t:ℝ) := by exact_mod_cast ht
  rw [Real.exp_nat_mul]
  calc
    _ ≤ (t:ℝ)^(4*t) * (G^t * L^t * G^(3*t)) * (Real.exp G)^t := by
      have hg := le_self_pow₀ hG ht.ne'
      gcongr; omega
    _ = (t:ℝ)^(4*t) * A^t := by simp only [A,mul_pow,← pow_mul]; ring
    _ ≤ (t:ℝ)^(4*t) * (t:ℝ)^t :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by unfold A; positivity) ha _) (by positivity)
    _ = _ := by rw [← pow_add]; congr 1; omega

lemma actual_jet (hf : ∀ i, Arithmetic (F i)) (hL : 1 ≤ L) (hG : 1 ≤ G)
    (hg : Growth (fun _ : Unit => testRow F) G) (ht : 0 < t)
    (hsm : Small p (L^t)) (hz : X^(R*t-U) ∣ testRow F p)
    (hk : k ≤ 3*t)
    (he : ∀ j ≤ 3*t, (t:ℝ)^(U+j) * (G * L^t * G^j) * Real.exp (t*G) ≤ (t:ℝ)^(5*t)) :
    (t:ℝ)^(R*t) * ‖atOneJet (testRow F p) k‖ ≤ (t:ℝ)^(5*t) := by
  refine le_trans (weighted_tail (s := R*t) (H := U+k) ht
    (by positivity) (zero_le_one.trans hG)
    (iter_deriv_arithmetic (testRow_arithmetic hf p) k) ?_ ?_) (he k hk)
  · intro n
    rw [jet_iterate,add_comm n,mul_assoc _ (G^k),← pow_add]
    exact hg (by positivity) hsm () _
  · rw [jet_dvd] at hz ⊢
    intro n hn
    rw [jet_iterate]
    exact hz _ (by omega)

end TruthMines.EFunctions
