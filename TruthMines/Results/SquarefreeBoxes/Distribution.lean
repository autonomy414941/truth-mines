module

public import TruthMines.Results.SquarefreeBoxes.Statement
public import TruthMines.Results.SquarefreeBoxes.Scaling

/-!
# Absolute discrepancy for simultaneous divisibility tests

The series is over all squarefree moduli. In particular signs can be
chosen independently for all powerset terms in the sieve.
-/

@[expose] public section

open Real Finset MvPolynomial
open scoped Classical
noncomputable section
namespace SquarefreeBoxes

variable {α : Type} [Fintype α] {F : MvPolynomial α ℤ}

lemma deviation_nonneg (F : MvPolynomial α ℤ) (N m : ℕ) : 0 ≤ deviation F N m := by
  unfold deviation discrepancy
  split <;> positivity

def Distribution (F : MvPolynomial α ℤ) (ε : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 0 < N → Summable (deviation F N) ∧
    ∑' m, deviation F N m ≤ C * (N : ℝ)^((Fintype.card α : ℝ) - 1/2 + ε)

theorem distribution [Nonempty α]
    (hF : Squarefree (MvPolynomial.map (Int.castRingHom ℚ) F)) {ε : ℝ} (he : 0 < ε) :
    Distribution F ε := by
  let δ := min ε 1
  have hd : 0 < δ := lt_min he zero_lt_one
  have hs := majorant_summable hF hd
  let A := ∑' m, majorant F δ m
  have ha : 0 ≤ A := tsum_nonneg (majorant_nonneg F δ)
  obtain ⟨C,hC,h⟩ := weighted hF he
  refine ⟨A+C,by positivity,?_⟩
  intro N hN
  let d := Fintype.card α
  let b := √(N : ℝ)
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hp := zero_lt_one.trans_le hn
  have hb : 0 < b := Real.sqrt_pos.mpr hp
  have hb'' : b^2 = N := Real.sq_sqrt hp.le
  have hb' : b ≤ N := by nlinarith
  have hl : b^δ ≤ (N : ℝ)^ε := (rpow_le_rpow hb.le hb' hd.le).trans
    (rpow_le_rpow_of_exponent_le hn (min_le_left _ _))
  have hsum (s : Finset ℕ) : ∑ m ∈ s, deviation F N m ≤
      (A+C) * (N : ℝ)^((d : ℝ) - 1/2 + ε) := by
    let t := s.filter Squarefree
    have ht (m) (hm : m ∈ t) := (mem_filter.mp hm).2
    rw [show ∑ m ∈ s, deviation F N m = ∑ m ∈ t, discrepancy F N m by
      simp only [deviation, t, sum_filter]
      exact sum_congr rfl fun m _ => by by_cases hm : Squarefree m <;> simp [hm]]
    apply le_of_mul_le_mul_left _ hb
    rw [mul_sum]
    refine le_trans (sum_le_sum (s := t)
      (fun m hm => scale hF.ne_zero (ht m hm) hd (min_le_right _ _) hb hb' hb'')) ?_
    rw [sum_add_distrib, ← mul_sum]
    have h₁ := mul_le_mul (mul_le_mul_of_nonneg_left hl
      (by positivity : 0 ≤ (N : ℝ)^d)) (hs.sum_le_tsum t (fun _ _ => majorant_nonneg ..))
      (sum_nonneg (fun _ _ => majorant_nonneg ..)) (by positivity)
    apply (add_le_add h₁ (h N hN t ht)).trans_eq
    change (N : ℝ)^d * (N : ℝ)^ε * A + C * (N : ℝ)^d * (N : ℝ)^ε = _
    rw [mul_left_comm b, show b = (N : ℝ)^((1:ℝ)/2) from Real.sqrt_eq_rpow _,
      ← rpow_add hp, show (1:ℝ)/2 + ((d : ℝ)-1/2+ε) = d+ε by ring,
      rpow_add hp, rpow_natCast]
    ring
  have hu : (0 : ℕ → ℝ) ≤ deviation F N := deviation_nonneg F N
  exact ⟨summable_of_sum_le hu hsum, Real.tsum_le_of_sum_le hu hsum⟩

end SquarefreeBoxes
