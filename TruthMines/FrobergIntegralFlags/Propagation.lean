import TruthMines.FrobergIntegralFlags.Graded
import Mathlib.RingTheory.PowerSeries.WellKnown

/-!
# Certifying all prefixes by two bounds in each degree

Write `U` for the untruncated coefficients. In a fixed degree `j`, consider
the difference between the Hilbert function and `U`. The bound of
`hilbert_step`, together with the result in lower degrees, makes this
difference nondecreasing along a prefix on which the relevant coefficients
are nonnegative. It starts at zero. Thus one upper bound at the right
endpoint settles every shorter prefix. Vanishing at the next prefix then
settles every longer one.

Everything past the socle degree of a complete intersection is covered by
the formal power series identity in `raw_tail`.
-/

namespace TruthMines.FrobergIntegralFlags

open TruthMines.Core.ArtinianMinorEngine MvPolynomial

local notation "U" => frobergUntruncatedCoeff
local notation "P" => frobergPredictedHilbert

variable {n d : ℕ}

private theorem raw_step (hd : 0 < d) (r j : ℕ) :
    U n d (r + 1) j = U n d r j - if d ≤ j then U n d r (j - d) else 0 := by
  simp only [← coeff_powerSeries_eq_frobergUntruncatedCoeff _ _ _ _ hd]
  rw [pow_succ', mul_assoc, sub_mul, one_mul, map_sub, PowerSeries.coeff_X_pow_mul']

private theorem raw_zero (hd : 0 < d) (j : ℕ) : U n d 0 j = dim n j := by
  rw [← coeff_powerSeries_eq_frobergUntruncatedCoeff _ _ _ _ hd, pow_zero,
    one_mul, PowerSeries.coeff_mk]
  rfl

private theorem raw_low (r : ℕ) {j : ℕ} (hj : j < d) : U n d r j = dim n j := by
  simp [frobergUntruncatedCoeff, Nat.div_eq_of_lt hj, dim]

/-- At `r = n` the series is the polynomial `(1 + X + ... + X^(d-1))^n`. -/
private theorem raw_tail (hn : 0 < n) (hd : 0 < d) {j : ℕ} (hj : n * (d - 1) < j) :
    U n d n j = 0 := by
  let G : Polynomial ℤ := ∑ i ∈ Finset.range d, Polynomial.X ^ i
  have hdeg : G.natDegree ≤ d - 1 := by
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i hi => ?_
    rw [Polynomial.natDegree_X_pow]
    exact Nat.le_sub_one_of_lt (Finset.mem_range.mp hi)
  have hgeom : (G : PowerSeries ℤ) * (1 - PowerSeries.X) = 1 - PowerSeries.X ^ d := by
    simpa [G] using congrArg (fun p : Polynomial ℤ => (p : PowerSeries ℤ))
      (geom_sum_mul_neg (Polynomial.X : Polynomial ℤ) d)
  have hinv : PowerSeries.mk (fun k => (dim n k : ℤ)) =
      (PowerSeries.invOneSubPow ℤ n).val := by
    rw [PowerSeries.invOneSubPow_val_eq_mk_sub_one_add_choose_of_pos _ _ hn]
    simp [dim, Nat.add_comm]
  rw [← coeff_powerSeries_eq_frobergUntruncatedCoeff _ _ _ _ hd, ← hgeom, mul_pow]
  change PowerSeries.coeff j (_ * _ * PowerSeries.mk (fun k => (dim n k : ℤ))) = 0
  rw [hinv, mul_assoc, ← PowerSeries.invOneSubPow_inv_eq_one_sub_pow, Units.inv_val,
    mul_one, ← Polynomial.coe_pow, Polynomial.coeff_coe]
  exact Polynomial.coeff_eq_zero_of_natDegree_lt
    (lt_of_le_of_lt (Polynomial.natDegree_pow_le.trans (Nat.mul_le_mul_left n hdeg)) hj)

/-- Deleting a factor `1-X^d` preserves nonnegativity (or positivity) up
to any given degree. This includes the coefficient at degree zero. -/
private theorem raw_backwards (hd : 0 < d) {j p : ℕ}
    (h : ∀ i ≤ j, 0 ≤ U n d p i) {r : ℕ} (hr : r ≤ p) :
    ∀ i ≤ j, U n d p i ≤ U n d r i := by
  induction hr using Nat.decreasingInduction with
  | self => exact fun _ _ => le_rfl
  | of_succ r _ ih =>
    intro i hi
    induction i using Nat.strong_induction_on with
    | h i rec =>
      have h' := ih i hi
      rw [raw_step hd] at h'
      split_ifs at h' with hdi
      · have hsmall := (h (i-d) (by omega)).trans (rec (i-d) (by omega) (by omega))
        omega
      · omega

private theorem predicted_zero (hd : 0 < d) {r s j : ℕ}
    (h : ∃ i ≤ j, U n d r i ≤ 0) (hrs : r ≤ s) : P n d s j = 0 := by
  unfold frobergPredictedHilbert
  split_ifs with hpos
  · obtain ⟨i, hi, hneg⟩ := h
    have := raw_backwards hd (fun k hk => (hpos k hk).le) hrs i hi
    exact False.elim (not_lt_of_ge hneg ((hpos i hi).trans_le this))
  · rfl

/-- An upper bound on the dimension of a quotient piece at a specified prefix. -/
structure Test where
  r : ℕ
  j : ℕ
  bound : ℕ
  deriving DecidableEq, Repr

/-- The arithmetic and coverage conditions in a single degree. A previous
vanishing test can be reused in any larger degree and at any longer prefix. -/
def Covered (n d : ℕ) (T : List Test) (j p : ℕ) : Prop :=
  (∀ i ≤ j, 0 ≤ U n d p i) ∧
  (∃ i ≤ j, U n d (p + 1) i ≤ 0) ∧
  (⟨p, j, (U n d p j).toNat⟩ : Test) ∈ T ∧
  ∃ t ∈ T, t.r ≤ p + 1 ∧ t.j ≤ j ∧ t.bound = 0

def cutoff (n d : ℕ) := n * (d - 1) + 1

/-- A plan contains only finite data. At the final degree the choice of
endpoint must be `n` to seed propagation to arbitrarily large degrees. -/
def Plan (n d : ℕ) (T : List Test) : Prop :=
  (∀ j, d ≤ j → j ≤ cutoff n d → ∃ p, Covered n d T j p) ∧
  Covered n d T (cutoff n d) n

variable {K : Type*} [Field K] {T : List Test} {F : ℕ → MvPolynomial (Fin n) K}

def Passes (F : ℕ → MvPolynomial (Fin n) K) (T : List Test) : Prop :=
  ∀ t ∈ T, hilbert (takeForms F t.r) t.j ≤ t.bound

private theorem bounds (hn : 0 < n) (hd : 0 < d) (plan : Plan n d T)
    (ht : Passes F T) {j : ℕ} (hj : d ≤ j) :
    ∃ p,
      (∀ i ≤ j, 0 ≤ U n d p i) ∧
      (∃ i ≤ j, U n d (p + 1) i ≤ 0) ∧
      (hilbert (takeForms F p) j : ℤ) ≤ U n d p j ∧
      hilbert (takeForms F (p + 1)) j = 0 := by
  have vanish : ∀ {q p : ℕ}, Covered n d T q p → q ≤ j →
      hilbert (takeForms F (p + 1)) j = 0 := by
    intro q p hcov hq
    obtain ⟨t, hmem, hr, hle, hb⟩ := hcov.2.2.2
    have hz := Nat.eq_zero_of_le_zero ((ht t hmem).trans hb.le)
    apply Nat.eq_zero_of_le_zero
    exact (hilbert_prefix_ge hn hr (takeForms F (p + 1)) j).trans
      (hilbert_eq_zero_of_ge hn (takeForms F t.r) hz (hle.trans hq)).le
  by_cases hj' : j ≤ cutoff n d
  · obtain ⟨p, hp⟩ := plan.1 j hj hj'
    refine ⟨p, hp.1, hp.2.1, ?_, vanish hp le_rfl⟩
    have h : hilbert (takeForms F p) j ≤ (U n d p j).toNat := ht ⟨p, j, (U n d p j).toNat⟩ hp.2.2.1
    have := hp.1 j le_rfl
    omega
  · have hlast := plan.2
    obtain ⟨i, hi, hneg⟩ := hlast.2.1
    have hcut : cutoff n d ≤ j := by omega
    refine ⟨n, ?_, ⟨i, hi.trans hcut, hneg⟩, ?_, vanish hlast hcut⟩
    · intro k _
      by_cases hk : k ≤ cutoff n d
      · exact hlast.1 k hk
      · rw [raw_tail hn hd (by unfold cutoff at hk; omega)]
    · have h : hilbert (takeForms F n) (cutoff n d) ≤ (U n d n (cutoff n d)).toNat :=
        ht ⟨n, cutoff n d, (U n d n (cutoff n d)).toNat⟩ hlast.2.2.1
      rw [raw_tail hn hd (j := cutoff n d) (Nat.lt_succ_self _)] at h
      have hz := hilbert_eq_zero_of_ge hn _ (Nat.eq_zero_of_le_zero h) hcut
      rw [hz, raw_tail hn hd (by unfold cutoff at hcut; omega)]
      simp

/-- If the finite tests hold, *every* prefix has the predicted Hilbert
function, including prefixes longer than the dimension of the space of forms. -/
theorem all_prefixes (hn : 0 < n) (hd : 0 < d) (plan : Plan n d T)
    (hF : ∀ i, (F i).IsHomogeneous d) (ht : Passes F T) (r j : ℕ) :
    hilbert (takeForms F r) j = frobergPredictedHilbert n d r j := by
  induction j using Nat.strong_induction_on generalizing r with
  | h j ih =>
    by_cases hj : j < d
    · rw [hilbert_of_lt_degree hn (takeForms F r) (fun i => hF i.val) hj]
      have hpos : ∀ i ≤ j, 0 < U n d r i := by
        intro i hi
        rw [raw_low _ (hi.trans_lt hj)]
        exact_mod_cast Nat.choose_pos (Nat.le_add_left (n - 1) i)
      rw [frobergPredictedHilbert, ite_eq_left hpos, raw_low _ hj, Int.toNat_natCast]
    obtain ⟨p, hnn, hstop, hupper, hz⟩ := bounds hn hd plan ht (le_of_not_gt hj)
    by_cases hr : r ≤ p
    · let gap (k : ℕ) := (hilbert (takeForms F k) j : ℤ) - U n d k j
      have hstep : ∀ k < p, gap k ≤ gap (k + 1) := by
        intro k hk
        have hsmall : (hilbert (takeForms F k) (j-d) : ℤ) ≤ U n d k (j-d) := by
          have hnn' := (hnn (j-d) (by omega)).trans
            (raw_backwards hd hnn hk.le (j-d) (by omega))
          rw [ih (j-d) (by omega) k, frobergPredictedHilbert]
          split <;> omega
        have hdrop := hilbert_step F hF k (le_of_not_gt hj)
        unfold gap
        rw [raw_step hd, ite_eq_left (le_of_not_gt hj)]
        omega
      have hmono : ∀ a b, a ≤ b → b ≤ p → gap a ≤ gap b := by
        intro a b hab hbp
        induction hab with
        | refl => exact le_rfl
        | step hab ih' => exact (ih' (by omega)).trans (hstep _ hbp)
      have hraw : (hilbert (takeForms F r) j : ℤ) = U n d r j := by
        have hlo := hmono 0 r (Nat.zero_le _) hr
        have hhi := hmono r p hr le_rfl
        unfold gap at hlo hhi
        rw [hilbert_empty hn, raw_zero hd] at hlo
        omega
      unfold frobergPredictedHilbert
      split_ifs with hpos
      · omega
      · push Not at hpos
        obtain ⟨i, hi, hbad⟩ := hpos
        rcases hi.eq_or_lt with rfl | hlt
        · omega
        · apply hilbert_eq_zero_of_ge hn _ _ hlt.le
          rw [ih i hlt r]
          exact predicted_zero hd ⟨i, le_rfl, hbad⟩ le_rfl
    · have hr' : p + 1 ≤ r := by omega
      rw [predicted_zero hd hstop hr']
      exact Nat.eq_zero_of_le_zero ((hilbert_prefix_ge hn hr' (takeForms F r) j).trans hz.le)

end TruthMines.FrobergIntegralFlags
