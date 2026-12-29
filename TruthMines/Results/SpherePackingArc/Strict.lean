module

public import TruthMines.Results.SpherePackingArc.Transfer

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set
open SpherePackingPW

namespace SpherePackingArc

open Real

private lemma invariant {m q : ℝ} (P : CrossingPair m q) :
    q * P.ν.real {0} ^ (1/m) =
    (P.supM ^ (1/m) * q) * P.normalize.ν.real {0} ^ (1/m) := by
  rw [P.normalize_ν_zero, Real.div_rpow measureReal_nonneg P.supM_pos.le]
  have hm := Real.rpow_pos_of_pos P.supM_pos (1/m)
  field_simp

private lemma small_power {m c a : ℝ} (hm : 0 < m) (ha : 0 ≤ a)
    (h : a ≤ Real.exp (-(m*c))) :
    a^(1/m) ≤ Real.exp (-c) := by
  refine (Real.rpow_le_rpow ha h (by positivity : (0:ℝ) ≤ 1/m)).trans (le_of_eq ?_)
  rw [← Real.exp_mul]
  congr 1
  field_simp

/-- A strict improvement in the scale-invariant periodic packing parameter.
The margin and dimension threshold work for every period lattice and motif. -/
theorem strict_periodic :
    ∃ B M : ℝ, 0 < B ∧ B < pCrit ∧
      ∀ {n : ℕ}, 1 ≤ n → M ≤ (n:ℝ)/2 →
      ∀ {L : Submodule ℤ (Euc n)}, IsFullRankLattice L →
      ∀ {S : Finset (Euc n)}, S.Nonempty →
      ∀ {r : ℝ}, 0 < r → sep L S r →
        (π*r^2/((n:ℝ)/2)) * ((S.card:ℝ)/covol L) ^ (2/(n:ℝ)) ≤ B := by
  obtain ⟨b,hb,hw⟩ := displaced
  obtain ⟨δ₁,M₁,h₁,huniform⟩ := periodic_normalized_arc
  obtain ⟨c,δ₂,M₂,hc,h₂,hatom⟩ := atom_small (div_pos saving_pos (by norm_num : (0:ℝ)<4)) hb
  let α := min δ₁ δ₂
  have ha : 0 < α := lt_min h₁ h₂
  let β := min δ₂ (pCrit * (Real.exp c-1)/2)
  have he := Real.one_lt_exp_iff.mpr hc
  have hβ : 0 < β := lt_min h₂ (half_pos (mul_pos pCrit_pos (sub_pos.mpr he)))
  have hsmall : (pCrit+β) * Real.exp (-c) < pCrit := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_iff₀ (Real.exp_pos c)]
    linarith [show β ≤ pCrit*(Real.exp c-1)/2 from min_le_right _ _,
      mul_pos pCrit_pos (sub_pos.mpr he)]
  obtain ⟨M₃,_,exclude⟩ := no_normalized_crossing_pair_above_pCrit hβ
  let B := max (pCrit-α) ((pCrit+β) * Real.exp (-c))
  have hB : 0 < B := lt_of_lt_of_le
    (mul_pos (add_pos pCrit_pos hβ) (Real.exp_pos _)) (le_max_right _ _)
  refine ⟨B,max M₁ (max M₂ M₃),hB,max_lt (by linarith) hsmall,?_⟩
  intro n hn hm L hL S hS r hr hs
  let m := (n:ℝ)/2
  let P := periodicCrossingPair hn hL hS hr hs
  let q := P.supM ^ (1/m) * (π*r^2/m)
  have hm0 : 0 < m := P.hm
  have hq0 : 0 < q := P.normalize.hq
  simp only [max_le_iff] at hm
  have hupp : q ≤ pCrit + β := le_of_not_gt fun h =>
    (exclude hm.2.2 h.le).false P.normalize
  rw [← periodicCrossingPair_nu_zero hn hL hS hr hs, show 2/(n:ℝ) = 1/m by
    unfold m; ring]
  change _ * P.ν.real {0} ^ (1/((n:ℝ)/2)) ≤ B
  rw [invariant P]
  change q * P.normalize.ν.real {0} ^ (1/m) ≤ B
  rcases le_or_gt q (pCrit - α) with h|h
  · have hle : P.normalize.ν.real {0} ≤ 1 := by
      rw [P.normalize_ν_zero, div_le_iff₀ P.supM_pos, one_mul]
      exact P.ν_zero_le_supM
    have hrp := Real.rpow_le_rpow measureReal_nonneg hle
      (by positivity : (0:ℝ) ≤ 1/m)
    rw [Real.one_rpow] at hrp
    exact (mul_le_of_le_one_right hq0.le hrp).trans (h.trans (le_max_left _ _))
  have hclose : |q-pCrit| ≤ δ₂ := by
    have h1 : α ≤ δ₂ := min_le_right _ _
    have h2 : β ≤ δ₂ := min_le_left _ _
    rw [abs_le]
    constructor <;> linarith
  have hq : pCrit - δ₁ ≤ q := le_trans (by linarith [show α ≤ δ₁ from min_le_left _ _]) h.le
  have hu := huniform hn hL hS hr hs hm.1 hq
  have hν := hatom P.normalize hm.2.1 hclose (fun ε hε hεb y hy =>
    hu _ (hw ε hε hεb y hy))
  exact (mul_le_mul hupp (small_power hm0 measureReal_nonneg hν)
    (Real.rpow_nonneg measureReal_nonneg _) (add_pos pCrit_pos hβ).le).trans (le_max_right _ _)

end SpherePackingArc
