module

public import TruthMines.Results.BlackwellSharp.Yield

/-!
# Choosing the group size before the rate deficit

First choose a small q and a target yield β such that β q is close to
one and the per-silence entropy budget still has slack. A large group
absorbs the weight disclosure and stopping offset. A long finite tape
suffices for every weight of this fixed group.
-/

@[expose] public section

noncomputable section

namespace TruthMines.BMC.Corner.Sharp

open TruthMines.Core.InformationTheory.BinaryMultiplyingChannel Finset Filter Real
open scoped Classical

private theorem group_size {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∃ k : ℕ, 0 < k ∧ log (k+1) + b ≤ k*a := by
  obtain ⟨m,hm⟩ := exists_nat_gt ((2+b)/a + 1)
  have hp := div_pos (show 0 < 2+b by linarith) ha
  have hh : (1:ℝ) < m := by linarith
  have hm' : (0:ℝ) < m := by linarith
  refine ⟨m^2,pow_pos (Nat.cast_pos.mp hm') _,?_⟩
  have hl : log ((m:ℝ)^2+1) ≤ log ((m+1:ℝ)^2) := log_le_log (by positivity) (by linarith)
  rw [log_pow] at hl
  have he := (div_lt_iff₀ ha).mp (show (2+b)/a < m by linarith)
  push_cast at hl ⊢
  linarith [log_le_sub_one_of_pos (show (0:ℝ) < m+1 by positivity),
    mul_le_mul_of_nonneg_right hh.le hb.le,mul_lt_mul_of_pos_left he hm']

private theorem parameters {c : ℝ} (hc : c < 1) :
    ∃ (l : ℕ) (β : ℝ), let q := 1/(l:ℝ)
                       0 < l ∧ 0 < β ∧ q ≤ 1/8 ∧ c < β*q ∧ charge q * β < log 2 := by
  let z := (1 + max c 0)/2
  have hz : 0 < z := by unfold z; linarith [le_max_right c 0]
  have hz' : z < 1 := by unfold z; linarith [max_lt hc zero_lt_one]
  have hc' : c < z := by unfold z; linarith [le_max_left c 0]
  let a := (1-z)*log 2
  have ha : 0 < a := mul_pos (sub_pos.mpr hz') ln2_pos
  obtain ⟨l,hl⟩ := exists_nat_gt (8+10/a)
  have hh : (8:ℝ) < l := by linarith [show 0 < 10/a by positivity]
  have hp : (0:ℝ) < l := by linarith
  let q := 1 / (l:ℝ)
  have hq : 0 < q := by unfold q; positivity
  have h₁ : q ≤ 1/8 := (one_div_lt_one_div_of_lt (by norm_num) hh).le
  have h₂ : 10*q < a := by
    unfold q
    rw [← mul_div_assoc,div_lt_iff₀ hp]
    linarith [(div_lt_iff₀ ha).mp (show 10/a < l by linarith)]
  refine ⟨l,z/q,Nat.cast_pos.mp hp,div_pos hz hq,h₁,?_,?_⟩
  · rwa [show z/q*(1/(l:ℝ)) = z by exact div_mul_cancel₀ _ hq.ne']
  · change charge q * (z/q) < log 2
    rw [div_eq_mul_inv,← mul_assoc,← div_eq_mul_inv,div_lt_iff₀ hq,charge]
    have h₃ : 10*q*z < a := (mul_lt_of_lt_one_right (by positivity) hz').trans h₂
    unfold a at h₃
    linarith [mul_lt_mul_of_pos_left h₃ hq]

theorem near_full {c : ℝ} (hc : c < 1) :
    ∃ q β d : ℝ, 0 < q ∧ 0 < β ∧ 0 < d ∧ c < β*q ∧ Scheme q β d := by
  obtain ⟨l,β,hl,hb,hs,hc',h⟩ := parameters hc
  let q := 1 / (l:ℝ)
  have hq : 0 < q := by unfold q; positivity
  have : Nonempty (Fin l) := Fin.pos_iff_nonempty.mp hl
  obtain ⟨k,hk,hk'⟩ := group_size (sub_pos.mpr h) (offset_pos hq 0)
  have hb' : charge q * (k*β) ≤ k*log 2 - log (k+1) - offset q 0 := by
    change log (k+1) + offset q 0 ≤ k*(log 2 - charge q * β) at hk'
    linarith
  obtain ⟨n,hn⟩ := exists_nat_gt (k*log 2 / q^2)
  have he : q = 1 / mass (Fin l) := by simp [q,mass]
  have hn' : k * log 2 ≤ offset q n :=
    ((div_lt_iff₀ (by positivity)).mp hn).le.trans (le_add_of_nonneg_left (by positivity))
  obtain ⟨d,hd,hg⟩ := make_scheme (Fin l) he hs hk hn' hb.le hb'
  exact ⟨q,β,d,hq,hb,hd,hc',hg⟩

end TruthMines.BMC.Corner.Sharp
