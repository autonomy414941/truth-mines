module

public import TruthMines.BlackwellPayload.Supremum

/-!
# The rate inequality

If a strict gap persisted at the supremum, choose a finite
initial code close enough to that supremum, then choose the
list multiplicity large enough to absorb all overhead.
-/

@[expose] public section

noncomputable section

namespace TruthMines.BMC.Payload

open Finset Filter Real
open scoped Classical

open Feedback

private theorem estimate {n t m u : ℕ} {r : ℝ} (hn : 0 < n) (ht : t ≤ n)
    (hn' : n+1 ≤ 2^t) (hm : m ≤ n) (hr : log 2 / 3 ≤ r) (hr' : r ≤ best)
    (hc : r*u ≤ (n:ℝ)*log 2 + m*price best + 13*t*log 2)
    (hx : Exact (Msg n m) (n+u))
    (hs : n * log (1 + exp (-price best)) ≤ log (Fintype.card (Msg n m)) - n*log 2 -
      m*price best + log ((n:ℝ)+1)) :
    n*(log (1 + exp (-price best)) - best) ≤
      48*(n:ℝ)*(best-r) + 14*t*log 2 := by
  let : Nonempty (Msg n m) := inhabited hm
  have hh := code_bound (by omega) hx
  rw [Nat.cast_add] at hh
  have hu : (u:ℝ) ≤ 48*n := by
    have ha : (t:ℝ) ≤ n := by exact_mod_cast ht
    have hb : (m:ℝ) ≤ n := by exact_mod_cast hm
    have hp : price best ≤ 2*log 2 := (price_upper
      (by linarith only [log_two,best_lower])).trans (by linarith only [best_le])
    apply le_of_mul_le_mul_right _ log_two
    linarith only [hc,mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg (α := ℝ) u),
      mul_le_mul_of_nonneg_right ha log_two.le,
      mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg (α := ℝ) m),
      mul_le_mul_of_nonneg_right hb log_two.le]
  have hg := log_of_bound (Nat.succ_pos n) hn'
  rw [Nat.cast_succ] at hg
  linarith only [hs,hg,hh,hc,mul_le_mul_of_nonneg_right hu (sub_nonneg.mpr hr')]

theorem fixed_point : log (1 + exp (-price best)) ≤ best := by
  by_contra! h
  let g := log (1 + exp (-price best)) - best
  have hg : 0 < g := sub_pos.mpr h
  have hh : max (best - g/100) (log 2 / 3) < best := by
    exact max_lt (by linarith) (by linarith only [best_lower,log_two])
  obtain ⟨r,h₁,h₂⟩ := exists_lt_of_lt_csSup (s := rates) ⟨_,base_rate⟩ hh
  have hr : r ≤ best := le_csSup finite_bdd h₁
  obtain ⟨l,a,hl,ha,hc,hx⟩ := h₁
  obtain ⟨h₃,h₄⟩ := max_lt_iff.mp h₂
  obtain ⟨K,hK⟩ := exists_nat_gt (30*log 2/g)
  have he := (div_lt_iff₀ hg).mp hK
  have hK' : 0 < K := Nat.cast_pos (α := ℝ) |>.mp
    ((div_pos (mul_pos (by norm_num) log_two) hg).trans hK)
  obtain ⟨t,hw⟩ := wide hK' hl
  obtain ⟨m,hm,hs⟩ := select (K*t) (price best)
  obtain ⟨u,hu,hu'⟩ := length hK' hw hm (by linarith only [h₄,log_two] : 0 < r)
    hr best_le hl ha hc hx
  have ht := hw.pos
  have hn := Nat.mul_pos hK' ht
  have hq := estimate hn (Nat.le_mul_of_pos_left _ hK') hw.overhead hm h₄.le hr hu hu' hs
  have hd : best-r < g/100 := by linarith only [h₃]
  have hj := mul_lt_mul_of_pos_left hd (Nat.cast_pos (α := ℝ) |>.mpr hn)
  have hk := mul_lt_mul_of_pos_right he (Nat.cast_pos (α := ℝ) |>.mpr ht)
  rw [Nat.cast_mul] at hq hj
  change (K:ℝ)*t*g ≤ _ at hq
  linarith only [hq,hj,hk,mul_pos (Nat.cast_pos (α := ℝ) |>.mpr ht) log_two]


end TruthMines.BMC.Payload
