module

public import TruthMines.Results.MetricVoting.ThreeTypes.Leaders
public import TruthMines.Results.MetricVoting.ThreeTypes.Normalize
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Eliminating the entire residual region of the certificate -/

@[expose] public section

namespace TruthMines.MetricVoting.ThreeTypes

open Finset
open scoped Classical

variable {O : I → I → ℕ} {a x h b : Vec} {u : Slot → ℝ} {L : ℝ}

theorem no_near (hf : TwoLevel.Family 0 (1+2*L)) (hL : ref ≤ L) (hl : L ≤ 0.557)
    (ho : Valid O) (top : ∀ i, O i i = 0)
    (ha : ∀ v, 0 ≤ a v) (hs : ∑ v, a v = 1)
    (hx : ∀ i, 0 ≤ x i) (hh : ∀ i, 0 ≤ h i) (hb : ∀ i, 0 ≤ b i)
    (hu : ∀ s, 0 ≤ u s) (hok : ∀ s, ¬Allowed O s → u s = 0)
    (col : ∀ i, target L a x h b (total u) < leader O a x h b u i)
    (avg : total u * target L a x h b (total u) ≤
      (total u)^2 / 2 + ∑ s, u s * income a x h b s)
    (near : Near O a x h b u) : False := by
  let n := total u + ∑ i, x i
  obtain ⟨hn,hsum,i,j,k,hij,hik,hjk,oi,oj,ok,ai,aj,ak,xi,xj,xk⟩ := near
  have tr : Three i j k := ⟨hij,hik,hjk⟩
  have nt : n = total u+x i+x j+x k := by unfold n; rw [tr.sum]; ring
  have abc : a i+a j+a k = 1 := (tr.sum a).symm.trans hs
  have box : Box (x k/n) (x j/n) (x i/n) (a i) (a j) (a k) L := by
    rw [abs_le] at ai aj ak xi xj xk
    change 0.556317685 ≤ L at hL
    unfold n
    constructor <;> linarith only [ai,aj,ak,xi,xj,xk,abc,hL,hl]
  obtain ⟨di,dj,dk⟩ := leader_bounds tr ho top oi oj ok ha hs hh hok x b
  have avg' := average_charge tr ha hx hh hb hu
  dsimp only at avg'
  rw [tr.sum] at hsum
  have e (i : I) := add_nonneg (hb i) (hh i)
  apply normalize (t₀:=delay a u i) (M:=target L a x h b (total u)) hf box hn nt
    (e i) (e j) (e k) hsum (delay_nonneg ha hu j) (delay_nonneg ha hu k)
  · unfold target
    rw [tr.sum,nt]
    ring
  · linarith only [col i,di]
  · linarith only [col j,dj]
  · linarith only [col k,dk]
  · linarith only [avg,avg']

theorem target_mono {t : ℝ} (hL : ref ≤ L) (ht : 0 ≤ t)
    (hav : ∀ v, 0 ≤ a v) (hs : ∑ v, a v = 1)
    (hx : ∀ i, 0 ≤ x i) (hh : ∀ i, 0 ≤ h i) (hb : ∀ i, 0 ≤ b i) :
    target ref a x h b t ≤ target L a x h b t := by
  apply mul_le_mul_of_nonneg_right hL
  refine add_nonneg ht (sum_nonneg fun i _ => add_nonneg ?_ ?_)
  · exact mul_nonneg (sub_nonneg.mpr (le_trans
      (single_le_sum (f:=a) (fun v _ => hav v) (mem_univ i)) hs.le)) (hx i)
  · exact mul_nonneg (hav i) (add_nonneg (hb i) (hh i))

theorem exclude (hc : Certificate) (hf : TwoLevel.Family 0 (1+2*L))
    (hL : ref ≤ L) (hl : L ≤ 0.557)
    (ho : Valid O) (top : ∀ i, O i i = 0)
    (ha : ∀ v, 0 < a v) (hs : ∑ v, a v = 1)
    (lead : ref * (∑ v, a v / (1-a v)) < 1)
    (hx : ∀ i, 0 ≤ x i) (hh : ∀ i, 0 ≤ h i) (hb : ∀ i, 0 ≤ b i)
    (hu : ∀ s, 0 ≤ u s) (hok : ∀ s, ¬Allowed O s → u s = 0)
    (bs : ∑ i, b i ≤ total u)
    (be : ∀ i, b i ≤ weight u (fun s => ¬outPair s i))
    (col : ∀ i, target L a x h b (total u) < leader O a x h b u i)
    (avg : total u * target L a x h b (total u) ≤
      (total u)^2 / 2 + ∑ s, u s * income a x h b s)
    (pr : ∀ v w d : I, v ≠ w → v ≠ d → w ≠ d → O v w = 1 →
      ∀ c : ℝ, (c = 0 ∨ c = 1/8) → a v ≤ a d+c → 17*a w+3*c ≤ 7 →
        PrefixCheck a x h b u v w d c) : False := by
  have ht : 0 ≤ total u := sum_nonneg fun s _ => hu s
  have hav (v : I) := (ha v).le
  have le := target_mono hL ht hav hs hx hh hb
  refine no_near hf hL hl ho top hav hs hx hh hb hu hok col avg ?_
  exact hc O a x h b u ho top ha hs lead hx hh hb hu hok bs be
    (fun i => le.trans_lt (col i))
    (sub_nonneg.mpr ((mul_le_mul_of_nonneg_left le ht).trans avg)) pr

end TruthMines.MetricVoting.ThreeTypes
