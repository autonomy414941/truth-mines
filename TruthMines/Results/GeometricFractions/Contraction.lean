module

public import TruthMines.Results.GeometricFractions.Box
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination

/-!
# A contraction forced by two active coordinates

On a step with unequal nonnegative parameters the distance of the
ratio from 1 decreases strictly. Yet each such pair prescribes the
outgoing ratio uniquely. A pair cannot occur twice.
-/

@[expose] public section
noncomputable section

namespace TruthMines.GeometricFractions

open Filter Finset
open scoped Polynomial PowerSeries
open scoped Classical Topology

def Compatible (x y r s : ℝ) :=
  s ≠ 0 ∧ r * (1+y)^2 = s * (1+x)^2 ∧ s * y * (1+x) = x * (1+y)

private theorem positive_pair {x y r s : ℝ} (h : Compatible x y r s)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hne : x ≠ y) : 0 < x ∧ 0 < y ∧ s ≠ 1 := by
  obtain ⟨hs,_,he⟩ := h
  have hx' : 0 < x := by
    rcases hx.eq_or_lt with hz | hp
    · subst x
      simp [hs] at he
      exact False.elim (hne he.symm)
    exact hp
  have hy' : 0 < y := by
    rcases hy.eq_or_lt with hz | hp
    · subst y
      simp at he
      exact False.elim (hne he.symm)
    exact hp
  refine ⟨hx',hy',fun hz => hne ?_⟩
  subst s
  linarith

theorem Compatible.decrease {x y r s : ℝ} (h : Compatible x y r s)
    (hx : 0 ≤ x) (hy : 0 ≤ y) : |s-1| ≤ |r-1| ∧ (x ≠ y → |s-1| < |r-1|) := by
  by_cases hxy : x = y
  · subst y
    have hh := mul_right_cancel₀ (show (1+x)^2 ≠ 0 by positivity) h.2.1
    exact ⟨hh ▸ le_rfl,fun he => (he rfl).elim⟩
  have ⟨hxp,_,hs⟩ := positive_pair h hx hy hxy
  have h₁ : (r-1)*(1+y) = (s-1)*((1+x)*(1+x+y)) := by
    apply mul_right_cancel₀ (show 1+y ≠ 0 by positivity)
    linear_combination h.2.1 - (2+x+y) * h.2.2
  have hh : |s-1| < |r-1| := by
    apply lt_of_mul_lt_mul_right _ (show 0 ≤ 1+y by positivity)
    have he := congrArg (fun t : ℝ => |t|) h₁
    simp only [abs_mul,abs_of_pos (show 0 < 1+x by positivity),
      abs_of_pos (show 0 < 1+y by positivity),abs_of_pos (show 0 < 1+x+y by positivity)] at he
    rw [he]
    exact mul_lt_mul_of_pos_left (by nlinarith) (abs_pos.mpr (sub_ne_zero.mpr hs))
  exact ⟨hh.le,fun _ => hh⟩

theorem Compatible.unique {x y r s u v : ℝ} (h : Compatible x y r s) (h' : Compatible x y u v)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hne : x ≠ y) : s = v := by
  have hp := (positive_pair h hx hy hne).2.1
  exact mul_right_cancel₀ hp.ne' (mul_right_cancel₀ (show 1+x ≠ 0 by positivity)
    (h.2.2.trans h'.2.2.symm))

theorem incompatible (x y r : ℕ → ℝ) (hx : ∀ n, 0 ≤ x n) (hy : ∀ n, 0 ≤ y n)
    (f : (Set.range x).Finite) (g : (Set.range y).Finite)
    (hne : ∃ᶠ n in atTop, x n ≠ y n)
    (h : ∀ᶠ n in atTop, Compatible (x n) (y n) (r n) (r (n+1))) : False := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 h
  let T := Set.range x ×ˢ Set.range y
  have : Finite T := f.prod g
  have hex : ∃ᶠ n in atTop, ∃ t : T, x n = t.val.1 ∧ y n = t.val.2 ∧ x n ≠ y n := by
    exact hne.mono fun n hn =>
      ⟨⟨(x n,y n),⟨n,rfl⟩,⟨n,rfl⟩⟩,rfl,rfl,hn⟩
  obtain ⟨t,ht⟩ := frequently_exists.mp hex
  obtain ⟨m,hm,hmx,hmy,hne⟩ := frequently_atTop.mp ht N
  obtain ⟨n,hn,hnx,hny,hne'⟩ := frequently_atTop.mp ht (m+1)
  have he := hN n (by omega)
  have hle : |r n - 1| ≤ |r (m+1) - 1| :=
    antitoneOn_nat_Ici_of_succ_le (f := fun k => |r k - 1|)
      (fun k hk => ((hN k hk).decrease (hx k) (hy k)).1)
      (show N ≤ m+1 by omega) (show N ≤ n by omega) hn
  have hlt := (he.decrease (hx n) (hy n)).2 hne'
  rw [hnx.trans hmx.symm,hny.trans hmy.symm] at he
  exact (hlt.trans_le hle).ne (by rw [he.unique (hN m hm) (hx m) (hy m) hne])

end TruthMines.GeometricFractions
