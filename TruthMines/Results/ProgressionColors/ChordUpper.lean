module

public import TruthMines.Results.ProgressionColors.Upper
public import TruthMines.Results.ProgressionColors.ChordCost

/-! # A periodic quadratic construction for Erdős problem 160 -/

@[expose] public section

namespace TruthMines.Results.ProgressionColors.Chord

open Filter Real

set_option synthInstance.maxSize 1024 in
/-- An upper bound for the minimum number of colors forcing three distinct
colors on every proper four-term arithmetic progression in [1,N]. -/
theorem upper_aux :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, ∃ K : ℕ,
      (K : ℝ) ≤ exp (C * log (N:ℝ) ^ (23/31:ℝ) * log (log (N:ℝ)) ^ 3) ∧
      ∃ f : ℕ → Fin K, ∀ a d : ℕ, 1 ≤ a → 0 < d → a + 3*d ≤ N →
        3 ≤ ({f a, f (a+d), f (a+2*d), f (a+3*d)} : Finset (Fin K)).card := by
  apply interpolate (e:=31) (r:=23) (l:=3) (by decide)
  intro j N hj hN hL
  obtain ⟨t,k,m,n,D,q,p,a,b,h⟩ :
      ∃ t k m n D q p a b, Params j t k m n D q p a b :=
    ⟨_,_,_,_,_,_,_,_,_,hj,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  have he : t^31 ≤ D*k := by
    rw [h.hD, h.hm, h.hn, h.hk, show t^7*(10^8*(t^8)^2)*t^8 = 10^8*t^31 by ring]
    exact Nat.le_mul_of_pos_left _ (by norm_num)
  exact h.shell.interval hN hL he h.cost h.coloring

end TruthMines.Results.ProgressionColors.Chord
