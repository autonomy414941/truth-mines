module

public import TruthMines.Results.PrescribedBases.Budget

/-! # Cost at one admissible scale -/

@[expose] public section

open Finset TruthMines.Results.FixedOrderBases TruthMines.Results.CyclicTripleBasis
open scoped Classical

namespace TruthMines.Results.PrescribedBases

variable {V S : Type} {q b k g L n P B R t : ℕ}

lemma copies_ge (q k L : ℕ) (hg : 0 < g) : L+1 ≤ copies q k g L :=
  Nat.le_mul_of_pos_right _ (pow_pos (Nat.mul_pos hg (by positivity)) _)

lemma copies_power (q k g L : ℕ) :
    g * copies q k g L ^ (k+1) = Lift.width k g L ^ dim q k := by
  rw [copies, dim, mul_pow, ← pow_mul, pow_succ (Lift.width k g L), mul_comm _ (Lift.width k g L),
    ← mul_assoc]
  rfl

namespace Plan.Frame

variable [Fintype V] [Fintype S] [Nonempty S] [NeZero q] [NeZero n] {D : Plan V S q b k}
    {F : D.Frame P B}

theorem Accurate.finite (hF : F.Accurate n L R)
    (ht : 0 < t) (hv : Fintype.card V ^ (k+1) ≤ t ^ (k+1) * q)
    (hn : 2 * shifts (k+1) ≤ n) (hL : shifts (k+1) * (2 * Fintype.card V + 1) ≤ L+1)
    {H : Finset ℕ} (hm : H.card ≤ L+1) (hq : allowance k (Fintype.card S) * H.card ≤ q)
    (hH : ∀ j < q, j ∉ H → Interior D.ok b (k+2) j) :
    ∃ B : Finset (ZMod n), Restricted (k+1) B ∧
      B.card ^ (k+1) ≤ (t+1) ^ (k+1) * q * copies q k (Fintype.card S) L ^ (k+1) := by
  have hh : 0 < H.card := by
    refine card_pos.mpr ⟨0, ?_⟩
    by_contra he
    obtain ⟨s,_,hl,_⟩ := hH 0 (NeZero.pos _) he
    omega
  have hx := copies_ge q k L (Fintype.card_pos (α := S))
  have hu : F.M ≤ Fintype.card S * copies q k (Fintype.card S) L ^ (k+1) := by
    rw [copies_power]
    exact F.bounds.2.trans (Nat.pow_le_pow_left
      ((Nat.le_add_right _ _).trans hF.space.le) _)
  obtain ⟨A,U,Z,hA,hZ,hs,hy⟩ := hF.main
  obtain ⟨v,C,hv',hc,hcover⟩ := repair_cells n H Fintype.card_pos (hm.trans hx) F.pos hu
  have hb := from_reaches F.pos hF.upper
    (fun y h₁ h₂ => hy y (hH _ h₁ h₂)) hcover
  exact finish ht hn Fintype.card_pos hh hv' hq hL hx hv hA hc hZ hs hb

end Plan.Frame

end TruthMines.Results.PrescribedBases
