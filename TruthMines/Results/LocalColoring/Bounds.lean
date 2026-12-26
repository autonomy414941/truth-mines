module

public import TruthMines.Results.LocalColoring.Growth
public import TruthMines.Results.OddGirthOrder.Cycles
import Mathlib.Tactic.Ring

/-!
# The diagonal and the odd-girth forms of the local coloring bound
-/

@[expose] public noncomputable section

open SimpleGraph

namespace TruthMines.Results.LocalColoring

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {d r k : ℕ}

/-- The diagonal case of Alon and Ben-Eliezer's function f₂(r,r).
Take the largest even color threshold 2m+2 at most r. -/
theorem diagonal_proof {m : ℕ} (hm : 2*m+2 ≤ r)
    (hl : ∀ x : V, (G.induce {y | G.edist x y ≤ r}).Colorable 2)
    (hχ : ¬ G.Colorable r) :
    11^m ≤ (m+1)*(2*m+2)*Fintype.card V := by
  have hc : ¬ G.Colorable ((2*m+1)*1+1) :=
    fun h ↦ hχ (h.mono (by omega))
  obtain ⟨x, hx⟩ := local_growth_proof (a := 1) (d := 2*m+1) (by decide) (by omega) hl hc
  have h := (hx r le_rfl).2.2 m 29 9 47 (by omega) (by decide) (by decide)
    (by decide) (by omega)
  have he := h.trans (Nat.mul_le_mul_left _ (Finset.card_le_univ _))
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 9^m*47^(2*m+1) from
    Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)))
  calc
    _ = (11*9*47^2)^m*47 := by rw [pow_succ 47 (2*m), pow_mul, mul_pow, mul_pow]; ring
    _ ≤ ((29+9)*(29+47)^2)^m*(29+47) :=
      Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) _) (by decide)
    _ = (29+9)^m*(29+47)^(2*m+1) := by rw [pow_succ _ (2*m), pow_mul, mul_pow, mul_assoc]
    _ ≤ _ := he
    _ = _ := by ring

private lemma dist_of_mem {x y : V} (h : y ∈ ball G x r) :
    G.Reachable x y ∧ G.dist x y ≤ r := by
  have hd := mem_ball.mp h
  have hr := reachable_of_edist_ne_top (hd.trans_lt (ENat.natCast_lt_top r)).ne
  exact ⟨hr, ENat.natCast_le_natCast.mp (hr.coe_dist_eq_edist.le.trans hd)⟩

private theorem local_of_odd_girth
    (hg : ∀ (x : V) (p : G.Walk x x), p.IsCycle → Odd p.length → 2*k+1 ≤ p.length) :
    Local G 1 k := by
  intro x j hj
  have hg' : OddGirthOrder.LongOddWalks G j := by
    apply OddGirthOrder.longOddWalks_of_cycles
    intro v p hp ho
    have := hg v p hp ho
    omega
  let b (y : V) := decide (G.dist x y % 2 = 0)
  refine ⟨fun y ↦ if b y then 1 else 0, ?_⟩
  intro y z e hy
  obtain ⟨hy₁, hy₂⟩ := dist_of_mem hy
  obtain ⟨hz₁, hz₂⟩ := dist_of_mem (step e hy)
  have hd : b y ≠ b z := by
    apply OddGirthOrder.parity_ne hy₁ hz₁ e
    intro p hp ho
    have := hg' x p ho
    rw [Nat.odd_iff] at ho
    omega
  dsimp only
  split_ifs <;> first | decide | grind

/-- Odd girth at least 2k+1 and chromatic number at least d+2 force
order at least 2k^d/d!, even counting just a suitable k-ball. -/
theorem odd_girth_proof (hd : 0 < d)
    (hg : ∀ (x : V) (p : G.Walk x x), p.IsCycle → Odd p.length → 2*k+1 ≤ p.length)
    (hχ : ¬ G.Colorable (d+1)) :
    2*k^d ≤ d.factorial*Fintype.card V := by
  have hc : ¬ G.Colorable (d*1+1) := by simpa
  obtain ⟨x, hx⟩ := growth (a := 1) (by decide) hd (local_of_odd_girth hg) hc
  have hp := (profile_power (a := 1) (by decide) hd k).trans
    (Nat.mul_le_mul_left _ ((hx k le_rfl).trans (Finset.card_le_univ _)))
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2^(d-1) from Nat.pow_pos (by decide))
  simpa only [mul_one, one_mul, show 1+1 = (2 : ℕ) from rfl, mul_assoc, mul_left_comm, mul_comm] using hp

end TruthMines.Results.LocalColoring
