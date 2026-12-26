module

public import TruthMines.Results.PrescribedBases.Products

/-! # An additive enlargement of the digit length absorbs all carry errors -/

@[expose] public section

open Finset TruthMines.Results.FixedOrderBases TruthMines.Results.CyclicTripleBasis
open scoped Classical

namespace TruthMines.Results.PrescribedBases

def gapFactor (k d B : ℕ) := (k+1)*d + 1 + B
def padding (q k d B : ℕ) := 4 * (k+1) * (q * dim q k) * gapFactor k d B + 1
def enlargement (q k d B : ℕ) := 2 * padding q k d B + B + 1

variable {g k t x d B q K : ℕ}

lemma gap_bound (h : 0 < g * (x+d)^k) :
    g * (x+d)^(k+1) + 1 + B ≤ g * x^(k+1) + gapFactor k d B * (g * (x+d)^k) := by
  calc
    _ ≤ g * (x^(k+1) + (k+1)*d*(x+d)^k) + 1 + B :=
      Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left g (power_increment x d k)) _) _
    _ = g * x^(k+1) + (k+1)*d*(g * (x+d)^k) + (1+B) := by ring
    _ ≤ g * x^(k+1) + (k+1)*d*(g * (x+d)^k) + (1+B)*(g * (x+d)^k) :=
      Nat.add_le_add_left (Nat.le_mul_of_pos_right _ h) _
    _ = _ := by unfold gapFactor; ring

lemma slack (h : 0 < g * t ^ k) :
    g * t^(k+1) + 1 + B + 2 * (K * (g * t^k)) < g * (t + (2*K+B+1) + 1)^(k+1) := by
  apply lt_of_lt_of_le _ (Nat.mul_le_mul_left g
    (show (t+(2*K+B+1)+1) * t^k ≤ (t+(2*K+B+1)+1)^(k+1) from by
      rw [pow_succ' _ k]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)))
  rw [pow_succ' t k]
  have hh := Nat.le_mul_of_pos_right (B+2) h
  nlinarith

lemma small_shift (hk : 4*K ≤ t) (g : ℕ) :
    4 * (K * (g * t^k)) ≤ g * t^(k+1) + 1 := by
  rw [pow_succ']
  apply le_trans _ (Nat.le_succ _)
  exact (le_of_eq (show 4*(K*(g*t^k)) = g*(4*K*t^k) by ring)).trans
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hk))

namespace Plan.Frame

variable {V S : Type} {b n : ℕ} [Fintype V] [Fintype S] [Nonempty S] [NeZero q]
    {D : Plan V S q b k}

theorem accurate_of_size (hk : 0 < k) (hg : g = Fintype.card S)
    (F : D.Frame (g * (x+d)^(k+1) + 1) B)
    (hn : q * (g * x^(k+1)) ^ dim q k ≤ n)
    (hn' : n ≤ q * (g * (x+d)^(k+1)) ^ dim q k)
    (hs : 4 * padding q k d B ≤ x+d)
    (hl : 4 * (dim q k * B * D.rowBound + B + 1) ≤ x+d)
    (hw : 2 * (k+1) * (enlargement q k d B + 1) ≤ x+d) :
    F.Accurate n (x+d+enlargement q k d B) (padding q k d B * (g * (x+d)^k)) := by
  subst g
  let g := Fintype.card S
  have ha : 0 < g := Fintype.card_pos
  have ht : 0 < x+d := by unfold padding at hs; omega
  have hu : 0 < g*(x+d)^k := by positivity
  have hp : 0 < padding q k d B := Nat.succ_pos _
  refine ⟨?_, ?_, small_shift hs g, ?_, slack hu, ?_⟩
  · exact hn'.trans (Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left (Nat.le_succ _) _).trans F.bounds.1))
  · have hh : g*x^(k+1) ≤ g*(x+d)^(k+1)+1 := by
      apply le_trans _ (Nat.le_succ _)
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_add_right _ _) _)
    have hc := scale_loss F hh (gap_bound hu) hn
    rw [mul_assoc (4 * (k+1))]
    apply (Nat.mul_le_mul_left _ hc).trans
    unfold padding
    exact le_of_eq_of_le (by ring) (show F.M *
      (4 * (k+1) * (q * dim q k) * gapFactor k d B * (g * (x+d)^k)) ≤ _ by gcongr; omega)
  · exact hl.trans (((Nat.le_self_pow hk.ne' _).trans (Nat.le_mul_of_pos_left _ ha)).trans
      (Nat.le_mul_of_pos_left _ hp))
  · have hh := Nat.mul_le_mul_left g (power_double hw)
    unfold Lift.width
    rw [add_assoc (x+d)]
    dsimp [g] at hh
    nlinarith

end Plan.Frame

end TruthMines.Results.PrescribedBases
