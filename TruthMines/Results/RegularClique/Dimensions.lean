module

public import TruthMines.Results.RegularClique.Reduction

@[expose] public section

noncomputable section

namespace TruthMines.Results.RegularClique

open SimpleGraph Finset
open scoped Classical

lemma slots {d M : ℕ} (hd : 0 < d) (hm : 8 * d ≤ M) :
    ∃ a : ℕ, 0 < a ∧ a ≤ M ∧ 8 * (a * d) ≤ M ∧ M ≤ 16 * (a * d) := by
  let a := M / (8 * d)
  have pos : 0 < a := Nat.div_pos hm (by omega)
  have le : 8 * (a * d) ≤ M := by
    simpa only [a, mul_assoc, mul_comm, mul_left_comm] using Nat.mul_div_le M (8 * d)
  refine ⟨a, pos, Nat.div_le_self _ _, le, ?_⟩
  have lt := Nat.mod_lt M (show 0 < 8 * d by omega)
  have eu : 8 * (a * d) + M % (8 * d) = M := by
    rw [show 8 * (a * d) = 8 * d * a by ring]
    exact Nat.div_add_mod M _
  have ad : d ≤ a * d := Nat.le_mul_of_pos_left _ pos
  omega

lemma quantitative : Claim.amplification := by
  intro η _η H
  obtain ⟨W, hw⟩ := H
  refine ⟨W + 1, ?_⟩
  intro w M k s wbig fit batch klo khi circ
  let p := 2 ^ w
  let h := 2 * w
  have hp : 0 < p := by unfold p; positivity
  have hh : 0 < h := by unfold h; omega
  have hd : w < p := Nat.lt_two_pow_self
  change 16 * p ≤ M at fit
  obtain ⟨a, ha, am, au, al⟩ := slots hp (show 8 * p ≤ M by omega)
  obtain ⟨b, hb, bm, bu, bl⟩ := slots hh (show 8 * h ≤ M by unfold h; omega)
  change h + 4 ≤ k at klo
  have room : 2 * a * p + 2 * b * h + (k - (h + 4)) + 2 ≤ M := by
    rw [mul_assoc, mul_assoc 2 b]
    omega
  have ok : (a : ℝ) * b ≤ (2 : ℝ) ^ ((w : ℝ) ^ (1 + η)) := by
    apply le_trans _ batch
    rw [sq]
    exact_mod_cast Nat.mul_le_mul am bm
  have bound := hw w a b (s + 1) (by omega) ha hb ok
    (transfer_size a b p h M k s ha hb hp hh klo room circ)
  have sz : M ^ 2 ≤ 256 * (a * b * p * h) := by
    rw [sq, show 256 * (a * b * p * h) = 16 * (a * p) * (16 * (b * h)) by ring]
    exact Nat.mul_le_mul al bl
  have sz' : (M : ℝ) ^ 2 ≤ 256 * ((a * b * p * h : ℕ) : ℝ) := by exact_mod_cast sz
  change ((a * b * p * h : ℕ) : ℝ) * (w : ℝ) ^ η ≤ 32 * (((s + 1 : ℕ) : ℝ) + 1) at bound
  rw [Nat.cast_add, Nat.cast_one] at bound
  calc
    _ ≤ (256 * ((a * b * p * h : ℕ) : ℝ)) * (w : ℝ) ^ η :=
      mul_le_mul_of_nonneg_right sz' (by positivity)
    _ = 256 * (((a * b * p * h : ℕ) : ℝ) * (w : ℝ) ^ η) := by ring
    _ ≤ 256 * (32 * ((s + 1 : ℝ) + 1)) := by gcongr
    _ ≤ _ := by linarith [Nat.cast_nonneg (α := ℝ) s]

end TruthMines.Results.RegularClique
