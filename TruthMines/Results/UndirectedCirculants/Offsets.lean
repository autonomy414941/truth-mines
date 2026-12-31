module

public import TruthMines.Results.UndirectedCirculants.Boxes


/-! # Pairwise coprime row sizes with a prescribed factor -/

@[expose] public section

open Finset TruthMines.Results.CirculantBases TruthMines.Results.FixedOrderBases TruthMines.Results.CyclicTripleBasis
open Filter
open scoped Classical

namespace TruthMines.Results.UndirectedCirculants

variable {D k P : ℕ}

private lemma regular_pair (hd : k.factorial ∣ D) (hp : D ∣ P) {i j : Fin k} (h : i < j) :
    (P + delta D (some i)).Coprime (P + delta D (some j)) := by
  let m := P + 1
  have hc : (m + D * i.val).Coprime D := by
    rw [Nat.coprime_comm, Nat.coprime_add_mul_left_right, Nat.coprime_add_iff_right hp]
    exact Nat.coprime_one_right _
  have hh : j.val - i.val ∣ D :=
    (Nat.dvd_factorial (Nat.sub_pos_of_lt h) ((Nat.sub_le _ _).trans j.isLt.le)).trans hd
  simp only [delta, Option.elim_some, ← add_assoc]
  rw [← Nat.coprime_sub_self_right (Nat.add_le_add_left (Nat.mul_le_mul_left D h.le) m),
    Nat.add_sub_add_left, ← Nat.mul_sub]
  exact hc.mul_right (Nat.Coprime.of_dvd_right hh hc)

/-- One row has size P, all others have sizes P + 1 + Di.
The step includes each nonzero offset as a factor. -/
theorem scales (hD : 0 < D) (hd : k.factorial ∣ D) :
    ∃ B : ℕ, ∀ X : ℕ, ∃ P : ℕ, X < P ∧ D ∣ P ∧
      (∀ j : Option (Fin k), P + delta D j ≤ X + B) ∧
      Pairwise (fun i j : Option (Fin k) => (P + delta D i).Coprime (P + delta D j)) := by
  let step := D * ∏ i : Fin k, delta D (some i)
  have hs : 0 < step := Nat.mul_pos hD (prod_pos fun i _ => by simp [delta])
  let B := D + step + 1 + D*k
  refine ⟨B, fun X => ?_⟩
  let P := D + step * (X / step + 1)
  have hp : D ∣ P := dvd_add (dvd_refl D) (dvd_mul_of_dvd_left (dvd_mul_right D _) _)
  have hX := Nat.mod_add_div X step
  have hle := Nat.mod_lt X hs
  have hP : P = D + step * (X / step) + step := by unfold P; ring
  have hc (i : Fin k) : P.Coprime (P + delta D (some i)) := by
    have hu : delta D (some i) ∣ step := dvd_mul_of_dvd_right
      (dvd_prod_of_mem (fun j : Fin k => delta D (some j)) (mem_univ i)) _
    rw [Nat.coprime_self_add_right, Nat.coprime_comm, Nat.coprime_add_iff_left
      (dvd_mul_of_dvd_left hu (X / step + 1)), Nat.coprime_comm]
    simp [delta, Nat.coprime_add_mul_left_right]
  refine ⟨P, by omega, hp, ?_, ?_⟩
  · rintro (_ | i)
    · simp [delta]; unfold B; omega
    · have h := Nat.mul_le_mul_left D i.isLt.le
      simp only [delta, Option.elim_some]
      unfold B
      omega
  · rintro (_ | i) (_ | j) hij
    · exact (hij rfl).elim
    · simpa only [delta, Option.elim_none, add_zero] using hc j
    · simpa only [delta, Option.elim_none, add_zero] using (hc i).symm
    · rcases lt_or_gt_of_ne (show i ≠ j from fun e => hij (congrArg some e)) with h | h
      · exact regular_pair hd hp h
      · exact (regular_pair hd hp h).symm

end TruthMines.Results.UndirectedCirculants
