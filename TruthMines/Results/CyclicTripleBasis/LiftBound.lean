module

public import TruthMines.Results.CyclicTripleBasis.Repair

/-! # The finite estimate before passing to the counting constant -/

@[expose] public section

open Finset
open scoped Classical

namespace TruthMines.Results.CyclicTripleBasis.Design

variable {V S : Type} [Fintype V] [Fintype S] {q L : ℕ} [NeZero q]
    {D : Design V S q}

namespace Frame

variable (F : D.Frame L)

lemma bounds : (Fintype.card S * L ^ 3) ^ dim q ≤ F.M ∧
    F.M ≤ Fintype.card S * copies q (Fintype.card S) L ^ 3 := by
  constructor
  · simpa only [M, prod_const, card_univ, row_card] using
      prod_le_prod (s := univ) (f := fun _ => Fintype.card S * L ^ 3) (g := F.m)
        (fun i _ => F.low i)
  · have H : F.M ≤ width (Fintype.card S) L ^ dim q := by
      simpa only [M, prod_const, card_univ, row_card] using
        prod_le_prod (s := univ) (f := F.m) (g := fun _ => width (Fintype.card S) L)
          (fun i _ => F.high i)
    apply H.trans
    unfold width copies dim
    simp only [mul_pow, ← pow_mul]
    rw [pow_succ (Fintype.card S) (q * 3), mul_comm 3 (q * 3 + 1)]
    exact le_of_eq (by ring)

lemma covered [Nonempty S] {t : ℕ} (ht : 0 < t) (hV : Fintype.card V ^ 3 ≤ t ^ 3 * q)
    (hl : q ≤ L) (hh : 512 * (hits (fun s => ¬D.good s) * Fintype.card S) ≤ (q : ℝ)) :
    ∃ B : Finset (ZMod (q * F.M)), IsTripleBasis B ∧
      B.card ^ 3 ≤ (t + 1) ^ 3 * q * copies q (Fintype.card S) L ^ 3 := by
  let H := univ.filter (fun s => ¬D.good s)
  have hc : H.card ≤ q := (card_le_univ _).trans (ZMod.card q).le
  have hx : H.card ≤ copies q (Fintype.card S) L := by
    have H' : H.card ≤ L+1 := (hc.trans hl).trans (Nat.le_succ _)
    exact (H'.trans (Nat.le_self_pow (by unfold dim; omega) _)).trans
      (Nat.le_mul_of_pos_left _ (pow_pos Fintype.card_pos _))
  have hg : 512 * (H.card * Fintype.card S) ≤ q := by
    rw [hits_filter] at hh
    exact_mod_cast hh
  have : NeZero F.M := ⟨F.pos.ne'⟩
  obtain ⟨A, hA, ha⟩ := F.good_cover
  apply combine_covers F.coprime H ht hV Fintype.card_pos hx F.bounds.2 hg A hA
  intro s hs
  exact ha s (by simpa [H] using hs)

end Frame

/-- An arithmetic progression of scales. There are g slots and at most
t times the cube root of q vertices. We charge one extra such unit for
the exceptional marks. -/
theorem finite_estimate (D : Design V S q) [Nonempty S] {t : ℕ} (ht : 0 < t)
    (hV : Fintype.card V ^ 3 ≤ t ^ 3 * q)
    (hh : 512 * (hits (fun s => ¬D.good s) * Fintype.card S) ≤ (q : ℝ)) :
    ∃ p : ℕ, 0 < p ∧ ∃ N : ℕ, ∀ L ≥ N, p ∣ L →
      ∃ n : ℕ, 0 < n ∧ q * (Fintype.card S * L ^ 3) ^ dim q ≤ n ∧
        ∃ B : Finset (ZMod n), IsTripleBasis B ∧
          B.card ^ 3 ≤ (t + 1) ^ 3 * q * copies q (Fintype.card S) L ^ 3 := by
  obtain ⟨p, hp, M, hf⟩ := D.large_frames
  refine ⟨p, hp, max M q, ?_⟩
  intro L hL h
  obtain ⟨F⟩ := hf L (by omega) h
  exact ⟨q * F.M, Nat.mul_pos (NeZero.pos _) F.pos, Nat.mul_le_mul_left _ F.bounds.1,
    F.covered ht hV (by omega) hh⟩

end TruthMines.Results.CyclicTripleBasis.Design
