module

public import TruthMines.Results.FixedOrderBases.Repair

/-! # The finite estimate before passing to the counting constant -/

@[expose] public section

open Finset TruthMines.Results.CyclicTripleBasis
open scoped Classical

namespace TruthMines.Results.FixedOrderBases.Lift

variable {V S : Type} [Fintype V] [Fintype S] {q k L : ℕ} [NeZero q]
    {D : Lift V S q k}

namespace Frame

variable (F : D.Frame L)

lemma bounds : (Fintype.card S * L ^ (k+1)) ^ height q k ≤ F.M ∧
    F.M ≤ Fintype.card S * copies q k (Fintype.card S) L ^ (k+1) := by
  constructor
  · simpa only [M, prod_const, card_univ, row_card] using
      prod_le_prod (s := univ) (f := fun _ => Fintype.card S * L ^ (k+1)) (g := F.m)
        (fun i _ => F.low i)
  · have H : F.M ≤ width k (Fintype.card S) L ^ height q k := by
      simpa only [M, prod_const, card_univ, row_card] using
        prod_le_prod (s := univ) (f := F.m) (g := fun _ => width k (Fintype.card S) L)
          (fun i _ => F.high i)
    apply H.trans
    unfold width copies height
    simp only [mul_pow, ← pow_mul]
    rw [pow_succ (Fintype.card S) (q * (k+1)), mul_comm (k+1) (q * (k+1) + 1)]
    exact le_of_eq (by ring)

lemma covered [Nonempty S] {t : ℕ} (ht : 0 < t) (hV : Fintype.card V ^ (k+1) ≤ t ^ (k+1) * q)
    (hl : q ≤ L) (hh : (expense k : ℝ) * (hits (fun s => ¬D.good s) * Fintype.card S) ≤ (q : ℝ)) :
    ∃ B : Finset (ZMod (q * F.M)), IsBasis (k+1) B ∧
      B.card ^ (k+1) ≤ (t + 1) ^ (k+1) * q * copies q k (Fintype.card S) L ^ (k+1) := by
  let H := univ.filter (fun s => ¬D.good s)
  have hc : H.card ≤ q := (card_le_univ _).trans (ZMod.card q).le
  have hx : H.card ≤ copies q k (Fintype.card S) L := by
    have H' : H.card ≤ L+1 := (hc.trans hl).trans (Nat.le_succ _)
    exact (H'.trans (Nat.le_self_pow (by unfold height; omega) _)).trans
      (Nat.le_mul_of_pos_left _ (pow_pos Fintype.card_pos _))
  have hg : expense k * (H.card * Fintype.card S) ≤ q := by
    rw [hits_filter] at hh
    exact_mod_cast hh
  have : NeZero F.M := ⟨F.pos.ne'⟩
  obtain ⟨A, hA, ha⟩ := F.good_cover
  apply combine_covers F.coprime H ht hV Fintype.card_pos hx F.bounds.2 hg A hA
  intro s hs
  exact ha s (by simpa [H] using hs)

end Frame

/-- An arithmetic progression of scales. There are g slots and at most
t times the (k+1)-st root of q vertices. We charge one extra such unit for
the exceptional marks. -/
theorem finite_estimate (D : Lift V S q k) (hk : 0 < k) [Nonempty S] {t : ℕ} (ht : 0 < t)
    (hV : Fintype.card V ^ (k+1) ≤ t ^ (k+1) * q)
    (hh : (expense k : ℝ) * (hits (fun s => ¬D.good s) * Fintype.card S) ≤ (q : ℝ)) :
    ∃ p : ℕ, 0 < p ∧ ∃ N : ℕ, ∀ L ≥ N, p ∣ L →
      ∃ n : ℕ, 0 < n ∧ q * (Fintype.card S * L ^ (k+1)) ^ height q k ≤ n ∧
        ∃ B : Finset (ZMod n), IsBasis (k+1) B ∧
          B.card ^ (k+1) ≤ (t + 1) ^ (k+1) * q * copies q k (Fintype.card S) L ^ (k+1) := by
  obtain ⟨p, hp, M, hf⟩ := D.large_frames hk
  refine ⟨p, hp, max M q, ?_⟩
  intro L hL h
  obtain ⟨F⟩ := hf L (by omega) h
  exact ⟨q * F.M, Nat.mul_pos (NeZero.pos _) F.pos, Nat.mul_le_mul_left _ F.bounds.1,
    F.covered ht hV (by omega) hh⟩

end TruthMines.Results.FixedOrderBases.Lift
