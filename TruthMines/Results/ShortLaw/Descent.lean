module

public import TruthMines.Results.ShortLaw.Ladder

/-!
# Descending induction on the admissible mass of long powers
-/

@[expose] public section

open Finset

noncomputable section

namespace TruthMines.Results.ShortLaw

variable {D n K N P Q : ℕ} {w : Tape}

theorem mass_le (w : Tape) (n P Q : ℕ) : (periodic w n P Q).card ≤ n+1 :=
  (card_le_card (bulk_range (A := runs w n P Q) (n := n)
    (fun _ hi => (in_runs.mp hi).1.1))).trans_eq (card_range _)

/-- The upper bound drops by one unit of density for each level of the
recursion. At the last level even zero mass is impossible. -/
theorem descent (hw : Reduced w n) (hn : 0 < n) (hk : 4 ≤ K) (hd : D = 7*K)
    (hN : 4*(n+1) ≤ K*N) (hlaw : IsLaw w n N) (t j : ℕ) (hj : t+j = D+1)
    (hp : 0 < P) (hu : threshold D K t P ≤ n+1) :
    D*(periodic w n P (threshold D K t P)).card < j*(n+1) := by
  induction t generalizing P j with
  | zero =>
    rw [show j = D+1 by omega,add_mul,one_mul]
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (mass_le ..)) (by omega)
  | succ t ih =>
    obtain ⟨T,M,ht,he,hf⟩ := tests D K P t
    have hr : M ≤ threshold D K (t+1) P := by unfold budget at he; omega
    by_contra! h
    apply (no_law hw hn hp hk hd ht he.le hu hN ?_) hlaw
    intro S hs
    have hs' := (ht.room S hs).1.trans hr
    apply gap (ht.widths S hs) hs' _ h
    have hd' : 0 < joint P D S.lo := Nat.mul_pos hp (Nat.factorial_pos _)
    have hu' := hf S hs
    have hi := ih (j+1) (by omega) hd' (by omega)
    have hm : outer w n D P S ⊆ periodic w n (joint P D S.lo) (threshold D K t (joint P D S.lo)) := by
      intro i hx
      obtain ⟨I,hI,hi⟩ := mem_biUnion.mp hx
      obtain ⟨hI,hg⟩ := in_runs.mp hI
      exact mem_biUnion.mpr ⟨_,in_runs.mpr ⟨hI,hu'.trans hg⟩,hi⟩
    exact lt_of_le_of_lt (Nat.mul_le_mul_left D (card_le_card
      hm)) hi

theorem short_path (hw : Reduced w n) (hn : 0 < n) (hN : n+1 ≤ N) : ¬IsLaw w n N := by
  apply refute (v := id) _ (by simpa using hn.ne) (range (n+1))
    (fun i hi => mem_range.mpr (Nat.lt_succ_of_le hi)) (by simpa)
  intro i a j k l hs ht he
  change i = k at he
  subst k
  exact Step.unique hw hs ht

/-- An explicit finite threshold for ruling out length at most C N. -/
def cutoffLaw (C : ℕ) :=
  let K := 4*(C+1)
  threshold (7*K) K (7*K+1) 1

theorem superlinear {C : ℕ} (hw : Reduced w n) (hn : 0 < n) (hlaw : IsLaw w n N)
    (h : cutoffLaw C ≤ N) : C*N < n := by
  have hh : N ≤ n := le_of_not_gt fun h' => short_path hw hn h' hlaw
  let K := 4*(C+1)
  have hk : 4 ≤ K := by unfold K; omega
  by_contra! hc
  have hpos : 0 < N := by by_contra! h; rw [show N = 0 by omega,mul_zero] at hc; omega
  have hn' : 4*(n+1) ≤ K*N := by
    unfold K
    rw [mul_assoc,add_mul,one_mul]; omega
  have hb : threshold (7*K) K (7*K+1) 1 ≤ n+1 := h.trans (by omega)
  have he := descent hw hn hk rfl hn' hlaw (7*K+1) 0 (by omega) (by decide : 0 < 1) hb
  rw [zero_mul] at he
  exact (Nat.not_lt_zero _ he)

end TruthMines.Results.ShortLaw
