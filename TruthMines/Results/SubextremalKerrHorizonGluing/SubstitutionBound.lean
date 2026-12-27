module

public import TruthMines.Results.SubextremalKerrHorizonGluing.SubstitutionDigits

/-!
# No cancellation between different powers of a sufficiently large integer
-/

@[expose] public section
namespace TruthMines.SubextremalKerrHorizonGluing.Substitution


variable {R H : Type} [CommRing R] [CommSemiring H]
variable {T : Test R H} {X : R} {B n : ℕ} {x : R} {a : ℤ} {c : ℕ × H}

namespace Digits

lemma peel (h : Digits T X B (n+1) x a c) :
    ∃ (u : R) (r : ℤ) (t : H) (v : R) (s : ℤ) (d : ℕ × H),
      T.holds u r t ∧ Digits T X B n v s d ∧
      x = u + v*X ∧ a = r + s*B ∧ r.natAbs + d.1 ≤ c.1 ∧ c.2 = t+d.2 := by
  induction h with
  | zero =>
    exact ⟨0, 0, 0, 0, 0, 0, T.zero, .zero, by simp, by simp, by simp, by simp⟩
  | @mono j x a c hj hx =>
    cases j with
    | zero =>
      exact ⟨x, a, c, 0, 0, 0, hx, .zero, by simp, by simp, by simp, by simp⟩
    | succ j =>
      exact ⟨0, 0, 0, _, _, _, T.zero, .mono (Nat.lt_of_succ_lt_succ hj) hx,
        by simp [pow_succ, mul_assoc], by simp [pow_succ, mul_assoc], by simp, by simp⟩
  | add _ _ ha hb =>
    obtain ⟨u,r,t,v,s,d,hu,hv,h₁,h₂,h₃,h₄⟩ := ha
    obtain ⟨u',r',t',v',s',d',hu',hv',h₁',h₂',h₃',h₄'⟩ := hb
    refine ⟨_,_,_,_,_,_, T.add hu hu', hv.add hv', ?_, ?_, ?_, ?_⟩
    · rw [h₁, h₁']; ring
    · rw [h₂, h₂']; ring
    · simp only [Prod.fst_add]
      have := Int.natAbs_add_le r r'
      omega
    · simp only [Prod.snd_add, h₄, h₄']
      ring

lemma sound (h : Digits T X B n x a c) (ha : a = 0)
    (hb : c.1 < B) (hc : T.small c.2) : x = 0 := by
  induction n generalizing x a c with
  | zero =>
    clear ha hb hc
    induction h with
    | zero => rfl
    | mono hj _ => omega
    | add _ _ ih ik => rw [ih, ik, add_zero]
  | succ n ih =>
    obtain ⟨u,r,t,v,s,d,hu,hv,ex,ea,eb,ec⟩ := h.peel
    have hs : s = 0 := by
      by_contra hne
      have hp : 1 ≤ s.natAbs := Int.natAbs_pos.mpr hne
      have hr : r = -(s * (B:ℤ)) := by omega
      rw [hr, Int.natAbs_neg, Int.natAbs_mul, Int.natAbs_natCast] at eb
      have := Nat.mul_le_mul_right B hp
      omega
    have hr : r = 0 := by simp_all only [zero_mul, add_zero]
    rw [ec] at hc
    have he := T.sound hu hr (T.lower hc)
    rw [add_comm] at hc
    rw [ex, he, ih hv hs (by omega) (T.lower hc), zero_mul, zero_add]

end Digits

def extend (T : Test R H) (X : R) (B : ℕ) : Test R (ℕ × H) where
  holds x a c := ∃ n, Digits T X B n x a c
  small c := c.1 < B ∧ T.small c.2
  lower := by
    rintro a b ⟨hb,hc⟩
    exact ⟨lt_of_le_of_lt (Nat.le_add_right _ b.1) hb, T.lower hc⟩
  zero := ⟨0, .zero⟩
  one := ⟨1, by simpa using! (Digits.mono (X := X) (B := B) (by decide : 0 < 1) (T := T) T.one)⟩
  add := by
    rintro x y a b c d ⟨n, hn⟩ ⟨m, hm⟩
    exact ⟨max n m, .add (hn.widen (le_max_left _ _)) (hm.widen (le_max_right _ _))⟩
  neg := by
    rintro x a c ⟨n, h⟩
    exact ⟨n, h.neg⟩
  mul := by
    rintro x y a b c d ⟨n, h⟩ ⟨m, k⟩
    exact ⟨n+m, h.mul k⟩
  sound := by
    rintro x a c ⟨n, h⟩ ha ⟨hb,hc⟩
    exact h.sound ha hb hc

lemma lift_digit {j : H} (B : ℕ) (h : T.holds x a j) :
    (extend T X B).holds x a (a.natAbs,j) :=
  ⟨1, by simpa using! (Digits.mono (X := X) (B := B) (by decide : 0 < 1) (T := T) h)⟩

lemma variable_digit (T : Test R H) (X : R) (B : ℕ) :
    (extend T X B).holds X B 1 :=
  ⟨2, by simpa using! (Digits.mono (X := X) (B := B) (by decide : 1 < 2) (T := T) T.one)⟩

end TruthMines.SubextremalKerrHorizonGluing.Substitution
