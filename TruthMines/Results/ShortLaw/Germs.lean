module

public import TruthMines.Results.ShortLaw.System

/-!
# Identifying letters on the two continuations of a run
-/

@[expose] public section

open Finset

noncomputable section

namespace TruthMines.Results.ShortLaw

variable {P n i j x k q z l t : ℕ} {I J : Span} {w : Tape} {A : Finset Span} {a : Sym}

namespace Wheels
variable (D : Wheels w n P A)

theorem left_letter (h : I ∈ A) (hi : I.lo ≤ i) (hj : i < I.hi)
    (ht : t < P) (he : ph I (D.q I) i + (t+1) = D.q I) :
    bar (w i) = west w P I.lo t := by
  have H := D.fits h
  have hu := H.long
  unfold west
  apply congrArg bar
  apply (D.good h).2.2.1.eq hi hj (by omega) (by omega)
  have hc : i-I.lo+(t+1) ≡ 0 [MOD D.q I] := by
    change (i-I.lo+(t+1)) % D.q I = 0 % D.q I
    rw [Nat.add_mod, Nat.mod_eq_of_lt (by have := H.right; omega : t+1 < D.q I)]
    unfold ph at he
    rw [he,Nat.mod_self,Nat.zero_mod]
  have hg := (hc.of_dvd H.dvd).add_left I.lo
  rw [show I.lo+(i-I.lo+(t+1)) = i+(t+1) by omega,add_zero] at hg
  apply Nat.ModEq.add_right_cancel' (t+1)
  rw [show I.lo+P-1-t+(t+1)=I.lo+P by omega]
  exact hg.trans (by simp [Nat.ModEq])

theorem right_letter (h : I ∈ A) (hi : I.lo ≤ i) (hj : i < I.hi)
    (ht : t < P) (he : ph I (D.q I) i = I.len % D.q I + t) : w i = east w P I.hi t := by
  have H := D.fits h
  have hu := H.long
  unfold east
  apply (D.good h).2.2.1.eq hi hj (by omega) (by omega)
  have hc : i-I.lo ≡ I.len+t [MOD D.q I] := by
    change (i-I.lo)%D.q I = (I.len+t)%D.q I
    rw [Nat.add_mod, Nat.mod_eq_of_lt (by have := H.right; omega : t < D.q I)]
    change ph I (D.q I) i = _
    rw [he,Nat.mod_eq_of_lt (by have := H.right; omega : I.len%D.q I + t < D.q I)]
  have hg := (hc.of_dvd H.dvd).add_left I.lo
  rw [Nat.add_sub_of_le hi,show I.lo+(I.len+t)=I.hi+t by unfold Span.len; omega] at hg
  exact hg.trans (by
    rw [show I.hi+t=I.hi-P+t+P by omega]
    simp [Nat.ModEq])

theorem to_left (h : I ∈ A) (hi : i ∈ I.pts) (ht : t ≤ P)
    (he : (t = 0 ∧ ph I (D.q I) i = 0) ∨ (0 < t ∧ ph I (D.q I) i + t = D.q I)) :
    D.v i = .tree I.lo (ray (west w P I.lo) t) := by
  rw [D.agree h hi, tag]
  rcases he with ⟨rfl,he⟩|⟨ht',he⟩
  · rw [he]; simp [paint,root,ray]
  rw [show ph I (D.q I) i = D.q I - t by omega]
  exact ((D.fits h).rays w ht).2 ht'

theorem to_right (h : I ∈ A) (hi : i ∈ I.pts) (ht : t ≤ P)
    (he : ph I (D.q I) i = I.len % D.q I + t) :
    D.v i = .tree I.hi (ray (east w P I.hi) t) := by
  rw [D.agree h hi,tag,he]
  exact ((D.fits h).rays w ht).1

theorem interior (_h : I ∈ A) (hi : i ∈ I.pts) (hl : ph I (D.q I) i ≠ 0)
    (hr : ph I (D.q I) i ≠ I.len % D.q I) : I.lo < i ∧ i < I.hi := by
  rw [Span.mem] at hi
  constructor
  · exact lt_of_le_of_ne hi.1 (by rintro rfl; simp [ph] at hl)
  exact lt_of_le_of_ne hi.2 (by intro he; subst i; exact hr rfl)
end Wheels

end TruthMines.Results.ShortLaw
