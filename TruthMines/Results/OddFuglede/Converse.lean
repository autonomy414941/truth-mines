module

public import TruthMines.Results.OddFuglede.Shared

/-!
# Descent of the common-complement property to divisors
-/

@[expose] public noncomputable section

namespace TruthMines.Results.OddFuglede

open scoped Classical
open Finset Function

variable {K : Type} [Field K] {N m p b R n : ℕ}
    {I J L : Type} [Fintype I] [Fintype J] [Fintype L]
    {A : I → ℤ} {B : J → ℤ} {D : L → ℤ} {z : K}

variable {ℓ d : ℕ}

lemma Pair.arbitrary_lift [NeZero d] (h : Pair ℂ N A B) (C : J → ℤ)
    (hc : ∀ j, (C j : ZMod N) = B j) : Pair ℂ (d*N) (raiseD d A) C := by
  have hn := mul_ne_zero (NeZero.ne d) h.pos.ne'
  refine ⟨by exact_mod_cast hn, h.size, h.card, ?_⟩
  intro z hz i j ne
  have hw : IsPrimitiveRoot (z^d) N := hz.pow (Nat.pos_of_ne_zero hn) rfl
  rw [← h.rows _ hw i j ne]
  refine sum_congr rfl fun t _ => ?_
  rw [raiseD, raiseD, ← mul_sub, mul_assoc, zpow_mul z (d : ℤ), zpow_natCast]
  apply phase_eq hw h.pos.ne'
  rw [← mul_sub]
  exact dvd_mul_of_dvd_right ((same_iff _ _ _).mpr (hc t)) _

lemma collision_of_lifts (B : J → ℤ)
    (h : ∀ C : J → ℤ, (∀ j, (C j : ZMod N) = B j) → Complete (d*N) C D)
    {i j : J} {x y : L} (he : (B i : ZMod N) + D x = B j + D y) :
    i = j := by
  by_contra ne
  let C := fun a => if a = i then B j + D y - D x else B a
  have hc : ∀ a, (C a : ZMod N) = B a := by
    intro a
    by_cases ha : a = i
    · subst a
      simp only [C, ite_true, Int.cast_add, Int.cast_sub, ← he, add_sub_cancel_right]
    simp [C, ha]
  exact ne ((h C hc).sep (i := i) (j := j) (x := x) (y := y) (by
    simp only [C, ite_true, ite_false, Ne.symm ne]
    convert dvd_zero (((d*N : ℕ) : ℤ)) using 1
    ring)).1

lemma tiles_of_lifts [NeZero d] [NeZero N] (S : Finset (ZMod N)) (D : L → ℤ)
    (h : ∀ C : S → ℤ, (∀ j, (C j : ZMod N) = labels S j) → Complete (d*N) C D) :
    Tiles S (residues N D) := by
  intro g
  obtain ⟨⟨a, x⟩, hx⟩ := (h (labels S) (fun _ => rfl)).bij.2 ((g.cast : ℤ) : ZMod (d*N))
  let v : residues N D := ⟨_, mem_image_of_mem (fun l => (D l : ZMod N)) (mem_univ x)⟩
  have he : a.val + v.val = g := by
    have hh := congrArg (parentDigit d N) hx
    simpa [labels, v] using hh
  refine ⟨(a,v), he, ?_⟩
  rintro ⟨j, ⟨y, hy⟩⟩ (hj : j.val + y = g)
  obtain ⟨l, _, rfl⟩ := mem_image.mp hy
  have heq : j = a := collision_of_lifts (labels S) h (x := l) (y := x)
    (by simpa [labels, v] using hj.trans he.symm)
  subst j
  exact Prod.ext rfl (Subtype.ext (add_left_cancel (hj.trans he.symm)))

theorem Shared.divisor [NeZero d] [NeZero N] (h : Shared ℓ (d*N)) : Shared ℓ N := by
  intro T
  obtain ⟨L, _, D, hd⟩ := h.common (raiseD d (labels T))
  refine ⟨residues N D, ?_⟩
  intro S hs hk
  have ht : Fintype.card T ≠ 0 := by
    rw [Fintype.card_coe, ← hs.2.1]
    exact (card_pos.mpr hs.1).ne'
  have H := hs.labels_spec.pair (NeZero.ne _) ht
  apply tiles_of_lifts (d := d) S
  exact fun C hc => hd C (H.flip.arbitrary_lift C hc) (by simpa using hk)

end TruthMines.Results.OddFuglede
