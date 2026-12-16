module

public import TruthMines.OddFuglede.Separate

/-!
# Recovering the complex Fourier equations under both inverse operations
-/

@[expose] public noncomputable section

namespace TruthMines.OddFuglede

open scoped Classical
open Finset Function

variable {K : Type} [Field K] [IsAlgClosed K] {N m p r n : ℕ}
    {I J L : Type} [Fintype I] [Fintype J] [Fintype L]
    {A : I → ℤ} {B : J → ℤ} {D : L → ℤ}

omit [IsAlgClosed K] in
lemma Pair.transfer (h : Pair K N A B) (ho : Ortho ℂ N A B) : Pair ℂ N A B :=
  ⟨by exact_mod_cast cast_ne h.modulus, by exact_mod_cast cast_ne h.size, h.card, ho⟩

omit [IsAlgClosed K] in
lemma Pair.cosetTransfer (h : Pair K (p*m) A B) (hf : Flat p A)
    (ih : Pair ℂ m (down p A) B) : Pair ℂ (p*m) A B := by
  apply h.transfer
  intro z hz i j ne
  have he := ih.rows (z ^ p) (hz.pow h.pos rfl) i j ne
  rw [← he]
  refine sum_congr rfl fun t _ => ?_
  rw [delta (hf i j), mul_assoc, zpow_mul z (p : ℤ), zpow_natCast]

lemma Cycles.shift_perm (hc : Cycles p m B) (hs : Sep (p*m) B) :
    ∃ σ : Equiv.Perm J, ∀ j, ((p*m : ℕ) : ℤ) ∣ B (σ j) - (B j + m) := by
  have he (j : J) : ∃ k, ((p*m : ℕ) : ℤ) ∣ B k - (B j + m) := by simpa using hc j 1
  choose f hf using he
  have hfi : Injective f := by
    intro i j e
    have hh := hf j
    rw [← e] at hh
    apply hs
    convert dvd_sub hh (hf i) using 1
    ring
  exact ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hfi, rfl⟩), hf⟩

omit [IsAlgClosed K] in
lemma Cycles.orth {z : K} (hc : Cycles p m B) (hs : Sep (p*m) B)
    (hn : 0 < p*m) (hz : IsPrimitiveRoot z (p*m)) {d : ℤ} (hd : ¬(p : ℤ) ∣ d) :
    ∑ t, z ^ (d * B t) = 0 := by
  obtain ⟨σ, hσ⟩ := hc.shift_perm hs
  have hu : z ^ (d * (m : ℤ)) ≠ 1 := by
    rw [mul_comm, zpow_mul, zpow_natCast]
    have hr : IsPrimitiveRoot (z ^ m) p := hz.pow hn (mul_comm p m)
    exact mt (root_eq hr _).mp hd
  apply (mul_eq_zero.mp (show (z ^ (d * (m : ℤ)) - 1) * ∑ t, z ^ (d * B t) = 0 from ?_)).resolve_left
    (sub_ne_zero.mpr hu)
  rw [sub_mul, one_mul, sub_eq_zero, mul_sum]
  refine (Fintype.sum_equiv σ _ _ fun t => ?_)
  rw [← zpow_add₀ (hz.ne_zero hn.ne')]
  symm
  apply phase_eq hz hn.ne'
  convert dvd_mul_of_dvd_right (hσ t) d using 1
  ring

lemma Pair.cycleTransfer [NeZero p] (h : Pair K (p*m) A B) (hc : Cycles p m B)
    (ih : ∀ u, Pair ℂ m (child p A u) (short m B)) : Pair ℂ (p*m) A B := by
  apply h.transfer
  intro w hw i j ne
  by_cases hd : (p : ℤ) ∣ A i - A j
  · let u := (A j : ZMod p)
    let a : Class p A u := ⟨i, (same_iff _ _ _).mp hd⟩
    let b : Class p A u := ⟨j, rfl⟩
    have hab : a ≠ b := fun he => ne (congrArg Subtype.val he)
    have hz : IsPrimitiveRoot (w ^ p) m := hw.pow h.pos rfl
    have he := (ih u).rows _ hz a b hab
    obtain ⟨f, hf⟩ := hc.index (Nat.pos_of_mul_pos_left h.pos).ne' h.flip.sep
    have E (x : packet m B) (t : ZMod p) :
        w ^ ((A i - A j) * B (f (x,t))) =
        (w ^ p) ^ ((child p A u a - child p A u b)* short m B x) := by
      rw [delta hd, mul_assoc, zpow_mul w (p : ℤ), zpow_natCast]
      apply phase_eq hz (Nat.pos_of_mul_pos_left h.pos).ne'
      have hh := dvd_trans (Int.natCast_dvd_natCast.mpr (dvd_mul_left m p)) (hf x t)
      have hd' : (m : ℤ) ∣ B (f (x,t)) - short m B x := by
        convert dvd_add hh (dvd_mul_left (m : ℤ) (t.cast : ℤ)) using 1
        ring
      change (m : ℤ) ∣ (down p A i - down p A j)*B (f (x,t)) -
        (down p A i - down p A j)*short m B x
      rw [← mul_sub]
      exact dvd_mul_of_dvd_right hd' _
    rw [← Equiv.sum_comp f, Fintype.sum_prod_type]
    simp only [E, sum_const, card_univ, ZMod.card, nsmul_eq_mul, ← mul_sum, he, mul_zero]
  · exact hc.orth h.flip.sep h.pos hw hd

end TruthMines.OddFuglede
