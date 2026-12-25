module

public import TruthMines.Results.OddFuglede.Lock

/-!
# Equal contribution of every child on a small low class
-/

@[expose] public noncomputable section

namespace TruthMines.Results.OddFuglede

open scoped Classical
open Finset Function

variable {K : Type} [Field K] {N m p b R n : ℕ}
    {I J L : Type} [Fintype I] [Fintype J] [Fintype L]
    {A : I → ℤ} {B : J → ℤ} {D : L → ℤ} {z : K}

lemma choose_low [NeZero p] (A : I → ℤ) :
    ∃ u : ZMod p, p * Fintype.card (Class p A u) ≤ Fintype.card I := by
  obtain ⟨u, _, hu⟩ := exists_min_image univ
    (fun v => Fintype.card (Class p A v)) univ_nonempty
  have he := sum_le_sum hu
  rw [sum_const, card_univ, ZMod.card, smul_eq_mul, ← Fintype.card_sigma,
    Fintype.card_congr (Equiv.sigmaFiberEquiv (fun i => (A i : ZMod p)))] at he
  exact ⟨u, he⟩

lemma prime_step (hc : p.Coprime b) (hm : m = p^n) : (p*m).Coprime b := by
  rw [hm, ← pow_succ']
  exact hc.pow_left _

lemma scale_phase {x y : ZMod (p*m)} {c d : ℤ} (e : siblings m x y)
    (hd : (b : ℤ) ∣ c - 1) (hp : (p : ℤ) ∣ d)
    (hz : IsPrimitiveRoot z (p*m*b)) (hn : p*m*b ≠ 0) :
    z ^ ((1-c)*d*(x.cast : ℤ)) = z ^ ((1-c)*d*(y.cast : ℤ)) := by
  apply phase_eq hz hn
  rw [Nat.cast_mul, Nat.cast_mul]
  convert mul_dvd_mul (mul_dvd_mul hp e) hd.neg_right using 1
  ring

lemma Pair.thin [NeZero p] [NeZero m] [NeZero R] (h : Pair ℂ (p*m*b) A B)
    (hp : p.Prime) (ho : 2 < p) (hm : m = p^n) (hc : p.Coprime b)
    (hR : p.Coprime R) (hs : Sep (p*m*R) B) (hlt : R < p)
    {u : ZMod p} (hu : p * Fintype.card (Class p A u) ≤ Fintype.card I)
    {w : ℂ} (hz : IsPrimitiveRoot w (p*m*b)) (x : ZMod m) (t s : ZMod p)
    (i j : Class p A u) :
    block w (p*m) B (assemble x t) (A i.val - A j.val) =
      block w (p*m) B (assemble x s) (A i.val - A j.val) := by
  obtain ⟨c, h1, h2⟩ := splitter (prime_step hc hm)
  have he := (same_iff _ _ _).mpr (i.property.trans j.property.symm)
  rw [strip_eq h2 hz h.pos.ne', strip_eq h2 hz h.pos.ne' (assemble x s),
    scale_phase (assembled x t s) h2 he hz h.pos.ne']
  have hh := Nat.mul_lt_mul_of_pos_left hlt (Fintype.card_pos_iff.mpr (Nonempty.intro i))
  rw [mul_comm _ p] at hh
  rw [h.lock hp ho hm hc h1 h2 hz u x (hs.slice_bound (prime_step hR hm)) (hh.trans_le hu) t s i j]

lemma Pair.even_high [NeZero p] [NeZero m] [NeZero R] (h : Pair ℂ (p*m*b) A B)
    (hp : p.Prime) (ho : 2 < p) (hm : m = p^n) (hc : p.Coprime b)
    (hR : p.Coprime R) (hs : Sep (p*m*R) B) (hlt : R < p)
    (ha : AllLow p A) : EvenHigh p m B := by
  obtain ⟨u, hu⟩ := choose_low (p := p) A
  obtain ⟨i⟩ := ha u
  intro x t s
  have he := h.thin hp ho hm hc hR hs hlt hu (Complex.isPrimitiveRoot_exp _ h.pos.ne') x t s i i
  rw [sub_self, block_diag, block_diag] at he
  exact_mod_cast he

end TruthMines.Results.OddFuglede
