module

public import TruthMines.OddFuglede.Uniform

/-!
# Pure prime powers and division by the singleton prime
-/

@[expose] public noncomputable section

namespace TruthMines.OddFuglede

open scoped Classical
open Finset Function

variable {K : Type} [Field K] [IsAlgClosed K] {N m p r n : ℕ}
    {I J L : Type} [Fintype I] [Fintype J] [Fintype L]
    {A : I → ℤ} {B : J → ℤ} {D : L → ℤ}

lemma primary (K : Type) [Field K] [IsAlgClosed K] (hp : p.Prime) (n : ℕ)
    (B : J → ℤ) : Uniform K (p^n) (p^n) 1 B := by
  have : NeZero p := ⟨hp.ne_zero⟩
  induction n generalizing J with
  | zero =>
    rw [pow_zero]
    refine ⟨Unit, inferInstance, fun _ => 0, ?_⟩
    intro I _ A h
    have hc := h.one (by intro i j; simp)
    have he : Pair ℂ 1 A B := h.transfer fun _ _ i j ne => (ne (h.sep (by simp))).elim
    refine ⟨⟨by simp [h.card, hc], ?_⟩, fun h1 => (h1 (one_dvd _)).elim, he⟩
    intro i j x y _
    exact ⟨h.sep (by simp), Subsingleton.elim _ _⟩
  | succ n ih =>
    rw [pow_succ']
    by_cases hf : Flat p B
    · simpa only [one_mul] using Uniform.flatB (r := 1) (m := p^n) hf
        (by simpa only [one_mul] using ih (down p B))
    have full : ∀ {I : Type} [Fintype I] (A : I → ℤ), Pair K (p*(1*p^n)) A B →
        Cycles p (1*p^n) A := by
      intro I _ A h
      rw [one_mul] at h ⊢
      exact h.flip.pure hp hf
    simpa only [one_mul] using Uniform.fullA (Nat.coprime_one_right p) full
      (fun u => by simpa only [one_mul] using ih (child p B u))

lemma Uniform.singleB [NeZero r] (hr : r.Coprime m)
    (hf : Flat r B) (ih : Uniform K m m 1 (down r B)) : Uniform K (r*m) m r B := by
  obtain ⟨L, _, D, hd⟩ := ih
  refine ⟨L × ZMod r, inferInstance, spread r m D, ?_⟩
  intro I _ A h
  have H := (h.flip.lower hf).flip
  exact ⟨(hd _ H).1.expand H.pos.ne', fun _ => ⟨H.sep, H.flip.sep.pull hr hf⟩,
    (h.flip.cosetTransfer hf (hd _ H).3.flip).flip⟩

lemma Uniform.singleA [NeZero r] (hr : r.Coprime m)
    (hf : ∀ {I : Type} [Fintype I] (A : I → ℤ), Pair K (r*m) A B → Flat r A)
    (ih : Uniform K m m 1 B) : Uniform K (r*m) m r B := by
  obtain ⟨L, _, D, hd⟩ := ih
  refine ⟨L × ZMod r, inferInstance, spread r 1 (raiseD r D), ?_⟩
  intro I _ A h
  have H := h.lower (hf A h)
  exact ⟨(hd _ H).1.inflate (hf A h), fun _ => ⟨H.sep.pull hr (hf A h), H.flip.sep⟩,
    h.cosetTransfer (hf A h) (hd _ H).3⟩

lemma Pair.single (h : Pair K (r * p^(n+1)) A B) (hp : p.Prime) (hr : r.Prime)
    (hc : p.Coprime r) (ha : ¬ Flat p A) (hf : Flat r A) :
    ¬r ∣ Fintype.card J ∧ ¬ Sep (p^n) B := by
  have H := h.lower hf
  obtain ⟨_, _, _, hd⟩ := primary K hp (n+1) B
  have he := (hd _ H).1.size
  rw [H.card] at he
  constructor
  · intro hx
    apply (hr.coprime_iff_not_dvd.mp (hc.symm.pow_right (n+1)))
    rw [← he]
    exact dvd_mul_of_dvd_left hx _
  · have hh : ¬Flat p (down r A) := by
      intro hv
      apply ha
      intro i j
      rw [delta (hf i j)]
      exact dvd_mul_of_dvd_right (hv i j) _
    have : Nonempty J := Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero (cast_ne h.size))
    rw [pow_succ'] at H
    exact (H.pure hp hh).conflict hp.one_lt (pow_ne_zero _ hp.ne_zero)

end TruthMines.OddFuglede
