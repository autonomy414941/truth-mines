module

public import TruthMines.Results.OddFuglede.Inverse

/-!
# All primitive characters from a single difference
-/

@[expose] public noncomputable section

namespace TruthMines.Results.OddFuglede

open scoped Classical
open Finset Function

variable {K : Type} [Field K] [IsAlgClosed K] {N m p r n : ℕ}
    {I J L : Type} [Fintype I] [Fintype J] [Fintype L]
    {A : I → ℤ} {B : J → ℤ} {D : L → ℤ}

omit [IsAlgClosed K] in
lemma root_pow_int {z : K} (hz : IsPrimitiveRoot z N) {a : ℤ}
    (h : a.natAbs.Coprime N) : IsPrimitiveRoot (z ^ a) N := by
  cases a with
  | ofNat a => exact (zpow_natCast z a).symm ▸ hz.pow_of_coprime _ h
  | negSucc a =>
    change IsPrimitiveRoot (z ^ (-((a + 1 : ℕ) : ℤ))) N
    rw [zpow_neg, IsPrimitiveRoot.inv_iff, zpow_natCast]
    exact hz.pow_of_coprime _ h

lemma coprime_int (hp : p.Prime) {a : ℤ} (ha : ¬(p : ℤ) ∣ a) : a.natAbs.Coprime p := by
  have h := mt (Int.natAbs_dvd_natAbs (a := (p : ℤ)) (b := a)).mp ha
  rw [Int.natAbs_natCast] at h
  exact (hp.coprime_iff_not_dvd.mpr h).symm

lemma Pair.sweep (h : Pair K N A B) {d : ℕ} (e : N = d * m)
    {i j : I} (ne : i ≠ j) {a : ℤ} (ha : A i - A j = d * a)
    (hu : a.natAbs.Coprime m) {z : K} (hz : IsPrimitiveRoot z m) :
    ∑ t, z ^ (B t) = 0 := by
  subst N
  obtain ⟨w, hw, _⟩ := lift_root h.modulus hz
  have hm := Nat.pos_of_mul_pos_left h.pos
  have : NeZero m := ⟨hm.ne'⟩
  have hv := root_pow_int (hw.pow h.pos (a := d) (b := m) rfl) hu
  obtain ⟨u, _, hc, he⟩ := hv.isPrimitiveRoot_iff.mp hz
  obtain ⟨v, hvm⟩ := lift_root h.modulus ((hw.pow h.pos (a := d) (b := m) rfl).pow_of_coprime u hc)
  rcases hvm with ⟨hv', hev⟩
  rw [← h.rows v hv' i j ne]
  refine sum_congr rfl fun t _ => ?_
  rw [ha, zpow_mul, zpow_mul, zpow_natCast, hev, ← he]
  congr 1
  rw [← zpow_natCast _ u, ← zpow_mul, ← zpow_natCast _ u, ← zpow_mul, mul_comm a]

lemma Pair.forceCycles (h : Pair K (p * m) A B) (hp : p.Prime) (e : p * m = r * p^(n+1))
    (hr : r = 1 ∨ r.Prime)
    (pure : ∃ i j, ¬(p : ℤ) ∣ A i - A j ∧ (r : ℤ) ∣ A i - A j)
    (mix : ∃ i j, ¬(p : ℤ) ∣ A i - A j ∧ (A i - A j).natAbs.Coprime r) :
    Cycles p m B := by
  have : NeZero ((p*m : ℕ) : K) := ⟨h.modulus⟩
  obtain ⟨z, hz⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot K (p*m)
  apply cycles_of_support hz h.modulus h.flip.sep
  intro t ht
  simp only [zpow_mul, zpow_natCast]
  by_cases hd : r ∣ t
  · obtain ⟨u, rfl⟩ := hd
    obtain ⟨i, j, hne, a, ha⟩ := pure
    have hu : ¬p ∣ u := fun hpu => ht (dvd_mul_of_dvd_right hpu _)
    have hna : ¬(p : ℤ) ∣ a := fun hpa => hne (ha.symm ▸ dvd_mul_of_dvd_right hpa _)
    have hne' : i ≠ j := by rintro rfl; simp at hne
    rw [pow_mul]
    exact h.sweep e hne' ha ((coprime_int hp hna).pow_right _)
      ((hz.pow h.pos e).pow_of_coprime u (Nat.Coprime.pow_right _ (hp.coprime_iff_not_dvd.mpr hu).symm))
  · obtain ⟨i, j, hn, hc⟩ := mix
    have he : i ≠ j := by rintro rfl; simp at hn
    have hr' := hr.resolve_left (by rintro rfl; simp at hd)
    have htc : t.Coprime (p*m) := by
      rw [e]
      exact (hr'.coprime_iff_not_dvd.mpr hd).symm.mul_right
        ((hp.coprime_iff_not_dvd.mpr ht).symm.pow_right _)
    apply h.sweep (one_mul _).symm he (a := A i - A j) (by simp) _ (hz.pow_of_coprime _ htc)
    rw [e]
    exact hc.mul_right ((coprime_int hp hn).pow_right _)

end TruthMines.Results.OddFuglede
