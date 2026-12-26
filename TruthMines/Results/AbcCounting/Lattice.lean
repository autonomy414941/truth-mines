module

public import TruthMines.Results.AbcCounting.DivisorSum

/-!
# Many points of a congruence lattice in a square

Take pairs of nonnegative multiples of the first two moduli in a
half-sized square. Keep a largest fiber of the sum modulo the third.
Subtract any one point of that fiber. The translated points are
distinct and meet all the divisibilities, although entries may vanish.
-/

open Real Finset TruthMines.Core.NumberTheory.AbcCounting

@[expose] public noncomputable section

namespace TruthMines.Results.AbcCounting.Moduli

/-- All lattice points in the box, with zero coordinates still permitted. -/
def LatticePoint (M : Moduli) (X : ℝ) (u : Signed) : Prop :=
  u.1 + u.2.1 + u.2.2 = 0 ∧ (peak u : ℝ) ≤ X ∧
    M.a ∣ u.1.natAbs ∧ M.b ∣ u.2.1.natAbs ∧ M.c ∣ u.2.2.natAbs

private def row (d : ℕ) (X : ℝ) :=
  (range (⌊X / (2 * d)⌋₊ + 1)).image (fun i => d * i)

private lemma row_spec {d x : ℕ} (hd : 0 < d) {X : ℝ} (h : x ∈ row d X) (hX : 0 ≤ X) :
    d ∣ x ∧ x ≤ ⌊X / 2⌋₊ := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp h
  have hh : (i : ℝ) ≤ X / (2 * d) :=
    (Nat.cast_le.mpr (Nat.le_of_lt_succ (mem_range.mp hi))).trans
      (Nat.floor_le (by positivity))
  rw [le_div_iff₀ (by positivity)] at hh
  refine ⟨dvd_mul_right _ _, Nat.le_floor ?_⟩
  rw [Nat.cast_mul]
  linarith

private lemma row_size {d : ℕ} (hd : 0 < d) (X : ℝ) :
    X ≤ 2 * d * (#(row d X) : ℝ) := by
  rw [row, card_image_of_injective _ (fun _ _ h => Nat.eq_of_mul_eq_mul_left hd h),
    card_range, Nat.cast_add, Nat.cast_one, mul_comm]
  exact ((div_lt_iff₀ (by positivity)).mp (Nat.lt_floor_add_one (X / (2 * d)))).le

private lemma large_fiber {α : Type} (s : Finset α) (f : α → ℕ)
    (hs : s.Nonempty) {c : ℕ} (hc : 0 < c) :
    ∃ t : Finset α, t ⊆ s ∧ t.Nonempty ∧ #s ≤ c * #t ∧
      ∀ i ∈ t, ∀ j ∈ t, f i ≡ f j [MOD c] := by
  let k := fun i => f i % c
  let part := fun b => s.filter fun i => k i = b
  have ht : Set.MapsTo k s (range c) := fun _ _ => mem_range.mpr (Nat.mod_lt _ hc)
  obtain ⟨b,_,h⟩ := exists_max_image (range c) (fun b => #(part b)) (nonempty_range_iff.mpr hc.ne')
  have hb : #s ≤ c * #(part b) := by
    rw [card_eq_sum_card_fiberwise ht]
    exact (sum_le_sum h).trans_eq (by simp)
  have he : (part b).Nonempty := by
    by_contra! h'
    rw [h', card_empty, mul_zero] at hb
    exact (card_pos.mpr hs).not_ge hb
  refine ⟨part b,filter_subset _ _,he,hb,?_⟩
  exact fun _ hi _ hj => (mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm

private def translate (r v : ℕ × ℕ) : Signed :=
  ((v.1 : ℤ) - r.1, (v.2 : ℤ) - r.2, ((r.1 + r.2 : ℕ) : ℤ) - ((v.1 + v.2 : ℕ) : ℤ))

private lemma translate_injective (r : ℕ × ℕ) : Function.Injective (translate r) := by
  intro i j h
  simp only [translate, Prod.mk.injEq, sub_left_inj, Nat.cast_inj] at h
  exact Prod.ext h.1 h.2.1

variable {M : Moduli} {X : ℝ}

private lemma translate_ok (hX : 0 ≤ X) {r v : ℕ × ℕ}
    (hr : r ∈ row M.a X ×ˢ row M.b X) (hv : v ∈ row M.a X ×ˢ row M.b X)
    (he : v.1 + v.2 ≡ r.1 + r.2 [MOD M.c]) : M.LatticePoint X (translate r v) := by
  obtain ⟨hr₁,hr₂⟩ := mem_product.mp hr
  obtain ⟨hv₁,hv₂⟩ := mem_product.mp hv
  obtain ⟨har,hr'⟩ := row_spec M.ha hr₁ hX
  obtain ⟨hbr,hr''⟩ := row_spec M.hb hr₂ hX
  obtain ⟨hav,hv'⟩ := row_spec M.ha hv₁ hX
  obtain ⟨hbv,hv''⟩ := row_spec M.hb hv₂ hX
  refine ⟨by simp only [translate]; omega, ?_, ?_, ?_, ?_⟩
  · have hb : peak (translate r v) ≤ 2 * ⌊X / 2⌋₊ := by
      simp only [peak, translate, max_le_iff]
      omega
    apply (Nat.cast_le.mpr hb).trans
    rw [Nat.cast_mul, Nat.cast_ofNat]
    linarith [Nat.floor_le (show 0 ≤ X / 2 by positivity)]
  · exact Int.natCast_dvd.mp (dvd_sub (Int.natCast_dvd_natCast.mpr hav)
      (Int.natCast_dvd_natCast.mpr har))
  · exact Int.natCast_dvd.mp (dvd_sub (Int.natCast_dvd_natCast.mpr hbv)
      (Int.natCast_dvd_natCast.mpr hbr))
  · exact Int.natCast_dvd.mp (Nat.modEq_iff_dvd.mp he)

/-- A family with at least X²/(4T) points counting all three degenerate lines. -/
theorem lattice_lower (M : Moduli) {X : ℝ} (hX : 0 ≤ X) :
    ∃ s : Finset Signed, (∀ u ∈ s, M.LatticePoint X u) ∧ X^2 ≤ 4 * #s * (M.volume : ℝ) := by
  let S := row M.a X ×ˢ row M.b X
  have hS : S.Nonempty := by
    have hr (m : ℕ) : (row m X).Nonempty := by
      unfold row
      exact (nonempty_range_iff.mpr (Nat.succ_ne_zero _)).image _
    exact (hr _).product (hr _)
  obtain ⟨t,ht,⟨r,hr⟩,hb,he⟩ := large_fiber S (fun u => u.1 + u.2) hS M.hc
  refine ⟨t.image (translate r), ?_, ?_⟩
  · intro u hu
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hu
    exact translate_ok hX (ht hr) (ht hv) (he v hv r hr)
  rw [card_image_of_injective _ (translate_injective r)]
  have hu : (#(row M.a X) : ℝ) * #(row M.b X) ≤ M.c * (#t : ℝ) := by
    unfold S at hb
    rw [card_product] at hb
    exact_mod_cast hb
  rw [sq, volume, Nat.cast_mul, Nat.cast_mul]
  apply (mul_le_mul (row_size M.ha X) (row_size M.hb X) hX (by positivity)).trans
  linarith only [mul_le_mul_of_nonneg_left hu (show 0 ≤ (M.a : ℝ) * M.b by positivity)]

end TruthMines.Results.AbcCounting.Moduli
