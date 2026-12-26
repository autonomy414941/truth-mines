module

public import TruthMines.Results.AbcDensity.Primitive

/-!
# Many good triples from a short basis

If the longer basis vector fits inside the height budget X with a
factor 8Z to spare, then the parameter rectangle has both sides at
least Z. The sieve boundary terms can then be paid for uniformly.
-/

@[expose] public section

open Finset TruthMines.Core.NumberTheory.AbcCounting

namespace TruthMines.Results.AbcDensity

private lemma side {h : ℕ} {X Z : ℝ} (hh : 0 < h) (hz : 1 ≤ Z) (hl : 8 * Z * h ≤ X) :
    ∃ Q : ℕ, Z ≤ Q ∧ 4 * (h:ℝ) * Q ≤ X ∧ X ≤ 8 * (h:ℝ) * Q := by
  let Q := ⌊X / (4*h)⌋₊
  have hp : (0:ℝ) < 4*h := by positivity
  have hy : 2*Z ≤ X / (4*h) := (le_div_iff₀ hp).mpr (by linarith)
  have he : X / (4*h) < (Q:ℝ) + 1 := Nat.lt_floor_add_one _
  have hh' : Z ≤ Q := by linarith
  refine ⟨Q,hh',?_,?_⟩
  · rw [mul_comm]
    exact (le_div_iff₀ hp).mp (Nat.floor_le (by linarith))
  · have hb := (div_le_iff₀ hp).mp (show X/(4*h) ≤ 2*Q by linarith)
    linarith

private lemma size_bound {u v : Point} {a b : ℤ} {i : Pair} {Q S : ℕ} (hi : i ∈ rect Q S)
    (ha : a.natAbs ≤ height u) (hb : b.natAbs ≤ height v) :
    (a*i.1 + b*i.2).natAbs ≤ height u * Q + height v * S := by
  apply (Int.natAbs_add_le ..).trans
  rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast]
  exact Nat.add_le_add (Nat.mul_le_mul ha (mem_rect.mp hi).1.2)
    (Nat.mul_le_mul hb (mem_rect.mp hi).2.2)

namespace Level

variable {M : Level} {u v : Point} {X Z : ℝ} {t : Finset Pair}

lemma Basis.peak_le (h : M.Basis u v) {Q S : ℕ} {i : Pair} (hi : i ∈ rect Q S)
    (hQ : 4 * (height u:ℝ) * Q ≤ X) (hS : 4 * (height v:ℝ) * S ≤ X) :
    (peak (h.forms.point i):ℝ) ≤ X := by
  let U := height u * Q + height v * S
  have hx : (u.1*i.1 + v.1*i.2).natAbs ≤ U := size_bound hi (le_max_left ..) (le_max_left ..)
  have hy : (u.2*i.1 + v.2*i.2).natAbs ≤ U := size_bound hi (le_max_right ..) (le_max_right ..)
  have hh : peak (h.forms.point i) ≤ U + U := by
    rw [h.point]
    simp only [peak, Int.natAbs_neg]
    exact max_le (hx.trans (Nat.le_add_right ..))
      (max_le (hy.trans (Nat.le_add_right ..))
        ((Int.natAbs_add_le ..).trans (Nat.add_le_add hx hy)))
  apply (Nat.cast_le.mpr hh).trans
  dsimp [U]
  push_cast
  linarith

private lemma lower_algebra {A B I Q S X n : ℝ} (hi : 0 ≤ I)
    (hqs : 0 ≤ Q*S) (hX : 0 ≤ X) (h : A*B ≤ 2*I)
    (ha : X ≤ 8*A*Q) (hb : X ≤ 8*B*S) (hc : Q*S ≤ 10*n) :
    X^2 ≤ 1280*I*n := by
  have he := mul_le_mul ha hb hX (hX.trans ha)
  linarith only [he, mul_le_mul_of_nonneg_right h hqs, mul_le_mul_of_nonneg_left hc hi]

theorem Basis.rectangle (h : M.Basis u v) (hu : height u ≤ height v)
    (hd : height u * height v ≤ 2 * M.index)
    (hZ : 1 ≤ Z) (hl : 8 * Z * height v ≤ X) (ht : M.Covers t)
    (hp : ∀ j ∈ t, j.1.Prime) (hc : price t Z ≤ 1/20) :
    ∃ s : Finset Signed, X^2 ≤ 1280 * (M.index:ℝ) * #s ∧
      ∀ p ∈ s, M.Good t p ∧ (peak p:ℝ) ≤ X := by
  have hZ' := zero_lt_one.trans_le hZ
  obtain ⟨Q,hQ,hQ₁,hQ₂⟩ := side h.pos hZ
    ((mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hu) (by positivity : 0 ≤ 8*Z)).trans hl)
  obtain ⟨S,hS,hS₁,hS₂⟩ := side h.flip.pos hZ hl
  obtain ⟨hx,hy,hz⟩ := h.forms.free
  obtain ⟨r,hr,hg⟩ := exists_many hZ' hQ hS hp hc hx hy hz
  refine ⟨r.image h.forms.point,?_,?_⟩
  · rw [card_image_of_injective _ h.forms.injective]
    have hX : 0 ≤ X := le_trans (by positivity) hl
    exact lower_algebra (by positivity) (by positivity) hX
      (by exact_mod_cast hd) hQ₂ hS₂ hr
  · intro p hpi
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hpi
    obtain ⟨hi',h₁,h₂,h₃,h₄⟩ := hg i hi
    exact ⟨h.good ht h₁ h₂ h₃ h₄,h.peak_le hi' hQ₁ hS₁⟩

end Level
end TruthMines.Results.AbcDensity
