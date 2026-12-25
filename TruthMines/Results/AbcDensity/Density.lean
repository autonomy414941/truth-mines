module

public import TruthMines.Results.AbcDensity.Spacing

/-!
# A uniform lower bound for prescribed prime powers

Combining spacing with a reduced basis supplies a full rectangle in
which the elementary sieve has positive density. The numerical inputs
below allow the index to approach X² within an arbitrary fixed power
saving, with a corresponding allowance for the radical and sieve size.
-/

@[expose] public section

open Filter Real TruthMines.Core.NumberTheory.AbcCounting

noncomputable section

namespace TruthMines.Results.AbcDensity.Level

variable {M : Level} {u v : Point} {X Z C ε : ℝ} {t : Finset Pair}

structure Room (M : Level) (X Z ε C : ℝ) : Prop where
  a : 16 * Z * M.a ≤ X
  b : 16 * Z * M.b ≤ X
  c : 16 * Z * M.c ≤ X
  area : 8 * (M.index:ℝ) ≤ X^2
  cost : 1024 * C * Z^2 * X^ε * M.radical * M.index ≤ X^2

private lemma line_case {a h k I : ℝ} (hh : 0 < h) (hZ : 0 ≤ Z)
    (hk : h*k ≤ 2*I) (hi : I ≤ a*h) (ha : 16*Z*a ≤ X) :
    8 * Z * k ≤ X := by
  have he : k ≤ 2*a := by
    apply le_of_mul_le_mul_left _ hh
    linarith
  linarith only [mul_le_mul_of_nonneg_left he hZ,ha]

private lemma off_line {h k I D : ℝ} (hi : 0 < I) (hk : 0 ≤ h*k) (hX : 0 ≤ X)
    (hd : 0 ≤ D) (hp : h*k ≤ 2*I) (hs : I ≤ D*(2*h)^2)
    (hcost : 1024 * Z^2 * D * I ≤ X^2) : 8 * Z * k ≤ X := by
  have hh : k^2 ≤ 16*D*I := by
    apply le_of_mul_le_mul_left _ hi
    have hu := pow_le_pow_left₀ hk hp 2
    linarith only [mul_le_mul_of_nonneg_right hs (sq_nonneg k),
      mul_le_mul_of_nonneg_left hu hd]
  apply le_of_sq_le_sq _ hX
  linarith only [mul_le_mul_of_nonneg_left hh (sq_nonneg Z),hcost]

lemma Basis.long_side (h : M.Basis u v) (hu : height u ≤ height v)
    (hd : height u * height v ≤ 2 * M.index) (hx : 1 ≤ X) (hz : 1 ≤ Z)
    (hC : 0 < C) (hl : Lower ε C) (hr : M.Room X Z ε C) :
    8 * Z * height v ≤ X := by
  have hi := M.index_pos
  have hk : (height u:ℝ) * height v ≤ 2 * M.index := by exact_mod_cast hd
  have hX := zero_lt_one.trans_le hx
  have hZ := zero_lt_one.trans_le hz
  have hh : (0:ℝ) < height u := by exact_mod_cast h.pos
  by_cases hs : Solution (triple u)
  · have hh' : 2 * (height u:ℝ) ≤ X := by
      have hy : (height u:ℝ) ≤ height v := by exact_mod_cast hu
      apply le_of_sq_le_sq _ hX.le
      linarith only [hr.area,hk,mul_le_mul_of_nonneg_left hy hh.le]
    have hn : (peak (triple u):ℝ) ≤ 2 * height u := by exact_mod_cast peak_triple u
    have hs' := spacing h.1.divides hs hx (hn.trans hh') hC hl
    have he : (M.index:ℝ) ≤ C * X^ε * M.radical * (2 * height u:ℝ)^2 :=
      hs'.trans (by gcongr)
    exact off_line (by positivity) (by positivity) hX.le (by positivity) hk he
      (by linarith only [hr.cost])
  · rcases on_line h.1 h.pos hs with ha | hb | hc
    · exact line_case hh hZ.le hk (by exact_mod_cast ha) hr.a
    · exact line_case hh hZ.le hk (by exact_mod_cast hb) hr.b
    · exact line_case hh hZ.le hk (by exact_mod_cast hc) hr.c

theorem density (hx : 1 ≤ X) (hz : 1 ≤ Z) (hC : 0 < C) (hl : Lower ε C)
    (hr : M.Room X Z ε C) (ht : M.Covers t)
    (hp : ∀ j ∈ t, j.1.Prime) (hc : price t Z ≤ 1/20) :
    ∃ s : Finset Signed, X^2 ≤ 1280 * (M.index:ℝ) * s.card ∧
      ∀ p ∈ s, M.Good t p ∧ (peak p:ℝ) ≤ X := by
  obtain ⟨u,v,h,hu,hd⟩ := M.short_basis
  exact h.rectangle hu hd hz (h.long_side hu hd hx hz hC hl hr) ht hp hc

end TruthMines.Results.AbcDensity.Level
