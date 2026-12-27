module

public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonShapeDyadic

/-!
# Finite certificates for a change of Wilson periods

A finite route uses the sharp two-mode comparison for its endpoints,
and the coarser intervening-side estimate to cover every intermediate
spatial cube. It can end at any even multiple of the starting unit.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.MeasureTheory.GaugeTheory.WilsonShapeTwo

open TruthMines.Core.OperatorTheory.OsterwalderSchrader.ThermalTransfer

/-- Scalar test for three spatial changes and one time change. -/
def Rule (k l : ℕ) (x y a u b v c w : ℝ) : Prop :=
  k ≤ l ∧ l ≤ 2*k ∧ 0 < x ∧ x ≤ 0.031 ∧
  0 < u ∧ u ≤ 1/4 ∧ 0 < v ∧ v ≤ 1/4 ∧ 0 < w ∧ w ≤ 1/4 ∧ 0 ≤ y ∧ y < 1 ∧
  Side k l x a u ∧ Side k l u b v ∧ Side k l v c w ∧ w^l ≤ y^k

/-- The directly observable input at time n. -/
def Input (N : ℕ) (β : ℝ) (n : ℕ) [NeZero n] (x : ℝ) : Prop :=
  ratio N β n (2*n) (2*n) (2*n) ≤ 1+twoMode x

/-- Apply a change in integer units t. For each requested size L the
output is either the thermal estimate or the next scalar input. -/
structure Route (k l : ℕ) [NeZero k] [NeZero l] (x y : ℝ) : Prop where
  le : k ≤ l
  run : ∀ {N : ℕ} {β : ℝ} (hβ : 0 ≤ β) {t L : ℕ} [NeZero t] [NeZero L] {q : ℝ},
    0 ≤ q → q ≤ 1 → 0.75 ≤ q^(l*t) → 2*(k*t) ≤ L → Input N β (k*t) x →
      Anchor N hβ L q ∨ (2*(l*t) ≤ L ∧ Input N β (l*t) y)

variable {N k l m t L : ℕ} [NeZero k] [NeZero l] [NeZero m] [NeZero t] [NeZero L]
  {β q x y z a b c u v w : ℝ}

theorem Rule.route (r : Rule k l x y a u b v c w) : Route k l x y := by
  obtain ⟨hkl, hl, hx, hx', hu, hu', hv, hv', hw, hw', hy, hy', h1, h2, h3, h4⟩ := r
  refine ⟨hkl, ?_⟩
  intro M γ hγ d r _ _ p hp hp' hq hr h
  have hkm := Nat.mul_le_mul_right d hkl
  by_cases hlarge : 2*(l*d) ≤ r
  · refine Or.inr ⟨hlarge, ?_⟩
    have he : l*d*k = k*d*l := by ring
    have ht := side hγ (NeZero.pos k) hkl he hx (by linarith only [hx']) h1 h
    have ht' := side hγ (NeZero.pos k) hkl he hu hu' h2 ht
    have ht'' := side hγ (NeZero.pos k) hkl he hv hv' h3 ht'
    exact time hγ (NeZero.pos k) hkl he hw hw' hy hy'.le h4 ht''
  · have hr' : r ≤ 4*(k*d) := by
      have := Nat.mul_le_mul_right d hl
      rw [Nat.mul_assoc] at this
      omega
    have hq' : 0.75 ≤ p^(k*d) := hq.trans (pow_le_pow_of_le_one hp hp' hkm)
    have hh := (select hγ (by linarith only [hx'] : x < 1) h).mono
      (show x ≤ 0.031*1 by simpa using hx')
    have hf := hh.fill zero_le_one le_rfl hr hr' hr hr' hr hr'
    exact Or.inl ⟨k*d, NeZero.pos _, hr, hf.mono (by linarith only [hq'])⟩

theorem Route.trans (r : Route k l x y) (s : Route l m y z) : Route k m x z := by
  refine ⟨r.le.trans s.le, ?_⟩
  intro M γ hγ d b _ _ p hp hp' hq hb h
  have hq' := hq.trans (pow_le_pow_of_le_one hp hp' (Nat.mul_le_mul_right d s.le))
  rcases r.run hγ hp hp' hq' hb h with ha | ⟨hb', hi⟩
  · exact Or.inl ha
  exact s.run hγ hp hp' hq hb' hi

theorem Route.close (r : Route k l x y) (hl : Even l) (hy : y < 1)
    (hβ : 0 ≤ β) (hq : 0 ≤ q) (hq' : q ≤ 1) (he : 0.75 ≤ q^(l*t))
    (hg : y ≤ base*q^(l*t)) (hL : 2*(k*t) ≤ L) (h : Input N β (k*t) x) :
    Anchor N hβ L q := by
  rcases r.run hβ hq hq' he hL h with ha | ⟨hb, hi⟩
  · exact ha
  have hs : Seed N hβ (l*t) q := (select hβ hy hi).mono hg
  obtain ⟨j, hj⟩ := hl.mul_right t
  have hv := NeZero.pos (l*t)
  have : NeZero j := ⟨by omega⟩
  exact (hs.congr (show l*t = 2*j by omega)).anchor hq hq' (by omega)

end TruthMines.Core.MeasureTheory.GaugeTheory.WilsonShapeTwo
