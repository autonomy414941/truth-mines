module

public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Tactic.NormNum.Prime
public import TruthMines.Results.RadoBoundedness.Defs
public import TruthMines.Results.RadoBoundedness.FourColours.PadicClass

/-!
# Five Colours Suffice for `3 x + 6 y = 11 z`

Write a positive integer as `n = 11 ^ v * u` with `11 ∤ u` and colour `n` by the class of `u`
modulo `11` up to sign: the five classes `{±1}`, …, `{±5}` get five distinct colours
(`colourAt11`). No positive solution of `3 x + 6 y = 11 z` is monochromatic under this colouring
(`avoidsThree_3_6_11`), so `minColours ![3, 6, -11] ≤ 5`
(`minColours_3_6_11_le_5`).

Why it works. In a solution `x = 11 ^ a * u₁`, `y = 11 ^ b * u₂`, `z = 11 ^ c * u₃`, the terms
`3 x`, `6 y` and `11 z` have `11`-adic valuations `a`, `b` and `c + 1`, and the least of them is
attained at least twice (`padic_three_cases`). Dividing by that power of `11` and reducing modulo
`11` leaves one of `3 u₁ + 6 u₂ ≡ u₃`, `3 u₁ + 6 u₂ ≡ 0`, `3 u₁ ≡ u₃` or `6 u₂ ≡ u₃`. If
`uᵢ ≡ εᵢ u` for one residue `u ≢ 0` and signs `εᵢ = ±1`, these say that `11` divides
`3 ε₁ + 6 ε₂ - ε₃ ∈ {±2, ±4, ±8, ±10}`, `3 ε₁ + 6 ε₂ ∈ {±3, ±9}`, `3 ε₁ - ε₃ ∈ {±2, ±4}` or
`6 ε₂ - ε₃ ∈ {±5, ±7}`, which is false. The kernel checks the four congruences against the
colour table for all residues (`residueCheck_eq_true`, unpacked in `residue_check`).
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.RadoBoundedness

/-- The colour of a residue modulo `11`: the classes `{±1}`, `{±5}`, `{±4}`, `{±3}`, `{±2}` get
the colours `0`, `1`, `2`, `3`, `4`. The residue `0`, which no unit part has, gets colour `0`. -/
def residueColour : ℕ → Fin 5
  | 1 | 10 => 0
  | 5 | 6 => 1
  | 4 | 7 => 2
  | 3 | 8 => 3
  | 2 | 9 => 4
  | _ => 0

/-- The colour of `n = 11 ^ v * u` with `11 ∤ u` is the colour of `u` modulo `11`. -/
def colourAt11 (n : ℕ) : Fin 5 :=
  residueColour (n / 11 ^ n.factorization 11 % 11)

lemma colourAt11_spec {n : ℕ} (hn : 0 < n) :
    ∃ v u, n = 11 ^ v * u ∧ ¬ 11 ∣ u ∧ colourAt11 n = residueColour (u % 11) :=
  ⟨n.factorization 11, n / 11 ^ n.factorization 11,
    (Nat.ordProj_mul_ordCompl_eq_self n 11).symm, Nat.not_dvd_ordCompl (by norm_num) hn.ne', rfl⟩

/-- Tests that for nonzero residues `a`, `b`, `c` modulo `11` of one colour, none of the four
congruences left after dividing out the least valuation holds. -/
def residueCheck : Bool :=
  (List.range 11).all fun a => (List.range 11).all fun b => (List.range 11).all fun c =>
    a == 0 || b == 0 || c == 0 || residueColour a != residueColour b ||
      residueColour b != residueColour c ||
      ((3 * a + 6 * b) % 11 != c && (3 * a + 6 * b) % 11 != 0 && 3 * a % 11 != c &&
        6 * b % 11 != c)

lemma residueCheck_eq_true : residueCheck = true := by decide +kernel

lemma residue_check {a b c : ℕ} (ha : a < 11) (hb : b < 11) (hc : c < 11) (ha0 : a ≠ 0)
    (hb0 : b ≠ 0) (hc0 : c ≠ 0) (hab : residueColour a = residueColour b)
    (hbc : residueColour b = residueColour c) :
    (3 * a + 6 * b) % 11 ≠ c ∧ (3 * a + 6 * b) % 11 ≠ 0 ∧ 3 * a % 11 ≠ c ∧ 6 * b % 11 ≠ c := by
  have h := residueCheck_eq_true
  simp only [residueCheck, List.all_eq_true, List.mem_range] at h
  simpa [ha0, hb0, hc0, hab, hbc, and_assoc] using h a ha b hb c hc

/-- **Five colours suffice for `3 x + 6 y = 11 z`.** Under `colourAt11`, no positive solution
is monochromatic. -/
theorem avoidsThree_3_6_11 : AvoidsThree 3 6 (-11) 5 := by
  refine ⟨colourAt11, fun x y z hx hy hz hxy hyz heq => ?_⟩
  have hnat0 : 3 * x + 6 * y = 11 * z := by omega
  obtain ⟨vx, ux, rfl, hux, hcx⟩ := colourAt11_spec hx
  obtain ⟨vy, uy, rfl, huy, hcy⟩ := colourAt11_spec hy
  obtain ⟨vz, uz, rfl, huz, hcz⟩ := colourAt11_spec hz
  rw [hcx, hcy] at hxy
  rw [hcy, hcz] at hyz
  obtain ⟨h1, h2, h3, h4⟩ := residue_check (Nat.mod_lt ux (by norm_num))
    (Nat.mod_lt uy (by norm_num)) (Nat.mod_lt uz (by norm_num)) (by omega) (by omega) (by omega)
    hxy hyz
  have hnat : 11 ^ vx * (3 * ux) + 11 ^ vy * (6 * uy) = 11 ^ (vz + 1) * uz := by
    calc 11 ^ vx * (3 * ux) + 11 ^ vy * (6 * uy) = 3 * (11 ^ vx * ux) + 6 * (11 ^ vy * uy) := by
          ring
      _ = 11 * (11 ^ vz * uz) := hnat0
      _ = 11 ^ (vz + 1) * uz := by ring
  have hA : ¬ 11 ∣ 3 * ux := by omega
  have hB : ¬ 11 ∣ 6 * uy := by omega
  -- In each case the gap `d` is either zero (all three terms share the least valuation) or
  -- positive (the third term vanishes modulo `11`).
  rcases padic_three_cases (by norm_num) hA hB huz hnat with
    ⟨d, -, -, hU⟩ | ⟨d, -, -, hU⟩ | ⟨d, -, -, hU⟩
  · rcases Nat.eq_zero_or_pos d with rfl | hd
    · rw [pow_zero, one_mul] at hU
      omega
    · obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
      have h : 3 * ux + 6 * uy = 11 * (11 ^ e * uz) := by rw [hU]; ring
      generalize 11 ^ e * uz = w at h
      omega
  · rcases Nat.eq_zero_or_pos d with rfl | hd
    · rw [pow_zero, one_mul] at hU
      omega
    · obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
      have h : 3 * ux + 11 * (11 ^ e * (6 * uy)) = uz := by rw [← hU]; ring
      generalize 11 ^ e * (6 * uy) = w at h
      omega
  · rcases Nat.eq_zero_or_pos d with rfl | hd
    · rw [pow_zero, one_mul] at hU
      omega
    · obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
      have h : 11 * (11 ^ e * (3 * ux)) + 6 * uy = uz := by rw [← hU]; ring
      generalize 11 ^ e * (3 * ux) = w at h
      omega

/-- The equation `3 x + 6 y = 11 z` needs at most five colours. -/
theorem minColours_3_6_11_le_5 : minColours ![3, 6, -11] ≤ 5 :=
  minColours_le_of_avoids
    ((avoidsColoring_iff_avoidsThree 3 6 (-11) 5).mpr avoidsThree_3_6_11)

end TruthMines.RadoBoundedness
