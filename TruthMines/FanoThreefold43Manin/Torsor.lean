module

public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Nat.GCD.BigOperators
public import TruthMines.FanoThreefold43Manin.Model

/-!
# Universal Torsor Bijection, `20`-Section `ℤ`-Saturation, and Cramer Syzygy for No. 4-3

For smooth Mori–Mukai Fano threefold **No. 4-3** `X = Bl_C(ℙ¹_ℚ × ℙ¹_ℚ × ℙ¹_ℚ)`, this module
establishes:

1. **Canonical primitive integer pairs (`IsCanon2`)**: Every nonzero rational pair in `ℚ² \ {0}`
   scales uniquely by `ℚˣ` to a sign-normalized primitive pair `p ∈ ℤ²` with `Int.gcd p.1 p.2 = 1`
   and `0 < p.2 ∨ (p.2 = 0 ∧ p.1 = 1)`.
2. **`ℤ`-saturation of the `20`-section anticanonical linear system
   (`anticanonicalHeightNat_coordOfIntTriple`)**: On any primitive triple `(x, y, z) ∈ (ℤ²_prim)³`
   outside the blow-up center `C` (`(F₁(x, y), F₂(x, y, z)) ≠ (0, 0)`), the `20` integral sections
   evaluated at `u = (F₁(x, y), F₂(x, y, z))` have greatest common divisor equal to
   `e = Int.gcd (F₁(x, y)) (F₂(x, y, z))` and supremum
   `‖x‖_∞ ‖y‖_∞ ‖z‖_∞ max(|F₁(x, y)| ‖z‖_∞, |F₂(x, y, z)|)`, matching `chartHeightNat x y z`
   both on `X(ℚ) \ Z_LST(X)` and on split square fibers `S_{[a² : b²]}`.
3. **Bézout GCD interchange and Cramer syzygy (`gcd_F1Int_F2Int_eq_sQuad_right`, `cramer_syzygy`)**:
   For primitive `x, y ∈ ℤ²`, `Int.gcd (F₁(x, y)) (F₂(x, y, z)) = Int.gcd (F₁(x, y)) (z₁ y₀² - z₀ y₁²)`
   (`= Int.gcd (F₁(x, y)) (z₁ x₀² - z₀ x₁²)`), and
   `F₂(x, y, z)² - z₀ z₁ F₁(x, y)² = (z₁ x₀² - z₀ x₁²)(z₁ y₀² - z₀ y₁²)`.
4. **Exact finite torsor bijection (`ncard_thinComplementBoundedHeight_eq`)**:
   `#(thinComplementBoundedHeight B) = #(openTriplesFinset B)` for every `B : ℝ`.
-/

open Finset
open scoped Classical

@[expose] public noncomputable section

namespace TruthMines.FanoThreefold43Manin

/-! ### Canonical Sign-Normalized Primitive Integer Pairs `IsCanon2` -/

/-- `ℓ_∞` norm `max(|p₀|, |p₁|) ∈ ℕ` of an integer pair `p ∈ ℤ × ℤ`. -/
def MaxNorm2 (p : ℤ × ℤ) : ℕ :=
  max p.1.natAbs p.2.natAbs

/-- Sign-normalized primitive integer representatives of `ℙ¹(ℚ)`:
`Int.gcd p₀ p₁ = 1` with `p₁ > 0` or `(p₁ = 0 ∧ p₀ = 1)`. -/
def IsCanon2 (p : ℤ × ℤ) : Prop :=
  Int.gcd p.1 p.2 = 1 ∧ (0 < p.2 ∨ (p.2 = 0 ∧ p.1 = 1))

lemma IsCanon2.ne_zero {p : ℤ × ℤ} (h : IsCanon2 p) : p ≠ (0, 0) := by
  intro h0
  have hgcd := h.1
  rw [h0] at hgcd
  norm_num at hgcd

lemma IsCanon2.cast_ne_zero {p : ℤ × ℤ} (h : IsCanon2 p) :
    ((p.1 : ℚ), (p.2 : ℚ)) ≠ (0, 0) := by
  intro h0
  apply h.ne_zero
  ext
  · exact Int.cast_injective (congrArg Prod.fst h0)
  · exact Int.cast_injective (congrArg Prod.snd h0)

lemma IsCanon2.maxNorm2_pos {p : ℤ × ℤ} (h : IsCanon2 p) : 1 ≤ MaxNorm2 p := by
  rcases h.2 with hp2 | ⟨_, hp1⟩
  · have : 1 ≤ p.2.natAbs := Int.natAbs_pos.mpr hp2.ne'
    exact le_trans this (le_max_right _ _)
  · rw [MaxNorm2, hp1]
    exact le_max_left 1 _

/-- Every nonzero rational pair `q ∈ ℚ² \ {0}` admits a `ℚˣ`-scaling from a canonical pair. -/
theorem exists_canon2_of_ne_zero {q : ℚ × ℚ} (hq : q ≠ (0, 0)) :
    ∃ (p : ℤ × ℤ) (l : ℚˣ), IsCanon2 p ∧ q = ((l : ℚ) * (p.1 : ℚ), (l : ℚ) * (p.2 : ℚ)) := by
  set D : ℕ := q.1.den * q.2.den
  have hD_pos : 0 < D := Nat.mul_pos q.1.den_pos q.2.den_pos
  have hD_ne : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD_pos.ne'
  set a1 : ℤ := q.1.num * (q.2.den : ℤ)
  set a2 : ℤ := q.2.num * (q.1.den : ℤ)
  have hd1 : (q.1.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.1.den_nz
  have hd2 : (q.2.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.2.den_nz
  have hq1 : q.1 = (a1 : ℚ) / (D : ℚ) := by
    calc q.1 = (q.1.num : ℚ) / (q.1.den : ℚ) := (Rat.num_div_den q.1).symm
      _ = ((q.1.num : ℚ) * (q.2.den : ℚ)) / ((q.1.den : ℚ) * (q.2.den : ℚ)) :=
          (mul_div_mul_right _ _ hd2).symm
      _ = (a1 : ℚ) / (D : ℚ) := by dsimp [a1, D]; push_cast; rfl
  have hq2 : q.2 = (a2 : ℚ) / (D : ℚ) := by
    calc q.2 = (q.2.num : ℚ) / (q.2.den : ℚ) := (Rat.num_div_den q.2).symm
      _ = ((q.2.num : ℚ) * (q.1.den : ℚ)) / ((q.2.den : ℚ) * (q.1.den : ℚ)) :=
          (mul_div_mul_right _ _ hd1).symm
      _ = (a2 : ℚ) / (D : ℚ) := by dsimp [a2, D]; push_cast; rw [mul_comm (q.1.den : ℚ)]
  have ha_ne : ¬ (a1 = 0 ∧ a2 = 0) := by
    rintro ⟨h1, h2⟩
    apply hq
    ext <;> simp [hq1, hq2, h1, h2]
  set g : ℕ := Int.gcd a1 a2
  have hg_pos : 0 < g := by
    refine Nat.pos_of_ne_zero fun hg0 => ha_ne ?_
    exact Int.gcd_eq_zero_iff.mp hg0
  have hg_ne_int : (g : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hg_pos.ne'
  have hg_ne_rat : (g : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hg_pos.ne'
  have hdvd1 : (g : ℤ) ∣ a1 := Int.gcd_dvd_left a1 a2
  have hdvd2 : (g : ℤ) ∣ a2 := Int.gcd_dvd_right a1 a2
  set b1 : ℤ := a1 / (g : ℤ)
  set b2 : ℤ := a2 / (g : ℤ)
  have hb1 : (g : ℤ) * b1 = a1 := Int.mul_ediv_cancel' hdvd1
  have hb2 : (g : ℤ) * b2 = a2 := Int.mul_ediv_cancel' hdvd2
  have hgcd_b : Int.gcd b1 b2 = 1 := by
    apply Nat.eq_of_mul_eq_mul_left hg_pos
    calc g * Int.gcd b1 b2
        = Int.gcd ((g : ℤ) * b1) ((g : ℤ) * b2) := by
            unfold Int.gcd
            rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast]
            exact (Nat.gcd_mul_left g b1.natAbs b2.natAbs).symm
      _ = Int.gcd a1 a2 := by rw [hb1, hb2]
      _ = g * 1 := (Nat.mul_one g).symm
  set r : ℚ := (g : ℚ) / (D : ℚ)
  have hr_ne : r ≠ 0 := div_ne_zero hg_ne_rat hD_ne
  have hr_b1 : q.1 = r * (b1 : ℚ) := by
    rw [hq1, ← hb1]; dsimp [r]; push_cast; field_simp [hD_ne]
  have hr_b2 : q.2 = r * (b2 : ℚ) := by
    rw [hq2, ← hb2]; dsimp [r]; push_cast; field_simp [hD_ne]
  rcases lt_trichotomy b2 0 with hb2_neg | hb2_zero | hb2_pos
  · refine ⟨(-b1, -b2), Units.mk0 (-r) (neg_ne_zero.mpr hr_ne), ?_, ?_⟩
    · refine ⟨?_, Or.inl (by omega)⟩
      unfold Int.gcd at hgcd_b ⊢
      simpa using hgcd_b
    · ext <;> [rw [hr_b1]; rw [hr_b2]] <;> simp only [Units.val_mk0] <;> push_cast <;> ring
  · have hb1_abs : b1.natAbs = 1 := by
      unfold Int.gcd at hgcd_b
      simpa [hb2_zero] using hgcd_b
    rcases Int.natAbs_eq b1 with hb1_eq | hb1_eq
    · have hb1_one : b1 = 1 := by omega
      refine ⟨(1, 0), Units.mk0 r hr_ne, ?_, ?_⟩
      · exact ⟨by decide, Or.inr ⟨rfl, rfl⟩⟩
      · ext <;> [rw [hr_b1, hb1_one]; rw [hr_b2, hb2_zero]] <;> simp
    · have hb1_neg_one : b1 = -1 := by omega
      refine ⟨(1, 0), Units.mk0 (-r) (neg_ne_zero.mpr hr_ne), ?_, ?_⟩
      · exact ⟨by decide, Or.inr ⟨rfl, rfl⟩⟩
      · ext <;> [rw [hr_b1, hb1_neg_one]; rw [hr_b2, hb2_zero]] <;> simp
  · refine ⟨(b1, b2), Units.mk0 r hr_ne, ⟨hgcd_b, Or.inl hb2_pos⟩, ?_⟩
    ext <;> simp [hr_b1, hr_b2]

/-- Canonical primitive pairs in the same `ℚˣ`-orbit are equal with scaling factor `1`. -/
theorem canon2_unique_of_scaled {p p' : ℤ × ℤ} {l : ℚˣ}
    (hp : IsCanon2 p) (hp' : IsCanon2 p')
    (hscale : ((p'.1 : ℚ), (p'.2 : ℚ)) = ((l : ℚ) * (p.1 : ℚ), (l : ℚ) * (p.2 : ℚ))) :
    p' = p ∧ (l : ℚ) = 1 := by
  set r : ℚ := (l : ℚ)
  have hr_ne : r ≠ 0 := Units.ne_zero l
  have hr_den_ne : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_nz
  have hrr : r = (r.num : ℚ) / (r.den : ℚ) := (Rat.num_div_den r).symm
  have heq1 : (r.den : ℤ) * p'.1 = r.num * p.1 := by
    have h1 : (p'.1 : ℚ) = ((r.num : ℚ) / (r.den : ℚ)) * (p.1 : ℚ) := by
      have h0 : (p'.1 : ℚ) = r * (p.1 : ℚ) := congrArg Prod.fst hscale
      rwa [hrr] at h0
    have h2 : (r.den : ℚ) * (p'.1 : ℚ) = (r.num : ℚ) * (p.1 : ℚ) := by
      rw [div_mul_eq_mul_div, eq_div_iff hr_den_ne] at h1
      linarith
    exact_mod_cast h2
  have heq2 : (r.den : ℤ) * p'.2 = r.num * p.2 := by
    have h1 : (p'.2 : ℚ) = ((r.num : ℚ) / (r.den : ℚ)) * (p.2 : ℚ) := by
      have h0 : (p'.2 : ℚ) = r * (p.2 : ℚ) := congrArg Prod.snd hscale
      rwa [hrr] at h0
    have h2 : (r.den : ℚ) * (p'.2 : ℚ) = (r.num : ℚ) * (p.2 : ℚ) := by
      rw [div_mul_eq_mul_div, eq_div_iff hr_den_ne] at h1
      linarith
    exact_mod_cast h2
  have hgcd_eq : r.den = r.num.natAbs := by
    calc r.den
        = r.den * Int.gcd p'.1 p'.2 := by rw [hp'.1, Nat.mul_one]
      _ = Int.gcd ((r.den : ℤ) * p'.1) ((r.den : ℤ) * p'.2) := by
            unfold Int.gcd
            rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast]
            exact (Nat.gcd_mul_left r.den p'.1.natAbs p'.2.natAbs).symm
      _ = Int.gcd (r.num * p.1) (r.num * p.2) := by rw [heq1, heq2]
      _ = r.num.natAbs * Int.gcd p.1 p.2 := by
            unfold Int.gcd
            rw [Int.natAbs_mul, Int.natAbs_mul]
            exact Nat.gcd_mul_left r.num.natAbs p.1.natAbs p.2.natAbs
      _ = r.num.natAbs := by rw [hp.1, Nat.mul_one]
  have hden_one : r.den = 1 := by
    have hcop : Nat.gcd r.den r.den = 1 := by
      have h1 : Nat.gcd r.num.natAbs r.den = 1 := r.reduced
      rwa [← hgcd_eq] at h1
    simpa using hcop
  have hnum_abs : r.num.natAbs = 1 := hgcd_eq.symm.trans hden_one
  rw [hden_one, Nat.cast_one, one_mul] at heq1 heq2
  have hnum_one : r.num = 1 := by
    rcases Int.natAbs_eq r.num with hpos | hneg
    · omega
    · exfalso
      have hnum_neg : r.num = -1 := by omega
      rw [hnum_neg] at heq1 heq2
      rcases hp.2 with hp2 | ⟨hp2, hp1⟩ <;> rcases hp'.2 with hp'2 | ⟨hp'2, hp'1⟩ <;> omega
  have hr_one : r = 1 := by
    rw [← Rat.num_div_den r, hnum_one, hden_one]
    norm_num
  refine ⟨Prod.ext ?_ ?_, hr_one⟩
  · simpa [hnum_one] using heq1
  · simpa [hnum_one] using heq2

/-! ### Integer Polynomials, Bézout GCD Interchange, and Cramer Syzygy -/

/-- First blow-up generator `F₁(x, y) = x₀ y₁ - x₁ y₀` on `ℤ × ℤ`. -/
def F1Int (x y : ℤ × ℤ) : ℤ :=
  x.1 * y.2 - x.2 * y.1

/-- Second blow-up generator `F₂(x, y, z) = x₀ y₀ z₁ - x₁ y₁ z₀` on `ℤ × ℤ`. -/
def F2Int (x y z : ℤ × ℤ) : ℤ :=
  x.1 * y.1 * z.2 - x.2 * y.2 * z.1

/-- Binary quadratic fiber form `sQuad z p = z₁ p₀² - z₀ p₁²`. -/
def sQuad (z p : ℤ × ℤ) : ℤ :=
  z.2 * p.1 ^ 2 - z.1 * p.2 ^ 2

lemma F1Int_cast (x y : ℤ × ℤ) :
    (F1Int x y : ℚ) = F1Rat ((x.1 : ℚ), (x.2 : ℚ)) ((y.1 : ℚ), (y.2 : ℚ)) := by
  simp [F1Int, F1Rat]

lemma F2Int_cast (x y z : ℤ × ℤ) :
    (F2Int x y z : ℚ) =
      F2Rat ((x.1 : ℚ), (x.2 : ℚ)) ((y.1 : ℚ), (y.2 : ℚ)) ((z.1 : ℚ), (z.2 : ℚ)) := by
  simp [F2Int, F2Rat]

lemma F1Int_swap (x y : ℤ × ℤ) : F1Int y x = -F1Int x y := by
  unfold F1Int; ring

lemma F2Int_swap (x y z : ℤ × ℤ) : F2Int y x z = F2Int x y z := by
  unfold F2Int; ring

/-- Gauss's lemma for squares: an integer `n : ℤ` is a square in `ℚ` iff it is a square in `ℤ`. -/
theorem isSquare_rat_intCast_iff {n : ℤ} : IsSquare (n : ℚ) ↔ IsSquare n := by
  constructor
  · rintro ⟨r, hr⟩
    by_cases hr0 : r = 0
    · subst hr0
      have hn0 : n = 0 := by exact_mod_cast hr
      exact ⟨0, by simp [hn0]⟩
    · have hden_ne : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_nz
      have hrr : r = (r.num : ℚ) / (r.den : ℚ) := (Rat.num_div_den r).symm
      have hq : (n : ℚ) * ((r.den : ℚ) ^ 2) = (r.num : ℚ) ^ 2 := by
        have h1 : (n : ℚ) = ((r.num : ℚ) / (r.den : ℚ)) * ((r.num : ℚ) / (r.den : ℚ)) := by
          rw [← hrr, hr]
        rw [div_mul_div_comm, eq_div_iff (mul_ne_zero hden_ne hden_ne)] at h1
        linear_combination h1
      have hint : n * ((r.den : ℤ) ^ 2) = r.num ^ 2 := by exact_mod_cast hq
      have hdvd : r.den ^ 2 ∣ r.num.natAbs ^ 2 := by
        refine ⟨n.natAbs, ?_⟩
        have habs := congrArg Int.natAbs hint
        simpa [Int.natAbs_mul, Int.natAbs_pow, mul_comm] using habs.symm
      have hcop : Nat.Coprime (r.den ^ 2) (r.num.natAbs ^ 2) :=
        (r.reduced.symm.pow_left 2).pow_right 2
      have hden1 : r.den = 1 := by
        have hsq1 : r.den ^ 2 = 1 := Nat.eq_one_of_dvd_one (hcop.dvd_of_dvd_mul_left (by simpa using hdvd))
        nlinarith
      rw [hden1] at hint
      exact ⟨r.num, by linear_combination hint⟩
  · rintro ⟨m, rfl⟩
    exact ⟨(m : ℚ), by push_cast; ring⟩

/-- When `¬ IsSquare (z₀ z₁)`, `sQuad z p = z₁ p₀² - z₀ p₁² ≠ 0` for every nonzero `p ∈ ℤ²`. -/
lemma sQuad_ne_zero_of_not_isSquare {z p : ℤ × ℤ} (hp : p ≠ (0, 0))
    (hz : ¬ IsSquare (z.1 * z.2)) : sQuad z p ≠ 0 := by
  intro hs0
  have hz2_ne : z.2 ≠ 0 := fun h0 => hz ⟨0, by simp [h0]⟩
  have heq : z.2 * p.1 ^ 2 = z.1 * p.2 ^ 2 := sub_eq_zero.mp hs0
  by_cases hp2 : p.2 = 0
  · have h0 : z.2 * (p.1 * p.1) = 0 := by rw [hp2] at heq; linear_combination heq
    have hp1 : p.1 = 0 := mul_self_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left hz2_ne)
    exact hp (Prod.ext hp1 hp2)
  · apply (mt isSquare_rat_intCast_iff.mp hz)
    refine ⟨((z.2 : ℚ) * (p.1 : ℚ)) / (p.2 : ℚ), ?_⟩
    have hp2_q : (p.2 : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hp2
    have heq_q : (z.2 : ℚ) * (p.1 : ℚ) ^ 2 = (z.1 : ℚ) * (p.2 : ℚ) ^ 2 := by exact_mod_cast heq
    rw [div_mul_div_comm, eq_div_iff (mul_ne_zero hp2_q hp2_q)]
    push_cast
    linear_combination (z.2 : ℚ) * heq_q.symm

lemma canon2_z_signs_of_not_isSquare {z : ℤ × ℤ} (hc : IsCanon2 z)
    (hz : ¬ IsSquare (z.1 * z.2)) : z.1 ≠ 0 ∧ 0 < z.2 := by
  have hz1 : z.1 ≠ 0 := fun h0 => hz ⟨0, by simp [h0]⟩
  have hz2 : z.2 ≠ 0 := fun h0 => hz ⟨0, by simp [h0]⟩
  rcases hc.2 with hpos | ⟨h0, _⟩
  · exact ⟨hz1, hpos⟩
  · exact (hz2 h0).elim

lemma bezout_elim_x1 (x y z : ℤ × ℤ) :
    y.1 * F2Int x y z - z.1 * y.2 * F1Int x y = x.1 * sQuad z y := by
  unfold F1Int F2Int sQuad; ring

lemma bezout_elim_x2 (x y z : ℤ × ℤ) :
    y.2 * F2Int x y z - z.2 * y.1 * F1Int x y = x.2 * sQuad z y := by
  unfold F1Int F2Int sQuad; ring

lemma bezout_elim_y1 (x y z : ℤ × ℤ) :
    x.1 * F2Int x y z + z.1 * x.2 * F1Int x y = y.1 * sQuad z x := by
  unfold F1Int F2Int sQuad; ring

lemma bezout_elim_y2 (x y z : ℤ × ℤ) :
    x.2 * F2Int x y z + z.2 * x.1 * F1Int x y = y.2 * sQuad z x := by
  unfold F1Int F2Int sQuad; ring

/-- **Cramer Syzygy**:
`F₂(x, y, z)² - z₀ z₁ F₁(x, y)² = (z₁ x₀² - z₀ x₁²)(z₁ y₀² - z₀ y₁²)`. -/
theorem cramer_syzygy (x y z : ℤ × ℤ) :
    F2Int x y z ^ 2 - z.1 * z.2 * F1Int x y ^ 2 = sQuad z x * sQuad z y := by
  unfold F1Int F2Int sQuad; ring

private lemma int_dvd_of_coprime_mul {a b m d : ℤ} (hcop : Int.gcd a b = 1)
    (h1 : d ∣ a * m) (h2 : d ∣ b * m) : d ∣ m := by
  have hbez : (Int.gcd a b : ℤ) = a * Int.gcdA a b + b * Int.gcdB a b := Int.gcd_eq_gcd_ab a b
  rw [hcop, Nat.cast_one] at hbez
  have hlin : m = Int.gcdA a b * (a * m) + Int.gcdB a b * (b * m) := by
    calc m = 1 * m := (one_mul m).symm
      _ = (a * Int.gcdA a b + b * Int.gcdB a b) * m := by rw [← hbez]
      _ = Int.gcdA a b * (a * m) + Int.gcdB a b * (b * m) := by ring
  rw [hlin]
  exact dvd_add (dvd_mul_of_dvd_right h1 _) (dvd_mul_of_dvd_right h2 _)

/-- When `Int.gcd y₀ y₁ = 1`, any divisor of `F₁(x, y)` and `sQuad z y` automatically divides
`F₂(x, y, z)` (without even requiring `x` to be primitive). -/
theorem dvd_F2Int_of_dvd_F1Int_dvd_sQuad_right {x y z : ℤ × ℤ} {d : ℤ}
    (hy : Int.gcd y.1 y.2 = 1) (hd1 : d ∣ F1Int x y) (hds : d ∣ sQuad z y) :
    d ∣ F2Int x y z := by
  refine int_dvd_of_coprime_mul hy ?_ ?_
  · have h : y.1 * F2Int x y z = x.1 * sQuad z y + z.1 * y.2 * F1Int x y := by
      linear_combination bezout_elim_x1 x y z
    rw [h]
    exact dvd_add (dvd_mul_of_dvd_right hds _) (dvd_mul_of_dvd_right hd1 _)
  · have h : y.2 * F2Int x y z = x.2 * sQuad z y + z.2 * y.1 * F1Int x y := by
      linear_combination bezout_elim_x2 x y z
    rw [h]
    exact dvd_add (dvd_mul_of_dvd_right hds _) (dvd_mul_of_dvd_right hd1 _)

/-- When `Int.gcd x₀ x₁ = 1` and `Int.gcd y₀ y₁ = 1`,
`Int.gcd (F₁(x, y)) (F₂(x, y, z)) = Int.gcd (F₁(x, y)) (z₁ y₀² - z₀ y₁²)`. -/
theorem gcd_F1Int_F2Int_eq_sQuad_right {x y z : ℤ × ℤ}
    (hx : Int.gcd x.1 x.2 = 1) (hy : Int.gcd y.1 y.2 = 1) :
    Int.gcd (F1Int x y) (F2Int x y z) = Int.gcd (F1Int x y) (sQuad z y) := by
  apply Nat.dvd_antisymm
  · rw [← Int.ofNat_dvd]
    refine Int.dvd_coe_gcd (Int.gcd_dvd_left _ _) ?_
    refine int_dvd_of_coprime_mul hx ?_ ?_
    · rw [← bezout_elim_x1 x y z]
      exact dvd_sub (dvd_mul_of_dvd_right (Int.gcd_dvd_right _ _) _)
        (dvd_mul_of_dvd_right (Int.gcd_dvd_left _ _) _)
    · rw [← bezout_elim_x2 x y z]
      exact dvd_sub (dvd_mul_of_dvd_right (Int.gcd_dvd_right _ _) _)
        (dvd_mul_of_dvd_right (Int.gcd_dvd_left _ _) _)
  · rw [← Int.ofNat_dvd]
    refine Int.dvd_coe_gcd (Int.gcd_dvd_left _ _) ?_
    exact dvd_F2Int_of_dvd_F1Int_dvd_sQuad_right hy (Int.gcd_dvd_left _ _) (Int.gcd_dvd_right _ _)

/-- Symmetrically, when `Int.gcd x₀ x₁ = 1` and `Int.gcd y₀ y₁ = 1`,
`Int.gcd (F₁(x, y)) (F₂(x, y, z)) = Int.gcd (F₁(x, y)) (z₁ x₀² - z₀ x₁²)`. -/
theorem gcd_F1Int_F2Int_eq_sQuad_left {x y z : ℤ × ℤ}
    (hx : Int.gcd x.1 x.2 = 1) (hy : Int.gcd y.1 y.2 = 1) :
    Int.gcd (F1Int x y) (F2Int x y z) = Int.gcd (F1Int x y) (sQuad z x) := by
  have hneg_gcd : ∀ a b : ℤ, Int.gcd (-a) b = Int.gcd a b := fun a b => by
    unfold Int.gcd; simp
  calc Int.gcd (F1Int x y) (F2Int x y z)
      = Int.gcd (F1Int y x) (F2Int y x z) := by
          rw [F1Int_swap, F2Int_swap, hneg_gcd]
    _ = Int.gcd (F1Int y x) (sQuad z x) := gcd_F1Int_F2Int_eq_sQuad_right hy hx
    _ = Int.gcd (F1Int x y) (sQuad z x) := by rw [F1Int_swap, hneg_gcd]

/-! ### `20`-Section `ℤ`-Saturation and Exact `chartHeightNat` Equality -/

/-- Exact integer anticanonical height formula on primitive triples `(x, y, z)` outside `C`:
`chartHeightNat x y z = (‖x‖_∞ ‖y‖_∞ ‖z‖_∞ max(|F₁(x, y)| ‖z‖_∞, |F₂(x, y, z)|)) / gcd(F₁(x, y), F₂(x, y, z))`. -/
def chartHeightNat (x y z : ℤ × ℤ) : ℕ :=
  (MaxNorm2 x * MaxNorm2 y * MaxNorm2 z *
    max ((F1Int x y).natAbs * MaxNorm2 z) (F2Int x y z).natAbs) /
    Int.gcd (F1Int x y) (F2Int x y z)

lemma chartHeightNat_swap (x y z : ℤ × ℤ) :
    chartHeightNat y x z = chartHeightNat x y z := by
  have hneg_gcd : Int.gcd (-F1Int x y) (F2Int x y z) = Int.gcd (F1Int x y) (F2Int x y z) := by
    unfold Int.gcd; simp
  unfold chartHeightNat
  rw [F1Int_swap, F2Int_swap, Int.natAbs_neg, hneg_gcd, mul_comm (MaxNorm2 y) (MaxNorm2 x)]

lemma gcd_F1Int_F2Int_dvd_chartHeightNumer (x y z : ℤ × ℤ) :
    Int.gcd (F1Int x y) (F2Int x y z) ∣
      MaxNorm2 x * MaxNorm2 y * MaxNorm2 z *
        max ((F1Int x y).natAbs * MaxNorm2 z) (F2Int x y z).natAbs := by
  refine dvd_mul_of_dvd_right ?_ _
  rcases max_choice ((F1Int x y).natAbs * MaxNorm2 z) (F2Int x y z).natAbs with hmax | hmax <;>
    rw [hmax]
  · exact dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _
  · exact Nat.gcd_dvd_right _ _

/-- Integer `20`-section vector evaluated at `(x, y, z)` and `w = (w₁, w₂) ∈ ℤ × ℤ`. -/
def intSection20 (x y z w : ℤ × ℤ) (i : Fin 20) : ℤ :=
  match i.val with
  | 0  => w.1 * x.1 * y.1 * z.1 ^ 2
  | 1  => w.1 * x.1 * y.1 * z.1 * z.2
  | 2  => w.1 * x.1 * y.1 * z.2 ^ 2
  | 3  => w.1 * x.1 * y.2 * z.1 ^ 2
  | 4  => w.1 * x.1 * y.2 * z.1 * z.2
  | 5  => w.1 * x.1 * y.2 * z.2 ^ 2
  | 6  => w.1 * x.2 * y.1 * z.1 ^ 2
  | 7  => w.1 * x.2 * y.1 * z.1 * z.2
  | 8  => w.1 * x.2 * y.1 * z.2 ^ 2
  | 9  => w.1 * x.2 * y.2 * z.1 ^ 2
  | 10 => w.1 * x.2 * y.2 * z.1 * z.2
  | 11 => w.1 * x.2 * y.2 * z.2 ^ 2
  | 12 => w.2 * x.1 * y.1 * z.1
  | 13 => w.2 * x.1 * y.1 * z.2
  | 14 => w.2 * x.1 * y.2 * z.1
  | 15 => w.2 * x.1 * y.2 * z.2
  | 16 => w.2 * x.2 * y.1 * z.1
  | 17 => w.2 * x.2 * y.1 * z.2
  | 18 => w.2 * x.2 * y.2 * z.1
  | _  => w.2 * x.2 * y.2 * z.2

/-- Koszul blow-up coordinate representative of any nonzero integer triple `(x, y, z)` outside `C`
(`(F₁(x, y), F₂(x, y, z)) ≠ (0, 0)`). -/
def coordOfIntTriple (x y z : ℤ × ℤ)
    (hx : x ≠ (0, 0)) (hy : y ≠ (0, 0)) (hz : z ≠ (0, 0))
    (hu : ¬ (F1Int x y = 0 ∧ F2Int x y z = 0)) : Fano43Coord where
  x := ((x.1 : ℚ), (x.2 : ℚ))
  y := ((y.1 : ℚ), (y.2 : ℚ))
  z := ((z.1 : ℚ), (z.2 : ℚ))
  u := ((F1Int x y : ℚ), (F2Int x y z : ℚ))
  hx := fun h => hx (Prod.ext (Int.cast_injective (congrArg Prod.fst h))
    (Int.cast_injective (congrArg Prod.snd h)))
  hy := fun h => hy (Prod.ext (Int.cast_injective (congrArg Prod.fst h))
    (Int.cast_injective (congrArg Prod.snd h)))
  hz := fun h => hz (Prod.ext (Int.cast_injective (congrArg Prod.fst h))
    (Int.cast_injective (congrArg Prod.snd h)))
  hu := fun h => hu ⟨Int.cast_injective (congrArg Prod.fst h),
    Int.cast_injective (congrArg Prod.snd h)⟩
  koszul := by
    rw [← F1Int_cast, ← F2Int_cast]
    exact mul_comm _ _

lemma anticanonicalSection20_coordOfIntTriple (x y z : ℤ × ℤ)
    (hx : x ≠ (0, 0)) (hy : y ≠ (0, 0)) (hz : z ≠ (0, 0))
    (hu : ¬ (F1Int x y = 0 ∧ F2Int x y z = 0)) (i : Fin 20) :
    anticanonicalSection20 (coordOfIntTriple x y z hx hy hz hu) i =
      (intSection20 x y z (F1Int x y, F2Int x y z) i : ℚ) := by
  fin_cases i <;> simp [anticanonicalSection20, coordOfIntTriple, intSection20]

private lemma sup_intSection20_eq (x y z w : ℤ × ℤ) :
    (Finset.univ.sup fun i : Fin 20 => (intSection20 x y z w i).natAbs) =
      MaxNorm2 x * MaxNorm2 y * MaxNorm2 z *
        max (w.1.natAbs * MaxNorm2 z) w.2.natAbs := by
  set a0 := x.1.natAbs; set a1 := x.2.natAbs
  set b0 := y.1.natAbs; set b1 := y.2.natAbs
  set c0 := z.1.natAbs; set c1 := z.2.natAbs
  set d0 := w.1.natAbs; set d1 := w.2.natAbs
  set f : Fin 20 → ℕ := fun i => (intSection20 x y z w i).natAbs
  apply le_antisymm
  · refine Finset.sup_le fun i _ => ?_
    have ha0 : a0 ≤ MaxNorm2 x := le_max_left _ _
    have ha1 : a1 ≤ MaxNorm2 x := le_max_right _ _
    have hb0 : b0 ≤ MaxNorm2 y := le_max_left _ _
    have hb1 : b1 ≤ MaxNorm2 y := le_max_right _ _
    have hc0 : c0 ≤ MaxNorm2 z := le_max_left _ _
    have hc1 : c1 ≤ MaxNorm2 z := le_max_right _ _
    have hd0 : d0 * MaxNorm2 z ≤ max (d0 * MaxNorm2 z) d1 := le_max_left _ _
    have hd1 : d1 ≤ max (d0 * MaxNorm2 z) d1 := le_max_right _ _
    have hmul4 : ∀ {u v s t U V S T : ℕ}, u ≤ U → v ≤ V → s ≤ S → t ≤ T →
        u * v * s * t ≤ U * V * S * T := fun h1 h2 h3 h4 =>
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3) h4
    fin_cases i
    · calc f 0 = a0 * b0 * c0 * (d0 * c0) := by
            dsimp [f, intSection20, a0, b0, c0, d0]; simp [Int.natAbs_mul, Int.natAbs_pow]; ring
        _ ≤ _ := hmul4 ha0 hb0 hc0 (le_trans (Nat.mul_le_mul_left d0 hc0) hd0)
    · calc f 1 = a0 * b0 * c0 * (d0 * c1) := by
            dsimp [f, intSection20, a0, b0, c0, c1, d0]; simp [Int.natAbs_mul]; ring
        _ ≤ _ := hmul4 ha0 hb0 hc0 (le_trans (Nat.mul_le_mul_left d0 hc1) hd0)
    · calc f 2 = a0 * b0 * c1 * (d0 * c1) := by
            dsimp [f, intSection20, a0, b0, c1, d0]; simp [Int.natAbs_mul, Int.natAbs_pow]; ring
        _ ≤ _ := hmul4 ha0 hb0 hc1 (le_trans (Nat.mul_le_mul_left d0 hc1) hd0)
    · calc f 3 = a0 * b1 * c0 * (d0 * c0) := by
            dsimp [f, intSection20, a0, b1, c0, d0]; simp [Int.natAbs_mul, Int.natAbs_pow]; ring
        _ ≤ _ := hmul4 ha0 hb1 hc0 (le_trans (Nat.mul_le_mul_left d0 hc0) hd0)
    · calc f 4 = a0 * b1 * c0 * (d0 * c1) := by
            dsimp [f, intSection20, a0, b1, c0, c1, d0]; simp [Int.natAbs_mul]; ring
        _ ≤ _ := hmul4 ha0 hb1 hc0 (le_trans (Nat.mul_le_mul_left d0 hc1) hd0)
    · calc f 5 = a0 * b1 * c1 * (d0 * c1) := by
            dsimp [f, intSection20, a0, b1, c1, d0]; simp [Int.natAbs_mul, Int.natAbs_pow]; ring
        _ ≤ _ := hmul4 ha0 hb1 hc1 (le_trans (Nat.mul_le_mul_left d0 hc1) hd0)
    · calc f 6 = a1 * b0 * c0 * (d0 * c0) := by
            dsimp [f, intSection20, a1, b0, c0, d0]; simp [Int.natAbs_mul, Int.natAbs_pow]; ring
        _ ≤ _ := hmul4 ha1 hb0 hc0 (le_trans (Nat.mul_le_mul_left d0 hc0) hd0)
    · calc f 7 = a1 * b0 * c0 * (d0 * c1) := by
            dsimp [f, intSection20, a1, b0, c0, c1, d0]; simp [Int.natAbs_mul]; ring
        _ ≤ _ := hmul4 ha1 hb0 hc0 (le_trans (Nat.mul_le_mul_left d0 hc1) hd0)
    · calc f 8 = a1 * b0 * c1 * (d0 * c1) := by
            dsimp [f, intSection20, a1, b0, c1, d0]; simp [Int.natAbs_mul, Int.natAbs_pow]; ring
        _ ≤ _ := hmul4 ha1 hb0 hc1 (le_trans (Nat.mul_le_mul_left d0 hc1) hd0)
    · calc f 9 = a1 * b1 * c0 * (d0 * c0) := by
            dsimp [f, intSection20, a1, b1, c0, d0]; simp [Int.natAbs_mul, Int.natAbs_pow]; ring
        _ ≤ _ := hmul4 ha1 hb1 hc0 (le_trans (Nat.mul_le_mul_left d0 hc0) hd0)
    · calc f 10 = a1 * b1 * c0 * (d0 * c1) := by
            dsimp [f, intSection20, a1, b1, c0, c1, d0]; simp [Int.natAbs_mul]; ring
        _ ≤ _ := hmul4 ha1 hb1 hc0 (le_trans (Nat.mul_le_mul_left d0 hc1) hd0)
    · calc f 11 = a1 * b1 * c1 * (d0 * c1) := by
            dsimp [f, intSection20, a1, b1, c1, d0]; simp [Int.natAbs_mul, Int.natAbs_pow]; ring
        _ ≤ _ := hmul4 ha1 hb1 hc1 (le_trans (Nat.mul_le_mul_left d0 hc1) hd0)
    · calc f 12 = a0 * b0 * c0 * d1 := by
            dsimp [f, intSection20, a0, b0, c0, d1]; simp [Int.natAbs_mul]; ring
        _ ≤ _ := hmul4 ha0 hb0 hc0 hd1
    · calc f 13 = a0 * b0 * c1 * d1 := by
            dsimp [f, intSection20, a0, b0, c1, d1]; simp [Int.natAbs_mul]; ring
        _ ≤ _ := hmul4 ha0 hb0 hc1 hd1
    · calc f 14 = a0 * b1 * c0 * d1 := by
            dsimp [f, intSection20, a0, b1, c0, d1]; simp [Int.natAbs_mul]; ring
        _ ≤ _ := hmul4 ha0 hb1 hc0 hd1
    · calc f 15 = a0 * b1 * c1 * d1 := by
            dsimp [f, intSection20, a0, b1, c1, d1]; simp [Int.natAbs_mul]; ring
        _ ≤ _ := hmul4 ha0 hb1 hc1 hd1
    · calc f 16 = a1 * b0 * c0 * d1 := by
            dsimp [f, intSection20, a1, b0, c0, d1]; simp [Int.natAbs_mul]; ring
        _ ≤ _ := hmul4 ha1 hb0 hc0 hd1
    · calc f 17 = a1 * b0 * c1 * d1 := by
            dsimp [f, intSection20, a1, b0, c1, d1]; simp [Int.natAbs_mul]; ring
        _ ≤ _ := hmul4 ha1 hb0 hc1 hd1
    · calc f 18 = a1 * b1 * c0 * d1 := by
            dsimp [f, intSection20, a1, b1, c0, d1]; simp [Int.natAbs_mul]; ring
        _ ≤ _ := hmul4 ha1 hb1 hc0 hd1
    · calc f 19 = a1 * b1 * c1 * d1 := by
            dsimp [f, intSection20, a1, b1, c1, d1]; simp [Int.natAbs_mul]; ring
        _ ≤ _ := hmul4 ha1 hb1 hc1 hd1
  · have hle : ∀ i : Fin 20, f i ≤ Finset.univ.sup f := fun i => Finset.le_sup (Finset.mem_univ i)
    change max a0 a1 * max b0 b1 * max c0 c1 * max (d0 * max c0 c1) d1 ≤ Finset.univ.sup f
    rcases max_choice a0 a1 with hx_m | hx_m <;>
    rcases max_choice b0 b1 with hy_m | hy_m <;>
    rcases max_choice c0 c1 with hz_m | hz_m <;>
    rw [hx_m, hy_m, hz_m]
    · rcases max_choice (d0 * c0) d1 with hw_m | hw_m <;> rw [hw_m]
      · exact le_trans (by dsimp [f, intSection20, a0, b0, c0, d0]; simp [Int.natAbs_mul, Int.natAbs_pow]; ring_nf; rfl) (hle 0)
      · exact le_trans (by dsimp [f, intSection20, a0, b0, c0, d1]; simp [Int.natAbs_mul]; ring_nf; rfl) (hle 12)
    · rcases max_choice (d0 * c1) d1 with hw_m | hw_m <;> rw [hw_m]
      · exact le_trans (by dsimp [f, intSection20, a0, b0, c1, d0]; simp [Int.natAbs_mul, Int.natAbs_pow]; ring_nf; rfl) (hle 2)
      · exact le_trans (by dsimp [f, intSection20, a0, b0, c1, d1]; simp [Int.natAbs_mul]; ring_nf; rfl) (hle 13)
    · rcases max_choice (d0 * c0) d1 with hw_m | hw_m <;> rw [hw_m]
      · exact le_trans (by dsimp [f, intSection20, a0, b1, c0, d0]; simp [Int.natAbs_mul, Int.natAbs_pow]; ring_nf; rfl) (hle 3)
      · exact le_trans (by dsimp [f, intSection20, a0, b1, c0, d1]; simp [Int.natAbs_mul]; ring_nf; rfl) (hle 14)
    · rcases max_choice (d0 * c1) d1 with hw_m | hw_m <;> rw [hw_m]
      · exact le_trans (by dsimp [f, intSection20, a0, b1, c1, d0]; simp [Int.natAbs_mul, Int.natAbs_pow]; ring_nf; rfl) (hle 5)
      · exact le_trans (by dsimp [f, intSection20, a0, b1, c1, d1]; simp [Int.natAbs_mul]; ring_nf; rfl) (hle 15)
    · rcases max_choice (d0 * c0) d1 with hw_m | hw_m <;> rw [hw_m]
      · exact le_trans (by dsimp [f, intSection20, a1, b0, c0, d0]; simp [Int.natAbs_mul, Int.natAbs_pow]; ring_nf; rfl) (hle 6)
      · exact le_trans (by dsimp [f, intSection20, a1, b0, c0, d1]; simp [Int.natAbs_mul]; ring_nf; rfl) (hle 16)
    · rcases max_choice (d0 * c1) d1 with hw_m | hw_m <;> rw [hw_m]
      · exact le_trans (by dsimp [f, intSection20, a1, b0, c1, d0]; simp [Int.natAbs_mul, Int.natAbs_pow]; ring_nf; rfl) (hle 8)
      · exact le_trans (by dsimp [f, intSection20, a1, b0, c1, d1]; simp [Int.natAbs_mul]; ring_nf; rfl) (hle 17)
    · rcases max_choice (d0 * c0) d1 with hw_m | hw_m <;> rw [hw_m]
      · exact le_trans (by dsimp [f, intSection20, a1, b1, c0, d0]; simp [Int.natAbs_mul, Int.natAbs_pow]; ring_nf; rfl) (hle 9)
      · exact le_trans (by dsimp [f, intSection20, a1, b1, c0, d1]; simp [Int.natAbs_mul]; ring_nf; rfl) (hle 18)
    · rcases max_choice (d0 * c1) d1 with hw_m | hw_m <;> rw [hw_m]
      · exact le_trans (by dsimp [f, intSection20, a1, b1, c1, d0]; simp [Int.natAbs_mul, Int.natAbs_pow]; ring_nf; rfl) (hle 11)
      · exact le_trans (by dsimp [f, intSection20, a1, b1, c1, d1]; simp [Int.natAbs_mul]; ring_nf; rfl) (hle 19)

private lemma dvd_factor_of_eight_corners {g d a0 a1 b0 b1 c0 c1 : ℕ}
    (ha : Nat.gcd a0 a1 = 1) (hb : Nat.gcd b0 b1 = 1) (hc : Nat.gcd c0 c1 = 1)
    (h000 : g ∣ d * a0 * b0 * c0) (h001 : g ∣ d * a0 * b0 * c1)
    (h010 : g ∣ d * a0 * b1 * c0) (h011 : g ∣ d * a0 * b1 * c1)
    (h100 : g ∣ d * a1 * b0 * c0) (h101 : g ∣ d * a1 * b0 * c1)
    (h110 : g ∣ d * a1 * b1 * c0) (h111 : g ∣ d * a1 * b1 * c1) :
    g ∣ d := by
  have step_c : ∀ {m : ℕ}, g ∣ m * c0 → g ∣ m * c1 → g ∣ m := fun {m} h0 h1 => by
    have : g ∣ Nat.gcd (m * c0) (m * c1) := Nat.dvd_gcd h0 h1
    simpa [Nat.gcd_mul_left, hc] using this
  have h00 : g ∣ d * a0 * b0 := step_c h000 h001
  have h01 : g ∣ d * a0 * b1 := step_c h010 h011
  have h10 : g ∣ d * a1 * b0 := step_c h100 h101
  have h11 : g ∣ d * a1 * b1 := step_c h110 h111
  have h0 : g ∣ d * a0 := by
    have : g ∣ Nat.gcd (d * a0 * b0) (d * a0 * b1) := Nat.dvd_gcd h00 h01
    simpa [Nat.gcd_mul_left, hb] using this
  have h1 : g ∣ d * a1 := by
    have : g ∣ Nat.gcd (d * a1 * b0) (d * a1 * b1) := Nat.dvd_gcd h10 h11
    simpa [Nat.gcd_mul_left, hb] using this
  have : g ∣ Nat.gcd (d * a0) (d * a1) := Nat.dvd_gcd h0 h1
  simpa [Nat.gcd_mul_left, ha] using this

private lemma gcd_intSection20_eq {x y z : ℤ × ℤ} (w : ℤ × ℤ)
    (hx : Int.gcd x.1 x.2 = 1) (hy : Int.gcd y.1 y.2 = 1) (hz : Int.gcd z.1 z.2 = 1) :
    (Finset.univ.gcd fun i : Fin 20 => (intSection20 x y z w i).natAbs) =
      Int.gcd w.1 w.2 := by
  set f : Fin 20 → ℕ := fun i => (intSection20 x y z w i).natAbs
  apply Nat.dvd_antisymm
  · have hdvd : ∀ i : Fin 20, Finset.univ.gcd f ∣ f i :=
      fun i => Finset.gcd_dvd (Finset.mem_univ i)
    have hcop_z2 : Nat.gcd (z.1.natAbs ^ 2) (z.2.natAbs ^ 2) = 1 :=
      (Nat.Coprime.pow_left 2 (Nat.Coprime.pow_right 2 hz))
    have hw1 : Finset.univ.gcd f ∣ w.1.natAbs := by
      refine dvd_factor_of_eight_corners hx hy hcop_z2 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · simpa [f, intSection20, Int.natAbs_mul, Int.natAbs_pow] using hdvd 0
      · simpa [f, intSection20, Int.natAbs_mul, Int.natAbs_pow] using hdvd 2
      · simpa [f, intSection20, Int.natAbs_mul, Int.natAbs_pow] using hdvd 3
      · simpa [f, intSection20, Int.natAbs_mul, Int.natAbs_pow] using hdvd 5
      · simpa [f, intSection20, Int.natAbs_mul, Int.natAbs_pow] using hdvd 6
      · simpa [f, intSection20, Int.natAbs_mul, Int.natAbs_pow] using hdvd 8
      · simpa [f, intSection20, Int.natAbs_mul, Int.natAbs_pow] using hdvd 9
      · simpa [f, intSection20, Int.natAbs_mul, Int.natAbs_pow] using hdvd 11
    have hw2 : Finset.univ.gcd f ∣ w.2.natAbs := by
      refine dvd_factor_of_eight_corners hx hy hz ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · simpa [f, intSection20, Int.natAbs_mul] using hdvd 12
      · simpa [f, intSection20, Int.natAbs_mul] using hdvd 13
      · simpa [f, intSection20, Int.natAbs_mul] using hdvd 14
      · simpa [f, intSection20, Int.natAbs_mul] using hdvd 15
      · simpa [f, intSection20, Int.natAbs_mul] using hdvd 16
      · simpa [f, intSection20, Int.natAbs_mul] using hdvd 17
      · simpa [f, intSection20, Int.natAbs_mul] using hdvd 18
      · simpa [f, intSection20, Int.natAbs_mul] using hdvd 19
    exact Nat.dvd_gcd hw1 hw2
  · refine Finset.dvd_gcd fun i _ => ?_
    have hd1 : Int.gcd w.1 w.2 ∣ w.1.natAbs := Nat.gcd_dvd_left _ _
    have hd2 : Int.gcd w.1 w.2 ∣ w.2.natAbs := Nat.gcd_dvd_right _ _
    fin_cases i <;>
      dsimp [f, intSection20] <;>
      simp only [Int.natAbs_mul] <;>
      first
      | exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd1 _) _) _
      | exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd1 _) _) _) _
      | exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd2 _) _) _

/-- **`ℤ`-Saturation of the `20`-Section Anticanonical Linear System**:
For any primitive triple `(x, y, z) ∈ (ℤ²_prim)³` outside `C`, the projective `ℓ_∞` Weil height
`anticanonicalHeightNat` of `coordOfIntTriple x y z` equals `chartHeightNat x y z`. -/
theorem anticanonicalHeightNat_coordOfIntTriple {x y z : ℤ × ℤ}
    (hx : Int.gcd x.1 x.2 = 1) (hy : Int.gcd y.1 y.2 = 1) (hz : Int.gcd z.1 z.2 = 1)
    (hx0 : x ≠ (0, 0)) (hy0 : y ≠ (0, 0)) (hz0 : z ≠ (0, 0))
    (hu : ¬ (F1Int x y = 0 ∧ F2Int x y z = 0)) :
    anticanonicalHeightNat (Quotient.mk fano43Setoid (coordOfIntTriple x y z hx0 hy0 hz0 hu)) =
      chartHeightNat x y z := by
  change projHeight20 (anticanonicalSection20 (coordOfIntTriple x y z hx0 hy0 hz0 hu)) =
    chartHeightNat x y z
  have hsec : anticanonicalSection20 (coordOfIntTriple x y z hx0 hy0 hz0 hu) =
      fun i => (intSection20 x y z (F1Int x y, F2Int x y z) i : ℚ) :=
    funext (anticanonicalSection20_coordOfIntTriple x y z hx0 hy0 hz0 hu)
  rw [hsec, projHeight20_intCast, sup_intSection20_eq, gcd_intSection20_eq _ hx hy hz]
  rfl

/-- Lower bound `‖x‖_∞ ‖y‖_∞ ‖z‖_∞² ≤ chartHeightNat x y z` whenever `F₁(x, y) ≠ 0`, guaranteeing
finiteness of bounded-height sets. -/
lemma prod_maxNorm2_le_chartHeightNat {x y z : ℤ × ℤ} (hF1 : F1Int x y ≠ 0) :
    MaxNorm2 x * MaxNorm2 y * (MaxNorm2 z) ^ 2 ≤ chartHeightNat x y z := by
  set e : ℕ := Int.gcd (F1Int x y) (F2Int x y z)
  have hF1_pos : 0 < (F1Int x y).natAbs := Int.natAbs_pos.mpr hF1
  have he_dvd_F1 : e ∣ (F1Int x y).natAbs := Nat.gcd_dvd_left _ _
  have he_pos : 0 < e := Nat.pos_of_dvd_of_pos he_dvd_F1 hF1_pos
  have he_le_F1 : e ≤ (F1Int x y).natAbs := Nat.le_of_dvd hF1_pos he_dvd_F1
  have hdvd : e ∣ MaxNorm2 x * MaxNorm2 y * MaxNorm2 z *
      max ((F1Int x y).natAbs * MaxNorm2 z) (F2Int x y z).natAbs :=
    gcd_F1Int_F2Int_dvd_chartHeightNumer x y z
  apply Nat.le_of_mul_le_mul_left _ he_pos
  unfold chartHeightNat
  change e * (MaxNorm2 x * MaxNorm2 y * MaxNorm2 z ^ 2) ≤
    e * ((MaxNorm2 x * MaxNorm2 y * MaxNorm2 z *
      max ((F1Int x y).natAbs * MaxNorm2 z) (F2Int x y z).natAbs) / e)
  rw [Nat.mul_div_cancel' hdvd]
  calc e * (MaxNorm2 x * MaxNorm2 y * MaxNorm2 z ^ 2)
      = MaxNorm2 x * MaxNorm2 y * MaxNorm2 z * (e * MaxNorm2 z) := by ring
    _ ≤ MaxNorm2 x * MaxNorm2 y * MaxNorm2 z * ((F1Int x y).natAbs * MaxNorm2 z) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ he_le_F1)
    _ ≤ MaxNorm2 x * MaxNorm2 y * MaxNorm2 z *
          max ((F1Int x y).natAbs * MaxNorm2 z) (F2Int x y z).natAbs :=
        Nat.mul_le_mul_left _ (le_max_left _ _)

/-! ### Exact Finite Torsor Bijection `thinComplementBoundedHeight B ↔ openTriplesFinset B` -/

/-- Canonical primitive integer triples `(x, y, z)` parameterizing `X(ℚ) \ Z_LST(X)`:
`IsCanon2 x ∧ IsCanon2 y ∧ IsCanon2 z ∧ F1Int x y ≠ 0 ∧ ¬ IsSquare (z.1 * z.2)`. -/
def IsOpenTriple (x y z : ℤ × ℤ) : Prop :=
  IsCanon2 x ∧ IsCanon2 y ∧ IsCanon2 z ∧ F1Int x y ≠ 0 ∧ ¬ IsSquare (z.1 * z.2)

/-- Map from canonical triples `(x, y, z)` with `F₁(x, y) ≠ 0` to `X(ℚ) = Fano43Point`. -/
def pointOfTriple (x y z : ℤ × ℤ) (hx : IsCanon2 x) (hy : IsCanon2 y) (hz : IsCanon2 z)
    (hF1 : F1Int x y ≠ 0) : Fano43Point :=
  Quotient.mk fano43Setoid
    (coordOfIntTriple x y z hx.ne_zero hy.ne_zero hz.ne_zero (fun h => hF1 h.1))

lemma pointOfTriple_not_inThinLST {x y z : ℤ × ℤ}
    (hx : IsCanon2 x) (hy : IsCanon2 y) (hz : IsCanon2 z)
    (hF1 : F1Int x y ≠ 0) (hsq : ¬ IsSquare (z.1 * z.2)) :
    ¬ InThinLST (pointOfTriple x y z hx hy hz hF1) := by
  unfold pointOfTriple InThinLST
  dsimp [Quotient.lift_mk, InThinLSTCoord, InHigherALocusCoord, coordOfIntTriple]
  push Not
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · rw [← F1Int_cast]
    exact Int.cast_ne_zero.mpr hF1
  · have hsx := sQuad_ne_zero_of_not_isSquare hx.ne_zero hsq
    have : ((sQuad z x : ℤ) : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hsx
    simpa [sQuad] using this
  · have hsy := sQuad_ne_zero_of_not_isSquare hy.ne_zero hsq
    have : ((sQuad z y : ℤ) : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hsy
    simpa [sQuad] using this
  · intro hrat_sq
    apply hsq
    exact isSquare_rat_intCast_iff.mp (by simpa using hrat_sq)

lemma pointOfTriple_injective {x y z x' y' z' : ℤ × ℤ}
    (hx : IsCanon2 x) (hy : IsCanon2 y) (hz : IsCanon2 z) (hF1 : F1Int x y ≠ 0)
    (hx' : IsCanon2 x') (hy' : IsCanon2 y') (hz' : IsCanon2 z') (hF1' : F1Int x' y' ≠ 0)
    (heq : pointOfTriple x y z hx hy hz hF1 = pointOfTriple x' y' z' hx' hy' hz' hF1') :
    x = x' ∧ y = y' ∧ z = z' := by
  rcases Quotient.exact heq with ⟨lx, ly, lz, _, hlx, hly, hlz, _⟩
  exact ⟨(canon2_unique_of_scaled hx hx' hlx).1.symm,
    (canon2_unique_of_scaled hy hy' hly).1.symm,
    (canon2_unique_of_scaled hz hz' hlz).1.symm⟩

/-- Every rational point `P ∈ X(ℚ) \ Z_LST(X)` comes from a unique canonical `IsOpenTriple`. -/
theorem exists_openTriple_of_not_inThinLST {P : Fano43Point} (hP : ¬ InThinLST P) :
    ∃ (x y z : ℤ × ℤ) (h : IsOpenTriple x y z),
      P = pointOfTriple x y z h.1 h.2.1 h.2.2.1 h.2.2.2.1 := by
  refine Quotient.inductionOn P (fun a ha => ?_) hP
  change ¬ InThinLSTCoord a at ha
  unfold InThinLSTCoord InHigherALocusCoord at ha
  push Not at ha
  rcases ha with ⟨⟨hF1_a, _, _⟩, hsq_a⟩
  obtain ⟨x, lx, hx_c, hlx⟩ := exists_canon2_of_ne_zero a.hx
  obtain ⟨y, ly, hy_c, hly⟩ := exists_canon2_of_ne_zero a.hy
  obtain ⟨z, lz, hz_c, hlz⟩ := exists_canon2_of_ne_zero a.hz
  have hlx_ne : (lx : ℚ) ≠ 0 := Units.ne_zero lx
  have hly_ne : (ly : ℚ) ≠ 0 := Units.ne_zero ly
  have hlz_ne : (lz : ℚ) ≠ 0 := Units.ne_zero lz
  have hF1_eq : F1Rat a.x a.y = (lx : ℚ) * (ly : ℚ) * (F1Int x y : ℚ) := by
    rw [F1Int_cast, hlx, hly]; unfold F1Rat; ring
  have hF2_eq : F2Rat a.x a.y a.z = (lx : ℚ) * (ly : ℚ) * (lz : ℚ) * (F2Int x y z : ℚ) := by
    rw [F2Int_cast, hlx, hly, hlz]; unfold F2Rat; ring
  have hF1_int : F1Int x y ≠ 0 := by
    intro h0
    rw [h0] at hF1_eq
    exact hF1_a (by simpa using hF1_eq)
  have hsq_int : ¬ IsSquare (z.1 * z.2) := by
    intro hsq
    apply hsq_a
    rcases hsq with ⟨m, hm⟩
    refine ⟨(lz : ℚ) * (m : ℚ), ?_⟩
    rw [hlz]
    dsimp
    calc ((lz : ℚ) * (z.1 : ℚ)) * ((lz : ℚ) * (z.2 : ℚ))
        = (lz : ℚ) ^ 2 * ((z.1 * z.2 : ℤ) : ℚ) := by push_cast; ring
      _ = (lz : ℚ) ^ 2 * ((m * m : ℤ) : ℚ) := by rw [hm]
      _ = ((lz : ℚ) * (m : ℚ)) * ((lz : ℚ) * (m : ℚ)) := by push_cast; ring
  have hau1_ne : a.u.1 ≠ 0 := by
    intro hu0
    have hkos := a.koszul
    rw [hu0, zero_mul] at hkos
    exact a.hu (Prod.ext hu0 ((mul_eq_zero.mp hkos.symm).resolve_right hF1_a))
  have hopen : IsOpenTriple x y z := ⟨hx_c, hy_c, hz_c, hF1_int, hsq_int⟩
  refine ⟨x, y, z, hopen, ?_⟩
  apply Eq.symm
  apply Quotient.sound
  set mval : ℚ := a.u.1 / ((lx : ℚ) * (ly : ℚ) * (F1Int x y : ℚ))
  have hF1_q : (F1Int x y : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hF1_int
  have hm_ne : mval ≠ 0 := div_ne_zero hau1_ne (mul_ne_zero (mul_ne_zero hlx_ne hly_ne) hF1_q)
  refine ⟨lx, ly, lz, Units.mk0 mval hm_ne, hlx, hly, hlz, ?_⟩
  dsimp [coordOfIntTriple, mval]
  ext
  · dsimp
    field_simp [hlx_ne, hly_ne, hF1_q]
  · dsimp
    have hkos := a.koszul
    rw [hF1_eq, hF2_eq] at hkos
    field_simp [hlx_ne, hly_ne, hF1_q]
    apply mul_left_cancel₀ (mul_ne_zero hlx_ne hly_ne)
    linear_combination hkos.symm

/-- Bounding box `[-N, N]² ⊂ ℤ × ℤ` as a `Finset`. -/
def intBox2 (N : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.Icc (-(N : ℤ)) (N : ℤ)) ×ˢ (Finset.Icc (-(N : ℤ)) (N : ℤ))

lemma mem_intBox2_iff {N : ℕ} {p : ℤ × ℤ} :
    p ∈ intBox2 N ↔ MaxNorm2 p ≤ N := by
  simp only [intBox2, Finset.mem_product, Finset.mem_Icc, MaxNorm2, max_le_iff]
  omega

/-- Finite `Finset` of canonical `IsOpenTriple`s `(x, y, z)` of anticanonical height `≤ B`. -/
def openTriplesFinset (B : ℝ) : Finset ((ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ)) :=
  let N : ℕ := Nat.floor (max B 0)
  ((intBox2 N) ×ˢ ((intBox2 N) ×ˢ (intBox2 N))).filter fun t =>
    IsOpenTriple t.1 t.2.1 t.2.2 ∧ (chartHeightNat t.1 t.2.1 t.2.2 : ℝ) ≤ B

lemma mem_openTriplesFinset_iff {B : ℝ} {t : (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ)} :
    t ∈ openTriplesFinset B ↔
      IsOpenTriple t.1 t.2.1 t.2.2 ∧ (chartHeightNat t.1 t.2.1 t.2.2 : ℝ) ≤ B := by
  dsimp [openTriplesFinset]
  rw [Finset.mem_filter]
  refine ⟨fun h => h.2, fun ⟨hop, hB⟩ => ⟨?_, hop, hB⟩⟩
  rcases hop with ⟨hx, hy, hz, hF1, _⟩
  have hprod := prod_maxNorm2_le_chartHeightNat (x := t.1) (y := t.2.1) (z := t.2.2) hF1
  have hx1 : 1 ≤ MaxNorm2 t.1 := hx.maxNorm2_pos
  have hy1 : 1 ≤ MaxNorm2 t.2.1 := hy.maxNorm2_pos
  have hz1 : 1 ≤ MaxNorm2 t.2.2 := hz.maxNorm2_pos
  have hchart_pos : 1 ≤ chartHeightNat t.1 t.2.1 t.2.2 := by
    have : 1 * 1 * 1 ^ 2 ≤ MaxNorm2 t.1 * MaxNorm2 t.2.1 * (MaxNorm2 t.2.2) ^ 2 :=
      Nat.mul_le_mul (Nat.mul_le_mul hx1 hy1) (Nat.pow_le_pow_left hz1 2)
    omega
  have hB_nonneg : 0 ≤ B := le_trans (by positivity) hB
  have hmax_B : max B 0 = B := max_eq_left hB_nonneg
  have hchart_le : chartHeightNat t.1 t.2.1 t.2.2 ≤ Nat.floor (max B 0) := by
    rw [hmax_B]
    exact Nat.le_floor hB
  have hx_le : MaxNorm2 t.1 ≤ Nat.floor (max B 0) := by
    calc MaxNorm2 t.1
        = MaxNorm2 t.1 * 1 * 1 := by ring
      _ ≤ MaxNorm2 t.1 * MaxNorm2 t.2.1 * (MaxNorm2 t.2.2) ^ 2 :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ hy1) (by nlinarith)
      _ ≤ chartHeightNat t.1 t.2.1 t.2.2 := hprod
      _ ≤ Nat.floor (max B 0) := hchart_le
  have hy_le : MaxNorm2 t.2.1 ≤ Nat.floor (max B 0) := by
    calc MaxNorm2 t.2.1
        = 1 * MaxNorm2 t.2.1 * 1 := by ring
      _ ≤ MaxNorm2 t.1 * MaxNorm2 t.2.1 * (MaxNorm2 t.2.2) ^ 2 :=
          Nat.mul_le_mul (Nat.mul_le_mul_right _ hx1) (by nlinarith)
      _ ≤ chartHeightNat t.1 t.2.1 t.2.2 := hprod
      _ ≤ Nat.floor (max B 0) := hchart_le
  have hz_le : MaxNorm2 t.2.2 ≤ Nat.floor (max B 0) := by
    calc MaxNorm2 t.2.2
        ≤ (MaxNorm2 t.2.2) ^ 2 := by nlinarith
      _ = 1 * 1 * (MaxNorm2 t.2.2) ^ 2 := by ring
      _ ≤ MaxNorm2 t.1 * MaxNorm2 t.2.1 * (MaxNorm2 t.2.2) ^ 2 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul hx1 hy1)
      _ ≤ chartHeightNat t.1 t.2.1 t.2.2 := hprod
      _ ≤ Nat.floor (max B 0) := hchart_le
  simp only [Finset.mem_product, mem_intBox2_iff]
  exact ⟨hx_le, hy_le, hz_le⟩

/-- **Exact Torsor Bijection**:
For every real height bound `B : ℝ`, `thinComplementBoundedHeight B` is finite and in exact
`1`-to-`1` correspondence with `openTriplesFinset B`. -/
theorem thinComplementBoundedHeight_eq_image (B : ℝ) :
    thinComplementBoundedHeight B =
      ((openTriplesFinset B).attach.image fun ⟨t, ht⟩ =>
        let hop := (mem_openTriplesFinset_iff.mp ht).1
        pointOfTriple t.1 t.2.1 t.2.2 hop.1 hop.2.1 hop.2.2.1 hop.2.2.2.1 : Finset Fano43Point) := by
  ext P
  dsimp [thinComplementBoundedHeight]
  simp only [Finset.coe_image, Set.mem_image, Finset.coe_attach, Set.mem_univ, true_and,
    Subtype.exists]
  constructor
  · rintro ⟨hnot, hB⟩
    obtain ⟨x, y, z, hop, rfl⟩ := exists_openTriple_of_not_inThinLST hnot
    have hht : anticanonicalHeight (pointOfTriple x y z hop.1 hop.2.1 hop.2.2.1 hop.2.2.2.1) =
        (chartHeightNat x y z : ℝ) := by
      unfold anticanonicalHeight pointOfTriple
      exact_mod_cast anticanonicalHeightNat_coordOfIntTriple
        hop.1.1 hop.2.1.1 hop.2.2.1.1 hop.1.ne_zero hop.2.1.ne_zero hop.2.2.1.ne_zero
        (fun h => hop.2.2.2.1 h.1)
    rw [hht] at hB
    exact ⟨(x, y, z), mem_openTriplesFinset_iff.mpr ⟨hop, hB⟩, rfl⟩
  · rintro ⟨t, ht, rfl⟩
    obtain ⟨hop, hB⟩ := mem_openTriplesFinset_iff.mp ht
    refine ⟨pointOfTriple_not_inThinLST hop.1 hop.2.1 hop.2.2.1 hop.2.2.2.1 hop.2.2.2.2, ?_⟩
    unfold anticanonicalHeight pointOfTriple
    rw [anticanonicalHeightNat_coordOfIntTriple
      hop.1.1 hop.2.1.1 hop.2.2.1.1 hop.1.ne_zero hop.2.1.ne_zero hop.2.2.1.ne_zero
      (fun h => hop.2.2.2.1 h.1)]
    exact hB

/-- Exact cardinality bridge `#(thinComplementBoundedHeight B) = #(openTriplesFinset B)`. -/
theorem ncard_thinComplementBoundedHeight_eq (B : ℝ) :
    (thinComplementBoundedHeight B).ncard = (openTriplesFinset B).card := by
  rw [thinComplementBoundedHeight_eq_image B, Set.ncard_coe_finset, Finset.card_image_of_injective]
  · exact Finset.card_attach
  · rintro ⟨t₁, ht₁⟩ ⟨t₂, ht₂⟩ heq
    dsimp at heq
    obtain ⟨hx, hy, hz⟩ := pointOfTriple_injective _ _ _ _ _ _ _ _ heq
    ext1
    dsimp
    exact Prod.ext hx (Prod.ext hy hz)

/-! ### Global Northcott Finiteness on `X(ℚ)` -/

/-- Signed cleared primitive integer `20`-tuple of `v ∈ ℚ²⁰ \ {0}`. -/
private def primIntVec20 (v : Fin 20 → ℚ) (i : Fin 20) : ℤ :=
  ((v i).num * ((projClearDen20 v / (v i).den : ℕ) : ℤ)) /
    ((Finset.univ.gcd (projClearedCoord20 v) : ℕ) : ℤ)

/-- **Northcott Finiteness Theorem for `(X(ℚ), H_{-K_X})`**:
Because `Ψ : X(ℚ) ↪ ℙ¹⁹(ℚ)` (`anticanonicalEmbedding_injective`) is globally injective across both
`X \ E_C` and `E_C`, `{ P : Fano43Point | anticanonicalHeight P ≤ B }` is finite for every `B : ℝ`. -/
theorem northcott_finite (B : ℝ) :
    { P : Fano43Point | anticanonicalHeight P ≤ B }.Finite := by
  set N : ℕ := Nat.floor (max B 0)
  set box20 : Set (Fin 20 → ℤ) := Set.pi Set.univ fun _ => Set.Icc (-(N : ℤ)) (N : ℤ)
  have hbox_fin : box20.Finite := Set.Finite.pi fun _ => Set.finite_Icc _ _
  let encodeP19 : P19Coord → (Fin 20 → ℤ) := fun v => primIntVec20 v.1
  have hprim_rel : ∀ v : P19Coord,
      ∃ hv : (fun i => ((encodeP19 v i : ℤ) : ℚ)) ≠ 0,
        P19Rel ⟨fun i => ((encodeP19 v i : ℤ) : ℚ), hv⟩ v := by
    intro v
    set D : ℕ := projClearDen20 v.1
    have hD_pos : 0 < D := by
      refine Nat.pos_of_ne_zero fun h0 => ?_
      have hlcm : (Finset.univ.lcm fun i : Fin 20 => (v.1 i).den) = 0 := h0
      rw [Finset.lcm_eq_zero_iff] at hlcm
      rcases hlcm with ⟨i, _, hi⟩
      exact (v.1 i).den_nz hi
    set raw : Fin 20 → ℤ := fun i => (v.1 i).num * ((D / (v.1 i).den : ℕ) : ℤ)
    have hraw_eq : ∀ i : Fin 20, (D : ℚ) * v.1 i = (raw i : ℚ) := by
      intro i
      have hdvd : (v.1 i).den ∣ D := Finset.dvd_lcm (Finset.mem_univ i)
      have hmul : (D : ℚ) = ((v.1 i).den : ℚ) * ((D / (v.1 i).den : ℕ) : ℚ) := by
        exact_mod_cast (Nat.mul_div_cancel' hdvd).symm
      have hden_ne : ((v.1 i).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (v.1 i).den_nz
      calc (D : ℚ) * v.1 i
          = ((v.1 i).den : ℚ) * ((D / (v.1 i).den : ℕ) : ℚ) *
              (((v.1 i).num : ℚ) / ((v.1 i).den : ℚ)) := by
              rw [hmul, Rat.num_div_den (v.1 i)]
        _ = ((v.1 i).num : ℚ) * ((D / (v.1 i).den : ℕ) : ℚ) := by
              rw [mul_comm ((v.1 i).den : ℚ), mul_assoc, mul_div_cancel₀ _ hden_ne, mul_comm]
        _ = (raw i : ℚ) := by dsimp [raw]; push_cast; rfl
    set g : ℕ := Finset.univ.gcd (projClearedCoord20 v.1)
    have hg_pos : 0 < g := by
      refine Nat.pos_of_ne_zero fun hg0 => v.2 ?_
      ext i
      have hi0 : projClearedCoord20 v.1 i = 0 := by
        have hd : g ∣ projClearedCoord20 v.1 i := Finset.gcd_dvd (Finset.mem_univ i)
        rwa [hg0, zero_dvd_iff] at hd
      have hraw0 : raw i = 0 := Int.natAbs_eq_zero.mp hi0
      have hD_ne : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD_pos.ne'
      have h1 := hraw_eq i
      rw [hraw0, Int.cast_zero] at h1
      exact (mul_eq_zero.mp h1).resolve_left hD_ne
    have hgdvd : ∀ i : Fin 20, (g : ℤ) ∣ raw i := fun i =>
      Int.ofNat_dvd_left.mpr (Finset.gcd_dvd (Finset.mem_univ i))
    have hmul_g : ∀ i : Fin 20, (g : ℤ) * encodeP19 v i = raw i := fun i =>
      Int.mul_ediv_cancel' (hgdvd i)
    set cval : ℚ := (g : ℚ) / (D : ℚ)
    have hD_ne : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD_pos.ne'
    have hg_ne : (g : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hg_pos.ne'
    have hc_ne : cval ≠ 0 := div_ne_zero hg_ne hD_ne
    have hv_scale : ∀ i : Fin 20, v.1 i = cval * ((encodeP19 v i : ℤ) : ℚ) := by
      intro i
      apply mul_left_cancel₀ hD_ne
      rw [hraw_eq i, ← hmul_g i]
      dsimp [cval]
      push_cast
      field_simp [hD_ne]
    have henc_ne : (fun i => ((encodeP19 v i : ℤ) : ℚ)) ≠ 0 := by
      intro h0
      apply v.2
      ext i
      rw [hv_scale i, congrFun h0 i]
      simp
    exact ⟨henc_ne, ⟨Units.mk0 cval hc_ne, hv_scale⟩⟩
  let toVec : P19 → (Fin 20 → ℤ) := fun Q => encodeP19 (Quotient.out Q)
  have hmem_box : ∀ P ∈ { P : Fano43Point | anticanonicalHeight P ≤ B },
      toVec (anticanonicalEmbedding P) ∈ box20 := by
    intro P hP
    change anticanonicalHeight P ≤ B at hP
    set v : P19Coord := Quotient.out (anticanonicalEmbedding P)
    have hht : projHeight20 v.1 ≤ N := by
      have hB_nn : 0 ≤ B := le_trans (by unfold anticanonicalHeight; positivity) hP
      have hQ : heightP19 (anticanonicalEmbedding P) = projHeight20 v.1 := by
        conv_lhs => rw [← Quotient.out_eq (anticanonicalEmbedding P)]
        rfl
      rw [← hQ]
      have hmax : max B 0 = B := max_eq_left hB_nn
      change anticanonicalHeightNat P ≤ Nat.floor (max B 0)
      rw [hmax]
      exact Nat.le_floor hP
    intro i _
    dsimp [toVec, encodeP19, primIntVec20]
    set raw_i : ℤ := (v.1 i).num * ((projClearDen20 v.1 / (v.1 i).den : ℕ) : ℤ)
    set g : ℕ := Finset.univ.gcd (projClearedCoord20 v.1)
    have hgdvd_i : (g : ℤ) ∣ raw_i :=
      Int.ofNat_dvd_left.mpr (Finset.gcd_dvd (Finset.mem_univ i))
    have habs : (raw_i / (g : ℤ)).natAbs ≤ N := by
      have hdiv_abs : (raw_i / (g : ℤ)).natAbs = raw_i.natAbs / g := by
        have hmul : (g : ℤ) * (raw_i / (g : ℤ)) = raw_i := Int.mul_ediv_cancel' hgdvd_i
        have hmul_abs : g * (raw_i / (g : ℤ)).natAbs = raw_i.natAbs := by
          have := congrArg Int.natAbs hmul
          simpa [Int.natAbs_mul, Int.natAbs_natCast] using this
        rcases Nat.eq_zero_or_pos g with hg0 | hg0
        · simp [hg0]
        · rw [← hmul_abs, Nat.mul_div_cancel_left _ hg0]
      rw [hdiv_abs]
      have hle_sup : raw_i.natAbs ≤ Finset.univ.sup (projClearedCoord20 v.1) :=
        Finset.le_sup (f := projClearedCoord20 v.1) (Finset.mem_univ i)
      exact le_trans (Nat.div_le_div_right hle_sup) hht
    change -(N : ℤ) ≤ raw_i / (g : ℤ) ∧ raw_i / (g : ℤ) ≤ (N : ℤ)
    omega
  have hinj : Set.InjOn (fun P => toVec (anticanonicalEmbedding P))
      { P : Fano43Point | anticanonicalHeight P ≤ B } := by
    intro P₁ _ P₂ _ heq
    apply anticanonicalEmbedding_injective
    set v₁ : P19Coord := Quotient.out (anticanonicalEmbedding P₁)
    set v₂ : P19Coord := Quotient.out (anticanonicalEmbedding P₂)
    obtain ⟨h₁, hrel₁⟩ := hprim_rel v₁
    obtain ⟨h₂, hrel₂⟩ := hprim_rel v₂
    have heq' : encodeP19 v₁ = encodeP19 v₂ := heq
    have hsame : (⟨fun i => ((encodeP19 v₁ i : ℤ) : ℚ), h₁⟩ : P19Coord) =
        ⟨fun i => ((encodeP19 v₂ i : ℤ) : ℚ), h₂⟩ := by
      ext1; funext i; dsimp; rw [congrFun heq' i]
    rw [← Quotient.out_eq (anticanonicalEmbedding P₁),
        ← Quotient.out_eq (anticanonicalEmbedding P₂)]
    exact Quotient.sound (p19Rel_trans (p19Rel_symm hrel₁) (hsame ▸ hrel₂))
  exact hbox_fin.subset (Set.image_subset_iff.mpr hmem_box) |>.of_finite_image hinj

lemma zariskiOpenBoundedHeight_finite (U : Set Fano43Point) (B : ℝ) :
    (zariskiOpenBoundedHeight U B).Finite :=
  (northcott_finite B).subset fun _ h => h.2

end TruthMines.FanoThreefold43Manin

end
