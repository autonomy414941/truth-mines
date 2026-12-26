module

public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.Data.Nat.Squarefree
public import TruthMines.Results.QuarticDelPezzoD4Manin.Model

/-!
# Rational `ℤ`-GCD Universal Sub-Torsor Bijection for Non-Split `D₄` Quartic Del Pezzo Surfaces

For any non-square integer `d : ℤ` (`¬ IsSquare d`), every point `P ∈ U_d(ℚ) = (S_d \ (ℓ_+ ∪ ℓ_-))(ℚ)`
satisfies `x₁ ≠ 0` (`onSurfaceCoord_and_offLinesCoord_iff`) and therefore admits a unique primitive
integral projective representative `(x₀, x₁, x₂, x₃, x₄) ∈ ℤ⁵` with `x₁ > 0`, `x₀ ≥ 0`,
`gcd(|x₀|, x₁, |x₂|, |x₃|, |x₄|) = 1`, `x₀ x₁ = x₂²`, `x₁ x₄ = x₃² - d x₀²`, and
`H_{-K_{S_d}}(P) = max(|x₀|, x₁, |x₂|, |x₃|, |x₄|)`.

Splitting `U_d(ℚ)` into:
1. the rational plane conic `C₀ = {x₀ = x₂ = 0, x₁ x₄ = x₃²}` (`conicPoints d B`, parametrized by
   `(0, a², 0, ±a b, b²)` with `gcd(a, b) = 1`, contributing `O(B)` points of height `≤ B`), and
2. the open dense locus `x₀ > 0, x₁ > 0` (`interiorPoints d B`),

this module constructs an explicit, unconditional `1`-to-`1` bijection (`card_interiorPoints_eq_card_torsorPoints`)
between `interiorPoints d B` and the finite set `torsorPoints d B` of rational `ℤ`-gcd sub-torsor
tuples `(g, w₁, v₂, y₁, y₂, y₀, y₃, ε₂)` satisfying:
* `g ∣ squarePart d`, `Nat.Coprime w₁ (squarePart d / g)`, `Squarefree v₂`, `1 ≤ v₂`,
  `1 ≤ w₁`, `1 ≤ y₁`, `1 ≤ y₂`, `1 ≤ y₀`, `ε₂ ∈ {-1, 1}`,
* `Nat.Coprime y₀ (g * w₁ * v₂ * y₁)`, `Nat.Coprime y₁ y₃.natAbs`,
* `((v₂ * y₁ ^ 2 : ℕ) : ℤ) ∣ (y₃ ^ 2 - (d / (g : ℤ) ^ 2) * (y₀ : ℤ) ^ 4 * (y₂ : ℤ) ^ 2)`,
* `Nat.Coprime x₄.natAbs (v₂ * w₁ * y₂)` where
  `x₄ = (y₃ ^ 2 - (d / (g : ℤ) ^ 2) * (y₀ : ℤ) ^ 4 * (y₂ : ℤ) ^ 2) / ((v₂ * y₁ ^ 2 : ℕ) : ℤ)`,
* and all five reconstructed coordinates `(x₀, x₁, x₂, x₃, x₄)` bounded in absolute value by `B`.

Crucially, this parameterization operates purely over `ℤ` via `Nat.gcd` and `squarePart`, avoiding
both ideal class groups of imaginary quadratic fields (`d < 0`) and infinite Pell unit groups of
real quadratic fields (`d > 1`).
-/

@[expose] public section

open Finset
open scoped Classical

noncomputable section

namespace QuarticDelPezzoD4Manin

/-! ### Elementary Arithmetic of `squarePart`, `squarefreeCore`, and `Squarefree` Divisibility -/

lemma ne_zero_of_not_isSquare {d : ℤ} (hd : ¬ IsSquare d) : d ≠ 0 := by
  intro h0
  exact hd ⟨0, by simp [h0]⟩

lemma squarePart_pos (d : ℤ) : 1 ≤ squarePart d :=
  le_max_left 1 _

lemma sq_squarePart_dvd (d : ℤ) : ((squarePart d : ℤ) ^ 2) ∣ d := by
  unfold squarePart
  set S := (Finset.Icc 1 d.natAbs).filter fun s : ℕ => ((s : ℤ) ^ 2) ∣ d
  by_cases hS : S.Nonempty
  · obtain ⟨m, hm_mem, hm_sup⟩ := Finset.exists_mem_eq_sup S hS id
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm_mem).1).1
    have hmax : max 1 (S.sup id) = m := by
      rw [hm_sup, id, max_eq_right hm1]
    rw [hmax]
    exact (Finset.mem_filter.mp hm_mem).2
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS]
    simp

lemma le_squarePart_of_sq_dvd {d : ℤ} (hd : d ≠ 0) {s : ℕ} (hs : 1 ≤ s)
    (hdvd : ((s : ℤ) ^ 2) ∣ d) : s ≤ squarePart d := by
  have hs_le : s ≤ d.natAbs := by
    have hdvd_nat : s ^ 2 ∣ d.natAbs := by
      have := Int.natAbs_dvd_natAbs.mpr hdvd
      simpa [Int.natAbs_pow] using this
    have hs2_le : s ^ 2 ≤ d.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr hd) hdvd_nat
    have hs_le_sq : s ≤ s ^ 2 := by nlinarith
    exact le_trans hs_le_sq hs2_le
  have hmem : s ∈ (Finset.Icc 1 d.natAbs).filter (fun t : ℕ => ((t : ℤ) ^ 2) ∣ d) :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hs, hs_le⟩, hdvd⟩
  exact le_trans (Finset.le_sup (f := id) hmem) (le_max_right 1 _)

lemma mul_squarefreeCore_eq (d : ℤ) :
    ((squarePart d : ℤ) ^ 2) * squarefreeCore d = d :=
  Int.mul_ediv_cancel' (sq_squarePart_dvd d)

lemma squarefreeCore_ne_zero {d : ℤ} (hd : d ≠ 0) : squarefreeCore d ≠ 0 := by
  intro h0
  apply hd
  rw [← mul_squarefreeCore_eq d, h0, mul_zero]

lemma squarefree_natAbs_squarefreeCore {d : ℤ} (hd : d ≠ 0) :
    Squarefree (squarefreeCore d).natAbs := by
  intro k hk
  have hk_pos : 1 ≤ k := by
    refine Nat.pos_of_ne_zero fun hk0 => ?_
    rw [hk0, zero_mul, zero_dvd_iff, Int.natAbs_eq_zero] at hk
    exact squarefreeCore_ne_zero hd hk
  have hsq_dvd : ((k * squarePart d : ℕ) : ℤ) ^ 2 ∣ d := by
    have hk_int : ((k : ℤ) ^ 2) ∣ squarefreeCore d := by
      rw [← Int.natAbs_dvd_natAbs]
      simpa [sq, Int.natAbs_mul] using hk
    rcases hk_int with ⟨q, hq⟩
    refine ⟨q, ?_⟩
    calc d = ((squarePart d : ℤ) ^ 2) * squarefreeCore d := (mul_squarefreeCore_eq d).symm
      _ = ((squarePart d : ℤ) ^ 2) * (((k : ℤ) ^ 2) * q) := by rw [hq]
      _ = (((k * squarePart d : ℕ) : ℤ) ^ 2) * q := by push_cast; ring
  have hle : k * squarePart d ≤ squarePart d :=
    le_squarePart_of_sq_dvd hd (Nat.mul_pos hk_pos (squarePart_pos d)) hsq_dvd
  have hsp_pos : 0 < squarePart d := squarePart_pos d
  have hk1 : k = 1 := by nlinarith
  simp [hk1]

/-- Unique decomposition `M = v₂ · y₂'²` of any positive natural `M ≥ 1` into its squarefree core
`v₂ = (squarefreeCore M).natAbs` and square part `y₂' = squarePart M`. -/
lemma nat_eq_squarefree_mul_sq {M : ℕ} (hM : 1 ≤ M) :
    (squarefreeCore (M : ℤ)).natAbs * (squarePart (M : ℤ)) ^ 2 = M ∧
      Squarefree (squarefreeCore (M : ℤ)).natAbs ∧
      1 ≤ (squarefreeCore (M : ℤ)).natAbs := by
  have hM_ne : (M : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hmul := mul_squarefreeCore_eq (M : ℤ)
  have habs := congrArg Int.natAbs hmul
  simp only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] at habs
  refine ⟨by linarith, squarefree_natAbs_squarefreeCore hM_ne, ?_⟩
  exact Int.natAbs_pos.mpr (squarefreeCore_ne_zero hM_ne)

/-- Uniqueness of `M = v * s²` with `Squarefree v` and `1 ≤ s`: forces `s = squarePart M` and
`v = (squarefreeCore M).natAbs`. -/
lemma eq_squarePart_of_squarefree_mul_sq {v s : ℕ} (hv : Squarefree v) (hv1 : 1 ≤ v)
    (hs1 : 1 ≤ s) :
    squarePart ((v * s ^ 2 : ℕ) : ℤ) = s ∧
      (squarefreeCore ((v * s ^ 2 : ℕ) : ℤ)).natAbs = v := by
  set M : ℕ := v * s ^ 2
  have hM_pos : 1 ≤ M := Nat.mul_pos hv1 (pow_pos hs1 2)
  have hM_ne : (M : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rcases nat_eq_squarefree_mul_sq hM_pos with ⟨hM_eq, h_sf, _⟩
  set S : ℕ := squarePart (M : ℤ)
  set V : ℕ := (squarefreeCore (M : ℤ)).natAbs
  have hs_le_S : s ≤ S := by
    refine le_squarePart_of_sq_dvd hM_ne hs1 ⟨(v : ℤ), ?_⟩
    push_cast [M]
    ring
  -- Let `g = gcd(s, S)`, `s = g * a`, `S = g * b` with `Coprime a b`; then `V * b² = v * a²`,
  -- so `b² ∣ v * a² → b² ∣ v → b = 1`, and `a² ∣ V * b² → a² ∣ V → a = 1`.
  set g : ℕ := Nat.gcd s S
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left S hs1
  set a : ℕ := s / g
  set b : ℕ := S / g
  have hs_ga : g * a = s := Nat.mul_div_cancel' (Nat.gcd_dvd_left s S)
  have hS_gb : g * b = S := Nat.mul_div_cancel' (Nat.gcd_dvd_right s S)
  have hcop : Nat.Coprime a b := Nat.coprime_div_gcd_div_gcd hg_pos
  have heq_ab : V * b ^ 2 = v * a ^ 2 := by
    have h1 : (V * b ^ 2) * g ^ 2 = (v * a ^ 2) * g ^ 2 := by
      calc (V * b ^ 2) * g ^ 2 = V * (g * b) ^ 2 := by ring
        _ = V * S ^ 2 := by rw [hS_gb]
        _ = M := hM_eq
        _ = v * s ^ 2 := rfl
        _ = v * (g * a) ^ 2 := by rw [hs_ga]
        _ = (v * a ^ 2) * g ^ 2 := by ring
    exact Nat.eq_of_mul_eq_mul_right (pow_pos hg_pos 2) h1
  have hb_dvd_v : b * b ∣ v := by
    have hd1 : b ^ 2 ∣ v * a ^ 2 := ⟨V, by linarith⟩
    have hd2 : b ^ 2 ∣ v := (hcop.symm.pow 2 2).dvd_of_dvd_mul_right hd1
    simpa [sq] using hd2
  have ha_dvd_V : a * a ∣ V := by
    have hd1 : a ^ 2 ∣ V * b ^ 2 := ⟨v, by linarith⟩
    have hd2 : a ^ 2 ∣ V := (hcop.pow 2 2).dvd_of_dvd_mul_right hd1
    simpa [sq] using hd2
  have hb1 : b = 1 := Nat.isUnit_iff.mp (hv b hb_dvd_v)
  have ha1 : a = 1 := Nat.isUnit_iff.mp (h_sf a ha_dvd_V)
  have hS_eq : S = s := by
    calc S = g * b := hS_gb.symm
      _ = g * a := by rw [hb1, ha1]
      _ = s := hs_ga
  have hV_eq : V = v := by
    have hs2_pos : 0 < s ^ 2 := pow_pos hs1 2
    apply Nat.eq_of_mul_eq_mul_right hs2_pos
    calc V * s ^ 2 = V * S ^ 2 := by rw [hS_eq]
      _ = M := hM_eq
      _ = v * s ^ 2 := rfl
  exact ⟨hS_eq, hV_eq⟩

/-- Key squarefree divisibility lemma: if `Squarefree v` and `w² ∣ v * y²`, then `w ∣ y`. -/
lemma dvd_of_sq_dvd_squarefree_mul_sq {v w y : ℕ} (hv : Squarefree v)
    (hdvd : w ^ 2 ∣ v * y ^ 2) : w ∣ y := by
  rcases Nat.eq_zero_or_pos w with rfl | hw_pos
  · simp only [zero_pow two_ne_zero, zero_dvd_iff, mul_eq_zero, sq_eq_zero_iff] at hdvd
    rcases hdvd with rfl | rfl
    · exact absurd (by simp : (0 : ℕ) * 0 ∣ 0) (fun h => by
        have := Nat.isUnit_iff.mp (hv 0 h); omega)
    · exact dvd_zero 0
  set g : ℕ := Nat.gcd w y
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left y hw_pos
  set q : ℕ := w / g
  set r : ℕ := y / g
  have hw_gq : g * q = w := Nat.mul_div_cancel' (Nat.gcd_dvd_left w y)
  have hy_gr : g * r = y := Nat.mul_div_cancel' (Nat.gcd_dvd_right w y)
  have hcop : Nat.Coprime q r := Nat.coprime_div_gcd_div_gcd hg_pos
  rcases hdvd with ⟨k, hk⟩
  have hq_dvd : q ^ 2 ∣ v * r ^ 2 := by
    refine ⟨k, ?_⟩
    apply Nat.eq_of_mul_eq_mul_left (pow_pos hg_pos 2)
    calc g ^ 2 * (v * r ^ 2) = v * (g * r) ^ 2 := by ring
      _ = v * y ^ 2 := by rw [hy_gr]
      _ = w ^ 2 * k := hk
      _ = (g * q) ^ 2 * k := by rw [hw_gq]
      _ = g ^ 2 * (q ^ 2 * k) := by ring
  have hq2_v : q * q ∣ v := by
    have := (hcop.pow 2 2).dvd_of_dvd_mul_right hq_dvd
    simpa [sq] using this
  have hq1 : q = 1 := Nat.isUnit_iff.mp (hv q hq2_v)
  have hw_eq_g : w = g := by rw [← hw_gq, hq1, mul_one]
  rw [hw_eq_g]
  exact Nat.gcd_dvd_right w y

/-- Corollary: if `Squarefree v` and `v * s² ∣ x²`, then `v * s ∣ x`. -/
lemma mul_dvd_of_squarefree_mul_sq_dvd_sq {v s x : ℕ} (hv : Squarefree v)
    (hdvd : v * s ^ 2 ∣ x ^ 2) : v * s ∣ x := by
  have h2 : (v * s) ^ 2 ∣ v * x ^ 2 := by
    rcases hdvd with ⟨k, hk⟩
    refine ⟨k, ?_⟩
    calc v * x ^ 2 = v * ((v * s ^ 2) * k) := by rw [hk]
      _ = (v * s) ^ 2 * k := by ring
  exact dvd_of_sq_dvd_squarefree_mul_sq hv h2

/-! ### Canonical Primitive Integer Representatives `primPoints d B` of `U_d(ℚ)` -/

/-- `5`-tuple integer representation `(x₀, x₁, x₂, x₃, x₄) ∈ ℤ⁵`. -/
abbrev Int5 : Type :=
  ℤ × ℤ × ℤ × ℤ × ℤ

/-- Access coordinate `i : Fin 5` of `z : Int5`. -/
def int5Coord (z : Int5) : Fin 5 → ℤ
  | 0 => z.1
  | 1 => z.2.1
  | 2 => z.2.2.1
  | 3 => z.2.2.2.1
  | 4 => z.2.2.2.2

/-- Greatest common divisor of all five integer coordinates of `z : Int5`. -/
def int5Gcd (z : Int5) : ℕ :=
  Finset.univ.gcd fun i : Fin 5 => (int5Coord z i).natAbs

/-- Maximum absolute value `max_{0 ≤ i ≤ 4} |z_i|` of `z : Int5`. -/
def int5Max (z : Int5) : ℕ :=
  Finset.univ.sup fun i : Fin 5 => (int5Coord z i).natAbs

/-- Canonical primitive representative of a point in `U_d(ℚ)`:
`x₁ > 0`, `gcd(|x₀|, x₁, |x₂|, |x₃|, |x₄|) = 1`, `x₀ x₁ = x₂²`, and `x₁ x₄ = x₃² - d x₀²`. -/
def IsPrimSurfaceTuple (d : ℤ) (z : Int5) : Prop :=
  0 < z.2.1 ∧
  int5Gcd z = 1 ∧
  z.1 * z.2.1 = z.2.2.1 ^ 2 ∧
  z.2.1 * z.2.2.2.2 = z.2.2.2.1 ^ 2 - d * z.1 ^ 2

lemma int5Coord_ne_zero_of_x1_pos {z : Int5} (hx1 : 0 < z.2.1) :
    (fun i : Fin 5 => (int5Coord z i : ℚ)) ≠ 0 := by
  intro h0
  have h1 := congrFun h0 1
  simp only [int5Coord, Pi.zero_apply, Int.cast_eq_zero] at h1
  omega

/-- Embed a canonical integer `5`-tuple with `x₁ > 0` into `P4`. -/
def int5ToP4 (z : Int5) (hx1 : 0 < z.2.1) : P4 :=
  Quotient.mk p4Setoid ⟨fun i => (int5Coord z i : ℚ), int5Coord_ne_zero_of_x1_pos hx1⟩

/-- Total map `Int5 → P4` sending tuples with `x₁ > 0` via `int5ToP4` (and a dummy basepoint
otherwise, used with `Finset.image` on sets where `0 < z.2.1`). -/
def int5ToP4Map (z : Int5) : P4 :=
  if h : 0 < z.2.1 then int5ToP4 z h
  else int5ToP4 (0, 1, 0, 0, 0) (by decide)

/-- Finite search box `[-N, N]⁵` of `Int5` for `N = ⌊max 0 B⌋₊`. -/
def int5Box (B : ℝ) : Finset Int5 :=
  let N : ℤ := Nat.floor (max 0 B)
  let I : Finset ℤ := Finset.Icc (-N) N
  I ×ˢ (I ×ˢ (I ×ˢ (I ×ˢ I)))

/-- Finite set of canonical primitive integer representatives of `rationalPointsBoundedHeight d B`. -/
def primPoints (d : ℤ) (B : ℝ) : Finset Int5 :=
  if B < 0 then ∅
  else (int5Box B).filter fun z => IsPrimSurfaceTuple d z ∧ (int5Max z : ℝ) ≤ B

lemma int5ToP4_injective {d : ℤ} {z w : Int5} (hz : IsPrimSurfaceTuple d z)
    (hw : IsPrimSurfaceTuple d w) (heq : int5ToP4 z hz.1 = int5ToP4 w hw.1) :
    z = w := by
  rcases Quotient.exact heq with ⟨c, hc⟩
  set q : ℚ := (c : ℚ)
  have hq_pos : 0 < q := by
    have h1 := hc 1
    simp only [int5Coord] at h1
    have hz1 : (0 : ℚ) < (z.2.1 : ℚ) := Int.cast_pos.mpr hz.1
    have hw1 : (0 : ℚ) < (w.2.1 : ℚ) := Int.cast_pos.mpr hw.1
    nlinarith
  have hnum_pos : 0 < q.num := Rat.num_pos.mpr hq_pos
  have hden_pos : 0 < q.den := q.den_pos
  have hmul : ∀ i : Fin 5, (q.den : ℤ) * int5Coord w i = q.num * int5Coord z i := by
    intro i
    have hi := hc i
    change (int5Coord w i : ℚ) = q * (int5Coord z i : ℚ) at hi
    rw [← Rat.num_div_den q] at hi
    have hden_ne : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
    have h2 : (q.den : ℚ) * (int5Coord w i : ℚ) = (q.num : ℚ) * (int5Coord z i : ℚ) := by
      field_simp [hden_ne] at hi
      linarith
    exact_mod_cast h2
  have hgcd_eq : q.den * int5Gcd w = q.num.natAbs * int5Gcd z := by
    unfold int5Gcd
    have h_abs : ∀ i : Fin 5,
        q.den * (int5Coord w i).natAbs = q.num.natAbs * (int5Coord z i).natAbs := by
      intro i
      have := congrArg Int.natAbs (hmul i)
      simpa [Int.natAbs_mul, Int.natAbs_natCast] using this
    calc q.den * (Finset.univ.gcd fun i => (int5Coord w i).natAbs)
        = Finset.univ.gcd (fun i => q.den * (int5Coord w i).natAbs) := by
            induction (Finset.univ : Finset (Fin 5)) using Finset.induction_on with
            | empty => simp
            | @insert j s _ ih =>
              simp only [Finset.gcd_insert, ← ih]
              exact (Nat.gcd_mul_left q.den _ _).symm
      _ = Finset.univ.gcd (fun i => q.num.natAbs * (int5Coord z i).natAbs) := by
            simp only [h_abs]
      _ = q.num.natAbs * (Finset.univ.gcd fun i => (int5Coord z i).natAbs) := by
            induction (Finset.univ : Finset (Fin 5)) using Finset.induction_on with
            | empty => simp
            | @insert j s _ ih =>
              simp only [Finset.gcd_insert, ih]
              exact Nat.gcd_mul_left q.num.natAbs _ _
  rw [hz.2.1, hw.2.1, mul_one, mul_one] at hgcd_eq
  have hden1 : q.den = 1 := by
    have hcop := q.reduced.gcd_eq_one
    rwa [← hgcd_eq, Nat.gcd_self] at hcop
  have hnum1 : q.num = 1 := by
    have : q.num.natAbs = 1 := by omega
    omega
  have hcoord : ∀ i : Fin 5, int5Coord w i = int5Coord z i := by
    intro i
    have hi := hmul i
    rw [hden1, hnum1] at hi
    simpa using hi
  rcases z with ⟨z0, z1, z2, z3, z4⟩
  rcases w with ⟨w0, w1, w2, w3, w4⟩
  have e0 := hcoord 0; have e1 := hcoord 1; have e2 := hcoord 2
  have e3 := hcoord 3; have e4 := hcoord 4
  simp only [int5Coord] at e0 e1 e2 e3 e4
  subst e0 e1 e2 e3 e4
  rfl

lemma anticanonicalHeight_int5ToP4 {d : ℤ} {z : Int5} (hz : IsPrimSurfaceTuple d z) :
    anticanonicalHeight (int5ToP4 z hz.1) = (int5Max z : ℝ) := by
  unfold anticanonicalHeight heightNat int5ToP4
  change (projHeight5 (fun i => (int5Coord z i : ℚ)) : ℝ) = (int5Max z : ℝ)
  rw [projHeight5_intCast]
  have hdiv : int5Max z / int5Gcd z = int5Max z := by
    rw [hz.2.1, Nat.div_one]
  exact_mod_cast hdiv

lemma int5ToP4_onSurface_offLines {d : ℤ} {z : Int5} (hz : IsPrimSurfaceTuple d z) :
    OnSurface d (int5ToP4 z hz.1) ∧ OffLines d (int5ToP4 z hz.1) := by
  change OnSurfaceCoord d ⟨fun i => (int5Coord z i : ℚ), int5Coord_ne_zero_of_x1_pos hz.1⟩ ∧
    OffLinesCoord d ⟨fun i => (int5Coord z i : ℚ), int5Coord_ne_zero_of_x1_pos hz.1⟩
  rw [onSurfaceCoord_and_offLinesCoord_iff]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · unfold Q1
    simp only [int5Coord]
    exact_mod_cast sub_eq_zero.mpr hz.2.2.1
  · unfold Q2
    simp only [int5Coord]
    exact_mod_cast sub_eq_zero.mpr hz.2.2.2
  · simp only [int5Coord]
    exact Int.cast_ne_zero.mpr hz.1.ne'

lemma exists_primSurfaceTuple_of_onSurface_offLines {d : ℤ} {P : P4}
    (hS : OnSurface d P) (hU : OffLines d P) :
    ∃ z : Int5, ∃ hz : IsPrimSurfaceTuple d z, int5ToP4 z hz.1 = P := by
  refine Quotient.inductionOn P (fun x => ?_) hS hU
  intro hSx hUx
  have hx1_ne : x.1 1 ≠ 0 := ((onSurfaceCoord_and_offLinesCoord_iff d x).mp ⟨hSx, hUx⟩).2
  set D : ℕ := projClearDen5 x.1
  have hD_pos : 0 < D := by
    refine Nat.pos_of_ne_zero fun h0 => ?_
    change Finset.univ.lcm (fun i : Fin 5 => (x.1 i).den) = 0 at h0
    rw [Finset.lcm_eq_zero_iff] at h0
    rcases h0 with ⟨i, _, hi⟩
    exact (x.1 i).den_nz hi
  set raw : Fin 5 → ℤ := fun i => (x.1 i).num * ((D / (x.1 i).den : ℕ) : ℤ)
  have hraw_eq : ∀ i : Fin 5, (raw i : ℚ) = (D : ℚ) * x.1 i := by
    intro i
    dsimp [raw]
    set q : ℕ := D / (x.1 i).den
    have hdvd : (x.1 i).den ∣ D := Finset.dvd_lcm (Finset.mem_univ i)
    have hmul : (D : ℚ) = ((x.1 i).den : ℚ) * (q : ℚ) := by
      exact_mod_cast (Nat.mul_div_cancel' hdvd).symm
    have hden_ne : ((x.1 i).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (x.1 i).den_nz
    calc (((x.1 i).num * (q : ℤ) : ℤ) : ℚ)
        = ((x.1 i).num : ℚ) * (q : ℚ) := by push_cast; ring
      _ = ((x.1 i).den : ℚ) * (q : ℚ) * (((x.1 i).num : ℚ) / ((x.1 i).den : ℚ)) := by
            field_simp [hden_ne]
      _ = (D : ℚ) * x.1 i := by rw [← hmul, Rat.num_div_den (x.1 i)]
  have hraw1_ne : raw 1 ≠ 0 := by
    intro h0
    have hq := hraw_eq 1
    rw [h0, Int.cast_zero] at hq
    have hD_ne : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD_pos.ne'
    exact hx1_ne ((mul_eq_zero.mp hq.symm).resolve_left hD_ne)
  set g : ℕ := Finset.univ.gcd fun i : Fin 5 => (raw i).natAbs
  have hg_pos : 0 < g := by
    refine Nat.pos_of_ne_zero fun hg0 => ?_
    have hd1 : g ∣ (raw 1).natAbs := Finset.gcd_dvd (Finset.mem_univ 1)
    rw [hg0, zero_dvd_iff, Int.natAbs_eq_zero] at hd1
    exact hraw1_ne hd1
  set sgn : ℤ := if 0 < raw 1 then 1 else -1
  have hsgn_sq : sgn ^ 2 = 1 := by
    dsimp [sgn]; split_ifs <;> norm_num
  have hsgn_abs : sgn.natAbs = 1 := by
    dsimp [sgn]; split_ifs <;> rfl
  set coord : Fin 5 → ℤ := fun i => sgn * (raw i / (g : ℤ))
  have hcoord_mul : ∀ i : Fin 5, (g : ℤ) * coord i = sgn * raw i := by
    intro i
    dsimp [coord]
    have hdvd : (g : ℤ) ∣ raw i :=
      Int.ofNat_dvd_left.mpr (Finset.gcd_dvd (Finset.mem_univ i))
    rw [← mul_assoc, mul_comm (g : ℤ) sgn, mul_assoc, Int.mul_ediv_cancel' hdvd]
  set z : Int5 := (coord 0, coord 1, coord 2, coord 3, coord 4)
  have hz_coord : int5Coord z = coord := by
    funext i; fin_cases i <;> rfl
  have hz1_pos : 0 < z.2.1 := by
    change 0 < coord 1
    have hm := hcoord_mul 1
    have hsr_pos : 0 < sgn * raw 1 := by
      dsimp [sgn]
      split_ifs with hpos
      · linarith
      · have hlt : raw 1 < 0 := lt_of_le_of_ne (le_of_not_gt hpos) hraw1_ne
        linarith
    have hg_int_pos : (0 : ℤ) < (g : ℤ) := Nat.cast_pos.mpr hg_pos
    nlinarith
  have hz_gcd : int5Gcd z = 1 := by
    unfold int5Gcd
    rw [hz_coord]
    have habs : ∀ i : Fin 5, g * (coord i).natAbs = (raw i).natAbs := by
      intro i
      have := congrArg Int.natAbs (hcoord_mul i)
      simpa [Int.natAbs_mul, Int.natAbs_natCast, hsgn_abs] using this
    have hmul_g : g * (Finset.univ.gcd fun i : Fin 5 => (coord i).natAbs) = g := by
      calc g * (Finset.univ.gcd fun i : Fin 5 => (coord i).natAbs)
          = Finset.univ.gcd (fun i : Fin 5 => g * (coord i).natAbs) := by
              induction (Finset.univ : Finset (Fin 5)) using Finset.induction_on with
              | empty => simp
              | @insert j s _ ih =>
                simp only [Finset.gcd_insert, ← ih]
                exact (Nat.gcd_mul_left g _ _).symm
        _ = Finset.univ.gcd (fun i : Fin 5 => (raw i).natAbs) := by simp only [habs]
        _ = g := rfl
    nlinarith
  have hscale_q : ∀ i : Fin 5, (coord i : ℚ) = ((sgn : ℚ) * (D : ℚ) / (g : ℚ)) * x.1 i := by
    intro i
    have hm : ((g : ℚ) * (coord i : ℚ)) = (sgn : ℚ) * (raw i : ℚ) := by
      exact_mod_cast hcoord_mul i
    rw [hraw_eq i] at hm
    have hg_ne : (g : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hg_pos.ne'
    field_simp [hg_ne]
    linarith
  set c_val : ℚ := (sgn : ℚ) * (D : ℚ) / (g : ℚ)
  have hc_ne : c_val ≠ 0 := by
    dsimp [c_val]
    have hsgn_ne : (sgn : ℚ) ≠ 0 := by dsimp [sgn]; split_ifs <;> norm_num
    exact div_ne_zero (mul_ne_zero hsgn_ne (Nat.cast_ne_zero.mpr hD_pos.ne'))
      (Nat.cast_ne_zero.mpr hg_pos.ne')
  have hQ1_z : z.1 * z.2.1 = z.2.2.1 ^ 2 := by
    have hq : ((z.1 * z.2.1 - z.2.2.1 ^ 2 : ℤ) : ℚ) = 0 := by
      change ((coord 0 * coord 1 - (coord 2) ^ 2 : ℤ) : ℚ) = 0
      push_cast
      rw [hscale_q 0, hscale_q 1, hscale_q 2]
      have h1 := hSx.1
      unfold Q1 at h1
      calc (c_val * x.1 0) * (c_val * x.1 1) - (c_val * x.1 2) ^ 2
          = c_val ^ 2 * (x.1 0 * x.1 1 - (x.1 2) ^ 2) := by ring
        _ = c_val ^ 2 * 0 := by rw [h1]
        _ = 0 := mul_zero _
    linarith [Int.cast_eq_zero.mp hq]
  have hQ2_z : z.2.1 * z.2.2.2.2 = z.2.2.2.1 ^ 2 - d * z.1 ^ 2 := by
    have hq : ((z.2.1 * z.2.2.2.2 - (z.2.2.2.1 ^ 2 - d * z.1 ^ 2) : ℤ) : ℚ) = 0 := by
      change ((coord 1 * coord 4 - ((coord 3) ^ 2 - d * (coord 0) ^ 2) : ℤ) : ℚ) = 0
      push_cast
      rw [hscale_q 0, hscale_q 1, hscale_q 3, hscale_q 4]
      have h2 := hSx.2
      unfold Q2 at h2
      calc (c_val * x.1 1) * (c_val * x.1 4) - ((c_val * x.1 3) ^ 2 - (d : ℚ) * (c_val * x.1 0) ^ 2)
          = c_val ^ 2 * (x.1 1 * x.1 4 - ((x.1 3) ^ 2 - (d : ℚ) * (x.1 0) ^ 2)) := by ring
        _ = c_val ^ 2 * 0 := by rw [h2]
        _ = 0 := mul_zero _
    linarith [Int.cast_eq_zero.mp hq]
  have hz_prim : IsPrimSurfaceTuple d z := ⟨hz1_pos, hz_gcd, hQ1_z, hQ2_z⟩
  refine ⟨z, hz_prim, ?_⟩
  apply Quotient.sound
  refine ⟨(Units.mk0 c_val hc_ne)⁻¹, fun i => ?_⟩
  change x.1 i = ((Units.mk0 c_val hc_ne : ℚ))⁻¹ * (int5Coord z i : ℚ)
  rw [hz_coord, hscale_q i, Units.val_mk0, inv_mul_cancel_left₀ hc_ne]

lemma mem_primPoints {d : ℤ} {B : ℝ} {z : Int5} :
    z ∈ primPoints d B ↔ (0 ≤ B ∧ IsPrimSurfaceTuple d z ∧ (int5Max z : ℝ) ≤ B) := by
  unfold primPoints
  split_ifs with hB
  · constructor
    · intro h; exact False.elim (Finset.notMem_empty z h)
    · rintro ⟨h0, _⟩; linarith
  · have hB0 : 0 ≤ B := not_lt.mp hB
    rw [Finset.mem_filter]
    constructor
    · rintro ⟨_, hp, hmax⟩; exact ⟨hB0, hp, hmax⟩
    · rintro ⟨_, hp, hmax⟩
      refine ⟨?_, hp, hmax⟩
      have hmax_le_floor : int5Max z ≤ Nat.floor (max 0 B) := by
        rw [max_eq_right hB0]
        exact Nat.le_floor hmax
      have h_coord_le : ∀ i : Fin 5,
          int5Coord z i ∈ Finset.Icc (-(Nat.floor (max 0 B) : ℤ)) (Nat.floor (max 0 B) : ℤ) := by
        intro i
        have hi : (int5Coord z i).natAbs ≤ int5Max z :=
          Finset.le_sup (f := fun j : Fin 5 => (int5Coord z j).natAbs) (Finset.mem_univ i)
        have hi2 : (int5Coord z i).natAbs ≤ Nat.floor (max 0 B) := le_trans hi hmax_le_floor
        rw [Finset.mem_Icc]
        exact abs_le.mp (by rw [← Int.natCast_natAbs]; exact_mod_cast hi2)
      have h0 := h_coord_le 0; have h1 := h_coord_le 1; have h2 := h_coord_le 2
      have h3 := h_coord_le 3; have h4 := h_coord_le 4
      simp only [int5Coord] at h0 h1 h2 h3 h4
      unfold int5Box
      simp only [Finset.mem_product]
      exact ⟨h0, h1, h2, h3, h4⟩

/-- `rationalPointsBoundedHeight d B` is the exact `Finset.image` of `primPoints d B` under
`int5ToP4Map`. -/
theorem rationalPointsBoundedHeight_eq_image (d : ℤ) (B : ℝ) :
    rationalPointsBoundedHeight d B =
      ((primPoints d B).image int5ToP4Map : Set P4) := by
  ext P
  simp only [rationalPointsBoundedHeight, Set.mem_ofPred_eq, Finset.coe_image, Set.mem_image,
    Finset.mem_coe, mem_primPoints]
  constructor
  · rintro ⟨hS, hU, hH⟩
    rcases exists_primSurfaceTuple_of_onSurface_offLines hS hU with ⟨z, hz, rfl⟩
    rw [anticanonicalHeight_int5ToP4 hz] at hH
    have hB0 : 0 ≤ B := le_trans (Nat.cast_nonneg _) hH
    refine ⟨z, ⟨hB0, hz, hH⟩, ?_⟩
    simp [int5ToP4Map, hz.1]
  · rintro ⟨z, ⟨_, hz, hmax⟩, rfl⟩
    have hmap : int5ToP4Map z = int5ToP4 z hz.1 := by simp [int5ToP4Map, hz.1]
    rw [hmap]
    rcases int5ToP4_onSurface_offLines hz with ⟨hS, hU⟩
    rw [anticanonicalHeight_int5ToP4 hz]
    exact ⟨hS, hU, hmax⟩

/-- Exact cardinality equality `(rationalPointsBoundedHeight d B).ncard = #(primPoints d B)`. -/
theorem ncard_rationalPointsBoundedHeight_eq (d : ℤ) (B : ℝ) :
    (rationalPointsBoundedHeight d B).ncard = (primPoints d B).card := by
  rw [rationalPointsBoundedHeight_eq_image, Set.ncard_coe_finset]
  apply Finset.card_image_of_injOn
  intro z hz w hw heq
  have hz' := (mem_primPoints.mp hz).2.1
  have hw' := (mem_primPoints.mp hw).2.1
  have hmz : int5ToP4Map z = int5ToP4 z hz'.1 := by simp [int5ToP4Map, hz'.1]
  have hmw : int5ToP4Map w = int5ToP4 w hw'.1 := by simp [int5ToP4Map, hw'.1]
  rw [hmz, hmw] at heq
  exact int5ToP4_injective hz' hw' heq

/-! ### Plane-Conic Slice `C₀ = {x₀ = x₂ = 0}` (`O(B)` Bound) vs. Open Interior `x₀ > 0` -/

/-- Points of `primPoints d B` lying on the plane conic `C₀ = {x₀ = 0, x₂ = 0, x₁ x₄ = x₃²}`. -/
def conicPoints (d : ℤ) (B : ℝ) : Finset Int5 :=
  (primPoints d B).filter fun z => z.1 = 0

/-- Points of `primPoints d B` in the open dense interior `x₀ > 0` (since `x₀ x₁ = x₂²` and `x₁ > 0`
force `x₀ ≥ 0`). -/
def interiorPoints (d : ℤ) (B : ℝ) : Finset Int5 :=
  (primPoints d B).filter fun z => 0 < z.1

lemma x0_nonneg_of_isPrimSurfaceTuple {d : ℤ} {z : Int5} (hz : IsPrimSurfaceTuple d z) : 0 ≤ z.1 := by
  have hsq : 0 ≤ z.1 * z.2.1 := by rw [hz.2.2.1]; exact sq_nonneg _
  have hx1 : 0 < z.2.1 := hz.1
  nlinarith

theorem card_primPoints_eq_add (d : ℤ) (B : ℝ) :
    (primPoints d B).card = (conicPoints d B).card + (interiorPoints d B).card := by
  unfold conicPoints interiorPoints
  have hpart : (primPoints d B).filter (fun z => z.1 = 0) ∪
      (primPoints d B).filter (fun z => 0 < z.1) = primPoints d B := by
    ext z
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h
      have hx0 := x0_nonneg_of_isPrimSurfaceTuple (mem_primPoints.mp h).2.1
      rcases eq_or_lt_of_le hx0 with h0 | hpos
      · exact Or.inl ⟨h, h0.symm⟩
      · exact Or.inr ⟨h, hpos⟩
  have hdisj : Disjoint ((primPoints d B).filter fun z => z.1 = 0)
      ((primPoints d B).filter fun z => 0 < z.1) := by
    rw [Finset.disjoint_filter]
    intro _ _ h0 hpos; omega
  rw [← Finset.card_union_of_disjoint hdisj, hpart]

/-- Every point on the plane conic `C₀` (`x₀ = 0`) has the form `(0, a², 0, ±a b, b²)` with
`1 ≤ a ≤ √B` and `0 ≤ b ≤ √B`, so `#(conicPoints d B) ≤ 4 B + 2` for all `B ≥ 0`. -/
theorem card_conicPoints_le (d : ℤ) {B : ℝ} (hB : 0 ≤ B) :
    ((conicPoints d B).card : ℝ) ≤ 4 * B + 2 := by
  set S : ℕ := Nat.sqrt (Nat.floor B)
  -- Map `(a, b, sgn) ∈ Icc 1 S × Icc 0 S × {-1, 1}` onto `conicPoints d B`
  let paramBox : Finset (ℕ × ℕ × ℤ) :=
    Finset.Icc 1 S ×ˢ (Finset.Icc 0 S ×ˢ ({(-1 : ℤ), (1 : ℤ)} : Finset ℤ))
  let phi : ℕ × ℕ × ℤ → Int5 := fun p =>
    (0, (p.1 : ℤ) ^ 2, 0, p.2.2 * (p.1 : ℤ) * (p.2.1 : ℤ), (p.2.1 : ℤ) ^ 2)
  have hsub : conicPoints d B ⊆ paramBox.image phi := by
    intro z hz
    rcases Finset.mem_filter.mp hz with ⟨hprim_mem, hx0⟩
    rcases mem_primPoints.mp hprim_mem with ⟨_, hz_prim, hmax⟩
    rcases z with ⟨x0, x1, x2, x3, x4⟩
    dsimp at hx0
    subst hx0
    have hx2 : x2 = 0 := by
      have h1 := hz_prim.2.2.1
      dsimp at h1
      nlinarith
    subst hx2
    have hconic : x1 * x4 = x3 ^ 2 := by
      have h2 := hz_prim.2.2.2
      dsimp at h2
      linarith
    have hx1_pos : 0 < x1 := hz_prim.1
    have hx4_nonneg : 0 ≤ x4 := by
      have hsq : 0 ≤ x1 * x4 := by rw [hconic]; exact sq_nonneg _
      nlinarith
    set n1 : ℕ := x1.natAbs
    set n3 : ℕ := x3.natAbs
    set n4 : ℕ := x4.natAbs
    have hn1_pos : 0 < n1 := Int.natAbs_pos.mpr hx1_pos.ne'
    have hconic_nat : n1 * n4 = n3 ^ 2 := by
      have := congrArg Int.natAbs hconic
      simpa [n1, n3, n4, Int.natAbs_mul, Int.natAbs_pow] using this
    set a : ℕ := Nat.gcd n1 n3
    have ha_pos : 0 < a := Nat.gcd_pos_of_pos_left n3 hn1_pos
    set k : ℕ := n1 / a
    set b : ℕ := n3 / a
    have hn1_ak : a * k = n1 := Nat.mul_div_cancel' (Nat.gcd_dvd_left n1 n3)
    have hn3_ab : a * b = n3 := Nat.mul_div_cancel' (Nat.gcd_dvd_right n1 n3)
    have hcop_kb : Nat.Coprime k b := Nat.coprime_div_gcd_div_gcd ha_pos
    have hk_eq : k * n4 = a * b ^ 2 := by
      apply Nat.eq_of_mul_eq_mul_left ha_pos
      calc a * (k * n4) = (a * k) * n4 := by ring
        _ = n1 * n4 := by rw [hn1_ak]
        _ = n3 ^ 2 := hconic_nat
        _ = (a * b) ^ 2 := by rw [hn3_ab]
        _ = a * (a * b ^ 2) := by ring
    have hk_dvd_a : k ∣ a :=
      (hcop_kb.pow_right 2).dvd_of_dvd_mul_right ⟨n4, hk_eq.symm⟩
    rcases hk_dvd_a with ⟨m, hm_eq⟩
    have hk_pos : 0 < k := by
      refine Nat.pos_of_ne_zero fun hk0 => ?_
      rw [hk0, mul_zero] at hn1_ak; omega
    have hn4_mb2 : n4 = m * b ^ 2 := by
      apply Nat.eq_of_mul_eq_mul_left hk_pos
      rw [hk_eq, hm_eq]; ring
    have hn1_mk2 : n1 = m * k ^ 2 := by
      rw [← hn1_ak, hm_eq]; ring
    have hn3_mkb : n3 = m * (k * b) := by
      rw [← hn3_ab, hm_eq]; ring
    have hm_dvd_gcd : m ∣ int5Gcd (0, x1, 0, x3, x4) := by
      unfold int5Gcd
      refine Finset.dvd_gcd fun i _ => ?_
      fin_cases i
      · simp [int5Coord]
      · change m ∣ n1; exact ⟨k ^ 2, hn1_mk2⟩
      · simp [int5Coord]
      · change m ∣ n3; exact ⟨k * b, hn3_mkb⟩
      · change m ∣ n4; exact ⟨b ^ 2, hn4_mb2⟩
    rw [hz_prim.2.1] at hm_dvd_gcd
    have hm1 : m = 1 := Nat.eq_one_of_dvd_one hm_dvd_gcd
    have ha_eq_k : a = k := by rw [hm_eq, hm1, mul_one]
    have hx1_eq : x1 = (a : ℤ) ^ 2 := by
      have hn1_a2 : n1 = a ^ 2 := by rw [hn1_mk2, hm1, one_mul, ha_eq_k]
      have hx1_n1 : x1 = (n1 : ℤ) := (Int.natAbs_of_nonneg hx1_pos.le).symm
      rw [hx1_n1, hn1_a2]; push_cast; rfl
    have hx4_eq : x4 = (b : ℤ) ^ 2 := by
      have hn4_b2 : n4 = b ^ 2 := by rw [hn4_mb2, hm1, one_mul]
      have hx4_n4 : x4 = (n4 : ℤ) := (Int.natAbs_of_nonneg hx4_nonneg).symm
      rw [hx4_n4, hn4_b2]; push_cast; rfl
    have hn3_ab' : n3 = a * b := by rw [hn3_mkb, hm1, one_mul, ha_eq_k]
    set sgn : ℤ := if 0 ≤ x3 then 1 else -1
    have hx3_eq : x3 = sgn * (a : ℤ) * (b : ℤ) := by
      dsimp [sgn]
      split_ifs with h3_nonneg
      · have : x3 = (n3 : ℤ) := (Int.natAbs_of_nonneg h3_nonneg).symm
        rw [this, hn3_ab']; push_cast; ring
      · have : x3 = -(n3 : ℤ) := by
          have := Int.ofNat_natAbs_of_nonpos (le_of_not_ge h3_nonneg)
          linarith
        rw [this, hn3_ab']; push_cast; ring
    have hmax_floor : int5Max (0, x1, 0, x3, x4) ≤ Nat.floor B := Nat.le_floor hmax
    have ha_le_S : a ≤ S := by
      have h1_le : n1 ≤ int5Max (0, x1, 0, x3, x4) := by
        change (int5Coord (0, x1, 0, x3, x4) 1).natAbs ≤
          Finset.univ.sup (fun i : Fin 5 => (int5Coord (0, x1, 0, x3, x4) i).natAbs)
        exact Finset.le_sup (f := fun i : Fin 5 => (int5Coord (0, x1, 0, x3, x4) i).natAbs)
          (Finset.mem_univ 1)
      have ha2_le : a * a ≤ Nat.floor B := by
        have hn1_a2 : n1 = a * a := by rw [hn1_mk2, hm1, one_mul, ha_eq_k, sq]
        omega
      exact Nat.le_sqrt.mpr ha2_le
    have hb_le_S : b ≤ S := by
      have h4_le : n4 ≤ int5Max (0, x1, 0, x3, x4) := by
        change (int5Coord (0, x1, 0, x3, x4) 4).natAbs ≤
          Finset.univ.sup (fun i : Fin 5 => (int5Coord (0, x1, 0, x3, x4) i).natAbs)
        exact Finset.le_sup (f := fun i : Fin 5 => (int5Coord (0, x1, 0, x3, x4) i).natAbs)
          (Finset.mem_univ 4)
      have hb2_le : b * b ≤ Nat.floor B := by
        have hn4_b2 : n4 = b * b := by rw [hn4_mb2, hm1, one_mul, sq]
        omega
      exact Nat.le_sqrt.mpr hb2_le
    rw [Finset.mem_image]
    refine ⟨(a, b, sgn), ?_, ?_⟩
    · simp only [paramBox, Finset.mem_product, Finset.mem_Icc, Finset.mem_insert,
        Finset.mem_singleton]
      refine ⟨⟨ha_pos, ha_le_S⟩, ⟨Nat.zero_le b, hb_le_S⟩, ?_⟩
      dsimp [sgn]; split_ifs <;> simp
    · dsimp [phi]
      rw [hx1_eq, hx3_eq, hx4_eq]
  have hcard_le : (conicPoints d B).card ≤ paramBox.card :=
    le_trans (Finset.card_le_card hsub) Finset.card_image_le
  have hbox_card : paramBox.card ≤ S * (S + 1) * 2 := by
    dsimp [paramBox]
    rw [Finset.card_product, Finset.card_product, Nat.card_Icc, Nat.card_Icc]
    have hpair : ({(-1 : ℤ), (1 : ℤ)} : Finset ℤ).card ≤ 2 := Finset.card_le_two
    have hS1 : S + 1 - 1 = S := Nat.add_sub_cancel S 1
    have hS0 : S + 1 - 0 = S + 1 := Nat.sub_zero _
    rw [hS1, hS0, ← mul_assoc]
    exact Nat.mul_le_mul_left (S * (S + 1)) hpair
  have hS_sq : S * S ≤ Nat.floor B := Nat.sqrt_le (Nat.floor B)
  have hfloor_le : (Nat.floor B : ℝ) ≤ B := Nat.floor_le hB
  rcases Nat.eq_zero_or_pos S with hS0 | hS_pos
  · have hc0 : (conicPoints d B).card = 0 := by
      have : paramBox.card = 0 := by nlinarith
      omega
    rw [hc0]; push_cast; linarith
  · have h2 : S * (S + 1) * 2 ≤ 4 * (S * S) := by nlinarith
    have h3 : (conicPoints d B).card ≤ 4 * Nat.floor B := by linarith
    have h4 : ((conicPoints d B).card : ℝ) ≤ 4 * (Nat.floor B : ℝ) := by exact_mod_cast h3
    linarith

/-! ### Rational `ℤ`-GCD Universal Sub-Torsor Bijection (`interiorPoints d B ≃ torsorPoints d B`) -/

/-- Rational `ℤ`-gcd sub-torsor coordinate `8`-tuple `(g, w₁, v₂, y₁, y₂, y₀, y₃, ε₂)`. -/
abbrev TorsorTuple : Type :=
  ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℤ × ℤ

/-- Effective norm coefficient `d_{\mathrm{eff}}(d, g) = d / g²`. -/
def dEff (d : ℤ) (g : ℕ) : ℤ :=
  d / ((g : ℤ) ^ 2)

/-- Numerator `y₃² - d_{\mathrm{eff}} y₀⁴ y₂²` of `x₄` on the sub-torsor. -/
def torsorX4Num (d : ℤ) (t : TorsorTuple) : ℤ :=
  let g := t.1
  let y₂ := t.2.2.2.2.1
  let y₀ := t.2.2.2.2.2.1
  let y₃ := t.2.2.2.2.2.2.1
  y₃ ^ 2 - dEff d g * (y₀ : ℤ) ^ 4 * (y₂ : ℤ) ^ 2

/-- Denominator `v₂ y₁²` of `x₄` on the sub-torsor. -/
def torsorX4Den (t : TorsorTuple) : ℕ :=
  let v₂ := t.2.2.1
  let y₁ := t.2.2.2.1
  v₂ * y₁ ^ 2

/-- Reconstructed `x₄ = (y₃² - d_{\mathrm{eff}} y₀⁴ y₂²) / (v₂ y₁²)` coordinate. -/
def torsorX4 (d : ℤ) (t : TorsorTuple) : ℤ :=
  torsorX4Num d t / (torsorX4Den t : ℤ)

/-- Forward sub-torsor morphism `torsorToInt5 d : TorsorTuple → Int5` reconstructing
`(x₀, x₁, x₂, x₃, x₄)`:
* `x₀ = v₂ (w₁ y₂)² y₀²`,
* `x₁ = g² w₁⁴ v₂³ y₁² y₂²`,
* `x₂ = ε₂ g w₁³ v₂² y₁ y₂² y₀`,
* `x₃ = g w₁² v₂ y₂ y₃`,
* `x₄ = (y₃² - (d / g²) y₀⁴ y₂²) / (v₂ y₁²)`. -/
def torsorToInt5 (d : ℤ) (t : TorsorTuple) : Int5 :=
  let g := t.1
  let w₁ := t.2.1
  let v₂ := t.2.2.1
  let y₁ := t.2.2.2.1
  let y₂ := t.2.2.2.2.1
  let y₀ := t.2.2.2.2.2.1
  let y₃ := t.2.2.2.2.2.2.1
  let ε₂ := t.2.2.2.2.2.2.2
  ( ((v₂ * (w₁ * y₂) ^ 2 * y₀ ^ 2 : ℕ) : ℤ),
    ((g ^ 2 * w₁ ^ 4 * v₂ ^ 3 * y₁ ^ 2 * y₂ ^ 2 : ℕ) : ℤ),
    ε₂ * ((g * w₁ ^ 3 * v₂ ^ 2 * y₁ * y₂ ^ 2 * y₀ : ℕ) : ℤ),
    ((g * w₁ ^ 2 * v₂ * y₂ : ℕ) : ℤ) * y₃,
    torsorX4 d t )

/-- Arithmetic validity conditions on a sub-torsor tuple `t = (g, w₁, v₂, y₁, y₂, y₀, y₃, ε₂)`. -/
def IsValidTorsor (d : ℤ) (t : TorsorTuple) : Prop :=
  let g := t.1
  let w₁ := t.2.1
  let v₂ := t.2.2.1
  let y₁ := t.2.2.2.1
  let y₂ := t.2.2.2.2.1
  let y₀ := t.2.2.2.2.2.1
  let y₃ := t.2.2.2.2.2.2.1
  let ε₂ := t.2.2.2.2.2.2.2
  1 ≤ g ∧ g ∣ squarePart d ∧
  1 ≤ w₁ ∧ Nat.Coprime w₁ (squarePart d / g) ∧
  1 ≤ v₂ ∧ Squarefree v₂ ∧
  1 ≤ y₁ ∧ 1 ≤ y₂ ∧ 1 ≤ y₀ ∧
  (ε₂ = 1 ∨ ε₂ = -1) ∧
  Nat.Coprime y₀ (g * w₁ * v₂ * y₁) ∧
  Nat.Coprime y₁ y₃.natAbs ∧
  (torsorX4Den t : ℤ) ∣ torsorX4Num d t ∧
  Nat.Coprime (torsorX4 d t).natAbs (v₂ * w₁ * y₂)

/-- Enclosing finite search box for sub-torsor tuples of anticanonical height `≤ B`:
when `x₁ = g² w₁⁴ v₂³ y₁² y₂² ≤ N`, `x₀ = v₂ (w₁ y₂)² y₀² ≤ N`, and `|x₃| = g w₁² v₂ y₂ |y₃| ≤ N`
for `N = ⌊max 0 B⌋₊` (with `g, w₁, v₂, y₁, y₂, y₀ ≥ 1`), every coordinate is bounded by `N`. -/
def torsorBox (d : ℤ) (B : ℝ) : Finset TorsorTuple :=
  let N : ℕ := Nat.floor (max 0 B)
  let G : Finset ℕ := Finset.Icc 1 (squarePart d)
  let I : Finset ℕ := Finset.Icc 1 N
  let J : Finset ℤ := Finset.Icc (-(N : ℤ)) (N : ℤ)
  let E : Finset ℤ := {(-1 : ℤ), (1 : ℤ)}
  G ×ˢ (I ×ˢ (I ×ˢ (I ×ˢ (I ×ˢ (I ×ˢ (J ×ˢ E))))))

/-- Finite set of valid rational `ℤ`-gcd sub-torsor tuples of anticanonical height `≤ B`. -/
def torsorPoints (d : ℤ) (B : ℝ) : Finset TorsorTuple :=
  if B < 0 then ∅
  else (torsorBox d B).filter fun t => IsValidTorsor d t ∧ (int5Max (torsorToInt5 d t) : ℝ) ≤ B

private lemma sq_g_mul_dEff {d : ℤ} {g : ℕ} (hg : g ∣ squarePart d) :
    ((g : ℤ) ^ 2) * dEff d g = d := by
  unfold dEff
  apply Int.mul_ediv_cancel'
  have hg_sq : ((g : ℤ) ^ 2) ∣ ((squarePart d : ℤ) ^ 2) := by
    rcases hg with ⟨k, hk⟩
    refine ⟨(k : ℤ) ^ 2, ?_⟩
    push_cast [hk]; ring
  exact dvd_trans hg_sq (sq_squarePart_dvd d)

/-- Forward soundness: every valid sub-torsor tuple maps to a canonical primitive surface point
in `x₀ > 0, x₁ > 0`. -/
lemma torsorToInt5_isPrim_and_x0_pos {d : ℤ} {t : TorsorTuple} (ht : IsValidTorsor d t) :
    IsPrimSurfaceTuple d (torsorToInt5 d t) ∧ 0 < (torsorToInt5 d t).1 := by
  rcases t with ⟨g, w₁, v₂, y₁, y₂, y₀, y₃, ε₂⟩
  rcases ht with ⟨hg1, hg_dvd, hw1, _, hv2_1, _, hy1_1, hy2_1, hy0_1, hε2,
    hcop_y0, _, hdvd_x4, hcop_x4⟩
  dsimp [torsorToInt5]
  have hx0_pos_nat : 0 < v₂ * (w₁ * y₂) ^ 2 * y₀ ^ 2 := by positivity
  have hx1_pos_nat : 0 < g ^ 2 * w₁ ^ 4 * v₂ ^ 3 * y₁ ^ 2 * y₂ ^ 2 := by positivity
  have hx0_pos : (0 : ℤ) < ((v₂ * (w₁ * y₂) ^ 2 * y₀ ^ 2 : ℕ) : ℤ) :=
    Nat.cast_pos.mpr hx0_pos_nat
  have hx1_pos : (0 : ℤ) < ((g ^ 2 * w₁ ^ 4 * v₂ ^ 3 * y₁ ^ 2 * y₂ ^ 2 : ℕ) : ℤ) :=
    Nat.cast_pos.mpr hx1_pos_nat
  have hε2_sq : ε₂ ^ 2 = 1 := by rcases hε2 with rfl | rfl <;> norm_num
  have hQ1 : ((v₂ * (w₁ * y₂) ^ 2 * y₀ ^ 2 : ℕ) : ℤ) *
      ((g ^ 2 * w₁ ^ 4 * v₂ ^ 3 * y₁ ^ 2 * y₂ ^ 2 : ℕ) : ℤ) =
      (ε₂ * ((g * w₁ ^ 3 * v₂ ^ 2 * y₁ * y₂ ^ 2 * y₀ : ℕ) : ℤ)) ^ 2 := by
    calc ((v₂ * (w₁ * y₂) ^ 2 * y₀ ^ 2 : ℕ) : ℤ) *
            ((g ^ 2 * w₁ ^ 4 * v₂ ^ 3 * y₁ ^ 2 * y₂ ^ 2 : ℕ) : ℤ)
        = 1 * (((g * w₁ ^ 3 * v₂ ^ 2 * y₁ * y₂ ^ 2 * y₀ : ℕ) : ℤ) ^ 2) := by push_cast; ring
      _ = ε₂ ^ 2 * (((g * w₁ ^ 3 * v₂ ^ 2 * y₁ * y₂ ^ 2 * y₀ : ℕ) : ℤ) ^ 2) := by rw [hε2_sq]
      _ = (ε₂ * ((g * w₁ ^ 3 * v₂ ^ 2 * y₁ * y₂ ^ 2 * y₀ : ℕ) : ℤ)) ^ 2 := by ring
  have hx4_mul : ((v₂ * y₁ ^ 2 : ℕ) : ℤ) * torsorX4 d (g, w₁, v₂, y₁, y₂, y₀, y₃, ε₂) =
      y₃ ^ 2 - dEff d g * (y₀ : ℤ) ^ 4 * (y₂ : ℤ) ^ 2 :=
    Int.mul_ediv_cancel' hdvd_x4
  have hQ2 : ((g ^ 2 * w₁ ^ 4 * v₂ ^ 3 * y₁ ^ 2 * y₂ ^ 2 : ℕ) : ℤ) *
      torsorX4 d (g, w₁, v₂, y₁, y₂, y₀, y₃, ε₂) =
      (((g * w₁ ^ 2 * v₂ * y₂ : ℕ) : ℤ) * y₃) ^ 2 -
        d * ((v₂ * (w₁ * y₂) ^ 2 * y₀ ^ 2 : ℕ) : ℤ) ^ 2 := by
    have hd_eq := sq_g_mul_dEff hg_dvd
    calc ((g ^ 2 * w₁ ^ 4 * v₂ ^ 3 * y₁ ^ 2 * y₂ ^ 2 : ℕ) : ℤ) *
            torsorX4 d (g, w₁, v₂, y₁, y₂, y₀, y₃, ε₂)
        = ((g ^ 2 * w₁ ^ 4 * v₂ ^ 2 * y₂ ^ 2 : ℕ) : ℤ) *
            (((v₂ * y₁ ^ 2 : ℕ) : ℤ) * torsorX4 d (g, w₁, v₂, y₁, y₂, y₀, y₃, ε₂)) := by
              push_cast; ring
      _ = ((g ^ 2 * w₁ ^ 4 * v₂ ^ 2 * y₂ ^ 2 : ℕ) : ℤ) *
            (y₃ ^ 2 - dEff d g * (y₀ : ℤ) ^ 4 * (y₂ : ℤ) ^ 2) := by rw [hx4_mul]
      _ = (((g * w₁ ^ 2 * v₂ * y₂ : ℕ) : ℤ) * y₃) ^ 2 -
            (((g : ℤ) ^ 2 * dEff d g) * ((v₂ * (w₁ * y₂) ^ 2 * y₀ ^ 2 : ℕ) : ℤ) ^ 2) := by
              push_cast; ring
      _ = (((g * w₁ ^ 2 * v₂ * y₂ : ℕ) : ℤ) * y₃) ^ 2 -
            d * ((v₂ * (w₁ * y₂) ^ 2 * y₀ ^ 2 : ℕ) : ℤ) ^ 2 := by rw [hd_eq]
  -- Primitivity: `gcd(x₀, x₁) = v₂ * (w₁ * y₂)²`, whose gcd with `|x₄|` divides
  -- `gcd((v₂ * w₁ * y₂)², |x₄|) = 1` by `hcop_x4`.
  have hgcd1 : int5Gcd (torsorToInt5 d (g, w₁, v₂, y₁, y₂, y₀, y₃, ε₂)) = 1 := by
    set Z := torsorToInt5 d (g, w₁, v₂, y₁, y₂, y₀, y₃, ε₂)
    set G5 := int5Gcd Z
    have hd0 : G5 ∣ v₂ * (w₁ * y₂) ^ 2 * y₀ ^ 2 := by
      have h0 : G5 ∣ (int5Coord Z 0).natAbs := Finset.gcd_dvd (Finset.mem_univ 0)
      have heq0 : (int5Coord Z 0).natAbs = v₂ * (w₁ * y₂) ^ 2 * y₀ ^ 2 := by
        dsimp [Z, torsorToInt5, int5Coord]
        exact Int.natAbs_natCast _
      rwa [heq0] at h0
    have hd1 : G5 ∣ v₂ * (w₁ * y₂) ^ 2 * (g * w₁ * v₂ * y₁) ^ 2 := by
      have h1 : G5 ∣ (int5Coord Z 1).natAbs := Finset.gcd_dvd (Finset.mem_univ 1)
      have heq1 : (int5Coord Z 1).natAbs = v₂ * (w₁ * y₂) ^ 2 * (g * w₁ * v₂ * y₁) ^ 2 := by
        dsimp only [Z, torsorToInt5, int5Coord]
        rw [Int.natAbs_natCast]
        ring
      rwa [heq1] at h1
    have hd4 : G5 ∣ (torsorX4 d (g, w₁, v₂, y₁, y₂, y₀, y₃, ε₂)).natAbs := by
      have h4 : G5 ∣ (int5Coord Z 4).natAbs := Finset.gcd_dvd (Finset.mem_univ 4)
      have heq4 : (int5Coord Z 4).natAbs =
          (torsorX4 d (g, w₁, v₂, y₁, y₂, y₀, y₃, ε₂)).natAbs := rfl
      rwa [heq4] at h4
    have hd_M : G5 ∣ v₂ * (w₁ * y₂) ^ 2 := by
      have hgcd_M : Nat.gcd (v₂ * (w₁ * y₂) ^ 2 * y₀ ^ 2)
          (v₂ * (w₁ * y₂) ^ 2 * (g * w₁ * v₂ * y₁) ^ 2) = v₂ * (w₁ * y₂) ^ 2 := by
        rw [Nat.gcd_mul_left, (hcop_y0.pow 2 2).gcd_eq_one, mul_one]
      rw [← hgcd_M]
      exact Nat.dvd_gcd hd0 hd1
    have hd_sq : G5 ∣ (v₂ * w₁ * y₂) ^ 2 :=
      dvd_trans hd_M ⟨v₂, by ring⟩
    have hcop_sq : Nat.Coprime ((torsorX4 d (g, w₁, v₂, y₁, y₂, y₀, y₃, ε₂)).natAbs)
        ((v₂ * w₁ * y₂) ^ 2) := hcop_x4.pow_right 2
    exact Nat.eq_one_of_dvd_one (hcop_sq.gcd_eq_one ▸ Nat.dvd_gcd hd4 hd_sq)
  exact ⟨⟨hx1_pos, hgcd1, hQ1, hQ2⟩, hx0_pos⟩

/-- Injectivity of `torsorToInt5 d` on valid sub-torsor tuples: every coordinate of `t` is
uniquely recovered from `(x₀, x₁, x₂, x₃, x₄)` via closed-form `gcd` and `squarePart` formulas. -/
lemma torsorToInt5_injective {d : ℤ} {t₁ t₂ : TorsorTuple}
    (ht₁ : IsValidTorsor d t₁) (ht₂ : IsValidTorsor d t₂)
    (heq : torsorToInt5 d t₁ = torsorToInt5 d t₂) : t₁ = t₂ := by
  -- Show a canonical recovery formula `recover t = t` from `torsorToInt5 d t`
  have hrec : ∀ t : TorsorTuple, IsValidTorsor d t →
      let Z := torsorToInt5 d t
      let M := Nat.gcd Z.1.natAbs Z.2.1.natAbs
      let y₂p := squarePart (M : ℤ)
      let v₂ := (squarefreeCore (M : ℤ)).natAbs
      let y₀ := Nat.sqrt (Z.1.natAbs / M)
      let z₁ := Nat.sqrt (Z.2.1.natAbs / M)
      let tz₁ := z₁ / v₂
      let ty₃ := Z.2.2.2.1 / ((v₂ * y₂p : ℕ) : ℤ)
      let v₁ := Nat.gcd tz₁ ty₃.natAbs
      let y₁ := tz₁ / v₁
      let y₃ := ty₃ / (v₁ : ℤ)
      let g := Nat.gcd v₁ (squarePart d)
      let w₁ := v₁ / g
      let y₂ := y₂p / w₁
      let ε₂ : ℤ := if 0 < Z.2.2.1 then 1 else -1
      (g, w₁, v₂, y₁, y₂, y₀, y₃, ε₂) = t := by
    rintro ⟨g, w₁, v₂, y₁, y₂, y₀, y₃, ε₂⟩ ht
    rcases ht with ⟨hg1, hg_dvd, hw1, hcop_w1, hv2_1, hsf_v2, hy1_1, hy2_1, hy0_1, hε2,
      hcop_y0, hcop_y1, _, _⟩
    dsimp only [torsorToInt5]
    have hZ0_abs : (((v₂ * (w₁ * y₂) ^ 2 * y₀ ^ 2 : ℕ) : ℤ)).natAbs =
        v₂ * (w₁ * y₂) ^ 2 * y₀ ^ 2 := Int.natAbs_natCast _
    have hZ1_abs : (((g ^ 2 * w₁ ^ 4 * v₂ ^ 3 * y₁ ^ 2 * y₂ ^ 2 : ℕ) : ℤ)).natAbs =
        g ^ 2 * w₁ ^ 4 * v₂ ^ 3 * y₁ ^ 2 * y₂ ^ 2 := Int.natAbs_natCast _
    rw [hZ0_abs, hZ1_abs]
    have hM : Nat.gcd (v₂ * (w₁ * y₂) ^ 2 * y₀ ^ 2)
        (g ^ 2 * w₁ ^ 4 * v₂ ^ 3 * y₁ ^ 2 * y₂ ^ 2) = v₂ * (w₁ * y₂) ^ 2 := by
      have heq1 : g ^ 2 * w₁ ^ 4 * v₂ ^ 3 * y₁ ^ 2 * y₂ ^ 2 =
          v₂ * (w₁ * y₂) ^ 2 * (g * w₁ * v₂ * y₁) ^ 2 := by ring
      rw [heq1, Nat.gcd_mul_left, (hcop_y0.pow 2 2).gcd_eq_one, mul_one]
    have hM_pos : 0 < v₂ * (w₁ * y₂) ^ 2 := by positivity
    rcases eq_squarePart_of_squarefree_mul_sq hsf_v2 hv2_1 (Nat.mul_pos hw1 hy2_1) with
      ⟨hy2p_eq, hv2_eq⟩
    rw [hM, hy2p_eq, hv2_eq]
    have hy0_rec : Nat.sqrt (v₂ * (w₁ * y₂) ^ 2 * y₀ ^ 2 / (v₂ * (w₁ * y₂) ^ 2)) = y₀ := by
      rw [Nat.mul_div_right _ hM_pos, sq, Nat.sqrt_eq]
    have hz1_rec : Nat.sqrt (g ^ 2 * w₁ ^ 4 * v₂ ^ 3 * y₁ ^ 2 * y₂ ^ 2 / (v₂ * (w₁ * y₂) ^ 2)) =
        g * w₁ * v₂ * y₁ := by
      have heq1 : g ^ 2 * w₁ ^ 4 * v₂ ^ 3 * y₁ ^ 2 * y₂ ^ 2 =
          (v₂ * (w₁ * y₂) ^ 2) * ((g * w₁ * v₂ * y₁) * (g * w₁ * v₂ * y₁)) := by ring
      rw [heq1, Nat.mul_div_cancel_left _ hM_pos, Nat.sqrt_eq]
    rw [hy0_rec, hz1_rec]
    have htz1_rec : g * w₁ * v₂ * y₁ / v₂ = g * w₁ * y₁ := by
      have : g * w₁ * v₂ * y₁ = v₂ * (g * w₁ * y₁) := by ring
      rw [this, Nat.mul_div_cancel_left _ hv2_1]
    have hty3_rec : (((g * w₁ ^ 2 * v₂ * y₂ : ℕ) : ℤ) * y₃) / ((v₂ * (w₁ * y₂) : ℕ) : ℤ) =
        ((g * w₁ : ℕ) : ℤ) * y₃ := by
      have hne : ((v₂ * (w₁ * y₂) : ℕ) : ℤ) ≠ 0 := by positivity
      have hfac : (((g * w₁ ^ 2 * v₂ * y₂ : ℕ) : ℤ) * y₃) =
          ((v₂ * (w₁ * y₂) : ℕ) : ℤ) * (((g * w₁ : ℕ) : ℤ) * y₃) := by push_cast; ring
      rw [hfac, Int.mul_ediv_cancel_left _ hne]
    rw [htz1_rec, hty3_rec]
    have hv1_rec : Nat.gcd (g * w₁ * y₁) ((((g * w₁ : ℕ) : ℤ) * y₃).natAbs) = g * w₁ := by
      rw [Int.natAbs_mul, Int.natAbs_natCast, Nat.gcd_mul_left, hcop_y1.gcd_eq_one, mul_one]
    rw [hv1_rec]
    have hgw1_pos : 0 < g * w₁ := Nat.mul_pos hg1 hw1
    have hy1_rec : g * w₁ * y₁ / (g * w₁) = y₁ := Nat.mul_div_right y₁ hgw1_pos
    have hy3_rec : (((g * w₁ : ℕ) : ℤ) * y₃) / ((g * w₁ : ℕ) : ℤ) = y₃ := by
      have hne : ((g * w₁ : ℕ) : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hgw1_pos.ne'
      exact Int.mul_ediv_cancel_left y₃ hne
    have hg_rec : Nat.gcd (g * w₁) (squarePart d) = g := by
      have hsp_eq : squarePart d = g * (squarePart d / g) :=
        (Nat.mul_div_cancel' hg_dvd).symm
      conv_lhs => rw [hsp_eq]
      rw [Nat.gcd_mul_left, hcop_w1.gcd_eq_one, mul_one]
    rw [hy1_rec, hy3_rec, hg_rec]
    have hw1_rec : g * w₁ / g = w₁ := Nat.mul_div_right w₁ hg1
    rw [hw1_rec]
    have hy2_rec : w₁ * y₂ / w₁ = y₂ := Nat.mul_div_right y₂ hw1
    rw [hy2_rec]
    have hε2_rec : (if (0 : ℤ) < ε₂ * ((g * w₁ ^ 3 * v₂ ^ 2 * y₁ * y₂ ^ 2 * y₀ : ℕ) : ℤ)
        then (1 : ℤ) else -1) = ε₂ := by
      have hprod_pos : (0 : ℤ) < ((g * w₁ ^ 3 * v₂ ^ 2 * y₁ * y₂ ^ 2 * y₀ : ℕ) : ℤ) := by
        positivity
      rcases hε2 with rfl | rfl
      · split_ifs with h <;> linarith
      · split_ifs with h <;> linarith
    rw [hε2_rec]
  have h1 := hrec t₁ ht₁
  have h2 := hrec t₂ ht₂
  dsimp only at h1 h2
  rw [heq] at h1
  exact h1.symm.trans h2

/-- Surjectivity onto `interiorPoints`: every primitive surface point `(x₀, x₁, x₂, x₃, x₄)` with
`x₀ > 0, x₁ > 0` arises from a valid sub-torsor tuple `t`. -/
lemma exists_validTorsor_of_interior {d : ℤ} (hd : d ≠ 0) {z : Int5}
    (hz : IsPrimSurfaceTuple d z) (hx0_pos : 0 < z.1) :
    ∃ t : TorsorTuple, IsValidTorsor d t ∧ torsorToInt5 d t = z := by
  rcases z with ⟨x₀, x₁, x₂, x₃, x₄⟩
  have hx1_pos : 0 < x₁ := hz.1
  have hQ1 : x₀ * x₁ = x₂ ^ 2 := hz.2.2.1
  have hQ2 : x₁ * x₄ = x₃ ^ 2 - d * x₀ ^ 2 := hz.2.2.2
  have hx2_ne : x₂ ≠ 0 := by
    intro h0; rw [h0] at hQ1; nlinarith
  set ε₂ : ℤ := if 0 < x₂ then 1 else -1
  have hε₂_cases : ε₂ = 1 ∨ ε₂ = -1 := by dsimp [ε₂]; split_ifs <;> simp
  set n₀ : ℕ := x₀.natAbs
  set n₁ : ℕ := x₁.natAbs
  set n₂ : ℕ := x₂.natAbs
  have hn₀_pos : 0 < n₀ := Int.natAbs_pos.mpr hx0_pos.ne'
  have hn₁_pos : 0 < n₁ := Int.natAbs_pos.mpr hx1_pos.ne'
  have hn₂_pos : 0 < n₂ := Int.natAbs_pos.mpr hx2_ne
  have hx₀_eq : x₀ = (n₀ : ℤ) := (Int.natAbs_of_nonneg hx0_pos.le).symm
  have hx₁_eq : x₁ = (n₁ : ℤ) := (Int.natAbs_of_nonneg hx1_pos.le).symm
  have hx₂_eq : x₂ = ε₂ * (n₂ : ℤ) := by
    dsimp [ε₂]
    split_ifs with hpos
    · rw [one_mul]; exact (Int.natAbs_of_nonneg hpos.le).symm
    · have hlt : x₂ < 0 := lt_of_le_of_ne (le_of_not_gt hpos) hx2_ne
      have := Int.ofNat_natAbs_of_nonpos hlt.le
      linarith
  have hQ1_nat : n₀ * n₁ = n₂ ^ 2 := by
    have := congrArg Int.natAbs hQ1
    simpa [n₀, n₁, n₂, Int.natAbs_mul, Int.natAbs_pow] using this
  -- Step 1: Solve `n₀ * n₁ = n₂²` via `A = gcd(n₀, n₂)`
  set A : ℕ := Nat.gcd n₀ n₂
  have hA_pos : 0 < A := Nat.gcd_pos_of_pos_left n₂ hn₀_pos
  set y₀ : ℕ := n₀ / A
  set z₁ : ℕ := n₂ / A
  have hn₀_Ay₀ : A * y₀ = n₀ := Nat.mul_div_cancel' (Nat.gcd_dvd_left n₀ n₂)
  have hn₂_Az₁ : A * z₁ = n₂ := Nat.mul_div_cancel' (Nat.gcd_dvd_right n₀ n₂)
  have hy₀_pos : 0 < y₀ := by
    refine Nat.pos_of_ne_zero fun h0 => ?_; rw [h0, mul_zero] at hn₀_Ay₀; omega
  have hz₁_pos : 0 < z₁ := by
    refine Nat.pos_of_ne_zero fun h0 => ?_; rw [h0, mul_zero] at hn₂_Az₁; omega
  have hcop_y₀z₁ : Nat.Coprime y₀ z₁ := Nat.coprime_div_gcd_div_gcd hA_pos
  have hy₀_n₁ : y₀ * n₁ = A * z₁ ^ 2 := by
    apply Nat.eq_of_mul_eq_mul_left hA_pos
    calc A * (y₀ * n₁) = (A * y₀) * n₁ := by ring
      _ = n₀ * n₁ := by rw [hn₀_Ay₀]
      _ = n₂ ^ 2 := hQ1_nat
      _ = (A * z₁) ^ 2 := by rw [hn₂_Az₁]
      _ = A * (A * z₁ ^ 2) := by ring
  have hy₀_dvd_A : y₀ ∣ A :=
    (hcop_y₀z₁.pow_right 2).dvd_of_dvd_mul_right ⟨n₁, hy₀_n₁.symm⟩
  set M : ℕ := A / y₀
  have hA_My₀ : M * y₀ = A := by
    rw [mul_comm]; exact Nat.mul_div_cancel' hy₀_dvd_A
  have hM_pos : 1 ≤ M := by
    refine Nat.pos_of_ne_zero fun h0 => ?_; rw [h0, zero_mul] at hA_My₀; omega
  have hn₀_M : n₀ = M * y₀ ^ 2 := by rw [← hn₀_Ay₀, ← hA_My₀]; ring
  have hn₁_M : n₁ = M * z₁ ^ 2 := by
    apply Nat.eq_of_mul_eq_mul_left hy₀_pos
    calc y₀ * n₁ = A * z₁ ^ 2 := hy₀_n₁
      _ = (M * y₀) * z₁ ^ 2 := by rw [hA_My₀]
      _ = y₀ * (M * z₁ ^ 2) := by ring
  have hn₂_M : n₂ = M * y₀ * z₁ := by rw [← hn₂_Az₁, ← hA_My₀]
  -- Step 2: Factor `M = v₂ * y₂p²` and pull `v₂ * y₂p` out of `x₃`
  set y₂p : ℕ := squarePart (M : ℤ)
  set v₂ : ℕ := (squarefreeCore (M : ℤ)).natAbs
  have hy₂p_pos : 1 ≤ y₂p := squarePart_pos (M : ℤ)
  rcases nat_eq_squarefree_mul_sq hM_pos with ⟨hM_eq_raw, hsf_v₂, hv₂_pos⟩
  have hM_eq : v₂ * y₂p ^ 2 = M := hM_eq_raw
  have hM_int : (M : ℤ) = (v₂ : ℤ) * (y₂p : ℤ) ^ 2 := by exact_mod_cast hM_eq.symm
  have hM_dvd_x3_sq : v₂ * y₂p ^ 2 ∣ x₃.natAbs ^ 2 := by
    have h_int : (M : ℤ) ∣ x₃ ^ 2 := by
      refine ⟨z₁ ^ 2 * x₄ + d * (M : ℤ) * (y₀ : ℤ) ^ 4, ?_⟩
      have hsub : ((M * z₁ ^ 2 : ℕ) : ℤ) * x₄ = x₃ ^ 2 - d * ((M * y₀ ^ 2 : ℕ) : ℤ) ^ 2 := by
        rw [← hn₁_M, ← hn₀_M, ← hx₁_eq, ← hx₀_eq]
        exact hQ2
      push_cast at hsub
      linarith
    have h_nat : M ∣ x₃.natAbs ^ 2 := by
      have := Int.natAbs_dvd_natAbs.mpr h_int
      simpa [Int.natAbs_pow] using this
    rwa [← hM_eq] at h_nat
  have hv2y2p_dvd_x3 : v₂ * y₂p ∣ x₃.natAbs :=
    mul_dvd_of_squarefree_mul_sq_dvd_sq hsf_v₂ hM_dvd_x3_sq
  have hv2y2p_dvd_x3_int : ((v₂ * y₂p : ℕ) : ℤ) ∣ x₃ :=
    Int.ofNat_dvd_left.mpr hv2y2p_dvd_x3
  set ty₃ : ℤ := x₃ / ((v₂ * y₂p : ℕ) : ℤ)
  have hx₃_eq : x₃ = ((v₂ * y₂p : ℕ) : ℤ) * ty₃ :=
    (Int.mul_ediv_cancel' hv2y2p_dvd_x3_int).symm
  -- Primitivity gives `Coprime |x₄| (v₂ * y₂p)`
  have hcop_x4_vy2p : Nat.Coprime x₄.natAbs (v₂ * y₂p) := by
    rw [Nat.Coprime]
    set k := Nat.gcd x₄.natAbs (v₂ * y₂p)
    have hk_dvd_M : k ∣ M := by
      rw [← hM_eq]
      exact dvd_trans (Nat.gcd_dvd_right _ _) ⟨y₂p, by ring⟩
    have hk_dvd_gcd : k ∣ int5Gcd (x₀, x₁, x₂, x₃, x₄) := by
      unfold int5Gcd
      refine Finset.dvd_gcd fun i _ => ?_
      fin_cases i
      · change k ∣ x₀.natAbs
        rw [show x₀.natAbs = n₀ from rfl, hn₀_M]
        exact dvd_mul_of_dvd_left hk_dvd_M _
      · change k ∣ x₁.natAbs
        rw [show x₁.natAbs = n₁ from rfl, hn₁_M]
        exact dvd_mul_of_dvd_left hk_dvd_M _
      · change k ∣ x₂.natAbs
        rw [show x₂.natAbs = n₂ from rfl, hn₂_M]
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hk_dvd_M _) _
      · change k ∣ x₃.natAbs
        exact dvd_trans (Nat.gcd_dvd_right _ _) hv2y2p_dvd_x3
      · change k ∣ x₄.natAbs
        exact Nat.gcd_dvd_left _ _
    rw [hz.2.1] at hk_dvd_gcd
    exact Nat.eq_one_of_dvd_one hk_dvd_gcd
  -- Pull `v₂` out of `z₁`
  have hv₂_dvd_z₁ : v₂ ∣ z₁ := by
    have h1 : (v₂ : ℤ) * (y₂p : ℤ) ^ 2 * (z₁ : ℤ) ^ 2 * x₄ =
        ((v₂ : ℤ) * (y₂p : ℤ)) ^ 2 * ty₃ ^ 2 -
          d * ((v₂ : ℤ) * (y₂p : ℤ) ^ 2) ^ 2 * (y₀ : ℤ) ^ 4 := by
      have hsub : x₁ * x₄ = x₃ ^ 2 - d * x₀ ^ 2 := hQ2
      rw [hx₁_eq, hn₁_M, hx₀_eq, hn₀_M, hx₃_eq] at hsub
      push_cast at hsub
      rw [hM_int] at hsub
      calc (v₂ : ℤ) * (y₂p : ℤ) ^ 2 * (z₁ : ℤ) ^ 2 * x₄
          = ((v₂ : ℤ) * (y₂p : ℤ) ^ 2 * (z₁ : ℤ) ^ 2) * x₄ := by ring
        _ = ((v₂ : ℤ) * (y₂p : ℤ) * ty₃) ^ 2 - d * ((v₂ : ℤ) * (y₂p : ℤ) ^ 2 * (y₀ : ℤ) ^ 2) ^ 2 := hsub
        _ = ((v₂ : ℤ) * (y₂p : ℤ)) ^ 2 * ty₃ ^ 2 - d * ((v₂ : ℤ) * (y₂p : ℤ) ^ 2) ^ 2 * (y₀ : ℤ) ^ 4 := by ring
    have hy2p2_ne : (v₂ : ℤ) * (y₂p : ℤ) ^ 2 ≠ 0 := by positivity
    have h2 : (z₁ : ℤ) ^ 2 * x₄ =
        (v₂ : ℤ) * (ty₃ ^ 2 - d * (y₂p : ℤ) ^ 2 * (y₀ : ℤ) ^ 4) := by
      apply mul_left_cancel₀ hy2p2_ne
      calc ((v₂ : ℤ) * (y₂p : ℤ) ^ 2) * ((z₁ : ℤ) ^ 2 * x₄)
          = (v₂ : ℤ) * (y₂p : ℤ) ^ 2 * (z₁ : ℤ) ^ 2 * x₄ := by ring
        _ = ((v₂ : ℤ) * (y₂p : ℤ)) ^ 2 * ty₃ ^ 2 - d * ((v₂ : ℤ) * (y₂p : ℤ) ^ 2) ^ 2 * (y₀ : ℤ) ^ 4 := h1
        _ = ((v₂ : ℤ) * (y₂p : ℤ) ^ 2) * ((v₂ : ℤ) * (ty₃ ^ 2 - d * (y₂p : ℤ) ^ 2 * (y₀ : ℤ) ^ 4)) := by ring
    have h_nat : v₂ ∣ z₁ ^ 2 * x₄.natAbs := by
      have := Int.natAbs_dvd_natAbs.mpr
        ⟨ty₃ ^ 2 - d * (y₂p : ℤ) ^ 2 * (y₀ : ℤ) ^ 4, h2⟩
      simpa [Int.natAbs_mul, Int.natAbs_pow] using this
    have hcop_v2_x4 : Nat.Coprime v₂ x₄.natAbs :=
      hcop_x4_vy2p.symm.coprime_dvd_left (dvd_mul_right v₂ y₂p)
    have hv2_z1_sq : v₂ * 1 ^ 2 ∣ z₁ ^ 2 := by simpa using hcop_v2_x4.dvd_of_dvd_mul_right h_nat
    simpa using mul_dvd_of_squarefree_mul_sq_dvd_sq hsf_v₂ hv2_z1_sq
  set tz₁ : ℕ := z₁ / v₂
  have hz₁_v₂tz₁ : v₂ * tz₁ = z₁ := Nat.mul_div_cancel' hv₂_dvd_z₁
  have htz₁_pos : 0 < tz₁ := by
    refine Nat.pos_of_ne_zero fun h0 => ?_; rw [h0, mul_zero] at hz₁_v₂tz₁; omega
  have hQ2_red1 : (v₂ : ℤ) * (tz₁ : ℤ) ^ 2 * x₄ =
      ty₃ ^ 2 - d * (y₂p : ℤ) ^ 2 * (y₀ : ℤ) ^ 4 := by
    have hv22y2p2_ne : (v₂ : ℤ) ^ 2 * (y₂p : ℤ) ^ 2 ≠ 0 := by positivity
    apply mul_left_cancel₀ hv22y2p2_ne
    have hsub : x₁ * x₄ = x₃ ^ 2 - d * x₀ ^ 2 := hQ2
    rw [hx₁_eq, hn₁_M, ← hz₁_v₂tz₁, hx₀_eq, hn₀_M, hx₃_eq] at hsub
    push_cast at hsub
    rw [hM_int] at hsub
    calc ((v₂ : ℤ) ^ 2 * (y₂p : ℤ) ^ 2) * ((v₂ : ℤ) * (tz₁ : ℤ) ^ 2 * x₄)
        = ((v₂ : ℤ) * (y₂p : ℤ) ^ 2 * ((v₂ : ℤ) * (tz₁ : ℤ)) ^ 2) * x₄ := by ring
      _ = ((v₂ : ℤ) * (y₂p : ℤ) * ty₃) ^ 2 - d * ((v₂ : ℤ) * (y₂p : ℤ) ^ 2 * (y₀ : ℤ) ^ 2) ^ 2 := hsub
      _ = ((v₂ : ℤ) ^ 2 * (y₂p : ℤ) ^ 2) * (ty₃ ^ 2 - d * (y₂p : ℤ) ^ 2 * (y₀ : ℤ) ^ 4) := by ring
  -- Step 3: Set `v₁ = gcd(tz₁, |ty₃|)` and decompose `v₁ = g * w₁` against `s_d = squarePart d`
  set v₁ : ℕ := Nat.gcd tz₁ ty₃.natAbs
  have hv₁_pos : 1 ≤ v₁ := Nat.gcd_pos_of_pos_left ty₃.natAbs htz₁_pos
  set y₁ : ℕ := tz₁ / v₁
  have htz₁_v₁y₁ : v₁ * y₁ = tz₁ := Nat.mul_div_cancel' (Nat.gcd_dvd_left tz₁ ty₃.natAbs)
  have hy₁_pos : 1 ≤ y₁ := by
    refine Nat.pos_of_ne_zero fun h0 => ?_; rw [h0, mul_zero] at htz₁_v₁y₁; omega
  have hv₁_dvd_ty₃ : (v₁ : ℤ) ∣ ty₃ :=
    Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_right tz₁ ty₃.natAbs)
  set y₃ : ℤ := ty₃ / (v₁ : ℤ)
  have hty₃_v₁y₃ : (v₁ : ℤ) * y₃ = ty₃ := Int.mul_ediv_cancel' hv₁_dvd_ty₃
  have hcop_y₁y₃ : Nat.Coprime y₁ y₃.natAbs := by
    have h1 : v₁ * Nat.gcd y₁ y₃.natAbs = v₁ * 1 := by
      calc v₁ * Nat.gcd y₁ y₃.natAbs = Nat.gcd (v₁ * y₁) (v₁ * y₃.natAbs) :=
            (Nat.gcd_mul_left v₁ y₁ y₃.natAbs).symm
        _ = Nat.gcd (v₁ * y₁) ((v₁ : ℤ) * y₃).natAbs := by
            rw [Int.natAbs_mul, Int.natAbs_natCast]
        _ = v₁ := by rw [htz₁_v₁y₁, hty₃_v₁y₃]
        _ = v₁ * 1 := (mul_one v₁).symm
    exact Nat.eq_of_mul_eq_mul_left hv₁_pos h1
  have hv₁_sq_dvd : v₁ ^ 2 ∣ d.natAbs * y₂p ^ 2 * y₀ ^ 4 := by
    have h_int : ((v₁ : ℤ) ^ 2) ∣ d * (y₂p : ℤ) ^ 2 * (y₀ : ℤ) ^ 4 := by
      refine ⟨y₃ ^ 2 - (v₂ : ℤ) * (y₁ : ℤ) ^ 2 * x₄, ?_⟩
      have h := hQ2_red1
      have htz₁_int : (tz₁ : ℤ) = (v₁ : ℤ) * (y₁ : ℤ) := by exact_mod_cast htz₁_v₁y₁.symm
      rw [← hty₃_v₁y₃, htz₁_int] at h
      have h_sub : d * (y₂p : ℤ) ^ 2 * (y₀ : ℤ) ^ 4 =
          ((v₁ : ℤ) * y₃) ^ 2 - (v₂ : ℤ) * ((v₁ : ℤ) * (y₁ : ℤ)) ^ 2 * x₄ := by
        linarith [h]
      rw [h_sub]; ring
    have := Int.natAbs_dvd_natAbs.mpr h_int
    simpa [Int.natAbs_mul, Int.natAbs_pow] using this
  have hcop_y₀_v₁ : Nat.Coprime y₀ v₁ := by
    refine hcop_y₀z₁.coprime_dvd_right ?_
    rw [← hz₁_v₂tz₁, ← htz₁_v₁y₁]
    exact ⟨v₂ * y₁, by ring⟩
  have hv₁_sq_dvd_dy2p : v₁ ^ 2 ∣ d.natAbs * y₂p ^ 2 :=
    (hcop_y₀_v₁.symm.pow 2 4).dvd_of_dvd_mul_right hv₁_sq_dvd
  set s_d : ℕ := squarePart d
  set g : ℕ := Nat.gcd v₁ s_d
  have hg_pos : 1 ≤ g := Nat.gcd_pos_of_pos_left s_d hv₁_pos
  have hg_dvd_sd : g ∣ s_d := Nat.gcd_dvd_right v₁ s_d
  set w₁ : ℕ := v₁ / g
  have hv₁_gw₁ : g * w₁ = v₁ := Nat.mul_div_cancel' (Nat.gcd_dvd_left v₁ s_d)
  have hw₁_pos : 1 ≤ w₁ := by
    refine Nat.pos_of_ne_zero fun h0 => ?_; rw [h0, mul_zero] at hv₁_gw₁; omega
  have hcop_w₁_sdg : Nat.Coprime w₁ (s_d / g) := Nat.coprime_div_gcd_div_gcd hg_pos
  have hd_abs_eq : d.natAbs = s_d ^ 2 * (squarefreeCore d).natAbs := by
    have := congrArg Int.natAbs (mul_squarefreeCore_eq d).symm
    simpa [s_d, Int.natAbs_mul, Int.natAbs_pow] using this
  have hw₁_sq_dvd : w₁ ^ 2 ∣ (squarefreeCore d).natAbs * y₂p ^ 2 := by
    have h1 : (g * w₁) ^ 2 ∣ (g * (s_d / g)) ^ 2 * ((squarefreeCore d).natAbs * y₂p ^ 2) := by
      have hsd_eq : g * (s_d / g) = s_d := Nat.mul_div_cancel' hg_dvd_sd
      rw [hsd_eq, hv₁_gw₁]
      simpa [hd_abs_eq, mul_assoc] using hv₁_sq_dvd_dy2p
    rcases h1 with ⟨k, hk⟩
    have h2 : w₁ ^ 2 ∣ (s_d / g) ^ 2 * ((squarefreeCore d).natAbs * y₂p ^ 2) := by
      refine ⟨k, ?_⟩
      apply Nat.eq_of_mul_eq_mul_left (pow_pos hg_pos 2)
      calc g ^ 2 * ((s_d / g) ^ 2 * ((squarefreeCore d).natAbs * y₂p ^ 2))
          = (g * (s_d / g)) ^ 2 * ((squarefreeCore d).natAbs * y₂p ^ 2) := by ring
        _ = (g * w₁) ^ 2 * k := hk
        _ = g ^ 2 * (w₁ ^ 2 * k) := by ring
    exact (hcop_w₁_sdg.pow 2 2).dvd_of_dvd_mul_left h2
  have hw₁_dvd_y₂p : w₁ ∣ y₂p :=
    dvd_of_sq_dvd_squarefree_mul_sq (squarefree_natAbs_squarefreeCore hd) hw₁_sq_dvd
  set y₂ : ℕ := y₂p / w₁
  have hy₂p_w₁y₂ : w₁ * y₂ = y₂p := Nat.mul_div_cancel' hw₁_dvd_y₂p
  have hy₂_pos : 1 ≤ y₂ := by
    refine Nat.pos_of_ne_zero fun h0 => ?_; rw [h0, mul_zero] at hy₂p_w₁y₂; omega
  have hQ2_final : ((v₂ * y₁ ^ 2 : ℕ) : ℤ) * x₄ =
      y₃ ^ 2 - dEff d g * (y₀ : ℤ) ^ 4 * (y₂ : ℤ) ^ 2 := by
    have hv₁2_ne : ((v₁ : ℤ) ^ 2) ≠ 0 := by positivity
    apply mul_left_cancel₀ hv₁2_ne
    have h := hQ2_red1
    have hd_g := sq_g_mul_dEff hg_dvd_sd
    have hv₁_int : (v₁ : ℤ) = (g : ℤ) * (w₁ : ℤ) := by exact_mod_cast hv₁_gw₁.symm
    have htz₁_int : (tz₁ : ℤ) = (v₁ : ℤ) * (y₁ : ℤ) := by exact_mod_cast htz₁_v₁y₁.symm
    have hy₂p_int : (y₂p : ℤ) = (w₁ : ℤ) * (y₂ : ℤ) := by exact_mod_cast hy₂p_w₁y₂.symm
    rw [htz₁_int, ← hty₃_v₁y₃, hy₂p_int, ← hd_g] at h
    push_cast
    calc (v₁ : ℤ) ^ 2 * ((v₂ : ℤ) * (y₁ : ℤ) ^ 2 * x₄)
        = (v₂ : ℤ) * ((v₁ : ℤ) * (y₁ : ℤ)) ^ 2 * x₄ := by ring
      _ = ((v₁ : ℤ) * y₃) ^ 2 - (g : ℤ) ^ 2 * dEff d g * ((w₁ : ℤ) * (y₂ : ℤ)) ^ 2 * (y₀ : ℤ) ^ 4 := h
      _ = ((v₁ : ℤ) * y₃) ^ 2 - ((g : ℤ) * (w₁ : ℤ)) ^ 2 * dEff d g * (y₀ : ℤ) ^ 4 * (y₂ : ℤ) ^ 2 := by ring
      _ = (v₁ : ℤ) ^ 2 * (y₃ ^ 2 - dEff d g * (y₀ : ℤ) ^ 4 * (y₂ : ℤ) ^ 2) := by
          rw [← hv₁_int]; ring
  set t : TorsorTuple := (g, w₁, v₂, y₁, y₂, y₀, y₃, ε₂)
  have hdvd_x4 : (torsorX4Den t : ℤ) ∣ torsorX4Num d t :=
    ⟨x₄, by simpa [t, torsorX4Den, torsorX4Num] using hQ2_final.symm⟩
  have hx4_rec : torsorX4 d t = x₄ := by
    unfold torsorX4
    have hden_ne : (torsorX4Den t : ℤ) ≠ 0 := by
      dsimp [t, torsorX4Den]; positivity
    have hnum_eq : torsorX4Num d t = (torsorX4Den t : ℤ) * x₄ := by
      simpa [t, torsorX4Den, torsorX4Num] using hQ2_final.symm
    rw [hnum_eq, Int.mul_ediv_cancel_left _ hden_ne]
  have hcop_y₀_full : Nat.Coprime y₀ (g * w₁ * v₂ * y₁) := by
    have heq_z1 : g * w₁ * v₂ * y₁ = z₁ := by
      calc g * w₁ * v₂ * y₁ = v₂ * ((g * w₁) * y₁) := by ring
        _ = v₂ * (v₁ * y₁) := by rw [hv₁_gw₁]
        _ = v₂ * tz₁ := by rw [htz₁_v₁y₁]
        _ = z₁ := hz₁_v₂tz₁
    rwa [heq_z1]
  have hcop_x4_full : Nat.Coprime (torsorX4 d t).natAbs (v₂ * w₁ * y₂) := by
    rw [hx4_rec, show v₂ * w₁ * y₂ = v₂ * (w₁ * y₂) by ring, hy₂p_w₁y₂]
    exact hcop_x4_vy2p
  have ht_valid : IsValidTorsor d t :=
    ⟨hg_pos, hg_dvd_sd, hw₁_pos, hcop_w₁_sdg, hv₂_pos, hsf_v₂, hy₁_pos, hy₂_pos, hy₀_pos,
      hε₂_cases, hcop_y₀_full, hcop_y₁y₃, hdvd_x4, hcop_x4_full⟩
  refine ⟨t, ht_valid, ?_⟩
  dsimp only [t, torsorToInt5]
  rw [hx4_rec]
  have e0 : ((v₂ * (w₁ * y₂) ^ 2 * y₀ ^ 2 : ℕ) : ℤ) = x₀ := by
    rw [hy₂p_w₁y₂, hM_eq, ← hn₀_M, ← hx₀_eq]
  have e1 : ((g ^ 2 * w₁ ^ 4 * v₂ ^ 3 * y₁ ^ 2 * y₂ ^ 2 : ℕ) : ℤ) = x₁ := by
    have : g ^ 2 * w₁ ^ 4 * v₂ ^ 3 * y₁ ^ 2 * y₂ ^ 2 =
        (v₂ * (w₁ * y₂) ^ 2) * (v₂ * ((g * w₁) * y₁)) ^ 2 := by ring
    rw [this, hy₂p_w₁y₂, hM_eq, hv₁_gw₁, htz₁_v₁y₁, hz₁_v₂tz₁, ← hn₁_M, ← hx₁_eq]
  have e2 : ε₂ * ((g * w₁ ^ 3 * v₂ ^ 2 * y₁ * y₂ ^ 2 * y₀ : ℕ) : ℤ) = x₂ := by
    have : g * w₁ ^ 3 * v₂ ^ 2 * y₁ * y₂ ^ 2 * y₀ =
        (v₂ * (w₁ * y₂) ^ 2) * y₀ * (v₂ * ((g * w₁) * y₁)) := by ring
    rw [this, hy₂p_w₁y₂, hM_eq, hv₁_gw₁, htz₁_v₁y₁, hz₁_v₂tz₁, ← hn₂_M, ← hx₂_eq]
  have e3 : ((g * w₁ ^ 2 * v₂ * y₂ : ℕ) : ℤ) * y₃ = x₃ := by
    have : ((g * w₁ ^ 2 * v₂ * y₂ : ℕ) : ℤ) * y₃ =
        ((v₂ * (w₁ * y₂) : ℕ) : ℤ) * (((g * w₁ : ℕ) : ℤ) * y₃) := by push_cast; ring
    rw [this, hy₂p_w₁y₂, show (g * w₁ : ℕ) = v₁ from hv₁_gw₁, hty₃_v₁y₃, ← hx₃_eq]
  rw [e0, e1, e2, e3]

lemma mem_torsorPoints {d : ℤ} {B : ℝ} {t : TorsorTuple} :
    t ∈ torsorPoints d B ↔
      (0 ≤ B ∧ IsValidTorsor d t ∧ (int5Max (torsorToInt5 d t) : ℝ) ≤ B) := by
  unfold torsorPoints
  split_ifs with hB
  · constructor
    · intro h; exact False.elim (Finset.notMem_empty t h)
    · rintro ⟨h0, _⟩; linarith
  · have hB0 : 0 ≤ B := not_lt.mp hB
    rw [Finset.mem_filter]
    constructor
    · rintro ⟨_, ht, hmax⟩; exact ⟨hB0, ht, hmax⟩
    · rintro ⟨_, ht, hmax⟩
      refine ⟨?_, ht, hmax⟩
      set N : ℕ := Nat.floor (max 0 B)
      set Z : Int5 := torsorToInt5 d t
      have hmax_N : int5Max Z ≤ N := by
        dsimp [N, Z]; rw [max_eq_right hB0]; exact Nat.le_floor hmax
      have hcoord_le : ∀ i : Fin 5, (int5Coord Z i).natAbs ≤ N := fun i =>
        le_trans (Finset.le_sup (f := fun j : Fin 5 => (int5Coord Z j).natAbs) (Finset.mem_univ i)) hmax_N
      rcases t with ⟨g, w₁, v₂, y₁, y₂, y₀, y₃, ε₂⟩
      rcases ht with ⟨hg1, hg_dvd, hw1, _, hv2, _, hy1, hy2, hy0, hε2, _, _, _, _⟩
      have hg_le : g ≤ squarePart d := Nat.le_of_dvd (squarePart_pos d) hg_dvd
      have hx0_le : v₂ * (w₁ * y₂) ^ 2 * y₀ ^ 2 ≤ N := by
        have h := hcoord_le 0
        dsimp only [Z, torsorToInt5, int5Coord] at h
        rwa [Int.natAbs_natCast] at h
      have hx1_le : g ^ 2 * w₁ ^ 4 * v₂ ^ 3 * y₁ ^ 2 * y₂ ^ 2 ≤ N := by
        have h := hcoord_le 1
        dsimp only [Z, torsorToInt5, int5Coord] at h
        rwa [Int.natAbs_natCast] at h
      have hx3_le : (g * w₁ ^ 2 * v₂ * y₂) * y₃.natAbs ≤ N := by
        have h := hcoord_le 3
        dsimp only [Z, torsorToInt5, int5Coord] at h
        rwa [Int.natAbs_mul, Int.natAbs_natCast] at h
      have hw1_le : w₁ ≤ N := by
        have hpos : 0 < g ^ 2 * w₁ ^ 3 * v₂ ^ 3 * y₁ ^ 2 * y₂ ^ 2 := by positivity
        have h1 : w₁ ≤ w₁ * (g ^ 2 * w₁ ^ 3 * v₂ ^ 3 * y₁ ^ 2 * y₂ ^ 2) :=
          Nat.le_mul_of_pos_right w₁ hpos
        exact le_trans (by convert h1 using 1; ring) hx1_le
      have hv2_le : v₂ ≤ N := by
        have hpos : 0 < g ^ 2 * w₁ ^ 4 * v₂ ^ 2 * y₁ ^ 2 * y₂ ^ 2 := by positivity
        have h1 : v₂ ≤ v₂ * (g ^ 2 * w₁ ^ 4 * v₂ ^ 2 * y₁ ^ 2 * y₂ ^ 2) :=
          Nat.le_mul_of_pos_right v₂ hpos
        exact le_trans (by convert h1 using 1; ring) hx1_le
      have hy1_le : y₁ ≤ N := by
        have hpos : 0 < g ^ 2 * w₁ ^ 4 * v₂ ^ 3 * y₁ * y₂ ^ 2 := by positivity
        have h1 : y₁ ≤ y₁ * (g ^ 2 * w₁ ^ 4 * v₂ ^ 3 * y₁ * y₂ ^ 2) :=
          Nat.le_mul_of_pos_right y₁ hpos
        exact le_trans (by convert h1 using 1; ring) hx1_le
      have hy2_le : y₂ ≤ N := by
        have hpos : 0 < g ^ 2 * w₁ ^ 4 * v₂ ^ 3 * y₁ ^ 2 * y₂ := by positivity
        have h1 : y₂ ≤ y₂ * (g ^ 2 * w₁ ^ 4 * v₂ ^ 3 * y₁ ^ 2 * y₂) :=
          Nat.le_mul_of_pos_right y₂ hpos
        exact le_trans (by convert h1 using 1; ring) hx1_le
      have hy0_le : y₀ ≤ N := by
        have hpos : 0 < v₂ * (w₁ * y₂) ^ 2 * y₀ := by positivity
        have h1 : y₀ ≤ y₀ * (v₂ * (w₁ * y₂) ^ 2 * y₀) :=
          Nat.le_mul_of_pos_right y₀ hpos
        exact le_trans (by convert h1 using 1; ring) hx0_le
      have hy3_le : y₃.natAbs ≤ N := by
        have hpos : 0 < g * w₁ ^ 2 * v₂ * y₂ := by positivity
        exact le_trans (Nat.le_mul_of_pos_left y₃.natAbs hpos) hx3_le
      have hy3_mem : -(N : ℤ) ≤ y₃ ∧ y₃ ≤ (N : ℤ) :=
        abs_le.mp (by rw [← Int.natCast_natAbs]; exact_mod_cast hy3_le)
      unfold torsorBox
      simp only [Finset.mem_product, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨⟨hg1, hg_le⟩, ⟨hw1, hw1_le⟩, ⟨hv2, hv2_le⟩, ⟨hy1, hy1_le⟩, ⟨hy2, hy2_le⟩,
        ⟨hy0, hy0_le⟩, hy3_mem, hε2.symm⟩

/-- `interiorPoints d B` is the exact `Finset.image` of `torsorPoints d B` under `torsorToInt5 d`. -/
theorem interiorPoints_eq_image {d : ℤ} (hd : d ≠ 0) (B : ℝ) :
    interiorPoints d B = (torsorPoints d B).image (torsorToInt5 d) := by
  ext z
  simp only [interiorPoints, Finset.mem_filter, mem_primPoints, Finset.mem_image, mem_torsorPoints]
  constructor
  · rintro ⟨⟨hB0, hz, hmax⟩, hx0_pos⟩
    rcases exists_validTorsor_of_interior hd hz hx0_pos with ⟨t, ht, rfl⟩
    exact ⟨t, ⟨hB0, ht, hmax⟩, rfl⟩
  · rintro ⟨t, ⟨hB0, ht, hmax⟩, rfl⟩
    rcases torsorToInt5_isPrim_and_x0_pos ht with ⟨hz, hx0_pos⟩
    exact ⟨⟨hB0, hz, hmax⟩, hx0_pos⟩

/-- **Main Bijection Theorem of `Torsor.lean`**:
For every `d ≠ 0` (in particular for every non-square `d`) and all `B : ℝ`,
`#(interiorPoints d B) = #(torsorPoints d B)`. -/
theorem card_interiorPoints_eq_card_torsorPoints {d : ℤ} (hd : d ≠ 0) (B : ℝ) :
    (interiorPoints d B).card = (torsorPoints d B).card := by
  rw [interiorPoints_eq_image hd B]
  apply Finset.card_image_of_injOn
  intro t₁ ht₁ t₂ ht₂ heq
  exact torsorToInt5_injective (mem_torsorPoints.mp ht₁).2.1 (mem_torsorPoints.mp ht₂).2.1 heq

end QuarticDelPezzoD4Manin

end
