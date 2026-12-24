module

public import TruthMines.MultiplicativeBsdRegulator.VeluQuotientAndOpenImage

/-!
# Witnessed Algebraic Kernel Certificates for Rational CM `j`-Invariants (`Δ ∈ {-7, …, -67}`)

Defines `OddVeluKernelCert`, `nonAutRationalCmJFinset`, and `rationalCmJFinset`, and provides
purely algebraic (`ring` / `linear_combination`, zero `native_decide`) kernel certificates for the
first 10 non-automorphism rational CM `j`-invariants (`q_norm ∈ {3, 5, 7, 11, 17}`). The degree-`41`
Heegner endomorphism certificate for `j = -262537412640768000` (`Δ = -163`) is assembled in
`HeegnerKernelCert163.lean`.
-/

@[expose] public section

noncomputable section

open Polynomial WeierstrassCurve WeierstrassCurve.Affine
open TruthMines.Core.NumberTheory.EllipticArithmetic
open TruthMines.MultiplicativeBsdRegulator

namespace TruthMines.AllRationalCmBsdRegulator

/-- The 11 rational CM `j`-invariants with `Aut_{K̄}(E) = {±1}`. -/
def nonAutRationalCmJFinset : Finset ℚ :=
  {-3375, 8000, -32768, 54000, 287496, -884736, -12288000, 16581375,
   -884736000, -147197952000, -262537412640768000}

/-- All 13 Baker–Heegner–Stark rational CM `j`-invariants over `ℚ`. -/
def rationalCmJFinset : Finset ℚ :=
  insert 0 (insert 1728 nonAutRationalCmJFinset)

/-- Bundled odd-prime-degree Vélu CM kernel certificate on `shortWeierstrassCurve A₀ B₀`. -/
structure OddVeluKernelCert where
  j_num : ℤ
  A₀ : ℤ
  B₀ : ℤ
  d_sq : ℤ
  t_tr : ℤ
  q_norm : ℕ
  m : ℕ
  u₀ : ℤ
  v₀ : ℤ
  gen_g : ℕ
  c₁_u : ℚ
  c₁_v : ℚ
  c₂_u : ℚ
  c₂_v : ℚ
  c₃_u : ℚ
  c₃_v : ℚ
  hPoly : ∀ {K : Type} [Field K], K → K[X]
  hEll : (shortWeierstrassCurve (A₀ : ℚ) (B₀ : ℚ)).IsElliptic
  hj : (shortWeierstrassCurve (A₀ : ℚ) (B₀ : ℚ)).j = (j_num : ℚ)
  hA_ne : A₀ ≠ 0
  hB_ne : B₀ ≠ 0
  hd_neg : d_sq < 0
  hq_prime : q_norm.Prime
  hq_eq : q_norm = 2 * m + 1
  hm_pos : 0 < m
  hΔ_neg : t_tr ^ 2 - 4 * (q_norm : ℤ) < 0
  hPoly_monic : ∀ {K : Type} [Field K] (s : K), (hPoly s).Monic
  hPoly_deg : ∀ {K : Type} [Field K] (s : K), (hPoly s).natDegree = m
  hPoly_map : ∀ {K L : Type} [Field K] [Field L] (f : K →+* L) (s : K),
    (hPoly s).map f = hPoly (f s)
  hPoly_top_coeffs : ∀ {K : Type} [Field K] [CharZero K] (s : K),
    (hPoly s).coeff (m - 1) = ((c₁_u : K) + (c₁_v : K) * s) ∧
    (if 2 ≤ m then (hPoly s).coeff (m - 2) else 0) = ((c₂_u : K) + (c₂_v : K) * s) ∧
    (if 3 ≤ m then (hPoly s).coeff (m - 3) else 0) = ((c₃_u : K) + (c₃_v : K) * s)
  hα_quad : ∀ {K : Type} [Field K] [CharZero K] {s : K}, s ^ 2 = (d_sq : K) →
    let α : K := ((u₀ : K) + (v₀ : K) * s) / 2
    α ^ 2 - (t_tr : K) * α + (q_norm : K) = 0 ∧ α ≠ 0
  hgen_cover : ∀ k : ℕ, 1 ≤ k → k ≤ m →
    ∃ r : ℕ, r < m ∧ (gen_g ^ r % q_norm = k ∨ (gen_g ^ r + k) % q_norm = 0)
  hVeluAB : ∀ {K : Type} [Field K] [CharZero K] {s : K}, s ^ 2 = (d_sq : K) →
    let α : K := ((u₀ : K) + (v₀ : K) * s) / 2
    let c₁ : K := (c₁_u : K) + (c₁_v : K) * s
    let c₂ : K := (c₂_u : K) + (c₂_v : K) * s
    let c₃ : K := (c₃_u : K) + (c₃_v : K) * s
    let p₁ : K := -c₁
    let p₂ : K := c₁ ^ 2 - 2 * c₂
    let p₃ : K := -c₁ ^ 3 + 3 * c₁ * c₂ - 3 * c₃
    (A₀ : K) - 5 * (6 * p₂ + 2 * (m : K) * (A₀ : K)) = α ^ 4 * (A₀ : K) ∧
      (B₀ : K) - 7 * (10 * p₃ + 6 * (A₀ : K) * p₁ + 4 * (m : K) * (B₀ : K)) =
        α ^ 6 * (B₀ : K)
  hPointOrderAndOrbit : ∀ {K : Type} [Field K] [CharZero K] [DecidableEq K]
    {s a b : K}, s ^ 2 = (d_sq : K) → (hPoly s).eval a = 0 →
    ∀ (hns : (shortWeierstrassCurve (A₀ : K) (B₀ : K)).toAffine.Nonsingular a b),
      b ≠ 0 ∧
      q_norm • Point.some a b hns = 0 ∧
      ∃ (x_g y_g : K) (hns_g : (shortWeierstrassCurve (A₀ : K) (B₀ : K)).toAffine.Nonsingular x_g y_g),
        gen_g • Point.some a b hns = Point.some x_g y_g hns_g ∧
        (hPoly s).eval x_g = 0

section PointStepHelpers

variable {K : Type} [Field K] [CharZero K] [DecidableEq K]

theorem short_double_step {A B : K}
    {j t : ℕ} (ht : t = j + j) {a b x_j y_j yinv_j l x_2j y_2j : K}
    {P : (shortWeierstrassCurve A B).toAffine.Point}
    (hns : (shortWeierstrassCurve A B).toAffine.Nonsingular a b)
    (hns_j : (shortWeierstrassCurve A B).toAffine.Nonsingular x_j (b * y_j))
    (hPj : j • P = Point.some x_j (b * y_j) hns_j)
    (hb : b ≠ 0)
    (hyinv : yinv_j * y_j = 1)
    (hl : 2 * (a ^ 3 + A * a + B) * y_j * l = 3 * x_j ^ 2 + A)
    (hx_2j : x_2j = (a ^ 3 + A * a + B) * l ^ 2 - 2 * x_j)
    (hy_2j : y_2j = -l * (x_2j - x_j) - y_j) :
    ∃ hns_2j : (shortWeierstrassCurve A B).toAffine.Nonsingular x_2j (b * y_2j),
      t • P = Point.some x_2j (b * y_2j) hns_2j := by
  have hc : b ^ 2 = a ^ 3 + A * a + B := shortCurve_eq_of_affine hns.1
  have hyj_ne : y_j ≠ 0 := fun h0 ↦ one_ne_zero (by rw [← hyinv, h0, mul_zero])
  have hby_ne : b * y_j ≠ 0 := mul_ne_zero hb hyj_ne
  have hy_neg : b * y_j ≠ (shortWeierstrassCurve A B).toAffine.negY x_j (b * y_j) := by
    simp only [Affine.negY, shortWeierstrassCurve]
    intro heq
    have h2 : (2 : K) * (b * y_j) = 0 := by linear_combination heq
    exact hby_ne ((mul_eq_zero.mp h2).resolve_left two_ne_zero)
  have hsl : (shortWeierstrassCurve A B).toAffine.slope x_j x_j (b * y_j) (b * y_j) =
      b * l := by
    rw [Affine.slope_of_Y_ne rfl hy_neg]
    simp only [Affine.negY, shortWeierstrassCurve]
    have h2by : (2 : K) * (b * y_j) ≠ 0 := mul_ne_zero two_ne_zero hby_ne
    have hden : b * y_j - (-(b * y_j) - 0 * x_j - 0) = 2 * (b * y_j) := by ring
    rw [hden, div_eq_iff h2by]
    linear_combination -hl - (2 * y_j * l) * hc
  have haddX : (shortWeierstrassCurve A B).toAffine.addX x_j x_j
      ((shortWeierstrassCurve A B).toAffine.slope x_j x_j (b * y_j) (b * y_j)) = x_2j := by
    rw [hsl, Affine.addX]
    dsimp [shortWeierstrassCurve]
    linear_combination l ^ 2 * hc - hx_2j
  have haddY : (shortWeierstrassCurve A B).toAffine.addY x_j x_j (b * y_j)
      ((shortWeierstrassCurve A B).toAffine.slope x_j x_j (b * y_j) (b * y_j)) =
        b * y_2j := by
    rw [Affine.addY, Affine.negAddY, haddX, hsl, Affine.negY]
    dsimp [shortWeierstrassCurve]
    linear_combination -b * hy_2j
  rcases hsum : Point.some x_j (b * y_j) hns_j + Point.some x_j (b * y_j) hns_j with _ | ⟨x', y', hns'⟩
  · rw [Point.add_self_of_Y_ne hy_neg] at hsum; nomatch hsum
  · rw [Point.add_self_of_Y_ne hy_neg, Point.some.injEq] at hsum
    have hx_eq : x' = x_2j := hsum.1.symm.trans haddX
    have hy_eq : y' = b * y_2j := hsum.2.symm.trans haddY
    subst hx_eq; subst hy_eq
    refine ⟨hns', ?_⟩
    rw [ht, add_nsmul, hPj, Point.add_self_of_Y_ne hy_neg]
    congr 1

theorem short_add_step {A B : K}
    {j k t : ℕ} (ht : t = j + k) {a b x_j y_j x_k y_k inv_jk l x_jk y_jk : K}
    {P : (shortWeierstrassCurve A B).toAffine.Point}
    (hns : (shortWeierstrassCurve A B).toAffine.Nonsingular a b)
    (hns_j : (shortWeierstrassCurve A B).toAffine.Nonsingular x_j (b * y_j))
    (hns_k : (shortWeierstrassCurve A B).toAffine.Nonsingular x_k (b * y_k))
    (hPj : j • P = Point.some x_j (b * y_j) hns_j)
    (hPk : k • P = Point.some x_k (b * y_k) hns_k)
    (hinv : inv_jk * (x_j - x_k) = 1)
    (hl : l * (x_j - x_k) = y_j - y_k)
    (hx_jk : x_jk = (a ^ 3 + A * a + B) * l ^ 2 - x_j - x_k)
    (hy_jk : y_jk = -l * (x_jk - x_k) - y_k) :
    ∃ hns_jk : (shortWeierstrassCurve A B).toAffine.Nonsingular x_jk (b * y_jk),
      t • P = Point.some x_jk (b * y_jk) hns_jk := by
  have hc : b ^ 2 = a ^ 3 + A * a + B := shortCurve_eq_of_affine hns.1
  have hsub_ne : x_j - x_k ≠ 0 := fun h0 ↦ one_ne_zero (by rw [← hinv, h0, mul_zero])
  have hx_ne : x_j ≠ x_k := sub_ne_zero.mp hsub_ne
  have hnot_opp : ¬ (x_j = x_k ∧ b * y_j = (shortWeierstrassCurve A B).toAffine.negY x_k (b * y_k)) :=
    fun h ↦ hx_ne h.1
  have hsl : (shortWeierstrassCurve A B).toAffine.slope x_j x_k (b * y_j) (b * y_k) =
      b * l := by
    rw [Affine.slope_of_X_ne hx_ne, div_eq_iff hsub_ne]
    linear_combination -b * hl
  have haddX : (shortWeierstrassCurve A B).toAffine.addX x_j x_k
      ((shortWeierstrassCurve A B).toAffine.slope x_j x_k (b * y_j) (b * y_k)) = x_jk := by
    rw [hsl, Affine.addX]
    dsimp [shortWeierstrassCurve]
    linear_combination l ^ 2 * hc - hx_jk
  have haddY : (shortWeierstrassCurve A B).toAffine.addY x_j x_k (b * y_j)
      ((shortWeierstrassCurve A B).toAffine.slope x_j x_k (b * y_j) (b * y_k)) =
        b * y_jk := by
    rw [Affine.addY, Affine.negAddY, haddX, hsl, Affine.negY]
    dsimp [shortWeierstrassCurve]
    linear_combination b * hl - b * hy_jk
  have hpt := Point.add_some hnot_opp (h₁ := hns_j) (h₂ := hns_k)
  rcases hsum : Point.some x_j (b * y_j) hns_j + Point.some x_k (b * y_k) hns_k with _ | ⟨x', y', hns'⟩
  · rw [hpt] at hsum; nomatch hsum
  · rw [hpt, Point.some.injEq] at hsum
    have hx_eq : x' = x_jk := hsum.1.symm.trans haddX
    have hy_eq : y' = b * y_jk := hsum.2.symm.trans haddY
    subst hx_eq; subst hy_eq
    refine ⟨hns', ?_⟩
    rw [ht, add_nsmul, hPj, hPk, hpt]
    congr 1

omit [CharZero K] in
theorem short_close_odd_order {A B : K} {m m1 q : ℕ} (hq : q = m1 + m)
    {x_m y_m : K} {P : (shortWeierstrassCurve A B).toAffine.Point}
    {b : K}
    (hns_m : (shortWeierstrassCurve A B).toAffine.Nonsingular x_m (b * y_m))
    (hns_m1 : (shortWeierstrassCurve A B).toAffine.Nonsingular x_m (b * (-y_m)))
    (hmP : m • P = Point.some x_m (b * y_m) hns_m)
    (hm1P : m1 • P = Point.some x_m (b * (-y_m)) hns_m1) :
    q • P = 0 := by
  rw [hq, add_nsmul, hm1P, hmP]
  have hneg : Point.some x_m (b * (-y_m)) hns_m1 = -Point.some x_m (b * y_m) hns_m := by
    rw [Point.neg_some]
    congr 1
    dsimp [Affine.negY, shortWeierstrassCurve]
    ring
  rw [hneg, neg_add_cancel]

omit [CharZero K] [DecidableEq K] in
theorem poly_monic_and_deg_of_add_lt {P Q : K[X]} {m : ℕ} (_hm : 0 < m)
    (hP_monic : P.Monic) (hP_deg : P.natDegree = m) (hQ_deg : Q.natDegree < m) :
    (P + Q).Monic ∧ (P + Q).natDegree = m := by
  have hlt : Q.degree < P.degree := by
    by_cases hQ0 : Q = 0
    · subst hQ0; rw [degree_zero, degree_eq_natDegree hP_monic.ne_zero, hP_deg]
      exact WithBot.bot_lt_coe m
    · rw [degree_eq_natDegree hQ0, degree_eq_natDegree hP_monic.ne_zero, hP_deg]
      exact WithBot.coe_lt_coe.mpr hQ_deg
  exact ⟨hP_monic.add_of_left hlt, (natDegree_add_eq_left_of_degree_lt hlt).trans hP_deg⟩

end PointStepHelpers

section Cert_neg7

def hPoly_neg7 {K : Type} [Field K] (s : K) : K[X] :=
  X ^ 5 + ((C ((-7 : K) + (2 : K) * s) * X ^ 4) + (C (42 : K) * X ^ 3) + (C ((98 : K) + (-140 : K) * s) * X ^ 2) + (C ((-1323 : K) + (784 : K) * s) * X) + C (((22295 : K) / (11 : K)) + ((-17346 : K) / (11 : K)) * s))

theorem isElliptic_neg7 : (shortWeierstrassCurve ((-35 : ℤ) : ℚ) ((98 : ℤ) : ℚ)).IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff]
  refine isUnit_iff_ne_zero.mpr ?_
  dsimp [shortWeierstrassCurve, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  norm_num

set_option maxHeartbeats 800000 in
theorem pointOrderAndOrbit_neg7
    {K : Type} [Field K] [CharZero K] [DecidableEq K]
    {s a b : K} (hs : s ^ 2 = ((-7 : ℤ) : K)) (ha : (hPoly_neg7 s).eval a = 0)
    (hns : (shortWeierstrassCurve ((-35 : ℤ) : K) ((98 : ℤ) : K)).toAffine.Nonsingular a b) :
    b ≠ 0 ∧
    (11 : ℕ) • Point.some a b hns = 0 ∧
    ∃ (x_g y_g : K) (hns_g : (shortWeierstrassCurve ((-35 : ℤ) : K) ((98 : ℤ) : K)).toAffine.Nonsingular x_g y_g),
      (2 : ℕ) • Point.some a b hns = Point.some x_g y_g hns_g ∧
      (hPoly_neg7 s).eval x_g = 0 := by
  let _ : (shortWeierstrassCurve (-35 : ℚ) (98 : ℚ)).IsElliptic := isElliptic_neg7
  have hs0 : s ^ 2 - (-7 : K) = 0 := by norm_num only [Int.cast_neg, Int.cast_ofNat] at hs; exact sub_eq_zero.mpr hs
  have ha0 : ((1 : K) / (11 : K)) * (((11 : K) * a ^ 5) + ((((22 : K) * s) + (-77 : K)) * a ^ 4) + ((462 : K) * a ^ 3) + ((((-1540 : K) * s) + (1078 : K)) * a ^ 2) + ((((8624 : K) * s) + (-14553 : K)) * a) + (((-17346 : K) * s) + (22295 : K))) = 0 := by
    have hev : (hPoly_neg7 s).eval a = ((1 : K) / (11 : K)) * (((11 : K) * a ^ 5) + ((((22 : K) * s) + (-77 : K)) * a ^ 4) + ((462 : K) * a ^ 3) + ((((-1540 : K) * s) + (1078 : K)) * a ^ 2) + ((((8624 : K) * s) + (-14553 : K)) * a) + (((-17346 : K) * s) + (22295 : K))) := by
      unfold hPoly_neg7; simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X]; ring
    exact hev.symm.trans ha
  have hcub_inv : (((1 : K) / (4917248 : K)) * (((((-22 : K) * s) + (77 : K)) * a ^ 4) + ((((154 : K) * s) + (308 : K)) * a ^ 3) + ((((434 : K) * s) + (4410 : K)) * a ^ 2) + ((((-11466 : K) * s) + (11564 : K)) * a) + (((-2156 : K) * s) + (49049 : K)))) * (a ^ 3 + (-35 : K) * a + (98 : K)) = 1 := by
    linear_combination (((1 : K) / (4917248 : K)) * (((((-22 : K) * s) + (77 : K)) * a ^ 2) + ((((-154 : K) * s) + (539 : K)) * a) + (((-28 : K) * s) + (98 : K)))) * ha0 + (((1 : K) / (13522432 : K)) * (((121 : K) * a ^ 6) + ((847 : K) * a ^ 5) + ((-8316 : K) * a ^ 4) + ((-11858 : K) * a ^ 3) + ((225841 : K) * a ^ 2) + ((-607453 : K) * a) + (-121422 : K))) * hs0
  have hcub_ne : a ^ 3 + (-35 : K) * a + (98 : K) ≠ 0 := fun h0 ↦
    one_ne_zero (by rw [← hcub_inv, h0, mul_zero])
  have hb : b ≠ 0 := by
    have hc : b ^ 2 = a ^ 3 + (-35 : K) * a + (98 : K) := by simpa using shortCurve_eq_of_affine hns.1
    intro hb0; rw [hb0, zero_pow (by norm_num)] at hc; exact hcub_ne hc.symm
  let x_1 : K := a
  let y_1 : K := 1
  have hns_1 : (shortWeierstrassCurve ((-35 : ℤ) : K) ((98 : ℤ) : K)).toAffine.Nonsingular x_1 (b * y_1) := by
    dsimp only [x_1, y_1]; simpa using hns
  have hP_1 : (1 : ℕ) • Point.some a b hns = Point.some x_1 (b * y_1) hns_1 := by
    dsimp only [x_1, y_1]; rw [one_nsmul]; congr 1; ring
  let x_2 : K := ((1 : K) / (1568 : K)) * (((((2 : K) * s) + (-7 : K)) * a ^ 4) + ((((-14 : K) * s) + (-28 : K)) * a ^ 3) + ((((-70 : K) * s) + (-294 : K)) * a ^ 2) + ((((1470 : K) * s) + (-980 : K)) * a) + (((-2156 : K) * s) + (3773 : K)))
  let y_2 : K := ((1 : K) / (12544 : K)) * (((((-12 : K) * s) + (9 : K)) * a ^ 4) + ((((66 : K) * s) + (154 : K)) * a ^ 3) + ((((-182 : K) * s) + (868 : K)) * a ^ 2) + ((((-3402 : K) * s) + (-9114 : K)) * a) + (((17738 : K) * s) + (44051 : K)))
  let yinv_2 : K := (1 : K)
  let l_2 : K := ((1 : K) / (351232 : K)) * (((((-58 : K) * s) + (203 : K)) * a ^ 4) + ((((658 : K) * s) + (-70 : K)) * a ^ 3) + ((((-658 : K) * s) + (8232 : K)) * a ^ 2) + ((((-34986 : K) * s) + (-19306 : K)) * a) + (((127204 : K) * s) + (3773 : K)))
  have hyinv_2 : yinv_2 * y_1 = 1 := by
    dsimp only [yinv_2, y_1]; ring
  have hl_2 : 2 * (a ^ 3 + ((-35 : ℤ) : K) * a + ((98 : ℤ) : K)) * y_1 * l_2 = 3 * x_1 ^ 2 + ((-35 : ℤ) : K) := by
    dsimp only [l_2, x_1, y_1]; norm_num only [Int.cast_neg, Int.cast_ofNat]; linear_combination (((1 : K) / (175616 : K)) * (((((-58 : K) * s) + (203 : K)) * a ^ 2) + ((((-154 : K) * s) + (539 : K)) * a) + (((1652 : K) * s) + (-5782 : K)))) * ha0 + (((1 : K) / (482944 : K)) * (((319 : K) * a ^ 6) + ((847 : K) * a ^ 5) + ((-31416 : K) * a ^ 4) + ((65758 : K) * a ^ 3) + ((716527 : K) * a ^ 2) + ((-4229533 : K) * a) + (7163898 : K))) * hs0
  have hx_2 : x_2 = (a ^ 3 + ((-35 : ℤ) : K) * a + ((98 : ℤ) : K)) * l_2 ^ 2 - 2 * x_1 := by
    dsimp only [l_2, x_1, x_2]; norm_num only [Int.cast_neg, Int.cast_ofNat]; linear_combination (((1 : K) / (17623416832 : K)) * (((((3364 : K) * s) + (-2523 : K)) * a ^ 6) + ((((-10730 : K) * s) + (-42833 : K)) * a ^ 5) + ((((-60732 : K) * s) + (-224644 : K)) * a ^ 4) + ((((1646428 : K) * s) + (3085726 : K)) * a ^ 3) + ((((-3874724 : K) * s) + (5099773 : K)) * a ^ 2) + ((((-29688610 : K) * s) + (-108902157 : K)) * a) + (((115770732 : K) * s) + (172690210 : K)))) * ha0 + (((1 : K) / (339250774016 : K)) * (((-9251 : K) * a ^ 11) + ((80388 : K) * a ^ 10) + ((-663663 : K) * a ^ 9) + ((-5628238 : K) * a ^ 8) + ((92517194 : K) * a ^ 7) + ((-167389488 : K) * a ^ 6) + ((-3405142790 : K) * a ^ 5) + ((19697948060 : K) * a ^ 4) + ((28124336793 : K) * a ^ 3) + ((-499009712516 : K) * a ^ 2) + ((1307726635957 : K) * a) + (-846462672286 : K))) * hs0
  have hy_2 : y_2 = -l_2 * (x_2 - x_1) - y_1 := by
    dsimp only [l_2, x_1, y_1, x_2, y_2]; linear_combination (((1 : K) / (78675968 : K)) * (((((116 : K) * s) + (-87 : K)) * a ^ 3) + ((((134 : K) * s) + (-1855 : K)) * a ^ 2) + ((((700 : K) * s) + (-17465 : K)) * a) + (((63098 : K) * s) + (-32193 : K)))) * ha0 + (((1 : K) / (1514512384 : K)) * (((-319 : K) * a ^ 8) + ((1386 : K) * a ^ 7) + ((-22946 : K) * a ^ 6) + ((-242550 : K) * a ^ 5) + ((1358280 : K) * a ^ 4) + ((-1338386 : K) * a ^ 3) + ((1535954 : K) * a ^ 2) + ((-209372002 : K) * a) + (1161178823 : K))) * hs0
  obtain ⟨hns_2, hP_2⟩ := short_double_step (by decide : 2 = 1 + 1) hns hns_1 hP_1 hb hyinv_2 hl_2 hx_2 hy_2
  let x_3 : K := ((1 : K) / (3136 : K)) * (((((-6 : K) * s) + (21 : K)) * a ^ 4) + ((((70 : K) * s) + (-14 : K)) * a ^ 3) + ((((-14 : K) * s) + (588 : K)) * a ^ 2) + ((((-4606 : K) * s) + (-3234 : K)) * a) + (((13132 : K) * s) + (3087 : K)))
  let y_3 : K := ((1 : K) / (25088 : K)) * (((((17 : K) * s) + (-43 : K)) * a ^ 4) + ((((-108 : K) * s) + (-84 : K)) * a ^ 3) + ((((14 : K) * s) + (-2898 : K)) * a ^ 2) + ((((8484 : K) * s) + (3724 : K)) * a) + (((-31703 : K) * s) + (29253 : K)))
  let inv_3 : K := ((1 : K) / (702464 : K)) * (((((51 : K) * s) + (-63 : K)) * a ^ 4) + ((((-420 : K) * s) + (-532 : K)) * a ^ 3) + ((((1050 : K) * s) + (-2058 : K)) * a ^ 2) + ((((14700 : K) * s) + (44492 : K)) * a) + (((-64533 : K) * s) + (-145775 : K)))
  let l_3 : K := ((1 : K) / (50176 : K)) * (((((1 : K) * s) + (-20 : K)) * a ^ 4) + ((((-34 : K) * s) + (86 : K)) * a ^ 3) + ((((-56 : K) * s) + (-882 : K)) * a ^ 2) + ((((2898 : K) * s) + (-3598 : K)) * a) + (((-8953 : K) * s) + (20286 : K)))
  have hinv_3 : inv_3 * (x_2 - x_1) = 1 := by
    dsimp only [inv_3, x_2, x_1]; linear_combination (((1 : K) / (157351936 : K)) * (((((-69 : K) * s) + (-39 : K)) * a ^ 3) + ((((-215 : K) * s) + (1099 : K)) * a ^ 2) + ((((-1211 : K) * s) + (8743 : K)) * a) + (((-26537 : K) * s) + (-40523 : K)))) * ha0 + (((1 : K) / (6058049536 : K)) * (((561 : K) * a ^ 8) + ((-3234 : K) * a ^ 7) + ((40810 : K) * a ^ 6) + ((376222 : K) * a ^ 5) + ((-3279276 : K) * a ^ 4) + ((8552362 : K) * a ^ 3) + ((11709334 : K) * a ^ 2) + ((31409882 : K) * a) + (-845855493 : K))) * hs0
  have hl_3 : l_3 * (x_2 - x_1) = y_2 - y_1 := by
    dsimp only [l_3, x_2, x_1, y_2, y_1]; norm_num only [Int.cast_neg, Int.cast_ofNat]; linear_combination (((1 : K) / (78675968 : K)) * (((((-47 : K) * s) + (126 : K)) * a ^ 3) + ((((81 : K) * s) + (756 : K)) * a ^ 2) + ((((511 : K) * s) + (8722 : K)) * a) + (((-36561 : K) * s) + (72716 : K)))) * ha0 + (((1 : K) / (432717824 : K)) * (((11 : K) * a ^ 8) + ((66 : K) * a ^ 7) + ((726 : K) * a ^ 6) + ((15554 : K) * a ^ 5) + ((80388 : K) * a ^ 4) + ((-839370 : K) * a ^ 3) + ((-2111606 : K) * a ^ 2) + ((55333446 : K) * a) + (-210928879 : K))) * hs0
  have hx_3 : x_3 = (a ^ 3 + ((-35 : ℤ) : K) * a + ((98 : ℤ) : K)) * l_3 ^ 2 - x_2 - x_1 := by
    dsimp only [l_3, x_2, x_1, x_3]; norm_num only [Int.cast_neg, Int.cast_ofNat]; linear_combination (((1 : K) / (2517630976 : K)) * (((((40 : K) * s) + (-393 : K)) * a ^ 6) + ((((-466 : K) * s) + (773 : K)) * a ^ 5) + ((((-2516 : K) * s) + (-6220 : K)) * a ^ 4) + ((((85772 : K) * s) + (-179158 : K)) * a ^ 3) + ((((560 : K) * s) + (986335 : K)) * a ^ 2) + ((((-2510858 : K) * s) + (2394385 : K)) * a) + (((5720652 : K) * s) + (-19711818 : K)))) * ha0 + (((1 : K) / (27693940736 : K)) * (((-11 : K) * a ^ 11) + ((-132 : K) * a ^ 10) + ((-847 : K) * a ^ 9) + ((-15950 : K) * a ^ 8) + ((-144166 : K) * a ^ 7) + ((271264 : K) * a ^ 6) + ((5620762 : K) * a ^ 5) + ((260092 : K) * a ^ 4) + ((47573169 : K) * a ^ 3) + ((360466932 : K) * a ^ 2) + ((-6088973387 : K) * a) + (12822036290 : K))) * hs0
  have hy_3 : y_3 = -l_3 * (x_3 - x_1) - y_1 := by
    dsimp only [l_3, x_1, y_1, x_3, y_3]; linear_combination (((1 : K) / (157351936 : K)) * (((((141 : K) * s) + (-378 : K)) * a ^ 3) + ((((-901 : K) * s) + (-504 : K)) * a ^ 2) + ((((259 : K) * s) + (-17346 : K)) * a) + (((93653 : K) * s) + (95060 : K)))) * ha0 + (((1 : K) / (865435648 : K)) * (((-33 : K) * a ^ 8) + ((-44 : K) * a ^ 7) + ((-1408 : K) * a ^ 6) + ((-34188 : K) * a ^ 5) + ((17094 : K) * a ^ 4) + ((600348 : K) * a ^ 3) + ((-13588680 : K) * a ^ 2) + ((34531868 : K) * a) + (165613091 : K))) * hs0
  obtain ⟨hns_3, hP_3⟩ := short_add_step (by decide : 3 = 2 + 1) hns hns_2 hns_1 hP_2 hP_1 hinv_3 hl_3 hx_3 hy_3
  let x_5 : K := ((1 : K) / (6272 : K)) * (((((23 : K) * s) + (35 : K)) * a ^ 4) + ((((-28 : K) * s) + (-364 : K)) * a ^ 3) + ((((1050 : K) * s) + (98 : K)) * a ^ 2) + ((((196 : K) * s) + (27636 : K)) * a) + (((-14553 : K) * s) + (-64141 : K)))
  let y_5 : K := ((1 : K) / (12544 : K)) * (((((13 : K) * s) + (81 : K)) * a ^ 4) + ((((82 : K) * s) + (-518 : K)) * a ^ 3) + ((((924 : K) * s) + (2156 : K)) * a ^ 2) + ((((-8386 : K) * s) + (27734 : K)) * a) + (((18375 : K) * s) + (-133133 : K)))
  let inv_5 : K := ((1 : K) / (175616 : K)) * (((((-6 : K) * s) + (21 : K)) * a ^ 4) + ((((56 : K) * s) + (-42 : K)) * a ^ 3) + ((((-28 : K) * s) + (1176 : K)) * a ^ 2) + ((((-3528 : K) * s) + (490 : K)) * a) + (((13426 : K) * s) + (-9261 : K)))
  let l_5 : K := ((1 : K) / (351232 : K)) * (((((-20 : K) * s) + (-161 : K)) * a ^ 4) + ((((-238 : K) * s) + (602 : K)) * a ^ 3) + ((((-2422 : K) * s) + (-3920 : K)) * a ^ 2) + ((((11270 : K) * s) + (-47530 : K)) * a) + (((-11662 : K) * s) + (101185 : K)))
  have hinv_5 : inv_5 * (x_3 - x_2) = 1 := by
    dsimp only [inv_5, x_3, x_2]; linear_combination (((1 : K) / (78675968 : K)) * (((((-60 : K) * s) + (45 : K)) * a ^ 3) + ((((88 : K) * s) + (539 : K)) * a ^ 2) + ((((-644 : K) * s) + (7259 : K)) * a) + (((-25480 : K) * s) + (-12691 : K)))) * ha0 + (((1 : K) / (1514512384 : K)) * (((165 : K) * a ^ 8) + ((-847 : K) * a ^ 7) + ((10395 : K) * a ^ 6) + ((96481 : K) * a ^ 5) + ((-655963 : K) * a ^ 4) + ((778267 : K) * a ^ 3) + ((20242145 : K) * a ^ 2) + ((-82856109 : K) * a) + (-129399494 : K))) * hs0
  have hl_5 : l_5 * (x_3 - x_2) = y_3 - y_2 := by
    dsimp only [l_5, x_3, x_2, y_3, y_2]; norm_num only [Int.cast_neg, Int.cast_ofNat]; linear_combination (((1 : K) / (157351936 : K)) * (((((130 : K) * s) + (-1005 : K)) * a ^ 3) + ((((-1504 : K) * s) + (-3591 : K)) * a ^ 2) + ((((-14574 : K) * s) + (-45395 : K)) * a) + (((101388 : K) * s) + (-301497 : K)))) * ha0 + (((1 : K) / (1514512384 : K)) * (((275 : K) * a ^ 8) + ((-1925 : K) * a ^ 7) + ((26719 : K) * a ^ 6) + ((140679 : K) * a ^ 5) + ((-1710247 : K) * a ^ 4) + ((13486417 : K) * a ^ 3) + ((46720373 : K) * a ^ 2) + ((-594955795 : K) * a) + (1259122816 : K))) * hs0
  have hx_5 : x_5 = (a ^ 3 + ((-35 : ℤ) : K) * a + ((98 : ℤ) : K)) * l_5 ^ 2 - x_3 - x_2 := by
    dsimp only [l_5, x_3, x_2, x_5]; norm_num only [Int.cast_neg, Int.cast_ofNat]; linear_combination (((1 : K) / (17623416832 : K)) * (((((-920 : K) * s) + (-3303 : K)) * a ^ 6) + ((((-7342 : K) * s) + (1211 : K)) * a ^ 5) + ((((-75852 : K) * s) + (81452 : K)) * a ^ 4) + ((((-188300 : K) * s) + (-1753514 : K)) * a ^ 3) + ((((2309664 : K) * s) + (-2674959 : K)) * a ^ 2) + ((((-117110 : K) * s) + (32744495 : K)) * a) + (((-14429324 : K) * s) + (-44999542 : K)))) * ha0 + (((1 : K) / (84812693504 : K)) * (((-275 : K) * a ^ 11) + ((2310 : K) * a ^ 10) + ((-25256 : K) * a ^ 9) + ((-170324 : K) * a ^ 8) + ((2724106 : K) * a ^ 7) + ((-12350744 : K) * a ^ 6) + ((-45435152 : K) * a ^ 5) + ((765294740 : K) * a ^ 4) + ((-2596074047 : K) * a ^ 3) + ((-10440810926 : K) * a ^ 2) + ((74535952512 : K) * a) + (-118665487360 : K))) * hs0
  have hy_5 : y_5 = -l_5 * (x_5 - x_2) - y_2 := by
    dsimp only [l_5, x_2, y_2, x_5, y_5]; linear_combination (((1 : K) / (314703872 : K)) * (((((-525 : K) * s) + (-1149 : K)) * a ^ 3) + ((((-2153 : K) * s) + (-49 : K)) * a ^ 2) + ((((-46375 : K) * s) + (1113 : K)) * a) + (((-163107 : K) * s) + (-813547 : K)))) * ha0 + (((1 : K) / (6058049536 : K)) * (((-825 : K) * a ^ 8) + ((8855 : K) * a ^ 7) + ((-108493 : K) * a ^ 6) + ((91091 : K) * a ^ 5) + ((3975125 : K) * a ^ 4) + ((-26363323 : K) * a ^ 3) + ((15637713 : K) * a ^ 2) + ((1052408721 : K) * a) + (-4761048544 : K))) * hs0
  obtain ⟨hns_5, hP_5⟩ := short_add_step (by decide : 5 = 3 + 2) hns hns_3 hns_2 hP_3 hP_2 hinv_5 hl_5 hx_5 hy_5
  let inv_6 : K := ((1 : K) / (175616 : K)) * (((((-10 : K) * s) + (-42 : K)) * a ^ 4) + ((((-63 : K) * s) + (259 : K)) * a ^ 3) + ((((-623 : K) * s) + (-245 : K)) * a ^ 2) + ((((2499 : K) * s) + (-16023 : K)) * a) + (((-6027 : K) * s) + (45619 : K)))
  let l_6 : K := ((1 : K) / (351232 : K)) * (((((30 : K) * s) + (203 : K)) * a ^ 4) + ((((238 : K) * s) + (-602 : K)) * a ^ 3) + ((((3290 : K) * s) + (4116 : K)) * a ^ 2) + ((((-13622 : K) * s) + (85946 : K)) * a) + (((-21168 : K) * s) + (-118335 : K)))
  have hinv_6 : inv_6 * (x_5 - x_1) = 1 := by
    dsimp only [inv_6, x_5, x_1]; linear_combination (((1 : K) / (39337984 : K)) * (((((-47 : K) * s) + (5 : K)) * a ^ 3) + ((((-33 : K) * s) + (539 : K)) * a ^ 2) + ((((-1365 : K) * s) + (5047 : K)) * a) + (((-13083 : K) * s) + (-10535 : K)))) * ha0 + (((1 : K) / (12116099072 : K)) * (((-2530 : K) * a ^ 8) + ((16093 : K) * a ^ 7) + ((-233387 : K) * a ^ 6) + ((-1110879 : K) * a ^ 5) + ((9960181 : K) * a ^ 4) + ((-34255753 : K) * a ^ 3) + ((-215049681 : K) * a ^ 2) + ((2083172427 : K) * a) + (-5389435863 : K))) * hs0
  have hl_6 : l_6 * (x_5 - x_1) = y_5 - y_1 := by
    dsimp only [l_6, x_5, x_1, y_5, y_1]; norm_num only [Int.cast_neg, Int.cast_ofNat]; linear_combination (((1 : K) / (314703872 : K)) * (((((817 : K) * s) + (325 : K)) * a ^ 3) + ((((1909 : K) * s) + (-4487 : K)) * a ^ 2) + ((((38899 : K) * s) + (-64113 : K)) * a) + (((322791 : K) * s) + (428211 : K)))) * ha0 + (((1 : K) / (12116099072 : K)) * (((3795 : K) * a ^ 8) + ((-37422 : K) * a ^ 7) + ((405790 : K) * a ^ 6) + ((585354 : K) * a ^ 5) + ((-22950620 : K) * a ^ 4) + ((110734806 : K) * a ^ 3) + ((281347122 : K) * a ^ 2) + ((-6314020146 : K) * a) + (21291282873 : K))) * hs0
  have hx_6 : x_5 = (a ^ 3 + ((-35 : ℤ) : K) * a + ((98 : ℤ) : K)) * l_6 ^ 2 - x_5 - x_1 := by
    dsimp only [l_6, x_5, x_1, x_5]; norm_num only [Int.cast_neg, Int.cast_ofNat]; linear_combination (((1 : K) / (17623416832 : K)) * (((((-1740 : K) * s) + (-4987 : K)) * a ^ 6) + ((((-10850 : K) * s) + (-10073 : K)) * a ^ 5) + ((((-106988 : K) * s) + (125132 : K)) * a ^ 4) + ((((-599732 : K) * s) + (-3743698 : K)) * a ^ 3) + ((((4862956 : K) * s) + (-15991395 : K)) * a ^ 2) + ((((18032294 : K) * s) + (61184683 : K)) * a) + (((-51882180 : K) * s) + (29656466 : K)))) * ha0 + (((1 : K) / (339250774016 : K)) * (((-2475 : K) * a ^ 11) + ((27720 : K) * a ^ 10) + ((-194271 : K) * a ^ 9) + ((-1497342 : K) * a ^ 8) + ((32269930 : K) * a ^ 7) + ((-86828392 : K) * a ^ 6) + ((-1058764854 : K) * a ^ 5) + ((8896367676 : K) * a ^ 4) + ((-12906774783 : K) * a ^ 3) + ((-221311617968 : K) * a ^ 2) + ((1218092350293 : K) * a) + (-1695668213358 : K))) * hs0
  have hy_6 : (-y_5) = -l_6 * (x_5 - x_1) - y_1 := by
    dsimp only [l_6, x_1, y_1, x_5, y_5]; linear_combination (((1 : K) / (314703872 : K)) * (((((817 : K) * s) + (325 : K)) * a ^ 3) + ((((1909 : K) * s) + (-4487 : K)) * a ^ 2) + ((((38899 : K) * s) + (-64113 : K)) * a) + (((322791 : K) * s) + (428211 : K)))) * ha0 + (((1 : K) / (12116099072 : K)) * (((3795 : K) * a ^ 8) + ((-37422 : K) * a ^ 7) + ((405790 : K) * a ^ 6) + ((585354 : K) * a ^ 5) + ((-22950620 : K) * a ^ 4) + ((110734806 : K) * a ^ 3) + ((281347122 : K) * a ^ 2) + ((-6314020146 : K) * a) + (21291282873 : K))) * hs0
  obtain ⟨hns_6, hP_6⟩ := short_add_step (by decide : 6 = 5 + 1) hns hns_5 hns_1 hP_5 hP_1 hinv_6 hl_6 hx_6 hy_6
  have hq0 : (11 : ℕ) • Point.some a b hns = 0 := short_close_odd_order (by decide : 11 = 6 + 5) hns_5 hns_6 hP_5 hP_6
  let hr_0 : K := 1
  let hr_1 : K := ((1 : K) / (1568 : K)) * (((((2 : K) * s) + (-7 : K)) * a ^ 4) + ((((-14 : K) * s) + (-28 : K)) * a ^ 3) + ((((-70 : K) * s) + (-294 : K)) * a ^ 2) + ((((1470 : K) * s) + (-980 : K)) * a) + (((980 : K) * s) + (-7203 : K)))
  have hhr_1 : hr_0 * x_2 + ((-7 : K) + (2 : K) * s) = hr_1 := by
    dsimp only [hr_0, hr_1, x_2]; ring
  let hr_2 : K := ((1 : K) / (224 : K)) * (((((-9 : K) * s) + (4 : K)) * a ^ 4) + ((((34 : K) * s) + (112 : K)) * a ^ 3) + ((((-252 : K) * s) + (588 : K)) * a ^ 2) + ((((-2394 : K) * s) + (-5096 : K)) * a) + (((6909 : K) * s) + (20776 : K)))
  have hhr_2 : hr_1 * x_2 + (42 : K) = hr_2 := by
    dsimp only [hr_1, hr_2, x_2]; linear_combination (((1 : K) / (351232 : K)) * (((((-4 : K) * s) + (3 : K)) * a ^ 3) + ((((-22 : K) * s) + (77 : K)) * a ^ 2) + ((((-56 : K) * s) + (889 : K)) * a) + (((-2198 : K) * s) + (2303 : K)))) * ha0 + (((1 : K) / (6761216 : K)) * (((11 : K) * a ^ 8) + ((616 : K) * a ^ 6) + ((12936 : K) * a ^ 5) + ((-20482 : K) * a ^ 4) + ((-460992 : K) * a ^ 3) + ((422576 : K) * a ^ 2) + ((26718328 : K) * a) + (-72531809 : K))) * hs0
  let hr_3 : K := ((1 : K) / (32 : K)) * (((((8 : K) * s) + (5 : K)) * a ^ 4) + ((((-18 : K) * s) + (-140 : K)) * a ^ 3) + ((((282 : K) * s) + (-294 : K)) * a ^ 2) + ((((658 : K) * s) + (7084 : K)) * a) + (((-4578 : K) * s) + (-24255 : K)))
  have hhr_3 : hr_2 * x_2 + ((98 : K) + (-140 : K) * s) = hr_3 := by
    dsimp only [hr_2, hr_3, x_2]; linear_combination (((1 : K) / (351232 : K)) * (((((71 : K) * s) + (98 : K)) * a ^ 3) + ((((483 : K) * s) + (-574 : K)) * a ^ 2) + ((((4333 : K) * s) + (-7350 : K)) * a) + (((33761 : K) * s) + (54586 : K)))) * ha0 + (((1 : K) / (1931776 : K)) * (((-99 : K) * a ^ 8) + ((286 : K) * a ^ 7) + ((-7238 : K) * a ^ 6) + ((-85778 : K) * a ^ 5) + ((433356 : K) * a ^ 4) + ((-181398 : K) * a ^ 3) + ((-7526106 : K) * a ^ 2) + ((-23750006 : K) * a) + (210882231 : K))) * hs0
  let hr_4 : K := ((1 : K) / (32 : K)) * (((((-11 : K) * s) + (-26 : K)) * a ^ 4) + ((((-14 : K) * s) + (280 : K)) * a ^ 3) + ((((-560 : K) * s) + (56 : K)) * a ^ 2) + ((((1638 : K) * s) + (-12544 : K)) * a) + (((931 : K) * s) + (47530 : K)))
  have hhr_4 : hr_3 * x_2 + ((-1323 : K) + (784 : K) * s) = hr_4 := by
    dsimp only [hr_3, hr_4, x_2]; linear_combination (((1 : K) / (50176 : K)) * (((((-46 : K) * s) + (-147 : K)) * a ^ 3) + ((((-476 : K) * s) + (203 : K)) * a ^ 2) + ((((-4606 : K) * s) + (3647 : K)) * a) + (((-15232 : K) * s) + (-65807 : K)))) * ha0 + (((1 : K) / (68992 : K)) * (((22 : K) * a ^ 8) + ((-77 : K) * a ^ 7) + ((1661 : K) * a ^ 6) + ((18095 : K) * a ^ 5) + ((-112651 : K) * a ^ 4) + ((174881 : K) * a ^ 3) + ((1935647 : K) * a ^ 2) + ((-4770787 : K) * a) + (-19455303 : K))) * hs0
  have hhr_5 : hr_4 * x_2 + (((22295 : K) / (11 : K)) + ((-17346 : K) / (11 : K)) * s) = 0 := by
    dsimp only [hr_4, x_2]; linear_combination (((1 : K) / (50176 : K)) * (((((25 : K) * s) + (336 : K)) * a ^ 3) + ((((833 : K) * s) + (588 : K)) * a ^ 2) + ((((9163 : K) * s) + (2156 : K)) * a) + (((4851 : K) * s) + (119168 : K)))) * ha0 + (((1 : K) / (275968 : K)) * (((-121 : K) * a ^ 8) + ((418 : K) * a ^ 7) + ((-10010 : K) * a ^ 6) + ((-103950 : K) * a ^ 5) + ((597212 : K) * a ^ 4) + ((-1383466 : K) * a ^ 3) + ((-9025702 : K) * a ^ 2) + ((46656918 : K) * a) + (31032925 : K))) * hs0
  have heval_horner : (hPoly_neg7 s).eval x_2 = (((((1 * x_2 + ((-7 : K) + (2 : K) * s)) * x_2 + (42 : K)) * x_2 + ((98 : K) + (-140 : K) * s)) * x_2 + ((-1323 : K) + (784 : K) * s)) * x_2 + (((22295 : K) / (11 : K)) + ((-17346 : K) / (11 : K)) * s)) := by
    unfold hPoly_neg7; simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X]; ring
  have heval_g : (hPoly_neg7 s).eval x_2 = 0 := by
    rw [heval_horner]; change ((((((hr_0 * x_2 + ((-7 : K) + (2 : K) * s)) * x_2 + (42 : K)) * x_2 + ((98 : K) + (-140 : K) * s)) * x_2 + ((-1323 : K) + (784 : K) * s)) * x_2 + (((22295 : K) / (11 : K)) + ((-17346 : K) / (11 : K)) * s))) = 0
    rw [hhr_1, hhr_2, hhr_3, hhr_4, hhr_5]
  exact ⟨hb, hq0, x_2, b * y_2, hns_2, hP_2, heval_g⟩

def cert_neg7 : OddVeluKernelCert where
  j_num := -3375
  A₀ := -35
  B₀ := 98
  d_sq := -7
  t_tr := 4
  q_norm := 11
  m := 5
  u₀ := 4
  v₀ := 2
  gen_g := 2
  c₁_u := (-7 : ℚ)
  c₁_v := (2 : ℚ)
  c₂_u := (42 : ℚ)
  c₂_v := (0 : ℚ)
  c₃_u := (98 : ℚ)
  c₃_v := (-140 : ℚ)
  hPoly := hPoly_neg7
  hEll := isElliptic_neg7
  hj := by
    let _ := isElliptic_neg7
    rw [WeierstrassCurve.j_eq, inv_mul_eq_div]
    dsimp [shortWeierstrassCurve, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.Δ, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    norm_num
  hA_ne := by decide
  hB_ne := by decide
  hd_neg := by decide
  hq_prime := by decide
  hq_eq := by decide
  hm_pos := by decide
  hΔ_neg := by decide
  hPoly_monic := fun _ ↦ by
    unfold hPoly_neg7
    refine (poly_monic_and_deg_of_add_lt (by decide : 0 < 5) (monic_X_pow 5) (natDegree_X_pow 5) ?_).1
    compute_degree!
  hPoly_deg := fun _ ↦ by
    unfold hPoly_neg7
    refine (poly_monic_and_deg_of_add_lt (by decide : 0 < 5) (monic_X_pow 5) (natDegree_X_pow 5) ?_).2
    compute_degree!
  hPoly_map := fun f s ↦ by
    unfold hPoly_neg7; simp [map_ofNat]
  hPoly_top_coeffs := fun s ↦ by
    unfold hPoly_neg7
    simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]; refine ⟨by norm_num, by norm_num, by norm_num⟩
  hα_quad := fun {K} _ _ {s} hs ↦ by
    have hs0 : s ^ 2 - (-7 : K) = 0 := by norm_num only [Int.cast_neg, Int.cast_ofNat] at hs; exact sub_eq_zero.mpr hs
    dsimp only
    have hq : ((((4 : ℤ) : K) + ((2 : ℤ) : K) * s) / 2) ^ 2 - ((4 : ℤ) : K) * ((((4 : ℤ) : K) + ((2 : ℤ) : K) * s) / 2) + ((11 : ℕ) : K) = 0 := by
      norm_num only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Nat.cast_ofNat]; linear_combination ((1 : K)) * hs0
    refine ⟨hq, fun h0 ↦ ?_⟩
    rw [h0] at hq; norm_num at hq
  hgen_cover := by
    intro k hk1 hkm
    have hk_cases : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
    rcases hk_cases with rfl | rfl | rfl | rfl | rfl
    · exact ⟨0, by decide, by decide⟩
    · exact ⟨1, by decide, by decide⟩
    · exact ⟨3, by decide, by decide⟩
    · exact ⟨2, by decide, by decide⟩
    · exact ⟨4, by decide, by decide⟩
  hVeluAB := fun {K} _ _ {s} hs ↦ by
    have hs0 : s ^ 2 - (-7 : K) = 0 := by norm_num only [Int.cast_neg, Int.cast_ofNat] at hs; exact sub_eq_zero.mpr hs
    dsimp only; norm_num only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Nat.cast_ofNat, Rat.cast_div, Rat.cast_neg, Rat.cast_ofNat, Rat.cast_intCast, Rat.cast_zero, Rat.cast_one]
    refine ⟨?_, ?_⟩
    · linear_combination ((((35 : K) * s ^ 2) + ((280 : K) * s) + (475 : K))) * hs0
    · linear_combination ((((-98 : K) * s ^ 4) + ((-1176 : K) * s ^ 3) + ((-5194 : K) * s ^ 2) + ((-6888 : K) * s) + (6958 : K))) * hs0
  hPointOrderAndOrbit := pointOrderAndOrbit_neg7

end Cert_neg7

section Cert_neg8

def hPoly_neg8 {K : Type} [Field K] (s : K) : K[X] :=
  X + (C ((-2 : K) + (1 : K) * s))

theorem isElliptic_neg8 : (shortWeierstrassCurve ((-30 : ℤ) : ℚ) ((56 : ℤ) : ℚ)).IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff]
  refine isUnit_iff_ne_zero.mpr ?_
  dsimp [shortWeierstrassCurve, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  norm_num

set_option maxHeartbeats 800000 in
theorem pointOrderAndOrbit_neg8
    {K : Type} [Field K] [CharZero K] [DecidableEq K]
    {s a b : K} (hs : s ^ 2 = ((-2 : ℤ) : K)) (ha : (hPoly_neg8 s).eval a = 0)
    (hns : (shortWeierstrassCurve ((-30 : ℤ) : K) ((56 : ℤ) : K)).toAffine.Nonsingular a b) :
    b ≠ 0 ∧
    (3 : ℕ) • Point.some a b hns = 0 ∧
    ∃ (x_g y_g : K) (hns_g : (shortWeierstrassCurve ((-30 : ℤ) : K) ((56 : ℤ) : K)).toAffine.Nonsingular x_g y_g),
      (1 : ℕ) • Point.some a b hns = Point.some x_g y_g hns_g ∧
      (hPoly_neg8 s).eval x_g = 0 := by
  let _ : (shortWeierstrassCurve (-30 : ℚ) (56 : ℚ)).IsElliptic := isElliptic_neg8
  have hs0 : s ^ 2 - (-2 : K) = 0 := by norm_num only [Int.cast_neg, Int.cast_ofNat] at hs; exact sub_eq_zero.mpr hs
  have ha0 : ((1 : K) * a) + (((1 : K) * s) + (-2 : K)) = 0 := by
    have hev : (hPoly_neg8 s).eval a = ((1 : K) * a) + (((1 : K) * s) + (-2 : K)) := by
      unfold hPoly_neg8; simp only [eval_add, eval_C, eval_X]; ring
    exact hev.symm.trans ha
  have hcub_inv : (((1 : K) / (216 : K)) * ((((-5 : K) * s) + (-2 : K)))) * (a ^ 3 + (-30 : K) * a + (56 : K)) = 1 := by
    linear_combination (((1 : K) / (216 : K)) * (((((-5 : K) * s) + (-2 : K)) * a ^ 2) + ((((-8 : K) * s) + (-14 : K)) * a) + (((148 : K) * s) + (16 : K)))) * ha0 + (((1 : K) / (216 : K)) * (((5 : K) * a ^ 2) + ((8 : K) * a) + (-148 : K))) * hs0
  have hcub_ne : a ^ 3 + (-30 : K) * a + (56 : K) ≠ 0 := fun h0 ↦
    one_ne_zero (by rw [← hcub_inv, h0, mul_zero])
  have hb : b ≠ 0 := by
    have hc : b ^ 2 = a ^ 3 + (-30 : K) * a + (56 : K) := by simpa using shortCurve_eq_of_affine hns.1
    intro hb0; rw [hb0, zero_pow (by norm_num)] at hc; exact hcub_ne hc.symm
  let x_1 : K := a
  let y_1 : K := 1
  have hns_1 : (shortWeierstrassCurve ((-30 : ℤ) : K) ((56 : ℤ) : K)).toAffine.Nonsingular x_1 (b * y_1) := by
    dsimp only [x_1, y_1]; simpa using hns
  have hP_1 : (1 : ℕ) • Point.some a b hns = Point.some x_1 (b * y_1) hns_1 := by
    dsimp only [x_1, y_1]; rw [one_nsmul]; congr 1; ring
  let yinv_2 : K := (1 : K)
  let l_2 : K := ((1 : K) / (6 : K)) * ((((2 : K) * s) + (-1 : K)))
  have hyinv_2 : yinv_2 * y_1 = 1 := by
    dsimp only [yinv_2, y_1]; ring
  have hl_2 : 2 * (a ^ 3 + ((-30 : ℤ) : K) * a + ((56 : ℤ) : K)) * y_1 * l_2 = 3 * x_1 ^ 2 + ((-30 : ℤ) : K) := by
    dsimp only [l_2, x_1, y_1]; norm_num only [Int.cast_neg, Int.cast_ofNat]; linear_combination (((1 : K) / (3 : K)) * (((((2 : K) * s) + (-1 : K)) * a ^ 2) + ((((5 : K) * s) + (-7 : K)) * a) + (((-43 : K) * s) + (26 : K)))) * ha0 + (((1 : K) / (3 : K)) * (((-2 : K) * a ^ 2) + ((-5 : K) * a) + (43 : K))) * hs0
  have hx_2 : x_1 = (a ^ 3 + ((-30 : ℤ) : K) * a + ((56 : ℤ) : K)) * l_2 ^ 2 - 2 * x_1 := by
    dsimp only [l_2, x_1, x_1]; norm_num only [Int.cast_neg, Int.cast_ofNat]; linear_combination (((1 : K) / (36 : K)) * (((((4 : K) * s) + (7 : K)) * a ^ 2) + ((((1 : K) * s) + (22 : K)) * a) + (((-140 : K) * s) + (-56 : K)))) * ha0 + (((1 : K) / (36 : K)) * (((-4 : K) * a ^ 3) + ((-4 : K) * a ^ 2) + ((119 : K) * a) + (-84 : K))) * hs0
  have hy_2 : (-y_1) = -l_2 * (x_1 - x_1) - y_1 := by
    dsimp only [l_2, x_1, y_1, x_1, y_1]; ring
  obtain ⟨hns_2, hP_2⟩ := short_double_step (by decide : 2 = 1 + 1) hns hns_1 hP_1 hb hyinv_2 hl_2 hx_2 hy_2
  have hq0 : (3 : ℕ) • Point.some a b hns = 0 := short_close_odd_order (by decide : 3 = 2 + 1) hns_1 hns_2 hP_1 hP_2
  exact ⟨hb, hq0, a, b, hns, one_nsmul _, ha⟩

def cert_neg8 : OddVeluKernelCert where
  j_num := 8000
  A₀ := -30
  B₀ := 56
  d_sq := -2
  t_tr := 2
  q_norm := 3
  m := 1
  u₀ := 2
  v₀ := 2
  gen_g := 1
  c₁_u := (-2 : ℚ)
  c₁_v := (1 : ℚ)
  c₂_u := (0 : ℚ)
  c₂_v := (0 : ℚ)
  c₃_u := (0 : ℚ)
  c₃_v := (0 : ℚ)
  hPoly := hPoly_neg8
  hEll := isElliptic_neg8
  hj := by
    let _ := isElliptic_neg8
    rw [WeierstrassCurve.j_eq, inv_mul_eq_div]
    dsimp [shortWeierstrassCurve, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.Δ, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    norm_num
  hA_ne := by decide
  hB_ne := by decide
  hd_neg := by decide
  hq_prime := by decide
  hq_eq := by decide
  hm_pos := by decide
  hΔ_neg := by decide
  hPoly_monic := fun _ ↦ by
    unfold hPoly_neg8; exact (poly_monic_and_deg_of_add_lt (by decide : 0 < 1) monic_X natDegree_X (by rw [natDegree_C]; decide)).1
  hPoly_deg := fun _ ↦ by
    unfold hPoly_neg8; exact (poly_monic_and_deg_of_add_lt (by decide : 0 < 1) monic_X natDegree_X (by rw [natDegree_C]; decide)).2
  hPoly_map := fun f s ↦ by
    unfold hPoly_neg8; simp [map_ofNat]
  hPoly_top_coeffs := fun s ↦ by
    unfold hPoly_neg8
    simp only [coeff_add, coeff_X, coeff_C]; refine ⟨by norm_num, by norm_num, by norm_num⟩
  hα_quad := fun {K} _ _ {s} hs ↦ by
    have hs0 : s ^ 2 - (-2 : K) = 0 := by norm_num only [Int.cast_neg, Int.cast_ofNat] at hs; exact sub_eq_zero.mpr hs
    dsimp only
    have hq : ((((2 : ℤ) : K) + ((2 : ℤ) : K) * s) / 2) ^ 2 - ((2 : ℤ) : K) * ((((2 : ℤ) : K) + ((2 : ℤ) : K) * s) / 2) + ((3 : ℕ) : K) = 0 := by
      norm_num only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Nat.cast_ofNat]; linear_combination ((1 : K)) * hs0
    refine ⟨hq, fun h0 ↦ ?_⟩
    rw [h0] at hq; norm_num at hq
  hgen_cover := by
    intro k hk1 hkm
    have hk_cases : k = 1 := by omega
    subst hk_cases; exact ⟨0, by decide, by decide⟩
  hVeluAB := fun {K} _ _ {s} hs ↦ by
    have hs0 : s ^ 2 - (-2 : K) = 0 := by norm_num only [Int.cast_neg, Int.cast_ofNat] at hs; exact sub_eq_zero.mpr hs
    dsimp only; norm_num only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Nat.cast_ofNat, Rat.cast_div, Rat.cast_neg, Rat.cast_ofNat, Rat.cast_intCast, Rat.cast_zero, Rat.cast_one]
    refine ⟨?_, ?_⟩
    · linear_combination ((((30 : K) * s ^ 2) + ((120 : K) * s) + (90 : K))) * hs0
    · linear_combination ((((-56 : K) * s ^ 4) + ((-336 : K) * s ^ 3) + ((-728 : K) * s ^ 2) + ((-378 : K) * s) + (196 : K))) * hs0
  hPointOrderAndOrbit := pointOrderAndOrbit_neg8

end Cert_neg8

section Cert_neg11

def hPoly_neg11 {K : Type} [Field K] (s : K) : K[X] :=
  X + (C ((-11 : K) + (-1 : K) * s))

theorem isElliptic_neg11 : (shortWeierstrassCurve ((-264 : ℤ) : ℚ) ((1694 : ℤ) : ℚ)).IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff]
  refine isUnit_iff_ne_zero.mpr ?_
  dsimp [shortWeierstrassCurve, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  norm_num

set_option maxHeartbeats 800000 in
theorem pointOrderAndOrbit_neg11
    {K : Type} [Field K] [CharZero K] [DecidableEq K]
    {s a b : K} (hs : s ^ 2 = ((-11 : ℤ) : K)) (ha : (hPoly_neg11 s).eval a = 0)
    (hns : (shortWeierstrassCurve ((-264 : ℤ) : K) ((1694 : ℤ) : K)).toAffine.Nonsingular a b) :
    b ≠ 0 ∧
    (3 : ℕ) • Point.some a b hns = 0 ∧
    ∃ (x_g y_g : K) (hns_g : (shortWeierstrassCurve ((-264 : ℤ) : K) ((1694 : ℤ) : K)).toAffine.Nonsingular x_g y_g),
      (1 : ℕ) • Point.some a b hns = Point.some x_g y_g hns_g ∧
      (hPoly_neg11 s).eval x_g = 0 := by
  let _ : (shortWeierstrassCurve (-264 : ℚ) (1694 : ℚ)).IsElliptic := isElliptic_neg11
  have hs0 : s ^ 2 - (-11 : K) = 0 := by norm_num only [Int.cast_neg, Int.cast_ofNat] at hs; exact sub_eq_zero.mpr hs
  have ha0 : ((1 : K) * a) + (((-1 : K) * s) + (-11 : K)) = 0 := by
    have hev : (hPoly_neg11 s).eval a = ((1 : K) * a) + (((-1 : K) * s) + (-11 : K)) := by
      unfold hPoly_neg11; simp only [eval_add, eval_C, eval_X]; ring
    exact hev.symm.trans ha
  have hcub_inv : (((1 : K) / (6534 : K)) * ((((-4 : K) * s) + (-11 : K)))) * (a ^ 3 + (-264 : K) * a + (1694 : K)) = 1 := by
    linear_combination (((1 : K) / (6534 : K)) * (((((-4 : K) * s) + (-11 : K)) * a ^ 2) + ((((-55 : K) * s) + (-77 : K)) * a) + (((374 : K) * s) + (2662 : K)))) * ha0 + (((1 : K) / (6534 : K)) * (((-4 : K) * a ^ 2) + ((-55 : K) * a) + (374 : K))) * hs0
  have hcub_ne : a ^ 3 + (-264 : K) * a + (1694 : K) ≠ 0 := fun h0 ↦
    one_ne_zero (by rw [← hcub_inv, h0, mul_zero])
  have hb : b ≠ 0 := by
    have hc : b ^ 2 = a ^ 3 + (-264 : K) * a + (1694 : K) := by simpa using shortCurve_eq_of_affine hns.1
    intro hb0; rw [hb0, zero_pow (by norm_num)] at hc; exact hcub_ne hc.symm
  let x_1 : K := a
  let y_1 : K := 1
  have hns_1 : (shortWeierstrassCurve ((-264 : ℤ) : K) ((1694 : ℤ) : K)).toAffine.Nonsingular x_1 (b * y_1) := by
    dsimp only [x_1, y_1]; simpa using hns
  have hP_1 : (1 : ℕ) • Point.some a b hns = Point.some x_1 (b * y_1) hns_1 := by
    dsimp only [x_1, y_1]; rw [one_nsmul]; congr 1; ring
  let yinv_2 : K := (1 : K)
  let l_2 : K := ((1 : K) / (66 : K)) * ((((-5 : K) * s) + (11 : K)))
  have hyinv_2 : yinv_2 * y_1 = 1 := by
    dsimp only [yinv_2, y_1]; ring
  have hl_2 : 2 * (a ^ 3 + ((-264 : ℤ) : K) * a + ((1694 : ℤ) : K)) * y_1 * l_2 = 3 * x_1 ^ 2 + ((-264 : ℤ) : K) := by
    dsimp only [l_2, x_1, y_1]; norm_num only [Int.cast_neg, Int.cast_ofNat]; linear_combination (((1 : K) / (33 : K)) * (((((-5 : K) * s) + (11 : K)) * a ^ 2) + ((((-44 : K) * s) + (77 : K)) * a) + (((913 : K) * s) + (-1573 : K)))) * ha0 + (((1 : K) / (33 : K)) * (((-5 : K) * a ^ 2) + ((-44 : K) * a) + (913 : K))) * hs0
  have hx_2 : x_1 = (a ^ 3 + ((-264 : ℤ) : K) * a + ((1694 : ℤ) : K)) * l_2 ^ 2 - 2 * x_1 := by
    dsimp only [l_2, x_1, x_1]; norm_num only [Int.cast_neg, Int.cast_ofNat]; linear_combination (((1 : K) / (198 : K)) * (((((5 : K) * s) + (7 : K)) * a ^ 2) + ((((62 : K) * s) + (22 : K)) * a) + (((-616 : K) * s) + (-1694 : K)))) * ha0 + (((1 : K) / (4356 : K)) * (((-25 : K) * a ^ 3) + ((110 : K) * a ^ 2) + ((7964 : K) * a) + (-55902 : K))) * hs0
  have hy_2 : (-y_1) = -l_2 * (x_1 - x_1) - y_1 := by
    dsimp only [l_2, x_1, y_1, x_1, y_1]; ring
  obtain ⟨hns_2, hP_2⟩ := short_double_step (by decide : 2 = 1 + 1) hns hns_1 hP_1 hb hyinv_2 hl_2 hx_2 hy_2
  have hq0 : (3 : ℕ) • Point.some a b hns = 0 := short_close_odd_order (by decide : 3 = 2 + 1) hns_1 hns_2 hP_1 hP_2
  exact ⟨hb, hq0, a, b, hns, one_nsmul _, ha⟩

def cert_neg11 : OddVeluKernelCert where
  j_num := -32768
  A₀ := -264
  B₀ := 1694
  d_sq := -11
  t_tr := -1
  q_norm := 3
  m := 1
  u₀ := -1
  v₀ := 1
  gen_g := 1
  c₁_u := (-11 : ℚ)
  c₁_v := (-1 : ℚ)
  c₂_u := (0 : ℚ)
  c₂_v := (0 : ℚ)
  c₃_u := (0 : ℚ)
  c₃_v := (0 : ℚ)
  hPoly := hPoly_neg11
  hEll := isElliptic_neg11
  hj := by
    let _ := isElliptic_neg11
    rw [WeierstrassCurve.j_eq, inv_mul_eq_div]
    dsimp [shortWeierstrassCurve, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.Δ, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    norm_num
  hA_ne := by decide
  hB_ne := by decide
  hd_neg := by decide
  hq_prime := by decide
  hq_eq := by decide
  hm_pos := by decide
  hΔ_neg := by decide
  hPoly_monic := fun _ ↦ by
    unfold hPoly_neg11; exact (poly_monic_and_deg_of_add_lt (by decide : 0 < 1) monic_X natDegree_X (by rw [natDegree_C]; decide)).1
  hPoly_deg := fun _ ↦ by
    unfold hPoly_neg11; exact (poly_monic_and_deg_of_add_lt (by decide : 0 < 1) monic_X natDegree_X (by rw [natDegree_C]; decide)).2
  hPoly_map := fun f s ↦ by
    unfold hPoly_neg11; simp [map_ofNat]
  hPoly_top_coeffs := fun s ↦ by
    unfold hPoly_neg11
    simp only [coeff_add, coeff_X, coeff_C]; refine ⟨by norm_num, by norm_num, by norm_num⟩
  hα_quad := fun {K} _ _ {s} hs ↦ by
    have hs0 : s ^ 2 - (-11 : K) = 0 := by norm_num only [Int.cast_neg, Int.cast_ofNat] at hs; exact sub_eq_zero.mpr hs
    dsimp only
    have hq : ((((-1 : ℤ) : K) + ((1 : ℤ) : K) * s) / 2) ^ 2 - ((-1 : ℤ) : K) * ((((-1 : ℤ) : K) + ((1 : ℤ) : K) * s) / 2) + ((3 : ℕ) : K) = 0 := by
      norm_num only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Nat.cast_ofNat]; linear_combination (((1 : K) / (4 : K)) * ((1 : K))) * hs0
    refine ⟨hq, fun h0 ↦ ?_⟩
    rw [h0] at hq; norm_num at hq
  hgen_cover := by
    intro k hk1 hkm
    have hk_cases : k = 1 := by omega
    subst hk_cases; exact ⟨0, by decide, by decide⟩
  hVeluAB := fun {K} _ _ {s} hs ↦ by
    have hs0 : s ^ 2 - (-11 : K) = 0 := by norm_num only [Int.cast_neg, Int.cast_ofNat] at hs; exact sub_eq_zero.mpr hs
    dsimp only; norm_num only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Nat.cast_ofNat, Rat.cast_div, Rat.cast_neg, Rat.cast_ofNat, Rat.cast_intCast, Rat.cast_zero, Rat.cast_one]
    refine ⟨?_, ?_⟩
    · linear_combination (((1 : K) / (2 : K)) * ((((33 : K) * s ^ 2) + ((-132 : K) * s) + (-225 : K)))) * hs0
    · linear_combination (((1 : K) / (32 : K)) * ((((-847 : K) * s ^ 4) + ((5082 : K) * s ^ 3) + ((-3388 : K) * s ^ 2) + ((-41202 : K) * s) + (-49357 : K)))) * hs0
  hPointOrderAndOrbit := pointOrderAndOrbit_neg11

end Cert_neg11

section Cert_neg12

def hPoly_neg12 {K : Type} [Field K] (_s : K) : K[X] :=
  X + (C (-3 : K))

theorem isElliptic_neg12 : (shortWeierstrassCurve ((-15 : ℤ) : ℚ) ((22 : ℤ) : ℚ)).IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff]
  refine isUnit_iff_ne_zero.mpr ?_
  dsimp [shortWeierstrassCurve, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  norm_num

set_option maxHeartbeats 800000 in
theorem pointOrderAndOrbit_neg12
    {K : Type} [Field K] [CharZero K] [DecidableEq K]
    {s a b : K} (hs : s ^ 2 = ((-3 : ℤ) : K)) (ha : (hPoly_neg12 s).eval a = 0)
    (hns : (shortWeierstrassCurve ((-15 : ℤ) : K) ((22 : ℤ) : K)).toAffine.Nonsingular a b) :
    b ≠ 0 ∧
    (3 : ℕ) • Point.some a b hns = 0 ∧
    ∃ (x_g y_g : K) (hns_g : (shortWeierstrassCurve ((-15 : ℤ) : K) ((22 : ℤ) : K)).toAffine.Nonsingular x_g y_g),
      (1 : ℕ) • Point.some a b hns = Point.some x_g y_g hns_g ∧
      (hPoly_neg12 s).eval x_g = 0 := by
  let _ : (shortWeierstrassCurve (-15 : ℚ) (22 : ℚ)).IsElliptic := isElliptic_neg12
  have hs0 : s ^ 2 - (-3 : K) = 0 := by norm_num only [Int.cast_neg, Int.cast_ofNat] at hs; exact sub_eq_zero.mpr hs
  have ha0 : ((1 : K) * a) + (-3 : K) = 0 := by
    have hev : (hPoly_neg12 s).eval a = ((1 : K) * a) + (-3 : K) := by
      unfold hPoly_neg12; simp only [eval_add, eval_C, eval_X]; ring
    exact hev.symm.trans ha
  have hcub_inv : (((1 : K) / (4 : K)) * ((1 : K))) * (a ^ 3 + (-15 : K) * a + (22 : K)) = 1 := by
    linear_combination (((1 : K) / (4 : K)) * (((1 : K) * a ^ 2) + ((3 : K) * a) + (-6 : K))) * ha0
  have hcub_ne : a ^ 3 + (-15 : K) * a + (22 : K) ≠ 0 := fun h0 ↦
    one_ne_zero (by rw [← hcub_inv, h0, mul_zero])
  have hb : b ≠ 0 := by
    have hc : b ^ 2 = a ^ 3 + (-15 : K) * a + (22 : K) := by simpa using shortCurve_eq_of_affine hns.1
    intro hb0; rw [hb0, zero_pow (by norm_num)] at hc; exact hcub_ne hc.symm
  let x_1 : K := a
  let y_1 : K := 1
  have hns_1 : (shortWeierstrassCurve ((-15 : ℤ) : K) ((22 : ℤ) : K)).toAffine.Nonsingular x_1 (b * y_1) := by
    dsimp only [x_1, y_1]; simpa using hns
  have hP_1 : (1 : ℕ) • Point.some a b hns = Point.some x_1 (b * y_1) hns_1 := by
    dsimp only [x_1, y_1]; rw [one_nsmul]; congr 1; ring
  let yinv_2 : K := (1 : K)
  let l_2 : K := ((1 : K) / (2 : K)) * ((3 : K))
  have hyinv_2 : yinv_2 * y_1 = 1 := by
    dsimp only [yinv_2, y_1]; ring
  have hl_2 : 2 * (a ^ 3 + ((-15 : ℤ) : K) * a + ((22 : ℤ) : K)) * y_1 * l_2 = 3 * x_1 ^ 2 + ((-15 : ℤ) : K) := by
    dsimp only [l_2, x_1, y_1]; norm_num only [Int.cast_neg, Int.cast_ofNat]; linear_combination (((3 : K) * a ^ 2) + ((6 : K) * a) + (-27 : K)) * ha0
  have hx_2 : x_1 = (a ^ 3 + ((-15 : ℤ) : K) * a + ((22 : ℤ) : K)) * l_2 ^ 2 - 2 * x_1 := by
    dsimp only [l_2, x_1, x_1]; norm_num only [Int.cast_neg, Int.cast_ofNat]; linear_combination (((1 : K) / (4 : K)) * (((-9 : K) * a ^ 2) + ((-27 : K) * a) + (66 : K))) * ha0
  have hy_2 : (-y_1) = -l_2 * (x_1 - x_1) - y_1 := by
    dsimp only [l_2, x_1, y_1, x_1, y_1]; ring
  obtain ⟨hns_2, hP_2⟩ := short_double_step (by decide : 2 = 1 + 1) hns hns_1 hP_1 hb hyinv_2 hl_2 hx_2 hy_2
  have hq0 : (3 : ℕ) • Point.some a b hns = 0 := short_close_odd_order (by decide : 3 = 2 + 1) hns_1 hns_2 hP_1 hP_2
  exact ⟨hb, hq0, a, b, hns, one_nsmul _, ha⟩

def cert_neg12 : OddVeluKernelCert where
  j_num := 54000
  A₀ := -15
  B₀ := 22
  d_sq := -3
  t_tr := 0
  q_norm := 3
  m := 1
  u₀ := 0
  v₀ := 2
  gen_g := 1
  c₁_u := (-3 : ℚ)
  c₁_v := (0 : ℚ)
  c₂_u := (0 : ℚ)
  c₂_v := (0 : ℚ)
  c₃_u := (0 : ℚ)
  c₃_v := (0 : ℚ)
  hPoly := hPoly_neg12
  hEll := isElliptic_neg12
  hj := by
    let _ := isElliptic_neg12
    rw [WeierstrassCurve.j_eq, inv_mul_eq_div]
    dsimp [shortWeierstrassCurve, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.Δ, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    norm_num
  hA_ne := by decide
  hB_ne := by decide
  hd_neg := by decide
  hq_prime := by decide
  hq_eq := by decide
  hm_pos := by decide
  hΔ_neg := by decide
  hPoly_monic := fun _ ↦ by
    unfold hPoly_neg12; exact (poly_monic_and_deg_of_add_lt (by decide : 0 < 1) monic_X natDegree_X (by rw [natDegree_C]; decide)).1
  hPoly_deg := fun _ ↦ by
    unfold hPoly_neg12; exact (poly_monic_and_deg_of_add_lt (by decide : 0 < 1) monic_X natDegree_X (by rw [natDegree_C]; decide)).2
  hPoly_map := fun f s ↦ by
    unfold hPoly_neg12; simp [map_ofNat]
  hPoly_top_coeffs := fun s ↦ by
    unfold hPoly_neg12
    simp only [coeff_add, coeff_X, coeff_C]; refine ⟨by norm_num, by norm_num, by norm_num⟩
  hα_quad := fun {K} _ _ {s} hs ↦ by
    have hs0 : s ^ 2 - (-3 : K) = 0 := by norm_num only [Int.cast_neg, Int.cast_ofNat] at hs; exact sub_eq_zero.mpr hs
    dsimp only
    have hq : ((((0 : ℤ) : K) + ((2 : ℤ) : K) * s) / 2) ^ 2 - ((0 : ℤ) : K) * ((((0 : ℤ) : K) + ((2 : ℤ) : K) * s) / 2) + ((3 : ℕ) : K) = 0 := by
      norm_num only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Nat.cast_ofNat]; linear_combination ((1 : K)) * hs0
    refine ⟨hq, fun h0 ↦ ?_⟩
    rw [h0] at hq; norm_num at hq
  hgen_cover := by
    intro k hk1 hkm
    have hk_cases : k = 1 := by omega
    subst hk_cases; exact ⟨0, by decide, by decide⟩
  hVeluAB := fun {K} _ _ {s} hs ↦ by
    have hs0 : s ^ 2 - (-3 : K) = 0 := by norm_num only [Int.cast_neg, Int.cast_ofNat] at hs; exact sub_eq_zero.mpr hs
    dsimp only; norm_num only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Nat.cast_ofNat, Rat.cast_div, Rat.cast_neg, Rat.cast_ofNat, Rat.cast_intCast, Rat.cast_zero, Rat.cast_one]
    refine ⟨?_, ?_⟩
    · linear_combination ((((15 : K) * s ^ 2) + (-45 : K))) * hs0
    · linear_combination ((((-22 : K) * s ^ 4) + ((66 : K) * s ^ 2) + (-198 : K))) * hs0
  hPointOrderAndOrbit := pointOrderAndOrbit_neg12

end Cert_neg12

section Cert_neg16

def hPoly_neg16 {K : Type} [Field K] (s : K) : K[X] :=
  X ^ 2 + ((C ((-4 : K) + (2 : K) * s) * X) + C (((19 : K) / (5 : K)) + ((-18 : K) / (5 : K)) * s))

theorem isElliptic_neg16 : (shortWeierstrassCurve ((-11 : ℤ) : ℚ) ((14 : ℤ) : ℚ)).IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff]
  refine isUnit_iff_ne_zero.mpr ?_
  dsimp [shortWeierstrassCurve, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  norm_num

set_option maxHeartbeats 800000 in
theorem pointOrderAndOrbit_neg16
    {K : Type} [Field K] [CharZero K] [DecidableEq K]
    {s a b : K} (hs : s ^ 2 = ((-1 : ℤ) : K)) (ha : (hPoly_neg16 s).eval a = 0)
    (hns : (shortWeierstrassCurve ((-11 : ℤ) : K) ((14 : ℤ) : K)).toAffine.Nonsingular a b) :
    b ≠ 0 ∧
    (5 : ℕ) • Point.some a b hns = 0 ∧
    ∃ (x_g y_g : K) (hns_g : (shortWeierstrassCurve ((-11 : ℤ) : K) ((14 : ℤ) : K)).toAffine.Nonsingular x_g y_g),
      (2 : ℕ) • Point.some a b hns = Point.some x_g y_g hns_g ∧
      (hPoly_neg16 s).eval x_g = 0 := by
  let _ : (shortWeierstrassCurve (-11 : ℚ) (14 : ℚ)).IsElliptic := isElliptic_neg16
  have hs0 : s ^ 2 - (-1 : K) = 0 := by norm_num only [Int.cast_neg, Int.cast_ofNat] at hs; exact sub_eq_zero.mpr hs
  have ha0 : ((1 : K) / (5 : K)) * (((5 : K) * a ^ 2) + ((((10 : K) * s) + (-20 : K)) * a) + (((-18 : K) * s) + (19 : K))) = 0 := by
    have hev : (hPoly_neg16 s).eval a = ((1 : K) / (5 : K)) * (((5 : K) * a ^ 2) + ((((10 : K) * s) + (-20 : K)) * a) + (((-18 : K) * s) + (19 : K))) := by
      unfold hPoly_neg16; simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X]; ring
    exact hev.symm.trans ha
  have hcub_inv : (((1 : K) / (16 : K)) * (((((3 : K) * s) + (-71 : K)) * a) + (((-143 : K) * s) + (151 : K)))) * (a ^ 3 + (-11 : K) * a + (14 : K)) = 1 := by
    linear_combination (((1 : K) / (16 : K)) * (((((3 : K) * s) + (-71 : K)) * a ^ 2) + ((((11 : K) * s) + (-127 : K)) * a) + (((-2 : K) * s) + (554 : K)))) * ha0 + (((1 : K) / (40 : K)) * (((-15 : K) * a ^ 3) + ((-28 : K) * a ^ 2) + ((109 : K) * a) + (-18 : K))) * hs0
  have hcub_ne : a ^ 3 + (-11 : K) * a + (14 : K) ≠ 0 := fun h0 ↦
    one_ne_zero (by rw [← hcub_inv, h0, mul_zero])
  have hb : b ≠ 0 := by
    have hc : b ^ 2 = a ^ 3 + (-11 : K) * a + (14 : K) := by simpa using shortCurve_eq_of_affine hns.1
    intro hb0; rw [hb0, zero_pow (by norm_num)] at hc; exact hcub_ne hc.symm
  let x_1 : K := a
  let y_1 : K := 1
  have hns_1 : (shortWeierstrassCurve ((-11 : ℤ) : K) ((14 : ℤ) : K)).toAffine.Nonsingular x_1 (b * y_1) := by
    dsimp only [x_1, y_1]; simpa using hns
  have hP_1 : (1 : ℕ) • Point.some a b hns = Point.some x_1 (b * y_1) hns_1 := by
    dsimp only [x_1, y_1]; rw [one_nsmul]; congr 1; ring
  let x_2 : K := ((-1 : K) * a) + (((-2 : K) * s) + (4 : K))
  let y_2 : K := ((1 : K) / (2 : K)) * (((((12 : K) * s) + (-9 : K)) * a) + (((-44 : K) * s) + (-3 : K)))
  let yinv_2 : K := (1 : K)
  let l_2 : K := ((1 : K) / (8 : K)) * (((((15 : K) * s) + (25 : K)) * a) + (((19 : K) * s) + (-83 : K)))
  have hyinv_2 : yinv_2 * y_1 = 1 := by
    dsimp only [yinv_2, y_1]; ring
  have hl_2 : 2 * (a ^ 3 + ((-11 : ℤ) : K) * a + ((14 : ℤ) : K)) * y_1 * l_2 = 3 * x_1 ^ 2 + ((-11 : ℤ) : K) := by
    dsimp only [l_2, x_1, y_1]; norm_num only [Int.cast_neg, Int.cast_ofNat]; linear_combination (((1 : K) / (4 : K)) * (((((15 : K) * s) + (25 : K)) * a ^ 2) + ((((29 : K) * s) + (47 : K)) * a) + (((-110 : K) * s) + (-190 : K)))) * ha0 + (((1 : K) / (10 : K)) * (((-75 : K) * a ^ 3) + ((-10 : K) * a ^ 2) + ((811 : K) * a) + (-990 : K))) * hs0
  have hx_2 : x_2 = (a ^ 3 + ((-11 : ℤ) : K) * a + ((14 : ℤ) : K)) * l_2 ^ 2 - 2 * x_1 := by
    dsimp only [l_2, x_1, x_2]; norm_num only [Int.cast_neg, Int.cast_ofNat]; linear_combination (((1 : K) / (32 : K)) * (((((-375 : K) * s) + (-200 : K)) * a ^ 3) + ((((-330 : K) * s) + (810 : K)) * a ^ 2) + ((((3467 : K) * s) + (3626 : K)) * a) + (((-2934 : K) * s) + (-9212 : K)))) * ha0 + (((1 : K) / (320 : K)) * (((-1125 : K) * a ^ 5) + ((4650 : K) * a ^ 4) + ((3670 : K) * a ^ 3) + ((-65620 : K) * a ^ 2) + ((163447 : K) * a) + (-130894 : K))) * hs0
  have hy_2 : y_2 = -l_2 * (x_2 - x_1) - y_1 := by
    dsimp only [l_2, x_1, y_1, x_2, y_2]; linear_combination (((1 : K) / (4 : K)) * ((((-15 : K) * s) + (-25 : K)))) * ha0 + (((1 : K) / (4 : K)) * (((15 : K) * a) + (-73 : K))) * hs0
  obtain ⟨hns_2, hP_2⟩ := short_double_step (by decide : 2 = 1 + 1) hns hns_1 hP_1 hb hyinv_2 hl_2 hx_2 hy_2
  let inv_3 : K := ((1 : K) / (4 : K)) * (((((-1 : K) * s) + (2 : K)) * a) + (((4 : K) * s) + (-3 : K)))
  let l_3 : K := ((1 : K) / (8 : K)) * (((((-11 : K) * s) + (-33 : K)) * a) + (((-35 : K) * s) + (95 : K)))
  have hinv_3 : inv_3 * (x_2 - x_1) = 1 := by
    dsimp only [inv_3, x_2, x_1]; linear_combination (((1 : K) / (2 : K)) * ((((1 : K) * s) + (-2 : K)))) * ha0 + (((1 : K) / (10 : K)) * (((-5 : K) * a) + (-2 : K))) * hs0
  have hl_3 : l_3 * (x_2 - x_1) = y_2 - y_1 := by
    dsimp only [l_3, x_2, x_1, y_2, y_1]; norm_num only [Int.cast_neg, Int.cast_ofNat]; linear_combination (((1 : K) / (4 : K)) * ((((11 : K) * s) + (33 : K)))) * ha0 + (((1 : K) / (20 : K)) * (((-55 : K) * a) + (373 : K))) * hs0
  have hx_3 : x_2 = (a ^ 3 + ((-11 : ℤ) : K) * a + ((14 : ℤ) : K)) * l_3 ^ 2 - x_2 - x_1 := by
    dsimp only [l_3, x_2, x_1, x_2]; norm_num only [Int.cast_neg, Int.cast_ofNat]; linear_combination (((1 : K) / (32 : K)) * (((((-363 : K) * s) + (-484 : K)) * a ^ 3) + ((((-594 : K) * s) + (858 : K)) * a ^ 2) + ((((2863 : K) * s) + (6814 : K)) * a) + (((-702 : K) * s) + (-13636 : K)))) * ha0 + (((1 : K) / (320 : K)) * (((-605 : K) * a ^ 5) + ((3410 : K) * a ^ 4) + ((-658 : K) * a ^ 3) + ((-44764 : K) * a ^ 2) + ((130583 : K) * a) + (-111022 : K))) * hs0
  have hy_3 : (-y_2) = -l_3 * (x_2 - x_1) - y_1 := by
    dsimp only [l_3, x_1, y_1, x_2, y_2]; linear_combination (((1 : K) / (4 : K)) * ((((11 : K) * s) + (33 : K)))) * ha0 + (((1 : K) / (20 : K)) * (((-55 : K) * a) + (373 : K))) * hs0
  obtain ⟨hns_3, hP_3⟩ := short_add_step (by decide : 3 = 2 + 1) hns hns_2 hns_1 hP_2 hP_1 hinv_3 hl_3 hx_3 hy_3
  have hq0 : (5 : ℕ) • Point.some a b hns = 0 := short_close_odd_order (by decide : 5 = 3 + 2) hns_2 hns_3 hP_2 hP_3
  let hr_0 : K := 1
  let hr_1 : K := ((-1 : K) * a)
  have hhr_1 : hr_0 * x_2 + ((-4 : K) + (2 : K) * s) = hr_1 := by
    dsimp only [hr_0, hr_1, x_2]; ring
  have hhr_2 : hr_1 * x_2 + (((19 : K) / (5 : K)) + ((-18 : K) / (5 : K)) * s) = 0 := by
    dsimp only [hr_1, x_2]; linear_combination ((1 : K)) * ha0
  have heval_horner : (hPoly_neg16 s).eval x_2 = ((1 * x_2 + ((-4 : K) + (2 : K) * s)) * x_2 + (((19 : K) / (5 : K)) + ((-18 : K) / (5 : K)) * s)) := by
    unfold hPoly_neg16; simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X]; ring
  have heval_g : (hPoly_neg16 s).eval x_2 = 0 := by
    rw [heval_horner]; change (((hr_0 * x_2 + ((-4 : K) + (2 : K) * s)) * x_2 + (((19 : K) / (5 : K)) + ((-18 : K) / (5 : K)) * s))) = 0
    rw [hhr_1, hhr_2]
  exact ⟨hb, hq0, x_2, b * y_2, hns_2, hP_2, heval_g⟩

def cert_neg16 : OddVeluKernelCert where
  j_num := 287496
  A₀ := -11
  B₀ := 14
  d_sq := -1
  t_tr := 2
  q_norm := 5
  m := 2
  u₀ := 2
  v₀ := 4
  gen_g := 2
  c₁_u := (-4 : ℚ)
  c₁_v := (2 : ℚ)
  c₂_u := ((19 : ℚ) / 5)
  c₂_v := ((-18 : ℚ) / 5)
  c₃_u := (0 : ℚ)
  c₃_v := (0 : ℚ)
  hPoly := hPoly_neg16
  hEll := isElliptic_neg16
  hj := by
    let _ := isElliptic_neg16
    rw [WeierstrassCurve.j_eq, inv_mul_eq_div]
    dsimp [shortWeierstrassCurve, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.Δ, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    norm_num
  hA_ne := by decide
  hB_ne := by decide
  hd_neg := by decide
  hq_prime := by decide
  hq_eq := by decide
  hm_pos := by decide
  hΔ_neg := by decide
  hPoly_monic := fun _ ↦ by
    unfold hPoly_neg16
    refine (poly_monic_and_deg_of_add_lt (by decide : 0 < 2) (monic_X_pow 2) (natDegree_X_pow 2) ?_).1
    compute_degree!
  hPoly_deg := fun _ ↦ by
    unfold hPoly_neg16
    refine (poly_monic_and_deg_of_add_lt (by decide : 0 < 2) (monic_X_pow 2) (natDegree_X_pow 2) ?_).2
    compute_degree!
  hPoly_map := fun f s ↦ by
    unfold hPoly_neg16; simp [map_ofNat]
  hPoly_top_coeffs := fun s ↦ by
    unfold hPoly_neg16
    simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]; refine ⟨by norm_num, by norm_num, by norm_num⟩
  hα_quad := fun {K} _ _ {s} hs ↦ by
    have hs0 : s ^ 2 - (-1 : K) = 0 := by norm_num only [Int.cast_neg, Int.cast_ofNat] at hs; exact sub_eq_zero.mpr hs
    dsimp only
    have hq : ((((2 : ℤ) : K) + ((4 : ℤ) : K) * s) / 2) ^ 2 - ((2 : ℤ) : K) * ((((2 : ℤ) : K) + ((4 : ℤ) : K) * s) / 2) + ((5 : ℕ) : K) = 0 := by
      norm_num only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Nat.cast_ofNat]; linear_combination ((4 : K)) * hs0
    refine ⟨hq, fun h0 ↦ ?_⟩
    rw [h0] at hq; norm_num at hq
  hgen_cover := by
    intro k hk1 hkm
    have hk_cases : k = 1 ∨ k = 2 := by omega
    rcases hk_cases with rfl | rfl
    · exact ⟨0, by decide, by decide⟩
    · exact ⟨1, by decide, by decide⟩
  hVeluAB := fun {K} _ _ {s} hs ↦ by
    have hs0 : s ^ 2 - (-1 : K) = 0 := by norm_num only [Int.cast_neg, Int.cast_ofNat] at hs; exact sub_eq_zero.mpr hs
    dsimp only; norm_num only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Nat.cast_ofNat, Rat.cast_div, Rat.cast_neg, Rat.cast_ofNat, Rat.cast_intCast, Rat.cast_zero, Rat.cast_one]
    refine ⟨?_, ?_⟩
    · linear_combination ((((176 : K) * s ^ 2) + ((352 : K) * s) + (-32 : K))) * hs0
    · linear_combination ((((-896 : K) * s ^ 4) + ((-2688 : K) * s ^ 3) + ((-2464 : K) * s ^ 2) + ((1008 : K) * s) + (-224 : K))) * hs0
  hPointOrderAndOrbit := pointOrderAndOrbit_neg16

end Cert_neg16

section Cert_neg19

def hPoly_neg19 {K : Type} [Field K] (s : K) : K[X] :=
  X ^ 2 + ((C ((-19 : K) + (-1 : K) * s) * X) + C (((418 : K) / (5 : K)) + ((38 : K) / (5 : K)) * s))

theorem isElliptic_neg19 : (shortWeierstrassCurve ((-152 : ℤ) : ℚ) ((722 : ℤ) : ℚ)).IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff]
  refine isUnit_iff_ne_zero.mpr ?_
  dsimp [shortWeierstrassCurve, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  norm_num

set_option maxHeartbeats 800000 in
theorem pointOrderAndOrbit_neg19
    {K : Type} [Field K] [CharZero K] [DecidableEq K]
    {s a b : K} (hs : s ^ 2 = ((-19 : ℤ) : K)) (ha : (hPoly_neg19 s).eval a = 0)
    (hns : (shortWeierstrassCurve ((-152 : ℤ) : K) ((722 : ℤ) : K)).toAffine.Nonsingular a b) :
    b ≠ 0 ∧
    (5 : ℕ) • Point.some a b hns = 0 ∧
    ∃ (x_g y_g : K) (hns_g : (shortWeierstrassCurve ((-152 : ℤ) : K) ((722 : ℤ) : K)).toAffine.Nonsingular x_g y_g),
      (2 : ℕ) • Point.some a b hns = Point.some x_g y_g hns_g ∧
      (hPoly_neg19 s).eval x_g = 0 := by
  let _ : (shortWeierstrassCurve (-152 : ℚ) (722 : ℚ)).IsElliptic := isElliptic_neg19
  have hs0 : s ^ 2 - (-19 : K) = 0 := by norm_num only [Int.cast_neg, Int.cast_ofNat] at hs; exact sub_eq_zero.mpr hs
  have ha0 : ((1 : K) / (5 : K)) * (((5 : K) * a ^ 2) + ((((-5 : K) * s) + (-95 : K)) * a) + (((38 : K) * s) + (418 : K))) = 0 := by
    have hev : (hPoly_neg19 s).eval a = ((1 : K) / (5 : K)) * (((5 : K) * a ^ 2) + ((((-5 : K) * s) + (-95 : K)) * a) + (((38 : K) * s) + (418 : K))) := by
      unfold hPoly_neg19; simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X]; ring
    exact hev.symm.trans ha
  have hcub_inv : (((1 : K) / (722 : K)) * (((50 : K) * a) + (((-46 : K) * s) + (-589 : K)))) * (a ^ 3 + (-152 : K) * a + (722 : K)) = 1 := by
    linear_combination (((1 : K) / (722 : K)) * (((50 : K) * a ^ 2) + ((((4 : K) * s) + (361 : K)) * a) + (((57 : K) * s) + (-4997 : K)))) * ha0 + (((1 : K) / (3610 : K)) * (((20 : K) * a ^ 2) + ((133 : K) * a) + (-2166 : K))) * hs0
  have hcub_ne : a ^ 3 + (-152 : K) * a + (722 : K) ≠ 0 := fun h0 ↦
    one_ne_zero (by rw [← hcub_inv, h0, mul_zero])
  have hb : b ≠ 0 := by
    have hc : b ^ 2 = a ^ 3 + (-152 : K) * a + (722 : K) := by simpa using shortCurve_eq_of_affine hns.1
    intro hb0; rw [hb0, zero_pow (by norm_num)] at hc; exact hcub_ne hc.symm
  let x_1 : K := a
  let y_1 : K := 1
  have hns_1 : (shortWeierstrassCurve ((-152 : ℤ) : K) ((722 : ℤ) : K)).toAffine.Nonsingular x_1 (b * y_1) := by
    dsimp only [x_1, y_1]; simpa using hns
  have hP_1 : (1 : ℕ) • Point.some a b hns = Point.some x_1 (b * y_1) hns_1 := by
    dsimp only [x_1, y_1]; rw [one_nsmul]; congr 1; ring
  let x_2 : K := ((-1 : K) * a) + (((1 : K) * s) + (19 : K))
  let y_2 : K := ((1 : K) / (38 : K)) * (((((-27 : K) * s) + (57 : K)) * a) + (((266 : K) * s) + (-1140 : K)))
  let yinv_2 : K := (1 : K)
  let l_2 : K := ((1 : K) / (76 : K)) * (((((9 : K) * s) + (11 : K)) * a) + (((-118 : K) * s) + (38 : K)))
  have hyinv_2 : yinv_2 * y_1 = 1 := by
    dsimp only [yinv_2, y_1]; ring
  have hl_2 : 2 * (a ^ 3 + ((-152 : ℤ) : K) * a + ((722 : ℤ) : K)) * y_1 * l_2 = 3 * x_1 ^ 2 + ((-152 : ℤ) : K) := by
    dsimp only [l_2, x_1, y_1]; norm_num only [Int.cast_neg, Int.cast_ofNat]; linear_combination (((1 : K) / (38 : K)) * (((((9 : K) * s) + (11 : K)) * a ^ 2) + ((((64 : K) * s) + (76 : K)) * a) + (((-912 : K) * s) + (-1178 : K)))) * ha0 + (((1 : K) / (190 : K)) * (((45 : K) * a ^ 3) + ((-22 : K) * a ^ 2) + ((-6992 : K) * a) + (34656 : K))) * hs0
  have hx_2 : x_2 = (a ^ 3 + ((-152 : ℤ) : K) * a + ((722 : ℤ) : K)) * l_2 ^ 2 - 2 * x_1 := by
    dsimp only [l_2, x_1, x_2]; norm_num only [Int.cast_neg, Int.cast_ofNat]; linear_combination (((1 : K) / (2888 : K)) * (((((-99 : K) * s) + (709 : K)) * a ^ 3) + ((((-216 : K) * s) + (-5244 : K)) * a ^ 2) + ((((13072 : K) * s) + (-145312 : K)) * a) + (((-55822 : K) * s) + (1040402 : K)))) * ha0 + (((1 : K) / (28880 : K)) * (((-405 : K) * a ^ 5) + ((9630 : K) * a ^ 4) + ((-2696 : K) * a ^ 3) + ((-1759514 : K) * a ^ 2) + ((16698188 : K) * a) + (-46023168 : K))) * hs0
  have hy_2 : y_2 = -l_2 * (x_2 - x_1) - y_1 := by
    dsimp only [l_2, x_1, y_1, x_2, y_2]; linear_combination (((1 : K) / (38 : K)) * ((((-9 : K) * s) + (-11 : K)))) * ha0 + (((1 : K) / (380 : K)) * (((-45 : K) * a) + (94 : K))) * hs0
  obtain ⟨hns_2, hP_2⟩ := short_double_step (by decide : 2 = 1 + 1) hns hns_1 hP_1 hb hyinv_2 hl_2 hx_2 hy_2
  let inv_3 : K := ((1 : K) / (76 : K)) * (((((1 : K) * s) + (-1 : K)) * a) + (((-9 : K) * s) + (19 : K)))
  let l_3 : K := ((1 : K) / (76 : K)) * (((((-11 : K) * s) + (-9 : K)) * a) + (((136 : K) * s) + (-76 : K)))
  have hinv_3 : inv_3 * (x_2 - x_1) = 1 := by
    dsimp only [inv_3, x_2, x_1]; linear_combination (((1 : K) / (38 : K)) * ((((-1 : K) * s) + (1 : K)))) * ha0 + (((1 : K) / (380 : K)) * (((-5 : K) * a) + (31 : K))) * hs0
  have hl_3 : l_3 * (x_2 - x_1) = y_2 - y_1 := by
    dsimp only [l_3, x_2, x_1, y_2, y_1]; norm_num only [Int.cast_neg, Int.cast_ofNat]; linear_combination (((1 : K) / (38 : K)) * ((((11 : K) * s) + (9 : K)))) * ha0 + (((1 : K) / (380 : K)) * (((55 : K) * a) + (-156 : K))) * hs0
  have hx_3 : x_2 = (a ^ 3 + ((-152 : ℤ) : K) * a + ((722 : ℤ) : K)) * l_3 ^ 2 - x_2 - x_1 := by
    dsimp only [l_3, x_2, x_1, x_2]; norm_num only [Int.cast_neg, Int.cast_ofNat]; linear_combination (((1 : K) / (2888 : K)) * (((((-99 : K) * s) + (1109 : K)) * a ^ 3) + ((((-384 : K) * s) + (-6156 : K)) * a ^ 2) + ((((11780 : K) * s) + (-212420 : K)) * a) + (((-40166 : K) * s) + (1424506 : K)))) * ha0 + (((1 : K) / (28880 : K)) * (((-605 : K) * a ^ 5) + ((13970 : K) * a ^ 4) + ((3164 : K) * a ^ 3) + ((-2563746 : K) * a ^ 2) + ((23561140 : K) * a) + (-63717944 : K))) * hs0
  have hy_3 : (-y_2) = -l_3 * (x_2 - x_1) - y_1 := by
    dsimp only [l_3, x_1, y_1, x_2, y_2]; linear_combination (((1 : K) / (38 : K)) * ((((11 : K) * s) + (9 : K)))) * ha0 + (((1 : K) / (380 : K)) * (((55 : K) * a) + (-156 : K))) * hs0
  obtain ⟨hns_3, hP_3⟩ := short_add_step (by decide : 3 = 2 + 1) hns hns_2 hns_1 hP_2 hP_1 hinv_3 hl_3 hx_3 hy_3
  have hq0 : (5 : ℕ) • Point.some a b hns = 0 := short_close_odd_order (by decide : 5 = 3 + 2) hns_2 hns_3 hP_2 hP_3
  let hr_0 : K := 1
  let hr_1 : K := ((-1 : K) * a)
  have hhr_1 : hr_0 * x_2 + ((-19 : K) + (-1 : K) * s) = hr_1 := by
    dsimp only [hr_0, hr_1, x_2]; ring
  have hhr_2 : hr_1 * x_2 + (((418 : K) / (5 : K)) + ((38 : K) / (5 : K)) * s) = 0 := by
    dsimp only [hr_1, x_2]; linear_combination ((1 : K)) * ha0
  have heval_horner : (hPoly_neg19 s).eval x_2 = ((1 * x_2 + ((-19 : K) + (-1 : K) * s)) * x_2 + (((418 : K) / (5 : K)) + ((38 : K) / (5 : K)) * s)) := by
    unfold hPoly_neg19; simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X]; ring
  have heval_g : (hPoly_neg19 s).eval x_2 = 0 := by
    rw [heval_horner]; change (((hr_0 * x_2 + ((-19 : K) + (-1 : K) * s)) * x_2 + (((418 : K) / (5 : K)) + ((38 : K) / (5 : K)) * s))) = 0
    rw [hhr_1, hhr_2]
  exact ⟨hb, hq0, x_2, b * y_2, hns_2, hP_2, heval_g⟩

def cert_neg19 : OddVeluKernelCert where
  j_num := -884736
  A₀ := -152
  B₀ := 722
  d_sq := -19
  t_tr := -1
  q_norm := 5
  m := 2
  u₀ := -1
  v₀ := 1
  gen_g := 2
  c₁_u := (-19 : ℚ)
  c₁_v := (-1 : ℚ)
  c₂_u := ((418 : ℚ) / 5)
  c₂_v := ((38 : ℚ) / 5)
  c₃_u := (0 : ℚ)
  c₃_v := (0 : ℚ)
  hPoly := hPoly_neg19
  hEll := isElliptic_neg19
  hj := by
    let _ := isElliptic_neg19
    rw [WeierstrassCurve.j_eq, inv_mul_eq_div]
    dsimp [shortWeierstrassCurve, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.Δ, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    norm_num
  hA_ne := by decide
  hB_ne := by decide
  hd_neg := by decide
  hq_prime := by decide
  hq_eq := by decide
  hm_pos := by decide
  hΔ_neg := by decide
  hPoly_monic := fun _ ↦ by
    unfold hPoly_neg19
    refine (poly_monic_and_deg_of_add_lt (by decide : 0 < 2) (monic_X_pow 2) (natDegree_X_pow 2) ?_).1
    compute_degree!
  hPoly_deg := fun _ ↦ by
    unfold hPoly_neg19
    refine (poly_monic_and_deg_of_add_lt (by decide : 0 < 2) (monic_X_pow 2) (natDegree_X_pow 2) ?_).2
    compute_degree!
  hPoly_map := fun f s ↦ by
    unfold hPoly_neg19; simp [map_ofNat]
  hPoly_top_coeffs := fun s ↦ by
    unfold hPoly_neg19
    simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]; refine ⟨by norm_num, by norm_num, by norm_num⟩
  hα_quad := fun {K} _ _ {s} hs ↦ by
    have hs0 : s ^ 2 - (-19 : K) = 0 := by norm_num only [Int.cast_neg, Int.cast_ofNat] at hs; exact sub_eq_zero.mpr hs
    dsimp only
    have hq : ((((-1 : ℤ) : K) + ((1 : ℤ) : K) * s) / 2) ^ 2 - ((-1 : ℤ) : K) * ((((-1 : ℤ) : K) + ((1 : ℤ) : K) * s) / 2) + ((5 : ℕ) : K) = 0 := by
      norm_num only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Nat.cast_ofNat]; linear_combination (((1 : K) / (4 : K)) * ((1 : K))) * hs0
    refine ⟨hq, fun h0 ↦ ?_⟩
    rw [h0] at hq; norm_num at hq
  hgen_cover := by
    intro k hk1 hkm
    have hk_cases : k = 1 ∨ k = 2 := by omega
    rcases hk_cases with rfl | rfl
    · exact ⟨0, by decide, by decide⟩
    · exact ⟨1, by decide, by decide⟩
  hVeluAB := fun {K} _ _ {s} hs ↦ by
    have hs0 : s ^ 2 - (-19 : K) = 0 := by norm_num only [Int.cast_neg, Int.cast_ofNat] at hs; exact sub_eq_zero.mpr hs
    dsimp only; norm_num only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Nat.cast_ofNat, Rat.cast_div, Rat.cast_neg, Rat.cast_ofNat, Rat.cast_intCast, Rat.cast_zero, Rat.cast_one]
    refine ⟨?_, ?_⟩
    · linear_combination (((1 : K) / (2 : K)) * ((((19 : K) * s ^ 2) + ((-76 : K) * s) + (-307 : K)))) * hs0
    · linear_combination (((1 : K) / (32 : K)) * ((((-361 : K) * s ^ 4) + ((2166 : K) * s ^ 3) + ((1444 : K) * s ^ 2) + ((-36174 : K) * s) + (-109459 : K)))) * hs0
  hPointOrderAndOrbit := pointOrderAndOrbit_neg19

end Cert_neg19

section Cert_neg27

def hPoly_neg27 {K : Type} [Field K] (s : K) : K[X] :=
  X ^ 3 + ((C ((-27 : K) + (-3 : K) * s) * X ^ 2) + (C ((222 : K) + (42 : K) * s) * X) + C (((-4036 : K) / (7 : K)) + ((-1020 : K) / (7 : K)) * s))

theorem isElliptic_neg27 : (shortWeierstrassCurve ((-120 : ℤ) : ℚ) ((506 : ℤ) : ℚ)).IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff]
  refine isUnit_iff_ne_zero.mpr ?_
  dsimp [shortWeierstrassCurve, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  norm_num

set_option maxHeartbeats 800000 in
theorem pointOrderAndOrbit_neg27
    {K : Type} [Field K] [CharZero K] [DecidableEq K]
    {s a b : K} (hs : s ^ 2 = ((-3 : ℤ) : K)) (ha : (hPoly_neg27 s).eval a = 0)
    (hns : (shortWeierstrassCurve ((-120 : ℤ) : K) ((506 : ℤ) : K)).toAffine.Nonsingular a b) :
    b ≠ 0 ∧
    (7 : ℕ) • Point.some a b hns = 0 ∧
    ∃ (x_g y_g : K) (hns_g : (shortWeierstrassCurve ((-120 : ℤ) : K) ((506 : ℤ) : K)).toAffine.Nonsingular x_g y_g),
      (3 : ℕ) • Point.some a b hns = Point.some x_g y_g hns_g ∧
      (hPoly_neg27 s).eval x_g = 0 := by
  let _ : (shortWeierstrassCurve (-120 : ℚ) (506 : ℚ)).IsElliptic := isElliptic_neg27
  have hs0 : s ^ 2 - (-3 : K) = 0 := by norm_num only [Int.cast_neg, Int.cast_ofNat] at hs; exact sub_eq_zero.mpr hs
  have ha0 : ((1 : K) / (7 : K)) * (((7 : K) * a ^ 3) + ((((-21 : K) * s) + (-189 : K)) * a ^ 2) + ((((294 : K) * s) + (1554 : K)) * a) + (((-1020 : K) * s) + (-4036 : K))) = 0 := by
    have hev : (hPoly_neg27 s).eval a = ((1 : K) / (7 : K)) * (((7 : K) * a ^ 3) + ((((-21 : K) * s) + (-189 : K)) * a ^ 2) + ((((294 : K) * s) + (1554 : K)) * a) + (((-1020 : K) * s) + (-4036 : K))) := by
      unfold hPoly_neg27; simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X]; ring
    exact hev.symm.trans ha
  have hcub_inv : (((1 : K) / (108 : K)) * (((((107 : K) * s) + (-157 : K)) * a ^ 2) + ((((-1746 : K) * s) + (4194 : K)) * a) + (((6260 : K) * s) + (-21542 : K)))) * (a ^ 3 + (-120 : K) * a + (506 : K)) = 1 := by
    linear_combination (((1 : K) / (108 : K)) * (((((107 : K) * s) + (-157 : K)) * a ^ 2) + ((((672 : K) * s) + (-1008 : K)) * a) + (((-8620 : K) * s) + (12370 : K)))) * ha0 + (((1 : K) / (252 : K)) * (((749 : K) * a ^ 4) + ((-5782 : K) * a ^ 3) + ((-89816 : K) * a ^ 2) + ((1073240 : K) * a) + (-2930800 : K))) * hs0
  have hcub_ne : a ^ 3 + (-120 : K) * a + (506 : K) ≠ 0 := fun h0 ↦
    one_ne_zero (by rw [← hcub_inv, h0, mul_zero])
  have hb : b ≠ 0 := by
    have hc : b ^ 2 = a ^ 3 + (-120 : K) * a + (506 : K) := by simpa using shortCurve_eq_of_affine hns.1
    intro hb0; rw [hb0, zero_pow (by norm_num)] at hc; exact hcub_ne hc.symm
  let x_1 : K := a
  let y_1 : K := 1
  have hns_1 : (shortWeierstrassCurve ((-120 : ℤ) : K) ((506 : ℤ) : K)).toAffine.Nonsingular x_1 (b * y_1) := by
    dsimp only [x_1, y_1]; simpa using hns
  have hP_1 : (1 : ℕ) • Point.some a b hns = Point.some x_1 (b * y_1) hns_1 := by
    dsimp only [x_1, y_1]; rw [one_nsmul]; congr 1; ring
  let x_2 : K := ((1 : K) / (6 : K)) * (((((-4 : K) * s) + (6 : K)) * a ^ 2) + ((((65 : K) * s) + (-159 : K)) * a) + (((-232 : K) * s) + (852 : K)))
  let y_2 : K := ((1 : K) / (6 : K)) * (((((87 : K) * s) + (83 : K)) * a ^ 2) + ((((-2043 : K) * s) + (-943 : K)) * a) + (((9810 : K) * s) + (1748 : K)))
  let yinv_2 : K := (1 : K)
  let l_2 : K := ((1 : K) / (36 : K)) * (((((-30 : K) * s) + (-95 : K)) * a ^ 2) + ((((904 : K) * s) + (1696 : K)) * a) + (((-4912 : K) * s) + (-6632 : K)))
  have hyinv_2 : yinv_2 * y_1 = 1 := by
    dsimp only [yinv_2, y_1]; ring
  have hl_2 : 2 * (a ^ 3 + ((-120 : ℤ) : K) * a + ((506 : ℤ) : K)) * y_1 * l_2 = 3 * x_1 ^ 2 + ((-120 : ℤ) : K) := by
    dsimp only [l_2, x_1, y_1]; norm_num only [Int.cast_neg, Int.cast_ofNat]; linear_combination (((1 : K) / (18 : K)) * (((((-30 : K) * s) + (-95 : K)) * a ^ 2) + ((((-191 : K) * s) + (-599 : K)) * a) + (((2384 : K) * s) + (7624 : K)))) * ha0 + (((1 : K) / (42 : K)) * (((-210 : K) * a ^ 4) + ((1603 : K) * a ^ 3) + ((25206 : K) * a ^ 2) + ((-298572 : K) * a) + (810560 : K))) * hs0
  have hx_2 : x_2 = (a ^ 3 + ((-120 : ℤ) : K) * a + ((506 : ℤ) : K)) * l_2 ^ 2 - 2 * x_1 := by
    dsimp only [l_2, x_1, x_2]; norm_num only [Int.cast_neg, Int.cast_ofNat]; linear_combination (((1 : K) / (1296 : K)) * (((((-5700 : K) * s) + (-6325 : K)) * a ^ 4) + ((((100645 : K) * s) + (40045 : K)) * a ^ 3) + ((((655032 : K) * s) + (819672 : K)) * a ^ 2) + ((((-15142740 : K) * s) + (-7617758 : K)) * a) + (((53270090 : K) * s) + (15464090 : K)))) * ha0 + (((1 : K) / (9072 : K)) * (((-6300 : K) * a ^ 7) + ((259980 : K) * a ^ 6) + ((-3238207 : K) * a ^ 5) + ((-8231086 : K) * a ^ 4) + ((549331064 : K) * a ^ 3) + ((-5159659862 : K) * a ^ 2) + ((20616437332 : K) * a) + (-31124977448 : K))) * hs0
  have hy_2 : y_2 = -l_2 * (x_2 - x_1) - y_1 := by
    dsimp only [l_2, x_1, y_1, x_2, y_2]; linear_combination (((1 : K) / (216 : K)) * (((((200 : K) * s) + (-930 : K)) * a) + (((25 : K) * s) + (15639 : K)))) * ha0 + (((1 : K) / (1512 : K)) * (((840 : K) * a ^ 4) + ((-34762 : K) * a ^ 3) + ((539301 : K) * a ^ 2) + ((-3506406 : K) * a) + (8002588 : K))) * hs0
  obtain ⟨hns_2, hP_2⟩ := short_double_step (by decide : 2 = 1 + 1) hns hns_1 hP_1 hb hyinv_2 hl_2 hx_2 hy_2
  let x_3 : K := ((1 : K) / (6 : K)) * (((((4 : K) * s) + (-6 : K)) * a ^ 2) + ((((-65 : K) * s) + (153 : K)) * a) + (((250 : K) * s) + (-690 : K)))
  let y_3 : K := ((1 : K) / (3 : K)) * (((((-8 : K) * s) + (-2 : K)) * a ^ 2) + ((((169 : K) * s) + (-26 : K)) * a) + (((-755 : K) * s) + (286 : K)))
  let inv_3 : K := ((1 : K) / (72 : K)) * (((((-10 : K) * s) + (-13 : K)) * a ^ 2) + ((((238 : K) * s) + (182 : K)) * a) + (((-1110 : K) * s) + (-610 : K)))
  let l_3 : K := ((1 : K) / (18 : K)) * (((((20 : K) * s) + (54 : K)) * a ^ 2) + ((((-571 : K) * s) + (-939 : K)) * a) + (((3011 : K) * s) + (3621 : K)))
  have hinv_3 : inv_3 * (x_2 - x_1) = 1 := by
    dsimp only [inv_3, x_2, x_1]; linear_combination (((1 : K) / (432 : K)) * (((((-8 : K) * s) + (-198 : K)) * a) + (((695 : K) * s) + (2769 : K)))) * ha0 + (((1 : K) / (3024 : K)) * (((280 : K) * a ^ 4) + ((-11382 : K) * a ^ 3) + ((172557 : K) * a ^ 2) + ((-1104052 : K) * a) + (2511540 : K))) * hs0
  have hl_3 : l_3 * (x_2 - x_1) = y_2 - y_1 := by
    dsimp only [l_3, x_2, x_1, y_2, y_1]; norm_num only [Int.cast_neg, Int.cast_ofNat]; linear_combination (((1 : K) / (9 : K)) * (((((-8 : K) * s) + (47 : K)) * a) + (((-30 : K) * s) + (-767 : K)))) * ha0 + (((1 : K) / (756 : K)) * (((-560 : K) * a ^ 4) + ((23072 : K) * a ^ 3) + ((-355929 : K) * a ^ 2) + ((2305229 : K) * a) + (-5257064 : K))) * hs0
  have hx_3 : x_3 = (a ^ 3 + ((-120 : ℤ) : K) * a + ((506 : ℤ) : K)) * l_3 ^ 2 - x_2 - x_1 := by
    dsimp only [l_3, x_2, x_1, x_3]; norm_num only [Int.cast_neg, Int.cast_ofNat]; linear_combination (((1 : K) / (54 : K)) * (((((-360 : K) * s) + (-286 : K)) * a ^ 4) + ((((5960 : K) * s) + (1000 : K)) * a ^ 3) + ((((41991 : K) * s) + (36921 : K)) * a ^ 2) + ((((-904920 : K) * s) + (-248084 : K)) * a) + (((3113575 : K) * s) + (300215 : K)))) * ha0 + (((1 : K) / (2268 : K)) * (((-2800 : K) * a ^ 7) + ((114520 : K) * a ^ 6) + ((-1403367 : K) * a ^ 5) + ((-3958240 : K) * a ^ 4) + ((240863629 : K) * a ^ 3) + ((-2224253532 : K) * a ^ 2) + ((8764471544 : K) * a) + (-13057121582 : K))) * hs0
  have hy_3 : y_3 = -l_3 * (x_3 - x_1) - y_1 := by
    dsimp only [l_3, x_1, y_1, x_3, y_3]; linear_combination (((1 : K) / (9 : K)) * (((((8 : K) * s) + (-47 : K)) * a) + (686 : K))) * ha0 + (((1 : K) / (756 : K)) * (((560 : K) * a ^ 4) + ((-23072 : K) * a ^ 3) + ((350889 : K) * a ^ 2) + ((-2271335 : K) * a) + (5269250 : K))) * hs0
  obtain ⟨hns_3, hP_3⟩ := short_add_step (by decide : 3 = 2 + 1) hns hns_2 hns_1 hP_2 hP_1 hinv_3 hl_3 hx_3 hy_3
  let inv_4 : K := ((1 : K) / (144 : K)) * (((((-15 : K) * s) + (-23 : K)) * a ^ 2) + ((((380 : K) * s) + (340 : K)) * a) + (((-1904 : K) * s) + (-1064 : K)))
  let l_4 : K := ((1 : K) / (72 : K)) * (((((-65 : K) * s) + (-193 : K)) * a ^ 2) + ((((1904 : K) * s) + (3416 : K)) * a) + (((-10140 : K) * s) + (-13420 : K)))
  have hinv_4 : inv_4 * (x_3 - x_1) = 1 := by
    dsimp only [inv_4, x_3, x_1]; linear_combination (((1 : K) / (432 : K)) * (((((-1 : K) * s) + (159 : K)) * a) + (((-365 : K) * s) + (-2151 : K)))) * ha0 + (((1 : K) / (6048 : K)) * (((-420 : K) * a ^ 4) + ((17423 : K) * a ^ 3) + ((-267204 : K) * a ^ 2) + ((1743900 : K) * a) + (-4076600 : K))) * hs0
  have hl_4 : l_4 * (x_3 - x_1) = y_3 - y_1 := by
    dsimp only [l_4, x_3, x_1, y_3, y_1]; norm_num only [Int.cast_neg, Int.cast_ofNat]; linear_combination (((1 : K) / (216 : K)) * (((((-191 : K) * s) + (969 : K)) * a) + (((365 : K) * s) + (-14313 : K)))) * ha0 + (((1 : K) / (3024 : K)) * (((-1820 : K) * a ^ 4) + ((74865 : K) * a ^ 3) + ((-1136352 : K) * a ^ 2) + ((7341440 : K) * a) + (-17000400 : K))) * hs0
  have hx_4 : x_3 = (a ^ 3 + ((-120 : ℤ) : K) * a + ((506 : ℤ) : K)) * l_4 ^ 2 - x_3 - x_1 := by
    dsimp only [l_4, x_3, x_1, x_3]; norm_num only [Int.cast_neg, Int.cast_ofNat]; linear_combination (((1 : K) / (2592 : K)) * (((((-12545 : K) * s) + (-12287 : K)) * a ^ 4) + ((((213936 : K) * s) + (69164 : K)) * a ^ 3) + ((((1456824 : K) * s) + (1554024 : K)) * a ^ 2) + ((((-32325130 : K) * s) + (-14006758 : K)) * a) + (((112165200 : K) * s) + (28716520 : K)))) * ha0 + (((1 : K) / (36288 : K)) * (((-29575 : K) * a ^ 7) + ((1205750 : K) * a ^ 6) + ((-14693140 : K) * a ^ 5) + ((-42789470 : K) * a ^ 4) + ((2531609548 : K) * a ^ 3) + ((-23254564472 : K) * a ^ 2) + ((91239732240 : K) * a) + (-135370015200 : K))) * hs0
  have hy_4 : (-y_3) = -l_4 * (x_3 - x_1) - y_1 := by
    dsimp only [l_4, x_1, y_1, x_3, y_3]; linear_combination (((1 : K) / (216 : K)) * (((((-191 : K) * s) + (969 : K)) * a) + (((365 : K) * s) + (-14313 : K)))) * ha0 + (((1 : K) / (3024 : K)) * (((-1820 : K) * a ^ 4) + ((74865 : K) * a ^ 3) + ((-1136352 : K) * a ^ 2) + ((7341440 : K) * a) + (-17000400 : K))) * hs0
  obtain ⟨hns_4, hP_4⟩ := short_add_step (by decide : 4 = 3 + 1) hns hns_3 hns_1 hP_3 hP_1 hinv_4 hl_4 hx_4 hy_4
  have hq0 : (7 : ℕ) • Point.some a b hns = 0 := short_close_odd_order (by decide : 7 = 4 + 3) hns_3 hns_4 hP_3 hP_4
  let hr_0 : K := 1
  let hr_1 : K := ((1 : K) / (6 : K)) * (((((4 : K) * s) + (-6 : K)) * a ^ 2) + ((((-65 : K) * s) + (153 : K)) * a) + (((232 : K) * s) + (-852 : K)))
  have hhr_1 : hr_0 * x_3 + ((-27 : K) + (-3 : K) * s) = hr_1 := by
    dsimp only [hr_0, hr_1, x_3]; ring
  let hr_2 : K := ((1 : K) / (6 : K)) * (((((-25 : K) * s) + (39 : K)) * a ^ 2) + ((((404 : K) * s) + (-984 : K)) * a) + (((-1432 : K) * s) + (5208 : K)))
  have hhr_2 : hr_1 * x_3 + ((222 : K) + (42 : K) * s) = hr_2 := by
    dsimp only [hr_1, hr_2, x_3]; linear_combination (((1 : K) / (3 : K)) * (((((-4 : K) * s) + (-1 : K)) * a) + (((56 : K) * s) + (-14 : K)))) * ha0 + (((1 : K) / (252 : K)) * (((112 : K) * a ^ 4) + ((-4648 : K) * a ^ 3) + ((71295 : K) * a ^ 2) + ((-465838 : K) * a) + (1091440 : K))) * hs0
  have hhr_3 : hr_2 * x_3 + (((-4036 : K) / (7 : K)) + ((-1020 : K) / (7 : K)) * s) = 0 := by
    dsimp only [hr_2, x_3]; linear_combination (((1 : K) / (6 : K)) * (((((51 : K) * s) + (11 : K)) * a) + (((-710 : K) * s) + (196 : K)))) * ha0 + (((1 : K) / (252 : K)) * (((-700 : K) * a ^ 4) + ((29113 : K) * a ^ 3) + ((-447090 : K) * a ^ 2) + ((2923120 : K) * a) + (-6851200 : K))) * hs0
  have heval_horner : (hPoly_neg27 s).eval x_3 = (((1 * x_3 + ((-27 : K) + (-3 : K) * s)) * x_3 + ((222 : K) + (42 : K) * s)) * x_3 + (((-4036 : K) / (7 : K)) + ((-1020 : K) / (7 : K)) * s)) := by
    unfold hPoly_neg27; simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X]; ring
  have heval_g : (hPoly_neg27 s).eval x_3 = 0 := by
    rw [heval_horner]; change ((((hr_0 * x_3 + ((-27 : K) + (-3 : K) * s)) * x_3 + ((222 : K) + (42 : K) * s)) * x_3 + (((-4036 : K) / (7 : K)) + ((-1020 : K) / (7 : K)) * s))) = 0
    rw [hhr_1, hhr_2, hhr_3]
  exact ⟨hb, hq0, x_3, b * y_3, hns_3, hP_3, heval_g⟩

def cert_neg27 : OddVeluKernelCert where
  j_num := -12288000
  A₀ := -120
  B₀ := 506
  d_sq := -3
  t_tr := -1
  q_norm := 7
  m := 3
  u₀ := -1
  v₀ := 3
  gen_g := 3
  c₁_u := (-27 : ℚ)
  c₁_v := (-3 : ℚ)
  c₂_u := (222 : ℚ)
  c₂_v := (42 : ℚ)
  c₃_u := ((-4036 : ℚ) / 7)
  c₃_v := ((-1020 : ℚ) / 7)
  hPoly := hPoly_neg27
  hEll := isElliptic_neg27
  hj := by
    let _ := isElliptic_neg27
    rw [WeierstrassCurve.j_eq, inv_mul_eq_div]
    dsimp [shortWeierstrassCurve, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.Δ, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    norm_num
  hA_ne := by decide
  hB_ne := by decide
  hd_neg := by decide
  hq_prime := by decide
  hq_eq := by decide
  hm_pos := by decide
  hΔ_neg := by decide
  hPoly_monic := fun _ ↦ by
    unfold hPoly_neg27
    refine (poly_monic_and_deg_of_add_lt (by decide : 0 < 3) (monic_X_pow 3) (natDegree_X_pow 3) ?_).1
    compute_degree!
  hPoly_deg := fun _ ↦ by
    unfold hPoly_neg27
    refine (poly_monic_and_deg_of_add_lt (by decide : 0 < 3) (monic_X_pow 3) (natDegree_X_pow 3) ?_).2
    compute_degree!
  hPoly_map := fun f s ↦ by
    unfold hPoly_neg27; simp [map_ofNat]
  hPoly_top_coeffs := fun s ↦ by
    unfold hPoly_neg27
    simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]; refine ⟨by norm_num, by norm_num, by norm_num⟩
  hα_quad := fun {K} _ _ {s} hs ↦ by
    have hs0 : s ^ 2 - (-3 : K) = 0 := by norm_num only [Int.cast_neg, Int.cast_ofNat] at hs; exact sub_eq_zero.mpr hs
    dsimp only
    have hq : ((((-1 : ℤ) : K) + ((3 : ℤ) : K) * s) / 2) ^ 2 - ((-1 : ℤ) : K) * ((((-1 : ℤ) : K) + ((3 : ℤ) : K) * s) / 2) + ((7 : ℕ) : K) = 0 := by
      norm_num only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Nat.cast_ofNat]; linear_combination (((1 : K) / (4 : K)) * ((9 : K))) * hs0
    refine ⟨hq, fun h0 ↦ ?_⟩
    rw [h0] at hq; norm_num at hq
  hgen_cover := by
    intro k hk1 hkm
    have hk_cases : k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases hk_cases with rfl | rfl | rfl
    · exact ⟨0, by decide, by decide⟩
    · exact ⟨2, by decide, by decide⟩
    · exact ⟨1, by decide, by decide⟩
  hVeluAB := fun {K} _ _ {s} hs ↦ by
    have hs0 : s ^ 2 - (-3 : K) = 0 := by norm_num only [Int.cast_neg, Int.cast_ofNat] at hs; exact sub_eq_zero.mpr hs
    dsimp only; norm_num only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Nat.cast_ofNat, Rat.cast_div, Rat.cast_neg, Rat.cast_ofNat, Rat.cast_intCast, Rat.cast_zero, Rat.cast_one]
    refine ⟨?_, ?_⟩
    · linear_combination (((1 : K) / (2 : K)) * ((((1215 : K) * s ^ 2) + ((-1620 : K) * s) + (-3375 : K)))) * hs0
    · linear_combination (((1 : K) / (32 : K)) * ((((-184437 : K) * s ^ 4) + ((368874 : K) * s ^ 3) + ((245916 : K) * s ^ 2) + ((-1030482 : K) * s) + (-1558143 : K)))) * hs0
  hPointOrderAndOrbit := pointOrderAndOrbit_neg27

end Cert_neg27

section Cert_neg28

def hPoly_neg28 {K : Type} [Field K] (_s : K) : K[X] :=
  X ^ 3 + ((C (-63 : K) * X ^ 2) + (C (1211 : K) * X) + C (-7357 : K))

theorem isElliptic_neg28 : (shortWeierstrassCurve ((-595 : ℤ) : ℚ) ((5586 : ℤ) : ℚ)).IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff]
  refine isUnit_iff_ne_zero.mpr ?_
  dsimp [shortWeierstrassCurve, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  norm_num

set_option maxHeartbeats 800000 in
theorem pointOrderAndOrbit_neg28
    {K : Type} [Field K] [CharZero K] [DecidableEq K]
    {s a b : K} (hs : s ^ 2 = ((-7 : ℤ) : K)) (ha : (hPoly_neg28 s).eval a = 0)
    (hns : (shortWeierstrassCurve ((-595 : ℤ) : K) ((5586 : ℤ) : K)).toAffine.Nonsingular a b) :
    b ≠ 0 ∧
    (7 : ℕ) • Point.some a b hns = 0 ∧
    ∃ (x_g y_g : K) (hns_g : (shortWeierstrassCurve ((-595 : ℤ) : K) ((5586 : ℤ) : K)).toAffine.Nonsingular x_g y_g),
      (3 : ℕ) • Point.some a b hns = Point.some x_g y_g hns_g ∧
      (hPoly_neg28 s).eval x_g = 0 := by
  let _ : (shortWeierstrassCurve (-595 : ℚ) (5586 : ℚ)).IsElliptic := isElliptic_neg28
  have hs0 : s ^ 2 - (-7 : K) = 0 := by norm_num only [Int.cast_neg, Int.cast_ofNat] at hs; exact sub_eq_zero.mpr hs
  have ha0 : ((1 : K) * a ^ 3) + ((-63 : K) * a ^ 2) + ((1211 : K) * a) + (-7357 : K) = 0 := by
    have hev : (hPoly_neg28 s).eval a = ((1 : K) * a ^ 3) + ((-63 : K) * a ^ 2) + ((1211 : K) * a) + (-7357 : K) := by
      unfold hPoly_neg28; simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X]; ring
    exact hev.symm.trans ha
  have hcub_inv : (((1 : K) / (448 : K)) * (((27 : K) * a ^ 2) + ((-1317 : K) * a) + (13966 : K))) * (a ^ 3 + (-595 : K) * a + (5586 : K)) = 1 := by
    linear_combination (((1 : K) / (448 : K)) * (((27 : K) * a ^ 2) + ((384 : K) * a) + (-10604 : K))) * ha0
  have hcub_ne : a ^ 3 + (-595 : K) * a + (5586 : K) ≠ 0 := fun h0 ↦
    one_ne_zero (by rw [← hcub_inv, h0, mul_zero])
  have hb : b ≠ 0 := by
    have hc : b ^ 2 = a ^ 3 + (-595 : K) * a + (5586 : K) := by simpa using shortCurve_eq_of_affine hns.1
    intro hb0; rw [hb0, zero_pow (by norm_num)] at hc; exact hcub_ne hc.symm
  let x_1 : K := a
  let y_1 : K := 1
  have hns_1 : (shortWeierstrassCurve ((-595 : ℤ) : K) ((5586 : ℤ) : K)).toAffine.Nonsingular x_1 (b * y_1) := by
    dsimp only [x_1, y_1]; simpa using hns
  have hP_1 : (1 : ℕ) • Point.some a b hns = Point.some x_1 (b * y_1) hns_1 := by
    dsimp only [x_1, y_1]; rw [one_nsmul]; congr 1; ring
  let x_2 : K := ((1 : K) / (4 : K)) * (((3 : K) * a ^ 2) + ((-146 : K) * a) + (1603 : K))
  let y_2 : K := ((1 : K) / (16 : K)) * (((-117 : K) * a ^ 2) + ((5706 : K) * a) + (-60485 : K))
  let yinv_2 : K := (1 : K)
  let l_2 : K := ((1 : K) / (448 : K)) * (((159 : K) * a ^ 2) + ((-7770 : K) * a) + (82747 : K))
  have hyinv_2 : yinv_2 * y_1 = 1 := by
    dsimp only [yinv_2, y_1]; ring
  have hl_2 : 2 * (a ^ 3 + ((-595 : ℤ) : K) * a + ((5586 : ℤ) : K)) * y_1 * l_2 = 3 * x_1 ^ 2 + ((-595 : ℤ) : K) := by
    dsimp only [l_2, x_1, y_1]; norm_num only [Int.cast_neg, Int.cast_ofNat]; linear_combination (((1 : K) / (224 : K)) * (((159 : K) * a ^ 2) + ((2247 : K) * a) + (-62846 : K))) * ha0
  have hx_2 : x_2 = (a ^ 3 + ((-595 : ℤ) : K) * a + ((5586 : ℤ) : K)) * l_2 ^ 2 - 2 * x_1 := by
    dsimp only [l_2, x_1, x_2]; norm_num only [Int.cast_neg, Int.cast_ofNat]; linear_combination (((1 : K) / (200704 : K)) * (((-25281 : K) * a ^ 4) + ((878157 : K) * a ^ 3) + ((14294931 : K) * a ^ 2) + ((-674352777 : K) * a) + (5198807978 : K))) * ha0
  have hy_2 : y_2 = -l_2 * (x_2 - x_1) - y_1 := by
    dsimp only [l_2, x_1, y_1, x_2, y_2]; linear_combination (((1 : K) / (1792 : K)) * (((477 : K) * a) + (-17109 : K))) * ha0
  obtain ⟨hns_2, hP_2⟩ := short_double_step (by decide : 2 = 1 + 1) hns hns_1 hP_1 hb hyinv_2 hl_2 hx_2 hy_2
  let x_3 : K := ((1 : K) / (4 : K)) * (((-3 : K) * a ^ 2) + ((142 : K) * a) + (-1351 : K))
  let y_3 : K := ((1 : K) / (8 : K)) * (((9 : K) * a ^ 2) + ((-432 : K) * a) + (4423 : K))
  let inv_3 : K := ((1 : K) / (448 : K)) * (((15 : K) * a ^ 2) + ((-714 : K) * a) + (7147 : K))
  let l_3 : K := ((1 : K) / (64 : K)) * (((-27 : K) * a ^ 2) + ((1314 : K) * a) + (-13863 : K))
  have hinv_3 : inv_3 * (x_2 - x_1) = 1 := by
    dsimp only [inv_3, x_2, x_1]; linear_combination (((1 : K) / (1792 : K)) * (((45 : K) * a) + (-1557 : K))) * ha0
  have hl_3 : l_3 * (x_2 - x_1) = y_2 - y_1 := by
    dsimp only [l_3, x_2, x_1, y_2, y_1]; norm_num only [Int.cast_neg, Int.cast_ofNat]; linear_combination (((1 : K) / (256 : K)) * (((-81 : K) * a) + (2889 : K))) * ha0
  have hx_3 : x_3 = (a ^ 3 + ((-595 : ℤ) : K) * a + ((5586 : ℤ) : K)) * l_3 ^ 2 - x_2 - x_1 := by
    dsimp only [l_3, x_2, x_1, x_3]; norm_num only [Int.cast_neg, Int.cast_ofNat]; linear_combination (((1 : K) / (4096 : K)) * (((-729 : K) * a ^ 4) + ((25029 : K) * a ^ 3) + ((418203 : K) * a ^ 2) + ((-19185633 : K) * a) + (145919898 : K))) * ha0
  have hy_3 : y_3 = -l_3 * (x_3 - x_1) - y_1 := by
    dsimp only [l_3, x_1, y_1, x_3, y_3]; linear_combination (((1 : K) / (256 : K)) * (((81 : K) * a) + (-2565 : K))) * ha0
  obtain ⟨hns_3, hP_3⟩ := short_add_step (by decide : 3 = 2 + 1) hns hns_2 hns_1 hP_2 hP_1 hinv_3 hl_3 hx_3 hy_3
  let inv_4 : K := ((1 : K) / (112 : K)) * (((3 : K) * a ^ 2) + ((-147 : K) * a) + (1568 : K))
  let l_4 : K := ((1 : K) / (448 : K)) * (((165 : K) * a ^ 2) + ((-8022 : K) * a) + (84497 : K))
  have hinv_4 : inv_4 * (x_3 - x_1) = 1 := by
    dsimp only [inv_4, x_3, x_1]; linear_combination (((1 : K) / (448 : K)) * (((-9 : K) * a) + (288 : K))) * ha0
  have hl_4 : l_4 * (x_3 - x_1) = y_3 - y_1 := by
    dsimp only [l_4, x_3, x_1, y_3, y_1]; norm_num only [Int.cast_neg, Int.cast_ofNat]; linear_combination (((1 : K) / (1792 : K)) * (((-495 : K) * a) + (15651 : K))) * ha0
  have hx_4 : x_3 = (a ^ 3 + ((-595 : ℤ) : K) * a + ((5586 : ℤ) : K)) * l_4 ^ 2 - x_3 - x_1 := by
    dsimp only [l_4, x_3, x_1, x_3]; norm_num only [Int.cast_neg, Int.cast_ofNat]; linear_combination (((1 : K) / (200704 : K)) * (((-27225 : K) * a ^ 4) + ((932085 : K) * a ^ 3) + ((15653211 : K) * a ^ 2) + ((-714425649 : K) * a) + (5421060218 : K))) * ha0
  have hy_4 : (-y_3) = -l_4 * (x_3 - x_1) - y_1 := by
    dsimp only [l_4, x_1, y_1, x_3, y_3]; linear_combination (((1 : K) / (1792 : K)) * (((-495 : K) * a) + (15651 : K))) * ha0
  obtain ⟨hns_4, hP_4⟩ := short_add_step (by decide : 4 = 3 + 1) hns hns_3 hns_1 hP_3 hP_1 hinv_4 hl_4 hx_4 hy_4
  have hq0 : (7 : ℕ) • Point.some a b hns = 0 := short_close_odd_order (by decide : 7 = 4 + 3) hns_3 hns_4 hP_3 hP_4
  let hr_0 : K := 1
  let hr_1 : K := ((1 : K) / (4 : K)) * (((-3 : K) * a ^ 2) + ((142 : K) * a) + (-1603 : K))
  have hhr_1 : hr_0 * x_3 + (-63 : K) = hr_1 := by
    dsimp only [hr_0, hr_1, x_3]; ring
  let hr_2 : K := ((1 : K) / (4 : K)) * (((43 : K) * a ^ 2) + ((-2030 : K) * a) + (22071 : K))
  have hhr_2 : hr_1 * x_3 + (1211 : K) = hr_2 := by
    dsimp only [hr_1, hr_2, x_3]; linear_combination (((1 : K) / (16 : K)) * (((9 : K) * a) + (-285 : K))) * ha0
  have hhr_3 : hr_2 * x_3 + (-7357 : K) = 0 := by
    dsimp only [hr_2, x_3]; linear_combination (((1 : K) / (16 : K)) * (((-129 : K) * a) + (4069 : K))) * ha0
  have heval_horner : (hPoly_neg28 s).eval x_3 = (((1 * x_3 + (-63 : K)) * x_3 + (1211 : K)) * x_3 + (-7357 : K)) := by
    unfold hPoly_neg28; simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X]; ring
  have heval_g : (hPoly_neg28 s).eval x_3 = 0 := by
    rw [heval_horner]; change ((((hr_0 * x_3 + (-63 : K)) * x_3 + (1211 : K)) * x_3 + (-7357 : K))) = 0
    rw [hhr_1, hhr_2, hhr_3]
  exact ⟨hb, hq0, x_3, b * y_3, hns_3, hP_3, heval_g⟩

def cert_neg28 : OddVeluKernelCert where
  j_num := 16581375
  A₀ := -595
  B₀ := 5586
  d_sq := -7
  t_tr := 0
  q_norm := 7
  m := 3
  u₀ := 0
  v₀ := 2
  gen_g := 3
  c₁_u := (-63 : ℚ)
  c₁_v := (0 : ℚ)
  c₂_u := (1211 : ℚ)
  c₂_v := (0 : ℚ)
  c₃_u := (-7357 : ℚ)
  c₃_v := (0 : ℚ)
  hPoly := hPoly_neg28
  hEll := isElliptic_neg28
  hj := by
    let _ := isElliptic_neg28
    rw [WeierstrassCurve.j_eq, inv_mul_eq_div]
    dsimp [shortWeierstrassCurve, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.Δ, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    norm_num
  hA_ne := by decide
  hB_ne := by decide
  hd_neg := by decide
  hq_prime := by decide
  hq_eq := by decide
  hm_pos := by decide
  hΔ_neg := by decide
  hPoly_monic := fun _ ↦ by
    unfold hPoly_neg28
    refine (poly_monic_and_deg_of_add_lt (by decide : 0 < 3) (monic_X_pow 3) (natDegree_X_pow 3) ?_).1
    compute_degree!
  hPoly_deg := fun _ ↦ by
    unfold hPoly_neg28
    refine (poly_monic_and_deg_of_add_lt (by decide : 0 < 3) (monic_X_pow 3) (natDegree_X_pow 3) ?_).2
    compute_degree!
  hPoly_map := fun f s ↦ by
    unfold hPoly_neg28; simp [map_ofNat]
  hPoly_top_coeffs := fun s ↦ by
    unfold hPoly_neg28
    simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]; refine ⟨by norm_num, by norm_num, by norm_num⟩
  hα_quad := fun {K} _ _ {s} hs ↦ by
    have hs0 : s ^ 2 - (-7 : K) = 0 := by norm_num only [Int.cast_neg, Int.cast_ofNat] at hs; exact sub_eq_zero.mpr hs
    dsimp only
    have hq : ((((0 : ℤ) : K) + ((2 : ℤ) : K) * s) / 2) ^ 2 - ((0 : ℤ) : K) * ((((0 : ℤ) : K) + ((2 : ℤ) : K) * s) / 2) + ((7 : ℕ) : K) = 0 := by
      norm_num only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Nat.cast_ofNat]; linear_combination ((1 : K)) * hs0
    refine ⟨hq, fun h0 ↦ ?_⟩
    rw [h0] at hq; norm_num at hq
  hgen_cover := by
    intro k hk1 hkm
    have hk_cases : k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases hk_cases with rfl | rfl | rfl
    · exact ⟨0, by decide, by decide⟩
    · exact ⟨2, by decide, by decide⟩
    · exact ⟨1, by decide, by decide⟩
  hVeluAB := fun {K} _ _ {s} hs ↦ by
    have hs0 : s ^ 2 - (-7 : K) = 0 := by norm_num only [Int.cast_neg, Int.cast_ofNat] at hs; exact sub_eq_zero.mpr hs
    dsimp only; norm_num only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Nat.cast_ofNat, Rat.cast_div, Rat.cast_neg, Rat.cast_ofNat, Rat.cast_intCast, Rat.cast_zero, Rat.cast_one]
    refine ⟨?_, ?_⟩
    · linear_combination ((((595 : K) * s ^ 2) + (-4165 : K))) * hs0
    · linear_combination ((((-5586 : K) * s ^ 4) + ((39102 : K) * s ^ 2) + (-273714 : K))) * hs0
  hPointOrderAndOrbit := pointOrderAndOrbit_neg28

end Cert_neg28

section Cert_neg43

def hPoly_neg43 {K : Type} [Field K] (s : K) : K[X] :=
  X ^ 5 + ((C ((-258 : K) + (-6 : K) * s) * X ^ 4) + (C ((23994 : K) + (946 : K) * s) * X ^ 3) + (C ((-1050232 : K) + (-55040 : K) * s) * X ^ 2) + (C ((22084456 : K) + (1405240 : K) * s) * X) + C (((-1985766832 : K) / (11 : K)) + ((-146470384 : K) / (11 : K)) * s))

theorem isElliptic_neg43 : (shortWeierstrassCurve ((-3440 : ℤ) : ℚ) ((77658 : ℤ) : ℚ)).IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff]
  refine isUnit_iff_ne_zero.mpr ?_
  dsimp [shortWeierstrassCurve, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  norm_num

set_option maxHeartbeats 800000 in
theorem pointOrderAndOrbit_neg43
    {K : Type} [Field K] [CharZero K] [DecidableEq K]
    {s a b : K} (hs : s ^ 2 = ((-43 : ℤ) : K)) (ha : (hPoly_neg43 s).eval a = 0)
    (hns : (shortWeierstrassCurve ((-3440 : ℤ) : K) ((77658 : ℤ) : K)).toAffine.Nonsingular a b) :
    b ≠ 0 ∧
    (11 : ℕ) • Point.some a b hns = 0 ∧
    ∃ (x_g y_g : K) (hns_g : (shortWeierstrassCurve ((-3440 : ℤ) : K) ((77658 : ℤ) : K)).toAffine.Nonsingular x_g y_g),
      (2 : ℕ) • Point.some a b hns = Point.some x_g y_g hns_g ∧
      (hPoly_neg43 s).eval x_g = 0 := by
  let _ : (shortWeierstrassCurve (-3440 : ℚ) (77658 : ℚ)).IsElliptic := isElliptic_neg43
  have hs0 : s ^ 2 - (-43 : K) = 0 := by norm_num only [Int.cast_neg, Int.cast_ofNat] at hs; exact sub_eq_zero.mpr hs
  have ha0 : ((1 : K) / (11 : K)) * (((11 : K) * a ^ 5) + ((((-66 : K) * s) + (-2838 : K)) * a ^ 4) + ((((10406 : K) * s) + (263934 : K)) * a ^ 3) + ((((-605440 : K) * s) + (-11552552 : K)) * a ^ 2) + ((((15457640 : K) * s) + (242929016 : K)) * a) + (((-146470384 : K) * s) + (-1985766832 : K))) = 0 := by
    have hev : (hPoly_neg43 s).eval a = ((1 : K) / (11 : K)) * (((11 : K) * a ^ 5) + ((((-66 : K) * s) + (-2838 : K)) * a ^ 4) + ((((10406 : K) * s) + (263934 : K)) * a ^ 3) + ((((-605440 : K) * s) + (-11552552 : K)) * a ^ 2) + ((((15457640 : K) * s) + (242929016 : K)) * a) + (((-146470384 : K) * s) + (-1985766832 : K))) := by
      unfold hPoly_neg43; simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X]; ring
    exact hev.symm.trans ha
  have hcub_inv : (((1 : K) / (13675204 : K)) * (((((55619 : K) * s) + (521375 : K)) * a ^ 4) + ((((-15591456 : K) * s) + (-102520901 : K)) * a ^ 3) + ((((1299148508 : K) * s) + (6779033076 : K)) * a ^ 2) + ((((-43074200456 : K) * s) + (-186653014712 : K)) * a) + (((501165266944 : K) * s) + (1842327140202 : K)))) * (a ^ 3 + (-3440 : K) * a + (77658 : K)) = 1 := by
    linear_combination (((1 : K) / (13675204 : K)) * (((((55619 : K) * s) + (521375 : K)) * a ^ 2) + ((((1886496 : K) * s) + (17644147 : K)) * a) + (((-127343038 : K) * s) + (-1196425034 : K)))) * ha0 + (((1 : K) / (75213622 : K)) * (((1835427 : K) * a ^ 6) + ((-227131289 : K) * a ^ 5) + ((2819224738 : K) * a ^ 4) + ((803776656254 : K) * a ^ 3) + ((-49056404334232 : K) * a ^ 2) + ((1122369315722392 : K) * a) + (-9325991837793296 : K))) * hs0
  have hcub_ne : a ^ 3 + (-3440 : K) * a + (77658 : K) ≠ 0 := fun h0 ↦
    one_ne_zero (by rw [← hcub_inv, h0, mul_zero])
  have hb : b ≠ 0 := by
    have hc : b ^ 2 = a ^ 3 + (-3440 : K) * a + (77658 : K) := by simpa using shortCurve_eq_of_affine hns.1
    intro hb0; rw [hb0, zero_pow (by norm_num)] at hc; exact hcub_ne hc.symm
  let x_1 : K := a
  let y_1 : K := 1
  have hns_1 : (shortWeierstrassCurve ((-3440 : ℤ) : K) ((77658 : ℤ) : K)).toAffine.Nonsingular x_1 (b * y_1) := by
    dsimp only [x_1, y_1]; simpa using hns
  have hP_1 : (1 : ℕ) • Point.some a b hns = Point.some x_1 (b * y_1) hns_1 := by
    dsimp only [x_1, y_1]; rw [one_nsmul]; congr 1; ring
  let x_2 : K := ((1 : K) / (14792 : K)) * (((((-464 : K) * s) + (-4343 : K)) * a ^ 4) + ((((130032 : K) * s) + (853808 : K)) * a ^ 3) + ((((-10833248 : K) * s) + (-56446272 : K)) * a ^ 2) + ((((359149760 : K) * s) + (1553899600 : K)) * a) + (((-4178384992 : K) * s) + (-15334038048 : K)))
  let y_2 : K := ((1 : K) / (29584 : K)) * (((((-46101 : K) * s) + (382239 : K)) * a ^ 4) + ((((8041632 : K) * s) + (-97554616 : K)) * a ^ 3) + ((((-472792052 : K) * s) + (7740804100 : K)) * a ^ 2) + ((((11412931000 : K) * s) + (-248269830312 : K)) * a) + (((-95952035584 : K) * s) + (2816170156976 : K)))
  let yinv_2 : K := (1 : K)
  let l_2 : K := ((1 : K) / (318028 : K)) * (((((7321 : K) * s) + (-25757 : K)) * a ^ 4) + ((((-1486467 : K) * s) + (7661009 : K)) * a ^ 3) + ((((100986016 : K) * s) + (-656215647 : K)) * a ^ 2) + ((((-2853739204 : K) * s) + (22144548500 : K)) * a) + (((28926865400 : K) * s) + (-261004943544 : K)))
  have hyinv_2 : yinv_2 * y_1 = 1 := by
    dsimp only [yinv_2, y_1]; ring
  have hl_2 : 2 * (a ^ 3 + ((-3440 : ℤ) : K) * a + ((77658 : ℤ) : K)) * y_1 * l_2 = 3 * x_1 ^ 2 + ((-3440 : ℤ) : K) := by
    dsimp only [l_2, x_1, y_1]; norm_num only [Int.cast_neg, Int.cast_ofNat]; linear_combination (((1 : K) / (159014 : K)) * (((((7321 : K) * s) + (-25757 : K)) * a ^ 2) + ((((247809 : K) * s) + (-873115 : K)) * a) + (((-16796144 : K) * s) + (59007137 : K)))) * ha0 + (((1 : K) / (874577 : K)) * (((241593 : K) * a ^ 6) + ((-29913466 : K) * a ^ 5) + ((372590141 : K) * a ^ 4) + ((105824386492 : K) * a ^ 3) + ((-6463645026428 : K) * a ^ 2) + ((147962713364408 : K) * a) + (-1230068830699648 : K))) * hs0
  have hx_2 : x_2 = (a ^ 3 + ((-3440 : ℤ) : K) * a + ((77658 : ℤ) : K)) * l_2 ^ 2 - 2 * x_1 := by
    dsimp only [l_2, x_1, x_2]; norm_num only [Int.cast_neg, Int.cast_ofNat]; linear_combination (((1 : K) / (2352135088 : K)) * (((((8770558 : K) * s) + (38168598 : K)) * a ^ 6) + ((((-1897634560 : K) * s) + (-5002266712 : K)) * a ^ 5) + ((((77774846996 : K) * s) + (45823042364 : K)) * a ^ 4) + ((((5384933038270 : K) * s) + (18527169999542 : K)) * a ^ 3) + ((((-518701456832672 : K) * s) + (-997783419886723 : K)) * a ^ 2) + ((((14657438517201734 : K) * s) + (19412391123763714 : K)) * a) + (((-141645773123966398 : K) * s) + (-127693404217933894 : K)))) * ha0 + (((1 : K) / (1112559896624 : K)) * (((-589567451 : K) * a ^ 11) + ((264304191558 : K) * a ^ 10) + ((-47852266463375 : K) * a ^ 9) + ((4190903549054002 : K) * a ^ 8) + ((-126759056120702808 : K) * a ^ 7) + ((-9346408588628498170 : K) * a ^ 6) + ((1211507128320512052388 : K) * a ^ 5) + ((-63122739102673565277600 : K) * a ^ 4) + ((1909515811132309505705148 : K) * a ^ 3) + ((-34891924239694194219572912 : K) * a ^ 2) + ((359162135375203444374144368 : K) * a) + (-1606912378081805677804823776 : K))) * hs0
  have hy_2 : y_2 = -l_2 * (x_2 - x_1) - y_1 := by
    dsimp only [l_2, x_1, y_1, x_2, y_2]; linear_combination (((1 : K) / (109401632 : K)) * (((((-461485 : K) * s) + (5998401 : K)) * a ^ 3) + ((((51869419 : K) * s) + (-1260227273 : K)) * a ^ 2) + ((((-1368820720 : K) * s) + (70443221995 : K)) * a) + (((3298602154 : K) * s) + (-1174718221458 : K)))) * ha0 + (((1 : K) / (25873485968 : K)) * (((-18683192 : K) * a ^ 8) + ((8374420065 : K) * a ^ 7) + ((-1580157700242 : K) * a ^ 6) + ((162980641559461 : K) * a ^ 5) + ((-10096804089155718 : K) * a ^ 4) + ((387115105869078922 : K) * a ^ 3) + ((-9020182295983634312 : K) * a ^ 2) + ((117315211575374386664 : K) * a) + (-654384019621870868976 : K))) * hs0
  obtain ⟨hns_2, hP_2⟩ := short_double_step (by decide : 2 = 1 + 1) hns hns_1 hP_1 hb hyinv_2 hl_2 hx_2 hy_2
  let x_3 : K := ((1 : K) / (7396 : K)) * (((((288 : K) * s) + (2451 : K)) * a ^ 4) + ((((-79163 : K) * s) + (-475193 : K)) * a ^ 3) + ((((6527873 : K) * s) + (31057653 : K)) * a ^ 2) + ((((-214868592 : K) * s) + (-846058024 : K)) * a) + (((2485810392 : K) * s) + (8265547720 : K)))
  let y_3 : K := ((1 : K) / (14792 : K)) * (((((-2149 : K) * s) + (34247 : K)) * a ^ 4) + ((((277096 : K) * s) + (-8224266 : K)) * a ^ 3) + ((((-10022440 : K) * s) + (629485944 : K)) * a ^ 2) + ((((52041352 : K) * s) + (-19664233336 : K)) * a) + (((1796458816 : K) * s) + (218377417112 : K)))
  let inv_3 : K := ((1 : K) / (5088448 : K)) * (((((-1659 : K) * s) + (19479 : K)) * a ^ 4) + ((((255678 : K) * s) + (-4787018 : K)) * a ^ 3) + ((((-12920640 : K) * s) + (371382744 : K)) * a ^ 2) + ((((249304368 : K) * s) + (-11715944432 : K)) * a) + (((-1372727184 : K) * s) + (131140753968 : K)))
  let l_3 : K := ((1 : K) / (2544224 : K)) * (((((-56909 : K) * s) + (186577 : K)) * a ^ 4) + ((((11636058 : K) * s) + (-56501054 : K)) * a ^ 3) + ((((-794967488 : K) * s) + (4878342432 : K)) * a ^ 2) + ((((22580609264 : K) * s) + (-165440443568 : K)) * a) + (((-230042196016 : K) * s) + (1956898794384 : K)))
  have hinv_3 : inv_3 * (x_2 - x_1) = 1 := by
    dsimp only [inv_3, x_2, x_1]; linear_combination (((1 : K) / (1750426112 : K)) * (((((-42633 : K) * s) + (-2737155 : K)) * a ^ 3) + ((((24372934 : K) * s) + (509434846 : K)) * a ^ 2) + ((((-1874268864 : K) * s) + (-26257659664 : K)) * a) + (((37624674232 : K) * s) + (410160460136 : K)))) * ha0 + (((1 : K) / (413975775488 : K)) * (((4233768 : K) * a ^ 8) + ((-1899463467 : K) * a ^ 7) + ((358799645787 : K) * a ^ 6) + ((-37055317591270 : K) * a ^ 5) + ((2298968756131124 : K) * a ^ 4) + ((-88283574659581160 : K) * a ^ 3) + ((2060583720538689520 : K) * a ^ 2) + ((-26847314792971174432 : K) * a) + (150031165027220943296 : K))) * hs0
  have hl_3 : l_3 * (x_2 - x_1) = y_2 - y_1 := by
    dsimp only [l_3, x_2, x_1, y_2, y_1]; norm_num only [Int.cast_neg, Int.cast_ofNat]; linear_combination (((1 : K) / (875213056 : K)) * (((((3734513 : K) * s) + (-45250053 : K)) * a ^ 3) + ((((-439328286 : K) * s) + (9572383338 : K)) * a ^ 2) + ((((12824834624 : K) * s) + (-537288116296 : K)) * a) + (((-64013491464 : K) * s) + (8987585311528 : K)))) * ha0 + (((1 : K) / (206987887744 : K)) * (((145231768 : K) * a ^ 8) + ((-65095897053 : K) * a ^ 7) + ((12282461956149 : K) * a ^ 6) + ((-1266789814884418 : K) * a ^ 5) + ((78475463957114620 : K) * a ^ 4) + ((-3008637272293050216 : K) * a ^ 3) + ((70100874647330384976 : K) * a ^ 2) + ((-911674377810023918880 : K) * a) + (5085040991947746008512 : K))) * hs0
  have hx_3 : x_3 = (a ^ 3 + ((-3440 : ℤ) : K) * a + ((77658 : ℤ) : K)) * l_3 ^ 2 - x_2 - x_1 := by
    dsimp only [l_3, x_2, x_1, x_3]; norm_num only [Int.cast_neg, Int.cast_ofNat]; linear_combination (((1 : K) / (75268322816 : K)) * (((((246928151 : K) * s) + (1214538339 : K)) * a ^ 6) + ((((-54271336672 : K) * s) + (-167394922912 : K)) * a ^ 5) + ((((2265649621096 : K) * s) + (2191042169752 : K)) * a ^ 4) + ((((152886587316574 : K) * s) + (602196432939958 : K)) * a ^ 3) + ((((-14930556801861440 : K) * s) + (-34909555037157600 : K)) * a ^ 2) + ((((424169396302637488 : K) * s) + (728377512818679056 : K)) * a) + (((-4114375359955369776 : K) * s) + (-5276651087366674672 : K)))) * ha0 + (((1 : K) / (71203833383936 : K)) * (((-35624977091 : K) * a ^ 11) + ((15969885528960 : K) * a ^ 10) + ((-2891148147551576 : K) * a ^ 9) + ((253180749546290610 : K) * a ^ 8) + ((-7655406374120415856 : K) * a ^ 7) + ((-564803062801177623184 : K) * a ^ 6) + ((73191026323419029355008 : K) * a ^ 5) + ((-3812996183239146233609440 : K) * a ^ 4) + ((115335247221533649837563136 : K) * a ^ 3) + ((-2107292080819341213984074496 : K) * a ^ 2) + ((21689640797190005124585244416 : K) * a) + (-97032308568300154092812823552 : K))) * hs0
  have hy_3 : y_3 = -l_3 * (x_3 - x_1) - y_1 := by
    dsimp only [l_3, x_1, y_1, x_3, y_3]; linear_combination (((1 : K) / (437606528 : K)) * (((((-1994181 : K) * s) + (27024681 : K)) * a ^ 3) + ((((217892132 : K) * s) + (-5651827980 : K)) * a ^ 2) + ((((-5402280576 : K) * s) + (314871163772 : K)) * a) + (((4564571776 : K) * s) + (-5236932226048 : K)))) * ha0 + (((1 : K) / (206987887744 : K)) * (((-180287712 : K) * a ^ 8) + ((80759504903 : K) * a ^ 7) + ((-15226806713591 : K) * a ^ 6) + ((1569095216446054 : K) * a ^ 5) + ((-97105973650417952 : K) * a ^ 4) + ((3718807326998484192 : K) * a ^ 3) + ((-86544624868053508048 : K) * a ^ 2) + ((1124100755610043328128 : K) * a) + (-6261505389030281655680 : K))) * hs0
  obtain ⟨hns_3, hP_3⟩ := short_add_step (by decide : 3 = 2 + 1) hns hns_2 hns_1 hP_2 hP_1 hinv_3 hl_3 hx_3 hy_3
  let x_5 : K := ((1 : K) / (14792 : K)) * (((((76 : K) * s) + (430 : K)) * a ^ 4) + ((((-19565 : K) * s) + (-76927 : K)) * a ^ 3) + ((((1557804 : K) * s) + (4666876 : K)) * a ^ 2) + ((((-50056128 : K) * s) + (-117478064 : K)) * a) + (((568500936 : K) * s) + (1048856344 : K)))
  let y_5 : K := ((1 : K) / (29584 : K)) * (((((505 : K) * s) + (-12627 : K)) * a ^ 4) + ((((-37656 : K) * s) + (2959432 : K)) * a ^ 3) + ((((-1045932 : K) * s) + (-223125796 : K)) * a ^ 2) + ((((124700688 : K) * s) + (6890971536 : K)) * a) + (((-2225308480 : K) * s) + (-75801515248 : K)))
  let inv_5 : K := ((1 : K) / (2544224 : K)) * (((((-3 : K) * s) + (-129 : K)) * a ^ 4) + ((((1247 : K) * s) + (26187 : K)) * a ^ 3) + ((((-98384 : K) * s) + (-1708476 : K)) * a ^ 2) + ((((2788292 : K) * s) + (45699884 : K)) * a) + (((-26078296 : K) * s) + (-435698360 : K)))
  let l_5 : K := ((1 : K) / (2544224 : K)) * (((((-73259 : K) * s) + (300871 : K)) * a ^ 4) + ((((14617248 : K) * s) + (-86301344 : K)) * a ^ 3) + ((((-978924928 : K) * s) + (7269306520 : K)) * a ^ 2) + ((((27295751560 : K) * s) + (-242697151400 : K)) * a) + (((-273028783456 : K) * s) + (2838191273632 : K)))
  have hinv_5 : inv_5 * (x_3 - x_2) = 1 := by
    dsimp only [inv_5, x_3, x_2]; linear_combination (((1 : K) / (875213056 : K)) * (((((-3765 : K) * s) + (-24615 : K)) * a ^ 3) + ((((773353 : K) * s) + (3501533 : K)) * a ^ 2) + ((((-36186736 : K) * s) + (-146862372 : K)) * a) + (((475061076 : K) * s) + (1973482076 : K)))) * ha0 + (((1 : K) / (51746971936 : K)) * (((-4290 : K) * a ^ 8) + ((1637053 : K) * a ^ 7) + ((-248725158 : K) * a ^ 6) + ((18865744535 : K) * a ^ 5) + ((-742848435989 : K) * a ^ 4) + ((12786216435757 : K) * a ^ 3) + ((42462395718120 : K) * a ^ 2) + ((-4591535801058772 : K) * a) + (45907514296479032 : K))) * hs0
  have hl_5 : l_5 * (x_3 - x_2) = y_3 - y_2 := by
    dsimp only [l_5, x_3, x_2, y_3, y_2]; norm_num only [Int.cast_neg, Int.cast_ofNat]; linear_combination (((1 : K) / (875213056 : K)) * (((((-8473805 : K) * s) + (140876625 : K)) * a ^ 3) + ((((770598256 : K) * s) + (-28973080080 : K)) * a ^ 2) + ((((-9041486848 : K) * s) + (1597913999240 : K)) * a) + (((-279233671072 : K) * s) + (-26375433850080 : K)))) * ha0 + (((1 : K) / (51746971936 : K)) * (((-104760370 : K) * a ^ 8) + ((46943208059 : K) * a ^ 7) + ((-8854524725079 : K) * a ^ 6) + ((912888090366560 : K) * a ^ 5) + ((-56526987514359945 : K) * a ^ 4) + ((2166108474677646948 : K) * a ^ 3) + ((-50443426726894149320 : K) * a ^ 2) + ((655656461059532444816 : K) * a) + (-3654880164023992940160 : K))) * hs0
  have hx_5 : x_5 = (a ^ 3 + ((-3440 : ℤ) : K) * a + ((77658 : ℤ) : K)) * l_5 ^ 2 - x_3 - x_2 := by
    dsimp only [l_5, x_3, x_2, x_5]; norm_num only [Int.cast_neg, Int.cast_ofNat]; linear_combination (((1 : K) / (75268322816 : K)) * (((((512593223 : K) * s) + (1630843347 : K)) * a ^ 6) + ((((-107274171712 : K) * s) + (-178485935272 : K)) * a ^ 5) + ((((4218259808588 : K) * s) + (-1181975037596 : K)) * a ^ 4) + ((((309254144800174 : K) * s) + (737200819943366 : K)) * a ^ 3) + ((((-28907404883981376 : K) * s) + (-29094069265428272 : K)) * a ^ 2) + ((((807056531233981880 : K) * s) + (355693603904537960 : K)) * a) + (((-7732709557894258256 : K) * s) + (-266008666955006096 : K)))) * ha0 + (((1 : K) / (71203833383936 : K)) * (((-59035691891 : K) * a ^ 11) + ((26468068500852 : K) * a ^ 10) + ((-4792567973922828 : K) * a ^ 9) + ((419802350070729010 : K) * a ^ 8) + ((-12703690303153716504 : K) * a ^ 7) + ((-935782367083071416536 : K) * a ^ 6) + ((121352546589766723050816 : K) * a ^ 5) + ((-6323990157631084525072320 : K) * a ^ 4) + ((191335661966560609026599424 : K) * a ^ 3) + ((-3496718970080370510166264832 : K) * a ^ 2) + ((35998815188776735640937832960 : K) * a) + (-161083642309326244521343846912 : K))) * hs0
  have hy_5 : y_5 = -l_5 * (x_5 - x_2) - y_2 := by
    dsimp only [l_5, x_2, y_2, x_5, y_5]; linear_combination (((1 : K) / (875213056 : K)) * (((((-4353369 : K) * s) + (72956541 : K)) * a ^ 3) + ((((392261098 : K) * s) + (-14998485742 : K)) * a ^ 2) + ((((-4287499040 : K) * s) + (827148026144 : K)) * a) + (((-152307642256 : K) * s) + (-13652833614640 : K)))) * ha0 + (((1 : K) / (413975775488 : K)) * (((-435158460 : K) * a ^ 8) + ((195024184751 : K) * a ^ 7) + ((-36792605092958 : K) * a ^ 6) + ((3794111808672460 : K) * a ^ 5) + ((-234997250678065480 : K) * a ^ 4) + ((9007776624644890720 : K) * a ^ 3) + ((-209839759028040048480 : K) * a ^ 2) + ((2728474830453727595328 : K) * a) + (-15215669421825652369920 : K))) * hs0
  obtain ⟨hns_5, hP_5⟩ := short_add_step (by decide : 5 = 3 + 2) hns hns_3 hns_2 hP_3 hP_2 hinv_5 hl_5 hx_5 hy_5
  let inv_6 : K := ((1 : K) / (5088448 : K)) * (((((1073 : K) * s) + (-6837 : K)) * a ^ 4) + ((((-199090 : K) * s) + (1812966 : K)) * a ^ 3) + ((((12428032 : K) * s) + (-147032480 : K)) * a ^ 2) + ((((-320838480 : K) * s) + (4789560848 : K)) * a) + (((2932750672 : K) * s) + (-54992129648 : K)))
  let l_6 : K := ((1 : K) / (2544224 : K)) * (((((57507 : K) * s) + (-198703 : K)) * a ^ 4) + ((((-11698838 : K) * s) + (59345074 : K)) * a ^ 3) + ((((796222400 : K) * s) + (-5091391608 : K)) * a ^ 2) + ((((-22543910312 : K) * s) + (171962339912 : K)) * a) + (((229015927056 : K) * s) + (-2027951338032 : K)))
  have hinv_6 : inv_6 * (x_5 - x_1) = 1 := by
    dsimp only [inv_6, x_5, x_1]; linear_combination (((1 : K) / (875213056 : K)) * (((((-677 : K) * s) + (-74959 : K)) * a ^ 3) + ((((577905 : K) * s) + (14077813 : K)) * a ^ 2) + ((((-47055760 : K) * s) + (-729498612 : K)) * a) + (((973247552 : K) * s) + (11419897344 : K)))) * ha0 + (((1 : K) / (827951550976 : K)) * (((897028 : K) * a ^ 8) + ((-401207587 : K) * a ^ 7) + ((75509796626 : K) * a ^ 6) + ((-7764822389324 : K) * a ^ 5) + ((479423632332920 : K) * a ^ 4) + ((-18314948677465776 : K) * a ^ 3) + ((425141593152877280 : K) * a ^ 2) + ((-5507719466622472576 : K) * a) + (30599453592443916160 : K))) * hs0
  have hl_6 : l_6 * (x_5 - x_1) = y_5 - y_1 := by
    dsimp only [l_6, x_5, x_1, y_5, y_1]; norm_num only [Int.cast_neg, Int.cast_ofNat]; linear_combination (((1 : K) / (437606528 : K)) * (((((111937 : K) * s) + (-3178781 : K)) * a ^ 3) + ((((-2477725 : K) * s) + (632578031 : K)) * a ^ 2) + ((((-555756768 : K) * s) + (-34147165332 : K)) * a) + (((17897390684 : K) * s) + (554369287860 : K)))) * ha0 + (((1 : K) / (413975775488 : K)) * (((48075852 : K) * a ^ 8) + ((-21521243161 : K) * a ^ 7) + ((4054600548086 : K) * a ^ 6) + ((-417448332930948 : K) * a ^ 5) + ((25809519466748864 : K) * a ^ 4) + ((-987419236383977792 : K) * a ^ 3) + ((22956102738082295840 : K) * a ^ 2) + ((-297871317718772244992 : K) * a) + (1657597098795862196992 : K))) * hs0
  have hx_6 : x_5 = (a ^ 3 + ((-3440 : ℤ) : K) * a + ((77658 : ℤ) : K)) * l_6 ^ 2 - x_5 - x_1 := by
    dsimp only [l_6, x_5, x_1, x_5]; norm_num only [Int.cast_neg, Int.cast_ofNat]; linear_combination (((1 : K) / (75268322816 : K)) * (((((265739847 : K) * s) + (1194424243 : K)) * a ^ 6) + ((((-57699350240 : K) * s) + (-158930915744 : K)) * a ^ 5) + ((((2373955511616 : K) * s) + (1665030705760 : K)) * a ^ 4) + ((((163483639295614 : K) * s) + (582636953530390 : K)) * a ^ 3) + ((((-15791914659361984 : K) * s) + (-32204594026834240 : K)) * a ^ 2) + ((((446744202775888736 : K) * s) + (643912209533121184 : K)) * a) + (((-4320735195726304816 : K) * s) + (-4413564108277908464 : K)))) * ha0 + (((1 : K) / (71203833383936 : K)) * (((-36377605539 : K) * a ^ 11) + ((16309171062624 : K) * a ^ 10) + ((-2953012260128216 : K) * a ^ 9) + ((258656079367800642 : K) * a ^ 8) + ((-7826184196349671152 : K) * a ^ 7) + ((-576645408993697731216 : K) * a ^ 6) + ((74770563064839289402080 : K) * a ^ 5) + ((-3896282646890818320718432 : K) * a ^ 4) + ((117879057254415254314454784 : K) * a ^ 3) + ((-2154189477224002814105017728 : K) * a ^ 2) + ((22176551138109101559847145216 : K) * a) + (-99229264414185552479075965952 : K))) * hs0
  have hy_6 : (-y_5) = -l_6 * (x_5 - x_1) - y_1 := by
    dsimp only [l_6, x_1, y_1, x_5, y_5]; linear_combination (((1 : K) / (437606528 : K)) * (((((111937 : K) * s) + (-3178781 : K)) * a ^ 3) + ((((-2477725 : K) * s) + (632578031 : K)) * a ^ 2) + ((((-555756768 : K) * s) + (-34147165332 : K)) * a) + (((17897390684 : K) * s) + (554369287860 : K)))) * ha0 + (((1 : K) / (413975775488 : K)) * (((48075852 : K) * a ^ 8) + ((-21521243161 : K) * a ^ 7) + ((4054600548086 : K) * a ^ 6) + ((-417448332930948 : K) * a ^ 5) + ((25809519466748864 : K) * a ^ 4) + ((-987419236383977792 : K) * a ^ 3) + ((22956102738082295840 : K) * a ^ 2) + ((-297871317718772244992 : K) * a) + (1657597098795862196992 : K))) * hs0
  obtain ⟨hns_6, hP_6⟩ := short_add_step (by decide : 6 = 5 + 1) hns hns_5 hns_1 hP_5 hP_1 hinv_6 hl_6 hx_6 hy_6
  have hq0 : (11 : ℕ) • Point.some a b hns = 0 := short_close_odd_order (by decide : 11 = 6 + 5) hns_5 hns_6 hP_5 hP_6
  let hr_0 : K := 1
  let hr_1 : K := ((1 : K) / (14792 : K)) * (((((-464 : K) * s) + (-4343 : K)) * a ^ 4) + ((((130032 : K) * s) + (853808 : K)) * a ^ 3) + ((((-10833248 : K) * s) + (-56446272 : K)) * a ^ 2) + ((((359149760 : K) * s) + (1553899600 : K)) * a) + (((-4178473744 : K) * s) + (-15337854384 : K)))
  have hhr_1 : hr_0 * x_2 + ((-258 : K) + (-6 : K) * s) = hr_1 := by
    dsimp only [hr_0, hr_1, x_2]; ring
  let hr_2 : K := ((1 : K) / (172 : K)) * (((((636 : K) * s) + (5348 : K)) * a ^ 4) + ((((-174609 : K) * s) + (-1034709 : K)) * a ^ 3) + ((((14400528 : K) * s) + (67443264 : K)) * a ^ 2) + ((((-474245624 : K) * s) + (-1830376872 : K)) * a) + (((5490139552 : K) * s) + (17792113440 : K)))
  have hhr_2 : hr_1 * x_2 + ((23994 : K) + (946 : K) * s) = hr_2 := by
    dsimp only [hr_1, hr_2, x_2]; linear_combination (((1 : K) / (5088448 : K)) * (((((93728 : K) * s) + (223347 : K)) * a ^ 3) + ((((-19170926 : K) * s) + (-18357818 : K)) * a ^ 2) + ((((1053894482 : K) * s) + (57244954 : K)) * a) + (((-17349466624 : K) * s) + (11391925672 : K)))) * ha0 + (((1 : K) / (601708976 : K)) * (((592064 : K) * a ^ 8) + ((-265341648 : K) * a ^ 7) + ((50057723859 : K) * a ^ 6) + ((-5161918159222 : K) * a ^ 5) + ((319705450251495 : K) * a ^ 4) + ((-12254237416227036 : K) * a ^ 3) + ((285451680300157644 : K) * a ^ 2) + ((-3711379484364678424 : K) * a) + (20695280283754053760 : K))) * hs0
  let hr_3 : K := ((1 : K) / (172 : K)) * (((((-24513 : K) * s) + (-188469 : K)) * a ^ 4) + ((((6624064 : K) * s) + (35922200 : K)) * a ^ 3) + ((((-541939320 : K) * s) + (-2309637672 : K)) * a ^ 2) + ((((17751982744 : K) * s) + (61802262904 : K)) * a) + (((-204675838976 : K) * s) + (-591430311040 : K)))
  have hhr_3 : hr_2 * x_2 + ((-1050232 : K) + (-55040 : K) * s) = hr_3 := by
    dsimp only [hr_2, hr_3, x_2]; linear_combination (((1 : K) / (2544224 : K)) * (((((-5243620 : K) * s) + (-10536892 : K)) * a ^ 3) + ((((1060789575 : K) * s) + (654328291 : K)) * a ^ 2) + ((((-57906050448 : K) * s) + (16323193880 : K)) * a) + (((947941969612 : K) * s) + (-946359432700 : K)))) * ha0 + (((1 : K) / (13993232 : K)) * (((-1623072 : K) * a ^ 8) + ((727414644 : K) * a ^ 7) + ((-137232404309 : K) * a ^ 6) + ((14151660536123 : K) * a ^ 5) + ((-876513428271316 : K) * a ^ 4) + ((33597611602369696 : K) * a ^ 3) + ((-782653512826650616 : K) * a ^ 2) + ((10176263475610620048 : K) * a) + (-56746829744950234208 : K))) * hs0
  let hr_4 : K := ((((1804 : K) * s) + (12852 : K)) * a ^ 4) + ((((-481388 : K) * s) + (-2415396 : K)) * a ^ 3) + ((((39128194 : K) * s) + (153261546 : K)) * a ^ 2) + ((((-1276056992 : K) * s) + (-4043851752 : K)) * a) + (((14663176472 : K) * s) + (38084918024 : K))
  have hhr_4 : hr_3 * x_2 + ((22084456 : K) + (1405240 : K) * s) = hr_4 := by
    dsimp only [hr_3, hr_4, x_2]; linear_combination (((1 : K) / (59168 : K)) * (((((4509525 : K) * s) + (7661337 : K)) * a ^ 3) + ((((-903890976 : K) * s) + (-296175056 : K)) * a ^ 2) + ((((49044970100 : K) * s) + (-28003879172 : K)) * a) + (((-798998379552 : K) * s) + (1034930386016 : K)))) * ha0 + (((1 : K) / (13993232 : K)) * (((62557176 : K) * a ^ 8) + ((-28036704641 : K) * a ^ 7) + ((5289422671467 : K) * a ^ 6) + ((-545465125604740 : K) * a ^ 5) + ((33785262464544976 : K) * a ^ 4) + ((-1295052200628790808 : K) * a ^ 3) + ((30168901654962549328 : K) * a ^ 2) + ((-392274736286364473824 : K) * a) + (2187543107343076223744 : K))) * hs0
  have hhr_5 : hr_4 * x_2 + (((-1985766832 : K) / (11 : K)) + ((-146470384 : K) / (11 : K)) * s) = 0 := by
    dsimp only [hr_4, x_2]; linear_combination (((1 : K) / (7396 : K)) * (((((-6899050 : K) * s) + (-9911414 : K)) * a ^ 3) + ((((1372002978 : K) * s) + (108664870 : K)) * a ^ 2) + ((((-74057629135 : K) * s) + (60892149973 : K)) * a) + (((1201372159232 : K) * s) + (-1869044247212 : K)))) * ha0 + (((1 : K) / (40678 : K)) * (((-2301904 : K) * a ^ 8) + ((1031671190 : K) * a ^ 7) + ((-194638035592 : K) * a ^ 6) + ((20072087512851 : K) * a ^ 5) + ((-1243253954681387 : K) * a ^ 4) + ((47657100076408648 : K) * a ^ 3) + ((-1110218265738466900 : K) * a ^ 2) + ((14436053800949269496 : K) * a) + (-80505369645733755072 : K))) * hs0
  have heval_horner : (hPoly_neg43 s).eval x_2 = (((((1 * x_2 + ((-258 : K) + (-6 : K) * s)) * x_2 + ((23994 : K) + (946 : K) * s)) * x_2 + ((-1050232 : K) + (-55040 : K) * s)) * x_2 + ((22084456 : K) + (1405240 : K) * s)) * x_2 + (((-1985766832 : K) / (11 : K)) + ((-146470384 : K) / (11 : K)) * s)) := by
    unfold hPoly_neg43; simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X]; ring
  have heval_g : (hPoly_neg43 s).eval x_2 = 0 := by
    rw [heval_horner]; change ((((((hr_0 * x_2 + ((-258 : K) + (-6 : K) * s)) * x_2 + ((23994 : K) + (946 : K) * s)) * x_2 + ((-1050232 : K) + (-55040 : K) * s)) * x_2 + ((22084456 : K) + (1405240 : K) * s)) * x_2 + (((-1985766832 : K) / (11 : K)) + ((-146470384 : K) / (11 : K)) * s))) = 0
    rw [hhr_1, hhr_2, hhr_3, hhr_4, hhr_5]
  exact ⟨hb, hq0, x_2, b * y_2, hns_2, hP_2, heval_g⟩

def cert_neg43 : OddVeluKernelCert where
  j_num := -884736000
  A₀ := -3440
  B₀ := 77658
  d_sq := -43
  t_tr := -1
  q_norm := 11
  m := 5
  u₀ := -1
  v₀ := 1
  gen_g := 2
  c₁_u := (-258 : ℚ)
  c₁_v := (-6 : ℚ)
  c₂_u := (23994 : ℚ)
  c₂_v := (946 : ℚ)
  c₃_u := (-1050232 : ℚ)
  c₃_v := (-55040 : ℚ)
  hPoly := hPoly_neg43
  hEll := isElliptic_neg43
  hj := by
    let _ := isElliptic_neg43
    rw [WeierstrassCurve.j_eq, inv_mul_eq_div]
    dsimp [shortWeierstrassCurve, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.Δ, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    norm_num
  hA_ne := by decide
  hB_ne := by decide
  hd_neg := by decide
  hq_prime := by decide
  hq_eq := by decide
  hm_pos := by decide
  hΔ_neg := by decide
  hPoly_monic := fun _ ↦ by
    unfold hPoly_neg43
    refine (poly_monic_and_deg_of_add_lt (by decide : 0 < 5) (monic_X_pow 5) (natDegree_X_pow 5) ?_).1
    compute_degree!
  hPoly_deg := fun _ ↦ by
    unfold hPoly_neg43
    refine (poly_monic_and_deg_of_add_lt (by decide : 0 < 5) (monic_X_pow 5) (natDegree_X_pow 5) ?_).2
    compute_degree!
  hPoly_map := fun f s ↦ by
    unfold hPoly_neg43; simp [map_ofNat]
  hPoly_top_coeffs := fun s ↦ by
    unfold hPoly_neg43
    simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]; refine ⟨by norm_num, by norm_num, by norm_num⟩
  hα_quad := fun {K} _ _ {s} hs ↦ by
    have hs0 : s ^ 2 - (-43 : K) = 0 := by norm_num only [Int.cast_neg, Int.cast_ofNat] at hs; exact sub_eq_zero.mpr hs
    dsimp only
    have hq : ((((-1 : ℤ) : K) + ((1 : ℤ) : K) * s) / 2) ^ 2 - ((-1 : ℤ) : K) * ((((-1 : ℤ) : K) + ((1 : ℤ) : K) * s) / 2) + ((11 : ℕ) : K) = 0 := by
      norm_num only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Nat.cast_ofNat]; linear_combination (((1 : K) / (4 : K)) * ((1 : K))) * hs0
    refine ⟨hq, fun h0 ↦ ?_⟩
    rw [h0] at hq; norm_num at hq
  hgen_cover := by
    intro k hk1 hkm
    have hk_cases : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
    rcases hk_cases with rfl | rfl | rfl | rfl | rfl
    · exact ⟨0, by decide, by decide⟩
    · exact ⟨1, by decide, by decide⟩
    · exact ⟨3, by decide, by decide⟩
    · exact ⟨2, by decide, by decide⟩
    · exact ⟨4, by decide, by decide⟩
  hVeluAB := fun {K} _ _ {s} hs ↦ by
    have hs0 : s ^ 2 - (-43 : K) = 0 := by norm_num only [Int.cast_neg, Int.cast_ofNat] at hs; exact sub_eq_zero.mpr hs
    dsimp only; norm_num only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Nat.cast_ofNat, Rat.cast_div, Rat.cast_neg, Rat.cast_ofNat, Rat.cast_intCast, Rat.cast_zero, Rat.cast_one]
    refine ⟨?_, ?_⟩
    · linear_combination ((((215 : K) * s ^ 2) + ((-860 : K) * s) + (-9035 : K))) * hs0
    · linear_combination (((1 : K) / (32 : K)) * ((((-38829 : K) * s ^ 4) + ((232974 : K) * s ^ 3) + ((1087212 : K) * s ^ 2) + ((-9725142 : K) * s) + (-71605191 : K)))) * hs0
  hPointOrderAndOrbit := pointOrderAndOrbit_neg43

end Cert_neg43

end TruthMines.AllRationalCmBsdRegulator

end
