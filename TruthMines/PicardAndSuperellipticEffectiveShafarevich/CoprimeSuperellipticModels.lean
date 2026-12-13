import TruthMines.HyperellipticEffectiveShafarevich.MonicPolynomialDiscriminantReduction

/-!
# Coprime Pointed Superelliptic Curves, Nonspecial Picard Models & Weighted Projective Isomorphisms

This module develops the algebraic, weighted-projective, and local DVR good-reduction foundations
for pointed cyclic / superelliptic curves of arbitrary coprime type `(m, n)` (`m ≥ 2`, `n ≥ 3`,
`Nat.Coprime m n`, smooth projective genus `g = (m - 1)(n - 1) / 2 ≥ 1`) over an algebraic number
field `K`, simultaneously encompassing:
- all odd-degree Weierstrass hyperelliptic curves (`m = 2, n = 2g + 1`, Lockhart, *Trans. Amer.
  Math. Soc.* **342**, 1994; von Känel, *J. Théor. Nombres Bordeaux* **26**, 2014),
- all **nonspecial Picard curves** of genus `3` (`m = 3, n = 4`, smooth non-hyperelliptic plane
  quartics with a cyclic `ℤ / 3ℤ`-action, Bouw–Koutsianas–Sijsling–Wewers, *J. London Math. Soc.*
  (2) **102**, 2020, 368–404, Theorem 1.18, Lemma 1.21, Lemma 2.1.4 & Lemma 2.2.3), and
- all higher-genus non-hyperelliptic pointed superelliptic curves (`m ≥ 3, n ≥ 3, gcd(m, n) = 1`).

## Main Definitions and Theorems

1. **Exact All-Degree Binomial Discriminant Identity (`discr_X_pow_add_C`)**:
   For every degree `n ≥ 1` (even or odd) and `c ≠ 0` over a characteristic-zero field `F`,
   `(X ^ n + C c).discr = (-1)^{n(n - 1)/2} * n^n * c^{n - 1}`.
2. **Tschirnhaus-Completable Generalized Long Weierstrass Models (`CoprimeSuperellipticCurve K m n`)
   & Weighted Variable-Change Group (`CoprimeSuperellipticChange K m n`)**:
   Represents `Y^m + ∑_{j=1}^{m-1} A_j(X) Y^j = P(X)` (`A_j(X) = C(m, j) (Q(X)/m)^{m-j}`,
   `m * deg Q < n`) with completed degree-`n` monic separable polynomial
   `completedPoly = P + (Q / m)^m` and Lockhart–Bouw–Wewers Weierstrass discriminant
   `W.Δ = m^{m(n - 1)} * W.completedPoly.discr^{m - 1}` (recovering `2^{4g} discr(P + Q²/4)` for
   `m = 2, n = 2g + 1` and Bouw–Koutsianas–Sijsling–Wewers's ternary quartic discriminant
   `3^9 discr(f)^2` up to sign for Picard curves `m = 3, n = 4`). Proves the `Group` and
   `MulAction` laws of `(X, Y) = (u^m X' + r, u^n Y' + H(X'))`, rational-point covariance
   (`smul_evalLHS_eq_iff`), exact discriminant scaling
   `(chg • W).Δ = (u⁻¹)^{m(m - 1)n(n - 1)} * W.Δ`, and the **weighted projective isomorphism
   classification** (`depressed_orbit_iff_exists_weighted_unit`, generalizing Bouw et al. 2020
   Proposition 3.3.1 `ℙ(6 : 9 : 12)(K)` to `ℙ(2m : 3m : ... : n m)(K)` for all coprime `(m, n)`).
3. **Local DVR Smooth Reduction & Wild-Characteristic Non-Vacuity**:
   Formalizes `IsLocalIntegral`, `IsGlobalIntegral`, `HasGoodReductionAt`,
   `HasGoodReductionOutside`, and `CoprimeSuperellipticIsoClass`, and establishes both:
   - all-`(m, n)` non-vacuity via `diagonalSuperellipticCurve K m n` (`Y^m = X^n + 1`) outside
     `supp(m * n)`, and
   - **wild residue-characteristic `3` non-vacuity for nonspecial Picard curves**
     (`exists_wildThreePicardCurve_good_at_three`): over `ℚ(√(-3))` (`[K : ℚ] ≤ 2`), the globally
     `𝓞_K`-integral Picard curve `Y³ - √(-3) Y² - Y = X⁴` has `Δ = -2^{16}` and exhibits smooth
     reduction at every triadic place `v ∣ 3`.
-/

set_option autoImplicit false

noncomputable section

open scoped Classical Finset BigOperators NumberField Polynomial
open NumberField Polynomial
open TruthMines.NumberFieldSubexponentialAbc
open TruthMines.UniformAbcAndHyperbolicSiegelSubexponential
open TruthMines.SzpiroAndEffectiveShafarevich
open TruthMines.HyperellipticEffectiveShafarevich

namespace TruthMines.PicardAndSuperellipticEffectiveShafarevich

/-! ## Section 1: Exact All-Degree Discriminant of `X ^ n + C c` -/

private lemma multiset_map_prod_of_nodup' {α β : Type*} [DecidableEq α] [CommMonoid β]
    {s : Multiset α} (hs : s.Nodup) (f : α → β) :
    (s.map f).prod = ∏ x ∈ s.toFinset, f x := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    obtain ⟨ha_not, ht_nodup⟩ := Multiset.nodup_cons.mp hs
    have ha_not_fin : a ∉ t.toFinset := by simpa using ha_not
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.toFinset_cons,
      Finset.prod_insert ha_not_fin, ih ht_nodup]

private lemma neg_one_pow_mul_pred {R : Type*} [CommRing R] (n : ℕ) :
    (-1 : R) ^ (n * (n - 1)) = 1 := by
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have hexp : (k + k) * (k + k - 1) = 2 * (k * (k + k - 1)) := by ring
    rw [hexp, pow_mul, neg_one_sq, one_pow]
  · have hsub : 2 * k + 1 - 1 = 2 * k := by omega
    have hexp : (2 * k + 1) * (2 * k) = 2 * ((2 * k + 1) * k) := by ring
    rw [hsub, hexp, pow_mul, neg_one_sq, one_pow]

/-- **All-Degree Binomial Discriminant Identity**:
For every degree `n ≥ 1` (even or odd) and every nonzero `c : F` over a characteristic-zero field
`F`, `(X ^ n + C c).discr = (-1)^{n(n - 1)/2} * n^n * c^{n - 1}`. -/
theorem discr_X_pow_add_C {F : Type*} [Field F] [CharZero F]
    {n : ℕ} (hn1 : 1 ≤ n) {c : F} (hc : c ≠ 0) :
    (X ^ n + C c : F[X]).discr =
      (-1 : F) ^ (n * (n - 1) / 2) * (n : F) ^ n * c ^ (n - 1) := by
  let f : F[X] := X ^ n + C c
  have hmon : f.Monic := by
    dsimp only [f]
    exact (Polynomial.monic_X_pow n).add_of_left
      (by rw [Polynomial.degree_C hc, Polynomial.degree_X_pow]; exact_mod_cast (show 0 < n by omega))
  have hdeg : f.natDegree = n := by
    dsimp only [f]
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt]
    · exact Polynomial.natDegree_X_pow n
    · rw [Polynomial.natDegree_C, Polynomial.natDegree_X_pow]; omega
  have hsep : f.Separable := separable_X_pow_add_C hn1 hc
  let L := f.SplittingField
  let φ := algebraMap F L
  have hsp : (f.map φ).Splits := Polynomial.SplittingField.splits f
  have hnodup : (f.map φ).roots.Nodup := Polynomial.nodup_roots hsep.map
  let R : Finset L := (f.map φ).roots.toFinset
  have hdeg_L : (f.map φ).natDegree = n := by
    rw [f.natDegree_map_eq_of_injective φ.injective, hdeg]
  have hcard_R : R.card = n := by
    dsimp only [R]
    rw [Multiset.toFinset_card_of_nodup hnodup, ← hsp.natDegree_eq_card_roots, hdeg_L]
  have hfL_prod : f.map φ = ∏ α ∈ R, (X - C α) := by
    have h1 := hsp.eq_prod_roots_of_monic (hmon.map φ)
    rw [multiset_map_prod_of_nodup' hnodup] at h1
    exact h1
  have hprod_roots : ∏ α ∈ R, α = (-1 : L) ^ n * φ c := by
    have hev0 := congrArg (Polynomial.eval 0) hfL_prod
    have hlhs : (f.map φ).eval 0 = φ c := by
      dsimp only [f]
      simp [show n ≠ 0 by omega]
    have hrhs : (∏ α ∈ R, (X - C α : L[X])).eval 0 = ∏ α ∈ R, (-α) := by
      change Polynomial.evalRingHom (0 : L) (∏ α ∈ R, (X - C α : L[X])) = _
      rw [map_prod]
      refine Finset.prod_congr rfl fun α _ => ?_
      change (X - C α : L[X]).eval 0 = -α
      simp
    rw [hlhs, hrhs] at hev0
    have hneg : (∏ α ∈ R, (-α)) = (-1 : L) ^ n * ∏ α ∈ R, α := by
      have h1 : ∀ α ∈ R, (-α : L) = (-1 : L) * α := fun _ _ => by ring
      rw [Finset.prod_congr rfl h1, Finset.prod_mul_distrib, Finset.prod_const, hcard_R]
    rw [hneg] at hev0
    have hsign_sq : (-1 : L) ^ n * (-1 : L) ^ n = 1 := by
      rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
    calc
      (∏ α ∈ R, α) = ((-1 : L) ^ n * (-1 : L) ^ n) * ∏ α ∈ R, α := by rw [hsign_sq, one_mul]
      _ = (-1 : L) ^ n * ((-1 : L) ^ n * ∏ α ∈ R, α) := by ring
      _ = (-1 : L) ^ n * φ c := by rw [← hev0]
  have hprod_deriv :
      (∏ α ∈ R, ∏ β ∈ R.erase α, (α - β)) =
        (n : L) ^ n * (φ c) ^ (n - 1) := by
    have hmon_L : (f.map φ).Monic := hmon.map φ
    have h1 :
        (∏ α ∈ R, ∏ β ∈ R.erase α, (α - β)) = ∏ α ∈ R, (f.map φ).derivative.eval α := by
      refine Finset.prod_congr rfl fun α hα => ?_
      have hα_mem : α ∈ (f.map φ).roots := Multiset.mem_toFinset.mp hα
      rw [hsp.eval_root_derivative hmon_L hα_mem]
      have hmap_nodup : ((f.map φ).roots.erase α).Nodup := hnodup.erase α
      have her_eq : ((f.map φ).roots.erase α).toFinset = R.erase α := by
        ext x
        rw [Multiset.mem_toFinset, Finset.mem_erase, Multiset.mem_toFinset]
        exact hnodup.mem_erase_iff
      rw [multiset_map_prod_of_nodup' hmap_nodup, her_eq]
    have hf_deriv : f.derivative = C (n : F) * X ^ (n - 1) := by
      dsimp only [f]
      rw [Polynomial.derivative_add, Polynomial.derivative_C, add_zero, Polynomial.derivative_X_pow]
    have hderiv : (f.map φ).derivative = C (n : L) * X ^ (n - 1) := by
      rw [Polynomial.derivative_map, hf_deriv, Polynomial.map_mul, Polynomial.map_C,
        map_natCast, Polynomial.map_pow, Polynomial.map_X]
    rw [h1, hderiv]
    have hev : ∀ α ∈ R, (C (n : L) * X ^ (n - 1) : L[X]).eval α =
        (n : L) * α ^ (n - 1) := fun α _ => by simp
    have hpow_prod : (∏ α ∈ R, α ^ (n - 1)) = (∏ α ∈ R, α) ^ (n - 1) :=
      Finset.prod_pow R (n - 1) (fun α : L => α)
    rw [Finset.prod_congr rfl hev, Finset.prod_mul_distrib, Finset.prod_const, hcard_R,
      hpow_prod, hprod_roots, mul_pow, ← pow_mul, neg_one_pow_mul_pred, one_mul]
  have hdiscr_prod := prod_root_diffs_eq_sign_mul_discr hmon hsep (by rw [hdeg]; exact hn1) hsp
  dsimp only at hdiscr_prod
  rw [hdeg, hprod_deriv] at hdiscr_prod
  apply φ.injective
  have hsign_sq :
      (-1 : L) ^ (n * (n - 1) / 2) * (-1 : L) ^ (n * (n - 1) / 2) = 1 := by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  rw [map_mul, map_mul, map_pow, map_neg, map_one, map_pow, map_natCast, map_pow]
  calc
    φ f.discr
      = ((-1 : L) ^ (n * (n - 1) / 2) * (-1 : L) ^ (n * (n - 1) / 2)) * φ f.discr := by
          rw [hsign_sq, one_mul]
    _ = (-1 : L) ^ (n * (n - 1) / 2) * ((-1 : L) ^ (n * (n - 1) / 2) * φ f.discr) := by ring
    _ = (-1 : L) ^ (n * (n - 1) / 2) * (n : L) ^ n * φ c ^ (n - 1) := by
          rw [← hdiscr_prod]; ring

/-! ## Section 2: Coprime Pointed Superelliptic Curves & Variable-Change Group Action -/

/-- Smooth projective genus `(m - 1)(n - 1) / 2` of a coprime pointed superelliptic curve
`Y^m = P(X)` (`m ≥ 2`, `n = deg P ≥ 3`, `gcd(m, n) = 1`). -/
def superellipticGenus (m n : ℕ) : ℕ :=
  (m - 1) * (n - 1) / 2

lemma two_mul_superellipticGenus {m n : ℕ} (hcop : Nat.Coprime m n) :
    2 * superellipticGenus m n = (m - 1) * (n - 1) := by
  unfold superellipticGenus
  rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rcases Nat.even_or_odd n with ⟨l, rfl⟩ | ⟨l, rfl⟩
    · exfalso
      have hdvd : 2 ∣ Nat.gcd (k + k) (l + l) :=
        Nat.dvd_gcd ⟨k, by ring⟩ ⟨l, by ring⟩
      rw [hcop.gcd_eq_one] at hdvd
      omega
    · have hsub : 2 * l + 1 - 1 = 2 * l := by omega
      have hmul : (k + k - 1) * (2 * l) = 2 * ((k + k - 1) * l) := by ring
      rw [hsub, hmul, Nat.mul_div_right _ (by decide : 0 < 2)]
  · have hsub : 2 * k + 1 - 1 = 2 * k := by omega
    have hmul : (2 * k) * (n - 1) = 2 * (k * (n - 1)) := by ring
    rw [hsub, hmul, Nat.mul_div_right _ (by decide : 0 < 2)]

lemma one_le_superellipticGenus {m n : ℕ} (hm : 2 ≤ m) (hn : 3 ≤ n) :
    1 ≤ superellipticGenus m n := by
  unfold superellipticGenus
  have hmul : 2 ≤ (m - 1) * (n - 1) := by
    calc
      2 = 1 * 2 := rfl
      _ ≤ (m - 1) * (n - 1) := Nat.mul_le_mul (by omega) (by omega)
  omega

/-- Pointed cyclic / superelliptic curve of coprime type `(m, n)` (`2 ≤ m`, `3 ≤ n`,
`Nat.Coprime m n`) in Tschirnhaus-completable generalized long Weierstrass form
`Y^m + ∑_{j=1}^{m-1} A_j(X) Y^j = P(X)` (`A_j(X) = C(m, j) (Q(X)/m)^{m-j}`, `m * deg Q < n`),
encompassing all odd-degree Weierstrass hyperelliptic curves (`m = 2, n = 2g + 1`) and all
nonspecial Picard curves of genus `3` (`m = 3, n = 4`, Bouw–Koutsianas–Sijsling–Wewers 2020,
Theorem 1.18 & Lemma 2.2.3). -/
structure CoprimeSuperellipticCurve (K : Type*) [Field K] (m n : ℕ) where
  hm : 2 ≤ m
  hn : 3 ≤ n
  coprime_mn : Nat.Coprime m n
  P : K[X]
  Q : K[X]
  monic_P : P.Monic
  natDegree_P : P.natDegree = n
  mul_natDegree_Q_lt : m * Q.natDegree < n
  separable_completed : (P + (C (1 / (m : K)) * Q) ^ m).Separable

@[ext]
lemma CoprimeSuperellipticCurve.ext {K : Type*} [Field K] {m n : ℕ}
    {W₁ W₂ : CoprimeSuperellipticCurve K m n} (hP : W₁.P = W₂.P) (hQ : W₁.Q = W₂.Q) :
    W₁ = W₂ := by
  cases W₁; cases W₂; cases hP; cases hQ; rfl

namespace CoprimeSuperellipticCurve

section Algebraic

variable {K : Type*} [Field K] {m n : ℕ}

/-- Tschirnhaus `Y`-shift polynomial `μ(X) = (1 / m) Q(X)` completing the `m`-th power
`(Y + μ(X))^m = P(X) + μ(X)^m`. -/
def shiftPoly (W : CoprimeSuperellipticCurve K m n) : K[X] :=
  C (1 / (m : K)) * W.Q

/-- Completed monic degree-`n` separable polynomial `P(X) + (Q(X) / m)^m`. -/
def completedPoly (W : CoprimeSuperellipticCurve K m n) : K[X] :=
  W.P + W.shiftPoly ^ m

/-- Long Weierstrass `Y^j`-coefficient `A_j(X) = C(m, j) (Q(X) / m)^{m - j}` (`1 ≤ j ≤ m - 1`), so
that `(Y + Q(X)/m)^m - (Q(X)/m)^m = Y^m + ∑_{j=1}^{m-1} A_j(X) Y^j`. -/
def yCoeff (W : CoprimeSuperellipticCurve K m n) (j : ℕ) : K[X] :=
  C ((m.choose j : ℕ) : K) * W.shiftPoly ^ (m - j)

/-- Affine left-hand side `y^m + ∑_{j=1}^{m-1} A_j(x) y^j` of the long Weierstrass equation at a
point `(x, y) : K × K`. -/
def evalLHS (W : CoprimeSuperellipticCurve K m n) (x y : K) : K :=
  y ^ m + ∑ j ∈ Finset.Icc 1 (m - 1), (W.yCoeff j).eval x * y ^ j

lemma natDegree_shiftPoly_pow_lt (W : CoprimeSuperellipticCurve K m n) :
    (W.shiftPoly ^ m).natDegree < W.P.natDegree := by
  rw [W.natDegree_P]
  calc
    (W.shiftPoly ^ m).natDegree
      ≤ m * W.shiftPoly.natDegree := Polynomial.natDegree_pow_le
    _ ≤ m * W.Q.natDegree := Nat.mul_le_mul_left m (Polynomial.natDegree_C_mul_le _ _)
    _ < n := W.mul_natDegree_Q_lt

lemma completedPoly_natDegree (W : CoprimeSuperellipticCurve K m n) :
    W.completedPoly.natDegree = n := by
  unfold completedPoly
  rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt W.natDegree_shiftPoly_pow_lt, W.natDegree_P]

lemma completedPoly_monic (W : CoprimeSuperellipticCurve K m n) :
    W.completedPoly.Monic :=
  W.monic_P.add_of_left (Polynomial.degree_lt_degree W.natDegree_shiftPoly_pow_lt)

lemma completedPoly_separable (W : CoprimeSuperellipticCurve K m n) :
    W.completedPoly.Separable :=
  W.separable_completed

lemma completedPoly_discr_ne_zero (W : CoprimeSuperellipticCurve K m n) :
    W.completedPoly.discr ≠ 0 := by
  let L := W.completedPoly.SplittingField
  let φ := algebraMap K L
  have hsp : (W.completedPoly.map φ).Splits := Polynomial.SplittingField.splits _
  have hdeg1 : 1 ≤ W.completedPoly.natDegree := by
    rw [W.completedPoly_natDegree]; have := W.hn; omega
  have hprod := prod_root_diffs_eq_sign_mul_discr
    W.completedPoly_monic W.completedPoly_separable hdeg1 hsp
  dsimp only at hprod
  intro h0
  rw [h0, map_zero, mul_zero] at hprod
  rcases Finset.prod_eq_zero_iff.mp hprod with ⟨α, _, hinner0⟩
  rcases Finset.prod_eq_zero_iff.mp hinner0 with ⟨β, hβ_er, hsub0⟩
  exact (Finset.mem_erase.mp hβ_er).1 (sub_eq_zero.mp hsub0).symm

/-- Generalized Lockhart–Bouw–Wewers Weierstrass discriminant
`Δ(W) = m^{m(n - 1)} * discr(completedPoly)^{m - 1}`:
- For `m = 2, n = 2g + 1`, `Δ(W) = 2^{4g} * discr(P + Q²/4)` (Lockhart 1994, Def. 1.6).
- For `m = 3, n = 4` (nonspecial Picard curves), `Δ(W) = 3^9 * discr(completedPoly)^2`
  (Bouw–Koutsianas–Sijsling–Wewers 2020, Lemma 2.1.4 ternary quartic discriminant up to sign). -/
def Δ (W : CoprimeSuperellipticCurve K m n) : K :=
  (m : K) ^ (m * (n - 1)) * (W.completedPoly.discr) ^ (m - 1)

lemma Δ_ne_zero [CharZero K] (W : CoprimeSuperellipticCurve K m n) : W.Δ ≠ 0 := by
  have hm_ne : (m : K) ≠ 0 := Nat.cast_ne_zero.mpr (by have := W.hm; omega)
  exact mul_ne_zero (pow_ne_zero _ hm_ne) (pow_ne_zero _ W.completedPoly_discr_ne_zero)

/-- Predicate that `W` is in depressed short Weierstrass normal form `Y^m = P(X)` with `Q = 0` and
zero subleading coefficient `P.coeff (n - 1) = 0`. -/
def IsDepressed (W : CoprimeSuperellipticCurve K m n) : Prop :=
  W.Q = 0 ∧ W.P.coeff (n - 1) = 0

lemma yCoeff_eq_zero_of_Q_eq_zero {W : CoprimeSuperellipticCurve K m n} (hQ : W.Q = 0)
    {j : ℕ} (hj : j ∈ Finset.Icc 1 (m - 1)) :
    W.yCoeff j = 0 := by
  have hj_le : j ≤ m - 1 := (Finset.mem_Icc.mp hj).2
  have hsub_ne : m - j ≠ 0 := by have := W.hm; omega
  unfold yCoeff shiftPoly
  rw [hQ, mul_zero, zero_pow hsub_ne, mul_zero]

lemma evalLHS_eq_pow_of_Q_eq_zero {W : CoprimeSuperellipticCurve K m n} (hQ : W.Q = 0)
    (x y : K) :
    W.evalLHS x y = y ^ m := by
  unfold evalLHS
  have hsum0 :
      (∑ j ∈ Finset.Icc 1 (m - 1), (W.yCoeff j).eval x * y ^ j) = 0 := by
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [W.yCoeff_eq_zero_of_Q_eq_zero hQ hj, Polynomial.eval_zero, zero_mul]
  rw [hsum0, add_zero]

lemma yCoeff_pred_eq_Q [CharZero K] (W : CoprimeSuperellipticCurve K m n) :
    W.yCoeff (m - 1) = W.Q := by
  have hm2 : 2 ≤ m := W.hm
  have hm_ne : (m : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsub : m - (m - 1) = 1 := by omega
  have hchoose : m.choose (m - 1) = m := by
    rw [← Nat.choose_symm (by omega : m - 1 ≤ m), hsub, Nat.choose_one_right]
  unfold yCoeff shiftPoly
  rw [hsub, pow_one, hchoose, ← mul_assoc, ← Polynomial.C_mul, mul_one_div_cancel hm_ne,
    Polynomial.C_1, one_mul]

/-- Exact binomial completion identity `(y + μ(x))^m = evalLHS W x y + μ(x)^m`. -/
lemma add_shiftPoly_eval_pow (W : CoprimeSuperellipticCurve K m n) (x y : K) :
    (y + W.shiftPoly.eval x) ^ m = W.evalLHS x y + (W.shiftPoly.eval x) ^ m := by
  have hm2 : 2 ≤ m := W.hm
  rw [(Commute.all y (W.shiftPoly.eval x)).add_pow m, Finset.sum_range_succ]
  have htop :
      y ^ m * (W.shiftPoly.eval x) ^ (m - m) * ((m.choose m : ℕ) : K) = y ^ m := by
    simp
  rw [htop]
  have hrange : insert (0 : ℕ) (Finset.Icc 1 (m - 1)) = Finset.range m := by
    ext j
    simp only [Finset.mem_insert, Finset.mem_Icc, Finset.mem_range]
    omega
  have hnot0 : (0 : ℕ) ∉ Finset.Icc 1 (m - 1) := by simp
  rw [← hrange, Finset.sum_insert hnot0]
  have hbot :
      y ^ 0 * (W.shiftPoly.eval x) ^ (m - 0) * ((m.choose 0 : ℕ) : K) =
        (W.shiftPoly.eval x) ^ m := by
    simp
  rw [hbot]
  have hmid :
      (∑ j ∈ Finset.Icc 1 (m - 1),
          y ^ j * (W.shiftPoly.eval x) ^ (m - j) * ((m.choose j : ℕ) : K)) =
        ∑ j ∈ Finset.Icc 1 (m - 1), (W.yCoeff j).eval x * y ^ j := by
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold yCoeff
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow]
    ring
  rw [hmid]
  unfold evalLHS
  ring

/-- Tschirnhaus equivalence on rational points: `(x, y)` satisfies the long Weierstrass equation
`W.evalLHS x y = W.P.eval x` if and only if `(y + μ(x))^m = W.completedPoly.eval x`. -/
lemma evalLHS_eq_eval_P_iff (W : CoprimeSuperellipticCurve K m n) (x y : K) :
    W.evalLHS x y = W.P.eval x ↔
      (y + W.shiftPoly.eval x) ^ m = W.completedPoly.eval x := by
  rw [W.add_shiftPoly_eval_pow x y]
  unfold completedPoly
  rw [Polynomial.eval_add, Polynomial.eval_pow]
  exact ⟨fun h => by rw [h], fun h => add_right_cancel h⟩

end Algebraic

end CoprimeSuperellipticCurve

/-- Admissible weighted Weierstrass variable change
`(X, Y) = (u^m X' + r, u^n Y' + H(X'))` (`u ∈ Kˣ`, `r ∈ K`, `H = 0 ∨ m * deg H < n`) preserving
the coprime long Weierstrass shape and the unique marked branch point at `∞` (Lockhart 1994,
Def. 1.5; Bouw–Koutsianas–Sijsling–Wewers 2020, Lemma 1.21). -/
structure CoprimeSuperellipticChange (K : Type*) [Field K] (m n : ℕ) where
  u : Kˣ
  r : K
  H : K[X]
  H_eq_zero_or_mul_natDegree_lt : H = 0 ∨ m * H.natDegree < n

@[ext]
lemma CoprimeSuperellipticChange.ext {K : Type*} [Field K] {m n : ℕ}
    {c₁ c₂ : CoprimeSuperellipticChange K m n}
    (hu : c₁.u = c₂.u) (hr : c₁.r = c₂.r) (hH : c₁.H = c₂.H) :
    c₁ = c₂ := by
  cases c₁; cases c₂; cases hu; cases hr; cases hH; rfl

namespace CoprimeSuperellipticChange

section GroupOps

variable {K : Type*} [Field K] {m n : ℕ}

lemma mul_natDegree_H_lt (chg : CoprimeSuperellipticChange K m n) (hn : 1 ≤ n) :
    m * chg.H.natDegree < n := by
  rcases chg.H_eq_zero_or_mul_natDegree_lt with h0 | hlt
  · rw [h0, Polynomial.natDegree_zero, Nat.mul_zero]; omega
  · exact hlt

private lemma comp_lin_natDegree_le {F : K[X]} {d : ℕ} (hF : F.natDegree ≤ d) (a b : K) :
    (F.comp (C a * X + C b)).natDegree ≤ d := by
  calc
    (F.comp (C a * X + C b)).natDegree
      ≤ F.natDegree * (C a * X + C b).natDegree := Polynomial.natDegree_comp_le
    _ ≤ d * 1 := Nat.mul_le_mul hF (by compute_degree!)
    _ = d := Nat.mul_one d

private lemma comp_linear_comp_linear (a₂ b₂ a₁ b₁ : K) :
    (C a₂ * X + C b₂ : K[X]).comp (C a₁ * X + C b₁) =
      C (a₂ * a₁) * X + C (a₂ * b₁ + b₂) := by
  simp only [Polynomial.add_comp, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp]
  rw [mul_add, ← mul_assoc, ← Polynomial.C_mul, ← Polynomial.C_mul, add_assoc, ← Polynomial.C_add]

instance : One (CoprimeSuperellipticChange K m n) where
  one := ⟨1, 0, 0, Or.inl rfl⟩

instance : Mul (CoprimeSuperellipticChange K m n) where
  mul c₁ c₂ :=
    { u := c₁.u * c₂.u
      r := ((c₂.u : K) ^ m) * c₁.r + c₂.r
      H := C ((c₂.u : K) ^ n) * c₁.H +
        c₂.H.comp (C ((c₁.u : K) ^ m) * X + C c₁.r)
      H_eq_zero_or_mul_natDegree_lt := by
        rcases c₁.H_eq_zero_or_mul_natDegree_lt with h1 | h1
        · rcases c₂.H_eq_zero_or_mul_natDegree_lt with h2 | h2
          · left; simp [h1, h2]
          · right
            have hle :
                (C ((c₂.u : K) ^ n) * c₁.H +
                    c₂.H.comp (C ((c₁.u : K) ^ m) * X + C c₁.r)).natDegree ≤
                  c₂.H.natDegree := by
              rw [h1, mul_zero, zero_add]
              exact comp_lin_natDegree_le le_rfl _ _
            exact (Nat.mul_le_mul_left m hle).trans_lt h2
        · right
          have hn1 : 1 ≤ n := by omega
          have h2 : m * c₂.H.natDegree < n := c₂.mul_natDegree_H_lt hn1
          have hdeg_le :
              (C ((c₂.u : K) ^ n) * c₁.H +
                  c₂.H.comp (C ((c₁.u : K) ^ m) * X + C c₁.r)).natDegree ≤
                max c₁.H.natDegree c₂.H.natDegree := by
            refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
            · exact (Polynomial.natDegree_C_mul_le _ _).trans (le_max_left _ _)
            · exact (comp_lin_natDegree_le le_rfl _ _).trans (le_max_right _ _)
          calc
            m * (C ((c₂.u : K) ^ n) * c₁.H +
                  c₂.H.comp (C ((c₁.u : K) ^ m) * X + C c₁.r)).natDegree
              ≤ m * max c₁.H.natDegree c₂.H.natDegree := Nat.mul_le_mul_left m hdeg_le
            _ = max (m * c₁.H.natDegree) (m * c₂.H.natDegree) :=
                (Nat.mul_max_mul_left m _ _).symm
            _ < n := max_lt h1 h2 }

instance : Inv (CoprimeSuperellipticChange K m n) where
  inv c :=
    { u := c.u⁻¹
      r := -(((c.u : K)⁻¹ ^ m) * c.r)
      H := -(C ((c.u : K)⁻¹ ^ n) *
        c.H.comp (C ((c.u : K)⁻¹ ^ m) * X + C (-(((c.u : K)⁻¹ ^ m) * c.r))))
      H_eq_zero_or_mul_natDegree_lt := by
        rcases c.H_eq_zero_or_mul_natDegree_lt with h0 | hlt
        · left; simp [h0]
        · right
          have hdeg_le :
              (-(C ((c.u : K)⁻¹ ^ n) *
                c.H.comp (C ((c.u : K)⁻¹ ^ m) * X +
                  C (-(((c.u : K)⁻¹ ^ m) * c.r))))).natDegree ≤ c.H.natDegree := by
            rw [Polynomial.natDegree_neg]
            exact (Polynomial.natDegree_C_mul_le _ _).trans (comp_lin_natDegree_le le_rfl _ _)
          exact (Nat.mul_le_mul_left m hdeg_le).trans_lt hlt }

@[simp] lemma one_u : (1 : CoprimeSuperellipticChange K m n).u = 1 := rfl
@[simp] lemma one_r : (1 : CoprimeSuperellipticChange K m n).r = 0 := rfl
@[simp] lemma one_H : (1 : CoprimeSuperellipticChange K m n).H = 0 := rfl

@[simp] lemma mul_u (c₁ c₂ : CoprimeSuperellipticChange K m n) : (c₁ * c₂).u = c₁.u * c₂.u := rfl
@[simp] lemma mul_r (c₁ c₂ : CoprimeSuperellipticChange K m n) :
    (c₁ * c₂).r = ((c₂.u : K) ^ m) * c₁.r + c₂.r := rfl
@[simp] lemma mul_H (c₁ c₂ : CoprimeSuperellipticChange K m n) :
    (c₁ * c₂).H =
      C ((c₂.u : K) ^ n) * c₁.H +
        c₂.H.comp (C ((c₁.u : K) ^ m) * X + C c₁.r) := rfl

@[simp] lemma inv_u (c : CoprimeSuperellipticChange K m n) : c⁻¹.u = c.u⁻¹ := rfl
@[simp] lemma inv_r (c : CoprimeSuperellipticChange K m n) :
    c⁻¹.r = -(((c.u : K)⁻¹ ^ m) * c.r) := rfl
@[simp] lemma inv_H (c : CoprimeSuperellipticChange K m n) :
    c⁻¹.H =
      -(C ((c.u : K)⁻¹ ^ n) *
        c.H.comp (C ((c.u : K)⁻¹ ^ m) * X + C (-(((c.u : K)⁻¹ ^ m) * c.r)))) := rfl

instance : Group (CoprimeSuperellipticChange K m n) where
  mul_assoc c₁ c₂ c₃ := by
    ext1
    · exact mul_assoc _ _ _
    · simp only [mul_r, mul_u, Units.val_mul]
      ring
    · simp only [mul_H, mul_u, mul_r, Units.val_mul]
      rw [Polynomial.add_comp, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.comp_assoc,
        comp_linear_comp_linear]
      have hmul_m : ((c₂.u : K) ^ m) * ((c₁.u : K) ^ m) = ((c₁.u : K) * (c₂.u : K)) ^ m := by
        rw [← mul_pow, mul_comm]
      have hmul_n :
          C (((c₂.u : K) * (c₃.u : K)) ^ n) * c₁.H =
            C ((c₃.u : K) ^ n) * (C ((c₂.u : K) ^ n) * c₁.H) := by
        rw [← mul_assoc, ← Polynomial.C_mul, ← mul_pow, mul_comm (c₃.u : K)]
      rw [hmul_m, hmul_n, mul_add, add_assoc]
  one_mul c := by
    ext1
    · exact one_mul _
    · simp
    · simp
  mul_one c := by
    ext1
    · exact mul_one _
    · simp
    · simp
  inv_mul_cancel c := by
    have hu : (c.u : K) * (c.u : K)⁻¹ = 1 := mul_inv_cancel₀ c.u.ne_zero
    ext1
    · exact inv_mul_cancel _
    · simp only [mul_r, inv_r]
      have hpow_m : ((c.u : K) ^ m) * ((c.u : K)⁻¹ ^ m) = 1 := by
        rw [← mul_pow, hu, one_pow]
      calc
        ((c.u : K) ^ m) * (-(((c.u : K)⁻¹ ^ m) * c.r)) + c.r
          = -((((c.u : K) ^ m) * ((c.u : K)⁻¹ ^ m)) * c.r) + c.r := by ring
        _ = 0 := by rw [hpow_m, one_mul, neg_add_cancel]
    · simp only [mul_H, inv_H, inv_u, inv_r, Units.val_inv_eq_inv_val]
      have hpow_n : C ((c.u : K) ^ n) * C ((c.u : K)⁻¹ ^ n) = (1 : K[X]) := by
        rw [← Polynomial.C_mul, ← mul_pow, hu, one_pow, Polynomial.C_1]
      set G := c.H.comp (C ((c.u : K)⁻¹ ^ m) * X + C (-(((c.u : K)⁻¹ ^ m) * c.r)))
      calc
        C ((c.u : K) ^ n) * (-(C ((c.u : K)⁻¹ ^ n) * G)) + G
          = -((C ((c.u : K) ^ n) * C ((c.u : K)⁻¹ ^ n)) * G) + G := by ring
        _ = 0 := by rw [hpow_n, one_mul, neg_add_cancel]

/-- Transformed subleading `Y^{m-1}`-coefficient `Q'` of `chg • W`. -/
def smulQ (chg : CoprimeSuperellipticChange K m n) (W : CoprimeSuperellipticCurve K m n) : K[X] :=
  C ((chg.u : K)⁻¹ ^ n) *
    (C (m : K) * chg.H + W.Q.comp (C ((chg.u : K) ^ m) * X + C chg.r))

/-- Transformed RHS polynomial `P'` of `chg • W`. -/
def smulP (chg : CoprimeSuperellipticChange K m n) (W : CoprimeSuperellipticCurve K m n) : K[X] :=
  affineScalePoly W.completedPoly ((chg.u : K) ^ m) chg.r -
    (C (1 / (m : K)) * chg.smulQ W) ^ m

lemma mul_natDegree_smulQ_lt (chg : CoprimeSuperellipticChange K m n)
    (W : CoprimeSuperellipticCurve K m n) :
    m * (chg.smulQ W).natDegree < n := by
  have hn1 : 1 ≤ n := by have := W.hn; omega
  have hH_lt : m * chg.H.natDegree < n := chg.mul_natDegree_H_lt hn1
  have hdeg_le :
      (chg.smulQ W).natDegree ≤ max chg.H.natDegree W.Q.natDegree := by
    unfold smulQ
    refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
    · exact (Polynomial.natDegree_C_mul_le _ _).trans (le_max_left _ _)
    · exact (comp_lin_natDegree_le le_rfl _ _).trans (le_max_right _ _)
  calc
    m * (chg.smulQ W).natDegree
      ≤ m * max chg.H.natDegree W.Q.natDegree := Nat.mul_le_mul_left m hdeg_le
    _ = max (m * chg.H.natDegree) (m * W.Q.natDegree) := (Nat.mul_max_mul_left m _ _).symm
    _ < n := max_lt hH_lt W.mul_natDegree_Q_lt

end GroupOps

section Action

variable {K : Type*} [Field K] [CharZero K] {m n : ℕ}

omit [CharZero K] in
lemma smulP_add_shift_pow (chg : CoprimeSuperellipticChange K m n)
    (W : CoprimeSuperellipticCurve K m n) :
    chg.smulP W + (C (1 / (m : K)) * chg.smulQ W) ^ m =
      affineScalePoly W.completedPoly ((chg.u : K) ^ m) chg.r :=
  sub_add_cancel _ _

/-- Action of `CoprimeSuperellipticChange K m n` on `CoprimeSuperellipticCurve K m n`. -/
def smulCurve (chg : CoprimeSuperellipticChange K m n) (W : CoprimeSuperellipticCurve K m n) :
    CoprimeSuperellipticCurve K m n :=
  have hum_ne : ((chg.u : K) ^ m) ≠ 0 := pow_ne_zero m chg.u.ne_zero
  have haff_monic : (affineScalePoly W.completedPoly ((chg.u : K) ^ m) chg.r).Monic :=
    affineScalePoly_monic W.completedPoly_monic hum_ne chg.r
  have haff_deg :
      (affineScalePoly W.completedPoly ((chg.u : K) ^ m) chg.r).natDegree = n := by
    rw [affineScalePoly_natDegree W.completedPoly hum_ne chg.r, W.completedPoly_natDegree]
  have hP_eq :
      chg.smulP W =
        affineScalePoly W.completedPoly ((chg.u : K) ^ m) chg.r +
          (-((C (1 / (m : K)) * chg.smulQ W) ^ m)) := by
    unfold smulP; ring
  have hQ_pow_lt :
      (-((C (1 / (m : K)) * chg.smulQ W) ^ m)).natDegree <
        (affineScalePoly W.completedPoly ((chg.u : K) ^ m) chg.r).natDegree := by
    rw [Polynomial.natDegree_neg, haff_deg]
    calc
      ((C (1 / (m : K)) * chg.smulQ W) ^ m).natDegree
        ≤ m * (C (1 / (m : K)) * chg.smulQ W).natDegree := Polynomial.natDegree_pow_le
      _ ≤ m * (chg.smulQ W).natDegree :=
          Nat.mul_le_mul_left m (Polynomial.natDegree_C_mul_le _ _)
      _ < n := chg.mul_natDegree_smulQ_lt W
  { hm := W.hm
    hn := W.hn
    coprime_mn := W.coprime_mn
    P := chg.smulP W
    Q := chg.smulQ W
    monic_P := by
      rw [hP_eq]
      exact haff_monic.add_of_left (Polynomial.degree_lt_degree hQ_pow_lt)
    natDegree_P := by
      rw [hP_eq, Polynomial.natDegree_add_eq_left_of_natDegree_lt hQ_pow_lt, haff_deg]
    mul_natDegree_Q_lt := chg.mul_natDegree_smulQ_lt W
    separable_completed := by
      rw [chg.smulP_add_shift_pow W]
      exact affineScalePoly_separable W.completedPoly_monic W.completedPoly_separable hum_ne chg.r }

instance : SMul (CoprimeSuperellipticChange K m n) (CoprimeSuperellipticCurve K m n) :=
  ⟨smulCurve⟩

omit [CharZero K] in
@[simp]
lemma smul_P (chg : CoprimeSuperellipticChange K m n) (W : CoprimeSuperellipticCurve K m n) :
    (chg • W).P = chg.smulP W := rfl

omit [CharZero K] in
@[simp]
lemma smul_Q (chg : CoprimeSuperellipticChange K m n) (W : CoprimeSuperellipticCurve K m n) :
    (chg • W).Q = chg.smulQ W := rfl

omit [CharZero K] in
@[simp]
lemma smul_completedPoly (chg : CoprimeSuperellipticChange K m n)
    (W : CoprimeSuperellipticCurve K m n) :
    (chg • W).completedPoly = affineScalePoly W.completedPoly ((chg.u : K) ^ m) chg.r :=
  chg.smulP_add_shift_pow W

lemma smul_shiftPoly (chg : CoprimeSuperellipticChange K m n)
    (W : CoprimeSuperellipticCurve K m n) :
    (chg • W).shiftPoly =
      C ((chg.u : K)⁻¹ ^ n) *
        (chg.H + W.shiftPoly.comp (C ((chg.u : K) ^ m) * X + C chg.r)) := by
  have hm_ne : (m : K) ≠ 0 := Nat.cast_ne_zero.mpr (by have := W.hm; omega)
  unfold CoprimeSuperellipticCurve.shiftPoly
  rw [smul_Q]
  unfold smulQ
  rw [Polynomial.mul_comp, Polynomial.C_comp]
  have h1 : C (1 / (m : K)) * C (m : K) = (1 : K[X]) := by
    rw [← Polynomial.C_mul, one_div_mul_cancel hm_ne, Polynomial.C_1]
  calc
    C (1 / (m : K)) *
        (C ((chg.u : K)⁻¹ ^ n) *
          (C (m : K) * chg.H + W.Q.comp (C ((chg.u : K) ^ m) * X + C chg.r)))
      = C ((chg.u : K)⁻¹ ^ n) *
          ((C (1 / (m : K)) * C (m : K)) * chg.H +
            C (1 / (m : K)) * W.Q.comp (C ((chg.u : K) ^ m) * X + C chg.r)) := by ring
    _ = C ((chg.u : K)⁻¹ ^ n) *
          (chg.H + C (1 / (m : K)) * W.Q.comp (C ((chg.u : K) ^ m) * X + C chg.r)) := by
          rw [h1, one_mul]

instance : MulAction (CoprimeSuperellipticChange K m n) (CoprimeSuperellipticCurve K m n) where
  one_smul W := by
    have hQ : (1 : CoprimeSuperellipticChange K m n).smulQ W = W.Q := by
      simp [smulQ]
    ext1
    · rw [smul_P]
      unfold smulP
      rw [hQ, one_u, one_r, Units.val_one, one_pow, affineScalePoly_one_zero]
      unfold CoprimeSuperellipticCurve.completedPoly CoprimeSuperellipticCurve.shiftPoly
      ring
    · exact hQ
  mul_smul c₁ c₂ W := by
    have hQ : (c₁ * c₂).smulQ W = c₁.smulQ (c₂ • W) := by
      simp only [smulQ, smul_Q, mul_u, mul_r, mul_H, Units.val_mul, mul_inv_rev]
      rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.add_comp, Polynomial.mul_comp,
        Polynomial.C_comp, Polynomial.comp_assoc, comp_linear_comp_linear]
      have hmul_m : ((c₂.u : K) ^ m) * ((c₁.u : K) ^ m) = ((c₁.u : K) * (c₂.u : K)) ^ m := by
        rw [← mul_pow, mul_comm]
      rw [hmul_m]
      have hu2 : (c₂.u : K)⁻¹ * (c₂.u : K) = 1 := inv_mul_cancel₀ c₂.u.ne_zero
      have hcancel :
          (((c₂.u : K)⁻¹ * (c₁.u : K)⁻¹) ^ n) * ((c₂.u : K) ^ n) = (c₁.u : K)⁻¹ ^ n := by
        calc
          (((c₂.u : K)⁻¹ * (c₁.u : K)⁻¹) ^ n) * ((c₂.u : K) ^ n)
            = (((c₂.u : K)⁻¹ * (c₂.u : K)) ^ n) * ((c₁.u : K)⁻¹ ^ n) := by
                rw [mul_pow ((c₂.u : K)⁻¹) ((c₁.u : K)⁻¹), mul_pow ((c₂.u : K)⁻¹) (c₂.u : K)]
                ring
          _ = (c₁.u : K)⁻¹ ^ n := by rw [hu2, one_pow, one_mul]
      have hterm1 :
          C (((c₂.u : K)⁻¹ * (c₁.u : K)⁻¹) ^ n) *
              (C (m : K) * (C ((c₂.u : K) ^ n) * c₁.H)) =
            C ((c₁.u : K)⁻¹ ^ n) * (C (m : K) * c₁.H) := by
        simp only [← mul_assoc, ← Polynomial.C_mul]
        congr 2
        linear_combination (m : K) * hcancel
      have hterm2 :
          C ((c₁.u : K)⁻¹ ^ n) *
              (C ((c₂.u : K)⁻¹ ^ n) *
                (C (m : K) * c₂.H.comp (C ((c₁.u : K) ^ m) * X + C c₁.r) +
                  W.Q.comp (C (((c₁.u : K) * (c₂.u : K)) ^ m) * X +
                    C (((c₂.u : K) ^ m) * c₁.r + c₂.r)))) =
            C (((c₂.u : K)⁻¹ * (c₁.u : K)⁻¹) ^ n) *
              (C (m : K) * c₂.H.comp (C ((c₁.u : K) ^ m) * X + C c₁.r) +
                W.Q.comp (C (((c₁.u : K) * (c₂.u : K)) ^ m) * X +
                  C (((c₂.u : K) ^ m) * c₁.r + c₂.r))) := by
        rw [← mul_assoc, ← Polynomial.C_mul, ← mul_pow, mul_comm ((c₁.u : K)⁻¹)]
      calc
        C (((c₂.u : K)⁻¹ * (c₁.u : K)⁻¹) ^ n) *
            (C (m : K) * (C ((c₂.u : K) ^ n) * c₁.H +
              c₂.H.comp (C ((c₁.u : K) ^ m) * X + C c₁.r)) +
              W.Q.comp (C (((c₁.u : K) * (c₂.u : K)) ^ m) * X +
                C (((c₂.u : K) ^ m) * c₁.r + c₂.r)))
          = C (((c₂.u : K)⁻¹ * (c₁.u : K)⁻¹) ^ n) *
              (C (m : K) * (C ((c₂.u : K) ^ n) * c₁.H)) +
            C (((c₂.u : K)⁻¹ * (c₁.u : K)⁻¹) ^ n) *
              (C (m : K) * c₂.H.comp (C ((c₁.u : K) ^ m) * X + C c₁.r) +
                W.Q.comp (C (((c₁.u : K) * (c₂.u : K)) ^ m) * X +
                  C (((c₂.u : K) ^ m) * c₁.r + c₂.r))) := by ring
        _ = C ((c₁.u : K)⁻¹ ^ n) *
              (C (m : K) * c₁.H +
                C ((c₂.u : K)⁻¹ ^ n) *
                  (C (m : K) * c₂.H.comp (C ((c₁.u : K) ^ m) * X + C c₁.r) +
                     W.Q.comp (C (((c₁.u : K) * (c₂.u : K)) ^ m) * X +
                      C (((c₂.u : K) ^ m) * c₁.r + c₂.r)))) := by
            rw [hterm1, ← hterm2]; ring
    have hcomp :
        ((c₁ * c₂) • W).completedPoly = (c₁ • (c₂ • W)).completedPoly := by
      rw [smul_completedPoly, smul_completedPoly, smul_completedPoly,
        affineScalePoly_comp_mul W.completedPoly
          (pow_ne_zero m c₁.u.ne_zero) (pow_ne_zero m c₂.u.ne_zero)]
      simp only [mul_u, mul_r, Units.val_mul]
      congr 2
      rw [← mul_pow, mul_comm]
    ext1
    · have h1 :
          ((c₁ * c₂) • W).P =
            ((c₁ * c₂) • W).completedPoly - ((c₁ * c₂) • W).shiftPoly ^ m := by
        unfold CoprimeSuperellipticCurve.completedPoly; ring
      have h2 :
          (c₁ • (c₂ • W)).P =
            (c₁ • (c₂ • W)).completedPoly - (c₁ • (c₂ • W)).shiftPoly ^ m := by
        unfold CoprimeSuperellipticCurve.completedPoly; ring
      have hsh : ((c₁ * c₂) • W).shiftPoly = (c₁ • (c₂ • W)).shiftPoly := by
        unfold CoprimeSuperellipticCurve.shiftPoly
        rw [smul_Q, smul_Q, hQ]
      rw [h1, h2, hcomp, hsh]
    · simpa only [smul_Q] using hQ

/-- **Exact Rational-Point Covariance Under `CoprimeSuperellipticChange`**:
`(x', y')` is an affine solution to `chg • W` if and only if
`(u^m x' + r, u^n y' + H(x'))` is an affine solution to `W`. -/
theorem smul_evalLHS_eq_iff (chg : CoprimeSuperellipticChange K m n)
    (W : CoprimeSuperellipticCurve K m n) (x' y' : K) :
    ((chg • W).evalLHS x' y' = (chg • W).P.eval x') ↔
      W.evalLHS ((chg.u : K) ^ m * x' + chg.r) ((chg.u : K) ^ n * y' + chg.H.eval x') =
        W.P.eval ((chg.u : K) ^ m * x' + chg.r) := by
  rw [(chg • W).evalLHS_eq_eval_P_iff, W.evalLHS_eq_eval_P_iff]
  set x := (chg.u : K) ^ m * x' + chg.r
  set y := (chg.u : K) ^ n * y' + chg.H.eval x'
  have hu : (chg.u : K) ≠ 0 := chg.u.ne_zero
  have humn : (chg.u : K) ^ (m * n) ≠ 0 := pow_ne_zero (m * n) hu
  have hlhs :
      y + W.shiftPoly.eval x =
        (chg.u : K) ^ n * (y' + (chg • W).shiftPoly.eval x') := by
    rw [smul_shiftPoly]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add, Polynomial.eval_comp,
      Polynomial.eval_X]
    have hcancel : (chg.u : K) ^ n * ((chg.u : K)⁻¹ ^ n) = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ hu, one_pow]
    dsimp only [x, y]
    calc
      (chg.u : K) ^ n * y' + chg.H.eval x' + W.shiftPoly.eval ((chg.u : K) ^ m * x' + chg.r)
        = (chg.u : K) ^ n * y' +
            ((chg.u : K) ^ n * (chg.u : K)⁻¹ ^ n) *
              (chg.H.eval x' + W.shiftPoly.eval ((chg.u : K) ^ m * x' + chg.r)) := by
            rw [hcancel, one_mul, add_assoc]
      _ = (chg.u : K) ^ n *
            (y' + (chg.u : K)⁻¹ ^ n *
              (chg.H.eval x' + W.shiftPoly.eval ((chg.u : K) ^ m * x' + chg.r))) := by ring
  have hrhs :
      (chg • W).completedPoly.eval x' =
        ((chg.u : K)⁻¹) ^ (m * n) * W.completedPoly.eval x := by
    rw [smul_completedPoly]
    unfold affineScalePoly
    rw [W.completedPoly_natDegree, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_C, ← inv_pow, ← pow_mul]
  rw [hlhs, hrhs, mul_pow, ← pow_mul, Nat.mul_comm n m]
  have hinv_cancel : (chg.u : K) ^ (m * n) * ((chg.u : K)⁻¹) ^ (m * n) = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ hu, one_pow]
  constructor
  · intro h
    rw [h, ← mul_assoc, hinv_cancel, one_mul]
  · intro h
    apply mul_left_cancel₀ humn
    rw [h, ← mul_assoc, hinv_cancel, one_mul]

/-- **Exact Discriminant Scaling Law**:
`(chg • W).Δ = (u⁻¹)^{m (m - 1) n (n - 1)} * W.Δ`
(for `m = 2, n = 2g + 1`, weight `-4g(2g + 1)`; for Picard curves `m = 3, n = 4`, weight `-72`). -/
@[simp]
lemma smul_Δ (chg : CoprimeSuperellipticChange K m n) (W : CoprimeSuperellipticCurve K m n) :
    (chg • W).Δ = ((chg.u : K)⁻¹) ^ (m * (m - 1) * n * (n - 1)) * W.Δ := by
  unfold CoprimeSuperellipticCurve.Δ
  rw [smul_completedPoly,
    affineScalePoly_discr W.completedPoly_monic W.completedPoly_separable
      (by rw [W.completedPoly_natDegree]; have := W.hn; omega)
      (pow_ne_zero m chg.u.ne_zero) chg.r,
    W.completedPoly_natDegree, mul_pow]
  have hpow :
      ((((chg.u : K) ^ m)⁻¹) ^ (n * (n - 1))) ^ (m - 1) =
        ((chg.u : K)⁻¹) ^ (m * (m - 1) * n * (n - 1)) := by
    rw [← inv_pow, ← pow_mul, ← pow_mul]
    congr 1
    ring
  rw [hpow]
  ring

/-- Trace center `r₀ = - (W.completedPoly.coeff (n - 1)) / n` of `W.completedPoly`. -/
def traceCenter (W : CoprimeSuperellipticCurve K m n) : K :=
  -(W.completedPoly.coeff (n - 1)) / (n : K)

/-- Depressed monic polynomial `f₁(X) = W.completedPoly.comp (X + C r₀)` with
`f₁.coeff (n - 1) = 0` and `f₁.discr = W.completedPoly.discr`. -/
def depressedCompletedPoly (W : CoprimeSuperellipticCurve K m n) : K[X] :=
  W.completedPoly.comp (X + C (traceCenter W))

omit [CharZero K] in
lemma depressedCompletedPoly_eq_affineScale (W : CoprimeSuperellipticCurve K m n) :
    depressedCompletedPoly W = affineScalePoly W.completedPoly 1 (traceCenter W) := by
  unfold depressedCompletedPoly affineScalePoly
  simp

omit [CharZero K] in
lemma depressedCompletedPoly_monic (W : CoprimeSuperellipticCurve K m n) :
    (depressedCompletedPoly W).Monic := by
  rw [depressedCompletedPoly_eq_affineScale]
  exact affineScalePoly_monic W.completedPoly_monic one_ne_zero _

omit [CharZero K] in
lemma depressedCompletedPoly_natDegree (W : CoprimeSuperellipticCurve K m n) :
    (depressedCompletedPoly W).natDegree = n := by
  rw [depressedCompletedPoly_eq_affineScale,
    affineScalePoly_natDegree W.completedPoly one_ne_zero,
    W.completedPoly_natDegree]

omit [CharZero K] in
lemma depressedCompletedPoly_separable (W : CoprimeSuperellipticCurve K m n) :
    (depressedCompletedPoly W).Separable := by
  rw [depressedCompletedPoly_eq_affineScale]
  exact affineScalePoly_separable W.completedPoly_monic W.completedPoly_separable one_ne_zero _

omit [CharZero K] in
lemma depressedCompletedPoly_discr (W : CoprimeSuperellipticCurve K m n) :
    (depressedCompletedPoly W).discr = W.completedPoly.discr :=
  comp_X_add_C_discr W.completedPoly_monic W.completedPoly_separable
    (by rw [W.completedPoly_natDegree]; have := W.hn; omega) _

lemma depressedCompletedPoly_coeff_subleading (W : CoprimeSuperellipticCurve K m n) :
    (depressedCompletedPoly W).coeff (n - 1) = 0 := by
  have hn1 : 1 ≤ n := by have := W.hn; omega
  have hn_ne : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  unfold depressedCompletedPoly
  rw [coeff_comp_X_add_C_subleading W.completedPoly_monic W.completedPoly_natDegree hn1]
  unfold traceCenter
  field_simp [hn_ne]
  ring

/-- Explicit variable change sending `W` to the depressed curve `Y'^m = P'(X')` (`Q' = 0`,
`P'.coeff (n - 1) = 0`) with `P'(X') = affineScalePoly (depressedCompletedPoly W) (ũ⁻ᵐ) 0`, so
`P'.coeff (n - k) = ũ^{m k} * (depressedCompletedPoly W).coeff (n - k)` for `ũ ≠ 0`. -/
def toDepressedScale (W : CoprimeSuperellipticCurve K m n) {u_tilde : K} (hu : u_tilde ≠ 0) :
    CoprimeSuperellipticChange K m n :=
  let u_unit : Kˣ := Units.mk0 (u_tilde⁻¹) (inv_ne_zero hu)
  { u := u_unit
    r := traceCenter W
    H := -(C (1 / (m : K)) * W.Q.comp (C ((u_unit : K) ^ m) * X + C (traceCenter W)))
    H_eq_zero_or_mul_natDegree_lt := Or.inr <| by
      rw [Polynomial.natDegree_neg]
      have hle :
          (C (1 / (m : K)) *
              W.Q.comp (C ((u_unit : K) ^ m) * X + C (traceCenter W))).natDegree ≤
            W.Q.natDegree :=
        (Polynomial.natDegree_C_mul_le _ _).trans (comp_lin_natDegree_le le_rfl _ _)
      exact (Nat.mul_le_mul_left m hle).trans_lt W.mul_natDegree_Q_lt }

lemma toDepressedScale_smul_Q (W : CoprimeSuperellipticCurve K m n)
    {u_tilde : K} (hu : u_tilde ≠ 0) :
    ((toDepressedScale W hu) • W).Q = 0 := by
  have hm_ne : (m : K) ≠ 0 := Nat.cast_ne_zero.mpr (by have := W.hm; omega)
  rw [smul_Q]
  unfold toDepressedScale smulQ
  simp only
  have hm_inv : (C (m : K) : K[X]) * C (1 / (m : K)) = 1 := by
    rw [← Polynomial.C_mul, mul_one_div_cancel hm_ne, Polynomial.C_1]
  set Q_c := W.Q.comp (C (((Units.mk0 (u_tilde⁻¹) (inv_ne_zero hu) : Kˣ) : K) ^ m) * X +
    C (traceCenter W))
  have hcancel : C (m : K) * (-(C (1 / (m : K)) * Q_c)) + Q_c = 0 := by
    calc
      C (m : K) * (-(C (1 / (m : K)) * Q_c)) + Q_c
        = -((C (m : K) * C (1 / (m : K))) * Q_c) + Q_c := by ring
      _ = 0 := by rw [hm_inv, one_mul, neg_add_cancel]
  rw [hcancel, mul_zero]

lemma toDepressedScale_smul_P (W : CoprimeSuperellipticCurve K m n)
    {u_tilde : K} (hu : u_tilde ≠ 0) :
    ((toDepressedScale W hu) • W).P =
      affineScalePoly (depressedCompletedPoly W) ((u_tilde⁻¹) ^ m) 0 := by
  have hm1 : m ≠ 0 := by have := W.hm; omega
  have hcomp := smul_completedPoly (toDepressedScale W hu) W
  have hP_eq : ((toDepressedScale W hu) • W).completedPoly = ((toDepressedScale W hu) • W).P := by
    unfold CoprimeSuperellipticCurve.completedPoly CoprimeSuperellipticCurve.shiftPoly
    rw [toDepressedScale_smul_Q W hu, mul_zero, zero_pow hm1, add_zero]
  rw [hP_eq] at hcomp
  rw [hcomp, depressedCompletedPoly_eq_affineScale,
    affineScalePoly_comp_mul W.completedPoly
      (pow_ne_zero m (inv_ne_zero hu)) one_ne_zero]
  simp [toDepressedScale]

private lemma comp_C_mul_X_coeff {F : Type*} [Field F] (P : F[X]) (a : F) (i : ℕ) :
    (P.comp (C a * X)).coeff i = P.coeff i * a ^ i := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [Polynomial.add_comp, Polynomial.coeff_add, Polynomial.coeff_add, hp, hq, add_mul]
  | monomial k c =>
    rw [Polynomial.monomial_comp, mul_pow, ← Polynomial.C_pow, ← mul_assoc, ← Polynomial.C_mul,
      Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_monomial]
    by_cases hki : k = i
    · subst hki; simp
    · simp [hki, Ne.symm hki]

lemma toDepressedScale_coeff_P (W : CoprimeSuperellipticCurve K m n)
    {u_tilde : K} (hu : u_tilde ≠ 0) (i : ℕ) (hi : i ≤ n) :
    ((toDepressedScale W hu) • W).P.coeff i =
      u_tilde ^ (m * (n - i)) * (depressedCompletedPoly W).coeff i := by
  rw [toDepressedScale_smul_P W hu]
  unfold affineScalePoly
  rw [depressedCompletedPoly_natDegree, Polynomial.C_0, add_zero, Polynomial.coeff_C_mul,
    comp_C_mul_X_coeff]
  have hinv_inv : ((u_tilde⁻¹) ^ m)⁻¹ = u_tilde ^ m := by rw [inv_pow, inv_inv]
  rw [hinv_inv, ← pow_mul, ← pow_mul, mul_comm ((depressedCompletedPoly W).coeff i), ← mul_assoc]
  congr 1
  have hmi : m * i ≤ m * n := Nat.mul_le_mul_left m hi
  rw [Nat.mul_sub_left_distrib m n i]
  have hsplit : u_tilde ^ (m * n) = u_tilde ^ (m * n - m * i) * u_tilde ^ (m * i) := by
    rw [← pow_add, Nat.sub_add_cancel hmi]
  rw [hsplit, mul_assoc, ← mul_pow, mul_inv_cancel₀ hu, one_pow, mul_one]

lemma toDepressedScale_isDepressed (W : CoprimeSuperellipticCurve K m n)
    {u_tilde : K} (hu : u_tilde ≠ 0) :
    ((toDepressedScale W hu) • W).IsDepressed := by
  refine ⟨toDepressedScale_smul_Q W hu, ?_⟩
  have hn1 : n - 1 ≤ n := Nat.sub_le n 1
  rw [toDepressedScale_coeff_P W hu (n - 1) hn1,
    depressedCompletedPoly_coeff_subleading W, mul_zero]

/-- **Weighted Projective Isomorphism Classification of Depressed Models**
(generalizing Bouw–Koutsianas–Sijsling–Wewers, *J. London Math. Soc.* (2) **102**, 2020,
Proposition 3.3.1 `ℙ(6 : 9 : 12)(K)` for `(m, n) = (3, 4)` to `ℙ(2m : 3m : ... : n m)(K)` for all
coprime `(m, n)`):
Two depressed curves `W₁, W₂ : CoprimeSuperellipticCurve K m n` lie in the same
`CoprimeSuperellipticChange`-orbit if and only if their coefficients differ by a weighted scaling
`W₂.P.coeff (n - k) = (u⁻¹)^{m k} * W₁.P.coeff (n - k)` (`2 ≤ k ≤ n`) for some `u ∈ Kˣ`. -/
theorem depressed_orbit_iff_exists_weighted_unit
    {W₁ W₂ : CoprimeSuperellipticCurve K m n}
    (hdep₁ : W₁.IsDepressed) (hdep₂ : W₂.IsDepressed) :
    (∃ chg : CoprimeSuperellipticChange K m n, chg • W₁ = W₂) ↔
      ∃ u : Kˣ, ∀ k ∈ Finset.Icc 2 n,
        W₂.P.coeff (n - k) = ((u : K)⁻¹) ^ (m * k) * W₁.P.coeff (n - k) := by
  have hm1 : m ≠ 0 := by have := W₁.hm; omega
  have hn1 : 1 ≤ n := by have := W₁.hn; omega
  have hn_ne : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcomp₁ : W₁.completedPoly = W₁.P := by
    unfold CoprimeSuperellipticCurve.completedPoly CoprimeSuperellipticCurve.shiftPoly
    rw [hdep₁.1, mul_zero, zero_pow hm1, add_zero]
  have hcomp₂ : W₂.completedPoly = W₂.P := by
    unfold CoprimeSuperellipticCurve.completedPoly CoprimeSuperellipticCurve.shiftPoly
    rw [hdep₂.1, mul_zero, zero_pow hm1, add_zero]
  constructor
  · rintro ⟨chg, hchg⟩
    refine ⟨chg.u, fun k hk => ?_⟩
    have hP_aff : W₂.P = affineScalePoly W₁.P ((chg.u : K) ^ m) chg.r := by
      have h1 := congrArg CoprimeSuperellipticCurve.completedPoly hchg
      rw [smul_completedPoly, hcomp₁, hcomp₂] at h1
      exact h1.symm
    let a : K := (chg.u : K) ^ m
    have ha : a ≠ 0 := pow_ne_zero m chg.u.ne_zero
    let P_scaled : K[X] := affineScalePoly W₁.P a 0
    have hP₂_comp : W₂.P = P_scaled.comp (X + C (a⁻¹ * chg.r)) := by
      have h1 : P_scaled.comp (X + C (a⁻¹ * chg.r)) =
          affineScalePoly P_scaled 1 (a⁻¹ * chg.r) := by
        unfold affineScalePoly; simp
      rw [h1]
      dsimp only [P_scaled]
      rw [affineScalePoly_comp_mul W₁.P one_ne_zero ha (a⁻¹ * chg.r) 0,
        mul_one, add_zero, mul_inv_cancel_left₀ ha]
      exact hP_aff
    have hPs_mon : P_scaled.Monic := affineScalePoly_monic W₁.monic_P ha 0
    have hPs_deg : P_scaled.natDegree = n := by
      dsimp only [P_scaled]
      rw [affineScalePoly_natDegree W₁.P ha 0, W₁.natDegree_P]
    have hPs_sub : P_scaled.coeff (n - 1) = 0 := by
      dsimp only [P_scaled, affineScalePoly]
      rw [W₁.natDegree_P, Polynomial.C_0, add_zero, Polynomial.coeff_C_mul,
        comp_C_mul_X_coeff, hdep₁.2, zero_mul, mul_zero]
    have hr_zero : chg.r = 0 := by
      have hsub := hdep₂.2
      rw [hP₂_comp, coeff_comp_X_add_C_subleading hPs_mon hPs_deg hn1, hPs_sub, zero_add] at hsub
      have h1 : a⁻¹ * chg.r = 0 := (mul_eq_zero.mp hsub).resolve_left hn_ne
      exact (mul_eq_zero.mp h1).resolve_left (inv_ne_zero ha)
    rw [hP_aff, hr_zero]
    unfold affineScalePoly
    rw [W₁.natDegree_P, Polynomial.C_0, add_zero, Polynomial.coeff_C_mul, comp_C_mul_X_coeff]
    have hk_le : k ≤ n := (Finset.mem_Icc.mp hk).2
    have hsplit : (((chg.u : K) ^ m)⁻¹) ^ n =
        (((chg.u : K) ^ m)⁻¹) ^ k * (((chg.u : K) ^ m)⁻¹) ^ (n - k) := by
      rw [← pow_add, Nat.add_sub_of_le hk_le]
    rw [hsplit, mul_comm (W₁.P.coeff (n - k)),
      mul_assoc ((((chg.u : K) ^ m)⁻¹) ^ k),
      ← mul_assoc ((((chg.u : K) ^ m)⁻¹) ^ (n - k)), ← mul_pow,
      inv_mul_cancel₀ ha, one_pow, one_mul, ← inv_pow, ← pow_mul]
  · rintro ⟨u, hu_coeff⟩
    let chg : CoprimeSuperellipticChange K m n := ⟨u, 0, 0, Or.inl rfl⟩
    refine ⟨chg, ?_⟩
    have hQ : (chg • W₁).Q = W₂.Q := by
      rw [smul_Q, hdep₂.1]
      unfold smulQ
      simp [chg, hdep₁.1]
    have hP_aff : (chg • W₁).P = affineScalePoly W₁.P ((u : K) ^ m) 0 := by
      have h1 : (chg • W₁).completedPoly = (chg • W₁).P := by
        unfold CoprimeSuperellipticCurve.completedPoly CoprimeSuperellipticCurve.shiftPoly
        rw [hQ, hdep₂.1, mul_zero, zero_pow hm1, add_zero]
      rw [← h1, smul_completedPoly, hcomp₁]
    ext1
    · ext i
      by_cases hgt : n < i
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt ((chg • W₁).natDegree_P.trans_lt hgt),
          Polynomial.coeff_eq_zero_of_natDegree_lt (W₂.natDegree_P.trans_lt hgt)]
      · by_cases hieq : i = n
        · rw [hieq]
          have hlc1 : (chg • W₁).P.coeff n = 1 := by
            have := (chg • W₁).monic_P.leadingCoeff
            rwa [Polynomial.leadingCoeff, (chg • W₁).natDegree_P] at this
          have hlc2 : W₂.P.coeff n = 1 := by
            have := W₂.monic_P.leadingCoeff
            rwa [Polynomial.leadingCoeff, W₂.natDegree_P] at this
          rw [hlc1, hlc2]
        · by_cases hisub : i = n - 1
          · rw [hisub, hdep₂.2, hP_aff]
            unfold affineScalePoly
            rw [W₁.natDegree_P, Polynomial.C_0, add_zero, Polynomial.coeff_C_mul,
              comp_C_mul_X_coeff, hdep₁.2, zero_mul, mul_zero]
          · have hk_mem : n - i ∈ Finset.Icc 2 n := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
            have hi_eq : i = n - (n - i) := by omega
            rw [hi_eq, hu_coeff (n - i) hk_mem, hP_aff]
            unfold affineScalePoly
            rw [W₁.natDegree_P, Polynomial.C_0, add_zero, Polynomial.coeff_C_mul,
              comp_C_mul_X_coeff]
            have ha : ((u : K) ^ m) ≠ 0 := pow_ne_zero m u.ne_zero
            have hk_le : n - i ≤ n := by omega
            have hsplit : (((u : K) ^ m)⁻¹) ^ n =
                (((u : K) ^ m)⁻¹) ^ (n - i) * (((u : K) ^ m)⁻¹) ^ (n - (n - i)) := by
              rw [← pow_add, Nat.add_sub_of_le hk_le]
            rw [hsplit, mul_comm (W₁.P.coeff (n - (n - i))),
              mul_assoc ((((u : K) ^ m)⁻¹) ^ (n - i)),
              ← mul_assoc ((((u : K) ^ m)⁻¹) ^ (n - (n - i))), ← mul_pow,
              inv_mul_cancel₀ ha, one_pow, one_mul, ← inv_pow, ← pow_mul]
    · exact hQ

end Action

end CoprimeSuperellipticChange

/-! ## Section 3: Local & Global Integrality, Good Reduction, IsoClasses & Non-Vacuity -/

namespace CoprimeSuperellipticCurve

section NumberField

variable {K : Type*} [Field K] [NumberField K] {m n : ℕ}

/-- Local `𝓞_{K, v}`-integrality of the generalized long Weierstrass equation
`Y^m + ∑_{j=1}^{m-1} A_j(X) Y^j = P(X)` at a finite place `v : FinitePlace K`: every coefficient of
`W.P` and of `W.yCoeff j` (`1 ≤ j ≤ m - 1`) has `v`-adic norm at most `1`. -/
def IsLocalIntegral (W : CoprimeSuperellipticCurve K m n) (v : FinitePlace K) : Prop :=
  (∀ i : ℕ, v (W.P.coeff i) ≤ 1) ∧
    (∀ j ∈ Finset.Icc 1 (m - 1), ∀ i : ℕ, v ((W.yCoeff j).coeff i) ≤ 1)

/-- Global `𝓞 K`-integrality of the generalized long Weierstrass equation: every coefficient of
`W.P` and of `W.yCoeff j` (`1 ≤ j ≤ m - 1`) lies in `𝓞 K`. -/
def IsGlobalIntegral (W : CoprimeSuperellipticCurve K m n) : Prop :=
  (∀ i : ℕ, ∃ a : 𝓞 K, algebraMap (𝓞 K) K a = W.P.coeff i) ∧
    (∀ j ∈ Finset.Icc 1 (m - 1), ∀ i : ℕ,
      ∃ b : 𝓞 K, algebraMap (𝓞 K) K b = (W.yCoeff j).coeff i)

lemma IsGlobalIntegral.isLocalIntegral {W : CoprimeSuperellipticCurve K m n}
    (hW : W.IsGlobalIntegral) (v : FinitePlace K) :
    W.IsLocalIntegral v := by
  refine ⟨fun i => ?_, fun j hj i => ?_⟩
  · obtain ⟨a, ha⟩ := hW.1 i
    rw [← ha, ← NumberField.RingOfIntegers.coe_eq_algebraMap, ← FinitePlace.norm_embedding_eq]
    exact FinitePlace.norm_le_one K v.maximalIdeal a
  · obtain ⟨b, hb⟩ := hW.2 j hj i
    rw [← hb, ← NumberField.RingOfIntegers.coe_eq_algebraMap, ← FinitePlace.norm_embedding_eq]
    exact FinitePlace.norm_le_one K v.maximalIdeal b

/-- Local smooth Weierstrass reduction at `v : FinitePlace K`: `W` admits an isomorphic locally
`𝓞_{K, v}`-integral long Weierstrass model `chg • W` whose Lockhart–Bouw–Wewers discriminant
`(chg • W).Δ` is a `v`-adic unit (`v (chg • W).Δ = 1`). -/
def HasGoodReductionAt (W : CoprimeSuperellipticCurve K m n) (v : FinitePlace K) : Prop :=
  ∃ chg : CoprimeSuperellipticChange K m n, (chg • W).IsLocalIntegral v ∧ v (chg • W).Δ = 1

/-- `W` has good reduction outside `S : Finset (FinitePlace K)` if `W.HasGoodReductionAt v` holds at
every finite place `v ∉ S`. -/
def HasGoodReductionOutside (W : CoprimeSuperellipticCurve K m n)
    (S : Finset (FinitePlace K)) : Prop :=
  ∀ v : FinitePlace K, v ∉ S → W.HasGoodReductionAt v

@[simp]
lemma hasGoodReductionAt_smul_iff (chg : CoprimeSuperellipticChange K m n)
    (W : CoprimeSuperellipticCurve K m n) (v : FinitePlace K) :
    (chg • W).HasGoodReductionAt v ↔ W.HasGoodReductionAt v := by
  constructor
  · rintro ⟨c, hint, hΔ⟩
    exact ⟨c * chg, by simpa [mul_smul] using hint, by simpa [mul_smul] using hΔ⟩
  · rintro ⟨c, hint, hΔ⟩
    refine ⟨c * chg⁻¹, ?_, ?_⟩
    · simpa [mul_smul, inv_smul_smul] using hint
    · simpa [mul_smul, inv_smul_smul] using hΔ

@[simp]
lemma hasGoodReductionOutside_smul_iff (chg : CoprimeSuperellipticChange K m n)
    (W : CoprimeSuperellipticCurve K m n) (S : Finset (FinitePlace K)) :
    (chg • W).HasGoodReductionOutside S ↔ W.HasGoodReductionOutside S := by
  simp [HasGoodReductionOutside]

private lemma finitePlace_poly_pow_coeff_le_one (v : FinitePlace K) {F : K[X]}
    (hF : ∀ i : ℕ, v (F.coeff i) ≤ 1) :
    ∀ (k i : ℕ), v ((F ^ k).coeff i) ≤ 1 := by
  have hfinset_sum_le :
      ∀ {ι : Type} (A : Finset ι) (g : ι → K),
        (∀ a ∈ A, v (g a) ≤ 1) → v (∑ a ∈ A, g a) ≤ 1 := by
    intro ι A g
    induction A using Finset.cons_induction with
    | empty => intro _; simp
    | cons a B _ ih =>
      intro hAB
      rw [Finset.sum_cons]
      exact (FinitePlace.add_le v _ _).trans
        (max_le (hAB a (Finset.mem_cons_self a B))
          (ih fun b hb => hAB b (Finset.mem_cons_of_mem hb)))
  intro k
  induction k with
  | zero =>
    intro i
    rw [pow_zero, Polynomial.coeff_one]
    split_ifs <;> simp
  | succ r ih =>
    intro i
    rw [pow_succ, Polynomial.coeff_mul]
    refine hfinset_sum_le (Finset.antidiagonal i) _ fun p _ => ?_
    rw [map_mul]
    exact (mul_le_mul (ih p.1) (hF p.2) (apply_nonneg v _) zero_le_one).trans (by norm_num)

/-- At any tame finite place `v` (`v (m : K) = 1`) where `W` has smooth reduction `W_v = chg • W`,
the completed polynomial `W_v.completedPoly` has `v`-integral coefficients and `v`-unit
discriminant (`v W_v.completedPoly.discr = 1`). -/
lemma exists_local_completedPoly_unit_discr_of_hasGoodReductionAt
    {W : CoprimeSuperellipticCurve K m n} {v : FinitePlace K}
    (hgood : W.HasGoodReductionAt v) (hvm : v (m : K) = 1) :
    ∃ chg : CoprimeSuperellipticChange K m n,
      (∀ i : ℕ, v ((chg • W).completedPoly.coeff i) ≤ 1) ∧
        v (chg • W).completedPoly.discr = 1 := by
  have hm2 : 2 ≤ m := W.hm
  obtain ⟨chg, ⟨hP, hy⟩, hΔ⟩ := hgood
  have hmem_pred : m - 1 ∈ Finset.Icc 1 (m - 1) := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
  have hQ_le1 : ∀ i : ℕ, v ((chg • W).Q.coeff i) ≤ 1 := by
    have h1 := hy (m - 1) hmem_pred
    rwa [yCoeff_pred_eq_Q (chg • W)] at h1
  have hvinv : v (1 / (m : K)) = 1 := by
    rw [one_div, map_inv₀, hvm, inv_one]
  have hshift_le1 : ∀ i : ℕ, v ((chg • W).shiftPoly.coeff i) ≤ 1 := by
    intro i
    unfold shiftPoly
    rw [Polynomial.coeff_C_mul, map_mul, hvinv, one_mul]
    exact hQ_le1 i
  refine ⟨chg, fun i => ?_, ?_⟩
  · unfold completedPoly
    rw [Polynomial.coeff_add]
    exact (FinitePlace.add_le v _ _).trans
      (max_le (hP i) (finitePlace_poly_pow_coeff_le_one v hshift_le1 m i))
  · unfold Δ at hΔ
    rw [map_mul, map_pow, hvm, one_pow, one_mul, map_pow] at hΔ
    have hnn : 0 ≤ v (chg • W).completedPoly.discr := apply_nonneg v _
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (v (chg • W).completedPoly.discr) ^ (m - 1) < 1 :=
        pow_lt_one₀ hnn hlt (by omega)
      linarith
    · have : 1 < (v (chg • W).completedPoly.discr) ^ (m - 1) :=
        one_lt_pow₀ hgt (by omega)
      linarith

end NumberField

end CoprimeSuperellipticCurve

/-- Orbit setoid of `CoprimeSuperellipticChange K m n` acting on `CoprimeSuperellipticCurve K m n`. -/
abbrev coprimeSuperellipticSetoid (K : Type*) [Field K] [CharZero K] (m n : ℕ) :
    Setoid (CoprimeSuperellipticCurve K m n) :=
  MulAction.orbitRel (CoprimeSuperellipticChange K m n) (CoprimeSuperellipticCurve K m n)

/-- `K`-isomorphism classes of coprime pointed superelliptic curves (`CoprimeSuperellipticCurve K m n`
modulo the action of `CoprimeSuperellipticChange K m n`). -/
abbrev CoprimeSuperellipticIsoClass (K : Type*) [Field K] [CharZero K] (m n : ℕ) : Type _ :=
  Quotient (coprimeSuperellipticSetoid K m n)

namespace CoprimeSuperellipticIsoClass

/-- Well-defined good-reduction predicate on `K`-isomorphism classes `c` outside `S`. -/
def HasGoodReductionOutside {K : Type*} [Field K] [NumberField K] {m n : ℕ}
    (S : Finset (FinitePlace K)) (c : CoprimeSuperellipticIsoClass K m n) : Prop :=
  Quotient.liftOn c (fun W => W.HasGoodReductionOutside S) fun _ W₂ hrel => by
    rcases hrel with ⟨chg, rfl⟩
    exact propext (CoprimeSuperellipticCurve.hasGoodReductionOutside_smul_iff chg W₂ S)

@[simp]
lemma hasGoodReductionOutside_mk {K : Type*} [Field K] [NumberField K] {m n : ℕ}
    (S : Finset (FinitePlace K)) (W : CoprimeSuperellipticCurve K m n) :
    HasGoodReductionOutside S (Quotient.mk (coprimeSuperellipticSetoid K m n) W) ↔
      W.HasGoodReductionOutside S :=
  Iff.rfl

end CoprimeSuperellipticIsoClass

/-! ## Section 4: Explicit Non-Vacuity Witnesses (All Coprime `(m, n)` & Wild Triadic Picard) -/

/-- Canonical diagonal superelliptic curve `Y^m = X^n + 1` (`2 ≤ m`, `3 ≤ n`, `Nat.Coprime m n`). -/
def diagonalSuperellipticCurve (K : Type*) [Field K] [CharZero K]
    (m n : ℕ) (hm : 2 ≤ m) (hn : 3 ≤ n) (hcop : Nat.Coprime m n) :
    CoprimeSuperellipticCurve K m n where
  hm := hm
  hn := hn
  coprime_mn := hcop
  P := X ^ n + 1
  Q := 0
  monic_P := (Polynomial.monic_X_pow n).add_of_left (by
    have h1 : (1 : K[X]) = C 1 := Polynomial.C_1.symm
    rw [h1, Polynomial.degree_C one_ne_zero, Polynomial.degree_X_pow]
    exact_mod_cast (show 0 < n by omega))
  natDegree_P := by
    have h1 : (1 : K[X]) = C 1 := Polynomial.C_1.symm
    rw [h1, Polynomial.natDegree_add_eq_left_of_natDegree_lt]
    · exact Polynomial.natDegree_X_pow n
    · rw [Polynomial.natDegree_C, Polynomial.natDegree_X_pow]; omega
  mul_natDegree_Q_lt := by simp; omega
  separable_completed := by
    have h0 : (C (1 / (m : K)) * (0 : K[X])) ^ m = 0 := by
      rw [mul_zero, zero_pow (by omega)]
    rw [h0, add_zero, ← Polynomial.C_1]
    exact separable_X_pow_add_C (by omega) one_ne_zero

lemma diagonalSuperellipticCurve_Δ {K : Type*} [Field K] [CharZero K]
    (m n : ℕ) (hm : 2 ≤ m) (hn : 3 ≤ n) (hcop : Nat.Coprime m n) :
    (diagonalSuperellipticCurve K m n hm hn hcop).Δ =
      (m : K) ^ (m * (n - 1)) *
        ((-1 : K) ^ (n * (n - 1) / 2) * (n : K) ^ n) ^ (m - 1) := by
  unfold CoprimeSuperellipticCurve.Δ CoprimeSuperellipticCurve.completedPoly
    CoprimeSuperellipticCurve.shiftPoly diagonalSuperellipticCurve
  simp only [mul_zero, zero_pow (show m ≠ 0 by omega), add_zero]
  have h1 : (X ^ n + 1 : K[X]) = X ^ n + C 1 := by rw [Polynomial.C_1]
  rw [h1, discr_X_pow_add_C (by omega) one_ne_zero, one_pow, mul_one]

/-- **All-`(m, n)` Non-Vacuity Theorem**:
For every coprime pair `(m, n)` (`2 ≤ m`, `3 ≤ n`) and every algebraic number field `K`,
`diagonalSuperellipticCurve K m n hm hn hcop` (`Y^m = X^n + 1`) is globally `𝓞 K`-integral and
has good reduction outside `sUnitSupport ((m * n : ℕ) : K)`. -/
theorem diagonalSuperellipticCurve_hasGoodReductionOutside
    (K : Type*) [Field K] [NumberField K]
    (m n : ℕ) (hm : 2 ≤ m) (hn : 3 ≤ n) (hcop : Nat.Coprime m n) :
    let hmn_ne : ((m * n : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
    (diagonalSuperellipticCurve K m n hm hn hcop).IsGlobalIntegral ∧
      (diagonalSuperellipticCurve K m n hm hn hcop).HasGoodReductionOutside
        (sUnitSupport ((m * n : ℕ) : K) hmn_ne) := by
  intro hmn_ne
  let W := diagonalSuperellipticCurve K m n hm hn hcop
  have hglob : W.IsGlobalIntegral := by
    refine ⟨fun i => ?_, fun j hj i => ?_⟩
    · dsimp only [W, diagonalSuperellipticCurve]
      rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_one]
      by_cases hin : i = n
      · rw [hin]
        have hn0 : n ≠ 0 := by omega
        simp only [↓reduceIte, hn0, add_zero]
        exact ⟨1, map_one _⟩
      · by_cases hi0 : i = 0
        · rw [hi0]
          have h0n : (0 : ℕ) ≠ n := by omega
          simp only [h0n, ↓reduceIte, zero_add]
          exact ⟨1, map_one _⟩
        · simp only [hin, hi0, ↓reduceIte, add_zero]
          exact ⟨0, map_zero _⟩
    · have hy0 : W.yCoeff j = 0 :=
        W.yCoeff_eq_zero_of_Q_eq_zero rfl hj
      rw [hy0, Polynomial.coeff_zero]
      exact ⟨0, map_zero _⟩
  refine ⟨hglob, fun v hv => ⟨1, ?_, ?_⟩⟩
  · rw [one_smul]
    exact hglob.isLocalIntegral v
  · rw [one_smul, diagonalSuperellipticCurve_Δ]
    have hv_mn : v ((m * n : ℕ) : K) = 1 :=
      by_contra fun hne => hv ((mem_sUnitSupport_iff hmn_ne v).mpr hne)
    have hv_nat_le1 : ∀ k : ℕ, v (k : K) ≤ 1 := fun k => by
      have hcoe : (k : K) = algebraMap (𝓞 K) K (k : 𝓞 K) := by norm_cast
      rw [hcoe, ← FinitePlace.norm_embedding_eq]
      exact FinitePlace.norm_le_one K v.maximalIdeal (k : 𝓞 K)
    have hvm_le1 : v (m : K) ≤ 1 := hv_nat_le1 m
    have hvn_le1 : v (n : K) ≤ 1 := hv_nat_le1 n
    have hvm_pos : 0 < v (m : K) := FinitePlace.pos_iff.mpr (Nat.cast_ne_zero.mpr (by omega))
    have hvn_pos : 0 < v (n : K) := FinitePlace.pos_iff.mpr (Nat.cast_ne_zero.mpr (by omega))
    have hprod : v (m : K) * v (n : K) = 1 := by
      rw [← map_mul]; simpa [Nat.cast_mul] using hv_mn
    have hvm : v (m : K) = 1 := by nlinarith
    have hvn : v (n : K) = 1 := by nlinarith
    rw [map_mul, map_pow, hvm, one_pow, one_mul, map_pow, map_mul, map_pow,
      map_neg_eq_map, map_one, one_pow, one_mul, map_pow, hvn, one_pow, one_pow]

/-- Nonspecial Picard curve `Y³ - π Y² - Y = X⁴` (`m = 3, n = 4`, genus `3`) over any number field
`K` equipped with `π : 𝓞 K` satisfying `π² = -3`: globally `𝓞_K`-integral with `Δ = -2^{16}`,
demonstrating good reduction even at wild triadic places `v ∣ 3`. -/
def wildThreePicardCurve {K : Type*} [Field K] [NumberField K]
    (π : 𝓞 K) (hπ : (algebraMap (𝓞 K) K π) ^ 2 = -3) :
    CoprimeSuperellipticCurve K 3 4 :=
  have hπ_ne : algebraMap (𝓞 K) K π ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by decide)] at hπ
    norm_num at hπ
  have hc_ne : ((1 / ((3 : ℕ) : K)) * (-(algebraMap (𝓞 K) K π))) ^ 3 ≠ 0 :=
    pow_ne_zero 3 (mul_ne_zero (by norm_num) (neg_ne_zero.mpr hπ_ne))
  { hm := by decide
    hn := by decide
    coprime_mn := by decide
    P := X ^ 4
    Q := C (-(algebraMap (𝓞 K) K π))
    monic_P := Polynomial.monic_X_pow 4
    natDegree_P := Polynomial.natDegree_X_pow 4
    mul_natDegree_Q_lt := by
      rw [Polynomial.natDegree_C]; decide
    separable_completed := by
      have hrw :
          (X ^ 4 + (C (1 / ((3 : ℕ) : K)) * C (-(algebraMap (𝓞 K) K π))) ^ 3 : K[X]) =
            X ^ 4 + C (((1 / ((3 : ℕ) : K)) * (-(algebraMap (𝓞 K) K π))) ^ 3) := by
        rw [← Polynomial.C_mul, ← Polynomial.C_pow]
      rw [hrw]
      exact separable_X_pow_add_C (by decide) hc_ne }

lemma wildThreePicardCurve_Δ {K : Type*} [Field K] [NumberField K]
    (π : 𝓞 K) (hπ : (algebraMap (𝓞 K) K π) ^ 2 = -3) :
    (wildThreePicardCurve π hπ).Δ = -((2 : K) ^ 16) := by
  set pK : K := algebraMap (𝓞 K) K π
  have hp_ne : pK ≠ 0 := by
    intro h0; rw [h0, zero_pow (by decide)] at hπ; norm_num at hπ
  let c : K := ((1 / ((3 : ℕ) : K)) * (-pK)) ^ 3
  have hc_ne : c ≠ 0 := pow_ne_zero 3 (mul_ne_zero (by norm_num) (neg_ne_zero.mpr hp_ne))
  unfold CoprimeSuperellipticCurve.Δ CoprimeSuperellipticCurve.completedPoly
    CoprimeSuperellipticCurve.shiftPoly wildThreePicardCurve
  have hrw :
      (X ^ 4 + (C (1 / ((3 : ℕ) : K)) * C (-pK)) ^ 3 : K[X]) = X ^ 4 + C c := by
    dsimp only [c]
    rw [← Polynomial.C_mul, ← Polynomial.C_pow]
  change ((3 : ℕ) : K) ^ (3 * (4 - 1)) *
      (X ^ 4 + (C (1 / ((3 : ℕ) : K)) * C (-pK)) ^ 3 : K[X]).discr ^ (3 - 1) = -((2 : K) ^ 16)
  rw [hrw, discr_X_pow_add_C (by decide) hc_ne]
  have hc6 : (c ^ 3) ^ 2 = (pK ^ 2) ^ 9 / (3 : K) ^ 18 := by
    dsimp only [c]
    norm_num
    ring
  calc
    ((3 : ℕ) : K) ^ (3 * (4 - 1)) *
        ((-1 : K) ^ (4 * (4 - 1) / 2) * ((4 : ℕ) : K) ^ 4 * c ^ (4 - 1)) ^ (3 - 1)
      = (3 : K) ^ 9 * ((256 : K) ^ 2 * (c ^ 3) ^ 2) := by norm_num; ring
    _ = (3 : K) ^ 9 * ((256 : K) ^ 2 * ((pK ^ 2) ^ 9 / (3 : K) ^ 18)) := by rw [hc6]
    _ = (3 : K) ^ 9 * ((256 : K) ^ 2 * (((-3 : K) ^ 9) / (3 : K) ^ 18)) := by rw [hπ]
    _ = -((2 : K) ^ 16) := by norm_num

/-- **Wild-Characteristic-`3` Nonspecial Picard Curve Non-Vacuity Theorem**:
There exists a quadratic number field `K` (`[K : ℚ] ≤ 2`, namely `ℚ(√(-3))`) and an explicit
globally `𝓞_K`-integral nonspecial Picard curve `W : CoprimeSuperellipticCurve K 3 4` (`m = 3,
n = 4`, smooth plane quartic of genus `3`) having good reduction outside `sUnitSupport (2 : K)`
and, in particular, smooth reduction at every wild triadic place `v ∣ 3` (with at least one such
triadic place `v₃` satisfying `v₃ (3 : K) < 1`). -/
theorem exists_wildThreePicardCurve_good_at_three :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K)
      (W : CoprimeSuperellipticCurve K 3 4),
      W.IsGlobalIntegral ∧
      W.HasGoodReductionOutside (sUnitSupport (2 : K) two_ne_zero) ∧
      (∃ v₃ : FinitePlace K, v₃ (3 : K) < 1) ∧
      (∀ v : FinitePlace K, v (3 : K) < 1 → W.HasGoodReductionAt v) := by
  let P₃ : ℚ[X] := X ^ 2 + C (3 : ℚ)
  have hP₃_mon : P₃.Monic := (Polynomial.monic_X_pow 2).add_of_left (by
    rw [Polynomial.degree_C (by norm_num : (3 : ℚ) ≠ 0), Polynomial.degree_X_pow]
    decide)
  have hP₃_deg : P₃.natDegree = 2 := by
    dsimp only [P₃]
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt]
    · exact Polynomial.natDegree_X_pow 2
    · rw [Polynomial.natDegree_C, Polynomial.natDegree_X_pow]; decide
  let K : Type := P₃.SplittingField
  have : CharZero K := charZero_of_ringHom (algebraMap ℚ K)
  have : NumberField K := {}
  have hsp : (P₃.map (algebraMap ℚ K)).Splits := Polynomial.SplittingField.splits P₃
  have hdeg_map : (P₃.map (algebraMap ℚ K)).natDegree = 2 :=
    (P₃.natDegree_map_eq_of_injective (algebraMap ℚ K).injective).trans hP₃_deg
  have hcard_roots : (P₃.map (algebraMap ℚ K)).roots.card = 2 :=
    hsp.natDegree_eq_card_roots.symm.trans hdeg_map
  have hex_root : ∃ α : K, α ∈ (P₃.map (algebraMap ℚ K)).roots := by
    by_contra hnone
    push Not at hnone
    have hempty : (P₃.map (algebraMap ℚ K)).roots = 0 := Multiset.eq_zero_of_forall_notMem hnone
    rw [hempty, Multiset.card_zero] at hcard_roots
    omega
  obtain ⟨α, hα_mem⟩ := hex_root
  have hα_eval : Polynomial.aeval α P₃ = 0 := by
    rw [Polynomial.aeval_def, ← Polynomial.eval_map]
    exact (Polynomial.mem_roots (hP₃_mon.map (algebraMap ℚ K)).ne_zero).mp hα_mem
  have hα_sq : α ^ 2 = -3 := by
    dsimp only [P₃] at hα_eval
    rw [map_add, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, map_ofNat] at hα_eval
    linear_combination hα_eval
  have hα_int : IsIntegral ℤ α := by
    let P_Z : ℤ[X] := X ^ 2 + C (3 : ℤ)
    have hPZ_mon : P_Z.Monic := (Polynomial.monic_X_pow 2).add_of_left (by
      rw [Polynomial.degree_C (by decide : (3 : ℤ) ≠ 0), Polynomial.degree_X_pow]
      decide)
    refine ⟨P_Z, hPZ_mon, ?_⟩
    dsimp only [P_Z]
    rw [Polynomial.eval₂_add, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C]
    simp only [eq_intCast, Int.cast_ofNat]
    linear_combination hα_sq
  let π : 𝓞 K := ⟨α, hα_int⟩
  have hπ_sq : (algebraMap (𝓞 K) K π) ^ 2 = -3 := hα_sq
  let W : CoprimeSuperellipticCurve K 3 4 := wildThreePicardCurve π hπ_sq
  have hglob : W.IsGlobalIntegral := by
    refine ⟨fun i => ?_, fun j hj i => ?_⟩
    · dsimp only [W, wildThreePicardCurve]
      rw [Polynomial.coeff_X_pow]
      split_ifs
      · exact ⟨1, map_one _⟩
      · exact ⟨0, map_zero _⟩
    · have hj_cases : j = 1 ∨ j = 2 := by
        have := Finset.mem_Icc.mp hj; omega
      rcases hj_cases with rfl | rfl
      · have hy1 : W.yCoeff 1 = C (-1 : K) := by
          dsimp only [W, CoprimeSuperellipticCurve.yCoeff, CoprimeSuperellipticCurve.shiftPoly,
            wildThreePicardCurve]
          rw [← Polynomial.C_mul, ← Polynomial.C_pow, ← Polynomial.C_mul]
          congr 1
          calc
            ((Nat.choose 3 1 : ℕ) : K) * ((1 / ((3 : ℕ) : K)) * -(algebraMap (𝓞 K) K π)) ^ (3 - 1)
              = (1 / 3 : K) * (algebraMap (𝓞 K) K π) ^ 2 := by norm_num; ring
            _ = -1 := by rw [hπ_sq]; norm_num
        rw [hy1, Polynomial.coeff_C]
        split_ifs
        · exact ⟨-1, by simp⟩
        · exact ⟨0, map_zero _⟩
      · have hy2 : W.yCoeff 2 = C (-(algebraMap (𝓞 K) K π)) := by
          have := W.yCoeff_pred_eq_Q
          simpa [W, wildThreePicardCurve] using this
        rw [hy2, Polynomial.coeff_C]
        split_ifs
        · exact ⟨-π, map_neg (algebraMap (𝓞 K) K) π⟩
        · exact ⟨0, map_zero _⟩
  have hgood_out : W.HasGoodReductionOutside (sUnitSupport (2 : K) two_ne_zero) := by
    intro v hv
    refine ⟨1, ?_, ?_⟩
    · rw [one_smul]; exact hglob.isLocalIntegral v
    · rw [one_smul]
      dsimp only [W]
      rw [wildThreePicardCurve_Δ π hπ_sq, map_neg_eq_map, map_pow]
      have hv2 : v (2 : K) = 1 :=
        by_contra fun hne => hv ((mem_sUnitSupport_iff two_ne_zero v).mpr hne)
      rw [hv2, one_pow]
  have hex_v3 : ∃ v₃ : FinitePlace K, v₃ (3 : K) < 1 := by
    by_contra hall
    push Not at hall
    have hv_inv_le1 : ∀ v : FinitePlace K, v ((3 : K)⁻¹) ≤ 1 := fun v => by
      have hle : v (3 : K) ≤ 1 := by
        have hcoe : (3 : K) = algebraMap (𝓞 K) K (3 : 𝓞 K) := by norm_cast
        rw [hcoe, ← FinitePlace.norm_embedding_eq]
        exact FinitePlace.norm_le_one K v.maximalIdeal (3 : 𝓞 K)
      have heq1 : v (3 : K) = 1 := le_antisymm hle (hall v)
      rw [map_inv₀, heq1, inv_one]
    obtain ⟨y, hy⟩ := exists_ringOfIntegers_of_forall_finitePlace_le_one hv_inv_le1
    have hy_int_K : IsIntegral ℤ ((3 : K)⁻¹) := hy ▸ y.2
    have hmap_Q : algebraMap ℚ K ((3 : ℚ)⁻¹) = (3 : K)⁻¹ := by
      rw [map_inv₀, map_ofNat]
    rw [← hmap_Q] at hy_int_K
    have hy_int_Q : IsIntegral ℤ ((3 : ℚ)⁻¹) :=
      isIntegral_algebraMap_iff.mp hy_int_K
    obtain ⟨z, hz⟩ := (IsIntegrallyClosed.isIntegral_iff (R := ℤ) (K := ℚ)).mp hy_int_Q
    have hz_mul : (3 : ℚ) * (z : ℚ) = 1 := by
      have h1 : (algebraMap ℤ ℚ z) = (3 : ℚ)⁻¹ := hz
      have h2 : (z : ℚ) = (3 : ℚ)⁻¹ := h1
      rw [h2]; norm_num
    have hz_int : (3 : ℤ) * z = 1 := by exact_mod_cast hz_mul
    omega
  refine ⟨K, inferInstance, inferInstance, W, hglob, hgood_out, hex_v3, fun v hv3 => ?_⟩
  apply hgood_out v
  intro hv2_mem
  have hv2_ne1 : v (2 : K) ≠ 1 := (mem_sUnitSupport_iff two_ne_zero v).mp hv2_mem
  have hv2_le1 : v (2 : K) ≤ 1 := by
    have hcoe : (2 : K) = algebraMap (𝓞 K) K (2 : 𝓞 K) := by norm_cast
    rw [hcoe, ← FinitePlace.norm_embedding_eq]
    exact FinitePlace.norm_le_one K v.maximalIdeal (2 : 𝓞 K)
  have hv2_lt1 : v (2 : K) < 1 := lt_of_le_of_ne hv2_le1 hv2_ne1
  have h1 : (1 : ℝ) = v ((3 : K) + (-2 : K)) := by norm_num
  have hultra := h1.trans_le (FinitePlace.add_le v (3 : K) (-2 : K))
  rw [map_neg_eq_map] at hultra
  linarith [max_lt hv3 hv2_lt1]

end TruthMines.PicardAndSuperellipticEffectiveShafarevich
