import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.SumTwoSquares
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Gaussian Horizontal-Line Reductions, Congruence Root Counts, and Gauss Reciprocity for `n² + 1`

This module develops the exact algebraic and Gaussian-integer foundations for **Landau's fourth
problem** (1912 ICM: whether infinitely many primes have the form `p = n² + 1`):

1. **Non-weakening parity, decimal-residue, and Gaussian horizontal-line reductions**:
   - Four never divides `n² + 1`, `n² + 1` is never a square for `n ≥ 1`, and every prime factor
     `p ∣ n² + 1` satisfies `p = 2 ∨ p ≡ 1 (mod 4)`.
   - Every prime of the form `n² + 1` beyond `1² + 1 = 2` occurs at even `n = 2m` (`4m² + 1`),
     and beyond `2² + 1 = 5` satisfies `m ≡ 0, 2, 3 (mod 5)` (`n ≡ 0, 4, 6 (mod 10)`), yielding
     strict non-weakening `Set.Infinite` equivalences eliminating `7/10` of integer inputs.
   - Exact rational-integer divisibility characterization `(⟨n, 1⟩ : GaussianInt) ∣ ⟨m, 0⟩ ↔
     (n² + 1) ∣ m` in `ℤ[i]`, giving an unconditional `↔` equivalence between rational primality of
     `n² + 1` (`n ≥ 1`) and irreducibility of `n + i` along the horizontal line `Im(z) = 1` in
     `GaussianInt` (`natPrime_landauQuadratic_iff_irreducible_gaussianHorizontalLine`).
2. **Exact multiplicativity and `χ₄` prime law of the quadratic congruence root count `ρ_h(m)`**:
   - Chinese Remainder Theorem multiplicativity `quadRootCount h (m * k) = quadRootCount h m *
     quadRootCount h k` for coprime moduli `m, k`.
   - Complete prime and dyadic evaluation for `h = 1`: `ρ₁(1) = 1`, `ρ₁(2) = 1`, `ρ₁(m) = 0`
     whenever `4 ∣ m` (including all `2^k` for `k ≥ 2`), and `(ρ₁(p) : ℤ) = 1 + χ₄(p)` for every
     odd prime `p` (`ρ₁(p) = 2` for `p ≡ 1 (mod 4)` and `ρ₁(p) = 0` for `p ≡ 3 (mod 4)`).
3. **Full composite-modulus Gauss correspondence and Merikoski–Deshouillers–Iwaniec reciprocity**:
   - Forward Brahmagupta–Bezout reciprocity (`gaussReciprocityRoot_sq_add_one_and_exact_fraction`):
     for any `r * rBar - s * sBar = 1`, `ν := -(r * sBar + s * rBar)` satisfies
     `ν² + 1 = (r² + s²)(rBar² + sBar²)` and the exact rational identity
     `ν / (r² + s²) = r / (s(r² + s²)) - rBar / s` (with integer difference for every residue
     representative modulo `r² + s²`, formalizing Lemma 17 of Merikoski, *J. Eur. Math. Soc.* 25,
     2023, `arXiv:1908.08816v3`).
   - Converse Euclidean-`ℤ[i]` Gauss correspondence (`exists_coprime_sq_add_sq_of_dvd_sq_add_one`):
     for **every** composite or prime modulus `m ≥ 1` and root `ν ∈ ℤ` with `m ∣ ν² + 1`, taking
     `g = gcd(⟨m, 0⟩, ⟨ν, 1⟩)` in `GaussianInt` produces coprime integers `(r, s)` with
     `r² + s² = m`, `m ∣ (r * ν + s)`, and `m ∣ (s * ν - r)`.
-/

set_option autoImplicit false

namespace TruthMines.LandauFourthProblem

/-- The classical Landau quadratic polynomial `n² + 1`. -/
def landauQuadratic (n : ℕ) : ℕ :=
  n ^ 2 + 1

/-- The even-argument Landau polynomial `(2m)² + 1 = 4m² + 1`. -/
def evenQuarterLandauQuadratic (m : ℕ) : ℕ :=
  4 * m ^ 2 + 1

/-- The shifted quadratic polynomial `n² + h` studied by Grimmelt and Merikoski
(`arXiv:2505.00493v2`). -/
def shiftedQuadratic (h n : ℕ) : ℕ :=
  n ^ 2 + h

/-- The horizontal-line Gaussian integer `n + i ∈ ℤ[i]` of imaginary part `1`. -/
def gaussianHorizontalLine (n : ℤ) : GaussianInt :=
  ⟨n, 1⟩

/-- The non-principal Dirichlet character `χ₄ : ℕ → ℤ` modulo `4`. -/
def chiFourInt (n : ℕ) : ℤ :=
  if n % 2 = 0 then 0 else if n % 4 = 1 then 1 else -1

/-- The set of roots `ν ∈ ℤ/mℤ` of the quadratic congruence `ν² + h ≡ 0 (mod m)`. -/
def quadRootSet (h m : ℕ) [NeZero m] : Finset (ZMod m) :=
  Finset.univ.filter (fun ν : ZMod m => ν ^ 2 + (h : ZMod m) = 0)

/-- The root-counting function `ρ_h(m) = #{ν ∈ ℤ/mℤ : ν² + h ≡ 0 (mod m)}`. -/
def quadRootCount (h m : ℕ) [NeZero m] : ℕ :=
  (quadRootSet h m).card

/-! ## Non-weakening parity, decimal, and Gaussian horizontal-line reductions -/

/-- `landauQuadratic (2 * m) = evenQuarterLandauQuadratic m`. -/
theorem landauQuadratic_two_mul (m : ℕ) :
    landauQuadratic (2 * m) = evenQuarterLandauQuadratic m := by
  unfold landauQuadratic evenQuarterLandauQuadratic
  ring

/-- `4` never divides `n² + 1`. -/
theorem four_not_dvd_landauQuadratic (n : ℕ) : ¬ 4 ∣ landauQuadratic n := by
  unfold landauQuadratic
  intro hdvd
  have hmod : (n ^ 2 + 1) % 4 = 0 := Nat.mod_eq_zero_of_dvd hdvd
  have hcases : n % 2 = 0 ∨ n % 2 = 1 := Nat.mod_two_eq_zero_or_one n
  rcases hcases with h0 | h1
  · obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k := ⟨n / 2, by omega⟩
    have heq : (2 * k) ^ 2 + 1 = 4 * k ^ 2 + 1 := by ring
    omega
  · obtain ⟨k, hk⟩ : ∃ k, n = 2 * k + 1 := ⟨n / 2, by omega⟩
    rw [hk] at hmod
    have heq : (2 * k + 1) ^ 2 + 1 = 4 * (k ^ 2 + k) + 2 := by ring
    omega

/-- For `n ≥ 1`, `n² + 1` is strictly between consecutive squares `n²` and `(n + 1)²`, hence
never a perfect square. -/
theorem landauQuadratic_not_isSquare_of_pos {n : ℕ} (hn : 1 ≤ n) :
    ¬ IsSquare (landauQuadratic n) := by
  unfold landauQuadratic
  rintro ⟨r, hr⟩
  have hlow : n < r := by
    by_contra hle
    have hle' : r ≤ n := Nat.le_of_not_lt hle
    have : r * r ≤ n * n := Nat.mul_le_mul hle' hle'
    nlinarith
  have hhigh : r < n + 1 := by
    by_contra hge
    have hge' : n + 1 ≤ r := Nat.le_of_not_lt hge
    have : (n + 1) * (n + 1) ≤ r * r := Nat.mul_le_mul hge' hge'
    nlinarith
  omega

/-- Every prime divisor `p` of `n² + 1` satisfies `p = 2` or `p ≡ 1 (mod 4)`. -/
theorem prime_dvd_landauQuadratic_eq_two_or_mod_four_eq_one {n p : ℕ}
    (hp : Nat.Prime p) (hdvd : p ∣ landauQuadratic n) :
    p = 2 ∨ p % 4 = 1 := by
  have : Fact (Nat.Prime p) := ⟨hp⟩
  have hcast : ((landauQuadratic n : ℕ) : ZMod p) = 0 :=
    (ZMod.natCast_eq_zero_iff (landauQuadratic n) p).mpr hdvd
  have hsq : IsSquare (-1 : ZMod p) := by
    refine ⟨(n : ZMod p), ?_⟩
    unfold landauQuadratic at hcast
    push_cast at hcast
    linear_combination -hcast
  have hne3 : p % 4 ≠ 3 := (ZMod.exists_sq_eq_neg_one_iff (p := p)).mp hsq
  have hlt4 : p % 4 < 4 := Nat.mod_lt p (by decide)
  have hge2 : 2 ≤ p := hp.two_le
  by_cases hmod2 : p % 2 = 0
  · left
    exact (hp.even_iff.mp (Nat.even_iff.mpr hmod2)).symm ▸ rfl
  · right
    omega

/-- Every prime of the form `n² + 1` occurs either at `n = 1` (`1² + 1 = 2`) or at even `n`. -/
theorem landauQuadratic_prime_imp_eq_one_or_even {n : ℕ}
    (hp : Nat.Prime (landauQuadratic n)) :
    n = 1 ∨ n % 2 = 0 := by
  by_cases heven : n % 2 = 0
  · exact Or.inr heven
  · left
    have hodd : n % 2 = 1 := by omega
    have hdvd2 : 2 ∣ landauQuadratic n := by
      unfold landauQuadratic
      obtain ⟨k, hk⟩ : ∃ k, n = 2 * k + 1 := ⟨n / 2, by omega⟩
      refine ⟨2 * k ^ 2 + 2 * k + 1, ?_⟩
      rw [hk]
      ring
    rcases (Nat.dvd_prime hp).mp hdvd2 with h1 | h2
    · omega
    · unfold landauQuadratic at h2
      nlinarith

/-- For `m ≥ 2`, primality of `4m² + 1` forces `m % 5 ∈ {0, 2, 3}` (eliminating `2/5` of even
inputs because `5 ∣ 4m² + 1` whenever `m ≡ ±1 (mod 5)`). -/
theorem evenQuarterLandauQuadratic_prime_mod_five {m : ℕ}
    (hm : 2 ≤ m) (hp : Nat.Prime (evenQuarterLandauQuadratic m)) :
    m % 5 = 0 ∨ m % 5 = 2 ∨ m % 5 = 3 := by
  by_contra hbad
  have hcases : m % 5 = 1 ∨ m % 5 = 4 := by omega
  have hdvd5 : 5 ∣ evenQuarterLandauQuadratic m := by
    unfold evenQuarterLandauQuadratic
    rcases hcases with h1 | h4
    · obtain ⟨k, hk⟩ : ∃ k, m = 5 * k + 1 := ⟨m / 5, by omega⟩
      refine ⟨20 * k ^ 2 + 8 * k + 1, ?_⟩
      rw [hk]
      ring
    · obtain ⟨k, hk⟩ : ∃ k, m = 5 * k + 4 := ⟨m / 5, by omega⟩
      refine ⟨20 * k ^ 2 + 32 * k + 13, ?_⟩
      rw [hk]
      ring
  rcases (Nat.dvd_prime hp).mp hdvd5 with h1 | h5
  · omega
  · unfold evenQuarterLandauQuadratic at h5
    nlinarith

/-- **Strict Non-Weakening Even-Argument Reduction of Landau's Fourth Problem**:
Infinitely many primes have the form `n² + 1` if and only if infinitely many primes have the
form `4m² + 1`. -/
theorem infinite_landauPrimes_iff_infinite_evenQuarterPrimes :
    {n : ℕ | Nat.Prime (landauQuadratic n)}.Infinite ↔
      {m : ℕ | Nat.Prime (evenQuarterLandauQuadratic m)}.Infinite := by
  constructor
  · intro hinf
    have hsub :
        {n : ℕ | Nat.Prime (landauQuadratic n)} ⊆
          {1} ∪ ((fun m : ℕ => 2 * m) '' {m : ℕ | Nat.Prime (evenQuarterLandauQuadratic m)}) := by
      intro n hn
      rcases landauQuadratic_prime_imp_eq_one_or_even hn with rfl | heven
      · exact Or.inl rfl
      · right
        have hmul : 2 * (n / 2) = n := by omega
        refine ⟨n / 2, ?_, hmul⟩
        change Nat.Prime (evenQuarterLandauQuadratic (n / 2))
        rw [← landauQuadratic_two_mul, hmul]
        exact hn
    have hunion :
        ({1} ∪ ((fun m : ℕ => 2 * m) '' {m : ℕ | Nat.Prime (evenQuarterLandauQuadratic m)})).Infinite :=
      hinf.mono hsub
    have himg :
        ((fun m : ℕ => 2 * m) '' {m : ℕ | Nat.Prime (evenQuarterLandauQuadratic m)}).Infinite := by
      intro hfin
      exact hunion ((Set.finite_singleton 1).union hfin)
    exact himg.of_image _
  · intro hinf
    have hinj : Function.Injective (fun m : ℕ => 2 * m) := by
      intro a b hab
      dsimp only at hab
      omega
    refine (hinf.image hinj.injOn).mono ?_
    rintro _ ⟨m, hm, rfl⟩
    change Nat.Prime (landauQuadratic (2 * m))
    rw [landauQuadratic_two_mul]
    exact hm

/-- **Strict Non-Weakening Decimal (`3/10`-Density) Reduction of Landau's Fourth Problem**:
Infinitely many primes have the form `n² + 1` if and only if infinitely many primes have the form
`4m² + 1` with `m % 5 ∈ {0, 2, 3}` (i.e., `n = 2m ≡ 0, 4, 6 (mod 10)`). -/
theorem infinite_landauPrimes_iff_infinite_decimalFilteredPrimes :
    {n : ℕ | Nat.Prime (landauQuadratic n)}.Infinite ↔
      {m : ℕ | (m % 5 = 0 ∨ m % 5 = 2 ∨ m % 5 = 3) ∧
        Nat.Prime (evenQuarterLandauQuadratic m)}.Infinite := by
  rw [infinite_landauPrimes_iff_infinite_evenQuarterPrimes]
  constructor
  · intro hinf
    have hsub :
        {m : ℕ | Nat.Prime (evenQuarterLandauQuadratic m)} ⊆
          {0, 1} ∪ {m : ℕ | (m % 5 = 0 ∨ m % 5 = 2 ∨ m % 5 = 3) ∧
            Nat.Prime (evenQuarterLandauQuadratic m)} := by
      intro m hm
      by_cases hsmall : m < 2
      · left
        have : m = 0 ∨ m = 1 := by omega
        simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using this
      · right
        exact ⟨evenQuarterLandauQuadratic_prime_mod_five (by omega) hm, hm⟩
    have hunion := hinf.mono hsub
    intro hfin
    have h01 : ({0, 1} : Set ℕ).Finite := by simp
    exact hunion (h01.union hfin)
  · intro hinf
    exact hinf.mono (fun _ h => h.2)

/-- Norm of `n + i` in `ℤ[i]` equals `n² + 1`. -/
theorem norm_gaussianHorizontalLine (n : ℤ) :
    (gaussianHorizontalLine n).norm = n ^ 2 + 1 := by
  simp [gaussianHorizontalLine, Zsqrtd.norm]
  ring

/-- Every Gaussian integer of norm `1` is a unit in `ℤ[i]`. -/
theorem isUnit_gaussianInt_of_norm_eq_one {w : GaussianInt} (hw : w.norm = 1) :
    IsUnit w := by
  refine ⟨⟨w, star w, ?_, ?_⟩, rfl⟩
  · ext
    · simp [Zsqrtd.norm] at hw ⊢
      linarith
    · simp
      ring
  · ext
    · simp [Zsqrtd.norm] at hw ⊢
      linarith
    · simp
      ring

/-- In `ℤ[i]`, `n + i` divides a rational integer `m` if and only if `n² + 1` divides `m` in `ℤ`. -/
theorem gaussianHorizontalLine_dvd_intCast_iff (n m : ℤ) :
    gaussianHorizontalLine n ∣ (⟨m, 0⟩ : GaussianInt) ↔ (n ^ 2 + 1) ∣ m := by
  constructor
  · rintro ⟨⟨a, b⟩, hmul⟩
    have hre : m = n * a - b := by
      have := congr_arg Zsqrtd.re hmul
      simpa [gaussianHorizontalLine, sub_eq_add_neg] using this
    have him : 0 = n * b + a := by
      have := congr_arg Zsqrtd.im hmul
      simpa [gaussianHorizontalLine, mul_comm, add_comm] using this
    refine ⟨-b, ?_⟩
    have ha : a = -(n * b) := by linarith
    rw [ha] at hre
    linarith
  · rintro ⟨k, rfl⟩
    refine ⟨⟨n * k, -k⟩, ?_⟩
    ext
    · simp [gaussianHorizontalLine]
      ring
    · simp [gaussianHorizontalLine]

/-- **Gaussian Horizontal-Line Irreducibility Equivalence**:
For every integer `n ≥ 1`, `n² + 1` is a rational prime if and only if `n + i` is an irreducible
(equivalently prime) Gaussian integer along the horizontal line `Im(z) = 1` in `ℤ[i]`. -/
theorem natPrime_landauQuadratic_iff_irreducible_gaussianHorizontalLine {n : ℕ} (hn : 1 ≤ n) :
    Nat.Prime (landauQuadratic n) ↔ Irreducible (gaussianHorizontalLine (n : ℤ)) := by
  constructor
  · intro hp
    refine ⟨?_, ?_⟩
    · intro hu
      rcases hu with ⟨u, hu_eq⟩
      have hnorm : (u : GaussianInt).norm * ((↑u⁻¹ : GaussianInt)).norm = 1 := by
        rw [← Zsqrtd.norm_mul, Units.mul_inv]
        rfl
      have hnonneg : 0 ≤ (u : GaussianInt).norm := Zsqrtd.norm_nonneg (by decide) _
      have hinvnonneg : 0 ≤ ((↑u⁻¹ : GaussianInt)).norm := Zsqrtd.norm_nonneg (by decide) _
      have hu1 : (u : GaussianInt).norm = 1 := by
        rcases eq_or_lt_of_le hinvnonneg with hb0 | hbpos
        · rw [← hb0, mul_zero] at hnorm
          omega
        · have hb1 : 1 ≤ ((↑u⁻¹ : GaussianInt)).norm := hbpos
          nlinarith
      rw [hu_eq, norm_gaussianHorizontalLine] at hu1
      have hge : (2 : ℤ) ≤ (n : ℤ) ^ 2 + 1 := by nlinarith
      linarith
    · intro a b hab
      have hnorm : (n : ℤ) ^ 2 + 1 = a.norm * b.norm := by
        have := congr_arg Zsqrtd.norm hab
        rw [norm_gaussianHorizontalLine, Zsqrtd.norm_mul] at this
        exact this
      have ha_nn : 0 ≤ a.norm := Zsqrtd.norm_nonneg (by decide) a
      have hb_nn : 0 ≤ b.norm := Zsqrtd.norm_nonneg (by decide) b
      have hnat : landauQuadratic n = a.norm.natAbs * b.norm.natAbs := by
        unfold landauQuadratic
        zify
        rw [abs_of_nonneg ha_nn, abs_of_nonneg hb_nn]
        linarith
      have hdvd : a.norm.natAbs ∣ landauQuadratic n := ⟨b.norm.natAbs, hnat⟩
      rcases (Nat.dvd_prime hp).mp hdvd with ha1 | haself
      · left
        have han1 : a.norm = 1 := by
          have : (a.norm.natAbs : ℤ) = 1 := by exact_mod_cast ha1
          rw [Int.natAbs_of_nonneg ha_nn] at this
          exact this
        exact isUnit_gaussianInt_of_norm_eq_one han1
      · right
        have hbn1 : b.norm = 1 := by
          rw [haself] at hnat
          have hpos : 0 < landauQuadratic n := by unfold landauQuadratic; positivity
          have hb_abs : b.norm.natAbs = 1 := by nlinarith
          have : (b.norm.natAbs : ℤ) = 1 := by exact_mod_cast hb_abs
          rw [Int.natAbs_of_nonneg hb_nn] at this
          exact this
        exact isUnit_gaussianInt_of_norm_eq_one hbn1
  · intro hirr
    by_contra hnotp
    have hge2 : 2 ≤ landauQuadratic n := by
      unfold landauQuadratic
      nlinarith
    let p : ℕ := (landauQuadratic n).minFac
    have hp : Nat.Prime p := Nat.minFac_prime (by omega)
    have hp_dvd : p ∣ landauQuadratic n := Nat.minFac_dvd (landauQuadratic n)
    have hp_lt : p < landauQuadratic n := by
      by_contra hge
      have heq : p = landauQuadratic n := le_antisymm (Nat.le_of_dvd (by omega) hp_dvd) (by omega)
      exact hnotp (heq ▸ hp)
    rcases hp_dvd with ⟨q, hq_eq⟩
    have hq_pos : 0 < q := by
      by_contra hq0
      have : q = 0 := by omega
      rw [this, mul_zero] at hq_eq
      omega
    have hq_lt : q < landauQuadratic n := by
      have hp2 : 2 ≤ p := hp.two_le
      nlinarith
    let z : GaussianInt := gaussianHorizontalLine (n : ℤ)
    let zP : GaussianInt := ⟨(p : ℤ), 0⟩
    let zQ : GaussianInt := ⟨(q : ℤ), 0⟩
    let g : GaussianInt := EuclideanDomain.gcd z zP
    have hgz : g ∣ z := EuclideanDomain.gcd_dvd_left z zP
    have hgP : g ∣ zP := EuclideanDomain.gcd_dvd_right z zP
    rcases hgz with ⟨u, hu⟩
    rcases hirr.isUnit_or_isUnit hu with hg_unit | hu_unit
    · rcases hg_unit with ⟨ug, hug⟩
      have hbez : g = z * EuclideanDomain.gcdA z zP + zP * EuclideanDomain.gcdB z zP :=
        EuclideanDomain.gcd_eq_gcd_ab z zP
      have hprod_z : z * ⟨(n : ℤ), -1⟩ = zP * zQ := by
        have hq_int : ((n : ℤ) ^ 2 + 1) = (p : ℤ) * (q : ℤ) := by
          unfold landauQuadratic at hq_eq
          exact_mod_cast hq_eq
        ext
        · simp [z, gaussianHorizontalLine, zP, zQ]
          linarith
        · simp [z, gaussianHorizontalLine, zP, zQ]
      have hz_dvd_zQ : z ∣ zQ := by
        refine ⟨(↑ug⁻¹ : GaussianInt) *
          (EuclideanDomain.gcdA z zP * zQ + ⟨(n : ℤ), -1⟩ * EuclideanDomain.gcdB z zP), ?_⟩
        have h1 : (↑ug⁻¹ : GaussianInt) * g = 1 := by
          rw [← hug, Units.inv_mul]
        calc
          zQ = ((↑ug⁻¹ : GaussianInt) * g) * zQ := by rw [h1, one_mul]
          _ = (↑ug⁻¹ : GaussianInt) *
                ((z * EuclideanDomain.gcdA z zP + zP * EuclideanDomain.gcdB z zP) * zQ) := by
                rw [hbez, mul_assoc]
          _ = (↑ug⁻¹ : GaussianInt) *
                (z * (EuclideanDomain.gcdA z zP * zQ) +
                  (zP * zQ) * EuclideanDomain.gcdB z zP) := by ring
          _ = (↑ug⁻¹ : GaussianInt) *
                (z * (EuclideanDomain.gcdA z zP * zQ) +
                  (z * ⟨(n : ℤ), -1⟩) * EuclideanDomain.gcdB z zP) := by rw [← hprod_z]
          _ = z * ((↑ug⁻¹ : GaussianInt) *
                (EuclideanDomain.gcdA z zP * zQ + ⟨(n : ℤ), -1⟩ * EuclideanDomain.gcdB z zP)) := by
                ring
      have hq_int_dvd : ((n : ℤ) ^ 2 + 1) ∣ (q : ℤ) :=
        (gaussianHorizontalLine_dvd_intCast_iff (n : ℤ) (q : ℤ)).mp hz_dvd_zQ
      have hq_nat_dvd : landauQuadratic n ∣ q := by
        unfold landauQuadratic
        exact_mod_cast hq_int_dvd
      have := Nat.le_of_dvd hq_pos hq_nat_dvd
      omega
    · rcases hu_unit with ⟨uu, huu⟩
      have hz_dvd_g : z ∣ g := by
        refine ⟨(↑uu⁻¹ : GaussianInt), ?_⟩
        calc
          g = g * ((uu : GaussianInt) * (↑uu⁻¹ : GaussianInt)) := by
            rw [Units.mul_inv, mul_one]
          _ = (g * u) * (↑uu⁻¹ : GaussianInt) := by rw [huu]; ring
          _ = z * (↑uu⁻¹ : GaussianInt) := by rw [← hu]
      have hz_dvd_zP : z ∣ zP := dvd_trans hz_dvd_g hgP
      have hp_int_dvd : ((n : ℤ) ^ 2 + 1) ∣ (p : ℤ) :=
        (gaussianHorizontalLine_dvd_intCast_iff (n : ℤ) (p : ℤ)).mp hz_dvd_zP
      have hp_nat_dvd : landauQuadratic n ∣ p := by
        unfold landauQuadratic
        exact_mod_cast hp_int_dvd
      have := Nat.le_of_dvd hp.pos hp_nat_dvd
      omega

/-! ## Chinese Remainder multiplicativity and `χ₄` prime law of `ρ_h(m)` -/

/-- **Chinese Remainder Multiplicativity of `ρ_h(m)`**:
For coprime moduli `m, k ≥ 1`, `ρ_h(m * k) = ρ_h(m) * ρ_h(k)`. -/
theorem quadRootCount_mul_of_coprime (h m k : ℕ) [NeZero m] [NeZero k]
    (hcop : Nat.Coprime m k) :
    haveI : NeZero (m * k) := NeZero.mul
    quadRootCount h (m * k) = quadRootCount h m * quadRootCount h k := by
  have : NeZero (m * k) := NeZero.mul
  unfold quadRootCount
  rw [← Finset.card_product]
  let e : ZMod (m * k) ≃+* ZMod m × ZMod k := ZMod.chineseRemainder hcop
  refine Finset.card_bij (fun x _ => e x) ?_ ?_ ?_
  · intro x hx
    simp only [quadRootSet, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    simp only [quadRootSet, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and]
    have hex : e (x ^ 2 + (h : ZMod (m * k))) = 0 := by rw [hx, map_zero]
    rw [map_add, map_pow, map_natCast] at hex
    exact ⟨congr_arg Prod.fst hex, congr_arg Prod.snd hex⟩
  · intro x _ y _ hxy
    exact e.injective hxy
  · rintro ⟨a, b⟩ hab
    simp only [quadRootSet, Finset.mem_product, Finset.mem_filter, Finset.mem_univ,
      true_and] at hab
    refine ⟨e.symm (a, b), ?_, e.apply_symm_apply (a, b)⟩
    simp only [quadRootSet, Finset.mem_filter, Finset.mem_univ, true_and]
    apply e.injective
    rw [map_zero, map_add, map_pow, map_natCast, e.apply_symm_apply]
    ext
    · exact hab.1
    · exact hab.2

/-- `ρ₁(1) = 1`. -/
theorem quadRootCount_one_one : quadRootCount 1 1 = 1 := by
  decide

/-- `ρ₁(2) = 1` (`1² + 1 ≡ 0 (mod 2)`). -/
theorem quadRootCount_one_two : quadRootCount 1 2 = 1 := by
  decide

/-- `ρ₁(m) = 0` whenever `4 ∣ m` (hence `ρ₁(2^k) = 0` for all `k ≥ 2`). -/
theorem quadRootCount_one_eq_zero_of_four_dvd {m : ℕ} [NeZero m] (hm : 4 ∣ m) :
    quadRootCount 1 m = 0 := by
  unfold quadRootCount quadRootSet
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro ν _ hroot
  let φ : ZMod m →+* ZMod 4 := ZMod.castHom hm (ZMod 4)
  have h4 : (φ ν) ^ 2 + 1 = 0 := by
    have := congr_arg φ hroot
    simpa [map_add, map_pow] using this
  revert h4
  generalize φ ν = w
  fin_cases w <;> decide

/-- For every odd prime `p`, `(ρ₁(p) : ℤ) = 1 + χ₄(p)` (`2` when `p ≡ 1 (mod 4)`, `0` when
`p ≡ 3 (mod 4)`). -/
theorem quadRootCount_one_odd_prime {p : ℕ} (hp : Nat.Prime p) (hodd : p ≠ 2) :
    haveI : NeZero p := ⟨hp.ne_zero⟩
    (quadRootCount 1 p : ℤ) = 1 + chiFourInt p := by
  have : Fact (Nat.Prime p) := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  have hp_mod2 : p % 2 = 1 := by
    by_contra h0
    have hev : p % 2 = 0 := by omega
    exact hodd ((hp.even_iff.mp (Nat.even_iff.mpr hev)).symm ▸ rfl)
  by_cases hmod4 : p % 4 = 1
  · have hchi : chiFourInt p = 1 := by simp [chiFourInt, hp_mod2, hmod4]
    rw [hchi]
    have hsq : IsSquare (-1 : ZMod p) :=
      (ZMod.exists_sq_eq_neg_one_iff (p := p)).mpr (by omega)
    rcases hsq with ⟨r, hr⟩
    have hr_sq : r ^ 2 + 1 = 0 := by
      have : r ^ 2 = -1 := by simpa [sq] using hr.symm
      linear_combination this
    have hr_ne_neg : r ≠ -r := by
      intro heq
      have htwo_r : (2 : ZMod p) * r = 0 := by linear_combination heq
      have htwo_ne : (2 : ZMod p) ≠ 0 := by
        intro h20
        have hdvd2 : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h20)
        have hple2 : p ≤ 2 := Nat.le_of_dvd (by decide) hdvd2
        have hpge2 : 2 ≤ p := hp.two_le
        omega
      have hr0 : r = 0 := (mul_eq_zero.mp htwo_r).resolve_left htwo_ne
      rw [hr0] at hr_sq
      norm_num at hr_sq
    have hset : quadRootSet 1 p = ({r, -r} : Finset (ZMod p)) := by
      ext ν
      simp only [quadRootSet, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hν
        have hdiff : (ν - r) * (ν + r) = 0 := by
          linear_combination hν - hr_sq
        rcases mul_eq_zero.mp hdiff with h1 | h2
        · left; linear_combination h1
        · right; linear_combination h2
      · rintro (rfl | rfl)
        · simpa using hr_sq
        · simpa [neg_sq] using hr_sq
    have hcard : quadRootCount 1 p = 2 := by
      unfold quadRootCount
      rw [hset, Finset.card_pair hr_ne_neg]
    rw [hcard]
    norm_num
  · have hchi : chiFourInt p = -1 := by simp [chiFourInt, hp_mod2, hmod4]
    rw [hchi]
    have hnotsq : ¬ IsSquare (-1 : ZMod p) :=
      (ZMod.exists_sq_eq_neg_one_iff (p := p)).not.mpr (by omega)
    have hempty : quadRootSet 1 p = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro ν hν
      simp only [quadRootSet, Finset.mem_filter, Finset.mem_univ, true_and] at hν
      apply hnotsq
      refine ⟨ν, ?_⟩
      have : ν ^ 2 = -1 := by linear_combination hν
      simpa [sq] using this.symm
    have hcard : quadRootCount 1 p = 0 := by
      unfold quadRootCount
      rw [hempty, Finset.card_empty]
    rw [hcard]
    norm_num

/-! ## Gauss correspondence and Merikoski–Deshouillers–Iwaniec modular reciprocity -/

/-- Canonical integer root `ν = -(r * sBar + s * rBar)` of `ν² + 1 ≡ 0 (mod r² + s²)` attached
to a Bezout witness `r * rBar - s * sBar = 1`. -/
def gaussReciprocityRoot (r s rBar sBar : ℤ) : ℤ :=
  -(r * sBar + s * rBar)

/-- **Gauss–Merikoski Modular Reciprocity Theorem** (Merikoski Lemma 17, `arXiv:1908.08816v3`;
Deshouillers–Iwaniec 1982, Lemma 2):
For any Bezout pair `r * rBar - s * sBar = 1` (so `r * rBar ≡ 1 (mod s)` and `gcd(r, s) = 1`),
`ν := gaussReciprocityRoot r s rBar sBar` satisfies:
1. `ν² + 1 = (r² + s²)(rBar² + sBar²)` (so `r² + s² ∣ ν² + 1`),
2. `r * rBar ≡ 1 [ZMOD s]`,
3. Exact rational reciprocity `ν / (r² + s²) = r / (s(r² + s²)) - rBar / s` whenever `s ≠ 0` and
   `r² + s² ≠ 0`, and
4. For every integer representative `ν'` with `ν' ≡ ν [ZMOD (r² + s²)]`, the phase discrepancy
   `ν' / (r² + s²) - (r / (s(r² + s²)) - rBar / s)` is an integer (`≡ 0 (mod 1)`). -/
theorem gaussReciprocityRoot_sq_add_one_and_exact_fraction
    {r s rBar sBar : ℤ} (hbez : r * rBar - s * sBar = 1) :
    (gaussReciprocityRoot r s rBar sBar) ^ 2 + 1 =
        (r ^ 2 + s ^ 2) * (rBar ^ 2 + sBar ^ 2) ∧
      r * rBar ≡ 1 [ZMOD s] ∧
      (s ≠ 0 → r ^ 2 + s ^ 2 ≠ 0 →
        (gaussReciprocityRoot r s rBar sBar : ℚ) / ((r ^ 2 + s ^ 2 : ℤ) : ℚ) =
          (r : ℚ) / ((s * (r ^ 2 + s ^ 2) : ℤ) : ℚ) - (rBar : ℚ) / (s : ℚ)) ∧
      (∀ ν' : ℤ, ν' ≡ gaussReciprocityRoot r s rBar sBar [ZMOD (r ^ 2 + s ^ 2)] →
        s ≠ 0 → r ^ 2 + s ^ 2 ≠ 0 →
          ∃ k : ℤ,
            (ν' : ℚ) / ((r ^ 2 + s ^ 2 : ℤ) : ℚ) -
              ((r : ℚ) / ((s * (r ^ 2 + s ^ 2) : ℤ) : ℚ) - (rBar : ℚ) / (s : ℚ)) = (k : ℚ)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold gaussReciprocityRoot
    have h1 : (1 : ℤ) = (r * rBar - s * sBar) ^ 2 := by rw [hbez]; ring
    linear_combination h1
  · rw [Int.modEq_iff_dvd]
    refine ⟨-sBar, ?_⟩
    linarith
  · intro hs hnorm
    unfold gaussReciprocityRoot
    have hs_q : (s : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hs
    have hn_q : ((r ^ 2 + s ^ 2 : ℤ) : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hnorm
    have hbez_q : (r : ℚ) * (rBar : ℚ) - (s : ℚ) * (sBar : ℚ) = 1 := by
      exact_mod_cast hbez
    push_cast
    field_simp [hs_q, hn_q]
    linear_combination (r : ℚ) * hbez_q
  · intro ν' hcong hs hnorm
    rw [Int.modEq_comm, Int.modEq_iff_dvd] at hcong
    rcases hcong with ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have hexact :
        (gaussReciprocityRoot r s rBar sBar : ℚ) / ((r ^ 2 + s ^ 2 : ℤ) : ℚ) =
          (r : ℚ) / ((s * (r ^ 2 + s ^ 2) : ℤ) : ℚ) - (rBar : ℚ) / (s : ℚ) := by
      unfold gaussReciprocityRoot
      have hs_q : (s : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hs
      have hn_q : ((r ^ 2 + s ^ 2 : ℤ) : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hnorm
      have hbez_q : (r : ℚ) * (rBar : ℚ) - (s : ℚ) * (sBar : ℚ) = 1 := by
        exact_mod_cast hbez
      push_cast
      field_simp [hs_q, hn_q]
      linear_combination (r : ℚ) * hbez_q
    rw [← hexact]
    have hn_q : ((r ^ 2 + s ^ 2 : ℤ) : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hnorm
    have hν' : (ν' : ℚ) = (gaussReciprocityRoot r s rBar sBar : ℚ) +
        ((r ^ 2 + s ^ 2 : ℤ) : ℚ) * (k : ℚ) := by
      have : ν' = gaussReciprocityRoot r s rBar sBar + (r ^ 2 + s ^ 2) * k := by linarith
      exact_mod_cast this
    rw [hν']
    field_simp [hn_q]
    ring

/-- **Converse Composite-Modulus Gauss Correspondence via Euclidean GCD in `ℤ[i]`**:
For **every** positive integer `m ≥ 1` and every integer `ν` satisfying `m ∣ ν² + 1`, taking
`g = gcd(⟨m, 0⟩, ⟨ν, 1⟩)` in `GaussianInt` produces coprime integers `r, s ∈ ℤ` such that
`r² + s² = m`, `m ∣ (r * ν + s)`, and `m ∣ (s * ν - r)`. -/
theorem exists_coprime_sq_add_sq_of_dvd_sq_add_one
    {m : ℕ} (hm : 1 ≤ m) {ν : ℤ} (hdvd : (m : ℤ) ∣ ν ^ 2 + 1) :
    ∃ r s : ℤ,
      IsCoprime r s ∧
      r ^ 2 + s ^ 2 = (m : ℤ) ∧
      (m : ℤ) ∣ (r * ν + s) ∧
      (m : ℤ) ∣ (s * ν - r) := by
  let zM : GaussianInt := ⟨(m : ℤ), 0⟩
  let zNu : GaussianInt := ⟨ν, 1⟩
  let g : GaussianInt := EuclideanDomain.gcd zM zNu
  have hgM : g ∣ zM := EuclideanDomain.gcd_dvd_left zM zNu
  have hgNu : g ∣ zNu := EuclideanDomain.gcd_dvd_right zM zNu
  rcases hgM with ⟨w, hw⟩
  rcases hgNu with ⟨u, hu⟩
  have him_one : g.re * u.im + g.im * u.re = 1 := by
    have := congr_arg Zsqrtd.im hu
    simpa [zNu, mul_comm, add_comm] using this.symm
  have hcop : IsCoprime g.re g.im := ⟨u.im, u.re, by linarith⟩
  have hmul_star : zM * star g = ⟨g.norm, 0⟩ * w := by
    have hgg : g * star g = ⟨g.norm, 0⟩ := by
      ext
      · simp [Zsqrtd.norm]
      · simp; ring
    calc
      zM * star g = (g * w) * star g := by rw [hw]
      _ = (g * star g) * w := by ring
      _ = ⟨g.norm, 0⟩ * w := by rw [hgg]
  have hm_re : (m : ℤ) * g.re = g.norm * w.re := by
    have := congr_arg Zsqrtd.re hmul_star
    simpa [zM] using this
  have hm_im : -(m : ℤ) * g.im = g.norm * w.im := by
    have := congr_arg Zsqrtd.im hmul_star
    simpa [zM] using this
  have hgnorm_dvd_m : g.norm ∣ (m : ℤ) := by
    refine ⟨w.re * u.im - w.im * u.re, ?_⟩
    calc
      (m : ℤ) = (m : ℤ) * (g.re * u.im + g.im * u.re) := by rw [him_one, mul_one]
      _ = ((m : ℤ) * g.re) * u.im - (-(m : ℤ) * g.im) * u.re := by ring
      _ = (g.norm * w.re) * u.im - (g.norm * w.im) * u.re := by rw [hm_re, hm_im]
      _ = g.norm * (w.re * u.im - w.im * u.re) := by ring
  rcases hdvd with ⟨k, hk⟩
  let a : GaussianInt := EuclideanDomain.gcdA zM zNu
  let b : GaussianInt := EuclideanDomain.gcdB zM zNu
  have hbez : g = zM * a + zNu * b := EuclideanDomain.gcd_eq_gcd_ab zM zNu
  have hprod_nu : zNu * ⟨ν, -1⟩ = zM * ⟨k, 0⟩ := by
    ext
    · simp [zNu, zM]
      linarith
    · simp [zNu, zM]
  let c : GaussianInt := a * ⟨ν, -1⟩ + ⟨k, 0⟩ * b
  have hgnu_conj : g * ⟨ν, -1⟩ = zM * c := by
    calc
      g * ⟨ν, -1⟩ = (zM * a + zNu * b) * ⟨ν, -1⟩ := by rw [hbez]
      _ = zM * (a * ⟨ν, -1⟩) + (zNu * ⟨ν, -1⟩) * b := by ring
      _ = zM * (a * ⟨ν, -1⟩) + (zM * ⟨k, 0⟩) * b := by rw [hprod_nu]
      _ = zM * c := by ring
  have hg_star_g : g * star g = zM * (g * star a + c * star b) := by
    have hstar : star g = zM * star a + ⟨ν, -1⟩ * star b := by
      have := congr_arg star hbez
      have hstarM : star zM = zM := by ext <;> simp [zM]
      have hstarNu : star zNu = (⟨ν, -1⟩ : GaussianInt) := by ext <;> simp [zNu]
      simpa [map_add, map_mul, hstarM, hstarNu] using this
    calc
      g * star g = g * (zM * star a + ⟨ν, -1⟩ * star b) := by rw [hstar]
      _ = zM * (g * star a) + (g * ⟨ν, -1⟩) * star b := by ring
      _ = zM * (g * star a) + (zM * c) * star b := by rw [hgnu_conj]
      _ = zM * (g * star a + c * star b) := by ring
  have hm_dvd_gnorm : (m : ℤ) ∣ g.norm := by
    refine ⟨(g * star a + c * star b).re, ?_⟩
    have := congr_arg Zsqrtd.re hg_star_g
    have hlhs : (g * star g).re = g.norm := by simp [Zsqrtd.norm]
    rw [hlhs] at this
    simpa [zM] using this
  have hgnorm_nn : 0 ≤ g.norm := Zsqrtd.norm_nonneg (by decide) g
  have hm_pos : (0 : ℤ) < (m : ℤ) := by omega
  have hgnorm_eq : g.norm = (m : ℤ) :=
    Int.dvd_antisymm hgnorm_nn hm_pos.le hgnorm_dvd_m hm_dvd_gnorm
  refine ⟨g.re, g.im, hcop, ?_, ?_, ?_⟩
  · have hnorm_def : g.norm = g.re ^ 2 + g.im ^ 2 := by
      simp [Zsqrtd.norm]
      ring
    linarith
  · refine ⟨c.re, ?_⟩
    have := congr_arg Zsqrtd.re hgnu_conj
    simpa [zM] using this
  · refine ⟨c.im, ?_⟩
    have := congr_arg Zsqrtd.im hgnu_conj
    have hlhs : (g * ⟨ν, -1⟩).im = g.im * ν - g.re := by
      simp
      ring
    rw [hlhs] at this
    simpa [zM] using this

end TruthMines.LandauFourthProblem
