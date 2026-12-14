/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import TruthMines.GoldbachConjecture.MinorArcDispersionAndSieve
public import TruthMines.GoldbachConjecture.SingularSeriesRamanujan

/-!
# Concrete Major-Arc Approximation Connecting the $5/4$ Singular Series to Odd-Weight Exponential Sums

Bridges the gap between the abstract major-arc parameter `𝓜 ⊆ range M` in
`MinorArcDispersionAndSieve.lean` and the uniform singular-series lower bound
`5 / 4 ≤ truncatedSingularSeries Q₀ (2 * m)` in `SingularSeriesRamanujan.lean`:

1. **Concrete Disjoint Major-Arc Set (`concreteMajorArcs M Q₀ H`)**:
   Whenever `Q₀ ≠ 0`, `Q₀ ∣ M`, and `Q₀ * (2 * H + 1) ≤ M`, the shifted Farey frequencies
   `((a * (M / q) : ℤ) + h) mod M` over squarefree `q ∣ Q₀`, reduced residues `0 ≤ a < q`
   (`gcd(q, a) = 1`), and Archimedean shifts `|h| ≤ H` embed **injectively** into `range M`
   (`majorArcFreq_injOn`, `concreteMajorArcs_subset_range`).
2. **Exact Factorization of the Hardy–Littlewood Major-Arc Model
   (`majorArcModelMainTerm_eq_singularSeries_mul_archimedean`)**:
   Replacing `S_{M, X, Λ_odd}(a (M / q) + h)` by its local Hardy–Littlewood model
   `(c_q(1) / φ(q)) · U_{M, X}(h)` (`U_{M, X}(h) = ∑_{n=1}^{X-1} e_M(h n)`), the sum over
   `concreteMajorArcs M Q₀ H` factors **identically** as
   $$\operatorname{truncatedSingularSeries} Q_0 N \cdot \operatorname{archimedeanKernelIntegral} M X H N.$$
3. **Explicit Archimedean Kernel Lower Bound (`archimedeanKernelIntegral_ge`)**:
   Using Jordan's inequality (`Real.mul_le_sin`) to prove `‖U_{M, X}(k)‖ ≤ M / (2 |k|)` for
   `1 ≤ |k| ≤ M / 2` and telescoping `∑_{u = H + 1}^{M / 2} 1 / u^2 ≤ 1 / H`, proves
   `archimedeanKernelIntegral M X H N ≥ (N - 1) - M / (2 H)` for all `N ∈ [1, X]`.
4. **Quantitative `oddVonMangoldt` Major-Arc Lower Bound & `hmaj` Discharge Regime
   (`oddNonCoprimeSum_le_card_primeFactors_mul_log`,
   `abs_arcMainTerm_sub_singularSeries_mul_archimedean_le`,
   `arcMainTerm_concreteMajorArcs_two_mul_ge`,
   `hmaj_dyadic_of_majorArcPointError`)**:
   Bounds non-coprime prime-power ramification unconditionally by `ω(q) log(X - 1)`, bounds the
   deviation between the true `oddVonMangoldt` major-arc main term and
   `𝔖_{Q₀}(N) · ℐ_{\text{arch}}(M, X, H, N)` in terms of the pointwise Siegel–Walfisz exponential-sum
   discrepancy `ε`, and combines with `5 / 4 ≤ 𝔖_{Q₀}(2m)` to make the exact dyadic `hmaj`
   threshold completely explicit.
-/

@[expose] public noncomputable section

namespace TruthMines.GoldbachConjecture

open Finset
open scoped BigOperators ArithmeticFunction.vonMangoldt

/-! ## 1. Periodic Wrapping on `ℤ / Mℤ` and Squarefree Ramanujan Signs -/

/-- Canonical representative in `0 .. M - 1` of an integer frequency `z : ℤ`. -/
def modNat (M : ℕ) (z : ℤ) : ℕ :=
  (z % (M : ℤ)).toNat

theorem modNat_mem_range {M : ℕ} (hM : 0 < M) (z : ℤ) :
    modNat M z ∈ range M := by
  unfold modNat
  have hM_Z : (0 : ℤ) < (M : ℤ) := by exact_mod_cast hM
  have hnn : 0 ≤ z % (M : ℤ) := Int.emod_nonneg z hM_Z.ne'
  have hlt : z % (M : ℤ) < (M : ℤ) := Int.emod_lt_of_pos z hM_Z
  rw [mem_range]
  omega

theorem cast_modNat {M : ℕ} (hM : 0 < M) (z : ℤ) :
    ((modNat M z : ℕ) : ℤ) = z % (M : ℤ) := by
  unfold modNat
  have hM_Z : (0 : ℤ) < (M : ℤ) := by exact_mod_cast hM
  exact Int.toNat_of_nonneg (Int.emod_nonneg z hM_Z.ne')

theorem norm_eChar (M : ℕ) (k : ℤ) : ‖eChar M k‖ = 1 := by
  unfold eChar
  exact Complex.norm_exp_ofReal_mul_I _

theorem eChar_add_int_mul (M : ℕ) (hM : 0 < M) (k m : ℤ) :
    eChar M (k + m * (M : ℤ)) = eChar M k := by
  rw [eChar_add]
  have hper : eChar M (m * (M : ℤ)) = 1 := by
    unfold eChar
    rw [Complex.exp_eq_one_iff]
    refine ⟨m, ?_⟩
    have hMR : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
    have hr : 2 * Real.pi * ((m * (M : ℤ) : ℤ) : ℝ) / (M : ℝ) = (m : ℝ) * (2 * Real.pi) := by
      push_cast; field_simp [hMR]
    have hc : ((2 * Real.pi * ((m * (M : ℤ) : ℤ) : ℝ) / (M : ℝ) : ℝ) : ℂ) =
        (m : ℂ) * (2 * (Real.pi : ℂ)) := by
      rw [hr]; push_cast; ring
    rw [hc]; ring
  rw [hper, mul_one]

theorem eChar_modNat_mul {M : ℕ} (hM : 0 < M) (z n : ℤ) :
    eChar M ((modNat M z : ℤ) * n) = eChar M (z * n) := by
  rw [cast_modNat hM z]
  have hdiv2 : z * n = (z % (M : ℤ)) * n + ((z / (M : ℤ)) * n) * (M : ℤ) := by
    have h1 := Int.emod_add_mul_ediv z (M : ℤ)
    calc
      z * n = (z % (M : ℤ) + (M : ℤ) * (z / (M : ℤ))) * n := by rw [h1]
      _ = (z % (M : ℤ)) * n + ((z / (M : ℤ)) * n) * (M : ℤ) := by ring
  rw [hdiv2, eChar_add_int_mul M hM]

theorem eChar_neg_modNat_mul {M : ℕ} (hM : 0 < M) (z n : ℤ) :
    eChar M (-((modNat M z : ℤ) * n)) = eChar M (-(z * n)) := by
  have h1 : -((modNat M z : ℤ) * n) = (modNat M z : ℤ) * (-n) := by ring
  have h2 : -(z * n) = z * (-n) := by ring
  rw [h1, h2, eChar_modNat_mul hM z (-n)]

/-- For every squarefree `q`, `c_q(1)^2 = 1` (`c_q(1) = μ(q) ∈ {-1, +1}`). -/
theorem ramanujanSum_one_sq_of_squarefree {q : ℕ} (hsq : Squarefree q) :
    (ramanujanSum q 1) ^ 2 = 1 := by
  -- Express `q` as the product of its prime factors since `q` is nonzero and squarefree.
  have hprod : ∏ p ∈ q.primeFactors, p = q := Nat.prod_primeFactors_of_squarefree hsq
  rw [← hprod]
  have hpr : ∀ p ∈ q.primeFactors, Nat.Prime p :=
    fun p hp => Nat.prime_of_mem_primeFactors hp
  revert hpr
  generalize q.primeFactors = S
  intro hpr
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp [ramanujanSum_one]
  | @insert p T hpT ih =>
    have hp : Nat.Prime p := hpr p (mem_insert_self p T)
    have hT : ∀ r ∈ T, Nat.Prime r := fun r hr => hpr r (mem_insert_of_mem hr)
    have hcop : Nat.Coprime p (∏ r ∈ T, r) :=
      Nat.Coprime.prod_right fun r hr =>
        (Nat.coprime_primes hp (hT r hr)).mpr fun heq => hpT (heq ▸ hr)
    rw [prod_insert hpT, ramanujanSum_mul_of_coprime hcop, mul_pow, ih hT, mul_one,
      ramanujanSum_prime hp 1]
    have hndvd : ¬ (p ∣ 1) := hp.not_dvd_one
    simp [hndvd]

/-- Complex reduced-residue character sum at `a * (M / q)` equals `(ramanujanSum q N : ℂ)` whenever
`q ∣ M` and `0 < q`, `0 < M`. -/
theorem sum_coprime_eChar_neg_eq_ramanujanSum {M q : ℕ} (hM : 0 < M) (hq : 0 < q)
    (hdvd : q ∣ M) (N : ℕ) :
    ∑ a ∈ (range q).filter q.Coprime,
      eChar M (-(((a * (M / q) : ℕ) : ℤ) * (N : ℤ))) =
    (ramanujanSum q N : ℂ) := by
  have hMR : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have hqR : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  have hMq : q * (M / q) = M := Nat.mul_div_cancel' hdvd
  have hpt : ∀ a : ℕ,
      eChar M (-(((a * (M / q) : ℕ) : ℤ) * (N : ℤ))) =
        (Real.cos (2 * Real.pi * (a : ℝ) * (N : ℝ) / (q : ℝ)) : ℂ) -
          (Real.sin (2 * Real.pi * (a : ℝ) * (N : ℝ) / (q : ℝ)) : ℂ) * Complex.I := by
    intro a
    unfold eChar
    have hang : 2 * Real.pi * ((-(((a * (M / q) : ℕ) : ℤ) * (N : ℤ)) : ℤ) : ℝ) / (M : ℝ) =
        -(2 * Real.pi * (a : ℝ) * (N : ℝ) / (q : ℝ)) := by
      set k : ℕ := M / q
      have hqk : q * k = M := Nat.mul_div_cancel' hdvd
      have hqkR : (M : ℝ) = (q : ℝ) * (k : ℝ) := by exact_mod_cast hqk.symm
      have hkR : (k : ℝ) ≠ 0 := fun h0 => hMR (by rw [hqkR, h0, mul_zero])
      change 2 * Real.pi * ((-(((a * k : ℕ) : ℤ) * (N : ℤ)) : ℤ) : ℝ) / (M : ℝ) = _
      push_cast
      rw [hqkR]
      field_simp [hqR, hkR]
    have hcast : ((2 * Real.pi * ((-(((a * (M / q) : ℕ) : ℤ) * (N : ℤ)) : ℤ) : ℝ) / (M : ℝ) : ℝ) : ℂ) =
        ((-(2 * Real.pi * (a : ℝ) * (N : ℝ) / (q : ℝ)) : ℝ) : ℂ) := by
      rw [hang]
    rw [hcast, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
    push_cast; ring
  simp_rw [hpt, sum_sub_distrib, ← sum_mul, ← Complex.ofReal_sum]
  rw [sum_coprime_sin_eq_zero q N]
  unfold ramanujanSum
  simp

/-! ## 2. Concrete Disjoint Major-Arc Set `concreteMajorArcs M Q₀ H` -/

/-- Parameter triples `(q, a, h)` indexing the concrete major arcs of level `Q₀` and half-width `H`:
`q ∣ Q₀` squarefree, `0 ≤ a < q` with `gcd(q, a) = 1`, and `-H ≤ h ≤ H`. -/
def majorArcTriples (Q₀ H : ℕ) : Finset (ℕ × ℕ × ℤ) :=
  (Q₀.divisors.filter Squarefree).biUnion fun q =>
    ((range q).filter q.Coprime).biUnion fun a =>
      (Icc (-(H : ℤ)) (H : ℤ)).image fun h => (q, a, h)

theorem mem_majorArcTriples {Q₀ H : ℕ} {t : ℕ × ℕ × ℤ} :
    t ∈ majorArcTriples Q₀ H ↔
      t.1 ∈ Q₀.divisors.filter Squarefree ∧
        t.2.1 ∈ (range t.1).filter t.1.Coprime ∧
        t.2.2 ∈ Icc (-(H : ℤ)) (H : ℤ) := by
  rcases t with ⟨q, a, h⟩
  unfold majorArcTriples
  simp only [mem_biUnion, mem_image, Prod.mk.injEq]
  constructor
  · rintro ⟨q', hq', a', ha', h', hh', rfl, rfl, rfl⟩
    exact ⟨hq', ha', hh'⟩
  · rintro ⟨hq, ha, hh⟩
    exact ⟨q, hq, a, ha, h, hh, rfl, rfl, rfl⟩

/-- Frequency in `range M` attached to a major-arc triple `(q, a, h)`:
`((a * (M / q) : ℤ) + h) mod M`. -/
def majorArcFreq (M : ℕ) (t : ℕ × ℕ × ℤ) : ℕ :=
  modNat M (((t.2.1 * (M / t.1) : ℕ) : ℤ) + t.2.2)

/-- Concrete major-arc `Finset ℕ` subset of `range M` generated by squarefree divisors `q ∣ Q₀`
and Archimedean half-width `H`. -/
def concreteMajorArcs (M Q₀ H : ℕ) : Finset ℕ :=
  (majorArcTriples Q₀ H).image (majorArcFreq M)

theorem concreteMajorArcs_subset_range {M Q₀ H : ℕ} (hM : 0 < M) :
    concreteMajorArcs M Q₀ H ⊆ range M := by
  intro r hr
  rcases mem_image.mp hr with ⟨t, _, rfl⟩
  exact modNat_mem_range hM _

/-- **Disjointness / Injectivity of Concrete Major Arcs**: when `Q₀ ≠ 0`, `Q₀ ∣ M`, and
`Q₀ * (2 * H + 1) ≤ M`, every reduced center `a * (M / q)` (`q ∣ Q₀`) is a distinct integer multiple
of `d = M / Q₀ ≥ 2 * H + 1`, so `majorArcFreq M` is injective on `majorArcTriples Q₀ H`. -/
theorem majorArcFreq_injOn {M Q₀ H : ℕ} (hQ : Q₀ ≠ 0) (hdvdM : Q₀ ∣ M)
    (hsep : Q₀ * (2 * H + 1) ≤ M) :
    Set.InjOn (majorArcFreq M) (majorArcTriples Q₀ H : Set (ℕ × ℕ × ℤ)) := by
  have hQ_pos : 0 < Q₀ := Nat.pos_of_ne_zero hQ
  have hM_pos : 0 < M := lt_of_lt_of_le (Nat.mul_pos hQ_pos (by omega)) hsep
  set d : ℕ := M / Q₀
  have hQd : Q₀ * d = M := Nat.mul_div_cancel' hdvdM
  have hd_ge : 2 * H + 1 ≤ d := by
    have h1 : Q₀ * (2 * H + 1) ≤ Q₀ * d := by rwa [hQd]
    exact Nat.le_of_mul_le_mul_left h1 hQ_pos
  intro ⟨q₁, a₁, h₁⟩ ht₁ ⟨q₂, a₂, h₂⟩ ht₂ heq
  rcases mem_majorArcTriples.mp ht₁ with ⟨hq₁_div, ha₁_mem, hh₁_mem⟩
  rcases mem_majorArcTriples.mp ht₂ with ⟨hq₂_div, ha₂_mem, hh₂_mem⟩
  dsimp only at hq₁_div ha₁_mem hh₁_mem hq₂_div ha₂_mem hh₂_mem
  have hq₁_Q : q₁ ∣ Q₀ := (Nat.mem_divisors.mp (mem_filter.mp hq₁_div).1).1
  have hq₂_Q : q₂ ∣ Q₀ := (Nat.mem_divisors.mp (mem_filter.mp hq₂_div).1).1
  have hq₁_pos : 0 < q₁ := Nat.pos_of_dvd_of_pos hq₁_Q hQ_pos
  have hq₂_pos : 0 < q₂ := Nat.pos_of_dvd_of_pos hq₂_Q hQ_pos
  rcases mem_filter.mp ha₁_mem with ⟨ha₁_lt, hcop₁⟩
  rcases mem_filter.mp ha₂_mem with ⟨ha₂_lt, hcop₂⟩
  rw [mem_range] at ha₁_lt ha₂_lt
  rcases mem_Icc.mp hh₁_mem with ⟨hh₁_lo, hh₁_hi⟩
  rcases mem_Icc.mp hh₂_mem with ⟨hh₂_lo, hh₂_hi⟩
  set k₁ : ℕ := Q₀ / q₁
  set k₂ : ℕ := Q₀ / q₂
  have hqk₁ : q₁ * k₁ = Q₀ := Nat.mul_div_cancel' hq₁_Q
  have hqk₂ : q₂ * k₂ = Q₀ := Nat.mul_div_cancel' hq₂_Q
  have hMq₁ : M / q₁ = k₁ * d := by
    have h1 : q₁ * (k₁ * d) = M := by rw [← mul_assoc, hqk₁, hQd]
    exact Nat.div_eq_of_eq_mul_right hq₁_pos h1.symm
  have hMq₂ : M / q₂ = k₂ * d := by
    have h1 : q₂ * (k₂ * d) = M := by rw [← mul_assoc, hqk₂, hQd]
    exact Nat.div_eq_of_eq_mul_right hq₂_pos h1.symm
  set u₁ : ℕ := a₁ * k₁
  set u₂ : ℕ := a₂ * k₂
  have hu₁_lt : u₁ < Q₀ := by
    calc
      a₁ * k₁ < q₁ * k₁ := Nat.mul_lt_mul_of_pos_right ha₁_lt
        (Nat.pos_of_ne_zero fun h0 => hQ (by rw [← hqk₁, h0, mul_zero]))
      _ = Q₀ := hqk₁
  have hu₂_lt : u₂ < Q₀ := by
    calc
      a₂ * k₂ < q₂ * k₂ := Nat.mul_lt_mul_of_pos_right ha₂_lt
        (Nat.pos_of_ne_zero fun h0 => hQ (by rw [← hqk₂, h0, mul_zero]))
      _ = Q₀ := hqk₂
  -- Compare `modNat M` values in `ℤ`.
  have hmod_eq : (((a₁ * (M / q₁) : ℕ) : ℤ) + h₁) % (M : ℤ) =
      (((a₂ * (M / q₂) : ℕ) : ℤ) + h₂) % (M : ℤ) := by
    have hc := congr_arg (fun n : ℕ => (n : ℤ)) heq
    unfold majorArcFreq at hc
    dsimp only at hc
    rwa [cast_modNat hM_pos, cast_modNat hM_pos] at hc
  rw [hMq₁, hMq₂] at hmod_eq
  have hz₁_rw : ((a₁ * (k₁ * d) : ℕ) : ℤ) = (u₁ : ℤ) * (d : ℤ) := by
    dsimp [u₁]; exact_mod_cast (mul_assoc a₁ k₁ d).symm
  have hz₂_rw : ((a₂ * (k₂ * d) : ℕ) : ℤ) = (u₂ : ℤ) * (d : ℤ) := by
    dsimp [u₂]; exact_mod_cast (mul_assoc a₂ k₂ d).symm
  rw [hz₁_rw, hz₂_rw] at hmod_eq
  -- Deduce `M ∣ ((u₁ - u₂) * d + (h₁ - h₂))`.
  have hdvd_diff : (M : ℤ) ∣ (((u₁ : ℤ) * (d : ℤ) + h₁) - ((u₂ : ℤ) * (d : ℤ) + h₂)) := by
    have h1 := Int.emod_add_mul_ediv ((u₁ : ℤ) * (d : ℤ) + h₁) (M : ℤ)
    have h2 := Int.emod_add_mul_ediv ((u₂ : ℤ) * (d : ℤ) + h₂) (M : ℤ)
    refine ⟨(((u₁ : ℤ) * (d : ℤ) + h₁) / (M : ℤ)) - (((u₂ : ℤ) * (d : ℤ) + h₂) / (M : ℤ)), ?_⟩
    linarith
  rcases hdvd_diff with ⟨c, hc⟩
  have hMZ : (M : ℤ) = (Q₀ : ℤ) * (d : ℤ) := by exact_mod_cast hQd.symm
  rw [hMZ] at hc
  -- `h₁ - h₂` is a multiple of `d` with `|h₁ - h₂| ≤ 2 H < d`, so `h₁ = h₂`.
  have hh_mul : h₁ - h₂ = (c * (Q₀ : ℤ) - ((u₁ : ℤ) - (u₂ : ℤ))) * (d : ℤ) := by linarith
  set K : ℤ := c * (Q₀ : ℤ) - ((u₁ : ℤ) - (u₂ : ℤ))
  have hK0 : K = 0 := by
    by_contra hKne
    have hK1 : (1 : ℤ) ≤ |K| := Int.one_le_abs hKne
    have hd_pos : 0 < d := lt_of_lt_of_le (by omega : 0 < 2 * H + 1) hd_ge
    have hdZ_pos : (0 : ℤ) < (d : ℤ) := by exact_mod_cast hd_pos
    have habs_ge : (d : ℤ) ≤ |h₁ - h₂| := by
      rw [hh_mul, abs_mul, abs_of_pos hdZ_pos]
      nlinarith
    have habs_lt : |h₁ - h₂| < (d : ℤ) := by
      have hd_Z_ge : (2 * (H : ℤ) + 1) ≤ (d : ℤ) := by exact_mod_cast hd_ge
      rw [abs_lt]; omega
    omega
  have hh_eq : h₁ = h₂ := by
    rw [hK0, zero_mul] at hh_mul
    omega
  -- Now `c * Q₀ = u₁ - u₂` with `|u₁ - u₂| < Q₀`, so `c = 0` and `u₁ = u₂`.
  have hcQ : c * (Q₀ : ℤ) = (u₁ : ℤ) - (u₂ : ℤ) := by
    dsimp [K] at hK0; linarith
  have hc0 : c = 0 := by
    by_contra hcne
    have hc1 : (1 : ℤ) ≤ |c| := Int.one_le_abs hcne
    have hQZ_pos : (0 : ℤ) < (Q₀ : ℤ) := by exact_mod_cast hQ_pos
    have habs_ge : (Q₀ : ℤ) ≤ |(u₁ : ℤ) - (u₂ : ℤ)| := by
      rw [← hcQ, abs_mul, abs_of_pos hQZ_pos]
      nlinarith
    have habs_lt : |(u₁ : ℤ) - (u₂ : ℤ)| < (Q₀ : ℤ) := by
      rw [abs_lt]; omega
    omega
  have hu_eq : u₁ = u₂ := by
    rw [hc0, zero_mul] at hcQ
    omega
  -- Lowest-terms uniqueness: `a₁ * (Q₀ / q₁) = a₂ * (Q₀ / q₂)` implies `a₁ * q₂ = a₂ * q₁`.
  have haq_eq : a₁ * q₂ = a₂ * q₁ := by
    have hmul : (a₁ * k₁) * (q₁ * q₂) = (a₂ * k₂) * (q₁ * q₂) := by
      dsimp [u₁, u₂] at hu_eq
      rw [hu_eq]
    have hl : (a₁ * k₁) * (q₁ * q₂) = Q₀ * (a₁ * q₂) := by
      calc
        (a₁ * k₁) * (q₁ * q₂) = (q₁ * k₁) * (a₁ * q₂) := by ring
        _ = Q₀ * (a₁ * q₂) := by rw [hqk₁]
    have hr : (a₂ * k₂) * (q₁ * q₂) = Q₀ * (a₂ * q₁) := by
      calc
        (a₂ * k₂) * (q₁ * q₂) = (q₂ * k₂) * (a₂ * q₁) := by ring
        _ = Q₀ * (a₂ * q₁) := by rw [hqk₂]
    rw [hl, hr] at hmul
    exact Nat.eq_of_mul_eq_mul_left hQ_pos hmul
  have hq1_dvd_q2 : q₁ ∣ q₂ := by
    have hd : q₁ ∣ a₁ * q₂ := ⟨a₂, by rw [haq_eq, mul_comm]⟩
    exact hcop₁.dvd_of_dvd_mul_left hd
  have hq2_dvd_q1 : q₂ ∣ q₁ := by
    have hd : q₂ ∣ a₂ * q₁ := ⟨a₁, by rw [← haq_eq, mul_comm]⟩
    exact hcop₂.dvd_of_dvd_mul_left hd
  have hq_eq : q₁ = q₂ := Nat.dvd_antisymm hq1_dvd_q2 hq2_dvd_q1
  subst hq_eq
  have ha_eq : a₁ = a₂ := Nat.eq_of_mul_eq_mul_right hq₁_pos haq_eq
  subst ha_eq hh_eq
  rfl

/-- Exact triple-sum expansion over `concreteMajorArcs M Q₀ H` whenever `Q₀ ≠ 0`, `Q₀ ∣ M`, and
`Q₀ * (2 * H + 1) ≤ M`. -/
theorem sum_concreteMajorArcs_eq {α : Type*} [AddCommMonoid α] {M Q₀ H : ℕ}
    (hQ : Q₀ ≠ 0) (hdvdM : Q₀ ∣ M) (hsep : Q₀ * (2 * H + 1) ≤ M) (F : ℕ → α) :
    ∑ r ∈ concreteMajorArcs M Q₀ H, F r =
      ∑ q ∈ Q₀.divisors.filter Squarefree,
        ∑ a ∈ (range q).filter q.Coprime,
          ∑ h ∈ Icc (-(H : ℤ)) (H : ℤ),
            F (majorArcFreq M (q, a, h)) := by
  unfold concreteMajorArcs
  rw [sum_image (majorArcFreq_injOn hQ hdvdM hsep)]
  unfold majorArcTriples
  rw [sum_biUnion]
  · refine sum_congr rfl fun q _ => ?_
    rw [sum_biUnion]
    · refine sum_congr rfl fun a _ => ?_
      rw [sum_image]
      intro h₁ _ h₂ _ heq
      exact (Prod.mk.inj (Prod.mk.inj heq).2).2
    · intro a₁ _ a₂ _ hne s hs₁ hs₂ t ht
      rcases mem_image.mp (hs₁ ht) with ⟨h₁, _, heq₁⟩
      rcases mem_image.mp (hs₂ ht) with ⟨h₂, _, heq₂⟩
      rw [← heq₁] at heq₂
      exact (hne (Prod.mk.inj (Prod.mk.inj heq₂).2).1.symm).elim
  · intro q₁ _ q₂ _ hne s hs₁ hs₂ t ht
    have h1 := hs₁ ht
    have h2 := hs₂ ht
    simp only [mem_biUnion, mem_image] at h1 h2
    rcases h1 with ⟨a₁, _, h₁, _, rfl⟩
    rcases h2 with ⟨a₂, _, h₂, _, heq⟩
    exact (hne (Prod.mk.inj heq).1.symm).elim

/-! ## 3. Exact Factorization of the Hardy–Littlewood Model & Archimedean Kernel Bound -/

/-- Flat Archimedean exponential sum `U_{M, X}(h) = ∑_{n = 1}^{X - 1} e_M(h n)`. -/
def flatExpSum (M X : ℕ) (h : ℤ) : ℂ :=
  ∑ n ∈ Icc 1 (X - 1), eChar M (h * (n : ℤ))

/-- Discrete Archimedean kernel integral over `|h| ≤ H`:
`ℐ_arch(M, X, H, N) = Re ((1 / M) ∑_{h = -H}^H U_{M, X}(h)^2 e_M(-h N))`. -/
def archimedeanKernelIntegral (M X H N : ℕ) : ℝ :=
  ((1 / (M : ℂ)) *
    ∑ h ∈ Icc (-(H : ℤ)) (H : ℤ),
      (flatExpSum M X h) ^ 2 * eChar M (-(h * (N : ℤ)))).re

/-- Local Hardy–Littlewood major-arc model `(c_q(1) / φ(q)) · U_{M, X}(h)` at denominator `q` and
Archimedean offset `h`. -/
def majorArcLocalModel (M X q : ℕ) (h : ℤ) : ℂ :=
  ((ramanujanSum q 1 / (q.totient : ℝ) : ℝ) : ℂ) * flatExpSum M X h

/-- Real part of the Hardy–Littlewood model sum over `majorArcTriples Q₀ H`. -/
def majorArcModelMainTerm (M X Q₀ H N : ℕ) : ℝ :=
  ((1 / (M : ℂ)) *
    ∑ t ∈ majorArcTriples Q₀ H,
      (majorArcLocalModel M X t.1 t.2.2) ^ 2 *
        eChar M (-((majorArcFreq M t : ℤ) * (N : ℤ)))).re

/-- **Exact Singular-Series Factorization of the Concrete Major-Arc Model**:
whenever `Q₀ ≠ 0`, `Q₀ ∣ M`, and `0 < M`, the Hardy–Littlewood model main term over
`majorArcTriples Q₀ H` equals `truncatedSingularSeries Q₀ N * archimedeanKernelIntegral M X H N`. -/
theorem majorArcModelMainTerm_eq_singularSeries_mul_archimedean {M X Q₀ H N : ℕ}
    (hM : 0 < M) (hQ : Q₀ ≠ 0) (hdvdM : Q₀ ∣ M) :
    majorArcModelMainTerm M X Q₀ H N =
      truncatedSingularSeries Q₀ N * archimedeanKernelIntegral M X H N := by
  have hQ_pos : 0 < Q₀ := Nat.pos_of_ne_zero hQ
  unfold majorArcModelMainTerm
  -- Expand the sum over `majorArcTriples Q₀ H`.
  have htriples :
      ∑ t ∈ majorArcTriples Q₀ H,
        (majorArcLocalModel M X t.1 t.2.2) ^ 2 *
          eChar M (-((majorArcFreq M t : ℤ) * (N : ℤ))) =
      ∑ q ∈ Q₀.divisors.filter Squarefree,
        ∑ a ∈ (range q).filter q.Coprime,
          ∑ h ∈ Icc (-(H : ℤ)) (H : ℤ),
            (majorArcLocalModel M X q h) ^ 2 *
              eChar M (-((majorArcFreq M (q, a, h) : ℤ) * (N : ℤ))) := by
    unfold majorArcTriples
    rw [sum_biUnion]
    · refine sum_congr rfl fun q _ => ?_
      rw [sum_biUnion]
      · refine sum_congr rfl fun a _ => ?_
        rw [sum_image]
        intro h₁ _ h₂ _ heq
        exact (Prod.mk.inj (Prod.mk.inj heq).2).2
      · intro a₁ _ a₂ _ hne s hs₁ hs₂ t ht
        rcases mem_image.mp (hs₁ ht) with ⟨h₁, _, heq₁⟩
        rcases mem_image.mp (hs₂ ht) with ⟨h₂, _, heq₂⟩
        rw [← heq₁] at heq₂
        exact (hne (Prod.mk.inj (Prod.mk.inj heq₂).2).1.symm).elim
    · intro q₁ _ q₂ _ hne s hs₁ hs₂ t ht
      have h1 := hs₁ ht
      have h2 := hs₂ ht
      simp only [mem_biUnion, mem_image] at h1 h2
      rcases h1 with ⟨a₁, _, h₁, _, rfl⟩
      rcases h2 with ⟨a₂, _, h₂, _, heq⟩
      exact (hne (Prod.mk.inj heq).1.symm).elim
  rw [htriples]
  have hfactor :
      ∑ q ∈ Q₀.divisors.filter Squarefree,
        ∑ a ∈ (range q).filter q.Coprime,
          ∑ h ∈ Icc (-(H : ℤ)) (H : ℤ),
            (majorArcLocalModel M X q h) ^ 2 *
              eChar M (-((majorArcFreq M (q, a, h) : ℤ) * (N : ℤ))) =
      ((truncatedSingularSeries Q₀ N : ℝ) : ℂ) *
        ∑ h ∈ Icc (-(H : ℤ)) (H : ℤ),
          (flatExpSum M X h) ^ 2 * eChar M (-(h * (N : ℤ))) := by
    unfold truncatedSingularSeries
    rw [Complex.ofReal_sum, sum_mul]
    refine sum_congr rfl fun q hq => ?_
    rcases mem_filter.mp hq with ⟨hq_div, hsq⟩
    have hq_dvd_Q : q ∣ Q₀ := (Nat.mem_divisors.mp hq_div).1
    have hq_pos : 0 < q := Nat.pos_of_dvd_of_pos hq_dvd_Q hQ_pos
    have hq_dvd_M : q ∣ M := dvd_trans hq_dvd_Q hdvdM
    have hc1_sq : (ramanujanSum q 1) ^ 2 = 1 := ramanujanSum_one_sq_of_squarefree hsq
    have hloc_sq : ∀ h : ℤ,
        (majorArcLocalModel M X q h) ^ 2 =
          ((1 / (q.totient : ℝ) ^ 2 : ℝ) : ℂ) * (flatExpSum M X h) ^ 2 := by
      intro h
      unfold majorArcLocalModel
      rw [mul_pow, ← Complex.ofReal_pow, div_pow, hc1_sq]
    have hpt_ah : ∀ a h,
        (majorArcLocalModel M X q h) ^ 2 *
          eChar M (-((majorArcFreq M (q, a, h) : ℤ) * (N : ℤ))) =
        (((1 / (q.totient : ℝ) ^ 2 : ℝ) : ℂ) *
          eChar M (-(((a * (M / q) : ℕ) : ℤ) * (N : ℤ)))) *
          ((flatExpSum M X h) ^ 2 * eChar M (-(h * (N : ℤ)))) := by
      intro a h
      rw [hloc_sq h]
      unfold majorArcFreq
      dsimp only
      rw [eChar_neg_modNat_mul hM]
      have hsplit : -((((a * (M / q) : ℕ) : ℤ) + h) * (N : ℤ)) =
          -(((a * (M / q) : ℕ) : ℤ) * (N : ℤ)) + -(h * (N : ℤ)) := by ring
      rw [hsplit, eChar_add]
      ring
    simp_rw [hpt_ah, ← mul_sum]
    rw [← sum_mul, ← mul_sum, sum_coprime_eChar_neg_eq_ramanujanSum hM hq_pos hq_dvd_M N]
    congr 1
    push_cast
    ring
  rw [hfactor]
  have hassoc :
      (1 / (M : ℂ)) * (((truncatedSingularSeries Q₀ N : ℝ) : ℂ) *
        ∑ h ∈ Icc (-(H : ℤ)) (H : ℤ),
          (flatExpSum M X h) ^ 2 * eChar M (-(h * (N : ℤ)))) =
      ((truncatedSingularSeries Q₀ N : ℝ) : ℂ) *
        ((1 / (M : ℂ)) * ∑ h ∈ Icc (-(H : ℤ)) (H : ℤ),
          (flatExpSum M X h) ^ 2 * eChar M (-(h * (N : ℤ)))) := by ring
  rw [hassoc, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rfl

/-- Jordan's inequality lower bound on `‖eChar M k - 1‖` for `1 ≤ |k|` and `2 * |k| ≤ M`:
`4 * |k| / M ≤ ‖eChar M k - 1‖`. -/
theorem norm_eChar_sub_one_ge {M : ℕ} (hM : 0 < M) {k : ℤ}
    (hk1 : 1 ≤ |k|) (hkM : 2 * |k| ≤ (M : ℤ)) :
    4 * ((|k| : ℤ) : ℝ) / (M : ℝ) ≤ ‖eChar M k - 1‖ := by
  have hMR_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  set α : ℝ := 2 * Real.pi * (k : ℝ) / (M : ℝ)
  set θ : ℝ := Real.pi * ((|k| : ℤ) : ℝ) / (M : ℝ)
  have hθ_nn : 0 ≤ θ := by
    dsimp [θ]
    have h1 : (0 : ℝ) ≤ ((|k| : ℤ) : ℝ) := by exact_mod_cast (abs_nonneg k)
    positivity
  have hθ_hi : θ ≤ Real.pi / 2 := by
    dsimp [θ]
    have h2 : 2 * ((|k| : ℤ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast hkM
    rw [div_le_div_iff₀ hMR_pos (by norm_num : (0 : ℝ) < 2)]
    nlinarith [Real.pi_pos]
  have hsin_ge : 2 * ((|k| : ℤ) : ℝ) / (M : ℝ) ≤ Real.sin θ := by
    have hj := Real.mul_le_sin hθ_nn hθ_hi
    have hsimp : 2 / Real.pi * θ = 2 * ((|k| : ℤ) : ℝ) / (M : ℝ) := by
      dsimp [θ]
      field_simp [Real.pi_ne_zero, hMR_pos.ne']
    rwa [hsimp] at hj
  have hcos_eq : Real.cos α = 1 - 2 * Real.sin θ ^ 2 := by
    have habs_R : ((|k| : ℤ) : ℝ) = |(k : ℝ)| := by norm_cast
    have hcos_α : Real.cos α = Real.cos (2 * θ) := by
      dsimp [α, θ]
      rw [habs_R]
      rcases le_or_gt 0 (k : ℝ) with hknn | hkneg
      · rw [abs_of_nonneg hknn]; ring_nf
      · rw [abs_of_neg hkneg]
        have hneg : 2 * (Real.pi * -(k : ℝ) / (M : ℝ)) =
            -(2 * Real.pi * (k : ℝ) / (M : ℝ)) := by ring
        rw [hneg, Real.cos_neg]
    rw [hcos_α, two_mul, Real.cos_add]
    linarith [Real.sin_sq_add_cos_sq θ]
  have hnorm_sq : ‖eChar M k - 1‖ ^ 2 = (2 * Real.sin θ) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq]
    have hexp : eChar M k - 1 = ((Real.cos α - 1 : ℝ) : ℂ) + ((Real.sin α : ℝ) : ℂ) * Complex.I := by
      unfold eChar
      change Complex.exp ((α : ℂ) * Complex.I) - 1 = _
      rw [Complex.exp_ofReal_mul_I]
      push_cast; ring
    rw [hexp, Complex.normSq_add_mul_I]
    have hsc := Real.sin_sq_add_cos_sq α
    nlinarith [hcos_eq, hsc]
  have h2sin_nn : 0 ≤ 2 * Real.sin θ := by
    have : 0 ≤ 2 * ((|k| : ℤ) : ℝ) / (M : ℝ) := by
      have : (0 : ℝ) ≤ ((|k| : ℤ) : ℝ) := by exact_mod_cast (abs_nonneg k)
      positivity
    linarith
  have hnorm_eq : ‖eChar M k - 1‖ = 2 * Real.sin θ := by
    nlinarith [norm_nonneg (eChar M k - 1), h2sin_nn, hnorm_sq]
  rw [hnorm_eq]
  have h2x : 4 * ((|k| : ℤ) : ℝ) / (M : ℝ) = 2 * (2 * ((|k| : ℤ) : ℝ) / (M : ℝ)) := by ring
  linarith

/-- Pointwise geometric decay of the flat Archimedean sum `U_{M, X}(k)`: for `1 ≤ |k|` and
`2 * |k| ≤ M`, `‖flatExpSum M X k‖ ≤ M / (2 |k|)`. -/
theorem norm_flatExpSum_le {M : ℕ} (hM : 0 < M) (X : ℕ) {k : ℤ}
    (hk1 : 1 ≤ |k|) (hkM : 2 * |k| ≤ (M : ℤ)) :
    ‖flatExpSum M X k‖ ≤ (M : ℝ) / (2 * ((|k| : ℤ) : ℝ)) := by
  have hMR_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hkR_pos : (0 : ℝ) < ((|k| : ℤ) : ℝ) := by exact_mod_cast (lt_of_lt_of_le zero_lt_one hk1)
  by_cases hX1 : X ≤ 1
  · have hemp : Icc 1 (X - 1) = ∅ := by
      rw [Icc_eq_empty_iff]; omega
    unfold flatExpSum
    rw [hemp, sum_empty, norm_zero]
    positivity
  · set L : ℕ := X - 1
    have hL_pos : 1 ≤ L := by omega
    set z : ℂ := eChar M k
    have htele : (z - 1) * flatExpSum M X k = z ^ (L + 1) - z := by
      unfold flatExpSum
      change (z - 1) * ∑ n ∈ Icc 1 L, eChar M (k * (n : ℤ)) = _
      have hrew_Icc : ∑ n ∈ Icc 1 L, eChar M (k * (n : ℤ)) =
          ∑ m ∈ range L, z ^ (m + 1) := by
        refine sum_bij (fun n _ => n - 1) ?_ ?_ ?_ ?_
        · intro n hn
          rcases mem_Icc.mp hn with ⟨hn1, hnL⟩
          exact mem_range.mpr (by omega)
        · intro n₁ hn₁ n₂ hn₂ heq
          have h1 := (mem_Icc.mp hn₁).1
          have h2 := (mem_Icc.mp hn₂).1
          omega
        · intro m hm
          rw [mem_range] at hm
          exact ⟨m + 1, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro n hn
          have hn1 := (mem_Icc.mp hn).1
          have hsub : n - 1 + 1 = n := by omega
          rw [hsub]
          dsimp [z]
          rw [mul_comm k (n : ℤ), eChar_nat_mul]
      rw [hrew_Icc, mul_sum]
      have hterm : ∀ m : ℕ, (z - 1) * z ^ (m + 1) = z ^ (m + 1 + 1) - z ^ (m + 1) :=
        fun m => by ring
      simp_rw [hterm]
      rw [sum_range_sub (fun m : ℕ => z ^ (m + 1)) L, zero_add, pow_one]
    have hprod_le : ‖z - 1‖ * ‖flatExpSum M X k‖ ≤ 2 := by
      rw [← norm_mul, htele]
      have hz_norm : ‖z‖ = 1 := norm_eChar M k
      calc
        ‖z ^ (L + 1) - z‖ ≤ ‖z ^ (L + 1)‖ + ‖z‖ := norm_sub_le _ _
        _ = 1 + 1 := by rw [norm_pow, hz_norm, one_pow]
        _ = 2 := by norm_num
    have hge := norm_eChar_sub_one_ge hM hk1 hkM
    have h4_pos : 0 < 4 * ((|k| : ℤ) : ℝ) / (M : ℝ) := by positivity
    have hmul_le : (4 * ((|k| : ℤ) : ℝ) / (M : ℝ)) * ‖flatExpSum M X k‖ ≤ 2 :=
      (mul_le_mul_of_nonneg_right hge (norm_nonneg _)).trans hprod_le
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * ((|k| : ℤ) : ℝ))]
    have hrew : (4 * ((|k| : ℤ) : ℝ) / (M : ℝ)) * ‖flatExpSum M X k‖ * (M : ℝ) =
        2 * (‖flatExpSum M X k‖ * (2 * ((|k| : ℤ) : ℝ))) := by
      field_simp [hMR_pos.ne']
      ring
    nlinarith [hmul_le, hMR_pos, hrew]

private lemma sum_inv_sq_Icc_le {H K : ℕ} (hH : 1 ≤ H) :
    ∑ u ∈ Icc (H + 1) K, (1 / ((u : ℝ) ^ 2)) ≤ 1 / (H : ℝ) := by
  by_cases hHK : K < H + 1
  · have hemp : Icc (H + 1) K = ∅ := Icc_eq_empty_iff.mpr (by omega)
    rw [hemp, sum_empty]
    positivity
  · set L : ℕ := K - H
    have hrew : ∑ u ∈ Icc (H + 1) K, (1 / ((u : ℝ) ^ 2)) =
        ∑ j ∈ range L, (1 / (((H + 1 + j : ℕ) : ℝ) ^ 2)) := by
      refine sum_bij (fun u _ => u - (H + 1)) ?_ ?_ ?_ ?_
      · intro u hu
        rcases mem_Icc.mp hu with ⟨hu1, huK⟩
        exact mem_range.mpr (by omega)
      · intro u₁ hu₁ u₂ hu₂ heq
        have h1 := (mem_Icc.mp hu₁).1
        have h2 := (mem_Icc.mp hu₂).1
        omega
      · intro j hj
        rw [mem_range] at hj
        exact ⟨H + 1 + j, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro u hu
        have h1 := (mem_Icc.mp hu).1
        have hadd : H + 1 + (u - (H + 1)) = u := by omega
        rw [hadd]
    rw [hrew]
    have hterm : ∀ j ∈ range L,
        1 / (((H + 1 + j : ℕ) : ℝ) ^ 2) ≤
          1 / ((H + j : ℕ) : ℝ) - 1 / ((H + (j + 1) : ℕ) : ℝ) := by
      intro j _
      have ha : (0 : ℝ) < ((H + j : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < H + j)
      have hb : (0 : ℝ) < ((H + 1 + j : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < H + 1 + j)
      have hbe : ((H + (j + 1) : ℕ) : ℝ) = ((H + j : ℕ) : ℝ) + 1 := by push_cast; ring
      have hb1 : ((H + 1 + j : ℕ) : ℝ) = ((H + j : ℕ) : ℝ) + 1 := by push_cast; ring
      rw [hbe, hb1]
      have hdiff : 1 / ((H + j : ℕ) : ℝ) - 1 / (((H + j : ℕ) : ℝ) + 1) =
          1 / (((H + j : ℕ) : ℝ) * (((H + j : ℕ) : ℝ) + 1)) := by
        field_simp [ha.ne', (by linarith : ((H + j : ℕ) : ℝ) + 1 ≠ 0)]
        ring
      rw [hdiff]
      refine one_div_le_one_div_of_le (by positivity) ?_
      nlinarith
    calc
      ∑ j ∈ range L, (1 / (((H + 1 + j : ℕ) : ℝ) ^ 2))
          ≤ ∑ j ∈ range L, (1 / ((H + j : ℕ) : ℝ) - 1 / ((H + (j + 1) : ℕ) : ℝ)) :=
            sum_le_sum hterm
      _ = -(∑ j ∈ range L, (1 / ((H + (j + 1) : ℕ) : ℝ) - 1 / ((H + j : ℕ) : ℝ))) := by
            rw [← sum_neg_distrib]
            refine sum_congr rfl fun j _ => by ring
      _ = 1 / (H : ℝ) - 1 / ((H + L : ℕ) : ℝ) := by
            rw [sum_range_sub (fun j : ℕ => 1 / ((H + j : ℕ) : ℝ)) L]
            simp
      _ ≤ 1 / (H : ℝ) := by
            have : (0 : ℝ) ≤ 1 / ((H + L : ℕ) : ℝ) := by positivity
            linarith

/-- **Explicit Archimedean Kernel Lower Bound**: for every `1 ≤ X`, `2 * X ≤ M`, `1 ≤ H`,
`2 * H + 1 ≤ M`, and `N ∈ Icc 1 X`,
`((N - 1 : ℕ) : ℝ) - (M : ℝ) / (2 * (H : ℝ)) ≤ archimedeanKernelIntegral M X H N`. -/
theorem archimedeanKernelIntegral_ge {M X H N : ℕ}
    (hX : 1 ≤ X) (hMX : 2 * X ≤ M) (hH : 1 ≤ H) (hHM : 2 * H + 1 ≤ M)
    (hN : N ∈ Icc 1 X) :
    ((N - 1 : ℕ) : ℝ) - (M : ℝ) / (2 * (H : ℝ)) ≤
      archimedeanKernelIntegral M X H N := by
  have hM_pos : 0 < M := by omega
  have hMR_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM_pos
  -- Full-spectrum sum of constant weight `w = 1` equals `N - 1`.
  have hfull := simultaneous_weightedGoldbachConv_eq_arcMainTerm hX hMX (fun _ => (1 : ℝ)) hN
  have hconv1 : weightedGoldbachConv (fun _ => (1 : ℝ)) N = ((N - 1 : ℕ) : ℝ) := by
    unfold weightedGoldbachConv
    simp [Nat.card_Icc]
  rw [hconv1] at hfull
  -- Embed `Icc (-H) H` injectively into `range M` via `modNat M`.
  let 𝒜_H : Finset ℕ := (Icc (-(H : ℤ)) (H : ℤ)).image (modNat M)
  have h𝒜_sub : 𝒜_H ⊆ range M := by
    intro r hr
    rcases mem_image.mp hr with ⟨h, _, rfl⟩
    exact modNat_mem_range hM_pos h
  have hinj_H : Set.InjOn (modNat M) (Icc (-(H : ℤ)) (H : ℤ) : Set ℤ) := by
    intro h₁ hh₁ h₂ hh₂ heq
    rcases mem_Icc.mp hh₁ with ⟨h1l, h1u⟩
    rcases mem_Icc.mp hh₂ with ⟨h2l, h2u⟩
    have hc := congr_arg (fun n : ℕ => (n : ℤ)) heq
    rw [cast_modNat hM_pos, cast_modNat hM_pos] at hc
    have hdvd : (M : ℤ) ∣ (h₁ - h₂) := by
      have d1 := Int.emod_add_mul_ediv h₁ (M : ℤ)
      have d2 := Int.emod_add_mul_ediv h₂ (M : ℤ)
      exact ⟨h₁ / (M : ℤ) - h₂ / (M : ℤ), by linarith⟩
    rcases hdvd with ⟨c, hc_mul⟩
    have hc0 : c = 0 := by
      by_contra hne
      have hc1 : (1 : ℤ) ≤ |c| := Int.one_le_abs hne
      have hMZ_pos : (0 : ℤ) < (M : ℤ) := by exact_mod_cast hM_pos
      have hge : (M : ℤ) ≤ |h₁ - h₂| := by
        rw [hc_mul, abs_mul, abs_of_pos hMZ_pos]; nlinarith
      have hlt : |h₁ - h₂| < (M : ℤ) := by rw [abs_lt]; omega
      omega
    rw [hc0, mul_zero] at hc_mul
    omega
  have hexp1 : ∀ r : ℕ, expSum M X (fun _ => (1 : ℝ)) r = flatExpSum M X (r : ℤ) := by
    intro r; unfold expSum flatExpSum; simp
  have harch_eq : archimedeanKernelIntegral M X H N = arcMainTerm M X (fun _ => (1 : ℝ)) 𝒜_H N := by
    unfold archimedeanKernelIntegral arcMainTerm arcComplexSum
    congr 2
    dsimp [𝒜_H]
    rw [sum_image hinj_H]
    refine sum_congr rfl fun h _ => ?_
    rw [hexp1]
    have hflat : flatExpSum M X (modNat M h : ℤ) = flatExpSum M X h := by
      unfold flatExpSum
      refine sum_congr rfl fun n _ => eChar_modNat_mul hM_pos h (n : ℤ)
    rw [hflat, eChar_neg_modNat_mul hM_pos h (N : ℤ)]
  -- Bound the tail `(N - 1) - archimedeanKernelIntegral = arcMainTerm ... (range M \ 𝒜_H) N`.
  have hdiff_eq : ((N - 1 : ℕ) : ℝ) - archimedeanKernelIntegral M X H N =
      arcMainTerm M X (fun _ => (1 : ℝ)) (range M \ 𝒜_H) N := by
    rw [hfull, harch_eq]
    unfold arcMainTerm arcComplexSum
    rw [← Complex.sub_re, ← mul_sub]
    have hsplit_range :
        (∑ r ∈ range M,
          (expSum M X (fun _ => (1 : ℝ)) r) ^ 2 * eChar M (-((r : ℤ) * (N : ℤ)))) =
        (∑ r ∈ 𝒜_H,
          (expSum M X (fun _ => (1 : ℝ)) r) ^ 2 * eChar M (-((r : ℤ) * (N : ℤ)))) +
        ∑ r ∈ range M \ 𝒜_H,
          (expSum M X (fun _ => (1 : ℝ)) r) ^ 2 * eChar M (-((r : ℤ) * (N : ℤ))) := by
      rw [← sum_union disjoint_sdiff_self_right, union_sdiff_of_subset h𝒜_sub]
    rw [hsplit_range, add_sub_cancel_left]
  suffices htail : arcMainTerm M X (fun _ => (1 : ℝ)) (range M \ 𝒜_H) N ≤
      (M : ℝ) / (2 * (H : ℝ)) by linarith
  unfold arcMainTerm arcComplexSum
  calc
    ((1 / (M : ℂ)) * ∑ r ∈ range M \ 𝒜_H,
        (expSum M X (fun _ => (1 : ℝ)) r) ^ 2 * eChar M (-((r : ℤ) * (N : ℤ)))).re
        ≤ ‖(1 / (M : ℂ)) * ∑ r ∈ range M \ 𝒜_H,
            (expSum M X (fun _ => (1 : ℝ)) r) ^ 2 * eChar M (-((r : ℤ) * (N : ℤ)))‖ :=
          (le_abs_self _).trans (Complex.abs_re_le_norm _)
    _ ≤ (1 / (M : ℝ)) * ∑ r ∈ range M \ 𝒜_H, ‖flatExpSum M X (r : ℤ)‖ ^ 2 := by
          rw [norm_mul, norm_div, norm_one, Complex.norm_natCast]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          refine (norm_sum_le _ _).trans (sum_le_sum fun r _ => ?_)
          rw [norm_mul, norm_eChar, mul_one, norm_pow, hexp1]
    _ ≤ (M : ℝ) / (2 * (H : ℝ)) := ?_
  -- Map `r ∈ range M \ 𝒜_H` injectively into `Icc (H + 1) (M / 2) ×ˢ {true, false}`.
  let mapTail : ℕ → ℕ × Bool := fun r =>
    if 2 * r ≤ M then (r, true) else (M - r, false)
  let box : Finset (ℕ × Bool) := Icc (H + 1) (M / 2) ×ˢ ({true, false} : Finset Bool)
  have hmem_box : ∀ r ∈ range M \ 𝒜_H, mapTail r ∈ box ∧
      ‖flatExpSum M X (r : ℤ)‖ ^ 2 ≤ ((M : ℝ) / (2 * ((mapTail r).1 : ℝ))) ^ 2 := by
    intro r hr
    rcases mem_sdiff.mp hr with ⟨hr_range, hr_not⟩
    rw [mem_range] at hr_range
    dsimp [mapTail]
    split_ifs with h2r
    · have hr_gt_H : H + 1 ≤ r := by
        by_contra hlt
        have hr_le : r ≤ H := by omega
        apply hr_not
        refine mem_image.mpr ⟨(r : ℤ), mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
        unfold modNat
        rw [Int.emod_eq_of_lt (by omega) (by omega)]
        exact Int.toNat_natCast r
      have hr_le_half : r ≤ M / 2 := by omega
      refine ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨hr_gt_H, hr_le_half⟩, by simp⟩, ?_⟩
      dsimp only
      have hk1 : (1 : ℤ) ≤ |(r : ℤ)| := by rw [abs_of_nonneg (by omega)]; omega
      have hkM : 2 * |(r : ℤ)| ≤ (M : ℤ) := by rw [abs_of_nonneg (by omega)]; omega
      have hfl := norm_flatExpSum_le hM_pos X hk1 hkM
      rw [abs_of_nonneg (by omega : (0 : ℤ) ≤ (r : ℤ))] at hfl
      exact pow_le_pow_left₀ (norm_nonneg _) hfl 2
    · set u : ℕ := M - r
      have hu_pos : 1 ≤ u := by omega
      have hu_le_half : u ≤ M / 2 := by omega
      have hu_gt_H : H + 1 ≤ u := by
        by_contra hlt
        have hu_le : u ≤ H := by omega
        apply hr_not
        refine mem_image.mpr ⟨-(u : ℤ), mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
        unfold modNat
        have hmod_neg : (-(u : ℤ)) % (M : ℤ) = ((M - u : ℕ) : ℤ) := by
          have heq_z : -(u : ℤ) = ((M - u : ℕ) : ℤ) + (-1 : ℤ) * (M : ℤ) := by omega
          rw [heq_z, Int.add_mul_emod_self_right,
            Int.emod_eq_of_lt (by omega) (by omega)]
        rw [hmod_neg, Int.toNat_natCast]
        omega
      refine ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨hu_gt_H, hu_le_half⟩, by simp⟩, ?_⟩
      dsimp only
      have hflat_eq : flatExpSum M X (r : ℤ) = flatExpSum M X (-(u : ℤ)) := by
        unfold flatExpSum
        refine sum_congr rfl fun n _ => ?_
        have h1 : (r : ℤ) * (n : ℤ) = (-(u : ℤ)) * (n : ℤ) + (n : ℤ) * (M : ℤ) := by
          dsimp [u]
          have hr_le : r ≤ M := by omega
          push_cast [hr_le]; ring
        rw [h1, eChar_add_int_mul M hM_pos]
      rw [hflat_eq]
      have hk1 : (1 : ℤ) ≤ |-(u : ℤ)| := by rw [abs_neg, abs_of_nonneg (by omega)]; omega
      have hkM : 2 * |-(u : ℤ)| ≤ (M : ℤ) := by rw [abs_neg, abs_of_nonneg (by omega)]; omega
      have hfl := norm_flatExpSum_le hM_pos X hk1 hkM
      rw [abs_neg, abs_of_nonneg (by omega : (0 : ℤ) ≤ (u : ℤ))] at hfl
      exact pow_le_pow_left₀ (norm_nonneg _) hfl 2
  have hinj_tail : Set.InjOn mapTail ((range M \ 𝒜_H : Finset ℕ) : Set ℕ) := by
    intro r₁ hr₁ r₂ hr₂ heq
    have h1 := mem_range.mp (mem_sdiff.mp (mem_coe.mp hr₁)).1
    have h2 := mem_range.mp (mem_sdiff.mp (mem_coe.mp hr₂)).1
    dsimp [mapTail] at heq
    split_ifs at heq with c1 c2 c2
    · exact (Prod.mk.inj heq).1
    · exfalso; exact Bool.noConfusion (Prod.mk.inj heq).2
    · exfalso; exact Bool.noConfusion (Prod.mk.inj heq).2
    · have hsub := (Prod.mk.inj heq).1
      omega
  have hsum_tail :
      ∑ r ∈ range M \ 𝒜_H, ‖flatExpSum M X (r : ℤ)‖ ^ 2 ≤
        2 * ∑ u ∈ Icc (H + 1) (M / 2), ((M : ℝ) / (2 * (u : ℝ))) ^ 2 := by
    calc
      ∑ r ∈ range M \ 𝒜_H, ‖flatExpSum M X (r : ℤ)‖ ^ 2
          ≤ ∑ r ∈ range M \ 𝒜_H, ((M : ℝ) / (2 * ((mapTail r).1 : ℝ))) ^ 2 :=
            sum_le_sum fun r hr => (hmem_box r hr).2
      _ = ∑ p ∈ (range M \ 𝒜_H).image mapTail, ((M : ℝ) / (2 * (p.1 : ℝ))) ^ 2 := by
            rw [sum_image hinj_tail]
      _ ≤ ∑ p ∈ box, ((M : ℝ) / (2 * (p.1 : ℝ))) ^ 2 :=
            sum_le_sum_of_subset_of_nonneg
              (fun p hp => by rcases mem_image.mp hp with ⟨r, hr, rfl⟩; exact (hmem_box r hr).1)
              (fun _ _ _ => sq_nonneg _)
      _ = 2 * ∑ u ∈ Icc (H + 1) (M / 2), ((M : ℝ) / (2 * (u : ℝ))) ^ 2 := by
            dsimp [box]
            rw [sum_product]
            have hbool : ∀ u : ℕ,
                ∑ _b ∈ ({true, false} : Finset Bool), ((M : ℝ) / (2 * (u : ℝ))) ^ 2 =
                  2 * ((M : ℝ) / (2 * (u : ℝ))) ^ 2 := by
              intro u
              rw [sum_insert (by decide), sum_singleton]; ring
            simp_rw [hbool, ← mul_sum]
  have halg : 2 * ∑ u ∈ Icc (H + 1) (M / 2), ((M : ℝ) / (2 * (u : ℝ))) ^ 2 =
      ((M : ℝ) ^ 2 / 2) * ∑ u ∈ Icc (H + 1) (M / 2), (1 / ((u : ℝ) ^ 2)) := by
    have hpt : ∀ u : ℕ, ((M : ℝ) / (2 * (u : ℝ))) ^ 2 =
        ((M : ℝ) ^ 2 / 4) * (1 / ((u : ℝ) ^ 2)) := fun u => by ring
    simp_rw [hpt, ← mul_sum]
    ring
  calc
    (1 / (M : ℝ)) * ∑ r ∈ range M \ 𝒜_H, ‖flatExpSum M X (r : ℤ)‖ ^ 2
        ≤ (1 / (M : ℝ)) * (((M : ℝ) ^ 2 / 2) *
            ∑ u ∈ Icc (H + 1) (M / 2), (1 / ((u : ℝ) ^ 2))) :=
          mul_le_mul_of_nonneg_left (hsum_tail.trans_eq halg) (by positivity)
    _ ≤ (1 / (M : ℝ)) * (((M : ℝ) ^ 2 / 2) * (1 / (H : ℝ))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (sum_inv_sq_Icc_le hH) (by positivity))
            (by positivity)
    _ = (M : ℝ) / (2 * (H : ℝ)) := by
          have hHR : (H : ℝ) ≠ 0 := by positivity
          field_simp [hMR_pos.ne', hHR]

/-! ## 4. `oddVonMangoldt` Ramification, Major-Arc Error, and Explicit $5/4$ Dyadic Lower Bound -/

/-- **Unconditional Ramification Bound for `oddVonMangoldt`**: for any `q ≠ 0` and `X : ℕ`,
the total `oddVonMangoldt` mass on `[1, X - 1]` not coprime to `q` is at most
`ω(q) * log(X - 1)`. -/
theorem oddNonCoprimeSum_le_card_primeFactors_mul_log {q : ℕ} (hq : q ≠ 0) (X : ℕ) :
    ∑ n ∈ (Icc 1 (X - 1)).filter (fun n => ¬ q.Coprime n), oddVonMangoldt n ≤
      (q.primeFactors.card : ℝ) * Real.log ((X - 1 : ℕ) : ℝ) := by
  by_cases hX1 : X ≤ 1
  · have h0 : X - 1 = 0 := by omega
    rw [h0]; simp
  · have hX1_ne : X - 1 ≠ 0 := by omega
    have hX1_ge1 : (1 : ℝ) ≤ ((X - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ X - 1)
    classical
    let S_nz := (Icc 1 (X - 1)).filter (fun n => ¬ q.Coprime n ∧ Nat.Coprime n 2 ∧ Λ n ≠ 0)
    have heq_nz :
        ∑ n ∈ (Icc 1 (X - 1)).filter (fun n => ¬ q.Coprime n), oddVonMangoldt n =
          ∑ n ∈ S_nz, Λ n := by
      calc
        ∑ n ∈ (Icc 1 (X - 1)).filter (fun n => ¬ q.Coprime n), oddVonMangoldt n
            = ∑ n ∈ S_nz, oddVonMangoldt n := by
              symm
              refine sum_subset (fun n hn => ?_) (fun n hn hnot => ?_)
              · rcases mem_filter.mp hn with ⟨hnI, hnc, _, _⟩
                exact mem_filter.mpr ⟨hnI, hnc⟩
              · rcases mem_filter.mp hn with ⟨hnI, hnc⟩
                by_cases hc2 : Nat.Coprime n 2
                · by_cases hΛ : Λ n = 0
                  · unfold oddVonMangoldt
                    rw [coprimeVonMangoldt_of_coprime hc2, hΛ]
                  · exact (hnot (mem_filter.mpr ⟨hnI, hnc, hc2, hΛ⟩)).elim
                · unfold oddVonMangoldt coprimeVonMangoldt
                  split_ifs; rfl
        _ = ∑ n ∈ S_nz, Λ n :=
              sum_congr rfl fun n hn =>
                coprimeVonMangoldt_of_coprime (mem_filter.mp hn).2.2.1
    rw [heq_nz]
    -- Partition `S_nz` by its unique prime base `p ∈ q.primeFactors`.
    let K_max := Nat.log 2 (X - 1)
    have hsub_prod :
        S_nz ⊆ (q.primeFactors ×ˢ Icc 1 K_max).image (fun pk : ℕ × ℕ => pk.1 ^ pk.2) := by
      intro n hn
      rcases mem_filter.mp hn with ⟨hnI, hnc, _, hΛ⟩
      rcases mem_Icc.mp hnI with ⟨_, hnX⟩
      rw [ArithmeticFunction.vonMangoldt_ne_zero_iff, isPrimePow_nat_iff] at hΛ
      rcases hΛ with ⟨p, k, hp, hk1, hpk⟩
      have hp_dvd_q : p ∣ q := by
        by_contra hndvd
        have hcp : q.Coprime p := (hp.coprime_iff_not_dvd.mpr hndvd).symm
        exact hnc (hpk ▸ hcp.pow_right k)
      have hp_mem : p ∈ q.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hp_dvd_q, hq⟩
      have hk_le : k ≤ K_max := by
        refine (Nat.le_log_iff_pow_le (by decide) hX1_ne).mpr ?_
        calc
          2 ^ k ≤ p ^ k := Nat.pow_le_pow_left hp.two_le k
          _ = n := hpk
          _ ≤ X - 1 := hnX
      exact mem_image.mpr ⟨(p, k), mem_product.mpr ⟨hp_mem, mem_Icc.mpr ⟨hk1, hk_le⟩⟩, hpk⟩
    -- Even tighter: for each `p ∈ q.primeFactors`, only `1 ≤ k ≤ Nat.log p (X - 1)` lands in `S_nz`.
    let fiber (p : ℕ) : Finset ℕ := (Icc 1 (Nat.log p (X - 1))).image (fun k => p ^ k)
    have hsub_biUnion : S_nz ⊆ q.primeFactors.biUnion fiber := by
      intro n hn
      rcases mem_filter.mp hn with ⟨hnI, hnc, _, hΛ⟩
      rcases mem_Icc.mp hnI with ⟨_, hnX⟩
      rw [ArithmeticFunction.vonMangoldt_ne_zero_iff, isPrimePow_nat_iff] at hΛ
      rcases hΛ with ⟨p, k, hp, hk1, hpk⟩
      have hp_dvd_q : p ∣ q := by
        by_contra hndvd
        exact hnc (hpk ▸ ((hp.coprime_iff_not_dvd.mpr hndvd).symm).pow_right k)
      have hp_mem : p ∈ q.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hp_dvd_q, hq⟩
      have hk_le_p : k ≤ Nat.log p (X - 1) :=
        (Nat.le_log_iff_pow_le hp.one_lt hX1_ne).mpr (hpk ▸ hnX)
      exact mem_biUnion.mpr ⟨p, hp_mem, mem_image.mpr ⟨k, mem_Icc.mpr ⟨hk1, hk_le_p⟩, hpk⟩⟩
    calc
      ∑ n ∈ S_nz, Λ n
          ≤ ∑ n ∈ q.primeFactors.biUnion fiber, Λ n :=
            sum_le_sum_of_subset_of_nonneg hsub_biUnion
              (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
      _ = ∑ p ∈ q.primeFactors, ∑ n ∈ fiber p, Λ n := by
            rw [sum_biUnion]
            intro p₁ hp₁ p₂ hp₂ hne s hs₁ hs₂ n hn
            rcases mem_image.mp (hs₁ hn) with ⟨k₁, hk₁, heq₁⟩
            rcases mem_image.mp (hs₂ hn) with ⟨k₂, _, heq₂⟩
            have hpr₁ : Nat.Prime p₁ := Nat.prime_of_mem_primeFactors hp₁
            have hpr₂ : Nat.Prime p₂ := Nat.prime_of_mem_primeFactors hp₂
            have hk₁_pos : 1 ≤ k₁ := (mem_Icc.mp hk₁).1
            have hdvd : p₁ ∣ p₂ ^ k₂ := by
              rw [heq₂, ← heq₁]
              exact dvd_pow_self p₁ (by omega)
            have hdvd₂ : p₁ ∣ p₂ := hpr₁.dvd_of_dvd_pow hdvd
            exact (hne ((Nat.dvd_prime hpr₂).mp hdvd₂ |>.resolve_left hpr₁.ne_one)).elim
      _ ≤ ∑ _p ∈ q.primeFactors, Real.log ((X - 1 : ℕ) : ℝ) := by
            refine sum_le_sum fun p hp => ?_
            have hpr : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
            calc
              ∑ n ∈ fiber p, Λ n
                  ≤ ∑ k ∈ Icc 1 (Nat.log p (X - 1)), Λ (p ^ k) :=
                    sum_image_le_of_nonneg (fun _ _ => ArithmeticFunction.vonMangoldt_nonneg)
              _ = ∑ _k ∈ Icc 1 (Nat.log p (X - 1)), Real.log (p : ℝ) := by
                    refine sum_congr rfl fun k hk => ?_
                    have hk1 := (mem_Icc.mp hk).1
                    rw [ArithmeticFunction.vonMangoldt_apply_pow (by omega),
                      ArithmeticFunction.vonMangoldt_apply_prime hpr]
              _ = (Nat.log p (X - 1) : ℝ) * Real.log (p : ℝ) := by
                    rw [sum_const, Nat.card_Icc, add_tsub_cancel_right, nsmul_eq_mul]
              _ = Real.log (((p ^ Nat.log p (X - 1) : ℕ) : ℝ)) := by
                    rw [Nat.cast_pow, Real.log_pow]
              _ ≤ Real.log ((X - 1 : ℕ) : ℝ) := by
                    have hpow_pos : (0 : ℝ) < ((p ^ Nat.log p (X - 1) : ℕ) : ℝ) := by
                      exact_mod_cast Nat.pow_pos hpr.pos
                    have hpow_le : ((p ^ Nat.log p (X - 1) : ℕ) : ℝ) ≤ ((X - 1 : ℕ) : ℝ) := by
                      exact_mod_cast Nat.pow_log_le_self p hX1_ne
                    exact Real.log_le_log hpow_pos hpow_le
      _ = (q.primeFactors.card : ℝ) * Real.log ((X - 1 : ℕ) : ℝ) := by
            rw [sum_const, nsmul_eq_mul]

/-- Pointwise exponential-sum discrepancy between `oddVonMangoldt` and its local Hardy–Littlewood
model on the major arc `(q, a, h)`. -/
def oddMajorArcPointError (M X q a : ℕ) (h : ℤ) : ℂ :=
  expSum M X oddVonMangoldt (majorArcFreq M (q, a, h)) - majorArcLocalModel M X q h

/-- **Quantitative Major-Arc Approximation Theorem**: when `Q₀ ≠ 0`, `Q₀ ∣ M`,
`Q₀ * (2 * H + 1) ≤ M`, and `‖oddMajorArcPointError M X q a h‖ ≤ ε` (`0 ≤ ε`) across all
`(q, a, h) ∈ majorArcTriples Q₀ H`, the true `oddVonMangoldt` major-arc main term on
`concreteMajorArcs M Q₀ H` approximates `𝔖_{Q₀}(N) · ℐ_arch(M, X, H, N)` within
`(|majorArcTriples Q₀ H| / M) * ε * (ε + 2 X)`. -/
theorem abs_arcMainTerm_sub_singularSeries_mul_archimedean_le {M X Q₀ H N : ℕ}
    (hQ : Q₀ ≠ 0) (hdvdM : Q₀ ∣ M) (hsep : Q₀ * (2 * H + 1) ≤ M)
    {ε : ℝ} (hε : 0 ≤ ε)
    (herr : ∀ t ∈ majorArcTriples Q₀ H, ‖oddMajorArcPointError M X t.1 t.2.1 t.2.2‖ ≤ ε) :
    |arcMainTerm M X oddVonMangoldt (concreteMajorArcs M Q₀ H) N -
        truncatedSingularSeries Q₀ N * archimedeanKernelIntegral M X H N| ≤
      ((majorArcTriples Q₀ H).card : ℝ) / (M : ℝ) * (ε * (ε + 2 * (X : ℝ))) := by
  have hQ_pos : 0 < Q₀ := Nat.pos_of_ne_zero hQ
  have hM_pos : 0 < M := lt_of_lt_of_le (Nat.mul_pos hQ_pos (by omega)) hsep
  have hMR_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM_pos
  rw [← majorArcModelMainTerm_eq_singularSeries_mul_archimedean hM_pos hQ hdvdM]
  unfold arcMainTerm arcComplexSum majorArcModelMainTerm
  unfold concreteMajorArcs
  rw [sum_image (majorArcFreq_injOn hQ hdvdM hsep), ← Complex.sub_re, ← mul_sub, ← sum_sub_distrib]
  have hmodel_norm : ∀ t ∈ majorArcTriples Q₀ H, ‖majorArcLocalModel M X t.1 t.2.2‖ ≤ (X : ℝ) := by
    intro t ht
    rcases mem_majorArcTriples.mp ht with ⟨hq_mem, _, _⟩
    rcases mem_filter.mp hq_mem with ⟨hq_div, hsq⟩
    have hq_pos : 0 < t.1 := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hq_div).1 hQ_pos
    unfold majorArcLocalModel
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div]
    have hc1_abs : |ramanujanSum t.1 1| = 1 := by
      have hsq1 := ramanujanSum_one_sq_of_squarefree hsq
      have habs_sq : |ramanujanSum t.1 1| ^ 2 = 1 ^ 2 := by rw [sq_abs, hsq1, one_pow]
      nlinarith [abs_nonneg (ramanujanSum t.1 1)]
    have htot_ge1 : (1 : ℝ) ≤ (t.1.totient : ℝ) := by
      exact_mod_cast (Nat.totient_pos.mpr hq_pos)
    have hcoef_le1 : |ramanujanSum t.1 1| / |(t.1.totient : ℝ)| ≤ 1 := by
      rw [hc1_abs, abs_of_pos (lt_of_lt_of_le zero_lt_one htot_ge1)]
      exact div_le_one_of_le₀ htot_ge1 (by positivity)
    have hflat_le : ‖flatExpSum M X t.2.2‖ ≤ (X : ℝ) := by
      unfold flatExpSum
      calc
        ‖∑ n ∈ Icc 1 (X - 1), eChar M (t.2.2 * (n : ℤ))‖
            ≤ ∑ n ∈ Icc 1 (X - 1), ‖eChar M (t.2.2 * (n : ℤ))‖ := norm_sum_le _ _
        _ = ((X - 1 : ℕ) : ℝ) := by
              simp_rw [norm_eChar]
              rw [sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]
              simp
        _ ≤ (X : ℝ) := by exact_mod_cast Nat.sub_le X 1
    calc
      (|ramanujanSum t.1 1| / |(t.1.totient : ℝ)|) * ‖flatExpSum M X t.2.2‖
          ≤ 1 * (X : ℝ) := mul_le_mul hcoef_le1 hflat_le (norm_nonneg _) zero_le_one
      _ = (X : ℝ) := one_mul _
  calc
    |((1 / (M : ℂ)) * ∑ t ∈ majorArcTriples Q₀ H,
        ((expSum M X oddVonMangoldt (majorArcFreq M t)) ^ 2 *
            eChar M (-((majorArcFreq M t : ℤ) * (N : ℤ))) -
          (majorArcLocalModel M X t.1 t.2.2) ^ 2 *
            eChar M (-((majorArcFreq M t : ℤ) * (N : ℤ))))).re|
        ≤ ‖(1 / (M : ℂ)) * ∑ t ∈ majorArcTriples Q₀ H,
            ((expSum M X oddVonMangoldt (majorArcFreq M t)) ^ 2 -
              (majorArcLocalModel M X t.1 t.2.2) ^ 2) *
              eChar M (-((majorArcFreq M t : ℤ) * (N : ℤ)))‖ := by
          have hsub_mul :
              (∑ t ∈ majorArcTriples Q₀ H,
                ((expSum M X oddVonMangoldt (majorArcFreq M t)) ^ 2 *
                    eChar M (-((majorArcFreq M t : ℤ) * (N : ℤ))) -
                  (majorArcLocalModel M X t.1 t.2.2) ^ 2 *
                    eChar M (-((majorArcFreq M t : ℤ) * (N : ℤ))))) =
              ∑ t ∈ majorArcTriples Q₀ H,
                ((expSum M X oddVonMangoldt (majorArcFreq M t)) ^ 2 -
                  (majorArcLocalModel M X t.1 t.2.2) ^ 2) *
                  eChar M (-((majorArcFreq M t : ℤ) * (N : ℤ))) :=
            sum_congr rfl fun _ _ => (sub_mul _ _ _).symm
          rw [hsub_mul]
          exact Complex.abs_re_le_norm _
    _ ≤ (1 / (M : ℝ)) * ∑ t ∈ majorArcTriples Q₀ H, (ε * (ε + 2 * (X : ℝ))) := by
          rw [norm_mul, norm_div, norm_one, Complex.norm_natCast]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          refine (norm_sum_le _ _).trans (sum_le_sum fun t ht => ?_)
          rw [norm_mul, norm_eChar, mul_one]
          set E := oddMajorArcPointError M X t.1 t.2.1 t.2.2
          set L := majorArcLocalModel M X t.1 t.2.2
          have hexp_eq : expSum M X oddVonMangoldt (majorArcFreq M t) = L + E := by
            dsimp [E, L, oddMajorArcPointError]; ring
          have hdiff_sq : (L + E) ^ 2 - L ^ 2 = E * (E + 2 * L) := by ring
          rw [hexp_eq, hdiff_sq, norm_mul]
          have hE_le : ‖E‖ ≤ ε := herr t ht
          have hL_le : ‖L‖ ≤ (X : ℝ) := hmodel_norm t ht
          have hsum_le : ‖E + 2 * L‖ ≤ ε + 2 * (X : ℝ) := by
            calc
              ‖E + 2 * L‖ ≤ ‖E‖ + ‖2 * L‖ := norm_add_le _ _
              _ = ‖E‖ + 2 * ‖L‖ := by rw [norm_mul, Complex.norm_ofNat]
              _ ≤ ε + 2 * (X : ℝ) := by linarith
          exact mul_le_mul hE_le hsum_le (norm_nonneg _) hε
    _ = ((majorArcTriples Q₀ H).card : ℝ) / (M : ℝ) * (ε * (ε + 2 * (X : ℝ))) := by
          rw [sum_const, nsmul_eq_mul]
          ring

/-- **Concrete $5/4$ Singular-Series Major-Arc Lower Bound for `oddVonMangoldt`**:
for every nonzero even `Q₀ ∣ M`, `1 ≤ H`, `Q₀ * (2 * H + 1) ≤ M`, `1 ≤ X`, `2 * X ≤ M`, and even
target `2 * m ∈ Icc 1 X` with `M / (2 H) ≤ 2 * m - 1`, if `‖oddMajorArcPointError‖ ≤ ε` (`0 ≤ ε`)
across `majorArcTriples Q₀ H`, then
`arcMainTerm M X oddVonMangoldt (concreteMajorArcs M Q₀ H) (2 * m) ≥
  (5 / 4) * ((2 * m - 1) - M / (2 H)) - (|majorArcTriples Q₀ H| / M) * ε * (ε + 2 X)`. -/
theorem arcMainTerm_concreteMajorArcs_two_mul_ge {M X Q₀ H m : ℕ}
    (hX : 1 ≤ X) (hMX : 2 * X ≤ M) (hQ : Q₀ ≠ 0) (hQ_even : 2 ∣ Q₀)
    (hdvdM : Q₀ ∣ M) (hH : 1 ≤ H) (hsep : Q₀ * (2 * H + 1) ≤ M)
    (hmI : 2 * m ∈ Icc 1 X)
    (harch_nn : (M : ℝ) / (2 * (H : ℝ)) ≤ ((2 * m - 1 : ℕ) : ℝ))
    {ε : ℝ} (hε : 0 ≤ ε)
    (herr : ∀ t ∈ majorArcTriples Q₀ H, ‖oddMajorArcPointError M X t.1 t.2.1 t.2.2‖ ≤ ε) :
    (5 / 4 : ℝ) * (((2 * m - 1 : ℕ) : ℝ) - (M : ℝ) / (2 * (H : ℝ))) -
        ((majorArcTriples Q₀ H).card : ℝ) / (M : ℝ) * (ε * (ε + 2 * (X : ℝ))) ≤
      arcMainTerm M X oddVonMangoldt (concreteMajorArcs M Q₀ H) (2 * m) := by
  have hHM : 2 * H + 1 ≤ M := by
    have h1 : 1 * (2 * H + 1) ≤ Q₀ * (2 * H + 1) :=
      Nat.mul_le_mul_right _ (Nat.pos_of_ne_zero hQ)
    omega
  have harch := archimedeanKernelIntegral_ge hX hMX hH hHM hmI
  have hss := five_fourths_le_truncatedSingularSeries_two_mul hQ hQ_even m
  have hlow_nn : 0 ≤ ((2 * m - 1 : ℕ) : ℝ) - (M : ℝ) / (2 * (H : ℝ)) := by linarith
  have hprod_ge :
      (5 / 4 : ℝ) * (((2 * m - 1 : ℕ) : ℝ) - (M : ℝ) / (2 * (H : ℝ))) ≤
        truncatedSingularSeries Q₀ (2 * m) * archimedeanKernelIntegral M X H (2 * m) :=
    mul_le_mul hss harch hlow_nn (by linarith)
  have habs := abs_arcMainTerm_sub_singularSeries_mul_archimedean_le
    (N := 2 * m) hQ hdvdM hsep hε herr
  have hleft := (abs_le.mp habs).1
  linarith

/-- **Explicit Dyadic `hmaj` Discharge Theorem**: on the dyadic window `N ∈ Ioc (X / 2) X` (`N ≥ 6`
even), every target satisfies `(N - 1) ≥ X / 2`, so `arcMainTerm_concreteMajorArcs_two_mul_ge`
discharges `hmaj` for `concreteMajorArcs M Q₀ H` with margin `μ` whenever
`M / (2 H) ≤ (X / 2 : ℕ)` and
`μ + 2 * (Nat.log 3 (X - 1)) * ψ(Nat.sqrt (X - 1)) * log(X - 9) +
  (|majorArcTriples Q₀ H| / M) * ε * (ε + 2 X) ≤ (5 / 4) * ((X / 2 : ℕ) - M / (2 H))`. -/
theorem hmaj_dyadic_of_majorArcPointError {M X Q₀ H : ℕ}
    (hX : 10 ≤ X) (hMX : 2 * X ≤ M) (hQ : Q₀ ≠ 0) (hQ_even : 2 ∣ Q₀)
    (hdvdM : Q₀ ∣ M) (hH : 1 ≤ H) (hsep : Q₀ * (2 * H + 1) ≤ M)
    (hwidth : (M : ℝ) / (2 * (H : ℝ)) ≤ ((X / 2 : ℕ) : ℝ))
    {ε μ : ℝ} (hε : 0 ≤ ε)
    (herr : ∀ t ∈ majorArcTriples Q₀ H, ‖oddMajorArcPointError M X t.1 t.2.1 t.2.2‖ ≤ ε)
    (hmargin :
      μ + 2 * (Nat.log 3 (X - 1) : ℝ) * Chebyshev.psi ((Nat.sqrt (X - 1) : ℕ) : ℝ) *
            Real.log ((X - 9 : ℕ) : ℝ) +
          ((majorArcTriples Q₀ H).card : ℝ) / (M : ℝ) * (ε * (ε + 2 * (X : ℝ))) ≤
        (5 / 4 : ℝ) * (((X / 2 : ℕ) : ℝ) - (M : ℝ) / (2 * (H : ℝ)))) :
    ∀ N ∈ Ioc (X / 2) X, 6 ≤ N → Even N →
      μ + 2 * oddProperPrimePowSum N * Real.log ((N - 9 : ℕ) : ℝ) ≤
        arcMainTerm M X oddVonMangoldt (concreteMajorArcs M Q₀ H) N := by
  intro N hNIoc hN6 hEven
  rcases mem_Ioc.mp hNIoc with ⟨hgt_half, hleX⟩
  rcases hEven with ⟨m, hm_add⟩
  have hN2m : N = 2 * m := by omega
  have hmI : 2 * m ∈ Icc 1 X := mem_Icc.mpr ⟨by omega, by omega⟩
  have hNm1_ge : ((X / 2 : ℕ) : ℝ) ≤ ((2 * m - 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : X / 2 ≤ 2 * m - 1)
  have harch_nn : (M : ℝ) / (2 * (H : ℝ)) ≤ ((2 * m - 1 : ℕ) : ℝ) := hwidth.trans hNm1_ge
  have hmaj_2m := arcMainTerm_concreteMajorArcs_two_mul_ge
    (by omega : 1 ≤ X) hMX hQ hQ_even hdvdM hH hsep hmI harch_nn hε herr
  -- Bound `oddProperPrimePowSum N * log(N - 9)` monotonically by its value at `X`.
  have hpp_N : oddProperPrimePowSum N ≤
      (Nat.log 3 (X - 1) : ℝ) * Chebyshev.psi ((Nat.sqrt (X - 1) : ℕ) : ℝ) := by
    calc
      oddProperPrimePowSum N
          ≤ (Nat.log 3 (N - 1) : ℝ) * Chebyshev.psi ((Nat.sqrt (N - 1) : ℕ) : ℝ) :=
            oddProperPrimePowSum_le_natLog_three_mul_psi_sqrt N
      _ ≤ (Nat.log 3 (X - 1) : ℝ) * Chebyshev.psi ((Nat.sqrt (X - 1) : ℕ) : ℝ) := by
            have hl : (Nat.log 3 (N - 1) : ℝ) ≤ (Nat.log 3 (X - 1) : ℝ) := by
              exact_mod_cast Nat.log_mono_right (by omega : N - 1 ≤ X - 1)
            have hs : Nat.sqrt (N - 1) ≤ Nat.sqrt (X - 1) :=
              Nat.sqrt_le_sqrt (by omega)
            have hpsi_mono : Chebyshev.psi ((Nat.sqrt (N - 1) : ℕ) : ℝ) ≤
                Chebyshev.psi ((Nat.sqrt (X - 1) : ℕ) : ℝ) := by
              rw [Chebyshev.psi_eq_sum_Icc, Chebyshev.psi_eq_sum_Icc,
                Nat.floor_natCast, Nat.floor_natCast]
              exact sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right hs)
                (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
            have hpsi_nn : 0 ≤ Chebyshev.psi ((Nat.sqrt (N - 1) : ℕ) : ℝ) := by
              rw [Chebyshev.psi_eq_sum_Icc, Nat.floor_natCast]
              exact sum_nonneg fun _ _ => ArithmeticFunction.vonMangoldt_nonneg
            exact mul_le_mul hl hpsi_mono hpsi_nn (by positivity)
  have hpp_nn : 0 ≤ oddProperPrimePowSum N := by
    unfold oddProperPrimePowSum
    exact sum_nonneg fun _ _ => ArithmeticFunction.vonMangoldt_nonneg
  have hlog_mono : Real.log ((N - 9 : ℕ) : ℝ) ≤ Real.log ((X - 9 : ℕ) : ℝ) := by
    by_cases hN10 : N ≤ 9
    · have h0 : N - 9 = 0 := by omega
      rw [h0, Nat.cast_zero, Real.log_zero]
      exact Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ X - 9))
    · exact Real.log_le_log (by exact_mod_cast (by omega : 1 ≤ N - 9))
        (by exact_mod_cast (by omega : N - 9 ≤ X - 9))
  have hlogX_nn : 0 ≤ Real.log ((X - 9 : ℕ) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ X - 9))
  have hthresh_le : oddProperPrimePowSum N * Real.log ((N - 9 : ℕ) : ℝ) ≤
      (Nat.log 3 (X - 1) : ℝ) * Chebyshev.psi ((Nat.sqrt (X - 1) : ℕ) : ℝ) *
        Real.log ((X - 9 : ℕ) : ℝ) := by
    calc
      oddProperPrimePowSum N * Real.log ((N - 9 : ℕ) : ℝ)
          ≤ oddProperPrimePowSum N * Real.log ((X - 9 : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_left hlog_mono hpp_nn
      _ ≤ (Nat.log 3 (X - 1) : ℝ) * Chebyshev.psi ((Nat.sqrt (X - 1) : ℕ) : ℝ) *
            Real.log ((X - 9 : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_right hpp_N hlogX_nn
  rw [hN2m] at hthresh_le ⊢
  linarith

end TruthMines.GoldbachConjecture
