import TruthMines.NavierStokes3DOrbitAndAPosteriori.OctahedralFourierLatticeAndSphericalConjecture
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.Log

/-!
# Face-Patch Shell-Window Refutation and Sharp Symmetrized Orbit-Stretching Bounds

This module resolves three coupled open problems and methodological barriers in Oleg Kiriukhin's
orbit-level Fourier–Galerkin Navier–Stokes program
(*"Orbit-Level Stretching in Cubic Fourier–Galerkin Navier–Stokes: Sharp Incidence, Spectral Decay,
and a Continuation Criterion"*, `arXiv:2603.23293v1`, March 24, 2026; and *"Orbit-Level Transfer
Matrix for the 3D Fourier–Galerkin Navier–Stokes System on the Periodic Torus"*,
`arXiv:2604.12188v1`, April 14, 2026):

1. **Refutation of the Linear `O(N H)` Face-Patch Shell-Window Claim (`arXiv:2604.12188v1`
   Definition 4.2, Lemma 4.7 & Remark 4.8; `arXiv:2603.23293v1` §3.7 & Proposition 3.12)**:
   For a target wavevector `k ∈ Λ_N^cube`, signed boundary face `f = (j, σ)` of `B(k)`, and dyadic
   height scale `1 ≤ H ≤ N`, let `A_{r, f, H}(k)` be Kiriukhin's verbatim normalized face patch
   (`arXiv:2604.12188v1` Definition 4.2) and
   `R_{f, H}(k) := {r ∈ R_N : A_{r, f, H}(k) ≠ ∅}` the set of active shell radii.
   While `arXiv:2603.23293v1` (Proposition 3.12) asserted `#R_{f, H}(k) ≤ C (N H + 1)` by invoking
   Lemma A.4 and `arXiv:2604.12188v1` (Lemma 4.7 & Remark 4.8) retreated to `C N² H` while asking
   whether an `O(N H)` bound holds, we prove an elementary difference-of-squares / `gcd` divisor
   lower bound on two-squares value diversity showing that at `k₀ = (0, 0, 1)`, `f₀ = (0, +1)`,
   and `H = 1`,
   `(N - 1)² ≤ 5 (⌊log₂(2(N - 1))⌋ + 1)² · #R_{f₀, 1}(k₀)` for every `N ≥ 2`
   (`activePatchShellRadii_superlinear_lower_bound`), strictly refuting any `C (N H + 1)` bound
   (`not_exists_linear_patchShellRadii_bound`).

2. **Exact Leray-Depleted Uniform `s ≥ 1` Two-Sided Symmetrized Stretching Bounds
   (`arXiv:2604.12188v1` Theorem 6.5, Remarks 5.3, 6.4 & 6.6; `arXiv:2603.23293v1` Theorem 7.2 &
   Remark 5.9)**:
   Using the exact Fourier-side Leray projector `P(k) = I - (k ⊗ k) / |k|²` and incompressibility
   `k · û_k = 0`, we establish the triad depletion identity
   `conj(û_k) · P(k)[q (û_p · û_q)] = (conj(û_k) · q)(û_p · û_q) = -(conj(û_k) · p)(û_p · û_q)`
   for `q = k - p`, giving `|t(k, p, q)| ≤ 2 (|k| |û_k|)(|p| |û_p|)(|q| |û_q|)`. Combined with
   `ℓ²` convolution AM-GM and our sharp minimum orbit-size theorem `6 ≤ |α| ≤ 48`, this proves that
   for **every** `O_h`-invariant finite truncation `D ⊂ ℤ³ \ {0}` (including both `Λ_N^cube` and
   `Λ_N^sph`), **every** `s ≥ 1`, and **every** divergence-free `u` with `‖u‖_{H^s} ≤ M`:
   * Raw row-sum bound: `‖M_D(u)‖_∞ ≤ 2 M³`,
   * Raw column-sum bound: `‖M_D(u)^T‖_∞ ≤ (7 / 3) M³` (closing `arXiv:2604.12188v1` Remarks 5.3 & 6.6),
   * Symmetrized stretching bound: `ρ(V_D(u)) ≤ ‖V_D(u)‖_∞ ≤ (13 / 6) M³` uniformly in `N` and `s`
     (lowering the uniform Sobolev threshold by a full derivative from `s > 2` to `s = 1`, removing
     the `s < 3` singular-integral restriction of Remark 6.4, and settling the open deterministic
     worst-case spectral-radius problem `sup_u ρ(V_N(u))` on the unit-enstrophy sphere
     `(1 / 2) ∑ |k|² |û_k|² = 1` of `arXiv:2603.23293v1` Remark 5.9).

3. **Sharp `Θ(M³ N^(3 - 3s))` Deterministic Scaling for `0 ≤ s ≤ 1` and the Exact Onsager `s = 1/3`
   Orbit-Subcriticality Threshold**:
   For `0 ≤ s ≤ 1` on `Λ_N^cube` (`N ≥ 2`), we prove both the upper bound
   `ρ(V_N(u)) ≤ ‖V_N(u)‖_∞ ≤ (52 / 3) M³ N^(3 - 3s)` and a matching lower bound via an explicit
   6-mode divergence-free, Hermitian reality-symmetric velocity field supported on the three
   pairwise disjoint orbits `O_h · (N, 0, 0)`, `O_h · (N - 1, 0, 0)`, `O_h · (N, N - 1, 0)`
   achieving `‖u‖_{H^s} ≤ M` and `‖V_N(u)‖_∞ ≥ ρ(V_N(u)) ≥ (1 / 21000) M³ N^(3 - 3s)`. Consequently,
   the deterministic worst-case critical threshold ratio `sup_{‖u‖_{H^s} ≤ M} ν_c*(N; u)` satisfies
   `Θ(M³ N^(1 - 3s))`, decaying to `0` as `N → ∞` if and only if `s > 1 / 3` (improving
   `arXiv:2603.23293v1` Theorem 7.2 from `s > 3 / 2` down to the exact Onsager exponent `s > 1 / 3`).
-/

set_option autoImplicit false

open scoped BigOperators

namespace TruthMines.NavierStokes3DOrbitAndAPosteriori

private theorem if_true_eq {α : Type*} {p : Prop} [Decidable p] (hp : p) (a b : α) :
    (if p then a else b) = a := by simp [hp]

private theorem if_false_eq {α : Type*} {p : Prop} [Decidable p] (hp : ¬ p) (a b : α) :
    (if p then a else b) = b := by simp [hp]

/-! ## Part 1: Elementary Two-Squares Value Diversity & Face-Patch Shell-Window Refutation -/

/-- Ordered pairs `(n, c) ∈ {1, ..., K}²` such that `c ∣ n`. -/
def boundedDivisorPairs (K : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.Icc 1 K ×ˢ Finset.Icc 1 K).filter (fun nc => nc.2 ∣ nc.1)

private theorem card_multiples_in_Icc_le (K c : ℕ) :
    ((Finset.Icc 1 K).filter (fun n => c ∣ n)).card ≤ K / c := by
  by_cases hc : c = 0
  · subst hc
    have hemp : (Finset.Icc 1 K).filter (fun n => 0 ∣ n) = ∅ := by
      ext n
      simp only [Finset.mem_filter, Finset.mem_Icc, zero_dvd_iff, Finset.notMem_empty, iff_false]
      omega
    rw [hemp]; simp
  · have hc_pos : 0 < c := Nat.pos_of_ne_zero hc
    have hinj : ∀ n₁ ∈ (Finset.Icc 1 K).filter (fun n => c ∣ n),
        ∀ n₂ ∈ (Finset.Icc 1 K).filter (fun n => c ∣ n),
        n₁ / c = n₂ / c → n₁ = n₂ := by
      intro n₁ hn₁ n₂ hn₂ heq
      have hd₁ : c ∣ n₁ := (Finset.mem_filter.mp hn₁).2
      have hd₂ : c ∣ n₂ := (Finset.mem_filter.mp hn₂).2
      rw [← Nat.mul_div_cancel' hd₁, heq, Nat.mul_div_cancel' hd₂]
    have hmaps : ∀ n ∈ (Finset.Icc 1 K).filter (fun n => c ∣ n),
        n / c ∈ Finset.Icc 1 (K / c) := by
      intro n hn
      rcases Finset.mem_filter.mp hn with ⟨hn_icc, hdvd⟩
      rcases Finset.mem_Icc.mp hn_icc with ⟨h1, hK⟩
      rw [Finset.mem_Icc]
      refine ⟨?_, Nat.div_le_div_right hK⟩
      rcases hdvd with ⟨q, rfl⟩
      rw [Nat.mul_div_right q hc_pos]
      by_contra hq0
      have : q = 0 := by omega
      subst this
      omega
    calc
      ((Finset.Icc 1 K).filter (fun n => c ∣ n)).card
          = (((Finset.Icc 1 K).filter (fun n => c ∣ n)).image (fun n => n / c)).card :=
            (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.Icc 1 (K / c)).card :=
            Finset.card_le_card (Finset.image_subset_iff.mpr hmaps)
      _ = K / c := by simp

private theorem div_le_two_mul_half_div_succ (K c : ℕ) :
    K / c ≤ 2 * ((K / 2) / c) + 1 := by
  by_cases hc : c = 0
  · subst hc; simp
  · have hc_pos : 0 < c := Nat.pos_of_ne_zero hc
    let q := (K / 2) / c
    have hmod : K / 2 < c * (q + 1) := by
      dsimp [q]
      exact Nat.lt_mul_div_succ (K / 2) hc_pos
    have hK_lt : K < c * (2 * q + 2) := by
      have h1 : K ≤ 2 * (K / 2) + 1 := by omega
      have h2 : K / 2 + 1 ≤ c * q + c := by linarith
      nlinarith
    have hlt : K / c < 2 * q + 2 := (Nat.div_lt_iff_lt_mul hc_pos).mpr (by linarith)
    omega

private theorem sum_div_Icc_le_of_lt_two_pow :
    ∀ L : ℕ, ∀ K : ℕ, K < 2 ^ L → (∑ c ∈ Finset.Icc 1 K, (K / c)) ≤ K * L
  | 0, K, hK => by
      have hK0 : K = 0 := by omega
      subst hK0
      simp
  | L + 1, K, hK => by
      let m := K / 2
      have hm_lt : m < 2 ^ L := by
        dsimp [m]
        have : 2 ^ (L + 1) = 2 ^ L * 2 := by ring
        omega
      have hdisj : Disjoint (Finset.Icc 1 m) (Finset.Icc (m + 1) K) := by
        rw [Finset.disjoint_left]
        intro c hc1 hc2
        rw [Finset.mem_Icc] at hc1 hc2
        omega
      have hunion : Finset.Icc 1 K = Finset.Icc 1 m ∪ Finset.Icc (m + 1) K := by
        ext c
        simp only [Finset.mem_union, Finset.mem_Icc]
        omega
      have hlow : (∑ c ∈ Finset.Icc 1 m, (K / c)) ≤ 2 * (m * L) + m := by
        calc
          (∑ c ∈ Finset.Icc 1 m, (K / c))
              ≤ ∑ c ∈ Finset.Icc 1 m, (2 * (m / c) + 1) :=
                Finset.sum_le_sum (fun c _ => div_le_two_mul_half_div_succ K c)
          _ = 2 * (∑ c ∈ Finset.Icc 1 m, (m / c)) + (Finset.Icc 1 m).card := by
                rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, smul_eq_mul,
                  mul_one]
          _ ≤ 2 * (m * L) + m := by
                have hih := sum_div_Icc_le_of_lt_two_pow L m hm_lt
                have hcard : (Finset.Icc 1 m).card = m := by simp
                omega
      have hhigh : (∑ c ∈ Finset.Icc (m + 1) K, (K / c)) ≤ K - m := by
        calc
          (∑ c ∈ Finset.Icc (m + 1) K, (K / c))
              ≤ ∑ _c ∈ Finset.Icc (m + 1) K, 1 := by
                refine Finset.sum_le_sum fun c hc => ?_
                rcases Finset.mem_Icc.mp hc with ⟨hcm, _⟩
                have hc_pos : 0 < c := by omega
                have hlt2 : K < c * 2 := by dsimp [m] at hcm; omega
                have : K / c < 2 := (Nat.div_lt_iff_lt_mul hc_pos).mpr (by linarith)
                omega
          _ = K - m := by
                rw [Finset.sum_const, smul_eq_mul, mul_one, Nat.card_Icc]
                omega
      rw [hunion, Finset.sum_union hdisj]
      have h2m : 2 * m ≤ K := Nat.mul_div_le K 2
      have hm_le : m ≤ K := Nat.div_le_self K 2
      have hmulL : 2 * (m * L) ≤ K * L := by
        calc 2 * (m * L) = (2 * m) * L := by ring
        _ ≤ K * L := Nat.mul_le_mul_right L h2m
      have hKL : K * (L + 1) = K * L + K := by ring
      omega

/-- Elementary harmonic-divisor sum bound: `#{(n, c) ∈ [1, K]² : c ∣ n} ≤ K (⌊log₂ K⌋ + 1)`. -/
theorem card_boundedDivisorPairs_le (K : ℕ) :
    (boundedDivisorPairs K).card ≤ K * (Nat.log 2 K + 1) := by
  have hlt : K < 2 ^ (Nat.log 2 K + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) K
  have hfib : (boundedDivisorPairs K).card =
      ∑ c ∈ Finset.Icc 1 K, ((Finset.Icc 1 K).filter (fun n => c ∣ n)).card := by
    dsimp [boundedDivisorPairs]
    rw [Finset.card_filter, Finset.sum_product_right]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.card_filter]
  rw [hfib]
  calc
    (∑ c ∈ Finset.Icc 1 K, ((Finset.Icc 1 K).filter (fun n => c ∣ n)).card)
        ≤ ∑ c ∈ Finset.Icc 1 K, (K / c) :=
          Finset.sum_le_sum (fun c _ => card_multiples_in_Icc_le K c)
    _ ≤ K * (Nat.log 2 K + 1) := sum_div_Icc_le_of_lt_two_pow (Nat.log 2 K + 1) K hlt

/-- **Elementary Difference-of-Squares / GCD Two-Squares Value Diversity Lower Bound**:
For every `M ≥ 1`, the set of sums of two squares `{a² + b² : 1 ≤ a, b ≤ M}` has cardinality
at least `M² / (5 (⌊log₂(2M)⌋ + 1)²)`. -/
theorem two_squares_diversity_lower_bound {M : ℕ} (hM : 1 ≤ M) :
    M ^ 2 ≤
      5 * (Nat.log 2 (2 * M) + 1) ^ 2 *
        ((Finset.Icc 1 M ×ˢ Finset.Icc 1 M).image (fun ab => ab.1 ^ 2 + ab.2 ^ 2)).card := by
  let P : Finset (ℕ × ℕ) := Finset.Icc 1 M ×ˢ Finset.Icc 1 M
  let f : ℕ × ℕ → ℕ := fun ab => ab.1 ^ 2 + ab.2 ^ 2
  let Img : Finset ℕ := P.image f
  let Q : Finset ((ℕ × ℕ) × (ℕ × ℕ)) := (P ×ˢ P).filter (fun pq => f pq.1 = f pq.2)
  let Qeq : Finset ((ℕ × ℕ) × (ℕ × ℕ)) := Q.filter (fun pq => pq.1.1 = pq.2.1)
  let Qgt : Finset ((ℕ × ℕ) × (ℕ × ℕ)) := Q.filter (fun pq => pq.2.1 < pq.1.1)
  let Qlt : Finset ((ℕ × ℕ) × (ℕ × ℕ)) := Q.filter (fun pq => pq.1.1 < pq.2.1)
  have hcardP : P.card = M ^ 2 := by
    dsimp [P]
    rw [Finset.card_product, Nat.card_Icc]
    have : M + 1 - 1 = M := by omega
    rw [this, sq]
  have hQ_sub : Q ⊆ Qeq ∪ (Qgt ∪ Qlt) := by
    intro pq hpq
    simp only [Qeq, Qgt, Qlt, Finset.mem_union, Finset.mem_filter]
    rcases lt_trichotomy pq.1.1 pq.2.1 with hlt | heq | hgt
    · right; right; exact ⟨hpq, hlt⟩
    · left; exact ⟨hpq, heq⟩
    · right; left; exact ⟨hpq, hgt⟩
  have hQeq_le : Qeq.card ≤ M ^ 2 := by
    have hinj : ∀ pq₁ ∈ Qeq, ∀ pq₂ ∈ Qeq, pq₁.1 = pq₂.1 → pq₁ = pq₂ := by
      rintro ⟨⟨a₁, b₁⟩, ⟨a₂, b₂⟩⟩ h₁ ⟨⟨a₁', b₁'⟩, ⟨a₂', b₂'⟩⟩ h₂ hfst
      dsimp at hfst
      rcases Prod.mk.inj hfst with ⟨rfl, rfl⟩
      rcases Finset.mem_filter.mp h₁ with ⟨hQ₁, haeq₁⟩
      rcases Finset.mem_filter.mp h₂ with ⟨hQ₂, haeq₂⟩
      dsimp at haeq₁ haeq₂
      subst haeq₁; subst haeq₂
      have hf₁ := (Finset.mem_filter.mp hQ₁).2
      have hf₂ := (Finset.mem_filter.mp hQ₂).2
      dsimp [f] at hf₁ hf₂
      have hb₁ : b₁ ^ 2 = b₂ ^ 2 := by omega
      have hb₂ : b₁ ^ 2 = b₂' ^ 2 := by omega
      have heq_b₂ : b₂ = b₁ := by nlinarith
      have heq_b₂' : b₂' = b₁ := by nlinarith
      subst heq_b₂; subst heq_b₂'
      rfl
    have hmaps : ∀ pq ∈ Qeq, pq.1 ∈ P := fun pq hpq =>
      (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hpq).1).1).1
    calc
      Qeq.card = (Qeq.image Prod.fst).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ P.card := Finset.card_le_card (Finset.image_subset_iff.mpr hmaps)
      _ = M ^ 2 := hcardP
  have hQlt_eq : Qlt.card = Qgt.card := by
    refine Finset.card_bij (fun pq _ => (pq.2, pq.1)) ?_ ?_ ?_
    · rintro ⟨p, q⟩ hpq
      rcases Finset.mem_filter.mp hpq with ⟨hQ, hlt⟩
      rcases Finset.mem_filter.mp hQ with ⟨hprod, hfeq⟩
      rcases Finset.mem_product.mp hprod with ⟨hp, hq⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hq, hp⟩, hfeq.symm⟩, hlt⟩
    · rintro ⟨p₁, q₁⟩ _ ⟨p₂, q₂⟩ _ h
      rcases Prod.mk.inj h with ⟨hq, hp⟩
      exact Prod.ext hp hq
    · rintro ⟨p, q⟩ hpq
      rcases Finset.mem_filter.mp hpq with ⟨hQ, hgt⟩
      rcases Finset.mem_filter.mp hQ with ⟨hprod, hfeq⟩
      rcases Finset.mem_product.mp hprod with ⟨hp, hq⟩
      exact ⟨(q, p),
        Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hq, hp⟩, hfeq.symm⟩, hgt⟩,
        rfl⟩
  let encode : (ℕ × ℕ) × (ℕ × ℕ) → (ℕ × ℕ) × (ℕ × ℕ) :=
    fun pq =>
      let a₁ := pq.1.1; let b₁ := pq.1.2; let a₂ := pq.2.1; let b₂ := pq.2.2
      let u := b₂ - b₁
      let v := b₂ + b₁
      let d := a₁ - a₂
      let g := Nat.gcd d u
      ((u, g), (v, d / g))
  have hQgt_le : Qgt.card ≤ (boundedDivisorPairs M).card * (boundedDivisorPairs (2 * M)).card := by
    have hkey : ∀ pq ∈ Qgt,
        pq.1.2 < pq.2.2 ∧
        (pq.1.1 - pq.2.1) * (pq.1.1 + pq.2.1) = (pq.2.2 - pq.1.2) * (pq.2.2 + pq.1.2) := by
      rintro ⟨⟨a₁, b₁⟩, ⟨a₂, b₂⟩⟩ hpq
      rcases Finset.mem_filter.mp hpq with ⟨hQ, hgt⟩
      rcases Finset.mem_filter.mp hQ with ⟨_, hfeq⟩
      dsimp [f] at hgt hfeq ⊢
      have hb_lt : b₁ < b₂ := by nlinarith
      refine ⟨hb_lt, ?_⟩
      zify [le_of_lt hgt, le_of_lt hb_lt] at hfeq ⊢
      linarith
    have hmaps : ∀ pq ∈ Qgt,
        encode pq ∈ boundedDivisorPairs M ×ˢ boundedDivisorPairs (2 * M) := by
      intro pq hpq
      rcases hkey pq hpq with ⟨hb_lt, hdiff_eq⟩
      rcases pq with ⟨⟨a₁, b₁⟩, ⟨a₂, b₂⟩⟩
      rcases Finset.mem_filter.mp hpq with ⟨hQ, ha_lt⟩
      rcases Finset.mem_product.mp (Finset.mem_filter.mp hQ).1 with ⟨hp₁, hp₂⟩
      rcases Finset.mem_product.mp hp₁ with ⟨ha₁, hb₁⟩
      rcases Finset.mem_product.mp hp₂ with ⟨ha₂, hb₂⟩
      rw [Finset.mem_Icc] at ha₁ hb₁ ha₂ hb₂
      dsimp at ha₁ hb₁ ha₂ hb₂ ha_lt hb_lt hdiff_eq
      let u := b₂ - b₁
      let v := b₂ + b₁
      let d := a₁ - a₂
      let e := a₁ + a₂
      let g := Nat.gcd d u
      have hu_pos : 0 < u := by omega
      have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right d hu_pos
      have hg_dvd_u : g ∣ u := Nat.gcd_dvd_right d u
      have hg_dvd_d : g ∣ d := Nat.gcd_dvd_left d u
      have hg_le_u : g ≤ u := Nat.le_of_dvd hu_pos hg_dvd_u
      let d' := d / g
      let u' := u / g
      have hd_eq : d' * g = d := Nat.div_mul_cancel hg_dvd_d
      have hu_eq : u' * g = u := Nat.div_mul_cancel hg_dvd_u
      have hgcd_one : Nat.gcd d' u' = 1 := by
        have hmul_gcd : Nat.gcd (d' * g) (u' * g) = Nat.gcd d' u' * g :=
          Nat.gcd_mul_right d' g u'
        rw [hd_eq, hu_eq] at hmul_gcd
        exact Nat.eq_of_mul_eq_mul_right hg_pos (by linarith : Nat.gcd d' u' * g = 1 * g)
      have hd_pos : 0 < d := by dsimp [d]; omega
      have hd'_pos : 0 < d' := by
        rcases Nat.eq_zero_or_pos d' with hd0 | hpos
        · exfalso; rw [hd0, zero_mul] at hd_eq; omega
        · exact hpos
      have hd'_dvd_v : d' ∣ v := by
        have hmul_cancel : d' * e = u' * v := by
          apply Nat.eq_of_mul_eq_mul_right hg_pos
          calc
            (d' * e) * g = (d' * g) * e := by ring
            _ = d * e := by rw [hd_eq]
            _ = u * v := hdiff_eq
            _ = (u' * g) * v := by rw [hu_eq]
            _ = (u' * v) * g := by ring
        have hd1 : d' ∣ d' * v := dvd_mul_right d' v
        have hd2 : d' ∣ u' * v := ⟨e, hmul_cancel.symm⟩
        have hd3 : d' ∣ Nat.gcd (d' * v) (u' * v) := Nat.dvd_gcd hd1 hd2
        rwa [Nat.gcd_mul_right, hgcd_one, one_mul] at hd3
      have hv_pos : 0 < v := by omega
      have hd'_le_v : d' ≤ v := Nat.le_of_dvd hv_pos hd'_dvd_v
      rw [Finset.mem_product]
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, hg_dvd_u⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, hd'_dvd_v⟩⟩
      · rw [Finset.mem_Icc]; dsimp [encode]; exact ⟨hu_pos, by omega⟩
      · rw [Finset.mem_Icc]; dsimp [encode]; exact ⟨hg_pos, hg_le_u.trans (by omega)⟩
      · rw [Finset.mem_Icc]; dsimp [encode]; exact ⟨hv_pos, by omega⟩
      · rw [Finset.mem_Icc]; dsimp [encode]; exact ⟨hd'_pos, hd'_le_v.trans (by omega)⟩
    have hinj : ∀ pq₁ ∈ Qgt, ∀ pq₂ ∈ Qgt, encode pq₁ = encode pq₂ → pq₁ = pq₂ := by
      intro pq₁ h₁ pq₂ h₂ henc
      rcases hkey pq₁ h₁ with ⟨hb₁_lt, hdiff₁⟩
      rcases hkey pq₂ h₂ with ⟨hb₂_lt, hdiff₂⟩
      rcases pq₁ with ⟨⟨a₁, b₁⟩, ⟨a₂, b₂⟩⟩
      rcases pq₂ with ⟨⟨a₁', b₁'⟩, ⟨a₂', b₂'⟩⟩
      have ha₁_lt : a₂ < a₁ := (Finset.mem_filter.mp h₁).2
      have ha₂_lt : a₂' < a₁' := (Finset.mem_filter.mp h₂).2
      dsimp [encode] at henc ha₁_lt ha₂_lt hb₁_lt hb₂_lt hdiff₁ hdiff₂
      rcases Prod.mk.inj henc with ⟨hug, hvq⟩
      rcases Prod.mk.inj hug with ⟨hu_eq, hg_eq⟩
      rcases Prod.mk.inj hvq with ⟨hv_eq, hq_eq⟩
      have hb_eq : b₁ = b₁' ∧ b₂ = b₂' := by omega
      rcases hb_eq with ⟨rfl, rfl⟩
      have hd_dvd₁ : Nat.gcd (a₁ - a₂) (b₂ - b₁) ∣ (a₁ - a₂) := Nat.gcd_dvd_left _ _
      have hd_dvd₂ : Nat.gcd (a₁' - a₂') (b₂ - b₁) ∣ (a₁' - a₂') := Nat.gcd_dvd_left _ _
      have hd_eq : a₁ - a₂ = a₁' - a₂' := by
        rw [← Nat.div_mul_cancel hd_dvd₁, ← Nat.div_mul_cancel hd_dvd₂, hq_eq, hg_eq]
      have hd_pos : 0 < a₁ - a₂ := by omega
      have he_eq : a₁ + a₂ = a₁' + a₂' := by
        apply Nat.eq_of_mul_eq_mul_left hd_pos
        calc (a₁ - a₂) * (a₁ + a₂) = (b₂ - b₁) * (b₂ + b₁) := hdiff₁
        _ = (a₁' - a₂') * (a₁' + a₂') := hdiff₂.symm
        _ = (a₁ - a₂) * (a₁' + a₂') := by rw [hd_eq]
      have ha_eq : a₁ = a₁' ∧ a₂ = a₂' := by omega
      rcases ha_eq with ⟨rfl, rfl⟩
      rfl
    calc
      Qgt.card = (Qgt.image encode).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (boundedDivisorPairs M ×ˢ boundedDivisorPairs (2 * M)).card :=
            Finset.card_le_card (Finset.image_subset_iff.mpr hmaps)
      _ = (boundedDivisorPairs M).card * (boundedDivisorPairs (2 * M)).card :=
            Finset.card_product _ _
  let L := Nat.log 2 (2 * M) + 1
  have hlog_mono : Nat.log 2 M + 1 ≤ L := by
    dsimp [L]
    exact Nat.add_le_add_right (Nat.log_mono_right (by omega)) 1
  have hBM : (boundedDivisorPairs M).card ≤ M * L :=
    (card_boundedDivisorPairs_le M).trans (Nat.mul_le_mul_left M hlog_mono)
  have hB2M : (boundedDivisorPairs (2 * M)).card ≤ 2 * M * L :=
    card_boundedDivisorPairs_le (2 * M)
  have hQgt_bound : Qgt.card ≤ 2 * M ^ 2 * L ^ 2 := by
    calc
      Qgt.card ≤ (boundedDivisorPairs M).card * (boundedDivisorPairs (2 * M)).card := hQgt_le
      _ ≤ (M * L) * (2 * M * L) := Nat.mul_le_mul hBM hB2M
      _ = 2 * M ^ 2 * L ^ 2 := by ring
  have hL_ge_one : 1 ≤ L ^ 2 := by
    have : 1 ≤ L := by dsimp [L]; omega
    nlinarith
  have hQ_bound : Q.card ≤ 5 * M ^ 2 * L ^ 2 := by
    calc
      Q.card ≤ (Qeq ∪ (Qgt ∪ Qlt)).card := Finset.card_le_card hQ_sub
      _ ≤ Qeq.card + (Qgt ∪ Qlt).card := Finset.card_union_le _ _
      _ ≤ Qeq.card + (Qgt.card + Qlt.card) := Nat.add_le_add_left (Finset.card_union_le _ _) _
      _ = Qeq.card + 2 * Qgt.card := by rw [hQlt_eq]; ring
      _ ≤ M ^ 2 * 1 + 2 * (2 * M ^ 2 * L ^ 2) := by linarith
      _ ≤ M ^ 2 * L ^ 2 + 4 * M ^ 2 * L ^ 2 := by nlinarith
      _ = 5 * M ^ 2 * L ^ 2 := by ring
  have hfib_sum : (∑ s ∈ Img, ((P.filter (fun ab => f ab = s)).card : ℝ)) = (P.card : ℝ) := by
    have hmaps : ∀ ab ∈ P, f ab ∈ Img := fun ab hab => Finset.mem_image_of_mem f hab
    have hfw := Finset.sum_fiberwise_of_maps_to hmaps (fun _ => (1 : ℝ))
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at hfw
    exact hfw
  have hfib_sq_sum :
      (∑ s ∈ Img, ((P.filter (fun ab => f ab = s)).card : ℝ) ^ 2) = (Q.card : ℝ) := by
    dsimp [Q]
    rw [Finset.card_filter, Nat.cast_sum, Finset.sum_product]
    dsimp only
    have hmaps : ∀ ab ∈ P, f ab ∈ Img := fun ab hab => Finset.mem_image_of_mem f hab
    rw [← Finset.sum_fiberwise_of_maps_to hmaps
      (fun ab => ∑ cd ∈ P, ((if f ab = f cd then 1 else 0 : ℕ) : ℝ))]
    refine Finset.sum_congr rfl fun s _ => ?_
    have hinner : ∀ ab ∈ P.filter (fun ab => f ab = s),
        (∑ cd ∈ P, ((if f ab = f cd then 1 else 0 : ℕ) : ℝ)) =
          ((P.filter (fun cd => f cd = s)).card : ℝ) := by
      intro ab hab
      have hfab : f ab = s := (Finset.mem_filter.mp hab).2
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun cd _ => ?_
      rw [hfab]
      by_cases hcs : s = f cd
      · simp [hcs]
      · have hcs' : f cd ≠ s := fun h => hcs h.symm
        simp [hcs, hcs']
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul, sq]
  have hcs_real : ((P.card : ℝ)) ^ 2 ≤ (Img.card : ℝ) * (Q.card : ℝ) := by
    let g : ℕ → ℝ := fun s => ((P.filter (fun ab => f ab = s)).card : ℝ) ^ 2
    have hsqrt_g : ∀ s ∈ Img, Real.sqrt (g s) = ((P.filter (fun ab => f ab = s)).card : ℝ) :=
      fun s _ => Real.sqrt_sq (Nat.cast_nonneg _)
    have hcs := sq_sum_sqrt_le_card_mul_sum Img g (fun s _ => sq_nonneg _)
    rw [Finset.sum_congr rfl hsqrt_g, hfib_sum, hfib_sq_sum] at hcs
    exact hcs
  have hcs_nat : (M ^ 2) ^ 2 ≤ Img.card * (5 * M ^ 2 * L ^ 2) := by
    have h1 : (P.card) ^ 2 ≤ Img.card * Q.card := by exact_mod_cast hcs_real
    rw [hcardP] at h1
    exact h1.trans (Nat.mul_le_mul_left Img.card hQ_bound)
  have hM2_pos : 0 < M ^ 2 := by positivity
  have hmul : M ^ 2 * M ^ 2 ≤ M ^ 2 * (5 * L ^ 2 * Img.card) := by
    calc
      M ^ 2 * M ^ 2 = (M ^ 2) ^ 2 := by ring
      _ ≤ Img.card * (5 * M ^ 2 * L ^ 2) := hcs_nat
      _ = M ^ 2 * (5 * L ^ 2 * Img.card) := by ring
  exact Nat.le_of_mul_le_mul_left hmul hM2_pos

/-! ### Kiriukhin's Verbatim Normalized Face Patches and Shell-Window Refutation -/

/-- A signed coordinate face `f = (j, σ)` of the translated box `B(k)` (`arXiv:2604.12188v1` §4.2):
`σ = true` stands for `(j, +1)` (face plane `p_j = k_j + N`), while `σ = false` stands for
`(j, -1)` (face plane `p_j = k_j - N`). -/
abbrev BoxFace : Type := Fin 3 × Bool

/-- Inward face-height `h_f(p, k)` from signed face `f` (`arXiv:2604.12188v1` §4.2, verbatim). -/
def inwardFaceHeight (N : ℕ) (k p : Wavevector) (f : BoxFace) : ℤ :=
  if f.2 then k f.1 + (N : ℤ) - p f.1
  else p f.1 - (k f.1 - (N : ℤ))

/-- Lexicographically first signed face `f(p)` in
`[(0, +1), (0, -1), (1, +1), (1, -1), (2, +1), (2, -1)]` attaining `min_f h_f(p, k)`
(`arXiv:2604.12188v1` §4.2). -/
def minimizingBoxFace (N : ℕ) (k p : Wavevector) : BoxFace :=
  ([(0, false), (1, true), (1, false), (2, true), (2, false)] : List BoxFace).foldl
    (fun best f => if inwardFaceHeight N k p f < inwardFaceHeight N k p best then f else best)
    (0, true)

/-- Dyadic height scale `H(p)` (`arXiv:2604.12188v1` §4.2, verbatim): `H(p) = 1` when
`h_min(p, k) = 0`, and the unique power of `2` with `H(p) ≤ h_min(p, k) < 2 H(p)` when
`h_min(p, k) ≥ 1`. Notice `2 ^ Nat.log 2 n` gives `1` for `n = 0` and satisfies
`2 ^ Nat.log 2 n ≤ n < 2 * 2 ^ Nat.log 2 n` for all `n ≥ 1`. -/
def dyadicFaceScale (N : ℕ) (k p : Wavevector) : ℕ :=
  2 ^ Nat.log 2 (inwardFaceHeight N k p (minimizingBoxFace N k p)).toNat

/-- Shell slice `A_r(k) = {p ∈ Λ_N^cube : |p|² = r ∧ k - p ∈ Λ_N^cube}`
(`arXiv:2604.12188v1` §4.1; `arXiv:2603.23293v1` §3.6). -/
def shellSlice (N : ℕ) (k : Wavevector) (r : ℕ) : Finset Wavevector :=
  (cubicLattice N).filter (fun p => waveNormSq p = r ∧ k - p ∈ cubicLattice N)

/-- Normalized face patch `A_{r, f, H}(k) = {p ∈ A_r(k) : f(p) = f ∧ H(p) = H}`
(`arXiv:2604.12188v1` Definition 4.2; `arXiv:2603.23293v1` §3.7). -/
def normalizedFacePatch (N : ℕ) (k : Wavevector) (f : BoxFace) (H r : ℕ) : Finset Wavevector :=
  (shellSlice N k r).filter (fun p => minimizingBoxFace N k p = f ∧ dyadicFaceScale N k p = H)

/-- Active shell-radius set `R_{f, H}(k) = {r ∈ R_N : A_{r, f, H}(k) ≠ ∅}`
(`arXiv:2604.12188v1` Lemma 4.7; `arXiv:2603.23293v1` Proposition 3.12). -/
def activePatchShellRadii (N : ℕ) (k : Wavevector) (f : BoxFace) (H : ℕ) : Finset ℕ :=
  ((cubicLattice N).image waveNormSq).filter
    (fun r => (normalizedFacePatch N k f H r).Nonempty)

theorem dyadicFaceScale_spec {N : ℕ} {k p : Wavevector}
    (hnn : 0 ≤ inwardFaceHeight N k p (minimizingBoxFace N k p)) :
    (inwardFaceHeight N k p (minimizingBoxFace N k p) = 0 ∧ dyadicFaceScale N k p = 1) ∨
    (1 ≤ inwardFaceHeight N k p (minimizingBoxFace N k p) ∧
      (dyadicFaceScale N k p : ℤ) ≤ inwardFaceHeight N k p (minimizingBoxFace N k p) ∧
      inwardFaceHeight N k p (minimizingBoxFace N k p) < 2 * (dyadicFaceScale N k p : ℤ)) := by
  set h := inwardFaceHeight N k p (minimizingBoxFace N k p)
  by_cases hh0 : h = 0
  · left
    refine ⟨hh0, ?_⟩
    dsimp [dyadicFaceScale]
    change 2 ^ Nat.log 2 h.toNat = 1
    rw [hh0]; rfl
  · right
    have hh1 : 1 ≤ h := by omega
    have htoNat_eq : (h.toNat : ℤ) = h := Int.toNat_of_nonneg hnn
    have hle : 2 ^ Nat.log 2 h.toNat ≤ h.toNat := Nat.pow_log_le_self 2 (by omega)
    have hlt : h.toNat < 2 ^ (Nat.log 2 h.toNat + 1) :=
      Nat.lt_pow_succ_log_self (by decide : 1 < 2) h.toNat
    refine ⟨hh1, ?_, ?_⟩
    · change ((2 ^ Nat.log 2 h.toNat : ℕ) : ℤ) ≤ h
      rw [← htoNat_eq]
      exact_mod_cast hle
    · change h < 2 * ((2 ^ Nat.log 2 h.toNat : ℕ) : ℤ)
      rw [← htoNat_eq]
      have hlt' : h.toNat < 2 * 2 ^ Nat.log 2 h.toNat := by
        rw [pow_succ, mul_comm] at hlt
        exact hlt
      exact_mod_cast hlt'

/-- At `k₀ = (0, 0, 1)`, every boundary-plane point `p = (N, a, b)` (`1 ≤ a, b ≤ N - 1`, `N ≥ 2`)
lies in Kiriukhin's normalized face patch `A_{N² + a² + b², (0, +1), 1}(k₀)`. -/
theorem boundary_point_mem_normalizedFacePatch {N a b : ℕ} (hN : 2 ≤ N)
    (ha1 : 1 ≤ a) (haN : a ≤ N - 1) (hb1 : 1 ≤ b) (hbN : b ≤ N - 1) :
    ![(N : ℤ), (a : ℤ), (b : ℤ)] ∈
      normalizedFacePatch N ![0, 0, 1] (0, true) 1 (N ^ 2 + a ^ 2 + b ^ 2) := by
  let k₀ : Wavevector := ![0, 0, 1]
  let p : Wavevector := ![(N : ℤ), (a : ℤ), (b : ℤ)]
  have hp_mem : p ∈ cubicLattice N := by
    rw [mem_cubicLattice_iff]
    refine ⟨?_, ?_⟩
    · intro h0
      have : (N : ℤ) = 0 := congrFun h0 0
      omega
    · rw [waveSupNorm_le_iff]
      intro i
      fin_cases i
      · change ((N : ℤ)).natAbs ≤ N; omega
      · change ((a : ℤ)).natAbs ≤ N; omega
      · change ((b : ℤ)).natAbs ≤ N; omega
  have hkp_mem : k₀ - p ∈ cubicLattice N := by
    rw [mem_cubicLattice_iff]
    refine ⟨?_, ?_⟩
    · intro h0
      have : (0 : ℤ) - (N : ℤ) = 0 := congrFun h0 0
      omega
    · rw [waveSupNorm_le_iff]
      intro i
      fin_cases i
      · change ((0 : ℤ) - (N : ℤ)).natAbs ≤ N; omega
      · change ((0 : ℤ) - (a : ℤ)).natAbs ≤ N; omega
      · change ((1 : ℤ) - (b : ℤ)).natAbs ≤ N; omega
  have hnorm : waveNormSq p = N ^ 2 + a ^ 2 + b ^ 2 := by
    change ((N : ℤ)).natAbs ^ 2 + ((a : ℤ)).natAbs ^ 2 + ((b : ℤ)).natAbs ^ 2 = N ^ 2 + a ^ 2 + b ^ 2
    rw [Int.natAbs_natCast, Int.natAbs_natCast, Int.natAbs_natCast]
  have hh0 : inwardFaceHeight N k₀ p (0, true) = 0 := by
    change (0 : ℤ) + (N : ℤ) - (N : ℤ) = 0; omega
  have hh1 : ¬ inwardFaceHeight N k₀ p (0, false) < 0 := by
    dsimp [inwardFaceHeight, k₀, p]; omega
  have hh2 : ¬ inwardFaceHeight N k₀ p (1, true) < 0 := by
    dsimp [inwardFaceHeight, k₀, p]; omega
  have hh3 : ¬ inwardFaceHeight N k₀ p (1, false) < 0 := by
    dsimp [inwardFaceHeight, k₀, p]; omega
  have hh4 : ¬ inwardFaceHeight N k₀ p (2, true) < 0 := by
    dsimp [inwardFaceHeight, k₀, p]; omega
  have hh5 : ¬ inwardFaceHeight N k₀ p (2, false) < 0 := by
    dsimp [inwardFaceHeight, k₀, p]; omega
  have hface : minimizingBoxFace N k₀ p = (0, true) := by
    dsimp [minimizingBoxFace, List.foldl]
    simp only [hh0, hh1, hh2, hh3, hh4, hh5, ↓reduceIte]
  have hscale : dyadicFaceScale N k₀ p = 1 := by
    dsimp [dyadicFaceScale]
    rw [hface, hh0]
    rfl
  rw [normalizedFacePatch, Finset.mem_filter, shellSlice, Finset.mem_filter]
  exact ⟨⟨hp_mem, hnorm, hkp_mem⟩, hface, hscale⟩

/-- **Superlinear `Ω(N² / (log N)²)` Lower Bound on Active Face-Patch Shell Radii**:
For every `N ≥ 2`, `k₀ = (0, 0, 1) ∈ Λ_N^cube`, `f₀ = (0, +1)`, and `H = 1`,
`(N - 1)² ≤ 5 (⌊log₂(2(N - 1))⌋ + 1)² · #R_{f₀, 1}(k₀)`. -/
theorem activePatchShellRadii_superlinear_lower_bound {N : ℕ} (hN : 2 ≤ N) :
    (N - 1) ^ 2 ≤
      5 * (Nat.log 2 (2 * (N - 1)) + 1) ^ 2 *
        (activePatchShellRadii N ![0, 0, 1] (0, true) 1).card := by
  let M := N - 1
  have hM : 1 ≤ M := by omega
  let P := Finset.Icc 1 M ×ˢ Finset.Icc 1 M
  let Img := P.image (fun ab => ab.1 ^ 2 + ab.2 ^ 2)
  have htwo := two_squares_diversity_lower_bound hM
  have hinj_shift : Function.Injective (fun s : ℕ => N ^ 2 + s) := fun _ _ h =>
    Nat.add_left_cancel h
  have hsub : Img.image (fun s => N ^ 2 + s) ⊆
      activePatchShellRadii N ![0, 0, 1] (0, true) 1 := by
    intro r hr
    rcases Finset.mem_image.mp hr with ⟨s, hs, rfl⟩
    rcases Finset.mem_image.mp hs with ⟨⟨a, b⟩, hab, rfl⟩
    rcases Finset.mem_product.mp hab with ⟨ha, hb⟩
    rw [Finset.mem_Icc] at ha hb
    have hmem := boundary_point_mem_normalizedFacePatch hN ha.1 ha.2 hb.1 hb.2
    rw [← add_assoc]
    have hmem' := hmem
    rw [normalizedFacePatch, Finset.mem_filter, shellSlice, Finset.mem_filter] at hmem'
    rcases hmem' with ⟨⟨hp_cub, hp_norm, _⟩, _⟩
    rw [activePatchShellRadii, Finset.mem_filter]
    exact ⟨Finset.mem_image.mpr ⟨![(N : ℤ), (a : ℤ), (b : ℤ)], hp_cub, hp_norm⟩,
      ⟨![(N : ℤ), (a : ℤ), (b : ℤ)], hmem⟩⟩
  have hcard_le : Img.card ≤ (activePatchShellRadii N ![0, 0, 1] (0, true) 1).card := by
    rw [← Finset.card_image_of_injective Img hinj_shift]
    exact Finset.card_le_card hsub
  exact htwo.trans (Nat.mul_le_mul_left _ hcard_le)

private theorem cube_le_two_pow_shift (k : ℕ) :
    (k + 14) ^ 3 ≤ 2 ^ (k + 12) := by
  induction k with
  | zero => decide
  | succ n ih =>
      have hstep : (n + 1 + 14) ^ 3 ≤ 2 * (n + 14) ^ 3 := by
        have hident : 2 * (n + 14) ^ 3 = (n + 1 + 14) ^ 3 + (2113 + 501 * n + 39 * n ^ 2 + n ^ 3) := by ring
        omega
      have hpow : 2 ^ (n + 1 + 12) = 2 * 2 ^ (n + 12) := by
        change 2 ^ ((n + 12) + 1) = 2 * 2 ^ (n + 12)
        rw [pow_succ, mul_comm]
      rw [hpow]
      exact hstep.trans (Nat.mul_le_mul_left 2 ih)

/-- **Refutation of the Linear `O(N H)` Face-Patch Shell-Window Bound**
(`arXiv:2603.23293v1` Proposition 3.12 application of Lemma A.4; `arXiv:2604.12188v1` Remark 4.8):
There exists **no** constant `C > 0` such that `#R_{f, H}(k) ≤ C (N H + 1)` holds for all
`N ≥ 2`, all `k ∈ Λ_N^cube`, all signed faces `f`, and all dyadic height scales `H = 2^j ≤ N`. -/
theorem not_exists_linear_patchShellRadii_bound :
    ¬ ∃ C : ℝ, 0 < C ∧
      ∀ N : ℕ, 2 ≤ N → ∀ k ∈ cubicLattice N, ∀ f : BoxFace, ∀ j : ℕ, 2 ^ j ≤ N →
        ((activePatchShellRadii N k f (2 ^ j)).card : ℝ) ≤
          C * ((N * (2 ^ j) + 1 : ℕ) : ℝ) := by
  rintro ⟨C, hC, hbound⟩
  obtain ⟨k : ℕ, hk⟩ := exists_nat_gt (10 * C)
  let m : ℕ := k + 12
  generalize hN_def : 2 ^ m + 1 = N
  have h2m_ge : 2 ≤ 2 ^ m := by
    have : 2 ^ 1 ≤ 2 ^ m := Nat.pow_le_pow_right (by decide : 0 < 2) (by dsimp [m]; omega)
    exact this
  have hN2 : 2 ≤ N := by omega
  have hk₀_mem : (![0, 0, 1] : Wavevector) ∈ cubicLattice N := by
    rw [mem_cubicLattice_iff]
    refine ⟨?_, ?_⟩
    · intro h0
      have : (1 : ℤ) = 0 := congrFun h0 2
      omega
    · rw [waveSupNorm_le_iff]
      intro i
      fin_cases i <;> dsimp <;> omega
  have h1_le_N : 2 ^ 0 ≤ N := by omega
  have hupper := hbound N hN2 ![0, 0, 1] hk₀_mem (0, true) 0 h1_le_N
  simp only [pow_zero, mul_one] at hupper
  have hlow_nat := activePatchShellRadii_superlinear_lower_bound (N := N) hN2
  have hNm1 : N - 1 = 2 ^ m := by omega
  have h2Nm1 : 2 * (N - 1) = 2 ^ (m + 1) := by
    rw [hNm1]; ring
  have hlog : Nat.log 2 (2 * (N - 1)) = m + 1 := by
    rw [h2Nm1, Nat.log_pow (by decide : 1 < 2)]
  rw [hlog, hNm1] at hlow_nat
  have hlow_real : ((2 : ℝ) ^ m) ^ 2 ≤
      5 * ((m + 2 : ℝ) ^ 2) * ((activePatchShellRadii N ![0, 0, 1] (0, true) 1).card : ℝ) := by
    have hcast : (((2 ^ m) ^ 2 : ℕ) : ℝ) ≤
        ((5 * (m + 1 + 1) ^ 2 *
          (activePatchShellRadii N ![0, 0, 1] (0, true) 1).card : ℕ) : ℝ) := by
      exact_mod_cast hlow_nat
    push_cast at hcast
    linarith
  have hN_plus_1 : ((N + 1 : ℕ) : ℝ) ≤ 2 * (2 : ℝ) ^ m := by
    have hnat : N + 1 ≤ 2 * 2 ^ m := by omega
    exact_mod_cast hnat
  have hcomb : ((2 : ℝ) ^ m) ^ 2 ≤ 10 * C * ((m + 2 : ℝ) ^ 2) * (2 : ℝ) ^ m := by
    have hfactor_nn : 0 ≤ 5 * ((m + 2 : ℝ) ^ 2) := by positivity
    calc
      ((2 : ℝ) ^ m) ^ 2
          ≤ 5 * ((m + 2 : ℝ) ^ 2) *
              ((activePatchShellRadii N ![0, 0, 1] (0, true) 1).card : ℝ) := hlow_real
      _ ≤ 5 * ((m + 2 : ℝ) ^ 2) * (C * ((N + 1 : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left hupper hfactor_nn
      _ ≤ 5 * ((m + 2 : ℝ) ^ 2) * (C * (2 * (2 : ℝ) ^ m)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hN_plus_1 (le_of_lt hC)) hfactor_nn
      _ = 10 * C * ((m + 2 : ℝ) ^ 2) * (2 : ℝ) ^ m := by ring
  clear hbound hupper hlow_nat hlow_real hk₀_mem
  have h2m_pos : 0 < (2 : ℝ) ^ m := by positivity
  have h2m_le : (2 : ℝ) ^ m ≤ 10 * C * ((m + 2 : ℝ) ^ 2) :=
    le_of_mul_le_mul_right (by rwa [sq] at hcomb) h2m_pos
  have hcube_nat : (m + 2) ^ 3 ≤ 2 ^ m := by
    dsimp [m]
    exact cube_le_two_pow_shift k
  have hcube_real : ((m + 2 : ℝ) ^ 3) ≤ (2 : ℝ) ^ m := by
    exact_mod_cast hcube_nat
  have hm2_gt : 10 * C < (m + 2 : ℝ) := by
    dsimp [m]
    push_cast
    linarith
  have hm2_sq_pos : 0 < ((m + 2 : ℝ) ^ 2) := by positivity
  have hstrict : 10 * C * ((m + 2 : ℝ) ^ 2) < ((m + 2 : ℝ) ^ 3) := by
    have : 10 * C * ((m + 2 : ℝ) ^ 2) < (m + 2 : ℝ) * ((m + 2 : ℝ) ^ 2) :=
      mul_lt_mul_of_pos_right hm2_gt hm2_sq_pos
    linarith
  linarith

/-! ## Part 2: Exact Leray Projector, Symmetrized Orbit-Stretching Matrix, and Sharp Scaling -/

/-- A 3D complex Fourier velocity field `û : ℤ³ → ℂ³`. -/
abbrev FourierVelocity : Type := Wavevector → (Fin 3 → ℂ)

/-- Modewise Fourier incompressibility `k · û_k = 0` on `D`. -/
def IsDivergenceFree (D : Finset Wavevector) (u : FourierVelocity) : Prop :=
  ∀ k ∈ D, ∑ j : Fin 3, (k j : ℂ) * u k j = 0

/-- Hermitian reality symmetry `û_{-k} = conj(û_k)` on `D` (corresponding to real physical velocity
fields `u(x) ∈ ℝ³` on `𝕋³`). -/
def IsRealitySymmetric (D : Finset Wavevector) (u : FourierVelocity) : Prop :=
  ∀ k ∈ D, ∀ j : Fin 3, u (-k) j = starRingEnd ℂ (u k j)

/-- Squared Euclidean amplitude `|û_k|² = ∑_{j=0}^2 |û_{k, j}|²` of Fourier mode `k`. -/
def modeNormSq (u : FourierVelocity) (k : Wavevector) : ℝ :=
  ∑ j : Fin 3, Complex.normSq (u k j)

/-- Euclidean amplitude `|û_k| = √(|û_k|²)` of Fourier mode `k`. -/
noncomputable def modeNorm (u : FourierVelocity) (k : Wavevector) : ℝ :=
  Real.sqrt (modeNormSq u k)

/-- Homogeneous `H^s(𝕋³)` norm squared `‖u‖_{H^s}² = ∑_{k ∈ D} |k|^(2s) |û_k|²` on `D`
(`arXiv:2604.12188v1` Lemma 6.1; `arXiv:2603.23293v1` §7.1). -/
noncomputable def sobolevNormSq (D : Finset Wavevector) (s : ℝ) (u : FourierVelocity) : ℝ :=
  ∑ k ∈ D, ((waveNormSq k : ℝ) ^ s) * modeNormSq u k

/-- Exact Fourier-side Leray projector `P(k) w = w - ((k · w) / |k|²) k` (`k ≠ 0`; `0` at `k = 0`)
(`arXiv:2604.12188v1` §2.1; `arXiv:2603.23293v1` §2.1). -/
noncomputable def fourierLerayProj (k : Wavevector) (w : Fin 3 → ℂ) : Fin 3 → ℂ :=
  if waveNormSq k = 0 then 0
  else fun j => w j - ((∑ l : Fin 3, (k l : ℂ) * w l) / (waveNormSq k : ℂ)) * (k j : ℂ)

/-- Kiriukhin's printed scalar-dot model triad coefficient
`|k|² Re(conj(û_k) · [-i P(k)(q (û_p · û_q))])` with `q = k - p`
(`arXiv:2604.12188v1` §5; `arXiv:2603.23293v1` §4.3, verbatim).
Note on scope: summing `-i P(k)[q (û_p · û_q)]` over ordered pairs `(p, q)` with `p + q = k`
cancels `P(k)[(p + q)(û_p · û_q)] = 0` in a vector ODE while individual matrix entries remain
nonzero; the physical Navier–Stokes convection tensor `-i P(k)[(û_p · q) û_q]` is formalized
separately below in `physicalTriadEnstrophyTransfer` and `galerkinNavierStokesRHS`. -/
noncomputable def triadEnstrophyTransfer (u : FourierVelocity) (k p : Wavevector) : ℝ :=
  let q := k - p
  let conv : Fin 3 → ℂ := fun j => (q j : ℂ) * (∑ m : Fin 3, u p m * u q m)
  (waveNormSq k : ℝ) *
    (∑ j : Fin 3, starRingEnd ℂ (u k j) * (-Complex.I * fourierLerayProj k conv j)).re

/-- Orbit-level enstrophy `Z_α(u) = (1 / (2 |α|)) ∑_{k ∈ α} |k|² |û_k|²` (`arXiv:2604.12188v1` §5). -/
noncomputable def orbitEnstrophy (u : FourierVelocity) (α : Finset Wavevector) : ℝ :=
  (1 / (2 * (α.card : ℝ))) * ∑ k ∈ α, (waveNormSq k : ℝ) * modeNormSq u k

/-- Total truncated enstrophy `Z_D(u) = (1 / 2) ∑_{k ∈ D} |k|² |û_k|²` (`arXiv:2604.12188v1` §5). -/
noncomputable def totalEnstrophy (D : Finset Wavevector) (u : FourierVelocity) : ℝ :=
  (1 / 2) * ∑ k ∈ D, (waveNormSq k : ℝ) * modeNormSq u k

/-- Raw orbit-level enstrophy transfer matrix `M_{α, β}(u)` (`= S_{α, β}(u)`) on `O(D)`
(`arXiv:2604.12188v1` §5; `arXiv:2603.23293v1` §4.3). -/
noncomputable def rawOrbitTransfer
    (D : Finset Wavevector) (u : FourierVelocity) (α β : Finset Wavevector) : ℝ :=
  (1 / (α.card : ℝ)) *
    ∑ k ∈ α, ∑ p ∈ β.filter (fun p => k - p ∈ D), triadEnstrophyTransfer u k p

/-- Antisymmetric redistribution matrix `A_{α, β}(u) = (M_{α, β}(u) - M_{β, α}(u)) / 2`
(`arXiv:2604.12188v1` §5; `arXiv:2603.23293v1` §4.4). -/
noncomputable def antisymOrbitTransfer
    (D : Finset Wavevector) (u : FourierVelocity) (α β : Finset Wavevector) : ℝ :=
  (rawOrbitTransfer D u α β - rawOrbitTransfer D u β α) / 2

/-- Symmetric orbit-level stretching matrix `V_{α, β}(u) = (M_{α, β}(u) + M_{β, α}(u)) / 2`
(`arXiv:2604.12188v1` §5; `arXiv:2603.23293v1` §4.4). -/
noncomputable def symOrbitStretching
    (D : Finset Wavevector) (u : FourierVelocity) (α β : Finset Wavevector) : ℝ :=
  (rawOrbitTransfer D u α β + rawOrbitTransfer D u β α) / 2

/-- Matrix row-sum `ℓ^∞` norm `‖B‖_∞ = max_{α ∈ O(D)} ∑_{β ∈ O(D)} |B_{α, β}|`. -/
noncomputable def orbitMatrixInfNorm
    (D : Finset Wavevector) (B : Finset Wavevector → Finset Wavevector → ℝ) : ℝ :=
  if h : (orbitSet D).Nonempty then
    (orbitSet D).sup' h (fun α => ∑ β ∈ orbitSet D, |B α β|)
  else 0

/-- Matrix column-sum `ℓ¹` norm `‖B^T‖_∞ = max_{β ∈ O(D)} ∑_{α ∈ O(D)} |B_{α, β}|`. -/
noncomputable def orbitColumnInfNorm
    (D : Finset Wavevector) (B : Finset Wavevector → Finset Wavevector → ℝ) : ℝ :=
  orbitMatrixInfNorm D (fun β α => B α β)

/-- Exact Rayleigh–Ritz spectral radius `ρ(V) = sup_{x ≠ 0} |x^T V x| / (x^T x)` of a real
symmetric matrix `V` on `O(D)`. -/
noncomputable def orbitSymSpectralRadius
    (D : Finset Wavevector) (V : Finset Wavevector → Finset Wavevector → ℝ) : ℝ :=
  sSup ({0} ∪ {q : ℝ | ∃ x : Finset Wavevector → ℝ,
    0 < (∑ α ∈ orbitSet D, (x α) ^ 2) ∧
    q = |∑ α ∈ orbitSet D, ∑ β ∈ orbitSet D, x α * V α β * x β| /
          (∑ α ∈ orbitSet D, (x α) ^ 2)})

/-- Orbit-level critical viscosity threshold ratio `ν_c*(N; u) = ρ(V_D(u)) / N²`
(`arXiv:2603.23293v1` §2.3 & §4.5). -/
noncomputable def criticalThresholdRatio
    (N : ℕ) (D : Finset Wavevector) (u : FourierVelocity) : ℝ :=
  orbitSymSpectralRadius D (symOrbitStretching D u) / ((N : ℝ) ^ 2)

/-! ### Algebraic Identities for Enstrophy, Leray Projection, and Symmetric Rayleigh Spectral Radius -/

theorem modeNormSq_nonneg (u : FourierVelocity) (k : Wavevector) : 0 ≤ modeNormSq u k :=
  Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _

theorem modeNorm_nonneg (u : FourierVelocity) (k : Wavevector) : 0 ≤ modeNorm u k :=
  Real.sqrt_nonneg _

theorem modeNorm_sq (u : FourierVelocity) (k : Wavevector) :
    (modeNorm u k) ^ 2 = modeNormSq u k :=
  Real.sq_sqrt (modeNormSq_nonneg u k)

theorem sum_orbitEnstrophy_eq_totalEnstrophy {D : Finset Wavevector}
    (hD : IsOctahedralTruncation D) (u : FourierVelocity) :
    (∑ α ∈ orbitSet D, (α.card : ℝ) * orbitEnstrophy u α) = totalEnstrophy D u := by
  have hterm : ∀ α ∈ orbitSet D,
      (α.card : ℝ) * orbitEnstrophy u α =
        (1 / 2) * ∑ k ∈ α, (waveNormSq k : ℝ) * modeNormSq u k := by
    intro α hα
    rcases Finset.mem_image.mp hα with ⟨k₀, hk₀, rfl⟩
    have hk₀_ne : k₀ ≠ 0 := fun h0 => hD.1 (h0 ▸ hk₀)
    have hcard_pos : (0 : ℝ) < ((octOrbit k₀).card : ℝ) := by
      have := six_le_card_octOrbit hk₀_ne
      exact_mod_cast (by omega : 0 < (octOrbit k₀).card)
    have hne : ((octOrbit k₀).card : ℝ) ≠ 0 := ne_of_gt hcard_pos
    dsimp [orbitEnstrophy]
    field_simp
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum,
    sum_orbitSet_sum_eq hD (fun k => (waveNormSq k : ℝ) * modeNormSq u k)]
  rfl

theorem orbitTransfer_decomposition (D : Finset Wavevector) (u : FourierVelocity)
    (α β : Finset Wavevector) :
    rawOrbitTransfer D u α β = antisymOrbitTransfer D u α β + symOrbitStretching D u α β ∧
    antisymOrbitTransfer D u β α = -antisymOrbitTransfer D u α β ∧
    symOrbitStretching D u α β = symOrbitStretching D u β α := by
  dsimp [antisymOrbitTransfer, symOrbitStretching]
  refine ⟨by ring, by ring, by ring⟩

theorem orbitTransfer_quadraticForm_eq_sym (D : Finset Wavevector) (u : FourierVelocity)
    (x : Finset Wavevector → ℝ) :
    (∑ α ∈ orbitSet D, ∑ β ∈ orbitSet D, x α * rawOrbitTransfer D u α β * x β) =
      ∑ α ∈ orbitSet D, ∑ β ∈ orbitSet D, x α * symOrbitStretching D u α β * x β := by
  have hswap :
      (∑ α ∈ orbitSet D, ∑ β ∈ orbitSet D, x α * rawOrbitTransfer D u β α * x β) =
        ∑ α ∈ orbitSet D, ∑ β ∈ orbitSet D, x α * rawOrbitTransfer D u α β * x β := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => by ring
  have hdouble :
      2 * (∑ α ∈ orbitSet D, ∑ β ∈ orbitSet D, x α * symOrbitStretching D u α β * x β) =
        2 * (∑ α ∈ orbitSet D, ∑ β ∈ orbitSet D, x α * rawOrbitTransfer D u α β * x β) := by
    calc
      2 * (∑ α ∈ orbitSet D, ∑ β ∈ orbitSet D, x α * symOrbitStretching D u α β * x β)
          = ∑ α ∈ orbitSet D, ∑ β ∈ orbitSet D,
              (x α * rawOrbitTransfer D u α β * x β + x α * rawOrbitTransfer D u β α * x β) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun α _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun β _ => ?_
            dsimp [symOrbitStretching]
            ring
      _ = (∑ α ∈ orbitSet D, ∑ β ∈ orbitSet D, x α * rawOrbitTransfer D u α β * x β) +
            (∑ α ∈ orbitSet D, ∑ β ∈ orbitSet D, x α * rawOrbitTransfer D u β α * x β) := by
            simp only [Finset.sum_add_distrib]
      _ = 2 * (∑ α ∈ orbitSet D, ∑ β ∈ orbitSet D, x α * rawOrbitTransfer D u α β * x β) := by
            rw [hswap]; ring
  linarith

theorem fourierLerayProj_divFree {k : Wavevector} (hk : k ≠ 0) (w : Fin 3 → ℂ) :
    ∑ j : Fin 3, (k j : ℂ) * fourierLerayProj k w j = 0 := by
  have hnorm_ne : waveNormSq k ≠ 0 := waveNormSq_eq_zero_iff.not.mpr hk
  have hnorm_c : (waveNormSq k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hnorm_ne
  have hsum_sq : ∑ j : Fin 3, (k j : ℂ) * (k j : ℂ) = (waveNormSq k : ℂ) := by
    have hint : ((waveNormSq k : ℕ) : ℤ) = ∑ j : Fin 3, (k j) * (k j) := by
      rw [waveNormSq_eq_sum, Nat.cast_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Nat.cast_pow, Int.natAbs_sq, sq]
    have hc : (((waveNormSq k : ℕ) : ℤ) : ℂ) = ((∑ j : Fin 3, (k j) * (k j) : ℤ) : ℂ) :=
      congrArg (Int.cast : ℤ → ℂ) hint
    simpa using hc.symm
  dsimp [fourierLerayProj]
  rw [if_false_eq hnorm_ne]
  have hexp : (∑ j : Fin 3, (k j : ℂ) *
      (w j - ((∑ l : Fin 3, (k l : ℂ) * w l) / (waveNormSq k : ℂ)) * (k j : ℂ))) =
      (∑ j : Fin 3, (k j : ℂ) * w j) -
        ((∑ l : Fin 3, (k l : ℂ) * w l) / (waveNormSq k : ℂ)) *
          (∑ j : Fin 3, (k j : ℂ) * (k j : ℂ)) := by
    simp only [mul_sub, Finset.sum_sub_distrib]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hexp, hsum_sq, div_mul_cancel₀ _ hnorm_c, sub_self]

/-- **Exact Leray Triad Depletion Identity**:
When target mode `û_k` satisfies `k · û_k = 0` (`k ≠ 0`) and `q = k - p`, the Leray projector
drops out against `conj(û_k)` and `conj(û_k) · q = -(conj(û_k) · p)`:
`triadEnstrophyTransfer u k p` equals **both**
`(waveNormSq k) * Re(-i (conj(û_k) · q) (û_p · û_q))` **and**
`(waveNormSq k) * Re(-i (-(conj(û_k) · p)) (û_p · û_q))`. -/
theorem triadEnstrophyTransfer_depletion_identities
    {u : FourierVelocity} {k : Wavevector} (hk : k ≠ 0)
    (hdiv : ∑ j : Fin 3, (k j : ℂ) * u k j = 0) (p : Wavevector) :
    let q := k - p
    let uu := ∑ m : Fin 3, u p m * u q m
    triadEnstrophyTransfer u k p =
      (waveNormSq k : ℝ) * ((-Complex.I) * ((∑ j : Fin 3, starRingEnd ℂ (u k j) * (q j : ℂ)) * uu)).re ∧
    triadEnstrophyTransfer u k p =
      (waveNormSq k : ℝ) *
        ((-Complex.I) * (-(∑ j : Fin 3, starRingEnd ℂ (u k j) * (p j : ℂ)) * uu)).re := by
  have hnorm_ne : waveNormSq k ≠ 0 := waveNormSq_eq_zero_iff.not.mpr hk
  have hconj_k : ∑ j : Fin 3, starRingEnd ℂ (u k j) * (k j : ℂ) = 0 := by
    have h0 := congrArg (starRingEnd ℂ) hdiv
    rw [map_zero, map_sum] at h0
    rw [← h0]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, map_intCast (starRingEnd ℂ) (k j), mul_comm]
  let q := k - p
  let uu := ∑ m : Fin 3, u p m * u q m
  let conv : Fin 3 → ℂ := fun j => (q j : ℂ) * uu
  have hproj_dot :
      ∑ j : Fin 3, starRingEnd ℂ (u k j) * (-Complex.I * fourierLerayProj k conv j) =
        (-Complex.I) * ((∑ j : Fin 3, starRingEnd ℂ (u k j) * (q j : ℂ)) * uu) := by
    dsimp [fourierLerayProj]
    rw [if_false_eq hnorm_ne]
    let c : ℂ := (∑ l : Fin 3, (k l : ℂ) * conv l) / (waveNormSq k : ℂ)
    have hsplit :
        (∑ j : Fin 3, starRingEnd ℂ (u k j) * (-Complex.I * (conv j - c * (k j : ℂ)))) =
          (-Complex.I) * ((∑ j : Fin 3, starRingEnd ℂ (u k j) * (q j : ℂ)) * uu) -
            (-Complex.I * c) * (∑ j : Fin 3, starRingEnd ℂ (u k j) * (k j : ℂ)) := by
      dsimp [conv]
      simp only [sum_fin_three]
      ring
    change (∑ j : Fin 3, starRingEnd ℂ (u k j) * (-Complex.I * (conv j - c * (k j : ℂ)))) = _
    rw [hsplit, hconj_k, mul_zero, sub_zero]
  have hqp : ∑ j : Fin 3, starRingEnd ℂ (u k j) * (q j : ℂ) =
      -(∑ j : Fin 3, starRingEnd ℂ (u k j) * (p j : ℂ)) := by
    have hsub : (∑ j : Fin 3, starRingEnd ℂ (u k j) * (q j : ℂ)) =
        (∑ j : Fin 3, starRingEnd ℂ (u k j) * (k j : ℂ)) -
          (∑ j : Fin 3, starRingEnd ℂ (u k j) * (p j : ℂ)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp [q]
      push_cast
      ring
    rw [hsub, hconj_k, zero_sub]
  have hbase : triadEnstrophyTransfer u k p =
      (waveNormSq k : ℝ) *
        (∑ j : Fin 3, starRingEnd ℂ (u k j) * (-Complex.I * fourierLerayProj k conv j)).re := rfl
  refine ⟨?_, ?_⟩
  · rw [hbase, hproj_dot]
  · rw [hbase, hproj_dot, hqp]

private theorem complex3_cauchy_schwarz (a b : Fin 3 → ℂ) :
    Complex.normSq (∑ j : Fin 3, a j * b j) ≤
      (∑ j : Fin 3, Complex.normSq (a j)) * (∑ j : Fin 3, Complex.normSq (b j)) := by
  have hlag :
      (∑ j : Fin 3, Complex.normSq (a j)) * (∑ j : Fin 3, Complex.normSq (b j)) -
        Complex.normSq (∑ j : Fin 3, a j * b j) =
      ((a 0).re * (b 1).im - (a 0).im * (b 1).re - ((a 1).re * (b 0).im - (a 1).im * (b 0).re)) ^ 2 +
      ((a 0).re * (b 1).re + (a 0).im * (b 1).im - ((a 1).re * (b 0).re + (a 1).im * (b 0).im)) ^ 2 +
      ((a 0).re * (b 2).im - (a 0).im * (b 2).re - ((a 2).re * (b 0).im - (a 2).im * (b 0).re)) ^ 2 +
      ((a 0).re * (b 2).re + (a 0).im * (b 2).im - ((a 2).re * (b 0).re + (a 2).im * (b 0).im)) ^ 2 +
      ((a 1).re * (b 2).im - (a 1).im * (b 2).re - ((a 2).re * (b 1).im - (a 2).im * (b 1).re)) ^ 2 +
      ((a 1).re * (b 2).re + (a 1).im * (b 2).im - ((a 2).re * (b 1).re + (a 2).im * (b 1).im)) ^ 2 := by
    simp only [sum_fin_three, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im]
    ring
  have hnn : 0 ≤
      (∑ j : Fin 3, Complex.normSq (a j)) * (∑ j : Fin 3, Complex.normSq (b j)) -
        Complex.normSq (∑ j : Fin 3, a j * b j) := by
    rw [hlag]; positivity
  linarith

private theorem abs_re_le_sqrt_normSq (z : ℂ) : |z.re| ≤ Real.sqrt (Complex.normSq z) := by
  rw [← Real.sqrt_sq_eq_abs]
  apply Real.sqrt_le_sqrt
  rw [Complex.normSq_apply]
  nlinarith [sq_nonneg z.im]

private theorem waveNorm_sqrt_add_le (p q : Wavevector) :
    Real.sqrt (waveNormSq (p + q) : ℝ) ≤
      Real.sqrt (waveNormSq p : ℝ) + Real.sqrt (waveNormSq q : ℝ) := by
  have hrhs_nn : 0 ≤ Real.sqrt (waveNormSq p : ℝ) + Real.sqrt (waveNormSq q : ℝ) := by positivity
  rw [← Real.sqrt_sq hrhs_nn]
  apply Real.sqrt_le_sqrt
  have hval : ∀ v : Wavevector, (waveNormSq v : ℝ) = (v 0 : ℝ) ^ 2 + (v 1 : ℝ) ^ 2 + (v 2 : ℝ) ^ 2 := by
    intro v
    have hint : ((waveNormSq v : ℕ) : ℤ) = (v 0) ^ 2 + (v 1) ^ 2 + (v 2) ^ 2 := by
      change (((v 0).natAbs : ℤ) ^ 2 + ((v 1).natAbs : ℤ) ^ 2 + ((v 2).natAbs : ℤ) ^ 2 : ℤ) =
        (v 0) ^ 2 + (v 1) ^ 2 + (v 2) ^ 2
      rw [Int.natAbs_sq, Int.natAbs_sq, Int.natAbs_sq]
    have hr := congrArg (Int.cast : ℤ → ℝ) hint
    simpa using hr
  have hdot_le :
      (p 0 : ℝ) * (q 0 : ℝ) + (p 1 : ℝ) * (q 1 : ℝ) + (p 2 : ℝ) * (q 2 : ℝ) ≤
        Real.sqrt (waveNormSq p : ℝ) * Real.sqrt (waveNormSq q : ℝ) := by
    have hcs_real :
        ((p 0 : ℝ) * (q 0 : ℝ) + (p 1 : ℝ) * (q 1 : ℝ) + (p 2 : ℝ) * (q 2 : ℝ)) ^ 2 ≤
          (waveNormSq p : ℝ) * (waveNormSq q : ℝ) := by
      rw [hval p, hval q]
      have hdiff :
          ((p 0 : ℝ) ^ 2 + (p 1 : ℝ) ^ 2 + (p 2 : ℝ) ^ 2) *
            ((q 0 : ℝ) ^ 2 + (q 1 : ℝ) ^ 2 + (q 2 : ℝ) ^ 2) -
            ((p 0 : ℝ) * (q 0 : ℝ) + (p 1 : ℝ) * (q 1 : ℝ) + (p 2 : ℝ) * (q 2 : ℝ)) ^ 2 =
          ((p 0 : ℝ) * (q 1 : ℝ) - (p 1 : ℝ) * (q 0 : ℝ)) ^ 2 +
          ((p 0 : ℝ) * (q 2 : ℝ) - (p 2 : ℝ) * (q 0 : ℝ)) ^ 2 +
          ((p 1 : ℝ) * (q 2 : ℝ) - (p 2 : ℝ) * (q 1 : ℝ)) ^ 2 := by ring
      linarith [show 0 ≤ ((p 0 : ℝ) * (q 1 : ℝ) - (p 1 : ℝ) * (q 0 : ℝ)) ^ 2 +
          ((p 0 : ℝ) * (q 2 : ℝ) - (p 2 : ℝ) * (q 0 : ℝ)) ^ 2 +
          ((p 1 : ℝ) * (q 2 : ℝ) - (p 2 : ℝ) * (q 1 : ℝ)) ^ 2 by positivity]
    have hprod_nn : 0 ≤ Real.sqrt (waveNormSq p : ℝ) * Real.sqrt (waveNormSq q : ℝ) := by positivity
    have hsq_eq : (Real.sqrt (waveNormSq p : ℝ) * Real.sqrt (waveNormSq q : ℝ)) ^ 2 =
        (waveNormSq p : ℝ) * (waveNormSq q : ℝ) := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt (Nat.cast_nonneg _)]
    have hle_abs :
        |(p 0 : ℝ) * (q 0 : ℝ) + (p 1 : ℝ) * (q 1 : ℝ) + (p 2 : ℝ) * (q 2 : ℝ)| ≤
          Real.sqrt (waveNormSq p : ℝ) * Real.sqrt (waveNormSq q : ℝ) := by
      rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq hprod_nn]
      apply Real.sqrt_le_sqrt
      rwa [hsq_eq]
    exact (le_abs_self _).trans hle_abs
  have hpq_exp : (waveNormSq (p + q) : ℝ) =
      (waveNormSq p : ℝ) + (waveNormSq q : ℝ) +
        2 * ((p 0 : ℝ) * (q 0 : ℝ) + (p 1 : ℝ) * (q 1 : ℝ) + (p 2 : ℝ) * (q 2 : ℝ)) := by
    rw [hval (p + q), hval p, hval q]
    dsimp
    push_cast
    ring
  have hrhs_exp : (Real.sqrt (waveNormSq p : ℝ) + Real.sqrt (waveNormSq q : ℝ)) ^ 2 =
      (waveNormSq p : ℝ) + (waveNormSq q : ℝ) +
        2 * (Real.sqrt (waveNormSq p : ℝ) * Real.sqrt (waveNormSq q : ℝ)) := by
    have h1 := Real.sq_sqrt (Nat.cast_nonneg (waveNormSq p))
    have h2 := Real.sq_sqrt (Nat.cast_nonneg (waveNormSq q))
    nlinarith
  linarith

/-- **Key Leray-Depleted Symmetric Triad Bound**:
For any divergence-free mode `û_k` (`k ≠ 0`) and `q = k - p`,
`|triadEnstrophyTransfer u k p| ≤ 2 (|k| |û_k|) (|p| |û_p|) (|q| |û_q|)`. -/
theorem abs_triadEnstrophyTransfer_le_two_enstrophyProduct
    {u : FourierVelocity} {k : Wavevector} (hk : k ≠ 0)
    (hdiv : ∑ j : Fin 3, (k j : ℂ) * u k j = 0) (p : Wavevector) :
    let q := k - p
    |triadEnstrophyTransfer u k p| ≤
      2 * (Real.sqrt (waveNormSq k : ℝ) * modeNorm u k) *
          (Real.sqrt (waveNormSq p : ℝ) * modeNorm u p) *
          (Real.sqrt (waveNormSq q : ℝ) * modeNorm u q) := by
  let q := k - p
  let rk := Real.sqrt (waveNormSq k : ℝ)
  let rp := Real.sqrt (waveNormSq p : ℝ)
  let rq := Real.sqrt (waveNormSq q : ℝ)
  rcases triadEnstrophyTransfer_depletion_identities hk hdiv p with ⟨hid_q, hid_p⟩
  have hnormSq_vec : ∀ v : Wavevector,
      (∑ j : Fin 3, Complex.normSq (v j : ℂ)) = (waveNormSq v : ℝ) := by
    intro v
    rw [waveNormSq_eq_sum, Nat.cast_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hz : (((v j).natAbs ^ 2 : ℕ) : ℤ) = (v j) * (v j) := by
      rw [Nat.cast_pow, Int.natAbs_sq, sq]
    have hr : (((v j).natAbs ^ 2 : ℕ) : ℝ) = (v j : ℝ) * (v j : ℝ) := by
      have hr0 := congrArg (Int.cast : ℤ → ℝ) hz
      simpa using hr0
    rw [hr]
    simp [Complex.normSq_apply]
  have hnormSq_conj : (∑ j : Fin 3, Complex.normSq (starRingEnd ℂ (u k j))) = modeNormSq u k := by
    dsimp [modeNormSq]
    refine Finset.sum_congr rfl fun j _ => Complex.normSq_conj (u k j)
  have huu : Real.sqrt (Complex.normSq (∑ m : Fin 3, u p m * u q m)) ≤
      modeNorm u p * modeNorm u q := by
    have hcs := complex3_cauchy_schwarz (u p) (u q)
    calc
      Real.sqrt (Complex.normSq (∑ m : Fin 3, u p m * u q m))
          ≤ Real.sqrt (modeNormSq u p * modeNormSq u q) := Real.sqrt_le_sqrt hcs
      _ = modeNorm u p * modeNorm u q :=
            Real.sqrt_mul (modeNormSq_nonneg u p) (modeNormSq u q)
  have hdot_bound : ∀ v : Wavevector,
      Real.sqrt (Complex.normSq (∑ j : Fin 3, starRingEnd ℂ (u k j) * (v j : ℂ))) ≤
        modeNorm u k * Real.sqrt (waveNormSq v : ℝ) := by
    intro v
    have hcs := complex3_cauchy_schwarz (fun j => starRingEnd ℂ (u k j)) (fun j => (v j : ℂ))
    rw [hnormSq_conj, hnormSq_vec v] at hcs
    calc
      Real.sqrt (Complex.normSq (∑ j : Fin 3, starRingEnd ℂ (u k j) * (v j : ℂ)))
          ≤ Real.sqrt (modeNormSq u k * (waveNormSq v : ℝ)) := Real.sqrt_le_sqrt hcs
      _ = modeNorm u k * Real.sqrt (waveNormSq v : ℝ) :=
            Real.sqrt_mul (modeNormSq_nonneg u k) _
  have hbound_q :
      |triadEnstrophyTransfer u k p| ≤
        (waveNormSq k : ℝ) * rq * modeNorm u k * modeNorm u p * modeNorm u q := by
    rw [hid_q, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    have h1 := abs_re_le_sqrt_normSq
      ((-Complex.I) * ((∑ j : Fin 3, starRingEnd ℂ (u k j) * (q j : ℂ)) *
        (∑ m : Fin 3, u p m * u q m)))
    rw [Complex.normSq_mul, Complex.normSq_neg, Complex.normSq_I, one_mul,
      Complex.normSq_mul, Real.sqrt_mul (Complex.normSq_nonneg _)] at h1
    have h2 : Real.sqrt (Complex.normSq (∑ j : Fin 3, starRingEnd ℂ (u k j) * (q j : ℂ))) *
          Real.sqrt (Complex.normSq (∑ m : Fin 3, u p m * u q m)) ≤
        (modeNorm u k * rq) * (modeNorm u p * modeNorm u q) :=
      mul_le_mul (hdot_bound q) huu (Real.sqrt_nonneg _)
        (mul_nonneg (modeNorm_nonneg u k) (Real.sqrt_nonneg _))
    have h3 := h1.trans h2
    have hwk_nn : 0 ≤ (waveNormSq k : ℝ) := Nat.cast_nonneg _
    calc
      (waveNormSq k : ℝ) *
          |((-Complex.I) * ((∑ j : Fin 3, starRingEnd ℂ (u k j) * (q j : ℂ)) *
            (∑ m : Fin 3, u p m * u q m))).re|
          ≤ (waveNormSq k : ℝ) * ((modeNorm u k * rq) * (modeNorm u p * modeNorm u q)) :=
            mul_le_mul_of_nonneg_left h3 hwk_nn
      _ = (waveNormSq k : ℝ) * rq * modeNorm u k * modeNorm u p * modeNorm u q := by ring
  have hbound_p :
      |triadEnstrophyTransfer u k p| ≤
        (waveNormSq k : ℝ) * rp * modeNorm u k * modeNorm u p * modeNorm u q := by
    rw [hid_p, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    have h1 := abs_re_le_sqrt_normSq
      ((-Complex.I) * (-(∑ j : Fin 3, starRingEnd ℂ (u k j) * (p j : ℂ)) *
        (∑ m : Fin 3, u p m * u q m)))
    rw [Complex.normSq_mul, Complex.normSq_neg, Complex.normSq_I, one_mul,
      Complex.normSq_mul, Complex.normSq_neg, Real.sqrt_mul (Complex.normSq_nonneg _)] at h1
    have h2 : Real.sqrt (Complex.normSq (∑ j : Fin 3, starRingEnd ℂ (u k j) * (p j : ℂ))) *
          Real.sqrt (Complex.normSq (∑ m : Fin 3, u p m * u q m)) ≤
        (modeNorm u k * rp) * (modeNorm u p * modeNorm u q) :=
      mul_le_mul (hdot_bound p) huu (Real.sqrt_nonneg _)
        (mul_nonneg (modeNorm_nonneg u k) (Real.sqrt_nonneg _))
    have h3 := h1.trans h2
    have hwk_nn : 0 ≤ (waveNormSq k : ℝ) := Nat.cast_nonneg _
    calc
      (waveNormSq k : ℝ) *
          |((-Complex.I) * (-(∑ j : Fin 3, starRingEnd ℂ (u k j) * (p j : ℂ)) *
            (∑ m : Fin 3, u p m * u q m))).re|
          ≤ (waveNormSq k : ℝ) * ((modeNorm u k * rp) * (modeNorm u p * modeNorm u q)) :=
            mul_le_mul_of_nonneg_left h3 hwk_nn
      _ = (waveNormSq k : ℝ) * rp * modeNorm u k * modeNorm u p * modeNorm u q := by ring
  have htri : rk ≤ rp + rq := by
    have hkpq : p + q = k := by dsimp [q]; abel
    have h := waveNorm_sqrt_add_le p q
    rwa [hkpq] at h
  have hrk_sq : rk * rk = (waveNormSq k : ℝ) := by
    dsimp [rk]
    rw [← sq, Real.sq_sqrt (Nat.cast_nonneg _)]
  have hrk_nn : 0 ≤ rk := Real.sqrt_nonneg _
  have hamp_nn : 0 ≤ modeNorm u k * modeNorm u p * modeNorm u q :=
    mul_nonneg (mul_nonneg (modeNorm_nonneg u k) (modeNorm_nonneg u p)) (modeNorm_nonneg u q)
  rcases le_total rp rq with hpq | hqp
  · have hk2p : (waveNormSq k : ℝ) * rp ≤ 2 * rk * rp * rq := by
      have h1 : rk * rp ≤ 2 * rp * rq := by
        have : 0 ≤ rp := Real.sqrt_nonneg _
        nlinarith
      calc
        (waveNormSq k : ℝ) * rp = rk * (rk * rp) := by rw [← hrk_sq]; ring
        _ ≤ rk * (2 * rp * rq) := mul_le_mul_of_nonneg_left h1 hrk_nn
        _ = 2 * rk * rp * rq := by ring
    calc
      |triadEnstrophyTransfer u k p|
          ≤ ((waveNormSq k : ℝ) * rp) * (modeNorm u k * modeNorm u p * modeNorm u q) := by
            linarith
      _ ≤ (2 * rk * rp * rq) * (modeNorm u k * modeNorm u p * modeNorm u q) :=
            mul_le_mul_of_nonneg_right hk2p hamp_nn
      _ = 2 * (rk * modeNorm u k) * (rp * modeNorm u p) * (rq * modeNorm u q) := by ring
  · have hk2q : (waveNormSq k : ℝ) * rq ≤ 2 * rk * rp * rq := by
      have h1 : rk * rq ≤ 2 * rp * rq := by
        have : 0 ≤ rq := Real.sqrt_nonneg _
        nlinarith
      calc
        (waveNormSq k : ℝ) * rq = rk * (rk * rq) := by rw [← hrk_sq]; ring
        _ ≤ rk * (2 * rp * rq) := mul_le_mul_of_nonneg_left h1 hrk_nn
        _ = 2 * rk * rp * rq := by ring
    calc
      |triadEnstrophyTransfer u k p|
          ≤ ((waveNormSq k : ℝ) * rq) * (modeNorm u k * modeNorm u p * modeNorm u q) := by
            linarith
      _ ≤ (2 * rk * rp * rq) * (modeNorm u k * modeNorm u p * modeNorm u q) :=
            mul_le_mul_of_nonneg_right hk2q hamp_nn
      _ = 2 * (rk * modeNorm u k) * (rp * modeNorm u p) * (rq * modeNorm u q) := by ring

/-! ### Exact Rayleigh–Ritz Sandwich for Real Symmetric Orbit Matrices -/

theorem orbitMatrixInfNorm_nonneg (D : Finset Wavevector)
    (B : Finset Wavevector → Finset Wavevector → ℝ) :
    0 ≤ orbitMatrixInfNorm D B := by
  dsimp [orbitMatrixInfNorm]
  by_cases h : (orbitSet D).Nonempty
  · simp only [h, ↓reduceDIte]
    rcases h with ⟨α₀, hα₀⟩
    exact (Finset.sum_nonneg fun _ _ => abs_nonneg _).trans
      (Finset.le_sup' (fun α => ∑ β ∈ orbitSet D, |B α β|) hα₀)
  · simp only [h, ↓reduceDIte, le_refl]

theorem row_sum_le_orbitMatrixInfNorm {D : Finset Wavevector}
    {B : Finset Wavevector → Finset Wavevector → ℝ} {α : Finset Wavevector}
    (hα : α ∈ orbitSet D) :
    (∑ β ∈ orbitSet D, |B α β|) ≤ orbitMatrixInfNorm D B := by
  have hne : (orbitSet D).Nonempty := ⟨α, hα⟩
  dsimp [orbitMatrixInfNorm]
  simp only [hne, ↓reduceDIte]
  exact Finset.le_sup' (fun α' => ∑ β ∈ orbitSet D, |B α' β|) hα

theorem orbitMatrixInfNorm_le_iff {D : Finset Wavevector}
    {B : Finset Wavevector → Finset Wavevector → ℝ} {C : ℝ} (hC : 0 ≤ C) :
    orbitMatrixInfNorm D B ≤ C ↔ ∀ α ∈ orbitSet D, (∑ β ∈ orbitSet D, |B α β|) ≤ C := by
  dsimp [orbitMatrixInfNorm]
  by_cases h : (orbitSet D).Nonempty
  · simp only [h, ↓reduceDIte, Finset.sup'_le_iff]
  · simp only [h, ↓reduceDIte]
    have hemp : orbitSet D = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
    simp [hemp, hC]

private theorem symmetric_quadraticForm_abs_le_infNorm (D : Finset Wavevector)
    {V : Finset Wavevector → Finset Wavevector → ℝ}
    (hsym : ∀ α β, V α β = V β α) (x : Finset Wavevector → ℝ) :
    |∑ α ∈ orbitSet D, ∑ β ∈ orbitSet D, x α * V α β * x β| ≤
      orbitMatrixInfNorm D V * (∑ α ∈ orbitSet D, (x α) ^ 2) := by
  have hswap :
      (∑ α ∈ orbitSet D, ∑ β ∈ orbitSet D, |V α β| * (x β) ^ 2) =
        ∑ α ∈ orbitSet D, ∑ β ∈ orbitSet D, |V α β| * (x α) ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => by rw [hsym β α]
  calc
    |∑ α ∈ orbitSet D, ∑ β ∈ orbitSet D, x α * V α β * x β|
        ≤ ∑ α ∈ orbitSet D, ∑ β ∈ orbitSet D, |x α * V α β * x β| :=
          (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun α _ => Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ α ∈ orbitSet D, ∑ β ∈ orbitSet D, (|V α β| * ((x α) ^ 2 + (x β) ^ 2) / 2) := by
          refine Finset.sum_le_sum fun α _ => Finset.sum_le_sum fun β _ => ?_
          have habs : |x α * V α β * x β| = |V α β| * (|x α| * |x β|) := by
            rw [abs_mul, abs_mul]; ring
          rw [habs]
          have hamgm : 2 * (|x α| * |x β|) ≤ (x α) ^ 2 + (x β) ^ 2 := by
            have := sq_nonneg (|x α| - |x β|)
            have hx1 : |x α| ^ 2 = (x α) ^ 2 := sq_abs (x α)
            have hx2 : |x β| ^ 2 = (x β) ^ 2 := sq_abs (x β)
            linarith
          have hv_nn : 0 ≤ |V α β| := abs_nonneg _
          nlinarith
    _ = ∑ α ∈ orbitSet D, ((x α) ^ 2 * ∑ β ∈ orbitSet D, |V α β|) := by
          have hsplit :
              (∑ α ∈ orbitSet D, ∑ β ∈ orbitSet D, (|V α β| * ((x α) ^ 2 + (x β) ^ 2) / 2)) =
                (1 / 2) * (∑ α ∈ orbitSet D, ∑ β ∈ orbitSet D, |V α β| * (x α) ^ 2) +
                  (1 / 2) * (∑ α ∈ orbitSet D, ∑ β ∈ orbitSet D, |V α β| * (x β) ^ 2) := by
            rw [← mul_add, ← Finset.sum_add_distrib, Finset.mul_sum]
            refine Finset.sum_congr rfl fun α _ => ?_
            rw [← Finset.sum_add_distrib, Finset.mul_sum]
            refine Finset.sum_congr rfl fun β _ => by ring
          rw [hsplit, hswap]
          have hhalf :
              (1 / 2 : ℝ) * (∑ α ∈ orbitSet D, ∑ β ∈ orbitSet D, |V α β| * (x α) ^ 2) +
                (1 / 2 : ℝ) * (∑ α ∈ orbitSet D, ∑ β ∈ orbitSet D, |V α β| * (x α) ^ 2) =
              ∑ α ∈ orbitSet D, ∑ β ∈ orbitSet D, |V α β| * (x α) ^ 2 := by ring
          rw [hhalf]
          refine Finset.sum_congr rfl fun α _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun β _ => by ring
    _ ≤ ∑ α ∈ orbitSet D, ((x α) ^ 2 * orbitMatrixInfNorm D V) :=
          Finset.sum_le_sum fun α hα =>
            mul_le_mul_of_nonneg_left (row_sum_le_orbitMatrixInfNorm hα) (sq_nonneg _)
    _ = orbitMatrixInfNorm D V * (∑ α ∈ orbitSet D, (x α) ^ 2) := by
          rw [← Finset.sum_mul, mul_comm]

/-- **Rayleigh Spectral-Radius Schur Upper Bound**:
For every real symmetric matrix `V` on `O(D)` (`V_{α, β} = V_{β, α}`), `ρ(V) ≤ ‖V‖_∞`. -/
theorem orbitSymSpectralRadius_le_infNorm (D : Finset Wavevector)
    {V : Finset Wavevector → Finset Wavevector → ℝ}
    (hsym : ∀ α β, V α β = V β α) :
    orbitSymSpectralRadius D V ≤ orbitMatrixInfNorm D V := by
  refine csSup_le ⟨0, Or.inl rfl⟩ ?_
  rintro q (rfl | ⟨x, hx_pos, rfl⟩)
  · exact orbitMatrixInfNorm_nonneg D V
  · rw [div_le_iff₀ hx_pos]
    exact symmetric_quadraticForm_abs_le_infNorm D hsym x

/-- **Rayleigh Spectral-Radius Entrywise Lower Bound**:
For every real symmetric matrix `V` on `O(D)` and every pair `α, β ∈ O(D)`, `|V_{α, β}| ≤ ρ(V)`. -/
theorem abs_entry_le_orbitSymSpectralRadius {D : Finset Wavevector}
    {V : Finset Wavevector → Finset Wavevector → ℝ}
    (hsym : ∀ γ δ, V γ δ = V δ γ)
    {α β : Finset Wavevector} (hα : α ∈ orbitSet D) (hβ : β ∈ orbitSet D) :
    |V α β| ≤ orbitSymSpectralRadius D V := by
  let S : Set ℝ := {0} ∪ {q : ℝ | ∃ x : Finset Wavevector → ℝ,
    0 < (∑ γ ∈ orbitSet D, (x γ) ^ 2) ∧
    q = |∑ γ ∈ orbitSet D, ∑ δ ∈ orbitSet D, x γ * V γ δ * x δ| /
          (∑ γ ∈ orbitSet D, (x γ) ^ 2)}
  have hbdd : BddAbove S := by
    refine ⟨orbitMatrixInfNorm D V, ?_⟩
    rintro q (rfl | ⟨x, hx_pos, rfl⟩)
    · exact orbitMatrixInfNorm_nonneg D V
    · rw [div_le_iff₀ hx_pos]
      exact symmetric_quadraticForm_abs_le_infNorm D hsym x
  by_cases hαβ : α = β
  · subst hαβ
    let x : Finset Wavevector → ℝ := fun γ => if γ = α then 1 else 0
    have hnorm : (∑ γ ∈ orbitSet D, (x γ) ^ 2) = 1 := by
      have hterm : ∀ γ ∈ orbitSet D, (x γ) ^ 2 = if γ = α then (1 : ℝ) else 0 := by
        intro γ _; dsimp [x]; split_ifs <;> norm_num
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' (orbitSet D) α (fun _ => (1 : ℝ)),
        if_true_eq hα]
    have hqform : (∑ γ ∈ orbitSet D, ∑ δ ∈ orbitSet D, x γ * V γ δ * x δ) = V α α := by
      have router : ∀ γ ∈ orbitSet D,
          (∑ δ ∈ orbitSet D, x γ * V γ δ * x δ) = if γ = α then V α α else 0 := by
        intro γ _
        by_cases hγα : γ = α
        · subst hγα
          rw [if_true_eq rfl]
          have hinner : ∀ δ ∈ orbitSet D, x γ * V γ δ * x δ = if δ = γ then V γ γ else 0 := by
            intro δ _; dsimp [x]; rw [if_true_eq rfl]
            by_cases hδ : δ = γ
            · subst hδ; rw [if_true_eq rfl, if_true_eq rfl]; ring
            · rw [if_false_eq hδ, if_false_eq hδ]; ring
          rw [Finset.sum_congr rfl hinner,
            Finset.sum_ite_eq' (orbitSet D) γ (fun _ => V γ γ), if_true_eq hα]
        · rw [if_false_eq hγα]
          have h0 : ∀ δ ∈ orbitSet D, x γ * V γ δ * x δ = 0 := by
            intro δ _; dsimp [x]; rw [if_false_eq hγα]; ring
          rw [Finset.sum_congr rfl h0, Finset.sum_const_zero]
      rw [Finset.sum_congr rfl router,
        Finset.sum_ite_eq' (orbitSet D) α (fun _ => V α α), if_true_eq hα]
    have hmem : |V α α| ∈ S := by
      right
      refine ⟨x, by rw [hnorm]; norm_num, ?_⟩
      rw [hqform, hnorm, div_one]
    exact le_csSup hbdd hmem
  · let xPlus : Finset Wavevector → ℝ := fun γ => if γ = α then 1 else if γ = β then 1 else 0
    let xMinus : Finset Wavevector → ℝ := fun γ => if γ = α then 1 else if γ = β then -1 else 0
    have heval : ∀ c : ℝ,
        let xc : Finset Wavevector → ℝ := fun γ => if γ = α then 1 else if γ = β then c else 0
        (∑ γ ∈ orbitSet D, (xc γ) ^ 2) = 1 + c ^ 2 ∧
        (∑ γ ∈ orbitSet D, ∑ δ ∈ orbitSet D, xc γ * V γ δ * xc δ) =
          V α α + c ^ 2 * V β β + 2 * c * V α β := by
      intro c xc
      have hpair_sub : ({α, β} : Finset (Finset Wavevector)) ⊆ orbitSet D := by
        intro γ hγ
        rcases Finset.mem_insert.mp hγ with rfl | hβ'
        · exact hα
        · rw [Finset.mem_singleton.mp hβ']; exact hβ
      have houtside : ∀ γ ∈ orbitSet D, γ ∉ ({α, β} : Finset (Finset Wavevector)) → xc γ = 0 := by
        intro γ _ hnot
        have h1 : γ ≠ α := fun h => hnot (Finset.mem_insert.mpr (Or.inl h))
        have h2 : γ ≠ β := fun h =>
          hnot (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr h)))
        dsimp [xc]; rw [if_false_eq h1, if_false_eq h2]
      have hα_not_β : α ∉ ({β} : Finset (Finset Wavevector)) := by
        rw [Finset.mem_singleton]; exact hαβ
      have hxc_α : xc α = 1 := by dsimp [xc]; rw [if_true_eq rfl]
      have hxc_β : xc β = c := by
        dsimp [xc]
        have hβα : β ≠ α := Ne.symm hαβ
        rw [if_false_eq hβα, if_true_eq rfl]
      have hnorm : (∑ γ ∈ orbitSet D, (xc γ) ^ 2) = 1 + c ^ 2 := by
        rw [← Finset.sum_subset hpair_sub (fun γ hγ hnot => by rw [houtside γ hγ hnot]; norm_num),
          Finset.sum_insert hα_not_β, Finset.sum_singleton, hxc_α, hxc_β]
        ring
      have hquad : (∑ γ ∈ orbitSet D, ∑ δ ∈ orbitSet D, xc γ * V γ δ * xc δ) =
          V α α + c ^ 2 * V β β + 2 * c * V α β := by
        rw [← Finset.sum_subset hpair_sub (fun γ hγ hnot => by
          have h0 : ∀ δ ∈ orbitSet D, xc γ * V γ δ * xc δ = 0 := fun δ _ => by
            rw [houtside γ hγ hnot]; ring
          rw [Finset.sum_congr rfl h0, Finset.sum_const_zero])]
        have hinner : ∀ γ ∈ ({α, β} : Finset (Finset Wavevector)),
            (∑ δ ∈ orbitSet D, xc γ * V γ δ * xc δ) =
              xc γ * V γ α * 1 + xc γ * V γ β * c := by
          intro γ _
          rw [← Finset.sum_subset hpair_sub (fun δ hδ hnot => by
            rw [houtside δ hδ hnot]; ring),
            Finset.sum_insert hα_not_β, Finset.sum_singleton, hxc_α, hxc_β]
        rw [Finset.sum_congr rfl hinner, Finset.sum_insert hα_not_β, Finset.sum_singleton,
          hxc_α, hxc_β, hsym β α]
        ring
      exact ⟨hnorm, hquad⟩
    rcases heval 1 with ⟨hnorm_p, hquad_p⟩
    rcases heval (-1) with ⟨hnorm_m, hquad_m⟩
    have hmem_p : |V α α + V β β + 2 * V α β| / 2 ∈ S := by
      right
      refine ⟨xPlus, by dsimp [xPlus]; rw [hnorm_p]; norm_num, ?_⟩
      dsimp [xPlus]; rw [hquad_p, hnorm_p]; ring_nf
    have hmem_m : |V α α + V β β - 2 * V α β| / 2 ∈ S := by
      right
      refine ⟨xMinus, by dsimp [xMinus]; rw [hnorm_m]; norm_num, ?_⟩
      dsimp [xMinus]; rw [hquad_m, hnorm_m]
      have h1 : V α α + (-1 : ℝ) ^ 2 * V β β + 2 * (-1) * V α β = V α α + V β β - 2 * V α β := by
        ring
      have h2 : (1 : ℝ) + (-1 : ℝ) ^ 2 = 2 := by norm_num
      rw [h1, h2]
    have hle_p : |V α α + V β β + 2 * V α β| / 2 ≤ orbitSymSpectralRadius D V :=
      le_csSup hbdd hmem_p
    have hle_m : |V α α + V β β - 2 * V α β| / 2 ≤ orbitSymSpectralRadius D V :=
      le_csSup hbdd hmem_m
    have htri : 2 * |V α β| ≤
        |V α α + V β β + 2 * V α β| / 2 + |V α α + V β β - 2 * V α β| / 2 := by
      have h4 : |4 * V α β| ≤
          |V α α + V β β + 2 * V α β| + |-(V α α + V β β - 2 * V α β)| := by
        have heq : 4 * V α β =
            (V α α + V β β + 2 * V α β) + (-(V α α + V β β - 2 * V α β)) := by ring
        rw [heq]; exact abs_add_le _ _
      rw [abs_neg, abs_mul, show |(4 : ℝ)| = 4 by norm_num] at h4
      linarith
    linarith

/-! ### Universal `s ≥ 1` Uniform Row, Column, and Symmetrized Stretching Bounds -/

private theorem conv_amgm_bound (D : Finset Wavevector) (w : Wavevector → ℝ)
    {M : ℝ} (hsum : (∑ m ∈ D, (w m) ^ 2) ≤ M ^ 2) (k : Wavevector) :
    (∑ p ∈ D.filter (fun p => k - p ∈ D), w p * w (k - p)) ≤ M ^ 2 := by
  let F := D.filter (fun p => k - p ∈ D)
  have h1 : (∑ p ∈ F, (w p) ^ 2) ≤ M ^ 2 :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ D)
      (fun _ _ _ => sq_nonneg _)).trans hsum
  have hinj : Function.Injective (fun p : Wavevector => k - p) := by
    intro p₁ p₂ h
    funext i
    have hi := congrFun h i
    dsimp at hi
    omega
  have himg_sub : F.image (fun p => k - p) ⊆ D := by
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
    exact (Finset.mem_filter.mp hp).2
  have h2 : (∑ p ∈ F, (w (k - p)) ^ 2) ≤ M ^ 2 := by
    rw [← Finset.sum_image (f := fun q => (w q) ^ 2) (fun p₁ _ p₂ _ h => hinj h)]
    exact (Finset.sum_le_sum_of_subset_of_nonneg himg_sub (fun _ _ _ => sq_nonneg _)).trans hsum
  calc
    (∑ p ∈ F, w p * w (k - p))
        ≤ ∑ p ∈ F, (((w p) ^ 2 + (w (k - p)) ^ 2) / 2) := by
          refine Finset.sum_le_sum fun p _ => ?_
          have := sq_nonneg (w p - w (k - p))
          linarith
    _ = ((∑ p ∈ F, (w p) ^ 2) + (∑ p ∈ F, (w (k - p)) ^ 2)) / 2 := by
          simp only [div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_add_distrib]
    _ ≤ M ^ 2 := by linarith

private theorem conv_amgm_target_bound (D : Finset Wavevector) (w : Wavevector → ℝ)
    {M : ℝ} (hsum : (∑ m ∈ D, (w m) ^ 2) ≤ M ^ 2) (p : Wavevector) :
    (∑ k ∈ D.filter (fun k => k - p ∈ D), w k * w (k - p)) ≤ M ^ 2 := by
  let F := D.filter (fun k => k - p ∈ D)
  have h1 : (∑ k ∈ F, (w k) ^ 2) ≤ M ^ 2 :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ D)
      (fun _ _ _ => sq_nonneg _)).trans hsum
  have hinj : Function.Injective (fun k : Wavevector => k - p) := by
    intro k₁ k₂ h
    funext i
    have hi := congrFun h i
    dsimp at hi
    omega
  have himg_sub : F.image (fun k => k - p) ⊆ D := by
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨k, hk, rfl⟩
    exact (Finset.mem_filter.mp hk).2
  have h2 : (∑ k ∈ F, (w (k - p)) ^ 2) ≤ M ^ 2 := by
    rw [← Finset.sum_image (f := fun q => (w q) ^ 2) (fun k₁ _ k₂ _ h => hinj h)]
    exact (Finset.sum_le_sum_of_subset_of_nonneg himg_sub (fun _ _ _ => sq_nonneg _)).trans hsum
  calc
    (∑ k ∈ F, w k * w (k - p))
        ≤ ∑ k ∈ F, (((w k) ^ 2 + (w (k - p)) ^ 2) / 2) := by
          refine Finset.sum_le_sum fun k _ => ?_
          have := sq_nonneg (w k - w (k - p))
          linarith
    _ = ((∑ k ∈ F, (w k) ^ 2) + (∑ k ∈ F, (w (k - p)) ^ 2)) / 2 := by
          simp only [div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_add_distrib]
    _ ≤ M ^ 2 := by linarith

/-- **Core Enstrophy-Level (`s = 1`) Two-Sided Transfer & Symmetrized Stretching Theorem**:
For **every** `O_h`-invariant finite truncation `D ⊂ ℤ³ \ {0}` and **every** divergence-free
velocity field `u` with `∑_{k ∈ D} |k|² |û_k|² ≤ M²` (`M ≥ 0`):
* `‖M_D(u)‖_∞ ≤ 2 M³`,
* `‖M_D(u)^T‖_∞ ≤ (7 / 3) M³`,
* `ρ(V_D(u)) ≤ ‖V_D(u)‖_∞ ≤ (13 / 6) M³`. -/
theorem uniform_enstrophy_twoSided_orbitStretching_bounds
    {D : Finset Wavevector} (hD : IsOctahedralTruncation D)
    {u : FourierVelocity} (hdiv : IsDivergenceFree D u)
    {M : ℝ} (hM : 0 ≤ M)
    (henst : (∑ k ∈ D, (waveNormSq k : ℝ) * modeNormSq u k) ≤ M ^ 2) :
    orbitMatrixInfNorm D (rawOrbitTransfer D u) ≤ 2 * M ^ 3 ∧
    orbitColumnInfNorm D (rawOrbitTransfer D u) ≤ (7 / 3) * M ^ 3 ∧
    orbitMatrixInfNorm D (symOrbitStretching D u) ≤ (13 / 6) * M ^ 3 ∧
    orbitSymSpectralRadius D (symOrbitStretching D u) ≤ (13 / 6) * M ^ 3 := by
  let w : Wavevector → ℝ := fun m => Real.sqrt (waveNormSq m : ℝ) * modeNorm u m
  have hw_nn : ∀ m : Wavevector, 0 ≤ w m :=
    fun m => mul_nonneg (Real.sqrt_nonneg _) (modeNorm_nonneg u m)
  have hw_sq : ∀ m : Wavevector, (w m) ^ 2 = (waveNormSq m : ℝ) * modeNormSq u m := by
    intro m; dsimp [w]; rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), modeNorm_sq]
  have hw_sum : (∑ m ∈ D, (w m) ^ 2) ≤ M ^ 2 := by simpa [hw_sq] using henst
  have hw_pt : ∀ m ∈ D, w m ≤ M := by
    intro m hm
    have hsq_le : (w m) ^ 2 ≤ M ^ 2 :=
      (Finset.single_le_sum (fun l _ => sq_nonneg (w l)) hm).trans hw_sum
    rw [← Real.sqrt_sq (hw_nn m), ← Real.sqrt_sq hM]
    exact Real.sqrt_le_sqrt hsq_le
  have hrow : orbitMatrixInfNorm D (rawOrbitTransfer D u) ≤ 2 * M ^ 3 := by
    rw [orbitMatrixInfNorm_le_iff (by positivity)]
    intro α hα
    rcases Finset.mem_image.mp hα with ⟨k₀, hk₀, rfl⟩
    have hk₀_ne : k₀ ≠ 0 := fun h0 => hD.1 (h0 ▸ hk₀)
    have hcard_pos : (0 : ℝ) < ((octOrbit k₀).card : ℝ) := by
      have := six_le_card_octOrbit hk₀_ne
      exact_mod_cast (by omega : 0 < (octOrbit k₀).card)
    have hα_sub : octOrbit k₀ ⊆ D := octOrbit_subset_of_mem hD hk₀
    have hentry_le : ∀ β ∈ orbitSet D,
        |rawOrbitTransfer D u (octOrbit k₀) β| ≤
          (1 / ((octOrbit k₀).card : ℝ)) *
            ∑ k ∈ octOrbit k₀, ∑ p ∈ β,
              (if k - p ∈ D then 2 * w k * w p * w (k - p) else 0) := by
      intro β _
      dsimp [rawOrbitTransfer]
      rw [abs_mul, abs_of_pos (one_div_pos.mpr hcard_pos)]
      refine mul_le_mul_of_nonneg_left ?_ (le_of_lt (one_div_pos.mpr hcard_pos))
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine Finset.sum_le_sum fun k hk => ?_
      have hk_D : k ∈ D := hα_sub hk
      have hk_ne : k ≠ 0 := fun h0 => hD.1 (h0 ▸ hk_D)
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [← Finset.sum_filter]
      refine Finset.sum_le_sum fun p _ =>
        abs_triadEnstrophyTransfer_le_two_enstrophyProduct hk_ne (hdiv k hk_D) p
    calc
      (∑ β ∈ orbitSet D, |rawOrbitTransfer D u (octOrbit k₀) β|)
          ≤ ∑ β ∈ orbitSet D,
              ((1 / ((octOrbit k₀).card : ℝ)) *
                ∑ k ∈ octOrbit k₀, ∑ p ∈ β,
                  (if k - p ∈ D then 2 * w k * w p * w (k - p) else 0)) :=
            Finset.sum_le_sum hentry_le
      _ = (1 / ((octOrbit k₀).card : ℝ)) *
            ∑ k ∈ octOrbit k₀, ∑ β ∈ orbitSet D, ∑ p ∈ β,
              (if k - p ∈ D then 2 * w k * w p * w (k - p) else 0) := by
            rw [← Finset.mul_sum, Finset.sum_comm]
      _ = (1 / ((octOrbit k₀).card : ℝ)) *
            ∑ k ∈ octOrbit k₀, (2 * w k) *
              (∑ p ∈ D.filter (fun p => k - p ∈ D), w p * w (k - p)) := by
            apply congrArg ((1 / ((octOrbit k₀).card : ℝ)) * ·)
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [sum_orbitSet_sum_eq hD (fun p => if k - p ∈ D then 2 * w k * w p * w (k - p) else 0),
              Finset.sum_filter, Finset.mul_sum]
            refine Finset.sum_congr rfl fun p _ => ?_
            split_ifs <;> ring
      _ ≤ (1 / ((octOrbit k₀).card : ℝ)) * ∑ _k ∈ octOrbit k₀, (2 * M) * M ^ 2 := by
            refine mul_le_mul_of_nonneg_left ?_ (le_of_lt (one_div_pos.mpr hcard_pos))
            refine Finset.sum_le_sum fun k hk => ?_
            have hwk : 2 * w k ≤ 2 * M := by linarith [hw_pt k (hα_sub hk)]
            have hconv := conv_amgm_bound D w hw_sum k
            exact mul_le_mul hwk hconv
              (Finset.sum_nonneg fun p _ => mul_nonneg (hw_nn p) (hw_nn (k - p)))
              (by positivity)
      _ = 2 * M ^ 3 := by
            rw [Finset.sum_const, nsmul_eq_mul]
            have hne : ((octOrbit k₀).card : ℝ) ≠ 0 := ne_of_gt hcard_pos
            calc (1 / ((octOrbit k₀).card : ℝ)) * (((octOrbit k₀).card : ℝ) * (2 * M * M ^ 2))
                = (((octOrbit k₀).card : ℝ) / ((octOrbit k₀).card : ℝ)) * (2 * M ^ 3) := by ring
              _ = 1 * (2 * M ^ 3) := by rw [div_self hne]
              _ = 2 * M ^ 3 := one_mul _
  have hcol : orbitColumnInfNorm D (rawOrbitTransfer D u) ≤ (7 / 3) * M ^ 3 := by
    dsimp [orbitColumnInfNorm]
    rw [orbitMatrixInfNorm_le_iff (by positivity)]
    intro β hβ
    rcases Finset.mem_image.mp hβ with ⟨p₀, hp₀, rfl⟩
    have hβ_sub : octOrbit p₀ ⊆ D := octOrbit_subset_of_mem hD hp₀
    have hentry_col : ∀ α ∈ orbitSet D,
        |rawOrbitTransfer D u α (octOrbit p₀)| ≤
          (1 / 6 : ℝ) *
            ∑ k ∈ α, ∑ p ∈ octOrbit p₀,
              (if k - p ∈ D then 2 * w k * w p * w (k - p) else 0) := by
      intro α hα
      rcases Finset.mem_image.mp hα with ⟨k₀, hk₀, rfl⟩
      have hk₀_ne : k₀ ≠ 0 := fun h0 => hD.1 (h0 ▸ hk₀)
      have h6_nat : 6 ≤ (octOrbit k₀).card := six_le_card_octOrbit hk₀_ne
      have h6_real : (6 : ℝ) ≤ ((octOrbit k₀).card : ℝ) := by exact_mod_cast h6_nat
      have hinv_le : 1 / ((octOrbit k₀).card : ℝ) ≤ (1 / 6 : ℝ) :=
        one_div_le_one_div_of_le (by norm_num) h6_real
      have hα_sub : octOrbit k₀ ⊆ D := octOrbit_subset_of_mem hD hk₀
      dsimp [rawOrbitTransfer]
      rw [abs_mul, abs_of_pos (one_div_pos.mpr (by linarith))]
      have hsum_abs :
          |∑ k ∈ octOrbit k₀, ∑ p ∈ (octOrbit p₀).filter (fun p => k - p ∈ D),
              triadEnstrophyTransfer u k p| ≤
            ∑ k ∈ octOrbit k₀, ∑ p ∈ octOrbit p₀,
              (if k - p ∈ D then 2 * w k * w p * w (k - p) else 0) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        refine Finset.sum_le_sum fun k hk => ?_
        have hk_D : k ∈ D := hα_sub hk
        have hk_ne : k ≠ 0 := fun h0 => hD.1 (h0 ▸ hk_D)
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        rw [← Finset.sum_filter]
        refine Finset.sum_le_sum fun p _ =>
          abs_triadEnstrophyTransfer_le_two_enstrophyProduct hk_ne (hdiv k hk_D) p
      exact mul_le_mul hinv_le hsum_abs (abs_nonneg _) (by norm_num)
    have hβ_w_sum : (∑ p ∈ octOrbit p₀, w p) ≤ 7 * M := by
      have hcs : (∑ p ∈ octOrbit p₀, w p) ^ 2 ≤
          ((octOrbit p₀).card : ℝ) * ∑ p ∈ octOrbit p₀, (w p) ^ 2 := by
        have h1 := sq_sum_sqrt_le_card_mul_sum (octOrbit p₀) (fun p => (w p) ^ 2)
          (fun p _ => sq_nonneg _)
        have hsqrt : ∀ p ∈ octOrbit p₀, Real.sqrt ((w p) ^ 2) = w p :=
          fun p _ => Real.sqrt_sq (hw_nn p)
        rwa [Finset.sum_congr rfl hsqrt] at h1
      have hcard48 : ((octOrbit p₀).card : ℝ) ≤ 48 := by exact_mod_cast card_octOrbit_le_48 p₀
      have hsub_sum : (∑ p ∈ octOrbit p₀, (w p) ^ 2) ≤ M ^ 2 :=
        (Finset.sum_le_sum_of_subset_of_nonneg hβ_sub (fun _ _ _ => sq_nonneg _)).trans hw_sum
      have hsq49 : (∑ p ∈ octOrbit p₀, w p) ^ 2 ≤ (7 * M) ^ 2 := by
        calc
          (∑ p ∈ octOrbit p₀, w p) ^ 2
              ≤ ((octOrbit p₀).card : ℝ) * ∑ p ∈ octOrbit p₀, (w p) ^ 2 := hcs
          _ ≤ 48 * M ^ 2 := mul_le_mul hcard48 hsub_sum
                (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by norm_num)
          _ ≤ (7 * M) ^ 2 := by nlinarith
      rw [← Real.sqrt_sq (Finset.sum_nonneg fun p _ => hw_nn p),
        ← Real.sqrt_sq (by positivity : 0 ≤ 7 * M)]
      exact Real.sqrt_le_sqrt hsq49
    calc
      (∑ α ∈ orbitSet D, |rawOrbitTransfer D u α (octOrbit p₀)|)
          ≤ ∑ α ∈ orbitSet D,
              ((1 / 6 : ℝ) *
                ∑ k ∈ α, ∑ p ∈ octOrbit p₀,
                  (if k - p ∈ D then 2 * w k * w p * w (k - p) else 0)) :=
            Finset.sum_le_sum hentry_col
      _ = (1 / 6 : ℝ) *
            ∑ k ∈ D, ∑ p ∈ octOrbit p₀,
              (if k - p ∈ D then 2 * w k * w p * w (k - p) else 0) := by
            rw [← Finset.mul_sum,
              sum_orbitSet_sum_eq hD
                (fun k => ∑ p ∈ octOrbit p₀,
                  (if k - p ∈ D then 2 * w k * w p * w (k - p) else 0))]
      _ = (1 / 3 : ℝ) *
            ∑ p ∈ octOrbit p₀, w p *
              (∑ k ∈ D.filter (fun k => k - p ∈ D), w k * w (k - p)) := by
            rw [Finset.sum_comm]
            have hfactor :
                (∑ p ∈ octOrbit p₀, ∑ k ∈ D,
                    (if k - p ∈ D then 2 * w k * w p * w (k - p) else 0)) =
                  2 * ∑ p ∈ octOrbit p₀, w p *
                    (∑ k ∈ D.filter (fun k => k - p ∈ D), w k * w (k - p)) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun p _ => ?_
              rw [Finset.sum_filter]
              have : 2 * (w p * ∑ x ∈ D, (if x - p ∈ D then w x * w (x - p) else 0)) =
                  (2 * w p) * ∑ x ∈ D, (if x - p ∈ D then w x * w (x - p) else 0) := by ring
              rw [this, Finset.mul_sum]
              refine Finset.sum_congr rfl fun k _ => ?_
              split_ifs <;> ring
            rw [hfactor]; ring
      _ ≤ (1 / 3 : ℝ) * ∑ p ∈ octOrbit p₀, w p * M ^ 2 := by
            refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
            refine Finset.sum_le_sum fun p _ =>
              mul_le_mul_of_nonneg_left (conv_amgm_target_bound D w hw_sum p) (hw_nn p)
      _ = (1 / 3 : ℝ) * ((∑ p ∈ octOrbit p₀, w p) * M ^ 2) := by rw [← Finset.sum_mul]
      _ ≤ (1 / 3 : ℝ) * ((7 * M) * M ^ 2) := by
            refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
            exact mul_le_mul_of_nonneg_right hβ_w_sum (sq_nonneg M)
      _ = (7 / 3) * M ^ 3 := by ring
  have hsym_inf : orbitMatrixInfNorm D (symOrbitStretching D u) ≤ (13 / 6) * M ^ 3 := by
    rw [orbitMatrixInfNorm_le_iff (by positivity)]
    intro α hα
    have hr := (row_sum_le_orbitMatrixInfNorm hα).trans hrow
    have hc : (∑ β ∈ orbitSet D, |rawOrbitTransfer D u β α|) ≤ (7 / 3) * M ^ 3 := by
      have h1 : (∑ β ∈ orbitSet D, |(fun β' α' => rawOrbitTransfer D u α' β') α β|) ≤
          orbitMatrixInfNorm D (fun β' α' => rawOrbitTransfer D u α' β') :=
        row_sum_le_orbitMatrixInfNorm (B := fun β' α' => rawOrbitTransfer D u α' β') hα
      exact h1.trans hcol
    calc
      (∑ β ∈ orbitSet D, |symOrbitStretching D u α β|)
          ≤ ∑ β ∈ orbitSet D,
              ((|rawOrbitTransfer D u α β| + |rawOrbitTransfer D u β α|) / 2) := by
            refine Finset.sum_le_sum fun β _ => ?_
            dsimp [symOrbitStretching]
            rw [abs_div, show |(2 : ℝ)| = 2 by norm_num]
            linarith [abs_add_le (rawOrbitTransfer D u α β) (rawOrbitTransfer D u β α)]
      _ = ((∑ β ∈ orbitSet D, |rawOrbitTransfer D u α β|) +
            (∑ β ∈ orbitSet D, |rawOrbitTransfer D u β α|)) / 2 := by
            simp only [div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_add_distrib]
      _ ≤ (2 * M ^ 3 + (7 / 3) * M ^ 3) / 2 := by linarith
      _ = (13 / 6) * M ^ 3 := by ring
  have hrho : orbitSymSpectralRadius D (symOrbitStretching D u) ≤ (13 / 6) * M ^ 3 :=
    (orbitSymSpectralRadius_le_infNorm D
      (fun α β => (orbitTransfer_decomposition D u α β).2.2)).trans hsym_inf
  exact ⟨hrow, hcol, hsym_inf, hrho⟩

/-- **Universal Uniform-in-`N` and Uniform-in-`s` (`s ≥ 1`) Sobolev Orbit-Stretching Theorem**
(Upgrading `arXiv:2604.12188v1` Theorem 6.5 from `2 < s < 3` to **all `s ≥ 1`**, removing the
`s < 3` singular-integral restriction of Remark 6.4, closing the open column-sum and symmetric-part
gap of Remarks 5.3 & 6.6, and upgrading `arXiv:2603.23293v1` Theorem 7.2 from `s > 2` to `s ≥ 1`
on arbitrary `O_h`-invariant truncations `D`, including both `Λ_N^cube` and `Λ_N^sph`):
For every `O_h`-invariant finite truncation `D ⊂ ℤ³ \ {0}`, every `s ≥ 1`, and every
divergence-free velocity field `u` with `‖u‖_{H^s}² ≤ M²` (`M ≥ 0`),
`‖M_D(u)‖_∞ ≤ 2 M³`, `‖M_D(u)^T‖_∞ ≤ (7 / 3) M³`, and
`ρ(V_D(u)) ≤ ‖V_D(u)‖_∞ ≤ (13 / 6) M³`. -/
theorem uniform_sobolev_ge_one_orbitStretching_bounds
    {D : Finset Wavevector} (hD : IsOctahedralTruncation D)
    {s M : ℝ} (hs : 1 ≤ s) (hM : 0 ≤ M)
    {u : FourierVelocity} (hdiv : IsDivergenceFree D u)
    (hsob : sobolevNormSq D s u ≤ M ^ 2) :
    orbitMatrixInfNorm D (rawOrbitTransfer D u) ≤ 2 * M ^ 3 ∧
    orbitColumnInfNorm D (rawOrbitTransfer D u) ≤ (7 / 3) * M ^ 3 ∧
    orbitMatrixInfNorm D (symOrbitStretching D u) ≤ (13 / 6) * M ^ 3 ∧
    orbitSymSpectralRadius D (symOrbitStretching D u) ≤ (13 / 6) * M ^ 3 := by
  have henst : (∑ k ∈ D, (waveNormSq k : ℝ) * modeNormSq u k) ≤ M ^ 2 := by
    refine (Finset.sum_le_sum fun k hk => ?_).trans hsob
    have hk_ne : k ≠ 0 := fun h0 => hD.1 (h0 ▸ hk)
    have h1_le : (1 : ℝ) ≤ (waveNormSq k : ℝ) := by exact_mod_cast one_le_waveNormSq hk_ne
    have hrpow : (waveNormSq k : ℝ) ≤ (waveNormSq k : ℝ) ^ s := by
      have := Real.rpow_le_rpow_of_exponent_le h1_le hs
      rwa [Real.rpow_one] at this
    exact mul_le_mul_of_nonneg_right hrpow (modeNormSq_nonneg u k)
  exact uniform_enstrophy_twoSided_orbitStretching_bounds hD hdiv hM henst

/-- **Low-Regularity (`0 ≤ s ≤ 1`) Deterministic Upper Bound on `O_h`-Invariant Subdomains of
`Λ_N^cube`**:
For every `N ≥ 1`, every `O_h`-invariant `D ⊆ Λ_N^cube`, every `0 ≤ s ≤ 1`, and every
divergence-free `u` with `‖u‖_{H^s}² ≤ M²` (`M ≥ 0`),
`ρ(V_D(u)) ≤ ‖V_D(u)‖_∞ ≤ (52 / 3) M³ N^(3 - 3s)`. -/
theorem low_regularity_orbitStretching_upper_bound
    {N : ℕ} (hN : 1 ≤ N) {D : Finset Wavevector}
    (hD : IsOctahedralTruncation D) (hsub : D ⊆ cubicLattice N)
    {s M : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hM : 0 ≤ M)
    {u : FourierVelocity} (hdiv : IsDivergenceFree D u)
    (hsob : sobolevNormSq D s u ≤ M ^ 2) :
    orbitMatrixInfNorm D (symOrbitStretching D u) ≤
      (52 / 3) * M ^ 3 * ((N : ℝ) ^ (3 - 3 * s)) ∧
    orbitSymSpectralRadius D (symOrbitStretching D u) ≤
      (52 / 3) * M ^ 3 * ((N : ℝ) ^ (3 - 3 * s)) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have h2N_pos : (0 : ℝ) < 2 * (N : ℝ) := by positivity
  let Meff : ℝ := ((2 * (N : ℝ)) ^ (1 - s)) * M
  have hMeff_nn : 0 ≤ Meff := mul_nonneg (Real.rpow_nonneg (le_of_lt h2N_pos) _) hM
  have henst : (∑ k ∈ D, (waveNormSq k : ℝ) * modeNormSq u k) ≤ Meff ^ 2 := by
    have hpt : ∀ k ∈ D,
        (waveNormSq k : ℝ) * modeNormSq u k ≤
          ((2 * (N : ℝ)) ^ (2 * (1 - s))) * (((waveNormSq k : ℝ) ^ s) * modeNormSq u k) := by
      intro k hk
      have hk_ne : k ≠ 0 := fun h0 => hD.1 (h0 ▸ hk)
      have hk_pos : (0 : ℝ) < (waveNormSq k : ℝ) := by exact_mod_cast (one_le_waveNormSq hk_ne)
      rcases mem_cubicLattice_iff.mp (hsub hk) with ⟨_, hksup⟩
      have hnorm_le_nat : waveNormSq k ≤ (2 * N) ^ 2 := by
        have h3 := waveNormSq_le_three_mul_waveSupNorm_sq k
        have hsup_sq : (waveSupNorm k) ^ 2 ≤ N ^ 2 := Nat.pow_le_pow_left hksup 2
        nlinarith
      have hnorm_le : (waveNormSq k : ℝ) ≤ (2 * (N : ℝ)) ^ 2 := by exact_mod_cast hnorm_le_nat
      have hsplit : (waveNormSq k : ℝ) =
          ((waveNormSq k : ℝ) ^ (1 - s)) * ((waveNormSq k : ℝ) ^ s) := by
        rw [← Real.rpow_add hk_pos, sub_add_cancel, Real.rpow_one]
      have h1s_nn : 0 ≤ 1 - s := by linarith
      have hrpow_le : ((waveNormSq k : ℝ) ^ (1 - s)) ≤ (2 * (N : ℝ)) ^ (2 * (1 - s)) := by
        calc
          ((waveNormSq k : ℝ) ^ (1 - s))
              ≤ (((2 * (N : ℝ)) ^ 2) ^ (1 - s)) :=
                Real.rpow_le_rpow (le_of_lt hk_pos) hnorm_le h1s_nn
          _ = (2 * (N : ℝ)) ^ (2 * (1 - s)) := by
                rw [← Real.rpow_natCast (2 * (N : ℝ)) 2,
                  ← Real.rpow_mul (le_of_lt h2N_pos)]
                norm_num
      calc (waveNormSq k : ℝ) * modeNormSq u k
          = ((waveNormSq k : ℝ) ^ (1 - s)) * (((waveNormSq k : ℝ) ^ s) * modeNormSq u k) := by
              rw [← mul_assoc, ← hsplit]
        _ ≤ ((2 * (N : ℝ)) ^ (2 * (1 - s))) * (((waveNormSq k : ℝ) ^ s) * modeNormSq u k) :=
              mul_le_mul_of_nonneg_right hrpow_le
                (mul_nonneg (Real.rpow_nonneg (le_of_lt hk_pos) s) (modeNormSq_nonneg u k))
    calc
      (∑ k ∈ D, (waveNormSq k : ℝ) * modeNormSq u k)
          ≤ ∑ k ∈ D, ((2 * (N : ℝ)) ^ (2 * (1 - s))) *
              (((waveNormSq k : ℝ) ^ s) * modeNormSq u k) := Finset.sum_le_sum hpt
      _ = ((2 * (N : ℝ)) ^ (2 * (1 - s))) * sobolevNormSq D s u := by
            rw [← Finset.mul_sum]; rfl
      _ ≤ ((2 * (N : ℝ)) ^ (2 * (1 - s))) * M ^ 2 :=
            mul_le_mul_of_nonneg_left hsob (Real.rpow_nonneg (le_of_lt h2N_pos) _)
      _ = Meff ^ 2 := by
            dsimp [Meff]
            rw [mul_pow, ← Real.rpow_natCast ((2 * (N : ℝ)) ^ (1 - s)) 2,
              ← Real.rpow_mul (le_of_lt h2N_pos)]
            congr 2; ring
  rcases uniform_enstrophy_twoSided_orbitStretching_bounds hD hdiv hMeff_nn henst with
    ⟨_, _, hV, hρ⟩
  have hMeff_cube : (13 / 6) * Meff ^ 3 ≤ (52 / 3) * M ^ 3 * ((N : ℝ) ^ (3 - 3 * s)) := by
    dsimp [Meff]
    have hpow3 : (((2 * (N : ℝ)) ^ (1 - s)) * M) ^ 3 =
        ((2 : ℝ) ^ (3 - 3 * s)) * ((N : ℝ) ^ (3 - 3 * s)) * M ^ 3 := by
      rw [mul_pow, ← Real.rpow_natCast ((2 * (N : ℝ)) ^ (1 - s)) 3,
        ← Real.rpow_mul (le_of_lt h2N_pos), show (1 - s) * (3 : ℕ) = 3 - 3 * s by push_cast; ring,
        Real.mul_rpow (by norm_num) (le_of_lt hN_pos)]
    rw [hpow3]
    have h2_le_8 : (2 : ℝ) ^ (3 - 3 * s) ≤ 8 := by
      have hle3 : 3 - 3 * s ≤ 3 := by linarith
      have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hle3
      have h8 : (2 : ℝ) ^ (3 : ℝ) = 8 := by norm_num
      rwa [h8] at this
    have hfac_nn : 0 ≤ ((N : ℝ) ^ (3 - 3 * s)) * M ^ 3 :=
      mul_nonneg (Real.rpow_nonneg (le_of_lt hN_pos) _) (pow_nonneg hM 3)
    have h1 := mul_le_mul_of_nonneg_right h2_le_8 hfac_nn
    linarith
  exact ⟨hV.trans hMeff_cube, hρ.trans hMeff_cube⟩

/-! ### Explicit 6-Mode Divergence-Free Reality-Symmetric Lower-Bound Witness (`0 ≤ s ≤ 1`) -/

/-- Source mode `p₀ = (N, 0, 0)`. -/
def witnessP (N : ℕ) : Wavevector := ![(N : ℤ), 0, 0]

/-- Difference mode `q₀ = (0, N - 1, 0)`. -/
def witnessQ (N : ℕ) : Wavevector := ![0, (N : ℤ) - 1, 0]

/-- Target mode `k₀ = p₀ + q₀ = (N, N - 1, 0)`. -/
def witnessK (N : ℕ) : Wavevector := ![(N : ℤ), (N : ℤ) - 1, 0]

/-- Explicit 6-mode divergence-free, Hermitian reality-symmetric velocity field supported on
`{±p₀, ±q₀, ±k₀}` (`N ≥ 2`), with each active mode normalized to `|û_m|² = A²`. -/
noncomputable def highWaveTriadWitness (N : ℕ) (A : ℝ) (m : Wavevector) : Fin 3 → ℂ :=
  let rK := Real.sqrt (waveNormSq (witnessK N) : ℝ)
  if m = witnessP N ∨ m = -witnessP N ∨ m = witnessQ N ∨ m = -witnessQ N then
    ![⟨0, 0⟩, ⟨0, 0⟩, ⟨A, 0⟩]
  else if m = witnessK N then
    ![⟨0, A * ((N : ℝ) - 1) / rK⟩, ⟨0, -(A * (N : ℝ) / rK)⟩, ⟨0, 0⟩]
  else if m = -witnessK N then
    ![⟨0, -(A * ((N : ℝ) - 1) / rK)⟩, ⟨0, A * (N : ℝ) / rK⟩, ⟨0, 0⟩]
  else 0

private theorem witness_distinct_facts {N : ℕ} (hN : 2 ≤ N) :
    witnessP N ≠ -witnessP N ∧
    witnessQ N ≠ -witnessQ N ∧
    witnessK N ≠ -witnessK N ∧
    octOrbit (witnessK N) ≠ octOrbit (witnessP N) ∧
    octOrbit (witnessK N) ≠ octOrbit (witnessQ N) ∧
    octOrbit (witnessP N) ≠ octOrbit (witnessQ N) := by
  have hp_neg : witnessP N ≠ -witnessP N := by
    intro h; have h0 := congrFun h 0; dsimp [witnessP] at h0; omega
  have hq_neg : witnessQ N ≠ -witnessQ N := by
    intro h; have h1 := congrFun h 1; dsimp [witnessQ] at h1; omega
  have hk_neg : witnessK N ≠ -witnessK N := by
    intro h; have h0 := congrFun h 0; dsimp [witnessK] at h0; omega
  have hcanP : canonicalTriple (witnessP N) = (N, 0, 0) :=
    canonicalTriple_of_sorted (le_refl 0) (Nat.zero_le N)
  have hcanQ : canonicalTriple (witnessQ N) = (N - 1, 0, 0) := by
    have hact : octAct (Equiv.swap 0 1, fun _ => false) ![((N - 1 : ℕ) : ℤ), 0, 0] = witnessQ N := by
      funext i
      fin_cases i
      · rfl
      · change (((N - 1 : ℕ) : ℤ)) = (N : ℤ) - 1; omega
      · rfl
    rw [← hact, canonicalTriple_octAct]
    exact canonicalTriple_of_sorted (le_refl 0) (Nat.zero_le (N - 1))
  have hcanK : canonicalTriple (witnessK N) = (N, N - 1, 0) := by
    have heq : witnessK N = ![(N : ℤ), ((N - 1 : ℕ) : ℤ), (0 : ℤ)] := by
      funext i; fin_cases i
      · rfl
      · change (N : ℤ) - 1 = ((N - 1 : ℕ) : ℤ); omega
      · rfl
    rw [heq]
    exact canonicalTriple_of_sorted (Nat.zero_le (N - 1)) (by omega)
  refine ⟨hp_neg, hq_neg, hk_neg, ?_, ?_, ?_⟩
  · rw [ne_eq, octOrbit_eq_iff_canonicalTriple_eq, hcanK, hcanP]
    intro h; have := (Prod.mk.inj (Prod.mk.inj h).2).1; omega
  · rw [ne_eq, octOrbit_eq_iff_canonicalTriple_eq, hcanK, hcanQ]
    intro h; have := (Prod.mk.inj h).1; omega
  · rw [ne_eq, octOrbit_eq_iff_canonicalTriple_eq, hcanP, hcanQ]
    intro h; have := (Prod.mk.inj h).1; omega

private theorem neg_mem_octOrbit (m : Wavevector) : -m ∈ octOrbit m := by
  refine Finset.mem_image.mpr ⟨(Equiv.refl (Fin 3), fun _ => true), Finset.mem_univ _, ?_⟩
  funext i; dsimp [octAct]

private theorem disjoint_octOrbits_of_ne {a b : Wavevector}
    (hne : octOrbit a ≠ octOrbit b) {m : Wavevector}
    (hma : m ∈ octOrbit a) (hmb : m ∈ octOrbit b) : False :=
  hne ((octOrbit_eq_of_mem hma).symm.trans (octOrbit_eq_of_mem hmb))

theorem highWaveTriadWitness_divFree_and_realitySymmetric {N : ℕ} (hN : 2 ≤ N)
    (A : ℝ) (D : Finset Wavevector) :
    IsDivergenceFree D (highWaveTriadWitness N A) ∧
    IsRealitySymmetric D (highWaveTriadWitness N A) := by
  rcases witness_distinct_facts hN with ⟨_, _, hk_neg, _, _, _⟩
  constructor
  · intro m _
    dsimp [highWaveTriadWitness]
    by_cases h4 : m = witnessP N ∨ m = -witnessP N ∨ m = witnessQ N ∨ m = -witnessQ N
    · rw [if_true_eq h4]
      have hm2 : m 2 = 0 := by rcases h4 with rfl | rfl | rfl | rfl <;> rfl
      rw [sum_fin_three, hm2]
      apply Complex.ext <;> simp
    · rw [if_false_eq h4]
      by_cases hmK : m = witnessK N
      · rw [if_true_eq hmK, hmK, sum_fin_three]
        dsimp [witnessK]
        apply Complex.ext
        · simp
        · simp; ring
      · rw [if_false_eq hmK]
        by_cases hmnK : m = -witnessK N
        · rw [if_true_eq hmnK, hmnK, sum_fin_three]
          dsimp [witnessK]
          apply Complex.ext
          · simp
          · simp; ring
        · rw [if_false_eq hmnK, sum_fin_three]; simp
  · intro m _ j
    have h4_iff :
        (-m = witnessP N ∨ -m = -witnessP N ∨ -m = witnessQ N ∨ -m = -witnessQ N) ↔
        (m = witnessP N ∨ m = -witnessP N ∨ m = witnessQ N ∨ m = -witnessQ N) := by
      constructor
      · rintro (h | h | h | h)
        · right; left; exact neg_eq_iff_eq_neg.mp h
        · left; exact neg_inj.mp h
        · right; right; right; exact neg_eq_iff_eq_neg.mp h
        · right; right; left; exact neg_inj.mp h
      · rintro (rfl | rfl | rfl | rfl)
        · right; left; rfl
        · left; exact neg_neg _
        · right; right; right; rfl
        · right; right; left; exact neg_neg _
    dsimp [highWaveTriadWitness]
    by_cases h4 : m = witnessP N ∨ m = -witnessP N ∨ m = witnessQ N ∨ m = -witnessQ N
    · rw [if_true_eq (h4_iff.mpr h4), if_true_eq h4]
      fin_cases j <;> (apply Complex.ext <;> simp)
    · rw [if_false_eq (h4_iff.not.mpr h4), if_false_eq h4]
      by_cases hmK : m = witnessK N
      · subst hmK
        rw [if_true_eq rfl, if_false_eq (Ne.symm hk_neg), if_true_eq rfl]
        fin_cases j <;> (apply Complex.ext <;> simp)
      · by_cases hmnK : m = -witnessK N
        · subst hmnK
          rw [neg_neg, if_true_eq rfl, if_false_eq (Ne.symm hk_neg), if_true_eq rfl]
          fin_cases j <;> (apply Complex.ext <;> simp)
        · have h1 : -m ≠ witnessK N := fun h => hmnK (neg_eq_iff_eq_neg.mp h)
          have h2 : -m ≠ -witnessK N := fun h => hmK (neg_inj.mp h)
          rw [if_false_eq h1, if_false_eq h2, if_false_eq hmK, if_false_eq hmnK]
          simp

private theorem triadEnstrophyTransfer_zero_of_inner_zero (u : FourierVelocity) (k p : Wavevector)
    (h : (∑ m : Fin 3, u p m * u (k - p) m) = 0) :
    triadEnstrophyTransfer u k p = 0 := by
  have hconv : (fun j : Fin 3 => ((k - p) j : ℂ) * (∑ m : Fin 3, u p m * u (k - p) m)) = 0 := by
    funext j; rw [h, mul_zero]; rfl
  have hproj : fourierLerayProj k 0 = 0 := by
    dsimp [fourierLerayProj]; split_ifs <;> funext j <;> simp
  change (waveNormSq k : ℝ) *
    (∑ j : Fin 3, starRingEnd ℂ (u k j) *
      (-Complex.I * fourierLerayProj k
        (fun l => ((k - p) l : ℂ) * (∑ m : Fin 3, u p m * u (k - p) m)) j)).re = 0
  rw [hconv, hproj]; simp

private theorem triadEnstrophyTransfer_zero_of_source_zero (u : FourierVelocity) (k p : Wavevector)
    (h : u p = 0) :
    triadEnstrophyTransfer u k p = 0 := by
  apply triadEnstrophyTransfer_zero_of_inner_zero
  rw [h]; simp

private theorem triadEnstrophyTransfer_zero_of_target_zero (u : FourierVelocity) (k p : Wavevector)
    (h : u k = 0) :
    triadEnstrophyTransfer u k p = 0 := by
  dsimp [triadEnstrophyTransfer]; rw [h]; simp

/-- **Matching `Ω(M³ N^(3 - 3s))` Deterministic Lower Bound across `0 ≤ s ≤ 1`**:
For every `N ≥ 2`, every `0 ≤ s ≤ 1`, and every `M ≥ 0`, there exists an explicit divergence-free,
Hermitian reality-symmetric velocity field `u` on `Λ_N^cube` with `‖u‖_{H^s}² ≤ M²` such that
`(1 / 21000) M³ N^(3 - 3s) ≤ ρ(V_N(u)) ≤ ‖V_N(u)‖_∞`. -/
theorem low_regularity_orbitStretching_lower_bound
    {N : ℕ} (hN : 2 ≤ N) {s M : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hM : 0 ≤ M) :
    ∃ u : FourierVelocity,
      IsDivergenceFree (cubicLattice N) u ∧
      IsRealitySymmetric (cubicLattice N) u ∧
      sobolevNormSq (cubicLattice N) s u ≤ M ^ 2 ∧
      (1 / 21000) * M ^ 3 * ((N : ℝ) ^ (3 - 3 * s)) ≤
        orbitSymSpectralRadius (cubicLattice N) (symOrbitStretching (cubicLattice N) u) ∧
      (1 / 21000) * M ^ 3 * ((N : ℝ) ^ (3 - 3 * s)) ≤
        orbitMatrixInfNorm (cubicLattice N) (symOrbitStretching (cubicLattice N) u) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have h2N_pos : (0 : ℝ) < 2 * (N : ℝ) := by positivity
  let A : ℝ := M / (3 * ((2 * (N : ℝ)) ^ s))
  have hA_nn : 0 ≤ A := div_nonneg hM (by positivity)
  let u := highWaveTriadWitness N A
  rcases highWaveTriadWitness_divFree_and_realitySymmetric hN A (cubicLattice N) with
    ⟨hdiv, hreal⟩
  rcases witness_distinct_facts hN with ⟨hp_neg, hq_neg, hk_neg, hKP, hKQ, hPQ⟩
  have hwk_eq : (waveNormSq (witnessK N) : ℝ) = (N : ℝ) ^ 2 + ((N : ℝ) - 1) ^ 2 := by
    have hnat : waveNormSq (witnessK N) = N ^ 2 + (N - 1) ^ 2 := by
      change ((N : ℤ)).natAbs ^ 2 + (((N : ℤ) - 1)).natAbs ^ 2 + ((0 : ℤ)).natAbs ^ 2 = N ^ 2 + (N - 1) ^ 2
      have h0 : ((N : ℤ)).natAbs = N := Int.natAbs_natCast N
      have h1 : (((N : ℤ) - 1)).natAbs = N - 1 := by omega
      rw [h0, h1]; ring
    rw [hnat]
    push_cast
    have hsub_cast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
    rw [hsub_cast]
  have hrK_pos : 0 < Real.sqrt (waveNormSq (witnessK N) : ℝ) := by
    apply Real.sqrt_pos.mpr
    rw [hwk_eq]
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    nlinarith
  have hk_not_four :
      ¬ (witnessK N = witnessP N ∨ witnessK N = -witnessP N ∨
         witnessK N = witnessQ N ∨ witnessK N = -witnessQ N) := by
    rintro (h | h | h | h)
    · exact disjoint_octOrbits_of_ne hKP (self_mem_octOrbit _) (h ▸ self_mem_octOrbit _)
    · exact disjoint_octOrbits_of_ne hKP (self_mem_octOrbit _) (h ▸ neg_mem_octOrbit _)
    · exact disjoint_octOrbits_of_ne hKQ (self_mem_octOrbit _) (h ▸ self_mem_octOrbit _)
    · exact disjoint_octOrbits_of_ne hKQ (self_mem_octOrbit _) (h ▸ neg_mem_octOrbit _)
  have hnk_not_four :
      ¬ (-witnessK N = witnessP N ∨ -witnessK N = -witnessP N ∨
         -witnessK N = witnessQ N ∨ -witnessK N = -witnessQ N) := by
    rintro (h | h | h | h)
    · exact disjoint_octOrbits_of_ne hKP (neg_mem_octOrbit _) (h ▸ self_mem_octOrbit _)
    · exact disjoint_octOrbits_of_ne hKP (neg_mem_octOrbit _) (h ▸ neg_mem_octOrbit _)
    · exact disjoint_octOrbits_of_ne hKQ (neg_mem_octOrbit _) (h ▸ self_mem_octOrbit _)
    · exact disjoint_octOrbits_of_ne hKQ (neg_mem_octOrbit _) (h ▸ neg_mem_octOrbit _)
  let supp : Finset Wavevector :=
    {witnessP N, -witnessP N, witnessQ N, -witnessQ N, witnessK N, -witnessK N}
  have hmode_zero_outside : ∀ m : Wavevector, m ∉ supp → u m = 0 := by
    intro m hm
    simp only [supp, Finset.mem_insert, Finset.mem_singleton, not_or] at hm
    rcases hm with ⟨h1, h2, h3, h4, h5, h6⟩
    have hnot4 : ¬ (m = witnessP N ∨ m = -witnessP N ∨ m = witnessQ N ∨ m = -witnessQ N) := by
      rintro (h | h | h | h); exact h1 h; exact h2 h; exact h3 h; exact h4 h
    dsimp [u, highWaveTriadWitness]
    simp only [hnot4, h5, h6, ↓reduceIte]
  have hmodeSq_le : ∀ m : Wavevector, modeNormSq u m ≤ A ^ 2 := by
    intro m
    dsimp [modeNormSq, u, highWaveTriadWitness]
    let rK := Real.sqrt (waveNormSq (witnessK N) : ℝ)
    by_cases h4 : m = witnessP N ∨ m = -witnessP N ∨ m = witnessQ N ∨ m = -witnessQ N
    · rw [if_true_eq h4, sum_fin_three]
      simp [Complex.normSq_apply, sq]
    · rw [if_false_eq h4]
      by_cases hmK : m = witnessK N
      · rw [if_true_eq hmK, sum_fin_three]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
          Matrix.cons_val_two, Matrix.tail_cons, Complex.normSq_apply]
        have hrK_sq : rK ^ 2 = (N : ℝ) ^ 2 + ((N : ℝ) - 1) ^ 2 := by
          dsimp [rK]; rw [Real.sq_sqrt (Nat.cast_nonneg _), hwk_eq]
        have hrK_ne : rK ≠ 0 := ne_of_gt hrK_pos
        have hEq :
            0 * 0 + A * ((N : ℝ) - 1) / rK * (A * ((N : ℝ) - 1) / rK) +
              (0 * 0 + -(A * (N : ℝ) / rK) * -(A * (N : ℝ) / rK)) + (0 * 0 + 0 * 0) =
            A ^ 2 * (((N : ℝ) - 1) ^ 2 + (N : ℝ) ^ 2) / (rK ^ 2) := by
          field_simp; ring
        change 0 * 0 + A * ((N : ℝ) - 1) / rK * (A * ((N : ℝ) - 1) / rK) +
            (0 * 0 + -(A * (N : ℝ) / rK) * -(A * (N : ℝ) / rK)) + (0 * 0 + 0 * 0) ≤ A ^ 2
        rw [hEq, show ((N : ℝ) - 1) ^ 2 + (N : ℝ) ^ 2 = rK ^ 2 by linarith,
          mul_div_cancel_right₀ _ (pow_ne_zero 2 hrK_ne)]
      · rw [if_false_eq hmK]
        by_cases hmnK : m = -witnessK N
        · rw [if_true_eq hmnK, sum_fin_three]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
            Matrix.cons_val_two, Matrix.tail_cons, Complex.normSq_apply]
          have hrK_sq : rK ^ 2 = (N : ℝ) ^ 2 + ((N : ℝ) - 1) ^ 2 := by
            dsimp [rK]; rw [Real.sq_sqrt (Nat.cast_nonneg _), hwk_eq]
          have hrK_ne : rK ≠ 0 := ne_of_gt hrK_pos
          have hEq :
              0 * 0 + -(A * ((N : ℝ) - 1) / rK) * -(A * ((N : ℝ) - 1) / rK) +
                (0 * 0 + A * (N : ℝ) / rK * (A * (N : ℝ) / rK)) + (0 * 0 + 0 * 0) =
              A ^ 2 * (((N : ℝ) - 1) ^ 2 + (N : ℝ) ^ 2) / (rK ^ 2) := by
            field_simp; ring
          change 0 * 0 + -(A * ((N : ℝ) - 1) / rK) * -(A * ((N : ℝ) - 1) / rK) +
              (0 * 0 + A * (N : ℝ) / rK * (A * (N : ℝ) / rK)) + (0 * 0 + 0 * 0) ≤ A ^ 2
          rw [hEq, show ((N : ℝ) - 1) ^ 2 + (N : ℝ) ^ 2 = rK ^ 2 by linarith,
            mul_div_cancel_right₀ _ (pow_ne_zero 2 hrK_ne)]
        · rw [if_false_eq hmnK, sum_fin_three]
          simp [sq_nonneg A]
  have hsob : sobolevNormSq (cubicLattice N) s u ≤ M ^ 2 := by
    dsimp [sobolevNormSq]
    have hzero_out : ∀ m ∈ cubicLattice N, m ∉ supp →
        ((waveNormSq m : ℝ) ^ s) * modeNormSq u m = 0 := by
      intro m _ hnot
      have hu0 := hmode_zero_outside m hnot
      have hm0 : modeNormSq u m = 0 := by
        dsimp [modeNormSq]; rw [hu0, sum_fin_three]; simp
      rw [hm0, mul_zero]
    have hfilt :
        (∑ m ∈ cubicLattice N, ((waveNormSq m : ℝ) ^ s) * modeNormSq u m) =
          ∑ m ∈ (cubicLattice N).filter (fun m => m ∈ supp),
            ((waveNormSq m : ℝ) ^ s) * modeNormSq u m := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun m hm => ?_
      by_cases hms : m ∈ supp
      · rw [if_true_eq hms]
      · rw [if_false_eq hms, hzero_out m hm hms]
    rw [hfilt]
    have hcard_le : ((cubicLattice N).filter (fun m => m ∈ supp)).card ≤ 6 := by
      have hsub_supp : (cubicLattice N).filter (fun m => m ∈ supp) ⊆ supp :=
        fun _ hm => (Finset.mem_filter.mp hm).2
      refine (Finset.card_le_card hsub_supp).trans ?_
      dsimp [supp]
      calc
        ({witnessP N, -witnessP N, witnessQ N, -witnessQ N, witnessK N, -witnessK N} :
            Finset Wavevector).card
            ≤ 1 + ({-witnessP N, witnessQ N, -witnessQ N, witnessK N, -witnessK N} :
                Finset Wavevector).card := by
              rw [add_comm]; exact Finset.card_insert_le _ _
        _ ≤ 1 + (1 + ({witnessQ N, -witnessQ N, witnessK N, -witnessK N} :
              Finset Wavevector).card) := by
              refine Nat.add_le_add_left ?_ 1; rw [add_comm]; exact Finset.card_insert_le _ _
        _ ≤ 1 + (1 + (1 + ({-witnessQ N, witnessK N, -witnessK N} :
              Finset Wavevector).card)) := by
              refine Nat.add_le_add_left (Nat.add_le_add_left ?_ 1) 1
              rw [add_comm]; exact Finset.card_insert_le _ _
        _ ≤ 1 + (1 + (1 + (1 + ({witnessK N, -witnessK N} : Finset Wavevector).card))) := by
              refine Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left ?_ 1) 1) 1
              rw [add_comm]; exact Finset.card_insert_le _ _
        _ ≤ 1 + (1 + (1 + (1 + (1 + ({-witnessK N} : Finset Wavevector).card)))) := by
              refine Nat.add_le_add_left
                (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left ?_ 1) 1) 1) 1
              rw [add_comm]; exact Finset.card_insert_le _ _
        _ = 6 := by simp
    have hterm_le : ∀ m ∈ (cubicLattice N).filter (fun m => m ∈ supp),
        ((waveNormSq m : ℝ) ^ s) * modeNormSq u m ≤ ((2 * (N : ℝ)) ^ (2 * s)) * A ^ 2 := by
      intro m hm
      rcases mem_cubicLattice_iff.mp (Finset.mem_filter.mp hm).1 with ⟨_, hmsup⟩
      have hnorm_le_nat : waveNormSq m ≤ (2 * N) ^ 2 := by
        have h3 := waveNormSq_le_three_mul_waveSupNorm_sq m
        have hsup_sq : (waveSupNorm m) ^ 2 ≤ N ^ 2 := Nat.pow_le_pow_left hmsup 2
        nlinarith
      have hnorm_le : (waveNormSq m : ℝ) ≤ (2 * (N : ℝ)) ^ 2 := by exact_mod_cast hnorm_le_nat
      have hrpow : ((waveNormSq m : ℝ) ^ s) ≤ (2 * (N : ℝ)) ^ (2 * s) := by
        calc
          ((waveNormSq m : ℝ) ^ s) ≤ (((2 * (N : ℝ)) ^ 2) ^ s) :=
            Real.rpow_le_rpow (Nat.cast_nonneg _) hnorm_le hs0
          _ = (2 * (N : ℝ)) ^ (2 * s) := by
            rw [← Real.rpow_natCast (2 * (N : ℝ)) 2, ← Real.rpow_mul (le_of_lt h2N_pos)]
            norm_num
      exact mul_le_mul hrpow (hmodeSq_le m) (modeNormSq_nonneg u m)
        (Real.rpow_nonneg (le_of_lt h2N_pos) _)
    calc
      (∑ m ∈ (cubicLattice N).filter (fun m => m ∈ supp),
          ((waveNormSq m : ℝ) ^ s) * modeNormSq u m)
          ≤ ∑ _m ∈ (cubicLattice N).filter (fun m => m ∈ supp),
              ((2 * (N : ℝ)) ^ (2 * s)) * A ^ 2 := Finset.sum_le_sum hterm_le
      _ = (((cubicLattice N).filter (fun m => m ∈ supp)).card : ℝ) *
            (((2 * (N : ℝ)) ^ (2 * s)) * A ^ 2) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 6 * (((2 * (N : ℝ)) ^ (2 * s)) * A ^ 2) := by
            have h6r : (((cubicLattice N).filter (fun m => m ∈ supp)).card : ℝ) ≤ 6 := by
              exact_mod_cast hcard_le
            exact mul_le_mul_of_nonneg_right h6r
              (mul_nonneg (Real.rpow_nonneg (le_of_lt h2N_pos) _) (sq_nonneg A))
      _ = (6 / 9) * M ^ 2 := by
            dsimp [A]
            have hsq_rpow : ((2 * (N : ℝ)) ^ s) ^ 2 = (2 * (N : ℝ)) ^ (2 * s) := by
              rw [← Real.rpow_natCast ((2 * (N : ℝ)) ^ s) 2,
                ← Real.rpow_mul (le_of_lt h2N_pos)]
              congr 1; ring
            rw [div_pow, mul_pow, hsq_rpow]
            have h2s_ne : ((2 * (N : ℝ)) ^ (2 * s)) ≠ 0 :=
              ne_of_gt (Real.rpow_pos_of_pos h2N_pos _)
            field_simp; ring
      _ ≤ M ^ 2 := by nlinarith [sq_nonneg M]
  let αK := octOrbit (witnessK N)
  let αP := octOrbit (witnessP N)
  have hK_mem : witnessK N ∈ cubicLattice N := by
    rw [mem_cubicLattice_iff]
    refine ⟨?_, ?_⟩
    · intro h0; have := congrFun h0 0; dsimp [witnessK] at this; omega
    · rw [waveSupNorm_le_iff]; intro i; fin_cases i <;> dsimp [witnessK] <;> omega
  have hP_mem : witnessP N ∈ cubicLattice N := by
    rw [mem_cubicLattice_iff]
    refine ⟨?_, ?_⟩
    · intro h0; have := congrFun h0 0; dsimp [witnessP] at this; omega
    · rw [waveSupNorm_le_iff]; intro i; fin_cases i <;> dsimp [witnessP] <;> omega
  have hQ_mem : witnessQ N ∈ cubicLattice N := by
    rw [mem_cubicLattice_iff]
    refine ⟨?_, ?_⟩
    · intro h0; have := congrFun h0 1; dsimp [witnessQ] at this; omega
    · rw [waveSupNorm_le_iff]; intro i; fin_cases i <;> dsimp [witnessQ] <;> omega
  have hαK_orb : αK ∈ orbitSet (cubicLattice N) := Finset.mem_image_of_mem _ hK_mem
  have hαP_orb : αP ∈ orbitSet (cubicLattice N) := Finset.mem_image_of_mem _ hP_mem
  have hM_PK_zero : rawOrbitTransfer (cubicLattice N) u αP αK = 0 := by
    dsimp [rawOrbitTransfer]
    suffices h0 : ∀ k' ∈ αP, ∀ p' ∈ αK.filter (fun p' => k' - p' ∈ cubicLattice N),
        triadEnstrophyTransfer u k' p' = 0 by
      rw [Finset.sum_eq_zero (fun k' hk' => Finset.sum_eq_zero (h0 k' hk')), mul_zero]
    intro k' hk' p' hp'
    by_cases hk'_act : k' = witnessP N ∨ k' = -witnessP N
    · by_cases hp'_act : p' = witnessK N ∨ p' = -witnessK N
      · have hq'_not_K : k' - p' ≠ witnessK N ∧ k' - p' ≠ -witnessK N := by
          constructor
          · intro h; have h0 := congrFun h 0
            rcases hk'_act with rfl | rfl <;> rcases hp'_act with rfl | rfl <;>
              (dsimp [witnessP, witnessK] at h0; omega)
          · intro h; have h0 := congrFun h 0
            rcases hk'_act with rfl | rfl <;> rcases hp'_act with rfl | rfl <;>
              (dsimp [witnessP, witnessK] at h0; omega)
        have hdot_pq0 : (∑ m : Fin 3, u p' m * u (k' - p') m) = 0 := by
          have hup2 : u p' 2 = 0 := by
            dsimp [u, highWaveTriadWitness]
            rcases hp'_act with rfl | rfl
            · rw [if_false_eq hk_not_four, if_true_eq rfl]; rfl
            · rw [if_false_eq hnk_not_four, if_false_eq (Ne.symm hk_neg), if_true_eq rfl]; rfl
          have huq01 : u (k' - p') 0 = 0 ∧ u (k' - p') 1 = 0 := by
            dsimp [u, highWaveTriadWitness]
            by_cases h4 : k' - p' = witnessP N ∨ k' - p' = -witnessP N ∨
                k' - p' = witnessQ N ∨ k' - p' = -witnessQ N
            · rw [if_true_eq h4]; exact ⟨rfl, rfl⟩
            · rw [if_false_eq h4, if_false_eq hq'_not_K.1, if_false_eq hq'_not_K.2]; exact ⟨rfl, rfl⟩
          rw [sum_fin_three, huq01.1, huq01.2, hup2]; simp
        exact triadEnstrophyTransfer_zero_of_inner_zero u k' p' hdot_pq0
      · have hp'_not_supp : p' ∉ supp := by
          simp only [supp, Finset.mem_insert, Finset.mem_singleton, not_or]
          refine ⟨?_, ?_, ?_, ?_, fun h => hp'_act (Or.inl h), fun h => hp'_act (Or.inr h)⟩
          · intro h; exact disjoint_octOrbits_of_ne hKP (Finset.mem_filter.mp hp').1 (h ▸ self_mem_octOrbit _)
          · intro h; exact disjoint_octOrbits_of_ne hKP (Finset.mem_filter.mp hp').1 (h ▸ neg_mem_octOrbit _)
          · intro h; exact disjoint_octOrbits_of_ne hKQ (Finset.mem_filter.mp hp').1 (h ▸ self_mem_octOrbit _)
          · intro h; exact disjoint_octOrbits_of_ne hKQ (Finset.mem_filter.mp hp').1 (h ▸ neg_mem_octOrbit _)
        have hup0 : u p' = 0 := hmode_zero_outside p' hp'_not_supp
        exact triadEnstrophyTransfer_zero_of_source_zero u _ _ hup0
    · have hk'_not_supp : k' ∉ supp := by
        simp only [supp, Finset.mem_insert, Finset.mem_singleton, not_or]
        refine ⟨fun h => hk'_act (Or.inl h), fun h => hk'_act (Or.inr h), ?_, ?_, ?_, ?_⟩
        · intro h; exact disjoint_octOrbits_of_ne hPQ hk' (h ▸ self_mem_octOrbit _)
        · intro h; exact disjoint_octOrbits_of_ne hPQ hk' (h ▸ neg_mem_octOrbit _)
        · intro h; exact disjoint_octOrbits_of_ne hKP.symm hk' (h ▸ self_mem_octOrbit _)
        · intro h; exact disjoint_octOrbits_of_ne hKP.symm hk' (h ▸ neg_mem_octOrbit _)
      have huk0 : u k' = 0 := hmode_zero_outside k' hk'_not_supp
      exact triadEnstrophyTransfer_zero_of_target_zero u _ _ huk0
  let rK := Real.sqrt (waveNormSq (witnessK N) : ℝ)
  have htriad_pos_1 :
      triadEnstrophyTransfer u (witnessK N) (witnessP N) =
        A ^ 3 * (N : ℝ) * ((N : ℝ) - 1) * rK := by
    have hk_ne : witnessK N ≠ 0 := (mem_cubicLattice_iff.mp hK_mem).1
    rcases triadEnstrophyTransfer_depletion_identities (u := u) hk_ne
      (hdiv (witnessK N) hK_mem) (witnessP N) with ⟨hid_q, _⟩
    have hq_eq : witnessK N - witnessP N = witnessQ N := by
      funext i; fin_cases i <;> dsimp [witnessK, witnessP, witnessQ] <;> omega
    rw [hid_q, hq_eq]
    have huK : u (witnessK N) =
        ![⟨0, A * ((N : ℝ) - 1) / rK⟩, ⟨0, -(A * (N : ℝ) / rK)⟩, ⟨0, 0⟩] := by
      dsimp [u, highWaveTriadWitness]; rw [if_false_eq hk_not_four, if_true_eq rfl]
    have huP : u (witnessP N) = ![⟨0, 0⟩, ⟨0, 0⟩, ⟨A, 0⟩] := by
      dsimp [u, highWaveTriadWitness]; rw [if_true_eq (Or.inl rfl)]
    have huQ : u (witnessQ N) = ![⟨0, 0⟩, ⟨0, 0⟩, ⟨A, 0⟩] := by
      dsimp [u, highWaveTriadWitness]; rw [if_true_eq (Or.inr (Or.inr (Or.inl rfl)))]
    rw [huK, huP, huQ]
    simp only [sum_fin_three, witnessQ, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons]
    have hrK_sq : (waveNormSq (witnessK N) : ℝ) = rK ^ 2 :=
      (Real.sq_sqrt (Nat.cast_nonneg _)).symm
    have hrK_ne : rK ≠ 0 := ne_of_gt hrK_pos
    have hre :
        ((-Complex.I) *
          ((starRingEnd ℂ (⟨0, A * ((N : ℝ) - 1) / rK⟩ : ℂ) * ((0 : ℤ) : ℂ) +
            starRingEnd ℂ (⟨0, -(A * (N : ℝ) / rK)⟩ : ℂ) * (((N : ℤ) - 1 : ℤ) : ℂ) +
            starRingEnd ℂ (⟨0, 0⟩ : ℂ) * ((0 : ℤ) : ℂ)) *
           ((⟨0, 0⟩ : ℂ) * ⟨0, 0⟩ + (⟨0, 0⟩ : ℂ) * ⟨0, 0⟩ + (⟨A, 0⟩ : ℂ) * ⟨A, 0⟩))).re =
        A ^ 3 * (N : ℝ) * ((N : ℝ) - 1) / rK := by
      simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
        Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im, Complex.conj_re,
        Complex.conj_im, Int.cast_zero, Int.cast_sub, Int.cast_natCast, Int.cast_one,
        Complex.zero_re, Complex.zero_im, Complex.sub_re, Complex.sub_im,
        Complex.natCast_re, Complex.natCast_im, Complex.one_re, Complex.one_im]
      ring
    rw [hre, hrK_sq]; field_simp
  have htriad_pos_2 :
      triadEnstrophyTransfer u (-witnessK N) (-witnessP N) =
        A ^ 3 * (N : ℝ) * ((N : ℝ) - 1) * rK := by
    have hnk_mem : -witnessK N ∈ cubicLattice N :=
      octOrbit_subset_of_mem (isOctahedralTruncation_cubicLattice N) hK_mem (neg_mem_octOrbit _)
    have hnk_ne : -witnessK N ≠ 0 := (mem_cubicLattice_iff.mp hnk_mem).1
    rcases triadEnstrophyTransfer_depletion_identities (u := u) hnk_ne
      (hdiv (-witnessK N) hnk_mem) (-witnessP N) with ⟨hid_q, _⟩
    have hq_eq : (-witnessK N) - (-witnessP N) = -witnessQ N := by
      funext i; fin_cases i <;> dsimp [witnessK, witnessP, witnessQ] <;> omega
    rw [hid_q, hq_eq]
    have hunK : u (-witnessK N) =
        ![⟨0, -(A * ((N : ℝ) - 1) / rK)⟩, ⟨0, A * (N : ℝ) / rK⟩, ⟨0, 0⟩] := by
      dsimp [u, highWaveTriadWitness]
      rw [if_false_eq hnk_not_four, if_false_eq (Ne.symm hk_neg), if_true_eq rfl]
    have hunP : u (-witnessP N) = ![⟨0, 0⟩, ⟨0, 0⟩, ⟨A, 0⟩] := by
      dsimp [u, highWaveTriadWitness]; rw [if_true_eq (Or.inr (Or.inl rfl))]
    have hunQ : u (-witnessQ N) = ![⟨0, 0⟩, ⟨0, 0⟩, ⟨A, 0⟩] := by
      dsimp [u, highWaveTriadWitness]; rw [if_true_eq (Or.inr (Or.inr (Or.inr rfl)))]
    have hwn_neg : waveNormSq (-witnessK N) = waveNormSq (witnessK N) :=
      waveNormSq_eq_of_mem_octOrbit (neg_mem_octOrbit (witnessK N))
    rw [hunK, hunP, hunQ, hwn_neg]
    simp only [sum_fin_three, witnessQ, Pi.neg_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons]
    have hrK_sq : (waveNormSq (witnessK N) : ℝ) = rK ^ 2 :=
      (Real.sq_sqrt (Nat.cast_nonneg _)).symm
    have hrK_ne : rK ≠ 0 := ne_of_gt hrK_pos
    have hre :
        ((-Complex.I) *
          ((starRingEnd ℂ (⟨0, -(A * ((N : ℝ) - 1) / rK)⟩ : ℂ) * ((-(0 : ℤ) : ℤ) : ℂ) +
            starRingEnd ℂ (⟨0, A * (N : ℝ) / rK⟩ : ℂ) * ((-((N : ℤ) - 1) : ℤ) : ℂ) +
            starRingEnd ℂ (⟨0, 0⟩ : ℂ) * ((-(0 : ℤ) : ℤ) : ℂ)) *
           ((⟨0, 0⟩ : ℂ) * ⟨0, 0⟩ + (⟨0, 0⟩ : ℂ) * ⟨0, 0⟩ + (⟨A, 0⟩ : ℂ) * ⟨A, 0⟩))).re =
        A ^ 3 * (N : ℝ) * ((N : ℝ) - 1) / rK := by
      simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
        Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im, Complex.conj_re,
        Complex.conj_im, Int.cast_neg, Int.cast_zero, Int.cast_sub, Int.cast_natCast,
        Int.cast_one, Complex.zero_re, Complex.zero_im, Complex.sub_re, Complex.sub_im,
        Complex.natCast_re, Complex.natCast_im, Complex.one_re, Complex.one_im]
      ring
    rw [hre, hrK_sq]; field_simp
  have hM_KP_eq :
      rawOrbitTransfer (cubicLattice N) u αK αP =
        (2 / (αK.card : ℝ)) * (A ^ 3 * (N : ℝ) * ((N : ℝ) - 1) * rK) := by
    dsimp [rawOrbitTransfer]
    have hpairK : ({witnessK N, -witnessK N} : Finset Wavevector) ⊆ αK := by
      intro k hk
      rcases Finset.mem_insert.mp hk with rfl | hk'
      · exact self_mem_octOrbit _
      · rw [Finset.mem_singleton.mp hk']; exact neg_mem_octOrbit _
    have hK_zero_out : ∀ k ∈ αK, k ∉ ({witnessK N, -witnessK N} : Finset Wavevector) →
        (∑ p ∈ αP.filter (fun p => k - p ∈ cubicLattice N), triadEnstrophyTransfer u k p) = 0 := by
      intro k hk hnot
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      have hk_not_supp : k ∉ supp := by
        simp only [supp, Finset.mem_insert, Finset.mem_singleton, not_or]
        refine ⟨?_, ?_, ?_, ?_, hnot.1, hnot.2⟩
        · intro h; exact disjoint_octOrbits_of_ne hKP hk (h ▸ self_mem_octOrbit _)
        · intro h; exact disjoint_octOrbits_of_ne hKP hk (h ▸ neg_mem_octOrbit _)
        · intro h; exact disjoint_octOrbits_of_ne hKQ hk (h ▸ self_mem_octOrbit _)
        · intro h; exact disjoint_octOrbits_of_ne hKQ hk (h ▸ neg_mem_octOrbit _)
      have huk0 : u k = 0 := hmode_zero_outside k hk_not_supp
      refine Finset.sum_eq_zero fun p _ => ?_
      exact triadEnstrophyTransfer_zero_of_target_zero u _ _ huk0
    rw [← Finset.sum_subset hpairK hK_zero_out,
      Finset.sum_insert (Finset.notMem_singleton.mpr hk_neg), Finset.sum_singleton]
    have hsum1 :
        (∑ p ∈ αP.filter (fun p => witnessK N - p ∈ cubicLattice N),
            triadEnstrophyTransfer u (witnessK N) p) =
          triadEnstrophyTransfer u (witnessK N) (witnessP N) := by
      have hmemP : witnessP N ∈ αP.filter (fun p => witnessK N - p ∈ cubicLattice N) := by
        refine Finset.mem_filter.mpr ⟨self_mem_octOrbit _, ?_⟩
        have hq_eq : witnessK N - witnessP N = witnessQ N := by
          funext i; fin_cases i <;> dsimp [witnessK, witnessP, witnessQ] <;> omega
        rw [hq_eq]; exact hQ_mem
      rw [← Finset.sum_subset (Finset.singleton_subset_iff.mpr hmemP)]
      · exact Finset.sum_singleton _ _
      · intro p hp hne_p
        rw [Finset.mem_singleton] at hne_p
        by_cases hp_negP : p = -witnessP N
        · subst hp_negP; exfalso
          have hmem_diff := (Finset.mem_filter.mp hp).2
          rcases mem_cubicLattice_iff.mp hmem_diff with ⟨_, hsup⟩
          have hc0 := (waveSupNorm_le_iff.mp hsup) 0
          dsimp [witnessK, witnessP] at hc0; omega
        · have hp_not_supp : p ∉ supp := by
            simp only [supp, Finset.mem_insert, Finset.mem_singleton, not_or]
            refine ⟨hne_p, hp_negP, ?_, ?_, ?_, ?_⟩
            · intro h; exact disjoint_octOrbits_of_ne hPQ (Finset.mem_filter.mp hp).1 (h ▸ self_mem_octOrbit _)
            · intro h; exact disjoint_octOrbits_of_ne hPQ (Finset.mem_filter.mp hp).1 (h ▸ neg_mem_octOrbit _)
            · intro h; exact disjoint_octOrbits_of_ne hKP.symm (Finset.mem_filter.mp hp).1 (h ▸ self_mem_octOrbit _)
            · intro h; exact disjoint_octOrbits_of_ne hKP.symm (Finset.mem_filter.mp hp).1 (h ▸ neg_mem_octOrbit _)
          have hup0 : u p = 0 := hmode_zero_outside p hp_not_supp
          exact triadEnstrophyTransfer_zero_of_source_zero u _ _ hup0
    have hsum2 :
        (∑ p ∈ αP.filter (fun p => -witnessK N - p ∈ cubicLattice N),
            triadEnstrophyTransfer u (-witnessK N) p) =
          triadEnstrophyTransfer u (-witnessK N) (-witnessP N) := by
      have hmemnP : -witnessP N ∈ αP.filter (fun p => -witnessK N - p ∈ cubicLattice N) := by
        refine Finset.mem_filter.mpr ⟨neg_mem_octOrbit _, ?_⟩
        have hq_eq : (-witnessK N) - (-witnessP N) = -witnessQ N := by
          funext i; fin_cases i <;> dsimp [witnessK, witnessP, witnessQ] <;> omega
        rw [hq_eq]
        exact octOrbit_subset_of_mem (isOctahedralTruncation_cubicLattice N) hQ_mem
          (neg_mem_octOrbit _)
      rw [← Finset.sum_subset (Finset.singleton_subset_iff.mpr hmemnP)]
      · exact Finset.sum_singleton _ _
      · intro p hp hne_np
        rw [Finset.mem_singleton] at hne_np
        by_cases hp_posP : p = witnessP N
        · subst hp_posP; exfalso
          have hmem_diff := (Finset.mem_filter.mp hp).2
          rcases mem_cubicLattice_iff.mp hmem_diff with ⟨_, hsup⟩
          have hc0 := (waveSupNorm_le_iff.mp hsup) 0
          dsimp [witnessK, witnessP] at hc0; omega
        · have hp_not_supp : p ∉ supp := by
            simp only [supp, Finset.mem_insert, Finset.mem_singleton, not_or]
            refine ⟨hp_posP, hne_np, ?_, ?_, ?_, ?_⟩
            · intro h; exact disjoint_octOrbits_of_ne hPQ (Finset.mem_filter.mp hp).1 (h ▸ self_mem_octOrbit _)
            · intro h; exact disjoint_octOrbits_of_ne hPQ (Finset.mem_filter.mp hp).1 (h ▸ neg_mem_octOrbit _)
            · intro h; exact disjoint_octOrbits_of_ne hKP.symm (Finset.mem_filter.mp hp).1 (h ▸ self_mem_octOrbit _)
            · intro h; exact disjoint_octOrbits_of_ne hKP.symm (Finset.mem_filter.mp hp).1 (h ▸ neg_mem_octOrbit _)
          have hup0 : u p = 0 := hmode_zero_outside p hp_not_supp
          exact triadEnstrophyTransfer_zero_of_source_zero u _ _ hup0
    rw [hsum1, hsum2, htriad_pos_1, htriad_pos_2]; ring
  have hV_lower :
      (1 / 21000) * M ^ 3 * ((N : ℝ) ^ (3 - 3 * s)) ≤
        |symOrbitStretching (cubicLattice N) u αK αP| := by
    have hV_val :
        symOrbitStretching (cubicLattice N) u αK αP =
          (1 / (αK.card : ℝ)) * (A ^ 3 * (N : ℝ) * ((N : ℝ) - 1) * rK) := by
      dsimp [symOrbitStretching]; rw [hM_KP_eq, hM_PK_zero]; ring
    have hcard48 : (αK.card : ℝ) ≤ 48 := by exact_mod_cast card_octOrbit_le_48 (witnessK N)
    have hcard_pos : (0 : ℝ) < (αK.card : ℝ) := by
      have h6 : 6 ≤ αK.card := six_le_card_octOrbit (mem_cubicLattice_iff.mp hK_mem).1
      exact_mod_cast (by omega : 0 < αK.card)
    have hinv48 : (1 / 48 : ℝ) ≤ 1 / (αK.card : ℝ) :=
      one_div_le_one_div_of_le hcard_pos hcard48
    have hN2_r : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hNm1_ge : (1 / 2 : ℝ) * (N : ℝ) ≤ (N : ℝ) - 1 := by linarith
    have hrK_ge : (N : ℝ) ≤ rK := by
      dsimp [rK]
      rw [← Real.sqrt_sq (le_of_lt hN_pos)]
      apply Real.sqrt_le_sqrt; rw [hwk_eq]; nlinarith
    have hA_cube : (1 / 216) * M ^ 3 * ((N : ℝ) ^ (-3 * s)) ≤ A ^ 3 := by
      dsimp [A]
      rw [div_pow, mul_pow, ← Real.rpow_natCast ((2 * (N : ℝ)) ^ s) 3,
        ← Real.rpow_mul (le_of_lt h2N_pos), show s * (3 : ℕ) = 3 * s by push_cast; ring,
        Real.mul_rpow (by norm_num) (le_of_lt hN_pos)]
      have h2_le_8 : (2 : ℝ) ^ (3 * s) ≤ 8 := by
        have h3s : 3 * s ≤ 3 := by linarith
        have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) h3s
        have h8 : (2 : ℝ) ^ (3 : ℝ) = 8 := by norm_num
        rwa [h8] at this
      have h2_pos : (0 : ℝ) < (2 : ℝ) ^ (3 * s) := Real.rpow_pos_of_pos (by norm_num) _
      have hN3s_pos : (0 : ℝ) < (N : ℝ) ^ (3 * s) := Real.rpow_pos_of_pos hN_pos _
      have hden_le : (3 : ℝ) ^ 3 * (((2 : ℝ) ^ (3 * s)) * ((N : ℝ) ^ (3 * s))) ≤
          216 * ((N : ℝ) ^ (3 * s)) := by
        have : (3 : ℝ) ^ 3 * (2 : ℝ) ^ (3 * s) ≤ 216 := by linarith
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right this (le_of_lt hN3s_pos)
      have hinv_den :
          1 / (216 * ((N : ℝ) ^ (3 * s))) ≤
            1 / ((3 : ℝ) ^ 3 * (((2 : ℝ) ^ (3 * s)) * ((N : ℝ) ^ (3 * s)))) :=
        one_div_le_one_div_of_le (by positivity) hden_le
      have hneg : (N : ℝ) ^ (-3 * s) = 1 / ((N : ℝ) ^ (3 * s)) := by
        rw [show -3 * s = -(3 * s) by ring, Real.rpow_neg (le_of_lt hN_pos), one_div]
      rw [hneg]
      have h1 := mul_le_mul_of_nonneg_left hinv_den (pow_nonneg hM 3)
      calc
        (1 / 216) * M ^ 3 * (1 / (N : ℝ) ^ (3 * s))
            = M ^ 3 * (1 / (216 * (N : ℝ) ^ (3 * s))) := by ring
        _ ≤ M ^ 3 * (1 / ((3 : ℝ) ^ 3 * ((2 : ℝ) ^ (3 * s) * (N : ℝ) ^ (3 * s)))) := h1
        _ = M ^ 3 / ((3 : ℝ) ^ 3 * ((2 : ℝ) ^ (3 * s) * (N : ℝ) ^ (3 * s))) := by ring
    have hNm1_nn : 0 ≤ (N : ℝ) - 1 := sub_nonneg.mpr (le_trans (by norm_num) hN2_r)
    have hV_nn : 0 ≤ symOrbitStretching (cubicLattice N) u αK αP := by
      rw [hV_val]
      exact mul_nonneg (le_of_lt (one_div_pos.mpr hcard_pos))
        (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hA_nn 3) (le_of_lt hN_pos)) hNm1_nn)
          (le_of_lt hrK_pos))
    rw [abs_of_nonneg hV_nn, hV_val]
    have hN3_split : ((N : ℝ) ^ (-3 * s)) * ((N : ℝ) * (((1 / 2 : ℝ) * (N : ℝ)) * (N : ℝ))) =
        (1 / 2) * ((N : ℝ) ^ (3 - 3 * s)) := by
      have hcube : (N : ℝ) * ((N : ℝ) * (N : ℝ)) = (N : ℝ) ^ (3 : ℝ) := by
        have : (N : ℝ) * ((N : ℝ) * (N : ℝ)) = (N : ℝ) ^ (3 : ℕ) := by ring
        rw [this, ← Real.rpow_natCast]; norm_num
      calc
        ((N : ℝ) ^ (-3 * s)) * ((N : ℝ) * (((1 / 2 : ℝ) * (N : ℝ)) * (N : ℝ)))
            = (1 / 2) * (((N : ℝ) ^ (-3 * s)) * ((N : ℝ) * ((N : ℝ) * (N : ℝ)))) := by ring
        _ = (1 / 2) * (((N : ℝ) ^ (-3 * s)) * ((N : ℝ) ^ (3 : ℝ))) := by rw [hcube]
        _ = (1 / 2) * ((N : ℝ) ^ (3 - 3 * s)) := by
              rw [← Real.rpow_add hN_pos, show -3 * s + 3 = 3 - 3 * s by ring]
    have hprod1 :
        ((1 / 216) * M ^ 3 * ((N : ℝ) ^ (-3 * s))) *
          ((N : ℝ) * (((1 / 2 : ℝ) * (N : ℝ)) * (N : ℝ))) ≤
        A ^ 3 * (N : ℝ) * ((N : ℝ) - 1) * rK := by
      have hp_a : ((1 / 2 : ℝ) * (N : ℝ)) * (N : ℝ) ≤ ((N : ℝ) - 1) * rK :=
        mul_le_mul hNm1_ge hrK_ge (le_of_lt hN_pos) hNm1_nn
      have hp_b : (N : ℝ) * (((1 / 2 : ℝ) * (N : ℝ)) * (N : ℝ)) ≤
          (N : ℝ) * (((N : ℝ) - 1) * rK) :=
        mul_le_mul_of_nonneg_left hp_a (le_of_lt hN_pos)
      have hp_c := mul_le_mul hA_cube hp_b (by positivity) (pow_nonneg hA_nn 3)
      simpa only [mul_assoc] using hp_c
    have hprod2 := mul_le_mul hinv48 hprod1 (by positivity) (le_of_lt (one_div_pos.mpr hcard_pos))
    have h20736 :
        (1 / 21000 : ℝ) * M ^ 3 * ((N : ℝ) ^ (3 - 3 * s)) ≤
          (1 / 48 : ℝ) *
            (((1 / 216) * M ^ 3 * ((N : ℝ) ^ (-3 * s))) *
              ((N : ℝ) * (((1 / 2 : ℝ) * (N : ℝ)) * (N : ℝ)))) := by
      have hrew :
          (1 / 48 : ℝ) *
            (((1 / 216) * M ^ 3 * ((N : ℝ) ^ (-3 * s))) *
              ((N : ℝ) * (((1 / 2 : ℝ) * (N : ℝ)) * (N : ℝ)))) =
          (1 / 20736 : ℝ) * (M ^ 3 * ((N : ℝ) ^ (3 - 3 * s))) := by
        calc
          (1 / 48 : ℝ) *
              (((1 / 216) * M ^ 3 * ((N : ℝ) ^ (-3 * s))) *
                ((N : ℝ) * (((1 / 2 : ℝ) * (N : ℝ)) * (N : ℝ))))
              = (1 / 10368 : ℝ) * M ^ 3 *
                  (((N : ℝ) ^ (-3 * s)) *
                    ((N : ℝ) * (((1 / 2 : ℝ) * (N : ℝ)) * (N : ℝ)))) := by ring
          _ = (1 / 10368 : ℝ) * M ^ 3 * ((1 / 2) * ((N : ℝ) ^ (3 - 3 * s))) := by rw [hN3_split]
          _ = (1 / 20736 : ℝ) * (M ^ 3 * ((N : ℝ) ^ (3 - 3 * s))) := by ring
      rw [hrew]
      have hfac_nn : 0 ≤ M ^ 3 * ((N : ℝ) ^ (3 - 3 * s)) :=
        mul_nonneg (pow_nonneg hM 3) (Real.rpow_nonneg (le_of_lt hN_pos) _)
      linarith
    exact h20736.trans hprod2
  have hρ_ge :
      |symOrbitStretching (cubicLattice N) u αK αP| ≤
        orbitSymSpectralRadius (cubicLattice N) (symOrbitStretching (cubicLattice N) u) :=
    abs_entry_le_orbitSymSpectralRadius
      (fun γ δ => (orbitTransfer_decomposition (cubicLattice N) u γ δ).2.2) hαK_orb hαP_orb
  have hinf_ge :
      orbitSymSpectralRadius (cubicLattice N) (symOrbitStretching (cubicLattice N) u) ≤
        orbitMatrixInfNorm (cubicLattice N) (symOrbitStretching (cubicLattice N) u) :=
    orbitSymSpectralRadius_le_infNorm (cubicLattice N)
      (fun γ δ => (orbitTransfer_decomposition (cubicLattice N) u γ δ).2.2)
  exact ⟨u, hdiv, hreal, hsob, hV_lower.trans hρ_ge, (hV_lower.trans hρ_ge).trans hinf_ge⟩

/-- **Settlement of Kiriukhin's Deterministic Worst-Case Spectral-Radius Problem**
(`arXiv:2603.23293v1` Remark 5.9, under the unit-enstrophy normalization
`(1 / 2) ∑_{k ∈ Λ_N^cube} |k|² |û_k|² ≤ 1` of Lemma 5.2):
1. For **every** `N ≥ 1` and **every** divergence-free `u` with `totalEnstrophy (cubicLattice N) u ≤ 1`,
   `ρ(V_N(u)) ≤ ‖V_N(u)‖_∞ ≤ (13 / 3) √2` and `ν_c*(N; u) ≤ ((13 / 3) √2) / N²`;
2. Conversely, for **every** `N ≥ 2`, there exists a divergence-free, reality-symmetric `u` with
   `totalEnstrophy (cubicLattice N) u ≤ 1` and `ρ(V_N(u)) ≥ √2 / 10500 > 0` (proving deterministic
   `Θ(1)` saturation of `sup_u ρ(V_N(u))` in contrast to the ensemble decay `E[ρ(V_N)] = O(N^(-3/2))`). -/
theorem kiriukhin_remark_5_9_unit_enstrophy_worst_case_settled :
    (∀ N : ℕ, 1 ≤ N → ∀ u : FourierVelocity,
      IsDivergenceFree (cubicLattice N) u →
      totalEnstrophy (cubicLattice N) u ≤ 1 →
      orbitSymSpectralRadius (cubicLattice N) (symOrbitStretching (cubicLattice N) u) ≤
        (13 / 3) * Real.sqrt 2 ∧
      orbitMatrixInfNorm (cubicLattice N) (symOrbitStretching (cubicLattice N) u) ≤
        (13 / 3) * Real.sqrt 2 ∧
      criticalThresholdRatio N (cubicLattice N) u ≤ ((13 / 3) * Real.sqrt 2) / ((N : ℝ) ^ 2)) ∧
    (∀ N : ℕ, 2 ≤ N → ∃ u : FourierVelocity,
      IsDivergenceFree (cubicLattice N) u ∧
      IsRealitySymmetric (cubicLattice N) u ∧
      totalEnstrophy (cubicLattice N) u ≤ 1 ∧
      Real.sqrt 2 / 10500 ≤
        orbitSymSpectralRadius (cubicLattice N) (symOrbitStretching (cubicLattice N) u)) := by
  have hsqrt2_sq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsqrt2_cube : (Real.sqrt 2) ^ 3 = 2 * Real.sqrt 2 := by
    calc
      (Real.sqrt 2) ^ 3 = (Real.sqrt 2) ^ 2 * Real.sqrt 2 := by ring
      _ = 2 * Real.sqrt 2 := by rw [hsqrt2_sq]
  constructor
  · intro N _ u hdiv henst
    have hsum2 : (∑ k ∈ cubicLattice N, (waveNormSq k : ℝ) * modeNormSq u k) ≤ (Real.sqrt 2) ^ 2 := by
      rw [hsqrt2_sq]; dsimp [totalEnstrophy] at henst; linarith
    rcases uniform_enstrophy_twoSided_orbitStretching_bounds
      (isOctahedralTruncation_cubicLattice N) hdiv (Real.sqrt_nonneg 2) hsum2 with
      ⟨_, _, hV, hρ⟩
    have hval : (13 / 6) * (Real.sqrt 2) ^ 3 = (13 / 3) * Real.sqrt 2 := by
      rw [hsqrt2_cube]; ring
    rw [hval] at hV hρ
    refine ⟨hρ, hV, ?_⟩
    dsimp [criticalThresholdRatio]
    exact div_le_div_of_nonneg_right hρ (sq_nonneg _)
  · intro N hN
    rcases low_regularity_orbitStretching_lower_bound hN (s := 1) (M := Real.sqrt 2)
      (by norm_num) (le_refl 1) (Real.sqrt_nonneg 2) with
      ⟨u, hdiv, hreal, hsob, hρ, _⟩
    refine ⟨u, hdiv, hreal, ?_, ?_⟩
    · dsimp [totalEnstrophy]
      dsimp [sobolevNormSq] at hsob
      simp only [Real.rpow_one] at hsob
      rw [hsqrt2_sq] at hsob
      linarith
    · have hN0 : ((N : ℝ) ^ (3 - 3 * (1 : ℝ))) = 1 := by norm_num
      rw [hN0, mul_one, hsqrt2_cube] at hρ
      linarith

/-- **Exact Onsager `s = 1 / 3` Deterministic Orbit-Subcriticality Dichotomy**:
For `N ≥ 2` and `M ≥ 0` on `Λ_N^cube` across `0 ≤ s ≤ 1`, the deterministic critical viscosity
threshold ratio `ν_c*(N; u) = ρ(V_N(u)) / N²` obeys the sharp two-sided `Θ(M³ N^(1 - 3s))` law:
* Every divergence-free `u` with `‖u‖_{H^s}² ≤ M²` satisfies
  `ν_c*(N; u) ≤ (52 / 3) M³ N^(1 - 3s)` (decaying to `0` as `N → ∞` whenever `s > 1 / 3`, lowering
  `arXiv:2603.23293v1` Theorem 7.2's `s > 3 / 2` threshold down to the Onsager exponent `s > 1 / 3`);
* There exists a divergence-free, reality-symmetric `u` with `‖u‖_{H^s}² ≤ M²` and
  `ν_c*(N; u) ≥ (1 / 21000) M³ N^(1 - 3s)` (bounded away from `0` at `s = 1 / 3` when `M > 0` and
  diverging as `N^(1 - 3s) → +∞` whenever `0 ≤ s < 1 / 3`). -/
theorem onsager_one_third_orbit_subcriticality_dichotomy
    {N : ℕ} (hN : 2 ≤ N) {s M : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hM : 0 ≤ M) :
    (∀ u : FourierVelocity,
      IsDivergenceFree (cubicLattice N) u →
      sobolevNormSq (cubicLattice N) s u ≤ M ^ 2 →
      criticalThresholdRatio N (cubicLattice N) u ≤
        (52 / 3) * M ^ 3 * ((N : ℝ) ^ (1 - 3 * s))) ∧
    (∃ u : FourierVelocity,
      IsDivergenceFree (cubicLattice N) u ∧
      IsRealitySymmetric (cubicLattice N) u ∧
      sobolevNormSq (cubicLattice N) s u ≤ M ^ 2 ∧
      (1 / 21000) * M ^ 3 * ((N : ℝ) ^ (1 - 3 * s)) ≤
        criticalThresholdRatio N (cubicLattice N) u) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hdiv_pow : ((N : ℝ) ^ (3 - 3 * s)) / ((N : ℝ) ^ 2) = (N : ℝ) ^ (1 - 3 * s) := by
    have hsq : ((N : ℝ) ^ 2) = (N : ℝ) ^ (2 : ℝ) := by
      rw [← Real.rpow_natCast]; norm_num
    rw [hsq, ← Real.rpow_sub hN_pos]
    congr 1; ring
  constructor
  · intro u hdiv hsob
    rcases low_regularity_orbitStretching_upper_bound (by omega : 1 ≤ N)
      (isOctahedralTruncation_cubicLattice N) (Finset.Subset.refl _) hs0 hs1 hM hdiv hsob with
      ⟨_, hρ⟩
    dsimp [criticalThresholdRatio]
    calc
      orbitSymSpectralRadius (cubicLattice N) (symOrbitStretching (cubicLattice N) u) / ((N : ℝ) ^ 2)
          ≤ ((52 / 3) * M ^ 3 * ((N : ℝ) ^ (3 - 3 * s))) / ((N : ℝ) ^ 2) :=
            div_le_div_of_nonneg_right hρ (sq_nonneg _)
      _ = (52 / 3) * M ^ 3 * (((N : ℝ) ^ (3 - 3 * s)) / ((N : ℝ) ^ 2)) := by ring
      _ = (52 / 3) * M ^ 3 * ((N : ℝ) ^ (1 - 3 * s)) := by rw [hdiv_pow]
  · rcases low_regularity_orbitStretching_lower_bound hN hs0 hs1 hM with
      ⟨u, hdiv, hreal, hsob, hρ, _⟩
    refine ⟨u, hdiv, hreal, hsob, ?_⟩
    dsimp [criticalThresholdRatio]
    calc
      (1 / 21000) * M ^ 3 * ((N : ℝ) ^ (1 - 3 * s))
          = (1 / 21000) * M ^ 3 * (((N : ℝ) ^ (3 - 3 * s)) / ((N : ℝ) ^ 2)) := by rw [hdiv_pow]
      _ = ((1 / 21000) * M ^ 3 * ((N : ℝ) ^ (3 - 3 * s))) / ((N : ℝ) ^ 2) := by ring
      _ ≤ orbitSymSpectralRadius (cubicLattice N) (symOrbitStretching (cubicLattice N) u) /
            ((N : ℝ) ^ 2) := div_le_div_of_nonneg_right hρ (sq_nonneg _)

/-! ## Part 3: Physical Navier–Stokes Convection Tensor and True Fourier–Galerkin ODE -/

/-- Exact right-hand side of the unforced 3D periodic Fourier–Galerkin Navier–Stokes ODE on a finite
wavevector truncation `D ⊂ ℤ³ \ {0}` with the true physical convection tensor
`-i P(k) ∑_{p ∈ D, k - p ∈ D} (û_p · (k - p)) û_{k - p}`:
`(d/dt) û_k = -ν |k|² û_k - i P(k) ∑_{p ∈ D, k - p ∈ D} (û_p · (k - p)) û_{k - p}` for `k ∈ D`
(and `0` outside `D`). Unlike the scalar-dot expression `(k - p)(û_p · û_{k - p})`, swapping
`(p, k - p)` does **not** cancel the nonlinear advection sum. -/
noncomputable def galerkinNavierStokesRHS
    (ν : ℝ) (D : Finset Wavevector) (u : FourierVelocity) : FourierVelocity :=
  fun k j =>
    if k ∈ D then
      -(ν : ℂ) * (waveNormSq k : ℂ) * u k j +
        ∑ p ∈ D.filter (fun p => k - p ∈ D),
          (-Complex.I) *
            fourierLerayProj k
              (fun l => (∑ m : Fin 3, u p m * (((k - p) m : ℤ) : ℂ)) * u (k - p) l) j
    else 0

/-- Physical per-triad convective enstrophy transfer
`|k|² Re(conj(û_k) · [-i P(k)((û_p · (k - p)) û_{k - p})])` generated by the true Navier–Stokes
advection term `(u · ∇) u`. -/
noncomputable def physicalTriadEnstrophyTransfer
    (u : FourierVelocity) (k p : Wavevector) : ℝ :=
  let q := k - p
  let adv : Fin 3 → ℂ := fun l => (∑ m : Fin 3, u p m * ((q m : ℤ) : ℂ)) * u q l
  (waveNormSq k : ℝ) *
    (∑ j : Fin 3, starRingEnd ℂ (u k j) * (-Complex.I * fourierLerayProj k adv j)).re

/-- Raw orbit-level transfer matrix associated with the physical Navier–Stokes convection tensor. -/
noncomputable def physicalRawOrbitTransfer
    (D : Finset Wavevector) (u : FourierVelocity) (α β : Finset Wavevector) : ℝ :=
  (1 / (α.card : ℝ)) *
    ∑ k ∈ α, ∑ p ∈ β.filter (fun p => k - p ∈ D), physicalTriadEnstrophyTransfer u k p

/-- Symmetrized orbit-level stretching matrix associated with the physical Navier–Stokes convection
tensor. -/
noncomputable def physicalSymOrbitStretching
    (D : Finset Wavevector) (u : FourierVelocity) (α β : Finset Wavevector) : ℝ :=
  (physicalRawOrbitTransfer D u α β + physicalRawOrbitTransfer D u β α) / 2

/-- Four-mode divergence-free, Hermitian reality-symmetric witness field supported on
`{±e₁, ±e₂}` with `u(±e₁) = e₂` and `u(±e₂) = e₃`, separating true Navier–Stokes convection
(`galerkinNavierStokesRHS` at `k = e₁ + e₂` equals `-i e₃`) from pure heat flow. -/
def orthogonalCrossModeWitness (m : Wavevector) : Fin 3 → ℂ :=
  if m = ![1, 0, 0] ∨ m = ![-1, 0, 0] then
    ![0, 1, 0]
  else if m = ![0, 1, 0] ∨ m = ![0, -1, 0] then
    ![0, 0, 1]
  else
    0

/-- Verification on `{±e₁, ±e₂}` that `orthogonalCrossModeWitness` is divergence-free and Hermitian
reality-symmetric, and that `galerkinNavierStokesRHS` evaluates to `-i e₃ = ![0, 0, -i]` at
`k = e₁ + e₂ = ![1, 1, 0]` for every `N ≥ 1` and every viscosity `ν : ℝ`. -/
theorem galerkinNavierStokesRHS_orthogonalCrossModeWitness {N : ℕ} (hN : 1 ≤ N) (ν : ℝ) :
    IsDivergenceFree (cubicLattice N) orthogonalCrossModeWitness ∧
    IsRealitySymmetric (cubicLattice N) orthogonalCrossModeWitness ∧
    galerkinNavierStokesRHS ν (cubicLattice N) orthogonalCrossModeWitness ![1, 1, 0] =
      ![0, 0, -Complex.I] := by
  have hdiv : IsDivergenceFree (cubicLattice N) orthogonalCrossModeWitness := by
    intro k _
    rw [sum_fin_three]
    dsimp [orthogonalCrossModeWitness]
    by_cases h1 : k = ![1, 0, 0] ∨ k = ![-1, 0, 0]
    · rw [if_true_eq h1]
      rcases h1 with rfl | rfl <;> simp
    · rw [if_false_eq h1]
      by_cases h2 : k = ![0, 1, 0] ∨ k = ![0, -1, 0]
      · rw [if_true_eq h2]
        rcases h2 with rfl | rfl <;> simp
      · rw [if_false_eq h2]
        simp
  have hreal : IsRealitySymmetric (cubicLattice N) orthogonalCrossModeWitness := by
    intro k _ j
    have hneg1 : (-k = ![1, 0, 0] ∨ -k = ![-1, 0, 0]) ↔ (k = ![1, 0, 0] ∨ k = ![-1, 0, 0]) := by
      have ha : -(![1, 0, 0] : Wavevector) = ![-1, 0, 0] := by funext i; fin_cases i <;> rfl
      have hb : -(![-1, 0, 0] : Wavevector) = ![1, 0, 0] := by funext i; fin_cases i <;> rfl
      rw [neg_eq_iff_eq_neg, neg_eq_iff_eq_neg, ha, hb, or_comm]
    have hneg2 : (-k = ![0, 1, 0] ∨ -k = ![0, -1, 0]) ↔ (k = ![0, 1, 0] ∨ k = ![0, -1, 0]) := by
      have ha : -(![0, 1, 0] : Wavevector) = ![0, -1, 0] := by funext i; fin_cases i <;> rfl
      have hb : -(![0, -1, 0] : Wavevector) = ![0, 1, 0] := by funext i; fin_cases i <;> rfl
      rw [neg_eq_iff_eq_neg, neg_eq_iff_eq_neg, ha, hb, or_comm]
    dsimp [orthogonalCrossModeWitness]
    by_cases h1 : k = ![1, 0, 0] ∨ k = ![-1, 0, 0]
    · rw [if_true_eq (hneg1.mpr h1), if_true_eq h1]
      fin_cases j <;> simp
    · rw [if_false_eq (hneg1.not.mpr h1), if_false_eq h1]
      by_cases h2 : k = ![0, 1, 0] ∨ k = ![0, -1, 0]
      · rw [if_true_eq (hneg2.mpr h2), if_true_eq h2]
        fin_cases j <;> simp
      · rw [if_false_eq (hneg2.not.mpr h2), if_false_eq h2]
        simp
  refine ⟨hdiv, hreal, ?_⟩
  let k₀ : Wavevector := ![1, 1, 0]
  let e₁ : Wavevector := ![1, 0, 0]
  let e₂ : Wavevector := ![0, 1, 0]
  have hk₀_mem : k₀ ∈ cubicLattice N := by
    rw [mem_cubicLattice_iff]
    refine ⟨fun h => by have := congrFun h 0; dsimp [k₀] at this; omega, ?_⟩
    rw [waveSupNorm_le_iff]
    intro i; fin_cases i <;> dsimp [k₀] <;> omega
  have he₁_filter : e₁ ∈ (cubicLattice N).filter (fun p => k₀ - p ∈ cubicLattice N) := by
    rw [Finset.mem_filter]
    refine ⟨?_, ?_⟩
    · rw [mem_cubicLattice_iff]
      refine ⟨fun h => by have := congrFun h 0; dsimp [e₁] at this; omega, ?_⟩
      rw [waveSupNorm_le_iff]
      intro i; fin_cases i <;> dsimp [e₁] <;> omega
    · rw [mem_cubicLattice_iff]
      refine ⟨fun h => by have := congrFun h 1; dsimp [k₀, e₁] at this; omega, ?_⟩
      rw [waveSupNorm_le_iff]
      intro i; fin_cases i <;> dsimp [k₀, e₁] <;> omega
  have hu_k₀ : orthogonalCrossModeWitness k₀ = 0 := by
    have h1 : ¬ (k₀ = ![1, 0, 0] ∨ k₀ = ![-1, 0, 0]) := by
      rintro (h | h)
      · have := congrFun h 1; dsimp [k₀] at this; omega
      · have := congrFun h 0; dsimp [k₀] at this; omega
    have h2 : ¬ (k₀ = ![0, 1, 0] ∨ k₀ = ![0, -1, 0]) := by
      rintro (h | h) <;> (have := congrFun h 0; dsimp [k₀] at this; omega)
    unfold orthogonalCrossModeWitness
    rw [if_false_eq h1, if_false_eq h2]
  have hadv_other : ∀ p : Wavevector, p ≠ e₁ →
      (fun l : Fin 3 =>
        (∑ m : Fin 3, orthogonalCrossModeWitness p m * (((k₀ - p) m : ℤ) : ℂ)) *
          orthogonalCrossModeWitness (k₀ - p) l) = 0 := by
    intro p hp_ne
    by_cases hp1 : p = ![1, 0, 0] ∨ p = ![-1, 0, 0]
    · rcases hp1 with rfl | rfl
      · exact (hp_ne rfl).elim
      · have hq0 : orthogonalCrossModeWitness (k₀ - ![-1, 0, 0]) = 0 := by
          have ha : ¬ (k₀ - ![-1, 0, 0] = ![1, 0, 0] ∨ k₀ - ![-1, 0, 0] = ![-1, 0, 0]) := by
            rintro (h | h) <;> (have := congrFun h 0; dsimp [k₀] at this; omega)
          have hb : ¬ (k₀ - ![-1, 0, 0] = ![0, 1, 0] ∨ k₀ - ![-1, 0, 0] = ![0, -1, 0]) := by
            rintro (h | h) <;> (have := congrFun h 0; dsimp [k₀] at this; omega)
          unfold orthogonalCrossModeWitness
          rw [if_false_eq ha, if_false_eq hb]
        funext l; rw [hq0]; simp
    · by_cases hp2 : p = ![0, 1, 0] ∨ p = ![0, -1, 0]
      · rcases hp2 with rfl | rfl
        · have hdot0 :
              (∑ m : Fin 3, orthogonalCrossModeWitness ![0, 1, 0] m *
                (((k₀ - (![0, 1, 0] : Wavevector)) m : ℤ) : ℂ)) = 0 := by
            have hue2 : orthogonalCrossModeWitness ![0, 1, 0] = ![0, 0, 1] := by
              have h1 : ¬ ((![0, 1, 0] : Wavevector) = ![1, 0, 0] ∨ (![0, 1, 0] : Wavevector) = ![-1, 0, 0]) := by
                rintro (h | h) <;> (have := congrFun h 1; dsimp at this; omega)
              have h2 : (![0, 1, 0] : Wavevector) = ![0, 1, 0] ∨ (![0, 1, 0] : Wavevector) = ![0, -1, 0] :=
                Or.inl rfl
              unfold orthogonalCrossModeWitness
              rw [if_false_eq h1, if_true_eq h2]
            rw [hue2, sum_fin_three]
            simp [k₀]
          funext l; rw [hdot0, zero_mul]; rfl
        · have hq0 : orthogonalCrossModeWitness (k₀ - ![0, -1, 0]) = 0 := by
            have ha : ¬ (k₀ - ![0, -1, 0] = ![1, 0, 0] ∨ k₀ - ![0, -1, 0] = ![-1, 0, 0]) := by
              rintro (h | h) <;> (have := congrFun h 1; dsimp [k₀] at this; omega)
            have hb : ¬ (k₀ - ![0, -1, 0] = ![0, 1, 0] ∨ k₀ - ![0, -1, 0] = ![0, -1, 0]) := by
              rintro (h | h) <;> (have := congrFun h 1; dsimp [k₀] at this; omega)
            unfold orthogonalCrossModeWitness
            rw [if_false_eq ha, if_false_eq hb]
          funext l; rw [hq0]; simp
      · have hp0 : orthogonalCrossModeWitness p = 0 := by
          unfold orthogonalCrossModeWitness
          rw [if_false_eq hp1, if_false_eq hp2]
        funext l; rw [hp0]; simp
  have hproj0 : fourierLerayProj k₀ 0 = 0 := by
    funext j; dsimp [fourierLerayProj]; split_ifs <;> simp
  have hsub_e : k₀ - e₁ = e₂ := by funext i; fin_cases i <;> rfl
  have hadv_e₁ :
      (fun l : Fin 3 =>
        (∑ m : Fin 3, orthogonalCrossModeWitness e₁ m * (((k₀ - e₁) m : ℤ) : ℂ)) *
          orthogonalCrossModeWitness (k₀ - e₁) l) = ![0, 0, 1] := by
    rw [hsub_e]
    have hue1 : orthogonalCrossModeWitness e₁ = ![0, 1, 0] := by
      have h1 : e₁ = ![1, 0, 0] ∨ e₁ = ![-1, 0, 0] := Or.inl rfl
      unfold orthogonalCrossModeWitness; rw [if_true_eq h1]
    have hue2 : orthogonalCrossModeWitness e₂ = ![0, 0, 1] := by
      have h1 : ¬ (e₂ = ![1, 0, 0] ∨ e₂ = ![-1, 0, 0]) := by
        rintro (h | h) <;> (have := congrFun h 1; dsimp [e₂] at this; omega)
      have h2 : e₂ = ![0, 1, 0] ∨ e₂ = ![0, -1, 0] := Or.inl rfl
      unfold orthogonalCrossModeWitness; rw [if_false_eq h1, if_true_eq h2]
    rw [hue1, hue2, sum_fin_three]
    dsimp [e₂]
    funext l; fin_cases l <;> norm_num
  have hproj_e₃ : fourierLerayProj k₀ ![0, 0, 1] = ![0, 0, 1] := by
    have hwn : waveNormSq k₀ = 2 := by decide
    dsimp [fourierLerayProj]
    rw [hwn]
    simp only [OfNat.ofNat_ne_zero, ↓reduceIte]
    rw [sum_fin_three]
    dsimp [k₀]
    funext j; fin_cases j <;> norm_num
  funext j
  change (if k₀ ∈ cubicLattice N then _ else 0) = ![0, 0, -Complex.I] j
  rw [if_true_eq hk₀_mem, hu_k₀]
  have hsum_single :
      (∑ p ∈ (cubicLattice N).filter (fun p => k₀ - p ∈ cubicLattice N),
        (-Complex.I) *
          fourierLerayProj k₀
            (fun l => (∑ m : Fin 3, orthogonalCrossModeWitness p m * (((k₀ - p) m : ℤ) : ℂ)) *
              orthogonalCrossModeWitness (k₀ - p) l) j) =
      (-Complex.I) * fourierLerayProj k₀ ![0, 0, 1] j := by
    rw [Finset.sum_eq_single e₁]
    · rw [hadv_e₁]
    · intro p _ hp_ne
      rw [hadv_other p hp_ne, hproj0]
      simp
    · intro hnot
      exact (hnot he₁_filter).elim
  rw [hsum_single, hproj_e₃]
  fin_cases j <;> simp

end TruthMines.NavierStokes3DOrbitAndAPosteriori
