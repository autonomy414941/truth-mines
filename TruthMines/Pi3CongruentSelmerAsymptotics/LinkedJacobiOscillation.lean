import TruthMines.Pi3CongruentSelmerAsymptotics.QuadraticLindelof

set_option autoImplicit false

/-!
# Linked Jacobi-Symbol Oscillation Sieve, Exact `2`-Selmer Moments, and Rank-Density Corollaries

This module completes the analytic `2`-Selmer moment proof (relative to `dedekindZeta_criticalLine`
in `TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis`, imported via `QuadraticLindelof.lean`)
for the `(π/3)`- and `(2π/3)`-congruent number elliptic curve families `E_{n, π/3}` and `E_{n, 2π/3}`
over `ℚ`:

1. **`16`-Tuple Linked Remainder Sieve (`abs_sum_pi3LinkedRem_le`)**:
   Rewriting `∑_{n ∈ S(X, h)} pi3LinkedRem n` as an average over pairwise-coprime `16`-tuples
   `D : Fin 16 → ℕ` with `∏_a D_a ∈ S(X, h)` whose active support `activeSupp D` contains at least
   one linked pair (`isUnlinkedSet (activeSupp D) = false`), we split at exact power-of-`2`
   logarithmic cutoffs `2^{K₁(X)} ≈ (log X)^{640}` and `2^{K₂(X)} = 2^{10 K₁(X)} ≈ (log X)^{6400}`:
   - **Case C** (all active linked buckets `< 2^{K₂(X)}`, grouped directly by the `≤ 2^{16}` active
     supports `S = activeSupp D` with zero dyadic-box factor): by
     `card_center_le_three_of_not_unlinked`, the unlinked center `centerSet S` has `#centerSet S ≤ 3`,
     while `m = ∏_{b ∉ centerSet S} D_b ≤ min(X, 2^{16 K₂(X)})` has `log m = O(log log X)`,
     yielding `O(X (log X)^{-5/8} (log log X)^4)`.
   - **Large-Linked Remainder** (at least one active linked bucket `≥ 2^{K₂(X)}`), partitioned into
     `≤ (log₂ X + 1)^{16}` dyadic boxes `k_a = ⌊log₂ D_a⌋` and split into:
     - **Case B** (no two linked buckets both `≥ 2^{K₁(X)}`): single-variable Jacobi oscillation via
       `abs_sum_admissibleAll_jacobiSym_interval_le`, saving `(log X)^{174 - 1200} = (log X)^{-1026}`.
     - **Case A** (two linked buckets `2^{K₁(X)} ≤ 2^{k_a} ≤ 2^{k_b}`): power-of-`2` sub-interval
       dissection `M = 2^{K_M(X)} ≈ (log X)^{26}` plus weighted Cauchy–Schwarz and off-diagonal
       `Q = x₁ x₂` Jacobi cancellation (`not_isSquare_mul_of_squarefree_ne`), saving `(log X)^{-6}`.

2. **Exact Replacement of Bhowmick–Pal (`arXiv:2602.08912v2`, Theorem 1.2 & Corollaries) and
   `(2π/3)`-Congruent Moment Theorems**:
   - `abs_sum_two_pow_selmerRankPi3_sub_main_le` & `tendsto_avg_two_pow_selmerRankPi3`:
     true asymptotic averages **`4`** on `S(X, 5)` and **`5`** on `S(X, 13)` (refuting `9`).
   - `abs_sum_two_pow_selmerRankTwoPi3_sub_main_le` & `tendsto_avg_two_pow_selmerRankTwoPi3`:
     asymptotic averages **`8`** on `S(X, 5)` and **`10`** on `S(X, 13)` for `E_{n, 2π/3}`
     (cf. Bhowmick, *Proc. Math. Sci.* 136:61, Dec 7, 2026).
   - Consequences of the corrected moment combined with Wei–Guo's `2`-Selmer parity theorem
     (`arXiv:2210.01678`, Theorem 1.3; Bhowmick–Pal Theorem 6.1), correcting Bhowmick–Pal Section 6:
     `density_selmerRankPi3_eq_one_on_thirteen` (density `≥ 1 / 2 - o(1)` of exact `2`-Selmer rank
     `s(E_{n, π/3}) = 1` on `S(X, 13)`, sharpening Corollary 6.8),
     `density_selmerRankPi3_le_two_on_five` (density `≥ 4 / 5 - o(1)` of `s(E_{n, π/3}) ∈ {0, 2}`
     on `S(X, 5)`, improving Corollary 6.3 from `7 / 16` to `4 / 5`), and
     `mean_selmerRankPi3_le` (secant-line mean rank bounds `≤ 2 + o(1)`, improving Corollaries 6.2
     and 6.7 from `9 / 2` on `S(X, 5)` and `10 / 3` on `S(X, 13)` to `2`).
-/

namespace TruthMines.Pi3CongruentSelmerAsymptotics

open Filter Real
open scoped BigOperators Topology Classical

/-! ## Section 1: `AdmissibleAll` Arithmetic, Squarefree Tuple Counting, and `16`-Tuple Sums -/

theorem admissibleAll_one : AdmissibleAll 1 :=
  ⟨squarefree_one, fun _ hp hd ↦ absurd hd hp.not_dvd_one⟩

theorem AdmissibleAll.pos {n : ℕ} (hn : AdmissibleAll n) : 1 ≤ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · exact absurd hn.1 not_squarefree_zero
  · exact hpos

theorem AdmissibleAll.mod_four_eq_one {n : ℕ} (hn : AdmissibleAll n) : n % 4 = 1 := by
  have hm := hn.mod24_mem
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with h | h | h | h <;> omega

theorem AdmissibleAll.odd {n : ℕ} (hn : AdmissibleAll n) : Odd n := by
  rw [Nat.odd_iff]
  have := hn.mod_four_eq_one
  omega

theorem AdmissibleAll.five_le_of_ne_one {n : ℕ} (hn : AdmissibleAll n) (hne1 : n ≠ 1) :
    5 ≤ n := by
  have h1 : 1 ≤ n := hn.pos
  have hp : n.minFac.Prime := Nat.minFac_prime hne1
  have hd : n.minFac ∣ n := Nat.minFac_dvd n
  have hm4 : n.minFac % 4 = 1 := hn.2 n.minFac hp hd
  have hp_ge5 : 5 ≤ n.minFac := by
    have hp2 := hp.two_le
    have hne2 : n.minFac ≠ 2 := by omega
    have hne3 : n.minFac ≠ 3 := by omega
    have hne4 : n.minFac ≠ 4 := fun h4 ↦ absurd (h4 ▸ hp) (by decide)
    omega
  exact hp_ge5.trans (Nat.le_of_dvd h1 hd)

theorem AdmissibleAll.coprime_six {n : ℕ} (hn : AdmissibleAll n) : Nat.Coprime n 6 := by
  have h2 : Nat.Coprime n 2 := by
    rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
    have := hn.mod_four_eq_one
    omega
  have h3 : Nat.Coprime n 3 := by
    rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_three]
    intro hd3
    have := hn.2 3 Nat.prime_three hd3
    omega
  simpa using h2.mul_right h3

theorem AdmissibleAll.not_isSquare_of_ne_one {n : ℕ} (hn : AdmissibleAll n) (hne1 : n ≠ 1) :
    ¬IsSquare n := by
  rintro ⟨r, rfl⟩
  have hu : IsUnit r := hn.1 r (dvd_refl (r * r))
  rw [Nat.isUnit_iff] at hu
  exact hne1 (by rw [hu])

/-- The product of two distinct squarefree natural numbers is never a square. -/
theorem not_isSquare_mul_of_squarefree_ne {x₁ x₂ : ℕ}
    (h₁ : Squarefree x₁) (h₂ : Squarefree x₂) (hne : x₁ ≠ x₂) :
    ¬IsSquare (x₁ * x₂) := by
  rintro ⟨r, hrr⟩
  have hx₁0 : x₁ ≠ 0 := fun h0 ↦ not_squarefree_zero (h0 ▸ h₁)
  have hx₂0 : x₂ ≠ 0 := fun h0 ↦ not_squarefree_zero (h0 ▸ h₂)
  have hpf_sub : ∀ {u v : ℕ}, Squarefree u → v ≠ 0 → u * v = r * r →
      u.primeFactors ⊆ v.primeFactors := by
    intro u v hu hv0 huv p hp
    have hpP : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hpu : p ∣ u := Nat.dvd_of_mem_primeFactors hp
    by_contra hpv
    have hnv : ¬(p ∣ v) := fun hdv ↦ hpv (Nat.mem_primeFactors.mpr ⟨hpP, hdv, hv0⟩)
    have hpr2 : p ∣ r * r := huv ▸ dvd_mul_of_dvd_left hpu v
    have hpr : p ∣ r := hpP.prime.dvd_or_dvd hpr2 |>.elim id id
    have hp2_uv : p * p ∣ u * v := huv.symm ▸ mul_dvd_mul hpr hpr
    have hcop_pv : Nat.Coprime p v := (hpP.coprime_iff_not_dvd).mpr hnv
    have hp2_u : p * p ∣ u := (hcop_pv.mul_left hcop_pv).dvd_of_dvd_mul_right hp2_uv
    exact hpP.prime.not_isUnit (hu p hp2_u)
  have hpf_eq : x₁.primeFactors = x₂.primeFactors :=
    Finset.Subset.antisymm (hpf_sub h₁ hx₂0 hrr)
      (hpf_sub h₂ hx₁0 ((mul_comm x₂ x₁).trans hrr))
  apply hne
  rw [← Nat.prod_primeFactors_of_squarefree h₁, ← Nat.prod_primeFactors_of_squarefree h₂, hpf_eq]

theorem admissibleAll_prod_and_omega {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℕ)
    (hadm : ∀ i ∈ s, AdmissibleAll (f i))
    (hcop : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Nat.Coprime (f i) (f j)) :
    AdmissibleAll (∏ i ∈ s, f i) ∧
    (∏ i ∈ s, f i).primeFactors.card = ∑ i ∈ s, (f i).primeFactors.card := by
  induction s using Finset.induction_on with
  | empty =>
    simp [admissibleAll_one]
  | @insert a s ha ih =>
    have hadm_a : AdmissibleAll (f a) := hadm a (Finset.mem_insert_self a s)
    have hadm_s : ∀ i ∈ s, AdmissibleAll (f i) :=
      fun i hi ↦ hadm i (Finset.mem_insert_of_mem hi)
    have hcop_s : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Nat.Coprime (f i) (f j) :=
      fun i hi j hj hij ↦ hcop i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij
    obtain ⟨hprod_adm, hprod_card⟩ := ih hadm_s hcop_s
    have hcop_as : Nat.Coprime (f a) (∏ i ∈ s, f i) :=
      Nat.Coprime.prod_right fun i hi ↦
        hcop a (Finset.mem_insert_self a s) i (Finset.mem_insert_of_mem hi)
          (fun h ↦ ha (h ▸ hi))
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    refine ⟨hadm_a.mul hprod_adm hcop_as, ?_⟩
    rw [hcop_as.primeFactors_mul,
      Finset.card_union_of_disjoint hcop_as.disjoint_primeFactors, hprod_card]

/-- Quadratic reciprocity symmetry on `AdmissibleAll` integers: `J(u | v) = J(v | u)` for all
`AdmissibleAll u` and `AdmissibleAll v`. -/
theorem jacobiSym_comm_of_admissibleAll {u v : ℕ}
    (hu : AdmissibleAll u) (hv : AdmissibleAll v) :
    jacobiSym (u : ℤ) v = jacobiSym (v : ℤ) u :=
  jacobiSym.quadratic_reciprocity_one_mod_four hu.mod_four_eq_one hv.odd

/-- `jacobiSym 3 x` depends only on `(x : ZMod 24)` for `AdmissibleAll x`. -/
theorem jacobiSym_three_eq_of_zmod24 {x : ℕ} {r : ZMod 24}
    (hx : AdmissibleAll x) (hxr : (x : ZMod 24) = r) :
    jacobiSym 3 x = jacobiSym 3 r.val := by
  have hx_val : x % 24 = r.val := by
    rw [← ZMod.val_natCast, hxr]
  have hr4 : r.val % 4 = 1 := by
    have hx4 := hx.mod_four_eq_one
    omega
  change jacobiSym ((3 : ℕ) : ℤ) x = jacobiSym ((3 : ℕ) : ℤ) r.val
  rw [jacobiSym.quadratic_reciprocity_one_mod_four' (by decide : Odd 3) hx.mod_four_eq_one,
    jacobiSym.quadratic_reciprocity_one_mod_four' (by decide : Odd 3) hr4,
    jacobiSym.mod_left (x : ℤ) 3, jacobiSym.mod_left (r.val : ℤ) 3]
  have hmod3 : (x : ℤ) % ((3 : ℕ) : ℤ) = (r.val : ℤ) % ((3 : ℕ) : ℤ) := by omega
  rw [hmod3]

/-- Polynomial-in-`k` squarefree harmonic bound:
`∑_{1 ≤ m ≤ M, Squarefree m} k^{ω(m)} / m ≤ (1 + log M)^k` for every `k : ℕ` and `M ≥ 1`. -/
theorem sum_pow_omega_div_self_le_log_pow (k : ℕ) {M : ℕ} (hM : 1 ≤ M) :
    (∑ m ∈ (Finset.Icc 1 M).filter Squarefree,
      ((k : ℝ) ^ m.primeFactors.card) / (m : ℝ)) ≤
      (1 + Real.log (M : ℝ)) ^ k := by
  have hprim := TruthMines.Core.NumberTheory.Sieve.sum_pow_cardDistinctFactors_div_self_le_log_pow
    (P := primorial M) (k := k) (M : ℝ) (by exact_mod_cast hM) (squarefree_primorial M)
  have hsub : (Finset.Icc 1 M).filter Squarefree ⊆ (primorial M).divisors := by
    intro m hm
    obtain ⟨hmIcc, hsq⟩ := Finset.mem_filter.mp hm
    obtain ⟨_, hmM⟩ := Finset.mem_Icc.mp hmIcc
    exact Nat.mem_divisors.mpr
      ⟨dvd_trans hsq.dvd_primorial (primorial_dvd_primorial hmM), primorial_ne_zero M⟩
  calc (∑ m ∈ (Finset.Icc 1 M).filter Squarefree, ((k : ℝ) ^ m.primeFactors.card) / (m : ℝ))
      = ∑ m ∈ (Finset.Icc 1 M).filter Squarefree,
          if (m : ℝ) ≤ (M : ℝ) then
            (k : ℝ) ^ (ArithmeticFunction.cardDistinctFactors m) / (m : ℝ)
          else 0 := by
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        have hmM : (m : ℝ) ≤ (M : ℝ) :=
          by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).2
        have hcard : m.primeFactors.card = ArithmeticFunction.cardDistinctFactors m := by
          rw [ArithmeticFunction.cardDistinctFactors_apply, ← List.card_toFinset]
          rfl
        simp [hmM, hcard]
    _ ≤ ∑ d ∈ (primorial M).divisors,
          if (d : ℝ) ≤ (M : ℝ) then
            (k : ℝ) ^ (ArithmeticFunction.cardDistinctFactors d) / (d : ℝ)
          else 0 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by
          split_ifs <;> positivity
    _ ≤ (1 + Real.log (M : ℝ)) ^ k := by simpa using hprim

/-- Finite set of `16`-tuples supported on `A ⊆ Fin 16` (`D b = 1` for `b ∉ A`) with
`∏_{a ∈ A} D a = m`. -/
noncomputable def tupleFiber (A : Finset (Fin 16)) (m : ℕ) : Finset (Fin 16 → ℕ) :=
  (Fintype.piFinset fun a : Fin 16 ↦ if a ∈ A then m.divisors else ({1} : Finset ℕ)).filter
    fun D ↦ ∏ a ∈ A, D a = m

/-- For every `A ⊆ Fin 16` and every nonzero squarefree `m`, at most `(#A)^{ω(m)}` tuples
in `tupleFiber A m` multiply to `m`. -/
theorem card_tupleFiber_le_pow_omega (A : Finset (Fin 16)) {m : ℕ}
    (hsq : Squarefree m) (hm0 : m ≠ 0) :
    (tupleFiber A m).card ≤ A.card ^ m.primeFactors.card := by
  have hex_prime : ∀ D ∈ tupleFiber A m, ∀ p : m.primeFactors,
      ∃ a ∈ A, p.1 ∣ D a := by
    intro D hD p
    have hpP : p.1.Prime := Nat.prime_of_mem_primeFactors p.2
    have hpm : p.1 ∣ ∏ a ∈ A, D a := by
      rw [(Finset.mem_filter.mp hD).2]
      exact Nat.dvd_of_mem_primeFactors p.2
    exact Prime.exists_mem_finset_dvd hpP.prime hpm
  let φ : (D : Fin 16 → ℕ) → D ∈ tupleFiber A m → (m.primeFactors → Fin 16) :=
    fun D hD p ↦ Classical.choose (hex_prime D hD p)
  have hφ_mem : ∀ D (hD : D ∈ tupleFiber A m),
      φ D hD ∈ Fintype.piFinset (fun _ : m.primeFactors ↦ A) := by
    intro D hD
    rw [Fintype.mem_piFinset]
    intro p
    exact (Classical.choose_spec (hex_prime D hD p)).1
  have hφ_inj : ∀ D₁ (hD₁ : D₁ ∈ tupleFiber A m) D₂ (hD₂ : D₂ ∈ tupleFiber A m),
      φ D₁ hD₁ = φ D₂ hD₂ → D₁ = D₂ := by
    intro D₁ hD₁ D₂ hD₂ heq
    obtain ⟨hD₁_pi, hD₁_prod⟩ := Finset.mem_filter.mp hD₁
    obtain ⟨hD₂_pi, hD₂_prod⟩ := Finset.mem_filter.mp hD₂
    rw [Fintype.mem_piFinset] at hD₁_pi hD₂_pi
    funext a
    by_cases haA : a ∈ A
    · have hD₁_div : D₁ a ∣ m := by
        have := hD₁_pi a; simp only [haA, ↓reduceIte, Nat.mem_divisors] at this; exact this.1
      have hD₂_div : D₂ a ∣ m := by
        have := hD₂_pi a; simp only [haA, ↓reduceIte, Nat.mem_divisors] at this; exact this.1
      have hsq₁ : Squarefree (D₁ a) := hsq.squarefree_of_dvd hD₁_div
      have hsq₂ : Squarefree (D₂ a) := hsq.squarefree_of_dvd hD₂_div
      have hpf_eq : (D₁ a).primeFactors = (D₂ a).primeFactors := by
        ext q
        simp only [Nat.mem_primeFactors]
        have hDa_ne0 : ∀ {D : Fin 16 → ℕ}, D a ∣ m → D a ≠ 0 :=
          fun hd h0 ↦ hm0 (zero_dvd_iff.mp (h0 ▸ hd))
        constructor
        · rintro ⟨hqP, hqD₁, _⟩
          have hqm : q ∈ m.primeFactors :=
            Nat.mem_primeFactors.mpr ⟨hqP, dvd_trans hqD₁ hD₁_div, hm0⟩
          let p : m.primeFactors := ⟨q, hqm⟩
          obtain ⟨ha₁, hdiv₁⟩ := Classical.choose_spec (hex_prime D₁ hD₁ p)
          obtain ⟨_, hdiv₂⟩ := Classical.choose_spec (hex_prime D₂ hD₂ p)
          have hφ_eq_a : φ D₁ hD₁ p = a := by
            by_contra hne_a
            have hmul_dvd : D₁ (φ D₁ hD₁ p) * D₁ a ∣ ∏ c ∈ A, D₁ c := by
              rw [← Finset.prod_erase_mul A D₁ haA]
              refine mul_dvd_mul_right ?_ (D₁ a)
              exact Finset.dvd_prod_of_mem D₁ (Finset.mem_erase.mpr ⟨hne_a, ha₁⟩)
            rw [hD₁_prod] at hmul_dvd
            have hqq : q * q ∣ m := dvd_trans (mul_dvd_mul hdiv₁ hqD₁) hmul_dvd
            exact hqP.prime.not_isUnit (hsq q hqq)
          have hφ₂_eq_a : φ D₂ hD₂ p = a := (congrFun heq p).symm.trans hφ_eq_a
          change q ∣ D₂ (φ D₂ hD₂ p) at hdiv₂
          rw [hφ₂_eq_a] at hdiv₂
          exact ⟨hqP, hdiv₂, hDa_ne0 hD₂_div⟩
        · rintro ⟨hqP, hqD₂, _⟩
          have hqm : q ∈ m.primeFactors :=
            Nat.mem_primeFactors.mpr ⟨hqP, dvd_trans hqD₂ hD₂_div, hm0⟩
          let p : m.primeFactors := ⟨q, hqm⟩
          obtain ⟨_, hdiv₁⟩ := Classical.choose_spec (hex_prime D₁ hD₁ p)
          obtain ⟨ha₂, hdiv₂⟩ := Classical.choose_spec (hex_prime D₂ hD₂ p)
          have hφ₂_eq_a : φ D₂ hD₂ p = a := by
            by_contra hne_a
            have hmul_dvd : D₂ (φ D₂ hD₂ p) * D₂ a ∣ ∏ c ∈ A, D₂ c := by
              rw [← Finset.prod_erase_mul A D₂ haA]
              refine mul_dvd_mul_right ?_ (D₂ a)
              exact Finset.dvd_prod_of_mem D₂ (Finset.mem_erase.mpr ⟨hne_a, ha₂⟩)
            rw [hD₂_prod] at hmul_dvd
            have hqq : q * q ∣ m := dvd_trans (mul_dvd_mul hdiv₂ hqD₂) hmul_dvd
            exact hqP.prime.not_isUnit (hsq q hqq)
          have hφ₁_eq_a : φ D₁ hD₁ p = a := (congrFun heq p).trans hφ₂_eq_a
          change q ∣ D₁ (φ D₁ hD₁ p) at hdiv₁
          rw [hφ₁_eq_a] at hdiv₁
          exact ⟨hqP, hdiv₁, hDa_ne0 hD₁_div⟩
      rw [← Nat.prod_primeFactors_of_squarefree hsq₁,
        ← Nat.prod_primeFactors_of_squarefree hsq₂, hpf_eq]
    · have h₁ := hD₁_pi a
      have h₂ := hD₂_pi a
      simp only [haA, ↓reduceIte, Finset.mem_singleton] at h₁ h₂
      rw [h₁, h₂]
  have hcard_le :
      (tupleFiber A m).card ≤ (Fintype.piFinset fun _ : m.primeFactors ↦ A).card :=
    Finset.card_le_card_of_injOn (fun D ↦ if hD : D ∈ tupleFiber A m then φ D hD else fun _ ↦ 0)
      (fun D hD ↦ by
        have hDm : D ∈ tupleFiber A m := Finset.mem_coe.mp hD
        rw [Finset.mem_coe]
        simpa only [hDm, ↓reduceDIte] using hφ_mem D hDm)
      (fun D₁ hD₁ D₂ hD₂ heq ↦ by
        have hD₁m : D₁ ∈ tupleFiber A m := Finset.mem_coe.mp hD₁
        have hD₂m : D₂ ∈ tupleFiber A m := Finset.mem_coe.mp hD₂
        dsimp only at heq
        simp only [hD₁m, hD₂m, ↓reduceDIte] at heq
        exact hφ_inj D₁ hD₁m D₂ hD₂m heq)
  simpa [Fintype.card_piFinset, Finset.prod_const] using hcard_le

/-- Pairwise-coprime `16`-tuples `(D_0, …, D_{15})` of `AdmissibleAll` integers whose product lies
in `pi3SampleFinset h X`. -/
noncomputable def validTuples (h X : ℕ) : Finset (Fin 16 → ℕ) :=
  (Fintype.piFinset fun _ : Fin 16 ↦ allSampleFinset X).filter fun D ↦
    (∀ a b : Fin 16, a ≠ b → Nat.Coprime (D a) (D b)) ∧
    ∏ a : Fin 16, D a ≤ X ∧
    (∏ a : Fin 16, D a) % 24 = h

theorem mem_validTuples_iff {h X : ℕ} {D : Fin 16 → ℕ} :
    D ∈ validTuples h X ↔
      (∀ a : Fin 16, D a ∈ allSampleFinset X) ∧
      (∀ a b : Fin 16, a ≠ b → Nat.Coprime (D a) (D b)) ∧
      ∏ a : Fin 16, D a ≤ X ∧
      (∏ a : Fin 16, D a) % 24 = h := by
  simp [validTuples, Fintype.mem_piFinset]

/-- Exact `16`-tuple reformulation of `∑_{n ∈ S(X, h)} pi3LinkedRem n`. -/
theorem sum_pi3LinkedRem_eq_validTuples_sum (h X : ℕ) :
    (∑ n ∈ pi3SampleFinset h X, pi3LinkedRem n) =
      ∑ D ∈ (validTuples h X).filter (fun D ↦ isUnlinkedSet (activeSupp D) = false),
        (∏ a : Fin 16, ((4 : ℝ)⁻¹) ^ (D a).primeFactors.card) * pi3Term D := by
  let S_tup := (validTuples h X).filter (fun D ↦ isUnlinkedSet (activeSupp D) = false)
  have hmaps : ∀ D ∈ S_tup, (∏ a : Fin 16, D a) ∈ pi3SampleFinset h X := by
    intro D hD
    obtain ⟨hDv, _⟩ := Finset.mem_filter.mp hD
    obtain ⟨hDa, hcop, hleX, hmod⟩ := mem_validTuples_iff.mp hDv
    have hadm_a : ∀ a ∈ (Finset.univ : Finset (Fin 16)), AdmissibleAll (D a) :=
      fun a _ ↦ (Finset.mem_filter.mp (hDa a)).2
    obtain ⟨hadm_prod, _⟩ :=
      admissibleAll_prod_and_omega Finset.univ D hadm_a (fun a _ b _ hab ↦ hcop a b hab)
    exact mem_pi3SampleFinset_iff.mpr ⟨hadm_prod.pos, hleX, hadm_prod.1, hmod, hadm_prod.2⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  obtain ⟨hn1, hnX, hsq, hmod, hpr4⟩ := mem_pi3SampleFinset_iff.mp hn
  have hn0 : n ≠ 0 := by omega
  have hfiber :
      S_tup.filter (fun D ↦ ∏ a : Fin 16, D a = n) =
        (pi3Factorizations n).filter (fun D ↦ isUnlinkedSet (activeSupp D) = false) := by
    ext D
    simp only [S_tup, Finset.mem_filter, mem_validTuples_iff, pi3Factorizations,
      Fintype.mem_piFinset, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨⟨_, _, _, _⟩, hunl⟩, hprod⟩
      refine ⟨⟨fun a ↦ ⟨?_, hn0⟩, hprod⟩, hunl⟩
      rw [← hprod]
      exact Finset.dvd_prod_of_mem D (Finset.mem_univ a)
    · rintro ⟨⟨hdiv, hprod⟩, hunl⟩
      have hadm_n : AdmissibleAll n := ⟨hsq, hpr4⟩
      refine ⟨⟨⟨fun a ↦ ?_, fun a b hab ↦ ?_, hprod ▸ hnX, hprod ▸ hmod⟩, hunl⟩, hprod⟩
      · have hdvd : D a ∣ n := (hdiv a).1
        have hadm_Da : AdmissibleAll (D a) := hadm_n.of_dvd hdvd
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨hadm_Da.pos, (Nat.le_of_dvd hn1 hdvd).trans hnX⟩, hadm_Da⟩
      · have hmul_dvd : D a * D b ∣ n := by
          rw [← hprod, ← Finset.prod_erase_mul Finset.univ D (Finset.mem_univ b)]
          refine mul_dvd_mul_right ?_ (D b)
          exact Finset.dvd_prod_of_mem D
            (Finset.mem_erase.mpr ⟨hab, Finset.mem_univ a⟩)
        rw [Nat.coprime_iff_gcd_eq_one]
        by_contra hne1
        have hgg : Nat.gcd (D a) (D b) * Nat.gcd (D a) (D b) ∣ n :=
          dvd_trans (mul_dvd_mul (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)) hmul_dvd
        have hu : IsUnit (Nat.gcd (D a) (D b)) := hsq _ hgg
        rw [Nat.isUnit_iff] at hu
        exact hne1 hu
  unfold pi3LinkedRem
  rw [hfiber, Finset.mul_sum]
  refine Finset.sum_congr rfl fun D hD ↦ ?_
  have hprod : ∏ a : Fin 16, D a = n :=
    (Finset.mem_filter.mp (Finset.mem_filter.mp hD).1).2
  have hadm_n : AdmissibleAll n := ⟨hsq, hpr4⟩
  have hadm_a : ∀ a ∈ (Finset.univ : Finset (Fin 16)), AdmissibleAll (D a) :=
    fun a _ ↦ hadm_n.of_dvd (hprod ▸ Finset.dvd_prod_of_mem D (Finset.mem_univ a))
  have hcop_a : ∀ a ∈ (Finset.univ : Finset (Fin 16)),
      ∀ b ∈ (Finset.univ : Finset (Fin 16)), a ≠ b → Nat.Coprime (D a) (D b) := by
    intro a _ b _ hab
    have hmul_dvd : D a * D b ∣ n := by
      rw [← hprod, ← Finset.prod_erase_mul Finset.univ D (Finset.mem_univ b)]
      exact mul_dvd_mul_right
        (Finset.dvd_prod_of_mem D (Finset.mem_erase.mpr ⟨hab, Finset.mem_univ a⟩)) (D b)
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne1
    have hu : IsUnit (Nat.gcd (D a) (D b)) :=
      hsq _ (dvd_trans (mul_dvd_mul (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)) hmul_dvd)
    rw [Nat.isUnit_iff] at hu
    exact hne1 hu
  obtain ⟨_, homega⟩ := admissibleAll_prod_and_omega Finset.univ D hadm_a hcop_a
  rw [← hprod, homega, ← Finset.prod_pow_eq_pow_sum]

/-! ## Section 2: Power-of-`2` Logarithmic Cutoffs and Case C (`O(X (log X)^{-5/8} (log log X)^4)`) -/

theorem two_lt_log_of_ge_sixteen {X : ℕ} (hX : 16 ≤ X) : (2 : ℝ) < Real.log (X : ℝ) := by
  have hX_pos : (0 : ℝ) < (X : ℝ) := by positivity
  rw [Real.lt_log_iff_exp_lt hX_pos]
  have he1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have he2 : Real.exp 2 < 9 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith [Real.exp_pos 1]
  have h16 : (16 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
  linarith

theorem half_lt_log_log_of_ge_sixteen {X : ℕ} (hX : 16 ≤ X) :
    (1 / 2 : ℝ) < Real.log (Real.log (X : ℝ)) := by
  have hlogX := two_lt_log_of_ge_sixteen hX
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by
    have h1 : (1 : ℝ) < Real.log ((2 : ℝ) ^ 2) := by
      rw [Real.lt_log_iff_exp_lt (by norm_num)]
      linarith [Real.exp_one_lt_d9]
    rw [Real.log_pow, Nat.cast_ofNat] at h1
    linarith
  exact lt_trans hlog2 (Real.log_lt_log (by norm_num) hlogX)

private theorem pow_two_log_floor_bounds {y : ℝ} (hy : 1 ≤ y) :
    y < ((2 ^ (Nat.log 2 ⌊y⌋₊ + 1) : ℕ) : ℝ) ∧
    ((2 ^ (Nat.log 2 ⌊y⌋₊ + 1) : ℕ) : ℝ) ≤ 2 * y := by
  have hf1 : 1 ≤ ⌊y⌋₊ := Nat.le_floor (by exact_mod_cast hy)
  have hlt : ⌊y⌋₊ < 2 ^ (Nat.log 2 ⌊y⌋₊ + 1) :=
    Nat.lt_pow_succ_log_self (by decide : 1 < 2) ⌊y⌋₊
  have hle : 2 ^ Nat.log 2 ⌊y⌋₊ ≤ ⌊y⌋₊ :=
    Nat.pow_log_le_self 2 (by omega)
  constructor
  · calc y < (⌊y⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one y
      _ = ((⌊y⌋₊ + 1 : ℕ) : ℝ) := by push_cast; ring
      _ ≤ ((2 ^ (Nat.log 2 ⌊y⌋₊ + 1) : ℕ) : ℝ) := by exact_mod_cast hlt
  · have hmul : 2 ^ (Nat.log 2 ⌊y⌋₊ + 1) ≤ 2 * ⌊y⌋₊ := by
      rw [pow_succ]; omega
    calc ((2 ^ (Nat.log 2 ⌊y⌋₊ + 1) : ℕ) : ℝ)
        ≤ ((2 * ⌊y⌋₊ : ℕ) : ℝ) := by exact_mod_cast hmul
      _ = 2 * (⌊y⌋₊ : ℝ) := by push_cast; ring
      _ ≤ 2 * y := mul_le_mul_of_nonneg_left (Nat.floor_le (by linarith)) (by norm_num)

/-- Intermediate dyadic exponent cutoff `2^{K₁(X)} ≈ (log X)^{640}`. -/
noncomputable def cutK₁ (X : ℕ) : ℕ :=
  Nat.log 2 ⌊(Real.log (X : ℝ)) ^ (640 : ℕ)⌋₊ + 1

/-- Large linked dyadic exponent cutoff `2^{K₂(X)} = 2^{10 K₁(X)} ≈ (log X)^{6400}`. -/
noncomputable def cutK₂ (X : ℕ) : ℕ :=
  10 * cutK₁ X

/-- Sub-interval dissection dyadic exponent `M(X) = 2^{K_M(X)} ≈ (log X)^{26}`. -/
noncomputable def cutKM (X : ℕ) : ℕ :=
  Nat.log 2 ⌊(Real.log (X : ℝ)) ^ (26 : ℕ)⌋₊ + 1

theorem cut_bounds_of_ge_sixteen {X : ℕ} (hX : 16 ≤ X) :
    (Real.log (X : ℝ)) ^ (640 : ℕ) < (2 : ℝ) ^ cutK₁ X ∧
    (2 : ℝ) ^ cutK₁ X ≤ 2 * (Real.log (X : ℝ)) ^ (640 : ℕ) ∧
    (Real.log (X : ℝ)) ^ (6400 : ℕ) ≤ (2 : ℝ) ^ cutK₂ X ∧
    (2 : ℝ) ^ cutK₂ X ≤ 1024 * (Real.log (X : ℝ)) ^ (6400 : ℕ) ∧
    (Real.log (X : ℝ)) ^ (26 : ℕ) < (2 : ℝ) ^ cutKM X ∧
    (2 : ℝ) ^ cutKM X ≤ 2 * (Real.log (X : ℝ)) ^ (26 : ℕ) ∧
    1 ≤ cutKM X ∧ cutKM X ≤ cutK₁ X ∧ cutK₁ X ≤ cutK₂ X := by
  have hlog2 := two_lt_log_of_ge_sixteen hX
  have hlog1 : (1 : ℝ) ≤ Real.log (X : ℝ) := by linarith
  have hy640 : (1 : ℝ) ≤ (Real.log (X : ℝ)) ^ (640 : ℕ) := one_le_pow₀ hlog1
  have hy26 : (1 : ℝ) ≤ (Real.log (X : ℝ)) ^ (26 : ℕ) := one_le_pow₀ hlog1
  obtain ⟨hk1_gt, hk1_le⟩ := pow_two_log_floor_bounds hy640
  obtain ⟨hkm_gt, hkm_le⟩ := pow_two_log_floor_bounds hy26
  rw [Nat.cast_pow, Nat.cast_ofNat] at hk1_gt hk1_le hkm_gt hkm_le
  change (Real.log (X : ℝ)) ^ (640 : ℕ) < (2 : ℝ) ^ cutK₁ X at hk1_gt
  change (2 : ℝ) ^ cutK₁ X ≤ 2 * (Real.log (X : ℝ)) ^ (640 : ℕ) at hk1_le
  change (Real.log (X : ℝ)) ^ (26 : ℕ) < (2 : ℝ) ^ cutKM X at hkm_gt
  change (2 : ℝ) ^ cutKM X ≤ 2 * (Real.log (X : ℝ)) ^ (26 : ℕ) at hkm_le
  have hk2_eq : (2 : ℝ) ^ cutK₂ X = ((2 : ℝ) ^ cutK₁ X) ^ (10 : ℕ) := by
    unfold cutK₂; rw [mul_comm, pow_mul]
  have hk2_ge : (Real.log (X : ℝ)) ^ (6400 : ℕ) ≤ (2 : ℝ) ^ cutK₂ X := by
    rw [hk2_eq, show (6400 : ℕ) = 640 * 10 by norm_num, pow_mul]
    exact pow_le_pow_left₀ (by positivity) hk1_gt.le 10
  have hk2_le : (2 : ℝ) ^ cutK₂ X ≤ 1024 * (Real.log (X : ℝ)) ^ (6400 : ℕ) := by
    rw [hk2_eq]
    calc ((2 : ℝ) ^ cutK₁ X) ^ (10 : ℕ)
        ≤ (2 * (Real.log (X : ℝ)) ^ (640 : ℕ)) ^ (10 : ℕ) :=
          pow_le_pow_left₀ (by positivity) hk1_le 10
      _ = 1024 * (Real.log (X : ℝ)) ^ (6400 : ℕ) := by
          rw [mul_pow, ← pow_mul]; norm_num
  have hkm_le_k1 : cutKM X ≤ cutK₁ X := by
    unfold cutKM cutK₁
    refine Nat.add_le_add_right (Nat.log_mono_right (Nat.floor_mono ?_)) 1
    exact pow_le_pow_right₀ hlog1 (by decide)
  have hk1_pos : 1 ≤ cutK₁ X := by unfold cutK₁; omega
  exact ⟨hk1_gt, hk1_le, hk2_ge, hk2_le, hkm_gt, hkm_le,
    by unfold cutKM; omega, hkm_le_k1, by unfold cutK₂; omega⟩

/-- Elements of `S ⊆ Fin 16` unlinked to every element of `S`. -/
def centerSet (S : Finset (Fin 16)) : Finset (Fin 16) :=
  S.filter fun a ↦ ∀ c ∈ S, linkBit a c = 0

/-- Elements of `S ⊆ Fin 16` linked to at least one element of `S`. -/
def linkedSet (S : Finset (Fin 16)) : Finset (Fin 16) :=
  S.filter fun a ↦ ∃ c ∈ S, linkBit a c = 1

private theorem zmod2_ne_zero_iff (z : ZMod 2) : z ≠ 0 ↔ z = 1 := by
  rw [← ZMod.natCast_zmod_val z]
  have hv : z.val < 2 := ZMod.val_lt z
  interval_cases z.val
  · constructor
    · intro h; exact absurd rfl h
    · intro h; exact absurd (congrArg ZMod.val h) (by decide)
  · constructor
    · intro _; rfl
    · intro _ h; exact absurd (congrArg ZMod.val h) (by decide)

theorem mem_linkedSet_of_mem_notMem_centerSet {S : Finset (Fin 16)} {a : Fin 16}
    (haS : a ∈ S) (haC : a ∉ centerSet S) : a ∈ linkedSet S := by
  rw [centerSet, Finset.mem_filter] at haC
  rw [linkedSet, Finset.mem_filter]
  refine ⟨haS, ?_⟩
  by_contra hnone
  push Not at hnone
  exact haC ⟨haS, fun c hcS ↦ by
    by_contra hne0
    exact hnone c hcS ((zmod2_ne_zero_iff (linkBit a c)).mp hne0)⟩

/-- Eventually `((2 ^ cutK₂ X) ^ 16 : ℝ) ≤ (X : ℝ) ^ (1 / 2)` as `X → ∞`. -/
private theorem eventually_pow_cutK₂_sixteen_le_sqrt :
    ∀ᶠ X : ℕ in Filter.atTop, (((2 ^ cutK₂ X) ^ 16 : ℕ) : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 2) := by
  have ht : Filter.Tendsto (fun X : ℕ ↦ (X : ℝ) ^ ((1 : ℝ) / 4)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  let B : ℝ := (1024 : ℝ) ^ (16 : ℝ) * (409600 : ℝ) ^ (102400 : ℝ)
  filter_upwards [Filter.eventually_ge_atTop 16, ht.eventually_ge_atTop B] with X hX16 hXB
  have hX_pos : (0 : ℝ) < (X : ℝ) := by positivity
  obtain ⟨_, _, _, hk2_le, _, _, _, _, _⟩ := cut_bounds_of_ge_sixteen hX16
  have hlog_pos : 0 < Real.log (X : ℝ) := lt_trans (by norm_num) (two_lt_log_of_ge_sixteen hX16)
  have hlog_le : Real.log (X : ℝ) ≤ 409600 * (X : ℝ) ^ ((1 : ℝ) / 409600) := by
    have h := Real.log_le_rpow_div hX_pos.le (by norm_num : (0 : ℝ) < 1 / 409600)
    linarith
  have hpow_log : ((Real.log (X : ℝ)) ^ (6400 : ℝ)) ^ (16 : ℝ) ≤
      (409600 : ℝ) ^ (102400 : ℝ) * (X : ℝ) ^ ((1 : ℝ) / 4) := by
    rw [← Real.rpow_mul hlog_pos.le, show (6400 : ℝ) * 16 = 102400 by norm_num]
    calc (Real.log (X : ℝ)) ^ (102400 : ℝ)
        ≤ (409600 * (X : ℝ) ^ ((1 : ℝ) / 409600)) ^ (102400 : ℝ) :=
          Real.rpow_le_rpow hlog_pos.le hlog_le (by norm_num)
      _ = (409600 : ℝ) ^ (102400 : ℝ) *
            (((X : ℝ) ^ ((1 : ℝ) / 409600)) ^ (102400 : ℝ)) :=
          Real.mul_rpow (by norm_num) (by positivity)
      _ = (409600 : ℝ) ^ (102400 : ℝ) * (X : ℝ) ^ ((1 : ℝ) / 4) := by
          rw [← Real.rpow_mul hX_pos.le]; norm_num
  have hk2_rpow : (2 : ℝ) ^ cutK₂ X ≤ 1024 * (Real.log (X : ℝ)) ^ (6400 : ℝ) := by
    simpa [Real.rpow_natCast] using hk2_le
  calc (((2 ^ cutK₂ X) ^ 16 : ℕ) : ℝ)
      = ((2 : ℝ) ^ cutK₂ X) ^ (16 : ℝ) := by
        push_cast; rw [← Real.rpow_natCast ((2 : ℝ) ^ cutK₂ X) 16]; norm_num
    _ ≤ (1024 * (Real.log (X : ℝ)) ^ (6400 : ℝ)) ^ (16 : ℝ) :=
        Real.rpow_le_rpow (by positivity) hk2_rpow (by norm_num)
    _ = (1024 : ℝ) ^ (16 : ℝ) * (((Real.log (X : ℝ)) ^ (6400 : ℝ)) ^ (16 : ℝ)) :=
        Real.mul_rpow (by norm_num) (by positivity)
    _ ≤ (1024 : ℝ) ^ (16 : ℝ) * ((409600 : ℝ) ^ (102400 : ℝ) * (X : ℝ) ^ ((1 : ℝ) / 4)) :=
        mul_le_mul_of_nonneg_left hpow_log (by positivity)
    _ = B * (X : ℝ) ^ ((1 : ℝ) / 4) := by dsimp [B]; ring
    _ ≤ (X : ℝ) ^ ((1 : ℝ) / 4) * (X : ℝ) ^ ((1 : ℝ) / 4) :=
        mul_le_mul_of_nonneg_right hXB (by positivity)
    _ = (X : ℝ) ^ ((1 : ℝ) / 2) := by rw [← Real.rpow_add hX_pos]; norm_num

/-- **Case C Bound** (all active linked buckets `< 2^{K₂(X)}`):
sums to `O(X (log X)^{-5/8} (log log X)^4)` uniformly in `h`. -/
theorem abs_sum_caseC_eventually_le :
    ∃ C_C : ℝ, 0 < C_C ∧ ∃ X_C : ℕ, 16 ≤ X_C ∧
      ∀ (h X : ℕ), X_C ≤ X →
        |∑ D ∈ (validTuples h X).filter
            (fun D ↦ isUnlinkedSet (activeSupp D) = false ∧
              ∀ b ∈ linkedSet (activeSupp D), D b < 2 ^ cutK₂ X),
          (∏ a : Fin 16, ((4 : ℝ)⁻¹) ^ (D a).primeFactors.card) * pi3Term D| ≤
        C_C * (X : ℝ) * (Real.log (X : ℝ)) ^ (-(5 : ℝ) / 8) *
          (Real.log (Real.log (X : ℝ))) ^ 4 := by
  obtain ⟨C₃, hC₃_pos, hC₃⟩ := sum_three_quarters_pow_omega_allSample_le
  obtain ⟨X₀, hX₀⟩ := Filter.eventually_atTop.mp eventually_pow_cutK₂_sixteen_le_sqrt
  let X_C : ℕ := max 16 X₀
  let C_C : ℝ := (65536 : ℝ) * C₃ * (2 : ℝ) ^ ((5 : ℝ) / 8) * ((102722 : ℝ) ^ 4)
  refine ⟨C_C, by dsimp [C_C]; positivity, X_C, le_max_left 16 X₀, fun h X hX ↦ ?_⟩
  have hX16 : 16 ≤ X := (le_max_left 16 X₀).trans hX
  have hX_sqrt : (((2 ^ cutK₂ X) ^ 16 : ℕ) : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 2) :=
    hX₀ X ((le_max_right 16 X₀).trans hX)
  have hX_pos : (0 : ℝ) < (X : ℝ) := by positivity
  have hlogX_gt2 := two_lt_log_of_ge_sixteen hX16
  have hlogX_pos : 0 < Real.log (X : ℝ) := by linarith
  have hllX_gt := half_lt_log_log_of_ge_sixteen hX16
  obtain ⟨_, _, _, hk2_le, _, _, _, _, hk1_le_k2⟩ := cut_bounds_of_ge_sixteen hX16
  have hk2_pos : 1 ≤ cutK₂ X := le_trans (by unfold cutK₁; omega) hk1_le_k2
  let caseC := (validTuples h X).filter
    (fun D ↦ isUnlinkedSet (activeSupp D) = false ∧
      ∀ b ∈ linkedSet (activeSupp D), D b < 2 ^ cutK₂ X)
  let linkedSubs : Finset (Finset (Fin 16)) :=
    (Finset.univ : Finset (Finset (Fin 16))).filter (fun S ↦ isUnlinkedSet S = false)
  let M_C : ℕ := min X ((2 ^ cutK₂ X) ^ 16)
  have hMC_pos : 1 ≤ M_C := le_min (by omega) (Nat.one_le_pow _ _ (Nat.one_le_pow _ _ (by decide)))
  -- Bound for each fixed linked active support S ∈ linkedSubs
  have hper_S : ∀ S ∈ linkedSubs,
      (∑ D ∈ caseC.filter (fun D ↦ activeSupp D = S),
        ∏ a : Fin 16, ((4 : ℝ)⁻¹) ^ (D a).primeFactors.card) ≤
      C₃ * (2 : ℝ) ^ ((5 : ℝ) / 8) * ((102722 : ℝ) ^ 4) *
        (X : ℝ) * (Real.log (X : ℝ)) ^ (-(5 : ℝ) / 8) *
        (Real.log (Real.log (X : ℝ))) ^ 4 := by
    intro S hS
    have hS_not : isUnlinkedSet S = false := (Finset.mem_filter.mp hS).2
    let U_c := centerSet S
    let U_l := (Finset.univ : Finset (Fin 16)) \ U_c
    have hUc_card : U_c.card ≤ 3 :=
      card_center_le_three_of_not_unlinked (Finset.filter_subset _ S) hS_not
        (fun a ha b hb ↦ (Finset.mem_filter.mp ha).2 b hb)
    have hUl_card : U_l.card ≤ 16 :=
      (Finset.card_le_univ U_l).trans (by simp)
    have hdisj_cl : Disjoint U_c U_l := Finset.disjoint_sdiff
    have hunion_cl : U_c ∪ U_l = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ _)
    let F_S := caseC.filter (fun D ↦ activeSupp D = S)
    let M_sq := (Finset.Icc 1 M_C).filter Squarefree
    let Pairs := M_sq.sigma (fun m ↦ allSampleFinset (X / m))
    let pairOf : (Fin 16 → ℕ) → Σ _m : ℕ, ℕ :=
      fun D ↦ ⟨∏ b ∈ U_l, D b, ∏ a ∈ U_c, D a⟩
    have hmaps_pair : ∀ D ∈ F_S, pairOf D ∈ Pairs := by
      intro D hD
      obtain ⟨hDc, hsupp_eq⟩ := Finset.mem_filter.mp hD
      obtain ⟨hDv, _, hlt_k2⟩ := Finset.mem_filter.mp hDc
      obtain ⟨hDa, hcop, hleX, _⟩ := mem_validTuples_iff.mp hDv
      have hadm_a : ∀ a : Fin 16, AdmissibleAll (D a) :=
        fun a ↦ (Finset.mem_filter.mp (hDa a)).2
      obtain ⟨hadm_m, _⟩ := admissibleAll_prod_and_omega U_l D
        (fun b _ ↦ hadm_a b) (fun a _ b _ hab ↦ hcop a b hab)
      obtain ⟨hadm_n, _⟩ := admissibleAll_prod_and_omega U_c D
        (fun a _ ↦ hadm_a a) (fun a _ b _ hab ↦ hcop a b hab)
      have hmn_prod : (∏ b ∈ U_l, D b) * (∏ a ∈ U_c, D a) = ∏ a : Fin 16, D a := by
        rw [mul_comm, ← Finset.prod_union hdisj_cl, hunion_cl]
      have hm_le_X : ∏ b ∈ U_l, D b ≤ X := by
        calc ∏ b ∈ U_l, D b
            ≤ (∏ b ∈ U_l, D b) * (∏ a ∈ U_c, D a) :=
              Nat.le_mul_of_pos_right _ hadm_n.pos
          _ = ∏ a : Fin 16, D a := hmn_prod
          _ ≤ X := hleX
      have hm_le_pow : ∏ b ∈ U_l, D b ≤ (2 ^ cutK₂ X) ^ 16 := by
        calc ∏ b ∈ U_l, D b
            ≤ ∏ _b ∈ U_l, (2 ^ cutK₂ X) := by
              refine Finset.prod_le_prod fun b hb ↦ ?_
              have hb_not_c : b ∉ U_c := (Finset.mem_sdiff.mp hb).2
              by_cases hbS : b ∈ S
              · have hb_link : b ∈ linkedSet S :=
                  mem_linkedSet_of_mem_notMem_centerSet hbS hb_not_c
                rw [← hsupp_eq] at hb_link
                exact (hlt_k2 b hb_link).le
              · rw [← hsupp_eq, activeSupp, Finset.mem_filter, not_and] at hbS
                have hDb1 : D b = 1 := by
                  by_contra hne1; exact hbS (Finset.mem_univ b) hne1
                rw [hDb1]
                exact Nat.one_le_pow _ _ (by decide)
          _ = (2 ^ cutK₂ X) ^ U_l.card := Finset.prod_const _
          _ ≤ (2 ^ cutK₂ X) ^ 16 :=
              Nat.pow_le_pow_right (Nat.one_le_pow _ _ (by decide)) hUl_card
      have hn_le_div : ∏ a ∈ U_c, D a ≤ X / (∏ b ∈ U_l, D b) :=
        (Nat.le_div_iff_mul_le hadm_m.pos).mpr (by rw [mul_comm, hmn_prod]; exact hleX)
      rw [Finset.mem_sigma]
      exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hadm_m.pos, le_min hm_le_X hm_le_pow⟩,
        hadm_m.1⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hadm_n.pos, hn_le_div⟩, hadm_n⟩⟩
    -- Fiber bound for fixed (m, n') ∈ Pairs
    have hfiber_le : ∀ p ∈ Pairs,
        (∑ D ∈ F_S.filter (fun D ↦ pairOf D = p),
          ∏ a : Fin 16, ((4 : ℝ)⁻¹) ^ (D a).primeFactors.card) ≤
        ((4 : ℝ) ^ p.1.primeFactors.card) *
          (((3 : ℝ) / 4) ^ p.2.primeFactors.card) := by
      intro p hp
      obtain ⟨hm_mem, hn_mem⟩ := Finset.mem_sigma.mp hp
      obtain ⟨hm_Icc, hm_sq⟩ := Finset.mem_filter.mp hm_mem
      obtain ⟨hn_Icc, hn_adm⟩ := Finset.mem_filter.mp hn_mem
      have hm0 : p.1 ≠ 0 := by have := (Finset.mem_Icc.mp hm_Icc).1; omega
      have hn0 : p.2 ≠ 0 := by have := (Finset.mem_Icc.mp hn_Icc).1; omega
      -- Every D in the fiber has weight (4⁻¹)^{ω(p.1)} * (4⁻¹)^{ω(p.2)}
      have hweight_eq : ∀ D ∈ F_S.filter (fun D ↦ pairOf D = p),
          (∏ a : Fin 16, ((4 : ℝ)⁻¹) ^ (D a).primeFactors.card) =
            ((4 : ℝ)⁻¹) ^ p.1.primeFactors.card * ((4 : ℝ)⁻¹) ^ p.2.primeFactors.card := by
        intro D hD
        obtain ⟨hDFS, hpair⟩ := Finset.mem_filter.mp hD
        obtain ⟨hDa, hcop, _, _⟩ := mem_validTuples_iff.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hDFS).1).1
        have hadm_a : ∀ a : Fin 16, AdmissibleAll (D a) :=
          fun a ↦ (Finset.mem_filter.mp (hDa a)).2
        obtain ⟨_, hom_l⟩ := admissibleAll_prod_and_omega U_l D
          (fun b _ ↦ hadm_a b) (fun a _ b _ hab ↦ hcop a b hab)
        obtain ⟨_, hom_c⟩ := admissibleAll_prod_and_omega U_c D
          (fun a _ ↦ hadm_a a) (fun a _ b _ hab ↦ hcop a b hab)
        have hp1 : ∏ b ∈ U_l, D b = p.1 := congrArg Sigma.fst hpair
        have hp2 : ∏ a ∈ U_c, D a = p.2 := by
          have h2 : (pairOf D).2 = p.2 := by rw [hpair]
          exact h2
        rw [← hunion_cl, Finset.prod_union hdisj_cl, mul_comm,
          Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum, ← hom_l, ← hom_c, hp1, hp2]
      -- Inject fiber into tupleFiber U_l p.1 ×ˢ tupleFiber U_c p.2
      let splitMap : (Fin 16 → ℕ) → (Fin 16 → ℕ) × (Fin 16 → ℕ) :=
        fun D ↦ (fun a ↦ if a ∈ U_l then D a else 1, fun a ↦ if a ∈ U_c then D a else 1)
      have hcard_fib :
          (F_S.filter (fun D ↦ pairOf D = p)).card ≤
            16 ^ p.1.primeFactors.card * 3 ^ p.2.primeFactors.card := by
        have hinj_le :
            (F_S.filter (fun D ↦ pairOf D = p)).card ≤
              (tupleFiber U_l p.1 ×ˢ tupleFiber U_c p.2).card := by
          refine Finset.card_le_card_of_injOn splitMap (fun D hD ↦ ?_) (fun D₁ _ D₂ _ heq ↦ ?_)
          · obtain ⟨_, hpair⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hD)
            have hp1 : ∏ b ∈ U_l, D b = p.1 := congrArg Sigma.fst hpair
            have hp2 : ∏ a ∈ U_c, D a = p.2 := by
              have h2 : (pairOf D).2 = p.2 := by rw [hpair]
              exact h2
            rw [Finset.mem_coe, Finset.mem_product]
            constructor
            · rw [tupleFiber, Finset.mem_filter, Fintype.mem_piFinset]
              have hprod1 : (∏ b ∈ U_l, if b ∈ U_l then D b else 1) = p.1 := by
                rw [← hp1]; exact Finset.prod_congr rfl fun b hb ↦ by simp [hb]
              refine ⟨fun a ↦ ?_, hprod1⟩
              dsimp only [splitMap]
              by_cases ha : a ∈ U_l
              · simp only [ha, ↓reduceIte, Nat.mem_divisors]
                exact ⟨hp1 ▸ Finset.dvd_prod_of_mem D ha, hm0⟩
              · simp [ha]
            · rw [tupleFiber, Finset.mem_filter, Fintype.mem_piFinset]
              have hprod2 : (∏ a ∈ U_c, if a ∈ U_c then D a else 1) = p.2 := by
                rw [← hp2]; exact Finset.prod_congr rfl fun a ha ↦ by simp [ha]
              refine ⟨fun a ↦ ?_, hprod2⟩
              dsimp only [splitMap]
              by_cases ha : a ∈ U_c
              · simp only [ha, ↓reduceIte, Nat.mem_divisors]
                exact ⟨hp2 ▸ Finset.dvd_prod_of_mem D ha, hn0⟩
              · simp [ha]
          · funext a
            by_cases ha : a ∈ U_c
            · have h2 := congrFun (congrArg Prod.snd heq) a
              simpa [splitMap, ha] using h2
            · have ha_l : a ∈ U_l := Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, ha⟩
              have h1 := congrFun (congrArg Prod.fst heq) a
              simpa [splitMap, ha_l] using h1
        calc (F_S.filter (fun D ↦ pairOf D = p)).card
            ≤ (tupleFiber U_l p.1 ×ˢ tupleFiber U_c p.2).card := hinj_le
          _ = (tupleFiber U_l p.1).card * (tupleFiber U_c p.2).card := Finset.card_product _ _
          _ ≤ (U_l.card ^ p.1.primeFactors.card) * (U_c.card ^ p.2.primeFactors.card) :=
              Nat.mul_le_mul (card_tupleFiber_le_pow_omega U_l hm_sq hm0)
                (card_tupleFiber_le_pow_omega U_c hn_adm.1 hn0)
          _ ≤ 16 ^ p.1.primeFactors.card * 3 ^ p.2.primeFactors.card :=
              Nat.mul_le_mul (Nat.pow_le_pow_left hUl_card _) (Nat.pow_le_pow_left hUc_card _)
      rw [Finset.sum_congr rfl hweight_eq, Finset.sum_const, nsmul_eq_mul]
      calc (((F_S.filter fun D ↦ pairOf D = p).card : ℝ) *
              (((4 : ℝ)⁻¹) ^ p.1.primeFactors.card * ((4 : ℝ)⁻¹) ^ p.2.primeFactors.card))
          ≤ ((16 : ℝ) ^ p.1.primeFactors.card * (3 : ℝ) ^ p.2.primeFactors.card) *
              (((4 : ℝ)⁻¹) ^ p.1.primeFactors.card * ((4 : ℝ)⁻¹) ^ p.2.primeFactors.card) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            exact_mod_cast hcard_fib
        _ = ((16 * (4 : ℝ)⁻¹) ^ p.1.primeFactors.card) *
              ((3 * (4 : ℝ)⁻¹) ^ p.2.primeFactors.card) := by
            rw [mul_pow, mul_pow]; ring
        _ = ((4 : ℝ) ^ p.1.primeFactors.card) *
              (((3 : ℝ) / 4) ^ p.2.primeFactors.card) := by norm_num
    -- Sum over Pairs = M_sq.sigma (fun m ↦ allSampleFinset (X / m))
    have hsum_pairs :
        (∑ D ∈ F_S, ∏ a : Fin 16, ((4 : ℝ)⁻¹) ^ (D a).primeFactors.card) ≤
          ∑ m ∈ M_sq, ((4 : ℝ) ^ m.primeFactors.card) *
            (∑ n' ∈ allSampleFinset (X / m), ((3 : ℝ) / 4) ^ n'.primeFactors.card) := by
      rw [← Finset.sum_fiberwise_of_maps_to hmaps_pair]
      calc (∑ p ∈ Pairs, ∑ D ∈ F_S.filter (fun D ↦ pairOf D = p),
              ∏ a : Fin 16, ((4 : ℝ)⁻¹) ^ (D a).primeFactors.card)
          ≤ ∑ p ∈ Pairs, ((4 : ℝ) ^ p.1.primeFactors.card) *
              (((3 : ℝ) / 4) ^ p.2.primeFactors.card) :=
            Finset.sum_le_sum hfiber_le
        _ = ∑ m ∈ M_sq, ((4 : ℝ) ^ m.primeFactors.card) *
              (∑ n' ∈ allSampleFinset (X / m), ((3 : ℝ) / 4) ^ n'.primeFactors.card) := by
            rw [Finset.sum_sigma]
            refine Finset.sum_congr rfl fun m _ ↦ ?_
            simp only [← Finset.mul_sum]
    -- Bound inner sum over n' ∈ allSampleFinset (X / m) for each m ∈ M_sq
    have hinner_m : ∀ m ∈ M_sq,
        (∑ n' ∈ allSampleFinset (X / m), ((3 : ℝ) / 4) ^ n'.primeFactors.card) ≤
          C₃ * (2 : ℝ) ^ ((5 : ℝ) / 8) *
            ((X : ℝ) / (m : ℝ)) * (Real.log (X : ℝ)) ^ (-(5 : ℝ) / 8) := by
      intro m hm
      obtain ⟨hm_Icc, _⟩ := Finset.mem_filter.mp hm
      obtain ⟨hm1, hm_le_MC⟩ := Finset.mem_Icc.mp hm_Icc
      have hm_le_X : m ≤ X := hm_le_MC.trans (min_le_left _ _)
      have hm_le_pow : m ≤ (2 ^ cutK₂ X) ^ 16 := hm_le_MC.trans (min_le_right _ _)
      have hdiv_pos : 1 ≤ X / m := Nat.div_pos hm_le_X hm1
      have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
      have hm_sqrt : (m : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 2) :=
        (by exact_mod_cast hm_le_pow : (m : ℝ) ≤ (((2 ^ cutK₂ X) ^ 16 : ℕ) : ℝ)).trans hX_sqrt
      have hXm_ge : (X : ℝ) ^ ((1 : ℝ) / 2) ≤ (X : ℝ) / (m : ℝ) := by
        rw [le_div_iff₀ hm_pos]
        calc (X : ℝ) ^ ((1 : ℝ) / 2) * (m : ℝ)
            ≤ (X : ℝ) ^ ((1 : ℝ) / 2) * (X : ℝ) ^ ((1 : ℝ) / 2) :=
              mul_le_mul_of_nonneg_left hm_sqrt (by positivity)
          _ = (X : ℝ) := by rw [← Real.rpow_add hX_pos]; norm_num
      have hexp_mul : (X : ℝ) ^ ((1 : ℝ) / 2) ≤ Real.exp 1 * ((X / m : ℕ) : ℝ) := by
        have hlt : (X : ℝ) < (((X / m : ℕ) : ℝ) + 1) * (m : ℝ) := by
          have : X < (X / m + 1) * m := by rw [mul_comm]; exact Nat.lt_mul_div_succ X hm1
          exact_mod_cast this
        have hdiv_add1 : (X : ℝ) / (m : ℝ) ≤ ((X / m : ℕ) : ℝ) + 1 :=
          (div_le_iff₀ hm_pos).mpr hlt.le
        have h1_le_q : (1 : ℝ) ≤ ((X / m : ℕ) : ℝ) := by exact_mod_cast hdiv_pos
        have he_ge2 : (2 : ℝ) ≤ Real.exp 1 := by
          have h1 := Real.add_one_le_exp (1 : ℝ); norm_num at h1; exact h1
        calc (X : ℝ) ^ ((1 : ℝ) / 2)
            ≤ (X : ℝ) / (m : ℝ) := hXm_ge
          _ ≤ ((X / m : ℕ) : ℝ) + 1 := hdiv_add1
          _ ≤ 2 * ((X / m : ℕ) : ℝ) := by linarith [h1_le_q]
          _ ≤ Real.exp 1 * ((X / m : ℕ) : ℝ) :=
              mul_le_mul_of_nonneg_right he_ge2 (Nat.cast_nonneg _)
      have hlog_lb : (1 / 2 : ℝ) * Real.log (X : ℝ) ≤ 1 + Real.log ((X / m : ℕ) : ℝ) := by
        have h1 : Real.log ((X : ℝ) ^ ((1 : ℝ) / 2)) ≤
            Real.log (Real.exp 1 * ((X / m : ℕ) : ℝ)) :=
          Real.log_le_log (by positivity) hexp_mul
        rw [Real.log_rpow hX_pos,
          Real.log_mul (Real.exp_pos 1).ne' (by positivity), Real.log_exp] at h1
        exact h1
      have hrpow_le :
          (1 + Real.log ((X / m : ℕ) : ℝ)) ^ (-(5 : ℝ) / 8) ≤
            (2 : ℝ) ^ ((5 : ℝ) / 8) * (Real.log (X : ℝ)) ^ (-(5 : ℝ) / 8) := by
        have h1log_pos : 0 ≤ 1 + Real.log ((X / m : ℕ) : ℝ) :=
          le_trans (by positivity) hlog_lb
        rw [show -(5 : ℝ) / 8 = -((5 : ℝ) / 8) by ring,
          Real.rpow_neg h1log_pos, Real.rpow_neg hlogX_pos.le]
        have hinv := inv_anti₀ (Real.rpow_pos_of_pos (by positivity) ((5 : ℝ) / 8))
          (Real.rpow_le_rpow (by positivity) hlog_lb (by norm_num))
        refine hinv.trans_eq ?_
        rw [Real.mul_rpow (by norm_num) hlogX_pos.le, mul_inv,
          show ((1 / 2 : ℝ) ^ ((5 : ℝ) / 8))⁻¹ = (2 : ℝ) ^ ((5 : ℝ) / 8) by
            rw [one_div, Real.inv_rpow (by norm_num), inv_inv]]
      have hq_le : ((X / m : ℕ) : ℝ) ≤ (X : ℝ) / (m : ℝ) := by
        rw [le_div_iff₀ hm_pos]
        exact_mod_cast Nat.div_mul_le_self X m
      calc (∑ n' ∈ allSampleFinset (X / m), ((3 : ℝ) / 4) ^ n'.primeFactors.card)
          ≤ C₃ * ((X / m : ℕ) : ℝ) * (1 + Real.log ((X / m : ℕ) : ℝ)) ^ (-(5 : ℝ) / 8) :=
            hC₃ (X / m) hdiv_pos
        _ ≤ C₃ * ((X : ℝ) / (m : ℝ)) *
              ((2 : ℝ) ^ ((5 : ℝ) / 8) * (Real.log (X : ℝ)) ^ (-(5 : ℝ) / 8)) := by
            refine mul_le_mul
              (mul_le_mul_of_nonneg_left hq_le hC₃_pos.le) hrpow_le
              (by positivity) (by positivity)
        _ = C₃ * (2 : ℝ) ^ ((5 : ℝ) / 8) *
              ((X : ℝ) / (m : ℝ)) * (Real.log (X : ℝ)) ^ (-(5 : ℝ) / 8) := by ring
    -- Bound (1 + log M_C)^4 ≤ 102722^4 * (log (log X))^4
    have hlogMC_le : (1 + Real.log (M_C : ℝ)) ^ 4 ≤
        ((102722 : ℝ) ^ 4) * (Real.log (Real.log (X : ℝ))) ^ 4 := by
      have hk2_rpow : (2 : ℝ) ^ cutK₂ X ≤ 1024 * (Real.log (X : ℝ)) ^ (6400 : ℝ) := by
        simpa [Real.rpow_natCast] using hk2_le
      have hMC_rpow : (M_C : ℝ) ≤ (1024 * (Real.log (X : ℝ)) ^ (6400 : ℝ)) ^ (16 : ℝ) := by
        calc (M_C : ℝ)
            ≤ (((2 ^ cutK₂ X) ^ 16 : ℕ) : ℝ) := by exact_mod_cast min_le_right X _
          _ = ((2 : ℝ) ^ cutK₂ X) ^ (16 : ℝ) := by
              push_cast; rw [← Real.rpow_natCast ((2 : ℝ) ^ cutK₂ X) 16]; norm_num
          _ ≤ (1024 * (Real.log (X : ℝ)) ^ (6400 : ℝ)) ^ (16 : ℝ) :=
              Real.rpow_le_rpow (by positivity) hk2_rpow (by norm_num)
      have hlog1024 : Real.log 1024 ≤ 10 := by
        rw [show (1024 : ℝ) = (2 : ℝ) ^ (10 : ℕ) by norm_num, Real.log_pow, Nat.cast_ofNat]
        have h21 : Real.log 2 ≤ 1 := (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
        nlinarith [h21]
      have h1 : 1 + Real.log (M_C : ℝ) ≤ 102722 * Real.log (Real.log (X : ℝ)) := by
        have hl := Real.log_le_log (by positivity) hMC_rpow
        rw [Real.log_rpow (by positivity), Real.log_mul (by norm_num) (by positivity),
          Real.log_rpow hlogX_pos] at hl
        have h1_ll : (1 : ℝ) ≤ 2 * Real.log (Real.log (X : ℝ)) := by linarith only [hllX_gt]
        linarith only [hl, h1_ll, hlog1024]
      calc (1 + Real.log (M_C : ℝ)) ^ 4
          ≤ (102722 * Real.log (Real.log (X : ℝ))) ^ 4 :=
            pow_le_pow_left₀ (by positivity) h1 4
        _ = ((102722 : ℝ) ^ 4) * (Real.log (Real.log (X : ℝ))) ^ 4 := mul_pow _ _ 4
    calc (∑ D ∈ F_S, ∏ a : Fin 16, ((4 : ℝ)⁻¹) ^ (D a).primeFactors.card)
        ≤ ∑ m ∈ M_sq, ((4 : ℝ) ^ m.primeFactors.card) *
            (C₃ * (2 : ℝ) ^ ((5 : ℝ) / 8) *
              ((X : ℝ) / (m : ℝ)) * (Real.log (X : ℝ)) ^ (-(5 : ℝ) / 8)) := by
          refine hsum_pairs.trans (Finset.sum_le_sum fun m hm ↦ ?_)
          exact mul_le_mul_of_nonneg_left (hinner_m m hm) (by positivity)
      _ = C₃ * (2 : ℝ) ^ ((5 : ℝ) / 8) * (X : ℝ) * (Real.log (X : ℝ)) ^ (-(5 : ℝ) / 8) *
            (∑ m ∈ M_sq, ((4 : ℝ) ^ m.primeFactors.card) / (m : ℝ)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          ring
      _ ≤ C₃ * (2 : ℝ) ^ ((5 : ℝ) / 8) * (X : ℝ) * (Real.log (X : ℝ)) ^ (-(5 : ℝ) / 8) *
            ((1 + Real.log (M_C : ℝ)) ^ 4) := by
          refine mul_le_mul_of_nonneg_left
            (sum_four_pow_omega_div_self_le_log_pow_four hMC_pos) (by positivity)
      _ ≤ C₃ * (2 : ℝ) ^ ((5 : ℝ) / 8) * (X : ℝ) * (Real.log (X : ℝ)) ^ (-(5 : ℝ) / 8) *
            (((102722 : ℝ) ^ 4) * (Real.log (Real.log (X : ℝ))) ^ 4) :=
          mul_le_mul_of_nonneg_left hlogMC_le (by positivity)
      _ = C₃ * (2 : ℝ) ^ ((5 : ℝ) / 8) * ((102722 : ℝ) ^ 4) *
            (X : ℝ) * (Real.log (X : ℝ)) ^ (-(5 : ℝ) / 8) *
            (Real.log (Real.log (X : ℝ))) ^ 4 := by ring
  -- Combine across all S ∈ linkedSubs (≤ 2^16 = 65536 subsets)
  have hmaps_S : ∀ D ∈ caseC, activeSupp D ∈ linkedSubs := by
    intro D hD
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hD).2.1⟩
  have hcard_subs : (linkedSubs.card : ℝ) ≤ 65536 := by
    have hnat : linkedSubs.card ≤ 65536 := by
      calc linkedSubs.card
          ≤ (Finset.univ : Finset (Finset (Fin 16))).card := Finset.card_filter_le _ _
        _ = 65536 := by rw [Finset.card_univ, Fintype.card_finset, Fintype.card_fin]; norm_num
    exact_mod_cast hnat
  calc |∑ D ∈ caseC, (∏ a : Fin 16, ((4 : ℝ)⁻¹) ^ (D a).primeFactors.card) * pi3Term D|
      ≤ ∑ D ∈ caseC, |(∏ a : Fin 16, ((4 : ℝ)⁻¹) ^ (D a).primeFactors.card) * pi3Term D| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ D ∈ caseC, ∏ a : Fin 16, ((4 : ℝ)⁻¹) ^ (D a).primeFactors.card := by
        refine Finset.sum_le_sum fun D _ ↦ ?_
        rw [abs_mul, abs_of_nonneg (Finset.prod_nonneg fun _ _ ↦ by positivity)]
        calc (∏ a : Fin 16, ((4 : ℝ)⁻¹) ^ (D a).primeFactors.card) * |pi3Term D|
            ≤ (∏ a : Fin 16, ((4 : ℝ)⁻¹) ^ (D a).primeFactors.card) * 1 :=
              mul_le_mul_of_nonneg_left (abs_pi3Term_le_one D)
                (Finset.prod_nonneg fun _ _ ↦ by positivity)
          _ = ∏ a : Fin 16, ((4 : ℝ)⁻¹) ^ (D a).primeFactors.card := mul_one _
    _ = ∑ S ∈ linkedSubs, ∑ D ∈ caseC.filter (fun D ↦ activeSupp D = S),
          ∏ a : Fin 16, ((4 : ℝ)⁻¹) ^ (D a).primeFactors.card := by
        rw [← Finset.sum_fiberwise_of_maps_to hmaps_S]
    _ ≤ ∑ _S ∈ linkedSubs,
          (C₃ * (2 : ℝ) ^ ((5 : ℝ) / 8) * ((102722 : ℝ) ^ 4) *
            (X : ℝ) * (Real.log (X : ℝ)) ^ (-(5 : ℝ) / 8) *
            (Real.log (Real.log (X : ℝ))) ^ 4) :=
        Finset.sum_le_sum hper_S
    _ = (linkedSubs.card : ℝ) *
          (C₃ * (2 : ℝ) ^ ((5 : ℝ) / 8) * ((102722 : ℝ) ^ 4) *
            (X : ℝ) * (Real.log (X : ℝ)) ^ (-(5 : ℝ) / 8) *
            (Real.log (Real.log (X : ℝ))) ^ 4) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 65536 *
          (C₃ * (2 : ℝ) ^ ((5 : ℝ) / 8) * ((102722 : ℝ) ^ 4) *
            (X : ℝ) * (Real.log (X : ℝ)) ^ (-(5 : ℝ) / 8) *
            (Real.log (Real.log (X : ℝ))) ^ 4) :=
        mul_le_mul_of_nonneg_right hcard_subs (by positivity)
    _ = C_C * (X : ℝ) * (Real.log (X : ℝ)) ^ (-(5 : ℝ) / 8) *
          (Real.log (Real.log (X : ℝ))) ^ 4 := by dsimp [C_C]; ring

/-! ## Section 3: Dyadic Box Partition, `pi3Term` Factorizations, Case B, and Case A -/

/-- Componentwise base-`2` logarithm `k_a = ⌊log₂ D_a⌋` assigning a `16`-tuple to its dyadic box. -/
def boxOf (D : Fin 16 → ℕ) : Fin 16 → ℕ :=
  fun a ↦ Nat.log 2 (D a)

/-- Support `{a : Fin 16 | k_a ≠ 0}` of a dyadic box exponent vector `k`. -/
def boxSupp (k : Fin 16 → ℕ) : Finset (Fin 16) :=
  Finset.univ.filter fun a ↦ k a ≠ 0

/-- All dyadic box vectors `k : Fin 16 → {0, …, ⌊log₂ X⌋}`. -/
def allBoxes (X : ℕ) : Finset (Fin 16 → ℕ) :=
  Fintype.piFinset fun _ : Fin 16 ↦ Finset.range (Nat.log 2 X + 1)

theorem nat_log_two_eq_iff {m j : ℕ} (hm : 1 ≤ m) :
    Nat.log 2 m = j ↔ m ∈ Finset.Icc (2 ^ j) (2 ^ (j + 1) - 1) := by
  rw [Finset.mem_Icc]
  have hm0 : m ≠ 0 := by omega
  have hp1 : 1 ≤ 2 ^ (j + 1) := Nat.one_le_pow _ _ (by decide)
  constructor
  · rintro rfl
    have hle : 2 ^ Nat.log 2 m ≤ m := Nat.pow_log_le_self 2 hm0
    have hlt : m < 2 ^ (Nat.log 2 m + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) m
    omega
  · rintro ⟨hle, hhi⟩
    have hlt : m < 2 ^ (j + 1) := by omega
    have h1 : ¬(Nat.log 2 m < j) := by
      intro hlj
      have hpow : 2 ^ (Nat.log 2 m + 1) ≤ 2 ^ j :=
        Nat.pow_le_pow_right (by decide) (by omega)
      have := Nat.lt_pow_succ_log_self (by decide : 1 < 2) m
      omega
    have h2 : ¬(j < Nat.log 2 m) := by
      intro hjl
      have hpow : 2 ^ (j + 1) ≤ 2 ^ Nat.log 2 m :=
        Nat.pow_le_pow_right (by decide) (by omega)
      have := Nat.pow_log_le_self 2 hm0
      omega
    omega

theorem lt_two_pow_iff_log_lt {m K : ℕ} (hm : 1 ≤ m) :
    m < 2 ^ K ↔ Nat.log 2 m < K := by
  have hm0 : m ≠ 0 := by omega
  constructor
  · intro hlt
    by_contra hge
    have hpow : 2 ^ K ≤ 2 ^ Nat.log 2 m :=
      Nat.pow_le_pow_right (by decide) (by omega)
    have := Nat.pow_log_le_self 2 hm0
    omega
  · intro hlk
    calc m < 2 ^ (Nat.log 2 m + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) m
      _ ≤ 2 ^ K := Nat.pow_le_pow_right (by decide) (by omega)

theorem boxOf_mem_allBoxes {h X : ℕ} {D : Fin 16 → ℕ} (hD : D ∈ validTuples h X) :
    boxOf D ∈ allBoxes X := by
  obtain ⟨hDa, _, _, _⟩ := mem_validTuples_iff.mp hD
  rw [allBoxes, Fintype.mem_piFinset]
  intro a
  rw [Finset.mem_range, Nat.lt_succ_iff]
  exact Nat.log_mono_right (Finset.mem_Icc.mp (Finset.mem_filter.mp (hDa a)).1).2

theorem activeSupp_eq_boxSupp {h X : ℕ} {D : Fin 16 → ℕ} (hD : D ∈ validTuples h X) :
    activeSupp D = boxSupp (boxOf D) := by
  obtain ⟨hDa, _, _, _⟩ := mem_validTuples_iff.mp hD
  ext a
  rw [activeSupp, boxSupp, Finset.mem_filter, Finset.mem_filter]
  have hadm : AdmissibleAll (D a) := (Finset.mem_filter.mp (hDa a)).2
  constructor
  · rintro ⟨_, hne1⟩
    refine ⟨Finset.mem_univ a, ?_⟩
    dsimp only [boxOf]
    have h5 : 5 ≤ D a := hadm.five_le_of_ne_one hne1
    intro hlog0
    have hlt := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (D a)
    rw [hlog0] at hlt
    omega
  · rintro ⟨_, hne0⟩
    refine ⟨Finset.mem_univ a, ?_⟩
    dsimp only [boxOf] at hne0
    intro h1
    rw [h1] at hne0
    exact hne0 (by decide)

theorem card_allBoxes_le {X : ℕ} (hX : 16 ≤ X) :
    ((allBoxes X).card : ℝ) ≤ ((3 : ℝ) ^ (16 : ℕ)) * (Real.log (X : ℝ)) ^ (16 : ℕ) := by
  have hlogX := two_lt_log_of_ge_sixteen hX
  have hpow : 2 ^ Nat.log 2 X ≤ X := Nat.pow_log_le_self 2 (by omega)
  have hpow_r : (2 : ℝ) ^ Nat.log 2 X ≤ (X : ℝ) := by exact_mod_cast hpow
  have hlog_pow := Real.log_le_log (by positivity) hpow_r
  rw [Real.log_pow] at hlog_pow
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by
    have h1 : (1 : ℝ) < Real.log ((2 : ℝ) ^ 2) := by
      rw [Real.lt_log_iff_exp_lt (by norm_num)]
      linarith [Real.exp_one_lt_d9]
    rw [Real.log_pow, Nat.cast_ofNat] at h1
    linarith
  have hhalf_mul : (1 / 2 : ℝ) * (Nat.log 2 X : ℝ) ≤ Real.log (X : ℝ) := by
    calc (1 / 2 : ℝ) * (Nat.log 2 X : ℝ)
        = (Nat.log 2 X : ℝ) * (1 / 2 : ℝ) := mul_comm _ _
      _ ≤ (Nat.log 2 X : ℝ) * Real.log 2 :=
          mul_le_mul_of_nonneg_left hlog2.le (Nat.cast_nonneg _)
      _ ≤ Real.log (X : ℝ) := hlog_pow
  have hle3 : ((Nat.log 2 X + 1 : ℕ) : ℝ) ≤ 3 * Real.log (X : ℝ) := by
    push_cast
    linarith only [hhalf_mul, hlogX]
  have hcard : (allBoxes X).card = (Nat.log 2 X + 1) ^ 16 := by
    rw [allBoxes, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, Finset.card_range]
  rw [hcard, Nat.cast_pow]
  calc (((Nat.log 2 X + 1 : ℕ) : ℝ) ^ (16 : ℕ))
      ≤ (3 * Real.log (X : ℝ)) ^ (16 : ℕ) := pow_le_pow_left₀ (by positivity) hle3 16
    _ = ((3 : ℝ) ^ (16 : ℕ)) * (Real.log (X : ℝ)) ^ (16 : ℕ) := mul_pow _ _ 16

theorem zmod24_mul_self_of_admissibleAll {n : ℕ} (hn : AdmissibleAll n) :
    (n : ZMod 24) * (n : ZMod 24) = 1 := by
  apply ZMod.val_injective
  rw [← Nat.cast_mul, ZMod.val_natCast, hn.mul_self_mod24]
  decide

theorem mod24_eq_iff_zmod24_eq {n h : ℕ} (hh : h = 5 ∨ h = 13) :
    n % 24 = h ↔ (n : ZMod 24) = (h : ZMod 24) := by
  have hh_lt : h < 24 := by rcases hh with rfl | rfl <;> omega
  constructor
  · intro hm
    apply ZMod.val_injective
    rw [ZMod.val_natCast, ZMod.val_natCast, hm, Nat.mod_eq_of_lt hh_lt]
  · intro hz
    have hv := congrArg ZMod.val hz
    rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hh_lt] at hv

private theorem jacobiSym_prod_left_finset {ι : Type*} (s : Finset ι) (f : ι → ℕ) (x : ℕ) :
    (∏ i ∈ s, (jacobiSym (f i : ℤ) x : ℝ)) =
      (jacobiSym ((∏ i ∈ s, f i : ℕ) : ℤ) x : ℝ) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Nat.cast_mul,
      jacobiSym.mul_left, Int.cast_mul, ih]

private theorem abs_prod_jacobi_le_one {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, |f i| ≤ 1) : |∏ i ∈ s, f i| ≤ 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, abs_mul]
    calc |f a| * |∏ i ∈ s, f i|
        ≤ 1 * 1 := mul_le_mul (hf a (Finset.mem_insert_self a s))
            (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)) (abs_nonneg _) zero_le_one
      _ = 1 := mul_one 1

/-- Single-variable factorization of `pi3Term (Function.update D₀ a x)` when `D₀ a = 1`,
`∀ c, AdmissibleAll (D₀ c)`, `AdmissibleAll x`, and `(x : ZMod 24) = r`. -/
private def signCaseB (D₀ : Fin 16 → ℕ) (a : Fin 16) (r : ZMod 24) : ℝ :=
  (∏ c ∈ (Finset.univ.erase a).filter (fun c : Fin 16 ↦ threeExp c = 1),
    (jacobiSym 3 (D₀ c) : ℝ)) *
  (if threeExp a = 1 then (jacobiSym 3 r.val : ℝ) else 1) *
  (∏ q ∈ (Finset.univ ×ˢ Finset.univ : Finset (Fin 16 × Fin 16)).filter
      (fun q ↦ (q.1 < q.2 ∧ linkBit q.1 q.2 = 1) ∧ ¬(q.1 = a ∨ q.2 = a)),
    (jacobiSym (D₀ q.1 : ℤ) (D₀ q.2) : ℝ))

private theorem abs_signCaseB_le_one (D₀ : Fin 16 → ℕ) (a : Fin 16) (r : ZMod 24) :
    |signCaseB D₀ a r| ≤ 1 := by
  unfold signCaseB
  rw [abs_mul, abs_mul]
  have h1 : |∏ c ∈ (Finset.univ.erase a).filter (fun c : Fin 16 ↦ threeExp c = 1),
      (jacobiSym 3 (D₀ c) : ℝ)| ≤ 1 :=
    abs_prod_jacobi_le_one _ _ fun c _ ↦ by
      rcases jacobiSym.trichotomy 3 (D₀ c) with h | h | h <;> simp [h]
  have h2 : |if threeExp a = 1 then (jacobiSym 3 r.val : ℝ) else 1| ≤ 1 := by
    split_ifs
    · rcases jacobiSym.trichotomy 3 r.val with h | h | h <;> simp [h]
    · norm_num
  have h3 : |∏ q ∈ (Finset.univ ×ˢ Finset.univ : Finset (Fin 16 × Fin 16)).filter
      (fun q ↦ (q.1 < q.2 ∧ linkBit q.1 q.2 = 1) ∧ ¬(q.1 = a ∨ q.2 = a)),
      (jacobiSym (D₀ q.1 : ℤ) (D₀ q.2) : ℝ)| ≤ 1 :=
    abs_prod_jacobi_le_one _ _ fun q _ ↦ by
      rcases jacobiSym.trichotomy (D₀ q.1 : ℤ) (D₀ q.2) with h | h | h <;> simp [h]
  have h12 : |∏ c ∈ (Finset.univ.erase a).filter (fun c : Fin 16 ↦ threeExp c = 1),
      (jacobiSym 3 (D₀ c) : ℝ)| * |if threeExp a = 1 then (jacobiSym 3 r.val : ℝ) else 1| ≤ 1 := by
    calc _ ≤ 1 * 1 := mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
      _ = 1 := mul_one 1
  calc _ ≤ 1 * 1 := mul_le_mul h12 h3 (abs_nonneg _) zero_le_one
    _ = 1 := mul_one 1

private theorem pi3Term_update_one (D₀ : Fin 16 → ℕ) (a : Fin 16) (r : ZMod 24) {x : ℕ}
    (hadm₀ : ∀ c : Fin 16, AdmissibleAll (D₀ c))
    (hx : AdmissibleAll x) (hxr : (x : ZMod 24) = r) :
    pi3Term (Function.update D₀ a x) =
      signCaseB D₀ a r *
        (jacobiSym ((∏ c ∈ Finset.univ.filter (fun c ↦ c ≠ a ∧ linkBit a c = 1), D₀ c : ℕ) : ℤ)
          x : ℝ) := by
  let D := Function.update D₀ a x
  -- Factor first product (threeExp c = 1)
  have hfirst :
      (∏ c ∈ Finset.univ.filter (fun c : Fin 16 ↦ threeExp c = 1), (jacobiSym 3 (D c) : ℝ)) =
        (∏ c ∈ (Finset.univ.erase a).filter (fun c : Fin 16 ↦ threeExp c = 1),
          (jacobiSym 3 (D₀ c) : ℝ)) *
        (if threeExp a = 1 then (jacobiSym 3 r.val : ℝ) else 1) := by
    rw [← Finset.prod_filter_mul_prod_filter_not
      (Finset.univ.filter (fun c : Fin 16 ↦ threeExp c = 1)) (fun c ↦ c ≠ a)]
    have hL : (Finset.univ.filter (fun c : Fin 16 ↦ threeExp c = 1)).filter (fun c ↦ c ≠ a) =
        (Finset.univ.erase a).filter (fun c : Fin 16 ↦ threeExp c = 1) := by
      ext c; simp [Finset.mem_erase, and_comm]
    rw [hL]
    have hcongrL :
        (∏ c ∈ (Finset.univ.erase a).filter (fun c : Fin 16 ↦ threeExp c = 1),
          (jacobiSym 3 (D c) : ℝ)) =
        (∏ c ∈ (Finset.univ.erase a).filter (fun c : Fin 16 ↦ threeExp c = 1),
          (jacobiSym 3 (D₀ c) : ℝ)) :=
      Finset.prod_congr rfl fun c hc ↦ by
        have hne : c ≠ a := (Finset.mem_erase.mp (Finset.mem_filter.mp hc).1).1
        simp [D, hne]
    rw [hcongrL]
    congr 1
    by_cases h3a : threeExp a = 1
    · have hR : (Finset.univ.filter (fun c : Fin 16 ↦ threeExp c = 1)).filter
          (fun c ↦ ¬c ≠ a) = {a} := by
        ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not,
          Finset.mem_singleton]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ h3a, h⟩⟩
      rw [hR, Finset.prod_singleton]
      simp [D, h3a, jacobiSym_three_eq_of_zmod24 hx hxr]
    · have hR : (Finset.univ.filter (fun c : Fin 16 ↦ threeExp c = 1)).filter
          (fun c ↦ ¬c ≠ a) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro c hc hna; rw [not_not] at hna; subst hna
        exact h3a (Finset.mem_filter.mp hc).2
      rw [hR, Finset.prod_empty]
      simp [h3a]
  -- Factor second product (linked pairs)
  let E := (Finset.univ ×ˢ Finset.univ : Finset (Fin 16 × Fin 16)).filter
    (fun q ↦ q.1 < q.2 ∧ linkBit q.1 q.2 = 1)
  have hsecond :
      (∏ q ∈ E, (jacobiSym (D q.1 : ℤ) (D q.2) : ℝ)) =
        (∏ q ∈ (Finset.univ ×ˢ Finset.univ : Finset (Fin 16 × Fin 16)).filter
            (fun q ↦ (q.1 < q.2 ∧ linkBit q.1 q.2 = 1) ∧ ¬(q.1 = a ∨ q.2 = a)),
          (jacobiSym (D₀ q.1 : ℤ) (D₀ q.2) : ℝ)) *
        (jacobiSym ((∏ c ∈ Finset.univ.filter (fun c ↦ c ≠ a ∧ linkBit a c = 1), D₀ c : ℕ) : ℤ)
          x : ℝ) := by
    rw [← Finset.prod_filter_mul_prod_filter_not E (fun q ↦ ¬(q.1 = a ∨ q.2 = a))]
    have hEL : E.filter (fun q ↦ ¬(q.1 = a ∨ q.2 = a)) =
        (Finset.univ ×ˢ Finset.univ : Finset (Fin 16 × Fin 16)).filter
          (fun q ↦ (q.1 < q.2 ∧ linkBit q.1 q.2 = 1) ∧ ¬(q.1 = a ∨ q.2 = a)) := by
      ext q; simp [E]
    rw [hEL]
    have hcongrEL :
        (∏ q ∈ (Finset.univ ×ˢ Finset.univ : Finset (Fin 16 × Fin 16)).filter
            (fun q ↦ (q.1 < q.2 ∧ linkBit q.1 q.2 = 1) ∧ ¬(q.1 = a ∨ q.2 = a)),
          (jacobiSym (D q.1 : ℤ) (D q.2) : ℝ)) =
        (∏ q ∈ (Finset.univ ×ˢ Finset.univ : Finset (Fin 16 × Fin 16)).filter
            (fun q ↦ (q.1 < q.2 ∧ linkBit q.1 q.2 = 1) ∧ ¬(q.1 = a ∨ q.2 = a)),
          (jacobiSym (D₀ q.1 : ℤ) (D₀ q.2) : ℝ)) :=
      Finset.prod_congr rfl fun q hq ↦ by
        have hna := (Finset.mem_filter.mp hq).2.2
        push Not at hna
        simp [D, hna.1, hna.2]
    rw [hcongrEL]
    congr 1
    -- Biject E.filter (fun q ↦ ¬¬(q.1 = a ∨ q.2 = a)) with c ≠ a ∧ linkBit a c = 1
    rw [← jacobiSym_prod_left_finset]
    refine Finset.prod_bij (fun q _ ↦ if q.1 = a then q.2 else q.1) ?_ ?_ ?_ ?_
    · intro q hq
      obtain ⟨hqE, hqa⟩ := Finset.mem_filter.mp hq
      rw [not_not] at hqa
      obtain ⟨_, hlt, hlink⟩ := Finset.mem_filter.mp hqE
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rcases hqa with rfl | rfl
      · simp [ne_of_gt hlt, hlink]
      · have hne : q.1 ≠ q.2 := ne_of_lt hlt
        simp [hne, linkBit_comm q.2 q.1, hlink]
    · intro q₁ hq₁ q₂ hq₂ heq
      obtain ⟨hq₁E, hq₁a⟩ := Finset.mem_filter.mp hq₁
      obtain ⟨hq₂E, hq₂a⟩ := Finset.mem_filter.mp hq₂
      rw [not_not] at hq₁a hq₂a
      have hlt₁ := (Finset.mem_filter.mp hq₁E).2.1
      have hlt₂ := (Finset.mem_filter.mp hq₂E).2.1
      rcases hq₁a with h1 | h1 <;> rcases hq₂a with h2 | h2
      · simp [h1, h2] at heq; ext <;> omega
      · have hne2 : q₂.1 ≠ a := by rw [← h2]; exact ne_of_lt hlt₂
        simp [h1, hne2] at heq
        omega
      · have hne1 : q₁.1 ≠ a := by rw [← h1]; exact ne_of_lt hlt₁
        simp [hne1, h2] at heq
        omega
      · have hne1 : q₁.1 ≠ a := by rw [← h1]; exact ne_of_lt hlt₁
        have hne2 : q₂.1 ≠ a := by rw [← h2]; exact ne_of_lt hlt₂
        simp [hne1, hne2] at heq
        ext <;> omega
    · intro c hc
      obtain ⟨_, hne, hlink⟩ := Finset.mem_filter.mp hc
      rcases lt_or_gt_of_ne hne with hca | hac
      · refine ⟨(c, a), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, hca, by rwa [linkBit_comm]⟩, by simp⟩, by simp [hne]⟩
      · refine ⟨(a, c), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, hac, hlink⟩, by simp⟩, by simp⟩
    · intro q hq
      obtain ⟨hqE, hqa⟩ := Finset.mem_filter.mp hq
      rw [not_not] at hqa
      have hlt := (Finset.mem_filter.mp hqE).2.1
      rcases hqa with h1 | h2
      · have hne : q.2 ≠ a := by rw [← h1]; exact (ne_of_lt hlt).symm
        simp only [h1, ↓reduceIte, D, Function.update_self, Function.update_of_ne hne]
        rw [jacobiSym_comm_of_admissibleAll hx (hadm₀ q.2)]
      · have hne : q.1 ≠ a := by rw [← h2]; exact ne_of_lt hlt
        simp [h2, hne, D]
  unfold pi3Term signCaseB
  change (∏ c ∈ Finset.univ.filter (fun c : Fin 16 ↦ threeExp c = 1), (jacobiSym 3 (D c) : ℝ)) *
      (∏ q ∈ E, (jacobiSym (D q.1 : ℤ) (D q.2) : ℝ)) = _
  rw [hfirst, hsecond]
  ring

/-- Predicate for Case A boxes: there exist two linked indices `a, b` both having `K₁(X) ≤ k_i`. -/
def hasTwoMidLinked (X : ℕ) (k : Fin 16 → ℕ) : Prop :=
  ∃ a b : Fin 16, linkBit a b = 1 ∧ cutK₁ X ≤ k a ∧ cutK₁ X ≤ k b

/-- **Case B Bound**: across all active dyadic boxes `k` with `¬hasTwoMidLinked X k`,
the large-linked sum is `O(X (log X)^{-5/8})`. -/
private theorem prod_fin16_erase_one {M : Type*} [CommMonoid M]
    (f : Fin 16 → M) (a : Fin 16) :
    ∏ c : Fin 16, f c = (∏ c ∈ (Finset.univ : Finset (Fin 16)).erase a, f c) * f a :=
  (Finset.prod_erase_mul Finset.univ f (Finset.mem_univ a)).symm

private theorem prod_fin16_erase_two {M : Type*} [CommMonoid M]
    (f : Fin 16 → M) {a b : Fin 16} (hab : a ≠ b) :
    ∏ c : Fin 16, f c =
      (∏ c ∈ ((Finset.univ : Finset (Fin 16)).erase a).erase b, f c) * f b * f a := by
  have hb : b ∈ (Finset.univ : Finset (Fin 16)).erase a :=
    Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
  rw [← Finset.prod_erase_mul Finset.univ f (Finset.mem_univ a),
    ← Finset.prod_erase_mul _ f hb]

private noncomputable def restTuplesB (X : ℕ) (k : Fin 16 → ℕ) (a : Fin 16) :
    Finset (Fin 16 → ℕ) :=
  (Fintype.piFinset fun c : Fin 16 ↦
    if c = a then ({1} : Finset ℕ)
    else (Finset.Icc (2 ^ (k c)) (2 ^ (k c + 1) - 1)).filter AdmissibleAll).filter
    (fun D₀ ↦ (∀ c₁ ∈ (Finset.univ : Finset (Fin 16)).erase a,
        ∀ c₂ ∈ (Finset.univ : Finset (Fin 16)).erase a, c₁ ≠ c₂ → Nat.Coprime (D₀ c₁) (D₀ c₂)) ∧
      ∏ c ∈ (Finset.univ : Finset (Fin 16)).erase a, D₀ c ≤ X)

private theorem mem_restTuplesB_iff {X : ℕ} {k : Fin 16 → ℕ} {a : Fin 16} {D₀ : Fin 16 → ℕ} :
    D₀ ∈ restTuplesB X k a ↔
      (∀ c : Fin 16, D₀ c ∈ if c = a then ({1} : Finset ℕ)
        else (Finset.Icc (2 ^ (k c)) (2 ^ (k c + 1) - 1)).filter AdmissibleAll) ∧
      (∀ c₁ ∈ (Finset.univ : Finset (Fin 16)).erase a,
        ∀ c₂ ∈ (Finset.univ : Finset (Fin 16)).erase a, c₁ ≠ c₂ → Nat.Coprime (D₀ c₁) (D₀ c₂)) ∧
      ∏ c ∈ (Finset.univ : Finset (Fin 16)).erase a, D₀ c ≤ X := by
  simp [restTuplesB, Fintype.mem_piFinset]

set_option maxHeartbeats 1200000 in
theorem abs_sum_caseB_le :
    ∃ C_B : ℝ, 0 < C_B ∧
      ∀ {h : ℕ}, (h = 5 ∨ h = 13) → ∀ X : ℕ, 16 ≤ X →
        |∑ D ∈ (validTuples h X).filter
            (fun D ↦ isUnlinkedSet (activeSupp D) = false ∧
              (¬∀ b ∈ linkedSet (activeSupp D), D b < 2 ^ cutK₂ X) ∧
              ¬hasTwoMidLinked X (boxOf D)),
          (∏ a : Fin 16, ((4 : ℝ)⁻¹) ^ (D a).primeFactors.card) * pi3Term D| ≤
        C_B * (X : ℝ) * (Real.log (X : ℝ)) ^ (-(5 : ℝ) / 8) := by
  obtain ⟨C_J, hCJ_pos, hCJ⟩ := abs_sum_admissibleAll_jacobiSym_interval_le
  let C_B : ℝ := ((3 : ℝ) ^ (16 : ℕ)) * C_J * 8 * ((2 : ℝ) ^ (8 : ℕ))
  refine ⟨C_B, by dsimp [C_B]; positivity, fun {h} hh X hX16 ↦ ?_⟩
  have hX_pos : (0 : ℝ) < (X : ℝ) := by positivity
  have hlogX_gt2 := two_lt_log_of_ge_sixteen hX16
  have hlogX_pos : 0 < Real.log (X : ℝ) := by linarith
  have hlogX_ge1 : (1 : ℝ) ≤ Real.log (X : ℝ) := by linarith
  obtain ⟨hk1_gt, hk1_le, hk2_ge, _, _, _, _, _, hk1_le_k2⟩ := cut_bounds_of_ge_sixteen hX16
  let caseB := (validTuples h X).filter
    (fun D ↦ isUnlinkedSet (activeSupp D) = false ∧
      (¬∀ b ∈ linkedSet (activeSupp D), D b < 2 ^ cutK₂ X) ∧
      ¬hasTwoMidLinked X (boxOf D))
  let boxesB := (allBoxes X).filter
    (fun k ↦ isUnlinkedSet (boxSupp k) = false ∧
      (∃ a ∈ linkedSet (boxSupp k), cutK₂ X ≤ k a) ∧
      ¬hasTwoMidLinked X k)
  have hmaps_box : ∀ D ∈ caseB, boxOf D ∈ boxesB := by
    intro D hD
    obtain ⟨hDv, hunl, hnot_lt, hno_two⟩ := Finset.mem_filter.mp hD
    obtain ⟨hDa, _, _, _⟩ := mem_validTuples_iff.mp hDv
    rw [activeSupp_eq_boxSupp hDv] at hunl hnot_lt
    push Not at hnot_lt
    rcases hnot_lt with ⟨a, ha_link, ha_ge⟩
    have ha1 : 1 ≤ D a := (Finset.mem_Icc.mp (Finset.mem_filter.mp (hDa a)).1).1
    have hka_ge : cutK₂ X ≤ boxOf D a := by
      dsimp only [boxOf]
      by_contra hlt
      exact absurd ((lt_two_pow_iff_log_lt ha1).mpr (by omega)) (not_lt.mpr ha_ge)
    exact Finset.mem_filter.mpr ⟨boxOf_mem_allBoxes hDv, hunl, ⟨a, ha_link, hka_ge⟩, hno_two⟩
  -- Bound each fixed box k ∈ boxesB
  have hper_box : ∀ k ∈ boxesB,
      |∑ D ∈ caseB.filter (fun D ↦ boxOf D = k),
        (∏ a : Fin 16, ((4 : ℝ)⁻¹) ^ (D a).primeFactors.card) * pi3Term D| ≤
      C_J * 8 * ((2 : ℝ) ^ (8 : ℕ)) * (X : ℝ) * (Real.log (X : ℝ)) ^ (-(1042 : ℝ)) := by
    intro k hk
    obtain ⟨_, _, hex_a, hno_two⟩ := Finset.mem_filter.mp hk
    rcases hex_a with ⟨a, ha_link, hka_ge_k2⟩
    have hka_ge_k1 : cutK₁ X ≤ k a := hk1_le_k2.trans hka_ge_k2
    obtain ⟨_, c₀, hc₀_supp, hlink_ac₀⟩ := Finset.mem_filter.mp ha_link
    have hkc₀_ne0 : k c₀ ≠ 0 := (Finset.mem_filter.mp hc₀_supp).2
    have hc₀_ne_a : c₀ ≠ a := fun hca ↦ by
      rw [hca, linkBit_self] at hlink_ac₀; exact zero_ne_one hlink_ac₀
    -- Every c with linkBit a c = 1 has k c < cutK₁ X
    have hsmall_linked : ∀ c : Fin 16, linkBit a c = 1 → k c < cutK₁ X := by
      intro c hlc
      by_contra hge
      exact hno_two ⟨a, c, hlc, hka_ge_k1, by omega⟩
    -- Project D ↦ Function.update D a 1 onto 15-tuples D₀
    let Rest := (Finset.univ : Finset (Fin 16)).erase a
    let restTuples := restTuplesB X k a
    let projRest : (Fin 16 → ℕ) → (Fin 16 → ℕ) := fun D ↦ Function.update D a 1
    let F_k := caseB.filter (fun D ↦ boxOf D = k)
    have hmaps_rest : ∀ D ∈ F_k, projRest D ∈ restTuples := by
      intro D hD
      obtain ⟨hDB, hbox⟩ := Finset.mem_filter.mp hD
      obtain ⟨hDv, _, _, _⟩ := Finset.mem_filter.mp hDB
      obtain ⟨hDa, hcop, hleX, _⟩ := mem_validTuples_iff.mp hDv
      rw [mem_restTuplesB_iff]
      refine ⟨fun c ↦ ?_, fun c₁ hc₁ c₂ hc₂ hne ↦ ?_, ?_⟩
      · by_cases hca : c = a
        · simp [projRest, hca]
        · simp only [projRest, hca, ↓reduceIte, Function.update_of_ne hca, Finset.mem_filter]
          have hadm : AdmissibleAll (D c) := (Finset.mem_filter.mp (hDa c)).2
          have hlog : Nat.log 2 (D c) = k c := congrFun hbox c
          exact ⟨(nat_log_two_eq_iff hadm.pos).mp hlog, hadm⟩
      · have h1 : c₁ ≠ a := (Finset.mem_erase.mp hc₁).1
        have h2 : c₂ ≠ a := (Finset.mem_erase.mp hc₂).1
        simpa [projRest, h1, h2] using hcop c₁ c₂ hne
      · have hprod_eq : ∏ c ∈ Rest, projRest D c = ∏ c ∈ Rest, D c :=
          Finset.prod_congr rfl fun c hc ↦ by
            simp [projRest, (Finset.mem_erase.mp hc).1]
        rw [hprod_eq]
        have hadm_a : AdmissibleAll (D a) := (Finset.mem_filter.mp (hDa a)).2
        calc ∏ c ∈ Rest, D c
            ≤ (∏ c ∈ Rest, D c) * D a := Nat.le_mul_of_pos_right _ hadm_a.pos
          _ = ∏ c : Fin 16, D c := (prod_fin16_erase_one D a).symm
          _ ≤ X := hleX
    -- Bound inner sum over x = D a for fixed D₀ ∈ restTuples
    have hinner_D0 : ∀ D₀ ∈ restTuples,
        |∑ D ∈ F_k.filter (fun D ↦ projRest D = D₀),
          (∏ c : Fin 16, ((4 : ℝ)⁻¹) ^ (D c).primeFactors.card) * pi3Term D| ≤
        C_J * 8 * (X : ℝ) * (Real.log (X : ℝ)) ^ (-(1050 : ℝ)) *
          (((2 : ℝ)⁻¹) ^ (∏ c ∈ Rest, D₀ c).primeFactors.card) /
          ((∏ c ∈ Rest, D₀ c : ℕ) : ℝ) := by
      intro D₀ hD₀
      obtain ⟨hD₀_pi, hcop₀, hP_le_X⟩ := mem_restTuplesB_iff.mp hD₀
      have hD₀_a : D₀ a = 1 := by
        have := hD₀_pi a; simp at this; exact this
      have hadm₀ : ∀ c : Fin 16, AdmissibleAll (D₀ c) := by
        intro c
        by_cases hca : c = a
        · rw [hca, hD₀_a]; exact admissibleAll_one
        · have := hD₀_pi c
          simp only [hca, ↓reduceIte, Finset.mem_filter] at this
          exact this.2
      let P := ∏ c ∈ Rest, D₀ c
      obtain ⟨hadm_P, homega_P⟩ := admissibleAll_prod_and_omega Rest D₀
        (fun c _ ↦ hadm₀ c) hcop₀
      have hP_pos : 1 ≤ P := hadm_P.pos
      let L := 2 ^ (k a)
      let U := min (2 ^ (k a + 1) - 1) (X / P)
      by_cases hLU : L ≤ U
      · let r : ZMod 24 := (h : ZMod 24) * (P : ZMod 24)
        let S_x := (Finset.Icc L U).filter
          (fun x ↦ AdmissibleAll x ∧ Nat.Coprime x P ∧ (x : ZMod 24) = r)
        -- Exact bijection between F_k.filter (projRest D = D₀) and x ∈ S_x via Function.update D₀ a x
        have hbij_sum :
            (∑ D ∈ F_k.filter (fun D ↦ projRest D = D₀),
              (∏ c : Fin 16, ((4 : ℝ)⁻¹) ^ (D c).primeFactors.card) * pi3Term D) =
            (((4 : ℝ)⁻¹) ^ P.primeFactors.card * signCaseB D₀ a r) *
              (∑ x ∈ S_x, ((4 : ℝ)⁻¹) ^ x.primeFactors.card *
                (jacobiSym
                  ((∏ c ∈ Finset.univ.filter (fun c ↦ c ≠ a ∧ linkBit a c = 1), D₀ c : ℕ) : ℤ)
                  x : ℝ)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_bij (fun D _ ↦ D a) ?_ ?_ ?_ ?_
          · intro D hD
            obtain ⟨hDFk, hproj⟩ := Finset.mem_filter.mp hD
            obtain ⟨hDB, hbox⟩ := Finset.mem_filter.mp hDFk
            obtain ⟨hDv, _, _, _⟩ := Finset.mem_filter.mp hDB
            obtain ⟨hDa, hcop, hleX, hmod⟩ := mem_validTuples_iff.mp hDv
            have hadm_x : AdmissibleAll (D a) := (Finset.mem_filter.mp (hDa a)).2
            have hIcc_k : D a ∈ Finset.Icc (2 ^ (k a)) (2 ^ (k a + 1) - 1) :=
              (nat_log_two_eq_iff hadm_x.pos).mp (congrFun hbox a)
            have hrest_eq : ∏ c ∈ Rest, D c = P := by
              dsimp [P]
              refine Finset.prod_congr rfl fun c hc ↦ ?_
              have hne : c ≠ a := (Finset.mem_erase.mp hc).1
              have := congrFun hproj c
              simpa [projRest, hne] using this
            have hprod_all : ∏ c : Fin 16, D c = P * D a := by
              rw [prod_fin16_erase_one D a, hrest_eq]
            have hx_div : D a ≤ X / P :=
              (Nat.le_div_iff_mul_le hP_pos).mpr (by rw [mul_comm, ← hprod_all]; exact hleX)
            have hx_cop : Nat.Coprime (D a) P :=
              Nat.Coprime.prod_right fun c hc ↦ by
                have hne : c ≠ a := (Finset.mem_erase.mp hc).1
                have heq_c : D₀ c = D c := by
                  have := congrFun hproj c; simpa [projRest, hne] using this.symm
                rw [heq_c]
                exact hcop a c hne.symm
            have hx_zmod : (D a : ZMod 24) = r := by
              have hz := (mod24_eq_iff_zmod24_eq hh).mp hmod
              rw [hprod_all, Nat.cast_mul] at hz
              calc (D a : ZMod 24)
                  = ((P : ZMod 24) * (P : ZMod 24)) * (D a : ZMod 24) := by
                    rw [zmod24_mul_self_of_admissibleAll hadm_P, one_mul]
                _ = (P : ZMod 24) * ((P : ZMod 24) * (D a : ZMod 24)) := by ring
                _ = (h : ZMod 24) * (P : ZMod 24) := by rw [hz, mul_comm]
            exact Finset.mem_filter.mpr
              ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hIcc_k).1,
                le_min (Finset.mem_Icc.mp hIcc_k).2 hx_div⟩, hadm_x, hx_cop, hx_zmod⟩
          · intro D₁ hD₁ D₂ hD₂ hDa_eq
            obtain ⟨_, hp₁⟩ := Finset.mem_filter.mp hD₁
            obtain ⟨_, hp₂⟩ := Finset.mem_filter.mp hD₂
            funext c
            by_cases hca : c = a
            · rw [hca]; exact hDa_eq
            · have h₁ := congrFun hp₁ c
              have h₂ := congrFun hp₂ c
              simp only [projRest, Function.update_of_ne hca] at h₁ h₂
              exact h₁.trans h₂.symm
          · intro x hx
            obtain ⟨hx_Icc, hadm_x, hcop_x, hxr⟩ := Finset.mem_filter.mp hx
            obtain ⟨hxL, hxU⟩ := Finset.mem_Icc.mp hx_Icc
            let D := Function.update D₀ a x
            have hD_proj : projRest D = D₀ := by
              dsimp [projRest, D]
              rw [Function.update_idem]
              funext c
              by_cases hca : c = a
              · subst hca; simp [hD₀_a]
              · simp [hca]
            have hbox_D : boxOf D = k := by
              funext c
              by_cases hca : c = a
              · subst hca
                simp only [boxOf, D, Function.update_self]
                exact (nat_log_two_eq_iff hadm_x.pos).mpr
                  (Finset.mem_Icc.mpr ⟨hxL, hxU.trans (min_le_left _ _)⟩)
              · simp only [boxOf, D, Function.update_of_ne hca]
                have hc_mem := hD₀_pi c
                simp only [hca, ↓reduceIte, Finset.mem_filter] at hc_mem
                exact (nat_log_two_eq_iff hc_mem.2.pos).mpr hc_mem.1
            have hprod_D : ∏ c : Fin 16, D c = P * x := by
              rw [prod_fin16_erase_one D a]
              have hr_eq : ∏ c ∈ Rest, D c = P :=
                Finset.prod_congr rfl fun c hc ↦ by
                  simp [D, (Finset.mem_erase.mp hc).1]
              rw [hr_eq]
              simp [D]
            have hleX_D : ∏ c : Fin 16, D c ≤ X := by
              rw [hprod_D, mul_comm]
              exact (Nat.le_div_iff_mul_le hP_pos).mp (hxU.trans (min_le_right _ _))
            have hmod_D : (∏ c : Fin 16, D c) % 24 = h := by
              rw [mod24_eq_iff_zmod24_eq hh, hprod_D, Nat.cast_mul, hxr]
              dsimp [r]
              calc (P : ZMod 24) * ((h : ZMod 24) * (P : ZMod 24))
                  = (h : ZMod 24) * ((P : ZMod 24) * (P : ZMod 24)) := by ring
                _ = (h : ZMod 24) := by
                    rw [zmod24_mul_self_of_admissibleAll hadm_P, mul_one]
            have hDv : D ∈ validTuples h X := by
              rw [mem_validTuples_iff]
              refine ⟨fun c ↦ ?_, fun c₁ c₂ hne ↦ ?_, hleX_D, hmod_D⟩
              · have hadm_c : AdmissibleAll (D c) := by
                  by_cases hca : c = a
                  · subst hca; simpa [D] using hadm_x
                  · simpa [D, hca] using hadm₀ c
                have hle_c : D c ≤ X :=
                  le_trans (Nat.le_of_dvd (lt_of_lt_of_le Nat.zero_lt_one
                    (Finset.one_le_prod fun b _ ↦ by
                      by_cases hba : b = a
                      · subst hba; simpa [D] using hadm_x.pos
                      · simpa [D, hba] using (hadm₀ b).pos))
                    (Finset.dvd_prod_of_mem D (Finset.mem_univ c))) hleX_D
                exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hadm_c.pos, hle_c⟩, hadm_c⟩
              · by_cases h1 : c₁ = a
                · subst h1
                  have h2 : c₂ ∈ Rest := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ c₂⟩
                  simpa [D, hne.symm] using
                    hcop_x.coprime_dvd_right (Finset.dvd_prod_of_mem D₀ h2)
                · by_cases h2 : c₂ = a
                  · subst h2
                    have h1R : c₁ ∈ Rest := Finset.mem_erase.mpr ⟨h1, Finset.mem_univ c₁⟩
                    simpa [D, h1] using
                      (hcop_x.coprime_dvd_right (Finset.dvd_prod_of_mem D₀ h1R)).symm
                  · simpa [D, h1, h2] using hcop₀ c₁
                      (Finset.mem_erase.mpr ⟨h1, Finset.mem_univ c₁⟩) c₂
                      (Finset.mem_erase.mpr ⟨h2, Finset.mem_univ c₂⟩) hne
            have hDB : D ∈ caseB := by
              refine Finset.mem_filter.mpr ⟨hDv, ?_, ?_, ?_⟩
              · rw [activeSupp_eq_boxSupp hDv, hbox_D]
                exact (Finset.mem_filter.mp hk).2.1
              · rw [activeSupp_eq_boxSupp hDv, hbox_D]
                intro hall
                have hlt_a : x < 2 ^ cutK₂ X := by simpa [D] using hall a ha_link
                have hlog_lt := (lt_two_pow_iff_log_lt hadm_x.pos).mp hlt_a
                have hDx : D a = x := by simp [D]
                rw [← hDx] at hlog_lt
                have hka_eq : Nat.log 2 (D a) = k a := congrFun hbox_D a
                omega
              · rw [hbox_D]; exact hno_two
            exact ⟨D, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hDB, hbox_D⟩, hD_proj⟩,
              by simp [D]⟩
          · intro D hD
            obtain ⟨hDFk, hproj⟩ := Finset.mem_filter.mp hD
            obtain ⟨hDB, _⟩ := Finset.mem_filter.mp hDFk
            obtain ⟨hDv, _, _, _⟩ := Finset.mem_filter.mp hDB
            obtain ⟨hDa, _, _, hmod⟩ := mem_validTuples_iff.mp hDv
            have hadm_x : AdmissibleAll (D a) := (Finset.mem_filter.mp (hDa a)).2
            have hupd : D = Function.update D₀ a (D a) := by
              funext c
              by_cases hca : c = a
              · subst hca; simp
              · have hc := congrFun hproj c
                simpa [projRest, hca] using hc
            have hrest_eq : ∏ c ∈ Rest, D c = P := by
              dsimp [P]
              refine Finset.prod_congr rfl fun c hc ↦ ?_
              have hne : c ≠ a := (Finset.mem_erase.mp hc).1
              have := congrFun hproj c
              simpa [projRest, hne] using this
            have hprod_all : ∏ c : Fin 16, D c = P * D a := by
              rw [prod_fin16_erase_one D a, hrest_eq]
            have hxr : (D a : ZMod 24) = r := by
              have hz := (mod24_eq_iff_zmod24_eq hh).mp hmod
              rw [hprod_all, Nat.cast_mul] at hz
              calc (D a : ZMod 24)
                  = ((P : ZMod 24) * (P : ZMod 24)) * (D a : ZMod 24) := by
                    rw [zmod24_mul_self_of_admissibleAll hadm_P, one_mul]
                _ = (P : ZMod 24) * ((P : ZMod 24) * (D a : ZMod 24)) := by ring
                _ = (h : ZMod 24) * (P : ZMod 24) := by rw [hz, mul_comm]
            have hw_prod :
                (∏ c : Fin 16, ((4 : ℝ)⁻¹) ^ (D c).primeFactors.card) =
                  ((4 : ℝ)⁻¹) ^ P.primeFactors.card * ((4 : ℝ)⁻¹) ^ (D a).primeFactors.card := by
              rw [prod_fin16_erase_one (fun c ↦ ((4 : ℝ)⁻¹) ^ (D c).primeFactors.card) a]
              have hrw : (∏ c ∈ Rest, ((4 : ℝ)⁻¹) ^ (D c).primeFactors.card) =
                  ((4 : ℝ)⁻¹) ^ P.primeFactors.card := by
                rw [Finset.prod_pow_eq_pow_sum, homega_P]
                refine congrArg (((4 : ℝ)⁻¹) ^ ·) (Finset.sum_congr rfl fun c hc ↦ ?_)
                have hne : c ≠ a := (Finset.mem_erase.mp hc).1
                have := congrFun hproj c
                have hDc : D c = D₀ c := by simpa [projRest, hne] using this
                rw [hDc]
              rw [hrw]
            rw [hw_prod, hupd, pi3Term_update_one D₀ a r hadm₀ hadm_x hxr, ← hupd]
            ring
        -- Apply abs_sum_admissibleAll_jacobiSym_interval_le to Q
        let linkNhd := Finset.univ.filter (fun c : Fin 16 ↦ c ≠ a ∧ linkBit a c = 1)
        let Q := ∏ c ∈ linkNhd, D₀ c
        obtain ⟨hadm_Q, _⟩ := admissibleAll_prod_and_omega linkNhd D₀
          (fun c _ ↦ hadm₀ c)
          (fun c₁ hc₁ c₂ hc₂ hne ↦ hcop₀ c₁
            (Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hc₁).2.1, Finset.mem_univ _⟩) c₂
            (Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hc₂).2.1, Finset.mem_univ _⟩) hne)
        have hQ_ne1 : Q ≠ 1 := by
          have hc₀_mem : c₀ ∈ linkNhd :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ c₀, hc₀_ne_a, hlink_ac₀⟩
          have hc₀_pi := hD₀_pi c₀
          simp only [hc₀_ne_a, ↓reduceIte, Finset.mem_filter] at hc₀_pi
          have h2_le_Dc₀ : 2 ≤ D₀ c₀ := by
            have hpow : 2 ^ 1 ≤ 2 ^ (k c₀) :=
              Nat.pow_le_pow_right (by decide) (by omega)
            exact hpow.trans (Finset.mem_Icc.mp hc₀_pi.1).1
          have hDc₀_le_Q : D₀ c₀ ≤ Q :=
            Nat.le_of_dvd hadm_Q.pos (Finset.dvd_prod_of_mem D₀ hc₀_mem)
          omega
        have hQ_le : Q ≤ (2 ^ cutK₁ X) ^ 15 := by
          have hsub_rest : linkNhd ⊆ Rest := fun c hc ↦
            Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hc).2.1, Finset.mem_univ c⟩
          calc Q ≤ ∏ _c ∈ linkNhd, (2 ^ cutK₁ X) := by
                refine Finset.prod_le_prod fun c hc ↦ ?_
                obtain ⟨_, hne, hlc⟩ := Finset.mem_filter.mp hc
                have hc_pi := hD₀_pi c
                simp only [hne, ↓reduceIte, Finset.mem_filter] at hc_pi
                have hkc_lt : k c + 1 ≤ cutK₁ X := hsmall_linked c hlc
                calc D₀ c ≤ 2 ^ (k c + 1) - 1 := (Finset.mem_Icc.mp hc_pi.1).2
                  _ ≤ 2 ^ (k c + 1) := Nat.sub_le _ _
                  _ ≤ 2 ^ cutK₁ X := Nat.pow_le_pow_right (by decide) hkc_lt
            _ = (2 ^ cutK₁ X) ^ linkNhd.card := Finset.prod_const _
            _ ≤ (2 ^ cutK₁ X) ^ Rest.card :=
                Nat.pow_le_pow_right (Nat.one_le_pow _ _ (by decide))
                  (Finset.card_le_card hsub_rest)
            _ = (2 ^ cutK₁ X) ^ 15 := by simp [Rest]
        have hU_pos : 1 ≤ U := le_trans (Nat.one_le_pow _ _ (by decide)) hLU
        have hjac := hCJ Q P r L U hadm_Q.coprime_six
          (hadm_Q.not_isSquare_of_ne_one hQ_ne1) hP_pos hLU hU_pos
        -- Upper bounds on Q^{1/64} and U^{13/16}
        have hQ_rpow : (Q : ℝ) ^ ((1 : ℝ) / 64) ≤ 2 * (Real.log (X : ℝ)) ^ (150 : ℝ) := by
          have hQr : (Q : ℝ) ≤ (2 * (Real.log (X : ℝ)) ^ (640 : ℕ)) ^ (15 : ℕ) := by
            calc (Q : ℝ) ≤ (((2 ^ cutK₁ X) ^ 15 : ℕ) : ℝ) := by exact_mod_cast hQ_le
              _ = ((2 : ℝ) ^ cutK₁ X) ^ (15 : ℕ) := by push_cast; rfl
              _ ≤ (2 * (Real.log (X : ℝ)) ^ (640 : ℕ)) ^ (15 : ℕ) :=
                  pow_le_pow_left₀ (by positivity) hk1_le 15
          calc (Q : ℝ) ^ ((1 : ℝ) / 64)
              ≤ ((2 * (Real.log (X : ℝ)) ^ (640 : ℕ)) ^ (15 : ℕ)) ^ ((1 : ℝ) / 64) :=
                Real.rpow_le_rpow (Nat.cast_nonneg Q) hQr (by norm_num)
            _ = ((2 : ℝ) ^ (15 : ℕ) * ((Real.log (X : ℝ)) ^ (640 : ℕ)) ^ (15 : ℕ)) ^
                  ((1 : ℝ) / 64) := by rw [mul_pow]
            _ = ((2 : ℝ) ^ (15 : ℕ)) ^ ((1 : ℝ) / 64) *
                  (((Real.log (X : ℝ)) ^ (9600 : ℕ)) ^ ((1 : ℝ) / 64)) := by
                rw [← pow_mul, show 640 * 15 = 9600 by norm_num,
                  Real.mul_rpow (by positivity) (by positivity)]
            _ ≤ 2 * (Real.log (X : ℝ)) ^ (150 : ℝ) := by
                have h2_le : ((2 : ℝ) ^ (15 : ℕ)) ^ ((1 : ℝ) / 64) ≤ (2 : ℝ) ^ (1 : ℝ) := by
                  rw [← Real.rpow_natCast (2 : ℝ) 15, ← Real.rpow_mul (by norm_num)]
                  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
                rw [Real.rpow_one] at h2_le
                have hlog_eq : ((Real.log (X : ℝ)) ^ (9600 : ℕ)) ^ ((1 : ℝ) / 64) =
                    (Real.log (X : ℝ)) ^ (150 : ℝ) := by
                  rw [← Real.rpow_natCast (Real.log (X : ℝ)) 9600,
                    ← Real.rpow_mul hlogX_pos.le]
                  norm_num
                rw [hlog_eq]
                exact mul_le_mul_of_nonneg_right h2_le (by positivity)
        have hU_rpow : (U : ℝ) ^ ((13 : ℝ) / 16) ≤
            ((X : ℝ) / (P : ℝ)) * (Real.log (X : ℝ)) ^ (-(1200 : ℝ)) := by
          have hU_pos_r : (0 : ℝ) < (U : ℝ) := by positivity
          have hU_ge_log : (Real.log (X : ℝ)) ^ (6400 : ℕ) ≤ (U : ℝ) := by
            calc (Real.log (X : ℝ)) ^ (6400 : ℕ)
                ≤ (2 : ℝ) ^ cutK₂ X := hk2_ge
              _ ≤ (2 : ℝ) ^ (k a) :=
                  pow_le_pow_right₀ (by norm_num) hka_ge_k2
              _ = (L : ℝ) := by dsimp [L]; push_cast; rfl
              _ ≤ (U : ℝ) := by exact_mod_cast hLU
          have hU_le_XP : (U : ℝ) ≤ (X : ℝ) / (P : ℝ) := by
            have h1 : (U : ℝ) ≤ ((X / P : ℕ) : ℝ) := by exact_mod_cast min_le_right _ _
            refine h1.trans ?_
            rw [le_div_iff₀ (by positivity)]
            exact_mod_cast Nat.div_mul_le_self X P
          have hU_neg : (U : ℝ) ^ (-(3 : ℝ) / 16) ≤ (Real.log (X : ℝ)) ^ (-(1200 : ℝ)) := by
            rw [show -(3 : ℝ) / 16 = -((3 : ℝ) / 16) by ring,
              Real.rpow_neg hU_pos_r.le, Real.rpow_neg hlogX_pos.le]
            have hinv := inv_anti₀ (Real.rpow_pos_of_pos (by positivity) ((3 : ℝ) / 16))
              (Real.rpow_le_rpow (by positivity) hU_ge_log (by norm_num))
            refine hinv.trans_eq ?_
            rw [← Real.rpow_natCast (Real.log (X : ℝ)) 6400,
              ← Real.rpow_mul hlogX_pos.le]
            norm_num
          calc (U : ℝ) ^ ((13 : ℝ) / 16)
              = (U : ℝ) ^ ((1 : ℝ) + (-(3 : ℝ) / 16)) := by norm_num
            _ = (U : ℝ) * (U : ℝ) ^ (-(3 : ℝ) / 16) := by
                rw [Real.rpow_add hU_pos_r, Real.rpow_one]
            _ ≤ ((X : ℝ) / (P : ℝ)) * (Real.log (X : ℝ)) ^ (-(1200 : ℝ)) :=
                mul_le_mul hU_le_XP hU_neg (by positivity) (by positivity)
        rw [hbij_sum, abs_mul, abs_mul,
          abs_of_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ (4 : ℝ)⁻¹) _)]
        have hs1 : |signCaseB D₀ a r| ≤ 1 := abs_signCaseB_le_one D₀ a r
        have hpow_comb :
            ((4 : ℝ)⁻¹) ^ P.primeFactors.card * (2 : ℝ) ^ P.primeFactors.card =
              ((2 : ℝ)⁻¹) ^ P.primeFactors.card := by
          rw [← mul_pow]; norm_num
        have hlog_comb :
            (Real.log (X : ℝ)) ^ (150 : ℝ) * (Real.log (X : ℝ)) ^ (-(1200 : ℝ)) =
              (Real.log (X : ℝ)) ^ (-(1050 : ℝ)) := by
          rw [← Real.rpow_add hlogX_pos]; norm_num
        calc (((4 : ℝ)⁻¹) ^ P.primeFactors.card * |signCaseB D₀ a r|) * |∑ x ∈ S_x, _|
            ≤ (((4 : ℝ)⁻¹) ^ P.primeFactors.card * 1) *
                (C_J * (Q : ℝ) ^ ((1 : ℝ) / 64) *
                  ((2 : ℝ) ^ P.primeFactors.card) * (U : ℝ) ^ ((13 : ℝ) / 16)) := by
              refine mul_le_mul (mul_le_mul_of_nonneg_left hs1 (by positivity))
                hjac (abs_nonneg _) (by positivity)
          _ ≤ (((4 : ℝ)⁻¹) ^ P.primeFactors.card * (2 : ℝ) ^ P.primeFactors.card) *
                (C_J * (2 * (Real.log (X : ℝ)) ^ (150 : ℝ)) *
                  (((X : ℝ) / (P : ℝ)) * (Real.log (X : ℝ)) ^ (-(1200 : ℝ)))) := by
              have hmul_QU :
                  (Q : ℝ) ^ ((1 : ℝ) / 64) * (U : ℝ) ^ ((13 : ℝ) / 16) ≤
                    (2 * (Real.log (X : ℝ)) ^ (150 : ℝ)) *
                      (((X : ℝ) / (P : ℝ)) * (Real.log (X : ℝ)) ^ (-(1200 : ℝ))) :=
                mul_le_mul hQ_rpow hU_rpow (by positivity) (by positivity)
              have hnonneg : 0 ≤ (((4 : ℝ)⁻¹) ^ P.primeFactors.card *
                  (2 : ℝ) ^ P.primeFactors.card) * C_J := by positivity
              calc (((4 : ℝ)⁻¹) ^ P.primeFactors.card * 1) *
                    (C_J * (Q : ℝ) ^ ((1 : ℝ) / 64) *
                      ((2 : ℝ) ^ P.primeFactors.card) * (U : ℝ) ^ ((13 : ℝ) / 16))
                  = ((((4 : ℝ)⁻¹) ^ P.primeFactors.card * (2 : ℝ) ^ P.primeFactors.card) * C_J) *
                      ((Q : ℝ) ^ ((1 : ℝ) / 64) * (U : ℝ) ^ ((13 : ℝ) / 16)) := by ring
                _ ≤ ((((4 : ℝ)⁻¹) ^ P.primeFactors.card * (2 : ℝ) ^ P.primeFactors.card) * C_J) *
                      ((2 * (Real.log (X : ℝ)) ^ (150 : ℝ)) *
                        (((X : ℝ) / (P : ℝ)) * (Real.log (X : ℝ)) ^ (-(1200 : ℝ)))) :=
                    mul_le_mul_of_nonneg_left hmul_QU hnonneg
                _ = (((4 : ℝ)⁻¹) ^ P.primeFactors.card * (2 : ℝ) ^ P.primeFactors.card) *
                      (C_J * (2 * (Real.log (X : ℝ)) ^ (150 : ℝ)) *
                        (((X : ℝ) / (P : ℝ)) * (Real.log (X : ℝ)) ^ (-(1200 : ℝ)))) := by ring
          _ ≤ C_J * 8 * (X : ℝ) * (Real.log (X : ℝ)) ^ (-(1050 : ℝ)) *
                (((2 : ℝ)⁻¹) ^ P.primeFactors.card) / (P : ℝ) := by
              rw [hpow_comb]
              have : (((2 : ℝ)⁻¹) ^ P.primeFactors.card) *
                  (C_J * (2 * (Real.log (X : ℝ)) ^ (150 : ℝ)) *
                    (((X : ℝ) / (P : ℝ)) * (Real.log (X : ℝ)) ^ (-(1200 : ℝ)))) =
                  C_J * 2 * (X : ℝ) *
                    ((Real.log (X : ℝ)) ^ (150 : ℝ) * (Real.log (X : ℝ)) ^ (-(1200 : ℝ))) *
                    (((2 : ℝ)⁻¹) ^ P.primeFactors.card) / (P : ℝ) := by ring
              rw [this, hlog_comb]
              have hpos_rhs : 0 ≤ C_J * (X : ℝ) * (Real.log (X : ℝ)) ^ (-(1050 : ℝ)) *
                  (((2 : ℝ)⁻¹) ^ P.primeFactors.card) / (P : ℝ) := by positivity
              calc C_J * 2 * (X : ℝ) * (Real.log (X : ℝ)) ^ (-(1050 : ℝ)) *
                    (((2 : ℝ)⁻¹) ^ P.primeFactors.card) / (P : ℝ)
                  = 2 * (C_J * (X : ℝ) * (Real.log (X : ℝ)) ^ (-(1050 : ℝ)) *
                      (((2 : ℝ)⁻¹) ^ P.primeFactors.card) / (P : ℝ)) := by ring
                _ ≤ 8 * (C_J * (X : ℝ) * (Real.log (X : ℝ)) ^ (-(1050 : ℝ)) *
                      (((2 : ℝ)⁻¹) ^ P.primeFactors.card) / (P : ℝ)) := by linarith [hpos_rhs]
                _ = C_J * 8 * (X : ℝ) * (Real.log (X : ℝ)) ^ (-(1050 : ℝ)) *
                      (((2 : ℝ)⁻¹) ^ P.primeFactors.card) / (P : ℝ) := by ring
      · -- L > U: the fiber F_k.filter (projRest D = D₀) is empty!
        have hempty : F_k.filter (fun D ↦ projRest D = D₀) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro D hDFk hproj
          obtain ⟨hDB, hbox⟩ := Finset.mem_filter.mp hDFk
          obtain ⟨hDv, _, _, _⟩ := Finset.mem_filter.mp hDB
          obtain ⟨hDa, _, hleX, _⟩ := mem_validTuples_iff.mp hDv
          have hadm_x : AdmissibleAll (D a) := (Finset.mem_filter.mp (hDa a)).2
          have hIcc_k := (nat_log_two_eq_iff hadm_x.pos).mp (congrFun hbox a)
          have hrest_eq : ∏ c ∈ Rest, D c = P := by
            dsimp [P]
            refine Finset.prod_congr rfl fun c hc ↦ ?_
            have hne : c ≠ a := (Finset.mem_erase.mp hc).1
            have := congrFun hproj c
            simpa [projRest, hne] using this
          have hprod_all : ∏ c : Fin 16, D c = P * D a := by
            rw [prod_fin16_erase_one D a, hrest_eq]
          have hx_div : D a ≤ X / P :=
            (Nat.le_div_iff_mul_le hP_pos).mpr (by rw [mul_comm, ← hprod_all]; exact hleX)
          exact hLU (le_trans (Finset.mem_Icc.mp hIcc_k).1
            (le_min (Finset.mem_Icc.mp hIcc_k).2 hx_div))
        rw [hempty, Finset.sum_empty, abs_zero]
        positivity
    -- Sum over D₀ ∈ restTuples grouped by P = ∏ c ∈ Rest, D₀ c ∈ (Icc 1 X).filter Squarefree
    let P_sq := (Finset.Icc 1 X).filter Squarefree
    have hmaps_P : ∀ D₀ ∈ restTuples, (∏ c ∈ Rest, D₀ c) ∈ P_sq := by
      intro D₀ hD₀
      obtain ⟨hD₀_pi, hcop₀, hP_le_X⟩ := mem_restTuplesB_iff.mp hD₀
      have hadm_r : ∀ c ∈ Rest, AdmissibleAll (D₀ c) := fun c hc ↦ by
        have hne : c ≠ a := (Finset.mem_erase.mp hc).1
        have := hD₀_pi c
        simp only [hne, ↓reduceIte, Finset.mem_filter] at this
        exact this.2
      obtain ⟨hadm_P, _⟩ := admissibleAll_prod_and_omega Rest D₀ hadm_r hcop₀
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hadm_P.pos, hP_le_X⟩, hadm_P.1⟩
    have hsub_tf : ∀ P ∈ P_sq,
        restTuples.filter (fun D₀ ↦ ∏ c ∈ Rest, D₀ c = P) ⊆ tupleFiber Rest P := by
      intro P hP D₀ hD₀
      obtain ⟨hP_Icc, _⟩ := Finset.mem_filter.mp hP
      have hP0 : P ≠ 0 := by have := (Finset.mem_Icc.mp hP_Icc).1; omega
      obtain ⟨hD₀_rt, hprod⟩ := Finset.mem_filter.mp hD₀
      obtain ⟨hD₀_pi, _, _⟩ := mem_restTuplesB_iff.mp hD₀_rt
      rw [tupleFiber, Finset.mem_filter, Fintype.mem_piFinset]
      refine ⟨fun c ↦ ?_, hprod⟩
      by_cases hcR : c ∈ Rest
      · simp only [hcR, ↓reduceIte, Nat.mem_divisors]
        exact ⟨hprod ▸ Finset.dvd_prod_of_mem D₀ hcR, hP0⟩
      · simp only [hcR, ↓reduceIte]
        have hca : c = a := by
          by_contra hne; exact hcR (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ c⟩)
        subst hca
        simpa using hD₀_pi c
    have hsum_P :
        (∑ D₀ ∈ restTuples,
          (((2 : ℝ)⁻¹) ^ (∏ c ∈ Rest, D₀ c).primeFactors.card) /
            ((∏ c ∈ Rest, D₀ c : ℕ) : ℝ)) ≤
        ((2 : ℝ) ^ (8 : ℕ)) * (Real.log (X : ℝ)) ^ (8 : ℕ) := by
      rw [← Finset.sum_fiberwise_of_maps_to hmaps_P]
      calc (∑ P ∈ P_sq, ∑ D₀ ∈ restTuples.filter (fun D₀ ↦ ∏ c ∈ Rest, D₀ c = P),
              (((2 : ℝ)⁻¹) ^ (∏ c ∈ Rest, D₀ c).primeFactors.card) /
                ((∏ c ∈ Rest, D₀ c : ℕ) : ℝ))
          ≤ ∑ P ∈ P_sq, ((8 : ℝ) ^ P.primeFactors.card) / (P : ℝ) := by
            refine Finset.sum_le_sum fun P hP ↦ ?_
            obtain ⟨hP_Icc, hP_sq⟩ := Finset.mem_filter.mp hP
            have hP0 : P ≠ 0 := by have := (Finset.mem_Icc.mp hP_Icc).1; omega
            have hcongr :
                (∑ D₀ ∈ restTuples.filter (fun D₀ ↦ ∏ c ∈ Rest, D₀ c = P),
                  (((2 : ℝ)⁻¹) ^ (∏ c ∈ Rest, D₀ c).primeFactors.card) /
                    ((∏ c ∈ Rest, D₀ c : ℕ) : ℝ)) =
                ((restTuples.filter (fun D₀ ↦ ∏ c ∈ Rest, D₀ c = P)).card : ℝ) *
                  ((((2 : ℝ)⁻¹) ^ P.primeFactors.card) / (P : ℝ)) := by
              rw [Finset.sum_congr rfl (fun D₀ hD₀ ↦ by
                rw [(Finset.mem_filter.mp hD₀).2]),
                Finset.sum_const, nsmul_eq_mul]
            rw [hcongr]
            have hcard_le :
                (restTuples.filter (fun D₀ ↦ ∏ c ∈ Rest, D₀ c = P)).card ≤
                  15 ^ P.primeFactors.card := by
              calc (restTuples.filter (fun D₀ ↦ ∏ c ∈ Rest, D₀ c = P)).card
                  ≤ (tupleFiber Rest P).card := Finset.card_le_card (hsub_tf P hP)
                _ ≤ Rest.card ^ P.primeFactors.card :=
                    card_tupleFiber_le_pow_omega Rest hP_sq hP0
                _ = 15 ^ P.primeFactors.card := by simp [Rest]
            calc ((restTuples.filter (fun D₀ ↦ ∏ c ∈ Rest, D₀ c = P)).card : ℝ) *
                    ((((2 : ℝ)⁻¹) ^ P.primeFactors.card) / (P : ℝ))
                ≤ ((15 : ℝ) ^ P.primeFactors.card) *
                    ((((2 : ℝ)⁻¹) ^ P.primeFactors.card) / (P : ℝ)) := by
                  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                  exact_mod_cast hcard_le
              _ = (((15 * (2 : ℝ)⁻¹) ^ P.primeFactors.card)) / (P : ℝ) := by
                  rw [mul_pow]; ring
              _ ≤ ((8 : ℝ) ^ P.primeFactors.card) / (P : ℝ) := by
                  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg P)
                  exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
        _ ≤ (1 + Real.log (X : ℝ)) ^ 8 := sum_pow_omega_div_self_le_log_pow 8 (by omega)
        _ ≤ (2 * Real.log (X : ℝ)) ^ (8 : ℕ) :=
            pow_le_pow_left₀ (by positivity) (by linarith) 8
        _ = ((2 : ℝ) ^ (8 : ℕ)) * (Real.log (X : ℝ)) ^ (8 : ℕ) := mul_pow _ _ 8
    -- Combine inner D₀ bound with hsum_P
    rw [← Finset.sum_fiberwise_of_maps_to hmaps_rest]
    calc |∑ D₀ ∈ restTuples, ∑ D ∈ F_k.filter (fun D ↦ projRest D = D₀),
            (∏ a : Fin 16, ((4 : ℝ)⁻¹) ^ (D a).primeFactors.card) * pi3Term D|
        ≤ ∑ D₀ ∈ restTuples, |∑ D ∈ F_k.filter (fun D ↦ projRest D = D₀),
            (∏ a : Fin 16, ((4 : ℝ)⁻¹) ^ (D a).primeFactors.card) * pi3Term D| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ D₀ ∈ restTuples,
            (C_J * 8 * (X : ℝ) * (Real.log (X : ℝ)) ^ (-(1050 : ℝ)) *
              (((2 : ℝ)⁻¹) ^ (∏ c ∈ Rest, D₀ c).primeFactors.card) /
              ((∏ c ∈ Rest, D₀ c : ℕ) : ℝ)) :=
          Finset.sum_le_sum hinner_D0
      _ = (C_J * 8 * (X : ℝ) * (Real.log (X : ℝ)) ^ (-(1050 : ℝ))) *
            (∑ D₀ ∈ restTuples,
              (((2 : ℝ)⁻¹) ^ (∏ c ∈ Rest, D₀ c).primeFactors.card) /
                ((∏ c ∈ Rest, D₀ c : ℕ) : ℝ)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun D₀ _ ↦ by ring
      _ ≤ (C_J * 8 * (X : ℝ) * (Real.log (X : ℝ)) ^ (-(1050 : ℝ))) *
            (((2 : ℝ) ^ (8 : ℕ)) * (Real.log (X : ℝ)) ^ (8 : ℕ)) :=
          mul_le_mul_of_nonneg_left hsum_P (by positivity)
      _ = C_J * 8 * ((2 : ℝ) ^ (8 : ℕ)) * (X : ℝ) *
            ((Real.log (X : ℝ)) ^ (-(1050 : ℝ)) * (Real.log (X : ℝ)) ^ (8 : ℕ)) := by ring
      _ = C_J * 8 * ((2 : ℝ) ^ (8 : ℕ)) * (X : ℝ) * (Real.log (X : ℝ)) ^ (-(1042 : ℝ)) := by
          rw [← Real.rpow_natCast (Real.log (X : ℝ)) 8, ← Real.rpow_add hlogX_pos]
          norm_num
  -- Sum over all k ∈ boxesB (≤ 3^16 (log X)^{16} boxes)
  have hboxesB_card : (boxesB.card : ℝ) ≤ ((3 : ℝ) ^ (16 : ℕ)) * (Real.log (X : ℝ)) ^ (16 : ℕ) :=
    (by exact_mod_cast (Finset.card_filter_le (allBoxes X) _) :
      (boxesB.card : ℝ) ≤ ((allBoxes X).card : ℝ)).trans (card_allBoxes_le hX16)
  have hlog_exp_le :
      (Real.log (X : ℝ)) ^ (16 : ℕ) * (Real.log (X : ℝ)) ^ (-(1042 : ℝ)) ≤
        (Real.log (X : ℝ)) ^ (-(5 : ℝ) / 8) := by
    rw [← Real.rpow_natCast (Real.log (X : ℝ)) 16, ← Real.rpow_add hlogX_pos]
    exact Real.rpow_le_rpow_of_exponent_le hlogX_ge1 (by norm_num)
  rw [← Finset.sum_fiberwise_of_maps_to hmaps_box]
  calc |∑ k ∈ boxesB, ∑ D ∈ caseB.filter (fun D ↦ boxOf D = k),
          (∏ a : Fin 16, ((4 : ℝ)⁻¹) ^ (D a).primeFactors.card) * pi3Term D|
      ≤ ∑ k ∈ boxesB, |∑ D ∈ caseB.filter (fun D ↦ boxOf D = k),
          (∏ a : Fin 16, ((4 : ℝ)⁻¹) ^ (D a).primeFactors.card) * pi3Term D| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k ∈ boxesB,
          (C_J * 8 * ((2 : ℝ) ^ (8 : ℕ)) * (X : ℝ) * (Real.log (X : ℝ)) ^ (-(1042 : ℝ))) :=
        Finset.sum_le_sum hper_box
    _ = (boxesB.card : ℝ) *
          (C_J * 8 * ((2 : ℝ) ^ (8 : ℕ)) * (X : ℝ) * (Real.log (X : ℝ)) ^ (-(1042 : ℝ))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (((3 : ℝ) ^ (16 : ℕ)) * (Real.log (X : ℝ)) ^ (16 : ℕ)) *
          (C_J * 8 * ((2 : ℝ) ^ (8 : ℕ)) * (X : ℝ) * (Real.log (X : ℝ)) ^ (-(1042 : ℝ))) :=
        mul_le_mul_of_nonneg_right hboxesB_card (by positivity)
    _ = C_B * (X : ℝ) *
          ((Real.log (X : ℝ)) ^ (16 : ℕ) * (Real.log (X : ℝ)) ^ (-(1042 : ℝ))) := by
        dsimp [C_B]; ring
    _ ≤ C_B * (X : ℝ) * (Real.log (X : ℝ)) ^ (-(5 : ℝ) / 8) :=
        mul_le_mul_of_nonneg_left hlog_exp_le (by positivity)

/-! ### Two-Variable `pi3Term` Factorization and Case A Cauchy–Schwarz Bound -/

private theorem finset_sum_mul_sq_le {ι : Type*} (s : Finset ι) (u v : ι → ℝ) :
    (∑ i ∈ s, u i * v i) ^ 2 ≤ (∑ i ∈ s, u i ^ 2) * (∑ i ∈ s, v i ^ 2) := by
  have hnn : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, (u i * v j - u j * v i) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hexp :
      (∑ i ∈ s, ∑ j ∈ s, (u i * v j - u j * v i) ^ 2) =
        2 * (∑ i ∈ s, u i ^ 2) * (∑ j ∈ s, v j ^ 2) -
          2 * (∑ i ∈ s, u i * v i) ^ 2 := by
    have hinner : ∀ i ∈ s,
        (∑ j ∈ s, (u i * v j - u j * v i) ^ 2) =
          u i ^ 2 * (∑ j ∈ s, v j ^ 2) -
            2 * (u i * v i) * (∑ j ∈ s, u j * v j) +
            v i ^ 2 * (∑ j ∈ s, u j ^ 2) := by
      intro i _
      have hrew : ∀ j ∈ s,
          (u i * v j - u j * v i) ^ 2 =
            u i ^ 2 * v j ^ 2 - 2 * (u i * v i) * (u j * v j) + v i ^ 2 * u j ^ 2 :=
        fun _ _ ↦ by ring
      rw [Finset.sum_congr rfl hrew, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
    rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum]
    ring
  linarith

private theorem sqrt_add_le_sqrt_add_sqrt {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := by
  rw [← Real.sqrt_sq (by positivity : 0 ≤ Real.sqrt a + Real.sqrt b)]
  refine Real.sqrt_le_sqrt ?_
  have hsq : (Real.sqrt a + Real.sqrt b) ^ 2 =
      Real.sqrt a ^ 2 + Real.sqrt b ^ 2 + 2 * Real.sqrt a * Real.sqrt b := by ring
  rw [hsq, Real.sq_sqrt ha, Real.sq_sqrt hb]
  have : 0 ≤ 2 * Real.sqrt a * Real.sqrt b := by positivity
  linarith

private def signRestA (D₀ : Fin 16 → ℕ) (a b : Fin 16) : ℝ :=
  (∏ c ∈ ((Finset.univ.erase a).erase b).filter (fun c : Fin 16 ↦ threeExp c = 1),
    (jacobiSym 3 (D₀ c) : ℝ)) *
  (∏ q ∈ (Finset.univ ×ˢ Finset.univ : Finset (Fin 16 × Fin 16)).filter
      (fun q ↦ (q.1 < q.2 ∧ linkBit q.1 q.2 = 1) ∧
        ¬(q.1 = a ∨ q.2 = a) ∧ ¬(q.1 = b ∨ q.2 = b)),
    (jacobiSym (D₀ q.1 : ℤ) (D₀ q.2) : ℝ))

private def alphaCaseA (D₀ : Fin 16 → ℕ) (a b : Fin 16) (x : ℕ) : ℝ :=
  (if threeExp a = 1 then (jacobiSym 3 x : ℝ) else 1) *
  (∏ q ∈ (Finset.univ ×ˢ Finset.univ : Finset (Fin 16 × Fin 16)).filter
      (fun q ↦ (q.1 < q.2 ∧ linkBit q.1 q.2 = 1) ∧
        (q.1 = a ∨ q.2 = a) ∧ ¬(q.1 = b ∨ q.2 = b)),
    (jacobiSym ((Function.update D₀ a x) q.1 : ℤ) ((Function.update D₀ a x) q.2) : ℝ))

private def betaCaseA (D₀ : Fin 16 → ℕ) (a b : Fin 16) (y : ℕ) : ℝ :=
  (if threeExp b = 1 then (jacobiSym 3 y : ℝ) else 1) *
  (∏ q ∈ (Finset.univ ×ˢ Finset.univ : Finset (Fin 16 × Fin 16)).filter
      (fun q ↦ (q.1 < q.2 ∧ linkBit q.1 q.2 = 1) ∧
        ¬(q.1 = a ∨ q.2 = a) ∧ (q.1 = b ∨ q.2 = b)),
    (jacobiSym ((Function.update D₀ b y) q.1 : ℤ) ((Function.update D₀ b y) q.2) : ℝ))

private theorem abs_signRestA_le_one (D₀ : Fin 16 → ℕ) (a b : Fin 16) :
    |signRestA D₀ a b| ≤ 1 := by
  unfold signRestA; rw [abs_mul]
  have h1 : |∏ c ∈ ((Finset.univ.erase a).erase b).filter (fun c : Fin 16 ↦ threeExp c = 1),
      (jacobiSym 3 (D₀ c) : ℝ)| ≤ 1 :=
    abs_prod_jacobi_le_one _ _ fun c _ ↦ by
      rcases jacobiSym.trichotomy 3 (D₀ c) with h | h | h <;> simp [h]
  have h2 : |∏ q ∈ (Finset.univ ×ˢ Finset.univ : Finset (Fin 16 × Fin 16)).filter
      (fun q ↦ (q.1 < q.2 ∧ linkBit q.1 q.2 = 1) ∧
        ¬(q.1 = a ∨ q.2 = a) ∧ ¬(q.1 = b ∨ q.2 = b)),
      (jacobiSym (D₀ q.1 : ℤ) (D₀ q.2) : ℝ)| ≤ 1 :=
    abs_prod_jacobi_le_one _ _ fun q _ ↦ by
      rcases jacobiSym.trichotomy (D₀ q.1 : ℤ) (D₀ q.2) with h | h | h <;> simp [h]
  calc _ ≤ 1 * 1 := mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
    _ = 1 := mul_one 1

private theorem abs_alphaCaseA_le_one (D₀ : Fin 16 → ℕ) (a b : Fin 16) (x : ℕ) :
    |alphaCaseA D₀ a b x| ≤ 1 := by
  unfold alphaCaseA; rw [abs_mul]
  have h1 : |if threeExp a = 1 then (jacobiSym 3 x : ℝ) else 1| ≤ 1 := by
    split_ifs
    · rcases jacobiSym.trichotomy 3 x with h | h | h <;> simp [h]
    · norm_num
  have h2 : |∏ q ∈ (Finset.univ ×ˢ Finset.univ : Finset (Fin 16 × Fin 16)).filter
      (fun q ↦ (q.1 < q.2 ∧ linkBit q.1 q.2 = 1) ∧
        (q.1 = a ∨ q.2 = a) ∧ ¬(q.1 = b ∨ q.2 = b)),
      (jacobiSym ((Function.update D₀ a x) q.1 : ℤ) ((Function.update D₀ a x) q.2) : ℝ)| ≤ 1 :=
    abs_prod_jacobi_le_one _ _ fun q _ ↦ by
      rcases jacobiSym.trichotomy ((Function.update D₀ a x) q.1 : ℤ)
        ((Function.update D₀ a x) q.2) with h | h | h <;> simp [h]
  calc _ ≤ 1 * 1 := mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
    _ = 1 := mul_one 1

private theorem abs_betaCaseA_le_one (D₀ : Fin 16 → ℕ) (a b : Fin 16) (y : ℕ) :
    |betaCaseA D₀ a b y| ≤ 1 := by
  unfold betaCaseA; rw [abs_mul]
  have h1 : |if threeExp b = 1 then (jacobiSym 3 y : ℝ) else 1| ≤ 1 := by
    split_ifs
    · rcases jacobiSym.trichotomy 3 y with h | h | h <;> simp [h]
    · norm_num
  have h2 : |∏ q ∈ (Finset.univ ×ˢ Finset.univ : Finset (Fin 16 × Fin 16)).filter
      (fun q ↦ (q.1 < q.2 ∧ linkBit q.1 q.2 = 1) ∧
        ¬(q.1 = a ∨ q.2 = a) ∧ (q.1 = b ∨ q.2 = b)),
      (jacobiSym ((Function.update D₀ b y) q.1 : ℤ) ((Function.update D₀ b y) q.2) : ℝ)| ≤ 1 :=
    abs_prod_jacobi_le_one _ _ fun q _ ↦ by
      rcases jacobiSym.trichotomy ((Function.update D₀ b y) q.1 : ℤ)
        ((Function.update D₀ b y) q.2) with h | h | h <;> simp [h]
  calc _ ≤ 1 * 1 := mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
    _ = 1 := mul_one 1

private theorem pi3Term_update_two (D₀ : Fin 16 → ℕ) {a b : Fin 16}
    (hab : a ≠ b) (hlink : linkBit a b = 1) {x y : ℕ}
    (hx : AdmissibleAll x) (hy : AdmissibleAll y) :
    pi3Term (Function.update (Function.update D₀ a x) b y) =
      signRestA D₀ a b * alphaCaseA D₀ a b x * betaCaseA D₀ a b y *
        (jacobiSym (x : ℤ) y : ℝ) := by
  let D := Function.update (Function.update D₀ a x) b y
  -- Factor first product (threeExp c = 1)
  have hfirst :
      (∏ c ∈ Finset.univ.filter (fun c : Fin 16 ↦ threeExp c = 1), (jacobiSym 3 (D c) : ℝ)) =
        (∏ c ∈ ((Finset.univ.erase a).erase b).filter (fun c : Fin 16 ↦ threeExp c = 1),
          (jacobiSym 3 (D₀ c) : ℝ)) *
        (if threeExp a = 1 then (jacobiSym 3 x : ℝ) else 1) *
        (if threeExp b = 1 then (jacobiSym 3 y : ℝ) else 1) := by
    let S3 := Finset.univ.filter (fun c : Fin 16 ↦ threeExp c = 1)
    rw [← Finset.prod_filter_mul_prod_filter_not S3 (fun c ↦ c ≠ b)]
    have hSb : (∏ c ∈ S3.filter (fun c ↦ ¬c ≠ b), (jacobiSym 3 (D c) : ℝ)) =
        if threeExp b = 1 then (jacobiSym 3 y : ℝ) else 1 := by
      by_cases h3b : threeExp b = 1
      · have hset : S3.filter (fun c ↦ ¬c ≠ b) = {b} := by
          ext c; simp only [S3, Finset.mem_filter, Finset.mem_univ, true_and, not_not,
            Finset.mem_singleton]
          exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ h3b, h⟩⟩
        rw [hset, Finset.prod_singleton]; simp [D, h3b]
      · have hset : S3.filter (fun c ↦ ¬c ≠ b) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro c hc hnb; rw [not_not] at hnb; subst hnb
          exact h3b (Finset.mem_filter.mp hc).2
        rw [hset, Finset.prod_empty]; simp [h3b]
    rw [hSb]
    congr 1
    let S3' := S3.filter (fun c ↦ c ≠ b)
    rw [← Finset.prod_filter_mul_prod_filter_not S3' (fun c ↦ c ≠ a)]
    have hSa : (∏ c ∈ S3'.filter (fun c ↦ ¬c ≠ a), (jacobiSym 3 (D c) : ℝ)) =
        if threeExp a = 1 then (jacobiSym 3 x : ℝ) else 1 := by
      by_cases h3a : threeExp a = 1
      · have hset : S3'.filter (fun c ↦ ¬c ≠ a) = {a} := by
          ext c; simp only [S3', S3, Finset.mem_filter, Finset.mem_univ, true_and, not_not,
            Finset.mem_singleton]
          exact ⟨fun h ↦ h.2, fun h ↦ ⟨⟨h ▸ h3a, h ▸ hab⟩, h⟩⟩
        rw [hset, Finset.prod_singleton]
        simp [D, hab, h3a]
      · have hset : S3'.filter (fun c ↦ ¬c ≠ a) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro c hc hna; rw [not_not] at hna; subst hna
          exact h3a (Finset.mem_filter.mp (Finset.mem_filter.mp hc).1).2
        rw [hset, Finset.prod_empty]; simp [h3a]
    rw [hSa]
    congr 1
    have hsetR : S3'.filter (fun c ↦ c ≠ a) =
        ((Finset.univ.erase a).erase b).filter (fun c : Fin 16 ↦ threeExp c = 1) := by
      ext c; simp [S3', S3, Finset.mem_erase]; tauto
    rw [hsetR]
    refine Finset.prod_congr rfl fun c hc ↦ ?_
    have hc_er := (Finset.mem_filter.mp hc).1
    have hcb : c ≠ b := (Finset.mem_erase.mp hc_er).1
    have hca : c ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hc_er).2).1
    simp [D, hcb, hca]
  -- Factor second product (linked pairs) by 2×2 split on touching a / touching b
  let E := (Finset.univ ×ˢ Finset.univ : Finset (Fin 16 × Fin 16)).filter
    (fun q ↦ q.1 < q.2 ∧ linkBit q.1 q.2 = 1)
  have hsecond :
      (∏ q ∈ E, (jacobiSym (D q.1 : ℤ) (D q.2) : ℝ)) =
        (∏ q ∈ (Finset.univ ×ˢ Finset.univ : Finset (Fin 16 × Fin 16)).filter
            (fun q ↦ (q.1 < q.2 ∧ linkBit q.1 q.2 = 1) ∧
              ¬(q.1 = a ∨ q.2 = a) ∧ ¬(q.1 = b ∨ q.2 = b)),
          (jacobiSym (D₀ q.1 : ℤ) (D₀ q.2) : ℝ)) *
        (∏ q ∈ (Finset.univ ×ˢ Finset.univ : Finset (Fin 16 × Fin 16)).filter
            (fun q ↦ (q.1 < q.2 ∧ linkBit q.1 q.2 = 1) ∧
              (q.1 = a ∨ q.2 = a) ∧ ¬(q.1 = b ∨ q.2 = b)),
          (jacobiSym ((Function.update D₀ a x) q.1 : ℤ)
            ((Function.update D₀ a x) q.2) : ℝ)) *
        (∏ q ∈ (Finset.univ ×ˢ Finset.univ : Finset (Fin 16 × Fin 16)).filter
            (fun q ↦ (q.1 < q.2 ∧ linkBit q.1 q.2 = 1) ∧
              ¬(q.1 = a ∨ q.2 = a) ∧ (q.1 = b ∨ q.2 = b)),
          (jacobiSym ((Function.update D₀ b y) q.1 : ℤ)
            ((Function.update D₀ b y) q.2) : ℝ)) *
        (jacobiSym (x : ℤ) y : ℝ) := by
    rw [← Finset.prod_filter_mul_prod_filter_not E (fun q ↦ ¬(q.1 = b ∨ q.2 = b))]
    let E_nb := E.filter (fun q ↦ ¬(q.1 = b ∨ q.2 = b))
    let E_b := E.filter (fun q ↦ ¬¬(q.1 = b ∨ q.2 = b))
    change (∏ q ∈ E_nb, (jacobiSym (D q.1 : ℤ) (D q.2) : ℝ)) *
        (∏ q ∈ E_b, (jacobiSym (D q.1 : ℤ) (D q.2) : ℝ)) = _
    rw [← Finset.prod_filter_mul_prod_filter_not E_nb (fun q ↦ ¬(q.1 = a ∨ q.2 = a)),
      ← Finset.prod_filter_mul_prod_filter_not E_b (fun q ↦ ¬(q.1 = a ∨ q.2 = a))]
    have h00 :
        (∏ q ∈ E_nb.filter (fun q ↦ ¬(q.1 = a ∨ q.2 = a)),
          (jacobiSym (D q.1 : ℤ) (D q.2) : ℝ)) =
        (∏ q ∈ (Finset.univ ×ˢ Finset.univ : Finset (Fin 16 × Fin 16)).filter
            (fun q ↦ (q.1 < q.2 ∧ linkBit q.1 q.2 = 1) ∧
              ¬(q.1 = a ∨ q.2 = a) ∧ ¬(q.1 = b ∨ q.2 = b)),
          (jacobiSym (D₀ q.1 : ℤ) (D₀ q.2) : ℝ)) := by
      have hset : E_nb.filter (fun q ↦ ¬(q.1 = a ∨ q.2 = a)) =
          (Finset.univ ×ˢ Finset.univ : Finset (Fin 16 × Fin 16)).filter
            (fun q ↦ (q.1 < q.2 ∧ linkBit q.1 q.2 = 1) ∧
              ¬(q.1 = a ∨ q.2 = a) ∧ ¬(q.1 = b ∨ q.2 = b)) := by
        ext q; simp [E_nb, E]; tauto
      rw [hset]
      refine Finset.prod_congr rfl fun q hq ↦ ?_
      obtain ⟨_, _, hna, hnb⟩ := Finset.mem_filter.mp hq
      push Not at hna hnb
      simp [D, hna.1, hna.2, hnb.1, hnb.2]
    have h10 :
        (∏ q ∈ E_nb.filter (fun q ↦ ¬¬(q.1 = a ∨ q.2 = a)),
          (jacobiSym (D q.1 : ℤ) (D q.2) : ℝ)) =
        (∏ q ∈ (Finset.univ ×ˢ Finset.univ : Finset (Fin 16 × Fin 16)).filter
            (fun q ↦ (q.1 < q.2 ∧ linkBit q.1 q.2 = 1) ∧
              (q.1 = a ∨ q.2 = a) ∧ ¬(q.1 = b ∨ q.2 = b)),
          (jacobiSym ((Function.update D₀ a x) q.1 : ℤ)
            ((Function.update D₀ a x) q.2) : ℝ)) := by
      have hset : E_nb.filter (fun q ↦ ¬¬(q.1 = a ∨ q.2 = a)) =
          (Finset.univ ×ˢ Finset.univ : Finset (Fin 16 × Fin 16)).filter
            (fun q ↦ (q.1 < q.2 ∧ linkBit q.1 q.2 = 1) ∧
              (q.1 = a ∨ q.2 = a) ∧ ¬(q.1 = b ∨ q.2 = b)) := by
        ext q; simp [E_nb, E]; tauto
      rw [hset]
      refine Finset.prod_congr rfl fun q hq ↦ ?_
      obtain ⟨_, _, _, hnb⟩ := Finset.mem_filter.mp hq
      push Not at hnb
      simp [D, hnb.1, hnb.2]
    have h01 :
        (∏ q ∈ E_b.filter (fun q ↦ ¬(q.1 = a ∨ q.2 = a)),
          (jacobiSym (D q.1 : ℤ) (D q.2) : ℝ)) =
        (∏ q ∈ (Finset.univ ×ˢ Finset.univ : Finset (Fin 16 × Fin 16)).filter
            (fun q ↦ (q.1 < q.2 ∧ linkBit q.1 q.2 = 1) ∧
              ¬(q.1 = a ∨ q.2 = a) ∧ (q.1 = b ∨ q.2 = b)),
          (jacobiSym ((Function.update D₀ b y) q.1 : ℤ)
            ((Function.update D₀ b y) q.2) : ℝ)) := by
      have hset : E_b.filter (fun q ↦ ¬(q.1 = a ∨ q.2 = a)) =
          (Finset.univ ×ˢ Finset.univ : Finset (Fin 16 × Fin 16)).filter
            (fun q ↦ (q.1 < q.2 ∧ linkBit q.1 q.2 = 1) ∧
              ¬(q.1 = a ∨ q.2 = a) ∧ (q.1 = b ∨ q.2 = b)) := by
        ext q; simp [E_b, E]; tauto
      rw [hset]
      refine Finset.prod_congr rfl fun q hq ↦ ?_
      obtain ⟨_, _, hna, _⟩ := Finset.mem_filter.mp hq
      push Not at hna
      have h1 : D q.1 = Function.update D₀ b y q.1 := by
        by_cases hq1b : q.1 = b
        · subst hq1b; simp [D]
        · simp [D, hq1b, hna.1]
      have h2 : D q.2 = Function.update D₀ b y q.2 := by
        by_cases hq2b : q.2 = b
        · subst hq2b; simp [D]
        · simp [D, hq2b, hna.2]
      rw [h1, h2]
    have h11 :
        (∏ q ∈ E_b.filter (fun q ↦ ¬¬(q.1 = a ∨ q.2 = a)),
          (jacobiSym (D q.1 : ℤ) (D q.2) : ℝ)) =
        (jacobiSym (x : ℤ) y : ℝ) := by
      rcases lt_or_gt_of_ne hab with hlt_ab | hgt_ab
      · have hset : E_b.filter (fun q ↦ ¬¬(q.1 = a ∨ q.2 = a)) = {(a, b)} := by
          ext q
          simp only [E_b, E, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
            true_and, not_not, Finset.mem_singleton]
          constructor
          · rintro ⟨⟨⟨hqlt, _⟩, hb_or⟩, ha_or⟩
            rcases ha_or with h1 | h2 <;> rcases hb_or with h3 | h4
            · exfalso; rw [h1] at h3; exact hab h3
            · exact Prod.ext h1 h4
            · exfalso; rw [h3, h2] at hqlt; exact lt_asymm hlt_ab hqlt
            · exfalso; rw [h2] at h4; exact hab h4
          · rintro rfl
            exact ⟨⟨⟨hlt_ab, hlink⟩, Or.inr rfl⟩, Or.inl rfl⟩
        rw [hset, Finset.prod_singleton]
        simp [D, hab]
      · have hset : E_b.filter (fun q ↦ ¬¬(q.1 = a ∨ q.2 = a)) = {(b, a)} := by
          ext q
          simp only [E_b, E, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
            true_and, not_not, Finset.mem_singleton]
          constructor
          · rintro ⟨⟨⟨hqlt, _⟩, hb_or⟩, ha_or⟩
            rcases ha_or with h1 | h2 <;> rcases hb_or with h3 | h4
            · exfalso; rw [h1] at h3; exact hab h3
            · exfalso; rw [h1, h4] at hqlt; exact lt_asymm hgt_ab hqlt
            · exact Prod.ext h3 h2
            · exfalso; rw [h2] at h4; exact hab h4
          · rintro rfl
            exact ⟨⟨⟨hgt_ab, by rwa [linkBit_comm]⟩, Or.inl rfl⟩, Or.inr rfl⟩
        rw [hset, Finset.prod_singleton]
        simp only [D, Function.update_self, Function.update_of_ne hab]
        rw [jacobiSym_comm_of_admissibleAll hy hx]
    rw [h00, h10, h01, h11]
    ring
  unfold pi3Term signRestA alphaCaseA betaCaseA
  change (∏ c ∈ Finset.univ.filter (fun c : Fin 16 ↦ threeExp c = 1), (jacobiSym 3 (D c) : ℝ)) *
      (∏ q ∈ E, (jacobiSym (D q.1 : ℤ) (D q.2) : ℝ)) = _
  rw [hfirst, hsecond]
  ring

/-- Uniform sub-interval `[2^k + u Δ, 2^k + (u + 1) Δ - 1]`. -/
private def subInt (kj Δ u : ℕ) : Finset ℕ :=
  Finset.Icc (2 ^ kj + u * Δ) (2 ^ kj + (u + 1) * Δ - 1)

private theorem mem_subInt_iff_div {kj M Δ x u : ℕ} (hΔ : 1 ≤ Δ) (hMΔ : M * Δ = 2 ^ kj)
    (hx : x ∈ Finset.Icc (2 ^ kj) (2 ^ (kj + 1) - 1)) :
    (u ∈ Finset.range M ∧ x ∈ subInt kj Δ u) ↔ (x - 2 ^ kj) / Δ = u := by
  obtain ⟨hx1, hx2⟩ := Finset.mem_Icc.mp hx
  have hkpos : 1 ≤ 2 ^ kj := Nat.one_le_pow _ _ (by decide)
  have hlt_MΔ : x - 2 ^ kj < M * Δ := by
    have h2k : 2 ^ (kj + 1) = 2 ^ kj + M * Δ := by rw [pow_succ, hMΔ]; ring
    rw [h2k] at hx2
    generalize M * Δ = md at hx2 ⊢
    omega
  constructor
  · rintro ⟨_, hsub⟩
    obtain ⟨hs1, hs2⟩ := Finset.mem_Icc.mp hsub
    have hge : u * Δ ≤ x - 2 ^ kj := by omega
    have hlt : x - 2 ^ kj < (u + 1) * Δ := by
      have hkpos : 1 ≤ 2 ^ kj := Nat.one_le_pow _ _ (by decide)
      rw [show (u + 1) * Δ = u * Δ + Δ by ring] at hs2 ⊢
      omega
    have h1 : u ≤ (x - 2 ^ kj) / Δ := (Nat.le_div_iff_mul_le hΔ).mpr hge
    have h2 : (x - 2 ^ kj) / Δ < u + 1 := (Nat.div_lt_iff_lt_mul hΔ).mpr hlt
    omega
  · rintro rfl
    unfold subInt
    have hkpos : 1 ≤ 2 ^ kj := Nat.one_le_pow _ _ (by decide)
    have hu_lt : (x - 2 ^ kj) / Δ < M := (Nat.div_lt_iff_lt_mul hΔ).mpr hlt_MΔ
    refine ⟨Finset.mem_range.mpr hu_lt, Finset.mem_Icc.mpr ⟨?_, ?_⟩⟩
    · have hmul : ((x - 2 ^ kj) / Δ) * Δ ≤ x - 2 ^ kj := Nat.div_mul_le_self _ _
      generalize ((x - 2 ^ kj) / Δ) * Δ = qd at hmul ⊢
      omega
    · have hlt : x - 2 ^ kj < ((x - 2 ^ kj) / Δ + 1) * Δ := by
        rw [mul_comm]; exact Nat.lt_mul_div_succ _ hΔ
      rw [show ((x - 2 ^ kj) / Δ + 1) * Δ = ((x - 2 ^ kj) / Δ) * Δ + Δ by ring] at hlt ⊢
      generalize ((x - 2 ^ kj) / Δ) * Δ = qd at hlt ⊢
      omega

private theorem card_subInt (kj Δ u : ℕ) (hΔ : 1 ≤ Δ) :
    (subInt kj Δ u).card = Δ := by
  unfold subInt
  have hkpos : 1 ≤ 2 ^ kj := Nat.one_le_pow _ _ (by decide)
  rw [Nat.card_Icc, show (u + 1) * Δ = u * Δ + Δ by ring]
  omega

private def r4ZMod24 : Finset (ZMod 24) := {1, 5, 13, 17}

private theorem card_r4ZMod24 : r4ZMod24.card = 4 := by decide

private theorem mul_self_of_mem_r4ZMod24 {r : ZMod 24} (hr : r ∈ r4ZMod24) : r * r = 1 := by
  simp only [r4ZMod24, Finset.mem_insert, Finset.mem_singleton] at hr
  rcases hr with rfl | rfl | rfl | rfl <;> decide

private theorem natCast_mem_r4ZMod24_of_admissibleAll {n : ℕ} (hn : AdmissibleAll n) :
    (n : ZMod 24) ∈ r4ZMod24 := by
  have hm := hn.mod24_mem
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
  have hn_eq : (n : ZMod 24) = ((n % 24 : ℕ) : ZMod 24) := by
    apply ZMod.val_injective
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_mod]
  rw [hn_eq]
  rcases hm with h1 | h5 | h13 | h17 <;> [rw [h1]; rw [h5]; rw [h13]; rw [h17]] <;> decide

attribute [irreducible] r4ZMod24

private def restFin16 (a b : Fin 16) : Finset (Fin 16) :=
  ((Finset.univ : Finset (Fin 16)).erase a).erase b

private theorem mem_restFin16_iff {a b c : Fin 16} :
    c ∈ restFin16 a b ↔ c ≠ a ∧ c ≠ b := by
  simp [restFin16, and_comm]

private theorem card_restFin16 {a b : Fin 16} (hab : a ≠ b) :
    (restFin16 a b).card = 14 := by
  unfold restFin16
  have hb_in : b ∈ (Finset.univ : Finset (Fin 16)).erase a :=
    Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
  rw [Finset.card_erase_of_mem hb_in, Finset.card_erase_of_mem (Finset.mem_univ a)]
  simp

private theorem prod_fin16_eq_prod_restFin16 {M : Type*} [CommMonoid M]
    (f : Fin 16 → M) {a b : Fin 16} (hab : a ≠ b) :
    ∏ c : Fin 16, f c = (∏ c ∈ restFin16 a b, f c) * f b * f a := by
  unfold restFin16
  exact prod_fin16_erase_two f hab

attribute [irreducible] restFin16

/-- **Case A Bound**: across all active dyadic boxes `k` satisfying `hasTwoMidLinked X k`,
the large-linked sum is `O(X (log X)^{-5/8})`. -/
private noncomputable def restTuplesA (X : ℕ) (k : Fin 16 → ℕ) (a b : Fin 16) :
    Finset (Fin 16 → ℕ) :=
  (Fintype.piFinset fun c : Fin 16 ↦
    if c = a ∨ c = b then ({1} : Finset ℕ)
    else (Finset.Icc (2 ^ (k c)) (2 ^ (k c + 1) - 1)).filter AdmissibleAll).filter
    (fun D₀ ↦ (∀ c₁ ∈ restFin16 a b, ∀ c₂ ∈ restFin16 a b,
          c₁ ≠ c₂ → Nat.Coprime (D₀ c₁) (D₀ c₂)) ∧
      ∏ c ∈ restFin16 a b, D₀ c ≤ X)

private theorem mem_restTuplesA_iff {X : ℕ} {k : Fin 16 → ℕ} {a b : Fin 16} {D₀ : Fin 16 → ℕ} :
    D₀ ∈ restTuplesA X k a b ↔
      (∀ c : Fin 16, D₀ c ∈ if c = a ∨ c = b then ({1} : Finset ℕ)
        else (Finset.Icc (2 ^ (k c)) (2 ^ (k c + 1) - 1)).filter AdmissibleAll) ∧
      (∀ c₁ ∈ restFin16 a b, ∀ c₂ ∈ restFin16 a b,
          c₁ ≠ c₂ → Nat.Coprime (D₀ c₁) (D₀ c₂)) ∧
      ∏ c ∈ restFin16 a b, D₀ c ≤ X := by
  simp [restTuplesA, Fintype.mem_piFinset]

set_option maxHeartbeats 2400000 in
theorem abs_sum_caseA_le :
    ∃ C_A : ℝ, 0 < C_A ∧
      ∀ {h : ℕ}, (h = 5 ∨ h = 13) → ∀ X : ℕ, 16 ≤ X →
        |∑ D ∈ (validTuples h X).filter
            (fun D ↦ isUnlinkedSet (activeSupp D) = false ∧
              (¬∀ b ∈ linkedSet (activeSupp D), D b < 2 ^ cutK₂ X) ∧
              hasTwoMidLinked X (boxOf D)),
          (∏ a : Fin 16, ((4 : ℝ)⁻¹) ^ (D a).primeFactors.card) * pi3Term D| ≤
        C_A * (X : ℝ) * (Real.log (X : ℝ)) ^ (-(5 : ℝ) / 8) := by
  obtain ⟨C_J, hCJ_pos, hCJ⟩ := abs_sum_admissibleAll_jacobiSym_interval_le
  let B_coef : ℝ := 12 + 32 * Real.sqrt C_J
  let C_A : ℝ := ((3 : ℝ) ^ (16 : ℕ)) * B_coef * ((2 : ℝ) ^ (7 : ℕ))
  refine ⟨C_A, by dsimp [C_A, B_coef]; positivity, fun {h} hh X hX16 ↦ ?_⟩
  have hX_pos : (0 : ℝ) < (X : ℝ) := by positivity
  have hlogX_gt2 := two_lt_log_of_ge_sixteen hX16
  have hlogX_pos : 0 < Real.log (X : ℝ) := by linarith
  have hlogX_ge1 : (1 : ℝ) ≤ Real.log (X : ℝ) := by linarith
  obtain ⟨hk1_gt, _, _, _, hkm_gt, hkm_le, hkm_pos, hkm_le_k1, _⟩ :=
    cut_bounds_of_ge_sixteen hX16
  let M : ℕ := 2 ^ cutKM X
  have hM_pos : 1 ≤ M := Nat.one_le_pow _ _ (by decide)
  have hM_gt_log : (Real.log (X : ℝ)) ^ (26 : ℕ) < (M : ℝ) := by
    simpa [M] using hkm_gt
  have hM_sqrt_le : Real.sqrt (M : ℝ) ≤ 2 * (Real.log (X : ℝ)) ^ (13 : ℕ) := by
    have hMr : (M : ℝ) ≤ (2 * (Real.log (X : ℝ)) ^ (13 : ℕ)) ^ (2 : ℕ) := by
      have h1 : (M : ℝ) ≤ 2 * (Real.log (X : ℝ)) ^ (26 : ℕ) := by simpa [M] using hkm_le
      have h2 : 2 * (Real.log (X : ℝ)) ^ (26 : ℕ) ≤ 4 * (Real.log (X : ℝ)) ^ (26 : ℕ) := by
        nlinarith [show (0 : ℝ) ≤ (Real.log (X : ℝ)) ^ (26 : ℕ) by positivity]
      have h3 : (2 * (Real.log (X : ℝ)) ^ (13 : ℕ)) ^ (2 : ℕ) =
          4 * (Real.log (X : ℝ)) ^ (26 : ℕ) := by rw [mul_pow, ← pow_mul]; norm_num
      linarith
    calc Real.sqrt (M : ℝ)
        ≤ Real.sqrt ((2 * (Real.log (X : ℝ)) ^ (13 : ℕ)) ^ (2 : ℕ)) := Real.sqrt_le_sqrt hMr
      _ = 2 * (Real.log (X : ℝ)) ^ (13 : ℕ) := Real.sqrt_sq (by positivity)
  let caseA := (validTuples h X).filter
    (fun D ↦ isUnlinkedSet (activeSupp D) = false ∧
      (¬∀ b ∈ linkedSet (activeSupp D), D b < 2 ^ cutK₂ X) ∧
      hasTwoMidLinked X (boxOf D))
  let boxesA := (allBoxes X).filter
    (fun k ↦ isUnlinkedSet (boxSupp k) = false ∧
      (∃ c ∈ linkedSet (boxSupp k), cutK₂ X ≤ k c) ∧
      hasTwoMidLinked X k)
  have hmaps_box : ∀ D ∈ caseA, boxOf D ∈ boxesA := by
    intro D hD
    obtain ⟨hDv, hunl, hnot_lt, htwo⟩ := Finset.mem_filter.mp hD
    obtain ⟨hDa, _, _, _⟩ := mem_validTuples_iff.mp hDv
    rw [activeSupp_eq_boxSupp hDv] at hunl hnot_lt
    push Not at hnot_lt
    rcases hnot_lt with ⟨c, hc_link, hc_ge⟩
    have hc1 : 1 ≤ D c := (Finset.mem_Icc.mp (Finset.mem_filter.mp (hDa c)).1).1
    have hkc_ge : cutK₂ X ≤ boxOf D c := by
      dsimp only [boxOf]
      by_contra hlt
      exact absurd ((lt_two_pow_iff_log_lt hc1).mpr (by omega)) (not_lt.mpr hc_ge)
    exact Finset.mem_filter.mpr ⟨boxOf_mem_allBoxes hDv, hunl, ⟨c, hc_link, hkc_ge⟩, htwo⟩
  -- Bound each fixed box k ∈ boxesA
  have hper_box : ∀ k ∈ boxesA,
      |∑ D ∈ caseA.filter (fun D ↦ boxOf D = k),
        (∏ a : Fin 16, ((4 : ℝ)⁻¹) ^ (D a).primeFactors.card) * pi3Term D| ≤
      B_coef * ((2 : ℝ) ^ (7 : ℕ)) * (X : ℝ) * (Real.log (X : ℝ)) ^ (-(19 : ℝ)) := by
    intro k hk
    obtain ⟨_, hunl_k, hex_k2, htwo_k⟩ := Finset.mem_filter.mp hk
    -- Choose linked pair (a, b) with cutK₁ X ≤ k a ≤ k b
    have hex_ord : ∃ p : Fin 16 × Fin 16,
        linkBit p.1 p.2 = 1 ∧ cutK₁ X ≤ k p.1 ∧ k p.1 ≤ k p.2 := by
      rcases htwo_k with ⟨a₀, b₀, hl₀, ha₀, hb₀⟩
      rcases le_total (k a₀) (k b₀) with hle | hge
      · exact ⟨(a₀, b₀), hl₀, ha₀, hle⟩
      · exact ⟨(b₀, a₀), by rwa [linkBit_comm], hb₀, hge⟩
    rcases hex_ord with ⟨⟨a, b⟩, hlink_ab, hka_ge_k1, hka_le_kb⟩
    dsimp only at hlink_ab hka_ge_k1 hka_le_kb
    have hab : a ≠ b := fun heq ↦ by
      rw [heq, linkBit_self] at hlink_ab
      exact zero_ne_one hlink_ab
    have hkm_le_ka : cutKM X ≤ k a := hkm_le_k1.trans hka_ge_k1
    have hkm_le_kb : cutKM X ≤ k b := hkm_le_ka.trans hka_le_kb
    let Δ_a : ℕ := 2 ^ (k a - cutKM X)
    let Δ_b : ℕ := 2 ^ (k b - cutKM X)
    have hΔa_pos : 1 ≤ Δ_a := Nat.one_le_pow _ _ (by decide)
    have hΔb_pos : 1 ≤ Δ_b := Nat.one_le_pow _ _ (by decide)
    have hMΔa : M * Δ_a = 2 ^ (k a) := by
      dsimp [M, Δ_a]; rw [← pow_add, Nat.add_sub_of_le hkm_le_ka]
    have hMΔb : M * Δ_b = 2 ^ (k b) := by
      dsimp [M, Δ_b]; rw [← pow_add, Nat.add_sub_of_le hkm_le_kb]
    -- Project onto the remaining 14 coordinates Rest = restFin16 a b
    let Rest := restFin16 a b
    have hRest_card : Rest.card = 14 := card_restFin16 hab
    let restTuples := restTuplesA X k a b
    let projRest : (Fin 16 → ℕ) → (Fin 16 → ℕ) :=
      fun D ↦ Function.update (Function.update D a 1) b 1
    let F_k := caseA.filter (fun D ↦ boxOf D = k)
    have hmaps_rest : ∀ D ∈ F_k, projRest D ∈ restTuples := by
      intro D hD
      obtain ⟨hDA, hbox⟩ := Finset.mem_filter.mp hD
      obtain ⟨hDv, _, _, _⟩ := Finset.mem_filter.mp hDA
      obtain ⟨hDa, hcop, hleX, _⟩ := mem_validTuples_iff.mp hDv
      rw [mem_restTuplesA_iff]
      refine ⟨fun c ↦ ?_, fun c₁ hc₁ c₂ hc₂ hne ↦ ?_, ?_⟩
      · by_cases hcab : c = a ∨ c = b
        · simp only [hcab, ↓reduceIte, Finset.mem_singleton, projRest]
          rcases hcab with rfl | rfl
          · simp [hab]
          · simp
        · push Not at hcab
          simp only [hcab.1, hcab.2, or_self, ↓reduceIte, projRest,
            Function.update_of_ne hcab.2, Function.update_of_ne hcab.1, Finset.mem_filter]
          have hadm : AdmissibleAll (D c) := (Finset.mem_filter.mp (hDa c)).2
          exact ⟨(nat_log_two_eq_iff hadm.pos).mp (congrFun hbox c), hadm⟩
      · obtain ⟨h1a, h1b⟩ := mem_restFin16_iff.mp hc₁
        obtain ⟨h2a, h2b⟩ := mem_restFin16_iff.mp hc₂
        simpa [projRest, h1b, h1a, h2b, h2a] using hcop c₁ c₂ hne
      · have hprod_eq : ∏ c ∈ Rest, projRest D c = ∏ c ∈ Rest, D c :=
          Finset.prod_congr rfl fun c hc ↦ by
            obtain ⟨hca, hcb⟩ := mem_restFin16_iff.mp hc
            simp [projRest, hcb, hca]
        rw [hprod_eq]
        have hadm_a : AdmissibleAll (D a) := (Finset.mem_filter.mp (hDa a)).2
        have hadm_b : AdmissibleAll (D b) := (Finset.mem_filter.mp (hDa b)).2
        calc ∏ c ∈ Rest, D c
            ≤ (∏ c ∈ Rest, D c) * (D b * D a) :=
              Nat.le_mul_of_pos_right _ (Nat.mul_pos hadm_b.pos hadm_a.pos)
          _ = (∏ c ∈ Rest, D c) * D b * D a := by ring
          _ = ∏ c : Fin 16, D c := (prod_fin16_eq_prod_restFin16 D hab).symm
          _ ≤ X := hleX
    -- Bound inner (x, y) sum for fixed D₀ ∈ restTuples
    have hinner_D0 : ∀ D₀ ∈ restTuples,
        |∑ D ∈ F_k.filter (fun D ↦ projRest D = D₀),
          (∏ c : Fin 16, ((4 : ℝ)⁻¹) ^ (D c).primeFactors.card) * pi3Term D| ≤
        B_coef * (X : ℝ) * (Real.log (X : ℝ)) ^ (-(26 : ℝ)) *
          (((2 : ℝ)⁻¹) ^ (∏ c ∈ Rest, D₀ c).primeFactors.card) /
          ((∏ c ∈ Rest, D₀ c : ℕ) : ℝ) := by
      intro D₀ hD₀
      obtain ⟨hD₀_pi, hcop₀, hP_le_X⟩ := mem_restTuplesA_iff.mp hD₀
      have hD₀_a : D₀ a = 1 := by have := hD₀_pi a; simp at this; exact this
      have hD₀_b : D₀ b = 1 := by have := hD₀_pi b; simp at this; exact this
      have hadm₀ : ∀ c : Fin 16, AdmissibleAll (D₀ c) := by
        intro c
        by_cases hcab : c = a ∨ c = b
        · rcases hcab with rfl | rfl <;> [rw [hD₀_a]; rw [hD₀_b]] <;> exact admissibleAll_one
        · have := hD₀_pi c
          simp only [hcab, ↓reduceIte, Finset.mem_filter] at this
          exact this.2
      obtain ⟨P₁₄, hP₁₄_def⟩ : ∃ P₁₄ : ℕ, ∏ c ∈ Rest, D₀ c = P₁₄ := ⟨_, rfl⟩
      obtain ⟨hadm_P, homega_P⟩ := admissibleAll_prod_and_omega Rest D₀
        (fun c _ ↦ hadm₀ c) hcop₀
      rw [hP₁₄_def] at hadm_P homega_P ⊢
      have hP_pos : 1 ≤ P₁₄ := hadm_P.pos
      let Y := X / P₁₄
      by_cases hY_ge : 2 ^ (k a) * 2 ^ (k b) ≤ Y
      · -- Biject F_k.filter (projRest D = D₀) onto validXY ⊆ boxI_a ×ˢ boxI_b
        let boxIa := Finset.Icc (2 ^ (k a)) (2 ^ (k a + 1) - 1)
        let boxIb := Finset.Icc (2 ^ (k b)) (2 ^ (k b + 1) - 1)
        let validXY := (boxIa ×ˢ boxIb).filter (fun xy ↦
          AdmissibleAll xy.1 ∧ AdmissibleAll xy.2 ∧
          Nat.Coprime xy.1 P₁₄ ∧ Nat.Coprime xy.2 P₁₄ ∧ Nat.Coprime xy.1 xy.2 ∧
          xy.1 * xy.2 ≤ Y ∧
          ((xy.1 : ZMod 24) * (xy.2 : ZMod 24) * (P₁₄ : ZMod 24)) = (h : ZMod 24))
        have hb_in : b ∈ (Finset.univ : Finset (Fin 16)).erase a :=
          Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
        have hbij_xy :
            (∑ D ∈ F_k.filter (fun D ↦ projRest D = D₀),
              (∏ c : Fin 16, ((4 : ℝ)⁻¹) ^ (D c).primeFactors.card) * pi3Term D) =
            (((4 : ℝ)⁻¹) ^ P₁₄.primeFactors.card * signRestA D₀ a b) *
              (∑ xy ∈ validXY,
                ((4 : ℝ)⁻¹) ^ xy.1.primeFactors.card *
                ((4 : ℝ)⁻¹) ^ xy.2.primeFactors.card *
                alphaCaseA D₀ a b xy.1 * betaCaseA D₀ a b xy.2 *
                (jacobiSym (xy.1 : ℤ) xy.2 : ℝ)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_bij (fun D _ ↦ (D a, D b)) ?_ ?_ ?_ ?_
          · intro D hD
            obtain ⟨hDFk, hproj⟩ := Finset.mem_filter.mp hD
            obtain ⟨hDA, hbox⟩ := Finset.mem_filter.mp hDFk
            obtain ⟨hDv, _, _, _⟩ := Finset.mem_filter.mp hDA
            obtain ⟨hDa, hcop, hleX, hmod⟩ := mem_validTuples_iff.mp hDv
            have hadm_x : AdmissibleAll (D a) := (Finset.mem_filter.mp (hDa a)).2
            have hadm_y : AdmissibleAll (D b) := (Finset.mem_filter.mp (hDa b)).2
            have hx_box : D a ∈ boxIa := (nat_log_two_eq_iff hadm_x.pos).mp (congrFun hbox a)
            have hy_box : D b ∈ boxIb := (nat_log_two_eq_iff hadm_y.pos).mp (congrFun hbox b)
            have hrest_eq : ∏ c ∈ Rest, D c = P₁₄ := by
              rw [← hP₁₄_def]
              refine Finset.prod_congr rfl fun c hc ↦ ?_
              obtain ⟨hca, hcb⟩ := mem_restFin16_iff.mp hc
              have := congrFun hproj c
              simpa [projRest, hcb, hca] using this
            have hprod_all : ∏ c : Fin 16, D c = D a * D b * P₁₄ := by
              rw [prod_fin16_eq_prod_restFin16 D hab, hrest_eq]
              ring
            have hxy_Y : D a * D b ≤ Y :=
              (Nat.le_div_iff_mul_le hP_pos).mpr (by rw [← hprod_all]; exact hleX)
            have hcop_xP : Nat.Coprime (D a) P₁₄ := by
              rw [← hP₁₄_def]
              refine Nat.Coprime.prod_right fun c hc ↦ ?_
              obtain ⟨hca, hcb⟩ := mem_restFin16_iff.mp hc
              have hc_eq : D₀ c = D c := by
                have := congrFun hproj c; simpa [projRest, hcb, hca] using this.symm
              rw [hc_eq]; exact hcop a c hca.symm
            have hcop_yP : Nat.Coprime (D b) P₁₄ := by
              rw [← hP₁₄_def]
              refine Nat.Coprime.prod_right fun c hc ↦ ?_
              obtain ⟨hca, hcb⟩ := mem_restFin16_iff.mp hc
              have hc_eq : D₀ c = D c := by
                have := congrFun hproj c; simpa [projRest, hcb, hca] using this.symm
              rw [hc_eq]; exact hcop b c hcb.symm
            have hz : (D a : ZMod 24) * (D b : ZMod 24) * (P₁₄ : ZMod 24) = (h : ZMod 24) := by
              have h1 := (mod24_eq_iff_zmod24_eq hh).mp hmod
              rwa [hprod_all, Nat.cast_mul, Nat.cast_mul] at h1
            exact Finset.mem_filter.mpr
              ⟨Finset.mem_product.mpr ⟨hx_box, hy_box⟩,
                hadm_x, hadm_y, hcop_xP, hcop_yP, hcop a b hab, hxy_Y, hz⟩
          · intro D₁ hD₁ D₂ hD₂ heq
            obtain ⟨_, hp₁⟩ := Finset.mem_filter.mp hD₁
            obtain ⟨_, hp₂⟩ := Finset.mem_filter.mp hD₂
            funext c
            by_cases hca : c = a
            · subst hca; exact (Prod.mk.inj heq).1
            · by_cases hcb : c = b
              · subst hcb; exact (Prod.mk.inj heq).2
              · have h₁ := congrFun hp₁ c
                have h₂ := congrFun hp₂ c
                simp only [projRest, Function.update_of_ne hcb, Function.update_of_ne hca] at h₁ h₂
                exact h₁.trans h₂.symm
          · intro xy hxy
            obtain ⟨hxy_prod, hadm_x, hadm_y, hcop_xP, hcop_yP, hcop_xy, hxy_Y, hz⟩ :=
              Finset.mem_filter.mp hxy
            obtain ⟨hx_box, hy_box⟩ := Finset.mem_product.mp hxy_prod
            let D := Function.update (Function.update D₀ a xy.1) b xy.2
            have hDa_eq : D a = xy.1 := by simp [D, hab]
            have hDb_eq : D b = xy.2 := by simp [D]
            have hD_proj : projRest D = D₀ := by
              funext c
              by_cases hcb : c = b
              · subst hcb; simp [projRest, D, hD₀_b]
              · by_cases hca : c = a
                · subst hca; simp [projRest, D, hcb, hD₀_a]
                · simp [projRest, D, hcb, hca]
            have hbox_D : boxOf D = k := by
              funext c
              by_cases hcb : c = b
              · subst hcb; simp only [boxOf, hDb_eq]
                exact (nat_log_two_eq_iff hadm_y.pos).mpr hy_box
              · by_cases hca : c = a
                · subst hca; simp only [boxOf, hDa_eq]
                  exact (nat_log_two_eq_iff hadm_x.pos).mpr hx_box
                · simp only [boxOf, D, Function.update_of_ne hcb, Function.update_of_ne hca]
                  have hc_pi := hD₀_pi c
                  have hnot_ab : ¬(c = a ∨ c = b) := not_or.mpr ⟨hca, hcb⟩
                  simp only [hnot_ab, ↓reduceIte, Finset.mem_filter] at hc_pi
                  exact (nat_log_two_eq_iff hc_pi.2.pos).mpr hc_pi.1
            have hprod_D : ∏ c : Fin 16, D c = xy.1 * xy.2 * P₁₄ := by
              rw [prod_fin16_eq_prod_restFin16 D hab]
              have hr_eq : ∏ c ∈ Rest, D c = P₁₄ := by
                rw [← hP₁₄_def]
                refine Finset.prod_congr rfl fun c hc ↦ ?_
                obtain ⟨hca, hcb⟩ := mem_restFin16_iff.mp hc
                simp [D, hcb, hca]
              rw [hr_eq, hDa_eq, hDb_eq]; ring
            have hleX_D : ∏ c : Fin 16, D c ≤ X := by
              rw [hprod_D]
              exact (Nat.le_div_iff_mul_le hP_pos).mp hxy_Y
            have hmod_D : (∏ c : Fin 16, D c) % 24 = h := by
              rw [mod24_eq_iff_zmod24_eq hh, hprod_D, Nat.cast_mul, Nat.cast_mul]
              exact hz
            have hadm_Dc : ∀ c : Fin 16, AdmissibleAll (D c) := by
              intro c
              by_cases hcb : c = b
              · subst hcb; rwa [hDb_eq]
              · by_cases hca : c = a
                · subst hca; rwa [hDa_eq]
                · simpa [D, hcb, hca] using hadm₀ c
            have hDv : D ∈ validTuples h X := by
              rw [mem_validTuples_iff]
              refine ⟨fun c ↦ ?_, fun c₁ c₂ hne ↦ ?_, hleX_D, hmod_D⟩
              · have hpos_all : 1 ≤ ∏ d : Fin 16, D d :=
                  Finset.one_le_prod fun d _ ↦ (hadm_Dc d).pos
                have hle_c : D c ≤ X :=
                  (Nat.le_of_dvd hpos_all (Finset.dvd_prod_of_mem D (Finset.mem_univ c))).trans
                    hleX_D
                exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(hadm_Dc c).pos, hle_c⟩,
                  hadm_Dc c⟩
              · by_cases h1a : c₁ = a
                · subst h1a; rw [hDa_eq]
                  by_cases h2b : c₂ = b
                  · subst h2b; rwa [hDb_eq]
                  · have h2R : c₂ ∈ Rest := mem_restFin16_iff.mpr ⟨hne.symm, h2b⟩
                    have hDc₂ : D c₂ = D₀ c₂ := by simp [D, h2b, hne.symm]
                    rw [hDc₂]
                    exact hcop_xP.coprime_dvd_right (hP₁₄_def ▸ Finset.dvd_prod_of_mem D₀ h2R)
                · by_cases h1b : c₁ = b
                  · subst h1b; rw [hDb_eq]
                    by_cases h2a : c₂ = a
                    · subst h2a; rw [hDa_eq]; exact hcop_xy.symm
                    · have h2R : c₂ ∈ Rest := mem_restFin16_iff.mpr ⟨h2a, hne.symm⟩
                      have hDc₂ : D c₂ = D₀ c₂ := by simp [D, hne.symm, h2a]
                      rw [hDc₂]
                      exact hcop_yP.coprime_dvd_right (hP₁₄_def ▸ Finset.dvd_prod_of_mem D₀ h2R)
                  · have h1R : c₁ ∈ Rest := mem_restFin16_iff.mpr ⟨h1a, h1b⟩
                    have hDc₁ : D c₁ = D₀ c₁ := by simp [D, h1b, h1a]
                    rw [hDc₁]
                    by_cases h2a : c₂ = a
                    · subst h2a; rw [hDa_eq]
                      exact (hcop_xP.coprime_dvd_right (hP₁₄_def ▸ Finset.dvd_prod_of_mem D₀ h1R)).symm
                    · by_cases h2b : c₂ = b
                      · subst h2b; rw [hDb_eq]
                        exact (hcop_yP.coprime_dvd_right (hP₁₄_def ▸ Finset.dvd_prod_of_mem D₀ h1R)).symm
                      · have h2R : c₂ ∈ Rest := mem_restFin16_iff.mpr ⟨h2a, h2b⟩
                        have hDc₂ : D c₂ = D₀ c₂ := by simp [D, h2b, h2a]
                        rw [hDc₂]; exact hcop₀ c₁ h1R c₂ h2R hne
            have hDA : D ∈ caseA := by
              refine Finset.mem_filter.mpr ⟨hDv, ?_, ?_, ?_⟩
              · rw [activeSupp_eq_boxSupp hDv, hbox_D]; exact hunl_k
              · rw [activeSupp_eq_boxSupp hDv, hbox_D]
                rcases hex_k2 with ⟨c, hc_link, hkc_ge⟩
                intro hall
                have hlt_c := (lt_two_pow_iff_log_lt (hadm_Dc c).pos).mp (hall c hc_link)
                have hkc_eq : Nat.log 2 (D c) = k c := congrFun hbox_D c
                omega
              · rw [hbox_D]; exact ⟨a, b, hlink_ab, hka_ge_k1, hka_ge_k1.trans hka_le_kb⟩
            exact ⟨D, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hDA, hbox_D⟩, hD_proj⟩,
              Prod.ext hDa_eq hDb_eq⟩
          · intro D hD
            obtain ⟨hDFk, hproj⟩ := Finset.mem_filter.mp hD
            obtain ⟨hDA, _⟩ := Finset.mem_filter.mp hDFk
            obtain ⟨hDa, _, _, _⟩ := mem_validTuples_iff.mp (Finset.mem_filter.mp hDA).1
            have hadm_x : AdmissibleAll (D a) := (Finset.mem_filter.mp (hDa a)).2
            have hadm_y : AdmissibleAll (D b) := (Finset.mem_filter.mp (hDa b)).2
            have hupd : D = Function.update (Function.update D₀ a (D a)) b (D b) := by
              funext c
              by_cases hcb : c = b
              · subst hcb; simp
              · by_cases hca : c = a
                · subst hca; simp [hab]
                · have hc := congrFun hproj c
                  simpa [projRest, hcb, hca] using hc
            have hw_prod :
                (∏ c : Fin 16, ((4 : ℝ)⁻¹) ^ (D c).primeFactors.card) =
                  ((4 : ℝ)⁻¹) ^ P₁₄.primeFactors.card *
                    ((4 : ℝ)⁻¹) ^ (D a).primeFactors.card *
                    ((4 : ℝ)⁻¹) ^ (D b).primeFactors.card := by
              rw [prod_fin16_eq_prod_restFin16 (fun c ↦ ((4 : ℝ)⁻¹) ^ (D c).primeFactors.card) hab]
              have hrw : (∏ c ∈ Rest, ((4 : ℝ)⁻¹) ^ (D c).primeFactors.card) =
                  ((4 : ℝ)⁻¹) ^ P₁₄.primeFactors.card := by
                rw [Finset.prod_pow_eq_pow_sum, homega_P]
                refine congrArg (((4 : ℝ)⁻¹) ^ ·) (Finset.sum_congr rfl fun c hc ↦ ?_)
                obtain ⟨hca, hcb⟩ := mem_restFin16_iff.mp hc
                have hDc : D c = D₀ c := by
                  have := congrFun hproj c; simpa [projRest, hcb, hca] using this
                rw [hDc]
              rw [hrw]; ring
            rw [hw_prod, hupd, pi3Term_update_two D₀ hab hlink_ab hadm_x hadm_y, ← hupd]
            ring
        -- Partition validXY into M × M sub-rectangles (u, v) ∈ range M ×ˢ range M
        let cellOf : ℕ × ℕ → ℕ × ℕ :=
          fun xy ↦ ((xy.1 - 2 ^ (k a)) / Δ_a, (xy.2 - 2 ^ (k b)) / Δ_b)
        let cells := Finset.range M ×ˢ Finset.range M
        have hmaps_cell : ∀ xy ∈ validXY, cellOf xy ∈ cells := by
          intro xy hxy
          obtain ⟨hx_box, hy_box⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hxy).1
          exact Finset.mem_product.mpr
            ⟨((mem_subInt_iff_div hΔa_pos hMΔa hx_box).mpr rfl).1,
             ((mem_subInt_iff_div hΔb_pos hMΔb hy_box).mpr rfl).1⟩
        let xMin (u : ℕ) : ℕ := 2 ^ (k a) + u * Δ_a
        let xMax (u : ℕ) : ℕ := 2 ^ (k a) + (u + 1) * Δ_a - 1
        let yMin (v : ℕ) : ℕ := 2 ^ (k b) + v * Δ_b
        let yMax (v : ℕ) : ℕ := 2 ^ (k b) + (v + 1) * Δ_b - 1
        let fTerm : ℕ × ℕ → ℝ := fun xy ↦
          ((4 : ℝ)⁻¹) ^ xy.1.primeFactors.card *
          ((4 : ℝ)⁻¹) ^ xy.2.primeFactors.card *
          alphaCaseA D₀ a b xy.1 * betaCaseA D₀ a b xy.2 *
          (jacobiSym (xy.1 : ℤ) xy.2 : ℝ)
        have habs_fTerm : ∀ xy : ℕ × ℕ, |fTerm xy| ≤ 1 := by
          intro xy
          dsimp [fTerm]
          rw [abs_mul, abs_mul, abs_mul, abs_mul,
            abs_of_nonneg (pow_nonneg (by norm_num) _),
            abs_of_nonneg (pow_nonneg (by norm_num) _)]
          have hp1 : ((4 : ℝ)⁻¹) ^ xy.1.primeFactors.card ≤ 1 :=
            pow_le_one₀ (by norm_num) (by norm_num)
          have hp2 : ((4 : ℝ)⁻¹) ^ xy.2.primeFactors.card ≤ 1 :=
            pow_le_one₀ (by norm_num) (by norm_num)
          have ha1 := abs_alphaCaseA_le_one D₀ a b xy.1
          have hb1 := abs_betaCaseA_le_one D₀ a b xy.2
          have hj1 : |(jacobiSym (xy.1 : ℤ) xy.2 : ℝ)| ≤ 1 := by
            rcases jacobiSym.trichotomy (xy.1 : ℤ) xy.2 with h | h | h <;> simp [h]
          have hm12 : ((4 : ℝ)⁻¹) ^ xy.1.primeFactors.card *
              ((4 : ℝ)⁻¹) ^ xy.2.primeFactors.card ≤ 1 := by nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ (4 : ℝ)⁻¹) xy.2.primeFactors.card]
          have hm3 : ((4 : ℝ)⁻¹) ^ xy.1.primeFactors.card *
              ((4 : ℝ)⁻¹) ^ xy.2.primeFactors.card * |alphaCaseA D₀ a b xy.1| ≤ 1 := by
            nlinarith [abs_nonneg (alphaCaseA D₀ a b xy.1)]
          have hm4 : ((4 : ℝ)⁻¹) ^ xy.1.primeFactors.card *
              ((4 : ℝ)⁻¹) ^ xy.2.primeFactors.card * |alphaCaseA D₀ a b xy.1| *
              |betaCaseA D₀ a b xy.2| ≤ 1 := by
            nlinarith [abs_nonneg (betaCaseA D₀ a b xy.2)]
          nlinarith [abs_nonneg (jacobiSym (xy.1 : ℤ) xy.2 : ℝ)]
        -- Split cells into interior (xMax u * yMax v ≤ Y) and non-interior
        let intCells := cells.filter (fun uv ↦ xMax uv.1 * yMax uv.2 ≤ Y)
        let extBdryCells := cells.filter (fun uv ↦ ¬(xMax uv.1 * yMax uv.2 ≤ Y))
        -- 1. Non-interior cells: only boundary cells (xMin u * yMin v ≤ Y < xMax u * yMax v) contribute
        let bdryCells := extBdryCells.filter (fun uv ↦ xMin uv.1 * yMin uv.2 ≤ Y)
        have hnonInt_bound :
            |∑ uv ∈ extBdryCells, ∑ xy ∈ validXY.filter (fun xy ↦ cellOf xy = uv), fTerm xy| ≤
              4 * ((X : ℝ) / (P₁₄ : ℝ)) * (Real.log (X : ℝ)) ^ (-(26 : ℝ)) := by
          -- Cells with xMin u * yMin v > Y have empty fiber
          have hreduce_bdry :
              (∑ uv ∈ extBdryCells, ∑ xy ∈ validXY.filter (fun xy ↦ cellOf xy = uv), fTerm xy) =
                ∑ uv ∈ bdryCells, ∑ xy ∈ validXY.filter (fun xy ↦ cellOf xy = uv), fTerm xy := by
            rw [← Finset.sum_filter_add_sum_filter_not extBdryCells
              (fun uv ↦ xMin uv.1 * yMin uv.2 ≤ Y)]
            have hzero :
                (∑ uv ∈ extBdryCells.filter (fun uv ↦ ¬(xMin uv.1 * yMin uv.2 ≤ Y)),
                  ∑ xy ∈ validXY.filter (fun xy ↦ cellOf xy = uv), fTerm xy) = 0 := by
              refine Finset.sum_eq_zero fun uv huv ↦ ?_
              have hgt : Y < xMin uv.1 * yMin uv.2 := by
                have := (Finset.mem_filter.mp huv).2; omega
              have hempty : validXY.filter (fun xy ↦ cellOf xy = uv) = ∅ := by
                rw [Finset.filter_eq_empty_iff]
                intro xy hxy hcell
                obtain ⟨hxy_box, _, _, _, _, _, hxy_Y, _⟩ := Finset.mem_filter.mp hxy
                obtain ⟨hx_box, hy_box⟩ := Finset.mem_product.mp hxy_box
                have huv_mem : uv ∈ cells := (Finset.mem_filter.mp (Finset.mem_filter.mp huv).1).1
                obtain ⟨hu_mem, hv_mem⟩ := Finset.mem_product.mp huv_mem
                have hx_sub := ((mem_subInt_iff_div hΔa_pos hMΔa hx_box).mpr
                  (congrArg Prod.fst hcell)).2
                have hy_sub := ((mem_subInt_iff_div hΔb_pos hMΔb hy_box).mpr
                  (congrArg Prod.snd hcell)).2
                have hmul_ge : xMin uv.1 * yMin uv.2 ≤ xy.1 * xy.2 :=
                  Nat.mul_le_mul (Finset.mem_Icc.mp hx_sub).1 (Finset.mem_Icc.mp hy_sub).1
                omega
              rw [hempty, Finset.sum_empty]
            rw [hzero, add_zero]
          -- Count bdryCells ≤ 4 * M
          have hbdry_card : bdryCells.card ≤ 4 * M := by
            have hproj_u : ∀ uv ∈ bdryCells, uv.1 ∈ Finset.range M :=
              fun uv huv ↦ (Finset.mem_product.mp
                (Finset.mem_filter.mp (Finset.mem_filter.mp huv).1).1).1
            rw [Finset.card_eq_sum_card_fiberwise hproj_u]
            calc (∑ u ∈ Finset.range M, (bdryCells.filter (fun uv ↦ uv.1 = u)).card)
                ≤ ∑ _u ∈ Finset.range M, 4 := by
                  refine Finset.sum_le_sum fun u hu ↦ ?_
                  let V_u := (Finset.range M).filter
                    (fun v ↦ ¬(xMax u * yMax v ≤ Y) ∧ xMin u * yMin v ≤ Y)
                  have hcard_eq : (bdryCells.filter (fun uv ↦ uv.1 = u)).card ≤ V_u.card := by
                    refine Finset.card_le_card_of_injOn Prod.snd (fun uv huv ↦ ?_)
                      (fun uv₁ huv₁ uv₂ huv₂ hsnd ↦ ?_)
                    · obtain ⟨hbd, rfl⟩ := Finset.mem_filter.mp huv
                      obtain ⟨hext, hmin⟩ := Finset.mem_filter.mp hbd
                      obtain ⟨hcell, hmax⟩ := Finset.mem_filter.mp hext
                      exact Finset.mem_filter.mpr
                        ⟨(Finset.mem_product.mp hcell).2, hmax, hmin⟩
                    · exact Prod.ext
                        ((Finset.mem_filter.mp huv₁).2.trans (Finset.mem_filter.mp huv₂).2.symm)
                        hsnd
                  refine hcard_eq.trans ?_
                  by_cases hne : V_u.Nonempty
                  · let v₀ := V_u.min' hne
                    have hv₀_mem : v₀ ∈ V_u := Finset.min'_mem V_u hne
                    obtain ⟨hv₀_range, hv₀_max, _⟩ := Finset.mem_filter.mp hv₀_mem
                    have hv₀_lt_M : v₀ < M := Finset.mem_range.mp hv₀_range
                    have hsub_icc : V_u ⊆ Finset.Icc v₀ (v₀ + 3) := by
                      intro v hv
                      have hv₀_le : v₀ ≤ v := Finset.min'_le V_u v hv
                      obtain ⟨_, _, hv_min⟩ := Finset.mem_filter.mp hv
                      have hxMin_ge : M * Δ_a ≤ xMin u := by
                        dsimp [xMin]; rw [hMΔa]; omega
                      have hxMax_le : xMax u ≤ xMin u + Δ_a := by
                        dsimp [xMax, xMin]
                        have : (u + 1) * Δ_a = u * Δ_a + Δ_a := by ring
                        omega
                      have hyMax_le : yMax v₀ ≤ yMin v₀ + Δ_b := by
                        dsimp [yMax, yMin]
                        have : (v₀ + 1) * Δ_b = v₀ * Δ_b + Δ_b := by ring
                        omega
                      have hyMin_lt : yMin v₀ < 2 * (M * Δ_b) := by
                        dsimp [yMin]; rw [hMΔb]
                        have : v₀ * Δ_b < M * Δ_b :=
                          Nat.mul_lt_mul_of_pos_right hv₀_lt_M hΔb_pos
                        omega
                      have hΔa_le_x : Δ_a ≤ xMin u := by
                        calc Δ_a = 1 * Δ_a := (one_mul _).symm
                          _ ≤ M * Δ_a := Nat.mul_le_mul_right Δ_a hM_pos
                          _ ≤ xMin u := hxMin_ge
                      have hprod_lt :
                          (xMin u + Δ_a) * (yMin v₀ + Δ_b) <
                            xMin u * (yMin v₀ + 4 * Δ_b) := by
                        have h1 : Δ_a * yMin v₀ < 2 * (M * Δ_a) * Δ_b := by
                          calc Δ_a * yMin v₀
                              < Δ_a * (2 * (M * Δ_b)) :=
                                Nat.mul_lt_mul_of_pos_left hyMin_lt hΔa_pos
                            _ = 2 * (M * Δ_a) * Δ_b := by ring
                        have h2 : 2 * (M * Δ_a) * Δ_b ≤ 2 * xMin u * Δ_b :=
                          Nat.mul_le_mul_right Δ_b (Nat.mul_le_mul_left 2 hxMin_ge)
                        have h3 : Δ_a * Δ_b ≤ xMin u * Δ_b :=
                          Nat.mul_le_mul_right Δ_b hΔa_le_x
                        nlinarith
                      have hchain : xMin u * yMin v < xMin u * (yMin v₀ + 4 * Δ_b) := by
                        have hY_lt : Y < xMax u * yMax v₀ := not_le.mp hv₀_max
                        have hmax_le : xMax u * yMax v₀ ≤ (xMin u + Δ_a) * (yMin v₀ + Δ_b) :=
                          Nat.mul_le_mul hxMax_le hyMax_le
                        omega
                      have hx_pos : 0 < xMin u := lt_of_lt_of_le hΔa_pos hΔa_le_x
                      have hy_lt : yMin v < yMin v₀ + 4 * Δ_b :=
                        Nat.lt_of_mul_lt_mul_left hchain
                      have hv_lt4 : v < v₀ + 4 := by
                        dsimp [yMin] at hy_lt
                        have : v * Δ_b < (v₀ + 4) * Δ_b := by nlinarith
                        exact Nat.lt_of_mul_lt_mul_right this
                      exact Finset.mem_Icc.mpr ⟨hv₀_le, by omega⟩
                    calc V_u.card ≤ (Finset.Icc v₀ (v₀ + 3)).card := Finset.card_le_card hsub_icc
                      _ = 4 := by rw [Nat.card_Icc]; omega
                  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp
              _ = 4 * M := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_comm]
          -- Each cell in bdryCells has at most Δ_a * Δ_b points
          have hcell_card : ∀ uv ∈ bdryCells,
              (validXY.filter (fun xy ↦ cellOf xy = uv)).card ≤ Δ_a * Δ_b := by
            intro uv huv
            have huv_cells : uv ∈ cells :=
              (Finset.mem_filter.mp (Finset.mem_filter.mp huv).1).1
            obtain ⟨hu_r, hv_r⟩ := Finset.mem_product.mp huv_cells
            have hsub : validXY.filter (fun xy ↦ cellOf xy = uv) ⊆
                subInt (k a) Δ_a uv.1 ×ˢ subInt (k b) Δ_b uv.2 := by
              intro xy hxy
              obtain ⟨hxy_v, hcell⟩ := Finset.mem_filter.mp hxy
              obtain ⟨hx_box, hy_box⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hxy_v).1
              exact Finset.mem_product.mpr
                ⟨((mem_subInt_iff_div hΔa_pos hMΔa hx_box).mpr (congrArg Prod.fst hcell)).2,
                 ((mem_subInt_iff_div hΔb_pos hMΔb hy_box).mpr (congrArg Prod.snd hcell)).2⟩
            calc (validXY.filter (fun xy ↦ cellOf xy = uv)).card
                ≤ (subInt (k a) Δ_a uv.1 ×ˢ subInt (k b) Δ_b uv.2).card :=
                  Finset.card_le_card hsub
              _ = Δ_a * Δ_b := by
                  rw [Finset.card_product, card_subInt _ _ _ hΔa_pos,
                    card_subInt _ _ _ hΔb_pos]
          rw [hreduce_bdry]
          have hprod_le_XP : ((2 ^ (k a) : ℕ) : ℝ) * ((2 ^ (k b) : ℕ) : ℝ) ≤
              (X : ℝ) / (P₁₄ : ℝ) := by
            have h1 : ((2 ^ (k a) * 2 ^ (k b) : ℕ) : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hY_ge
            rw [Nat.cast_mul] at h1
            refine h1.trans ?_
            dsimp [Y]
            rw [le_div_iff₀ (by positivity)]
            exact_mod_cast Nat.div_mul_le_self X P₁₄
          have hMinv_le : (M : ℝ)⁻¹ ≤ (Real.log (X : ℝ)) ^ (-(26 : ℝ)) := by
            rw [Real.rpow_neg hlogX_pos.le, show (26 : ℝ) = ((26 : ℕ) : ℝ) by norm_num,
              Real.rpow_natCast]
            exact inv_anti₀ (by positivity) hM_gt_log.le
          calc |∑ uv ∈ bdryCells, ∑ xy ∈ validXY.filter (fun xy ↦ cellOf xy = uv), fTerm xy|
              ≤ ∑ uv ∈ bdryCells, ∑ xy ∈ validXY.filter (fun xy ↦ cellOf xy = uv), |fTerm xy| :=
                (Finset.abs_sum_le_sum_abs _ _).trans
                  (Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _)
            _ ≤ ∑ uv ∈ bdryCells, ∑ _xy ∈ validXY.filter (fun xy ↦ cellOf xy = uv), (1 : ℝ) :=
                Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum fun xy _ ↦ habs_fTerm xy
            _ ≤ ∑ _uv ∈ bdryCells, ((Δ_a : ℝ) * (Δ_b : ℝ)) := by
                refine Finset.sum_le_sum fun uv huv ↦ ?_
                rw [Finset.sum_const, nsmul_eq_mul, mul_one]
                exact_mod_cast hcell_card uv huv
            _ = (bdryCells.card : ℝ) * ((Δ_a : ℝ) * (Δ_b : ℝ)) := by
                rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ (4 * (M : ℝ)) * ((Δ_a : ℝ) * (Δ_b : ℝ)) := by
                refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                exact_mod_cast hbdry_card
            _ = 4 * (((M * Δ_a : ℕ) : ℝ) * ((M * Δ_b : ℕ) : ℝ)) * (M : ℝ)⁻¹ := by
                push_cast
                have hM_ne : (M : ℝ) ≠ 0 := by positivity
                field_simp [hM_ne]
            _ ≤ 4 * ((X : ℝ) / (P₁₄ : ℝ)) * (Real.log (X : ℝ)) ^ (-(26 : ℝ)) := by
                rw [hMΔa, hMΔb]
                have hmul1 : (((2 ^ (k a) : ℕ) : ℝ) * ((2 ^ (k b) : ℕ) : ℝ)) * (M : ℝ)⁻¹ ≤
                    ((X : ℝ) / (P₁₄ : ℝ)) * (Real.log (X : ℝ)) ^ (-(26 : ℝ)) :=
                  mul_le_mul hprod_le_XP hMinv_le (by positivity) (by positivity)
                linarith
        -- 2. Interior cells (xMax u * yMax v ≤ Y): weighted Cauchy–Schwarz + Q = x₁ * x₂ bound
        have hint_bound :
            |∑ uv ∈ intCells, ∑ xy ∈ validXY.filter (fun xy ↦ cellOf xy = uv), fTerm xy| ≤
              (8 + 32 * Real.sqrt C_J) *
                ((2 : ℝ) ^ P₁₄.primeFactors.card) *
                ((X : ℝ) / (P₁₄ : ℝ)) * (Real.log (X : ℝ)) ^ (-(26 : ℝ)) := by
          let R4 : Finset (ZMod 24) := r4ZMod24
          have hR4_card : R4.card = 4 := card_r4ZMod24
          have hR4_sq : ∀ r ∈ R4, r * r = 1 := fun _ hr ↦ mul_self_of_mem_r4ZMod24 hr
          have hadm_mem_R4 : ∀ n : ℕ, AdmissibleAll n → (n : ZMod 24) ∈ R4 :=
            fun _ hn ↦ natCast_mem_r4ZMod24_of_admissibleAll hn
          -- Bound each interior cell uv ∈ intCells
          have hper_int : ∀ uv ∈ intCells,
              |∑ xy ∈ validXY.filter (fun xy ↦ cellOf xy = uv), fTerm xy| ≤
                (8 + 32 * Real.sqrt C_J) *
                  ((2 : ℝ) ^ P₁₄.primeFactors.card) *
                  ((Δ_a : ℝ) * (Δ_b : ℝ)) * (M : ℝ) ^ ((1 : ℝ) / 2) *
                  (((2 : ℝ) ^ (k a)) ^ (-(5 : ℝ) / 64)) := by
            intro uv huv
            obtain ⟨huv_cells, hmax_Y⟩ := Finset.mem_filter.mp huv
            obtain ⟨hu_r, hv_r⟩ := Finset.mem_product.mp huv_cells
            let Ia := subInt (k a) Δ_a uv.1
            let Ib := subInt (k b) Δ_b uv.2
            -- On an interior cell, dropping Nat.Coprime xy.1 xy.2 & splitting by r_x ∈ R4 gives exact product sum!
            have hcell_decouple :
                (∑ xy ∈ validXY.filter (fun xy ↦ cellOf xy = uv), fTerm xy) =
                  ∑ r_x ∈ R4,
                    ∑ y ∈ Ib.filter (fun y ↦ AdmissibleAll y ∧ Nat.Coprime y P₁₄ ∧
                        (y : ZMod 24) = (h : ZMod 24) * r_x * (P₁₄ : ZMod 24)),
                      ((((2 : ℝ)⁻¹) ^ y.primeFactors.card * betaCaseA D₀ a b y) *
                        (((2 : ℝ)⁻¹) ^ y.primeFactors.card *
                          ∑ x ∈ Ia.filter (fun x ↦ AdmissibleAll x ∧ Nat.Coprime x P₁₄ ∧
                              (x : ZMod 24) = r_x),
                            ((4 : ℝ)⁻¹) ^ x.primeFactors.card * alphaCaseA D₀ a b x *
                              (jacobiSym (x : ℤ) y : ℝ))) := by
              -- First rewrite validXY.filter (cellOf xy = uv) as decoupled filter without Coprime x y
              let fullRect := (Ia ×ˢ Ib).filter (fun xy ↦
                AdmissibleAll xy.1 ∧ AdmissibleAll xy.2 ∧
                Nat.Coprime xy.1 P₁₄ ∧ Nat.Coprime xy.2 P₁₄ ∧
                ((xy.1 : ZMod 24) * (xy.2 : ZMod 24) * (P₁₄ : ZMod 24)) = (h : ZMod 24))
              have hdrop_cop :
                  (∑ xy ∈ validXY.filter (fun xy ↦ cellOf xy = uv), fTerm xy) =
                    ∑ xy ∈ fullRect, fTerm xy := by
                have hsub_rect : validXY.filter (fun xy ↦ cellOf xy = uv) =
                    fullRect.filter (fun xy ↦ Nat.Coprime xy.1 xy.2) := by
                  ext xy
                  simp only [Finset.mem_filter, validXY, fullRect, Finset.mem_product]
                  constructor
                  · rintro ⟨⟨⟨hx_b, hy_b⟩, hadmx, hadmy, hcxP, hcyP, hcxy, _, hz⟩, hcell⟩
                    have hx_Ia := ((mem_subInt_iff_div hΔa_pos hMΔa hx_b).mpr
                      (congrArg Prod.fst hcell)).2
                    have hy_Ib := ((mem_subInt_iff_div hΔb_pos hMΔb hy_b).mpr
                      (congrArg Prod.snd hcell)).2
                    exact ⟨⟨⟨hx_Ia, hy_Ib⟩, hadmx, hadmy, hcxP, hcyP, hz⟩, hcxy⟩
                  · rintro ⟨⟨⟨hx_Ia, hy_Ib⟩, hadmx, hadmy, hcxP, hcyP, hz⟩, hcxy⟩
                    have hx_b : xy.1 ∈ boxIa := by
                      refine Finset.mem_Icc.mpr ⟨(le_add_right le_rfl).trans (Finset.mem_Icc.mp hx_Ia).1,
                        (Finset.mem_Icc.mp hx_Ia).2.trans ?_⟩
                      have hu_lt : uv.1 + 1 ≤ M := Finset.mem_range.mp hu_r
                      have hmul : (uv.1 + 1) * Δ_a ≤ M * Δ_a :=
                        Nat.mul_le_mul_right Δ_a hu_lt
                      rw [hMΔa] at hmul
                      rw [pow_succ]; omega
                    have hy_b : xy.2 ∈ boxIb := by
                      refine Finset.mem_Icc.mpr ⟨(le_add_right le_rfl).trans (Finset.mem_Icc.mp hy_Ib).1,
                        (Finset.mem_Icc.mp hy_Ib).2.trans ?_⟩
                      have hv_lt : uv.2 + 1 ≤ M := Finset.mem_range.mp hv_r
                      have hmul : (uv.2 + 1) * Δ_b ≤ M * Δ_b :=
                        Nat.mul_le_mul_right Δ_b hv_lt
                      rw [hMΔb] at hmul
                      rw [pow_succ]; omega
                    have hxy_Y : xy.1 * xy.2 ≤ Y :=
                      (Nat.mul_le_mul (Finset.mem_Icc.mp hx_Ia).2
                        (Finset.mem_Icc.mp hy_Ib).2).trans hmax_Y
                    have hcell : cellOf xy = uv :=
                      Prod.ext
                        ((mem_subInt_iff_div hΔa_pos hMΔa hx_b).mp ⟨hu_r, hx_Ia⟩)
                        ((mem_subInt_iff_div hΔb_pos hMΔb hy_b).mp ⟨hv_r, hy_Ib⟩)
                    exact ⟨⟨⟨hx_b, hy_b⟩, hadmx, hadmy, hcxP, hcyP, hcxy, hxy_Y, hz⟩, hcell⟩
                rw [hsub_rect, ← Finset.sum_filter_add_sum_filter_not fullRect
                  (fun xy ↦ Nat.Coprime xy.1 xy.2)]
                have hzero_not :
                    (∑ xy ∈ fullRect.filter (fun xy ↦ ¬Nat.Coprime xy.1 xy.2), fTerm xy) = 0 := by
                  refine Finset.sum_eq_zero fun xy hxy ↦ ?_
                  obtain ⟨hfr, hncop⟩ := Finset.mem_filter.mp hxy
                  have hy_Ib : xy.2 ∈ Ib := (Finset.mem_product.mp (Finset.mem_filter.mp hfr).1).2
                  have hy_ge2 : 2 ≤ xy.2 := by
                    have hkb1 : 1 ≤ k b := le_trans (by unfold cutK₁; omega)
                      (hka_ge_k1.trans hka_le_kb)
                    calc 2 = 2 ^ 1 := rfl
                      _ ≤ 2 ^ (k b) := Nat.pow_le_pow_right (by decide) hkb1
                      _ ≤ 2 ^ (k b) + uv.2 * Δ_b := le_add_right le_rfl
                      _ ≤ xy.2 := (Finset.mem_Icc.mp hy_Ib).1
                  have hj0 : jacobiSym (xy.1 : ℤ) xy.2 = 0 := by
                    rw [jacobiSym.eq_zero_iff]
                    refine ⟨by omega, ?_⟩
                    rw [Int.gcd_eq_natAbs, Int.natAbs_natCast]
                    exact Nat.coprime_iff_gcd_eq_one.not.mp hncop
                  dsimp [fTerm]
                  rw [hj0]; simp
                rw [hzero_not, add_zero]
              rw [hdrop_cop]
              -- Fiber fullRect over r_x = (xy.1 : ZMod 24) ∈ R4
              have hmaps_rx : ∀ xy ∈ fullRect, (xy.1 : ZMod 24) ∈ R4 :=
                fun xy hxy ↦ hadm_mem_R4 xy.1 (Finset.mem_filter.mp hxy).2.1
              rw [← Finset.sum_fiberwise_of_maps_to hmaps_rx]
              refine Finset.sum_congr rfl fun r_x hrx ↦ ?_
              let Sx := Ia.filter (fun x ↦ AdmissibleAll x ∧ Nat.Coprime x P₁₄ ∧
                (x : ZMod 24) = r_x)
              let Sy := Ib.filter (fun y ↦ AdmissibleAll y ∧ Nat.Coprime y P₁₄ ∧
                (y : ZMod 24) = (h : ZMod 24) * r_x * (P₁₄ : ZMod 24))
              have hrect_eq :
                  fullRect.filter (fun xy ↦ (xy.1 : ZMod 24) = r_x) = Sx ×ˢ Sy := by
                ext xy
                simp only [Finset.mem_filter, fullRect, Sx, Sy, Finset.mem_product]
                constructor
                · rintro ⟨⟨⟨hx_Ia, hy_Ib⟩, hadmx, hadmy, hcxP, hcyP, hz⟩, hxr⟩
                  have hyr : (xy.2 : ZMod 24) = (h : ZMod 24) * r_x * (P₁₄ : ZMod 24) := by
                    rw [hxr] at hz
                    calc (xy.2 : ZMod 24)
                        = (r_x * r_x) * (xy.2 : ZMod 24) * ((P₁₄ : ZMod 24) * (P₁₄ : ZMod 24)) := by
                          rw [hR4_sq r_x hrx, zmod24_mul_self_of_admissibleAll hadm_P]; ring
                      _ = (r_x * (xy.2 : ZMod 24) * (P₁₄ : ZMod 24)) * r_x * (P₁₄ : ZMod 24) := by ring
                      _ = (h : ZMod 24) * r_x * (P₁₄ : ZMod 24) := by rw [hz]
                  exact ⟨⟨hx_Ia, hadmx, hcxP, hxr⟩, ⟨hy_Ib, hadmy, hcyP, hyr⟩⟩
                · rintro ⟨⟨hx_Ia, hadmx, hcxP, hxr⟩, ⟨hy_Ib, hadmy, hcyP, hyr⟩⟩
                  have hz : (xy.1 : ZMod 24) * (xy.2 : ZMod 24) * (P₁₄ : ZMod 24) = (h : ZMod 24) := by
                    rw [hxr, hyr]
                    calc r_x * ((h : ZMod 24) * r_x * (P₁₄ : ZMod 24)) * (P₁₄ : ZMod 24)
                        = (h : ZMod 24) * (r_x * r_x) * ((P₁₄ : ZMod 24) * (P₁₄ : ZMod 24)) := by ring
                      _ = (h : ZMod 24) := by
                          rw [hR4_sq r_x hrx, zmod24_mul_self_of_admissibleAll hadm_P]; ring
                  exact ⟨⟨⟨hx_Ia, hy_Ib⟩, hadmx, hadmy, hcxP, hcyP, hz⟩, hxr⟩
              rw [hrect_eq, Finset.sum_product_right]
              refine Finset.sum_congr rfl fun y _ ↦ ?_
              rw [Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun x _ ↦ ?_
              dsimp [fTerm]
              have h4_eq : ((2 : ℝ)⁻¹) ^ y.primeFactors.card *
                  ((2 : ℝ)⁻¹) ^ y.primeFactors.card = ((4 : ℝ)⁻¹) ^ y.primeFactors.card := by
                rw [← mul_pow]; norm_num
              calc ((4 : ℝ)⁻¹) ^ x.primeFactors.card * ((4 : ℝ)⁻¹) ^ y.primeFactors.card *
                    alphaCaseA D₀ a b x * betaCaseA D₀ a b y * (jacobiSym (x : ℤ) y : ℝ)
                  = (((2 : ℝ)⁻¹) ^ y.primeFactors.card * ((2 : ℝ)⁻¹) ^ y.primeFactors.card) *
                      betaCaseA D₀ a b y * (((4 : ℝ)⁻¹) ^ x.primeFactors.card *
                      alphaCaseA D₀ a b x * (jacobiSym (x : ℤ) y : ℝ)) := by
                    rw [h4_eq]; ring
                _ = (((2 : ℝ)⁻¹) ^ y.primeFactors.card * betaCaseA D₀ a b y) *
                      (((2 : ℝ)⁻¹) ^ y.primeFactors.card * (((4 : ℝ)⁻¹) ^ x.primeFactors.card *
                        alphaCaseA D₀ a b x * (jacobiSym (x : ℤ) y : ℝ))) := by ring
            -- Apply weighted Cauchy–Schwarz to each r_x ∈ R4
            have hper_rx : ∀ r_x ∈ R4,
                |∑ y ∈ Ib.filter (fun y ↦ AdmissibleAll y ∧ Nat.Coprime y P₁₄ ∧
                    (y : ZMod 24) = (h : ZMod 24) * r_x * (P₁₄ : ZMod 24)),
                  ((((2 : ℝ)⁻¹) ^ y.primeFactors.card * betaCaseA D₀ a b y) *
                    (((2 : ℝ)⁻¹) ^ y.primeFactors.card *
                      ∑ x ∈ Ia.filter (fun x ↦ AdmissibleAll x ∧ Nat.Coprime x P₁₄ ∧
                          (x : ZMod 24) = r_x),
                        ((4 : ℝ)⁻¹) ^ x.primeFactors.card * alphaCaseA D₀ a b x *
                          (jacobiSym (x : ℤ) y : ℝ)))| ≤
                (2 + 8 * Real.sqrt C_J) *
                  ((2 : ℝ) ^ P₁₄.primeFactors.card) *
                  ((Δ_a : ℝ) * (Δ_b : ℝ)) * (M : ℝ) ^ ((1 : ℝ) / 2) *
                  (((2 : ℝ) ^ (k a)) ^ (-(5 : ℝ) / 64)) := by
              intro r_x _
              let r_y := (h : ZMod 24) * r_x * (P₁₄ : ZMod 24)
              let Sx := Ia.filter (fun x ↦ AdmissibleAll x ∧ Nat.Coprime x P₁₄ ∧
                (x : ZMod 24) = r_x)
              let Sy := Ib.filter (fun y ↦ AdmissibleAll y ∧ Nat.Coprime y P₁₄ ∧
                (y : ZMod 24) = r_y)
              let uF : ℕ → ℝ := fun y ↦ ((2 : ℝ)⁻¹) ^ y.primeFactors.card * betaCaseA D₀ a b y
              let vF : ℕ → ℝ := fun y ↦ ((2 : ℝ)⁻¹) ^ y.primeFactors.card *
                ∑ x ∈ Sx, ((4 : ℝ)⁻¹) ^ x.primeFactors.card * alphaCaseA D₀ a b x *
                  (jacobiSym (x : ℤ) y : ℝ)
              have hSx_card : (Sx.card : ℝ) ≤ (Δ_a : ℝ) := by
                have : Sx.card ≤ Δ_a :=
                  (Finset.card_filter_le Ia _).trans (by rw [card_subInt _ _ _ hΔa_pos])
                exact_mod_cast this
              have hSy_card : (Sy.card : ℝ) ≤ (Δ_b : ℝ) := by
                have : Sy.card ≤ Δ_b :=
                  (Finset.card_filter_le Ib _).trans (by rw [card_subInt _ _ _ hΔb_pos])
                exact_mod_cast this
              have hu_sq_sum : (∑ y ∈ Sy, uF y ^ 2) ≤ (Δ_b : ℝ) := by
                calc (∑ y ∈ Sy, uF y ^ 2)
                    ≤ ∑ _y ∈ Sy, (1 : ℝ) := by
                      refine Finset.sum_le_sum fun y _ ↦ ?_
                      have habs_u : |uF y| ≤ 1 := by
                        dsimp [uF]
                        rw [abs_mul, abs_of_nonneg (pow_nonneg (by norm_num) _)]
                        calc ((2 : ℝ)⁻¹) ^ y.primeFactors.card * |betaCaseA D₀ a b y|
                            ≤ 1 * 1 := mul_le_mul (pow_le_one₀ (by norm_num) (by norm_num))
                                (abs_betaCaseA_le_one D₀ a b y) (abs_nonneg _) zero_le_one
                          _ = 1 := mul_one 1
                      obtain ⟨hu1, hu2⟩ := abs_le.mp habs_u
                      nlinarith
                  _ = (Sy.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
                  _ ≤ (Δ_b : ℝ) := hSy_card
              -- Expand ∑_{y ∈ Sy} vF(y)^2 into diagonal (x₁ = x₂) + off-diagonal (x₁ ≠ x₂)
              have hv_sq_sum :
                  (∑ y ∈ Sy, vF y ^ 2) ≤
                    (Δ_a : ℝ) * (Δ_b : ℝ) +
                      16 * C_J * ((2 : ℝ) ^ P₁₄.primeFactors.card) *
                        ((Δ_a : ℝ) ^ 2) * ((2 : ℝ) ^ (k b)) *
                        (((2 : ℝ) ^ (k a)) ^ (-(5 : ℝ) / 32)) := by
                have hswap_sq :
                    (∑ y ∈ Sy, vF y ^ 2) =
                      ∑ p ∈ Sx ×ˢ Sx,
                        (((4 : ℝ)⁻¹) ^ p.1.primeFactors.card *
                          ((4 : ℝ)⁻¹) ^ p.2.primeFactors.card *
                          alphaCaseA D₀ a b p.1 * alphaCaseA D₀ a b p.2) *
                        (∑ y ∈ Sy, ((4 : ℝ)⁻¹) ^ y.primeFactors.card *
                          (jacobiSym ((p.1 : ℤ) * (p.2 : ℤ)) y : ℝ)) := by
                  have hvy : ∀ y ∈ Sy,
                      vF y ^ 2 =
                        ∑ p ∈ Sx ×ˢ Sx,
                          (((4 : ℝ)⁻¹) ^ p.1.primeFactors.card *
                            ((4 : ℝ)⁻¹) ^ p.2.primeFactors.card *
                            alphaCaseA D₀ a b p.1 * alphaCaseA D₀ a b p.2) *
                          (((4 : ℝ)⁻¹) ^ y.primeFactors.card *
                            (jacobiSym ((p.1 : ℤ) * (p.2 : ℤ)) y : ℝ)) := by
                    intro y _
                    dsimp [vF]
                    rw [mul_pow, sq (∑ x ∈ Sx, _), Finset.sum_mul_sum, ← Finset.sum_product',
                      Finset.mul_sum]
                    have h4y : (((2 : ℝ)⁻¹) ^ y.primeFactors.card) ^ 2 =
                        ((4 : ℝ)⁻¹) ^ y.primeFactors.card := by
                      rw [sq, ← mul_pow]; norm_num
                    rw [h4y]
                    refine Finset.sum_congr rfl fun p _ ↦ ?_
                    rw [jacobiSym.mul_left, Int.cast_mul]
                    ring
                  rw [Finset.sum_congr rfl hvy, Finset.sum_comm]
                  refine Finset.sum_congr rfl fun p _ ↦ (Finset.mul_sum _ _ _).symm
                rw [hswap_sq, ← Finset.sum_filter_add_sum_filter_not (Sx ×ˢ Sx)
                  (fun p ↦ p.1 = p.2)]
                -- Diagonal p.1 = p.2: at most #Sx * #Sy ≤ Δ_a * Δ_b
                have hdiag :
                    (∑ p ∈ (Sx ×ˢ Sx).filter (fun p ↦ p.1 = p.2),
                      (((4 : ℝ)⁻¹) ^ p.1.primeFactors.card *
                        ((4 : ℝ)⁻¹) ^ p.2.primeFactors.card *
                        alphaCaseA D₀ a b p.1 * alphaCaseA D₀ a b p.2) *
                      (∑ y ∈ Sy, ((4 : ℝ)⁻¹) ^ y.primeFactors.card *
                        (jacobiSym ((p.1 : ℤ) * (p.2 : ℤ)) y : ℝ))) ≤
                    (Δ_a : ℝ) * (Δ_b : ℝ) := by
                  have hdiag_card : ((Sx ×ˢ Sx).filter (fun p ↦ p.1 = p.2)).card ≤ Sx.card := by
                    refine Finset.card_le_card_of_injOn Prod.fst
                      (fun p hp ↦ (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1)
                      (fun p₁ hp₁ p₂ hp₂ h1 ↦ Prod.ext h1
                        ((Finset.mem_filter.mp hp₁).2.symm.trans
                          (h1.trans (Finset.mem_filter.mp hp₂).2)))
                  calc _ ≤ ∑ p ∈ (Sx ×ˢ Sx).filter (fun p ↦ p.1 = p.2), (Δ_b : ℝ) := by
                        refine Finset.sum_le_sum fun p _ ↦ ?_
                        refine le_of_abs_le ?_
                        rw [abs_mul]
                        have hc1 : |((4 : ℝ)⁻¹) ^ p.1.primeFactors.card *
                            ((4 : ℝ)⁻¹) ^ p.2.primeFactors.card *
                            alphaCaseA D₀ a b p.1 * alphaCaseA D₀ a b p.2| ≤ 1 := by
                          rw [abs_mul, abs_mul, abs_mul,
                            abs_of_nonneg (pow_nonneg (by norm_num) _),
                            abs_of_nonneg (pow_nonneg (by norm_num) _)]
                          have h1 : ((4 : ℝ)⁻¹) ^ p.1.primeFactors.card ≤ 1 :=
                            pow_le_one₀ (by norm_num) (by norm_num)
                          have h2 : ((4 : ℝ)⁻¹) ^ p.2.primeFactors.card ≤ 1 :=
                            pow_le_one₀ (by norm_num) (by norm_num)
                          have h3 := abs_alphaCaseA_le_one D₀ a b p.1
                          have h4 := abs_alphaCaseA_le_one D₀ a b p.2
                          have h12 : ((4 : ℝ)⁻¹) ^ p.1.primeFactors.card *
                              ((4 : ℝ)⁻¹) ^ p.2.primeFactors.card ≤ 1 := by
                            nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ (4 : ℝ)⁻¹) p.2.primeFactors.card]
                          have h123 : ((4 : ℝ)⁻¹) ^ p.1.primeFactors.card *
                              ((4 : ℝ)⁻¹) ^ p.2.primeFactors.card * |alphaCaseA D₀ a b p.1| ≤ 1 := by
                            nlinarith [abs_nonneg (alphaCaseA D₀ a b p.1)]
                          nlinarith [abs_nonneg (alphaCaseA D₀ a b p.2)]
                        have hc2 : |∑ y ∈ Sy, ((4 : ℝ)⁻¹) ^ y.primeFactors.card *
                            (jacobiSym ((p.1 : ℤ) * (p.2 : ℤ)) y : ℝ)| ≤ (Δ_b : ℝ) := by
                          calc |∑ y ∈ Sy, _|
                              ≤ ∑ y ∈ Sy, |((4 : ℝ)⁻¹) ^ y.primeFactors.card *
                                  (jacobiSym ((p.1 : ℤ) * (p.2 : ℤ)) y : ℝ)| :=
                                Finset.abs_sum_le_sum_abs _ _
                            _ ≤ ∑ _y ∈ Sy, (1 : ℝ) := by
                                refine Finset.sum_le_sum fun y _ ↦ ?_
                                rw [abs_mul, abs_of_nonneg (pow_nonneg (by norm_num) _)]
                                have hy1 : ((4 : ℝ)⁻¹) ^ y.primeFactors.card ≤ 1 :=
                                  pow_le_one₀ (by norm_num) (by norm_num)
                                have hj1 : |(jacobiSym ((p.1 : ℤ) * (p.2 : ℤ)) y : ℝ)| ≤ 1 := by
                                  rcases jacobiSym.trichotomy ((p.1 : ℤ) * (p.2 : ℤ)) y with
                                    htri | htri | htri <;> rw [htri] <;> norm_num
                                nlinarith [abs_nonneg (jacobiSym ((p.1 : ℤ) * (p.2 : ℤ)) y : ℝ)]
                            _ = (Sy.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
                            _ ≤ (Δ_b : ℝ) := hSy_card
                        calc _ ≤ 1 * (Δ_b : ℝ) := mul_le_mul hc1 hc2 (abs_nonneg _) zero_le_one
                          _ = (Δ_b : ℝ) := one_mul _
                    _ = (((Sx ×ˢ Sx).filter (fun p ↦ p.1 = p.2)).card : ℝ) * (Δ_b : ℝ) := by
                        rw [Finset.sum_const, nsmul_eq_mul]
                    _ ≤ (Δ_a : ℝ) * (Δ_b : ℝ) := by
                        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                        exact (by exact_mod_cast hdiag_card : _ ≤ (Sx.card : ℝ)).trans hSx_card
                -- Off-diagonal p.1 ≠ p.2: apply abs_sum_admissibleAll_jacobiSym_interval_le to Q = p.1 * p.2
                have hoff :
                    (∑ p ∈ (Sx ×ˢ Sx).filter (fun p ↦ ¬p.1 = p.2),
                      (((4 : ℝ)⁻¹) ^ p.1.primeFactors.card *
                        ((4 : ℝ)⁻¹) ^ p.2.primeFactors.card *
                        alphaCaseA D₀ a b p.1 * alphaCaseA D₀ a b p.2) *
                      (∑ y ∈ Sy, ((4 : ℝ)⁻¹) ^ y.primeFactors.card *
                        (jacobiSym ((p.1 : ℤ) * (p.2 : ℤ)) y : ℝ))) ≤
                    16 * C_J * ((2 : ℝ) ^ P₁₄.primeFactors.card) *
                      ((Δ_a : ℝ) ^ 2) * ((2 : ℝ) ^ (k b)) *
                      (((2 : ℝ) ^ (k a)) ^ (-(5 : ℝ) / 32)) := by
                  have hLy_le_Uy : yMin uv.2 ≤ yMax uv.2 := by
                    dsimp [yMin, yMax]
                    have : (uv.2 + 1) * Δ_b = uv.2 * Δ_b + Δ_b := by ring
                    omega
                  have hUy_pos : 1 ≤ yMax uv.2 :=
                    le_trans (le_trans (Nat.one_le_pow _ _ (by decide)) (le_add_right le_rfl))
                      hLy_le_Uy
                  have hUy_lt : yMax uv.2 ≤ 2 * 2 ^ (k b) := by
                    dsimp [yMax]
                    have hv_le : uv.2 + 1 ≤ M := Finset.mem_range.mp hv_r
                    have hmul : (uv.2 + 1) * Δ_b ≤ M * Δ_b := Nat.mul_le_mul_right Δ_b hv_le
                    rw [hMΔb] at hmul; omega
                  calc _ ≤ ∑ _p ∈ (Sx ×ˢ Sx).filter (fun p ↦ ¬p.1 = p.2),
                        (16 * C_J * ((2 : ℝ) ^ P₁₄.primeFactors.card) *
                          ((2 : ℝ) ^ (k b)) * (((2 : ℝ) ^ (k a)) ^ (-(5 : ℝ) / 32))) := by
                        refine Finset.sum_le_sum fun p hp ↦ ?_
                        obtain ⟨hp_prod, hne_p⟩ := Finset.mem_filter.mp hp
                        obtain ⟨hp1_Sx, hp2_Sx⟩ := Finset.mem_product.mp hp_prod
                        obtain ⟨hp1_Ia, hadm_p1, _, _⟩ := Finset.mem_filter.mp hp1_Sx
                        obtain ⟨hp2_Ia, hadm_p2, _, _⟩ := Finset.mem_filter.mp hp2_Sx
                        obtain ⟨Q, hQ_def⟩ : ∃ Q : ℕ, p.1 * p.2 = Q := ⟨_, rfl⟩
                        have hQ_int : (p.1 : ℤ) * (p.2 : ℤ) = (Q : ℤ) := by
                          rw [← hQ_def, Nat.cast_mul]
                        have hQ_cop6 : Nat.Coprime Q 6 := by
                          rw [← hQ_def]; exact hadm_p1.coprime_six.mul_left hadm_p2.coprime_six
                        have hQ_nsq : ¬IsSquare Q := by
                          rw [← hQ_def]; exact not_isSquare_mul_of_squarefree_ne hadm_p1.1 hadm_p2.1 hne_p
                        have hjac_y := hCJ Q P₁₄ r_y (yMin uv.2) (yMax uv.2)
                          hQ_cop6 hQ_nsq hP_pos hLy_le_Uy hUy_pos
                        have hp_le : ∀ x ∈ Ia, x ≤ 2 * 2 ^ (k a) := by
                          intro x hx
                          have hu_le : uv.1 + 1 ≤ M := Finset.mem_range.mp hu_r
                          have hmul : (uv.1 + 1) * Δ_a ≤ M * Δ_a := Nat.mul_le_mul_right Δ_a hu_le
                          rw [hMΔa] at hmul
                          have := (Finset.mem_Icc.mp hx).2
                          omega
                        have hQ_rpow : (Q : ℝ) ^ ((1 : ℝ) / 64) ≤
                            2 * ((2 : ℝ) ^ (k a)) ^ ((1 : ℝ) / 32) := by
                          have hQ_le : (Q : ℝ) ≤
                              (2 * (2 : ℝ) ^ (k a)) ^ (2 : ℕ) := by
                            have hnat : Q ≤ (2 * 2 ^ (k a)) * (2 * 2 ^ (k a)) := by
                              rw [← hQ_def]
                              exact Nat.mul_le_mul (hp_le p.1 hp1_Ia) (hp_le p.2 hp2_Ia)
                            calc (Q : ℝ)
                                ≤ (((2 * 2 ^ (k a)) * (2 * 2 ^ (k a)) : ℕ) : ℝ) :=
                                  by exact_mod_cast hnat
                              _ = (2 * (2 : ℝ) ^ (k a)) ^ (2 : ℕ) := by push_cast; ring
                          calc (Q : ℝ) ^ ((1 : ℝ) / 64)
                              ≤ ((2 * (2 : ℝ) ^ (k a)) ^ (2 : ℕ)) ^ ((1 : ℝ) / 64) :=
                                Real.rpow_le_rpow (Nat.cast_nonneg _) hQ_le (by norm_num)
                            _ = (2 * (2 : ℝ) ^ (k a)) ^ ((1 : ℝ) / 32) := by
                                rw [← Real.rpow_natCast (2 * (2 : ℝ) ^ (k a)) 2,
                                  ← Real.rpow_mul (by positivity)]
                                norm_num
                            _ = (2 : ℝ) ^ ((1 : ℝ) / 32) *
                                  (((2 : ℝ) ^ (k a)) ^ ((1 : ℝ) / 32)) :=
                                Real.mul_rpow (by norm_num) (by positivity)
                            _ ≤ 2 * (((2 : ℝ) ^ (k a)) ^ ((1 : ℝ) / 32)) := by
                                refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                                calc (2 : ℝ) ^ ((1 : ℝ) / 32)
                                    ≤ (2 : ℝ) ^ (1 : ℝ) :=
                                      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
                                  _ = 2 := Real.rpow_one 2
                        have hUy_rpow : (yMax uv.2 : ℝ) ^ ((13 : ℝ) / 16) ≤
                            2 * ((2 : ℝ) ^ (k b)) * (((2 : ℝ) ^ (k b)) ^ (-(3 : ℝ) / 16)) := by
                          have hUr : (yMax uv.2 : ℝ) ≤ 2 * (2 : ℝ) ^ (k b) := by
                            have : (yMax uv.2 : ℝ) ≤ ((2 * 2 ^ (k b) : ℕ) : ℝ) :=
                              by exact_mod_cast hUy_lt
                            simpa using this
                          calc (yMax uv.2 : ℝ) ^ ((13 : ℝ) / 16)
                              ≤ (2 * (2 : ℝ) ^ (k b)) ^ ((13 : ℝ) / 16) :=
                                Real.rpow_le_rpow (Nat.cast_nonneg _) hUr (by norm_num)
                            _ = (2 : ℝ) ^ ((13 : ℝ) / 16) *
                                  (((2 : ℝ) ^ (k b)) ^ ((13 : ℝ) / 16)) :=
                                Real.mul_rpow (by norm_num) (by positivity)
                            _ ≤ 2 * (((2 : ℝ) ^ (k b)) ^ ((1 : ℝ) + (-(3 : ℝ) / 16))) := by
                                norm_num
                                refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                                calc (2 : ℝ) ^ ((13 : ℝ) / 16)
                                    ≤ (2 : ℝ) ^ (1 : ℝ) :=
                                      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
                                  _ = 2 := Real.rpow_one 2
                            _ = 2 * ((2 : ℝ) ^ (k b)) * (((2 : ℝ) ^ (k b)) ^ (-(3 : ℝ) / 16)) := by
                                rw [Real.rpow_add (by positivity), Real.rpow_one]; ring
                        have hkab_neg :
                            (((2 : ℝ) ^ (k a)) ^ ((1 : ℝ) / 32)) *
                              (((2 : ℝ) ^ (k b)) ^ (-(3 : ℝ) / 16)) ≤
                            (((2 : ℝ) ^ (k a)) ^ (-(5 : ℝ) / 32)) := by
                          have hkb_neg_le :
                              (((2 : ℝ) ^ (k b)) ^ (-(3 : ℝ) / 16)) ≤
                                (((2 : ℝ) ^ (k a)) ^ (-(3 : ℝ) / 16)) := by
                            rw [show -(3 : ℝ) / 16 = -((3 : ℝ) / 16) by ring,
                              Real.rpow_neg (by positivity), Real.rpow_neg (by positivity)]
                            exact inv_anti₀ (by positivity)
                              (Real.rpow_le_rpow (by positivity)
                                (pow_le_pow_right₀ (by norm_num) hka_le_kb) (by norm_num))
                          calc (((2 : ℝ) ^ (k a)) ^ ((1 : ℝ) / 32)) *
                                (((2 : ℝ) ^ (k b)) ^ (-(3 : ℝ) / 16))
                              ≤ (((2 : ℝ) ^ (k a)) ^ ((1 : ℝ) / 32)) *
                                  (((2 : ℝ) ^ (k a)) ^ (-(3 : ℝ) / 16)) :=
                                mul_le_mul_of_nonneg_left hkb_neg_le (by positivity)
                            _ = (((2 : ℝ) ^ (k a)) ^ (-(5 : ℝ) / 32)) := by
                                rw [← Real.rpow_add (by positivity)]; norm_num
                        refine le_of_abs_le ?_
                        rw [abs_mul]
                        have hc1 : |((4 : ℝ)⁻¹) ^ p.1.primeFactors.card *
                            ((4 : ℝ)⁻¹) ^ p.2.primeFactors.card *
                            alphaCaseA D₀ a b p.1 * alphaCaseA D₀ a b p.2| ≤ 1 := by
                          rw [abs_mul, abs_mul, abs_mul,
                            abs_of_nonneg (pow_nonneg (by norm_num) _),
                            abs_of_nonneg (pow_nonneg (by norm_num) _)]
                          have h1 : ((4 : ℝ)⁻¹) ^ p.1.primeFactors.card ≤ 1 :=
                            pow_le_one₀ (by norm_num) (by norm_num)
                          have h2 : ((4 : ℝ)⁻¹) ^ p.2.primeFactors.card ≤ 1 :=
                            pow_le_one₀ (by norm_num) (by norm_num)
                          have h3 := abs_alphaCaseA_le_one D₀ a b p.1
                          have h4 := abs_alphaCaseA_le_one D₀ a b p.2
                          have h12 : ((4 : ℝ)⁻¹) ^ p.1.primeFactors.card *
                              ((4 : ℝ)⁻¹) ^ p.2.primeFactors.card ≤ 1 := by
                            nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ (4 : ℝ)⁻¹) p.2.primeFactors.card]
                          have h123 : ((4 : ℝ)⁻¹) ^ p.1.primeFactors.card *
                              ((4 : ℝ)⁻¹) ^ p.2.primeFactors.card * |alphaCaseA D₀ a b p.1| ≤ 1 := by
                            nlinarith [abs_nonneg (alphaCaseA D₀ a b p.1)]
                          nlinarith [abs_nonneg (alphaCaseA D₀ a b p.2)]
                        have hsum_Q :
                            (∑ y ∈ Sy, ((4 : ℝ)⁻¹) ^ y.primeFactors.card *
                              (jacobiSym ((p.1 : ℤ) * (p.2 : ℤ)) y : ℝ)) =
                            ∑ n ∈ (Finset.Icc (yMin uv.2) (yMax uv.2)).filter
                                (fun n ↦ AdmissibleAll n ∧ n.Coprime P₁₄ ∧ (n : ZMod 24) = r_y),
                              ((4 : ℝ)⁻¹) ^ n.primeFactors.card * (jacobiSym (Q : ℤ) n : ℝ) := by
                          change (∑ y ∈ (Finset.Icc (yMin uv.2) (yMax uv.2)).filter
                              (fun n ↦ AdmissibleAll n ∧ n.Coprime P₁₄ ∧ (n : ZMod 24) = r_y), _) = _
                          refine Finset.sum_congr rfl fun y _ ↦ ?_
                          rw [hQ_int]
                        rw [hsum_Q]
                        calc _ ≤ 1 * (C_J * (Q : ℝ) ^ ((1 : ℝ) / 64) *
                              ((2 : ℝ) ^ P₁₄.primeFactors.card) *
                              (yMax uv.2 : ℝ) ^ ((13 : ℝ) / 16)) :=
                              mul_le_mul hc1 hjac_y (abs_nonneg _) zero_le_one
                          _ = (C_J * ((2 : ℝ) ^ P₁₄.primeFactors.card)) *
                                ((Q : ℝ) ^ ((1 : ℝ) / 64) *
                                  (yMax uv.2 : ℝ) ^ ((13 : ℝ) / 16)) := by ring
                          _ ≤ (C_J * ((2 : ℝ) ^ P₁₄.primeFactors.card)) *
                                ((2 * ((2 : ℝ) ^ (k a)) ^ ((1 : ℝ) / 32)) *
                                  (2 * ((2 : ℝ) ^ (k b)) *
                                    (((2 : ℝ) ^ (k b)) ^ (-(3 : ℝ) / 16)))) :=
                              mul_le_mul_of_nonneg_left
                                (mul_le_mul hQ_rpow hUy_rpow (by positivity) (by positivity))
                                (by positivity)
                          _ = 4 * C_J * ((2 : ℝ) ^ P₁₄.primeFactors.card) * ((2 : ℝ) ^ (k b)) *
                                ((((2 : ℝ) ^ (k a)) ^ ((1 : ℝ) / 32)) *
                                  (((2 : ℝ) ^ (k b)) ^ (-(3 : ℝ) / 16))) := by ring
                          _ ≤ 4 * C_J * ((2 : ℝ) ^ P₁₄.primeFactors.card) * ((2 : ℝ) ^ (k b)) *
                                (((2 : ℝ) ^ (k a)) ^ (-(5 : ℝ) / 32)) :=
                              mul_le_mul_of_nonneg_left hkab_neg (by positivity)
                          _ ≤ 16 * C_J * ((2 : ℝ) ^ P₁₄.primeFactors.card) * ((2 : ℝ) ^ (k b)) *
                                (((2 : ℝ) ^ (k a)) ^ (-(5 : ℝ) / 32)) := by
                              have : 0 ≤ C_J * ((2 : ℝ) ^ P₁₄.primeFactors.card) *
                                  ((2 : ℝ) ^ (k b)) * (((2 : ℝ) ^ (k a)) ^ (-(5 : ℝ) / 32)) :=
                                by positivity
                              linarith
                    _ = (((Sx ×ˢ Sx).filter (fun p ↦ ¬p.1 = p.2)).card : ℝ) *
                          (16 * C_J * ((2 : ℝ) ^ P₁₄.primeFactors.card) *
                            ((2 : ℝ) ^ (k b)) * (((2 : ℝ) ^ (k a)) ^ (-(5 : ℝ) / 32))) := by
                        rw [Finset.sum_const, nsmul_eq_mul]
                    _ ≤ ((Δ_a : ℝ) ^ 2) *
                          (16 * C_J * ((2 : ℝ) ^ P₁₄.primeFactors.card) *
                            ((2 : ℝ) ^ (k b)) * (((2 : ℝ) ^ (k a)) ^ (-(5 : ℝ) / 32))) := by
                        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                        have hcard_sq : ((Sx ×ˢ Sx).filter (fun p ↦ ¬p.1 = p.2)).card ≤ Sx.card ^ 2 := by
                          calc _ ≤ (Sx ×ˢ Sx).card := Finset.card_filter_le _ _
                            _ = Sx.card ^ 2 := by rw [Finset.card_product, sq]
                        calc (((Sx ×ˢ Sx).filter (fun p ↦ ¬p.1 = p.2)).card : ℝ)
                            ≤ (Sx.card : ℝ) ^ 2 := by exact_mod_cast hcard_sq
                          _ ≤ (Δ_a : ℝ) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hSx_card 2
                    _ = 16 * C_J * ((2 : ℝ) ^ P₁₄.primeFactors.card) *
                          ((Δ_a : ℝ) ^ 2) * ((2 : ℝ) ^ (k b)) *
                          (((2 : ℝ) ^ (k a)) ^ (-(5 : ℝ) / 32)) := by ring
                linarith
              -- Take square root via finset_sum_mul_sq_le & sqrt_add_le_sqrt_add_sqrt
              have hcs := finset_sum_mul_sq_le Sy uF vF
              have habs_cs :
                  |∑ y ∈ Sy, uF y * vF y| ≤
                    Real.sqrt (Δ_b : ℝ) *
                      (Real.sqrt ((Δ_a : ℝ) * (Δ_b : ℝ)) +
                        Real.sqrt (16 * C_J * ((2 : ℝ) ^ P₁₄.primeFactors.card) *
                          ((Δ_a : ℝ) ^ 2) * ((2 : ℝ) ^ (k b)) *
                          (((2 : ℝ) ^ (k a)) ^ (-(5 : ℝ) / 32)))) := by
                rw [← Real.sqrt_sq_eq_abs]
                calc Real.sqrt ((∑ y ∈ Sy, uF y * vF y) ^ 2)
                    ≤ Real.sqrt ((∑ y ∈ Sy, uF y ^ 2) * (∑ y ∈ Sy, vF y ^ 2)) :=
                      Real.sqrt_le_sqrt hcs
                  _ = Real.sqrt (∑ y ∈ Sy, uF y ^ 2) * Real.sqrt (∑ y ∈ Sy, vF y ^ 2) :=
                      Real.sqrt_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) _
                  _ ≤ Real.sqrt (Δ_b : ℝ) *
                        Real.sqrt ((Δ_a : ℝ) * (Δ_b : ℝ) +
                          16 * C_J * ((2 : ℝ) ^ P₁₄.primeFactors.card) *
                            ((Δ_a : ℝ) ^ 2) * ((2 : ℝ) ^ (k b)) *
                            (((2 : ℝ) ^ (k a)) ^ (-(5 : ℝ) / 32))) :=
                      mul_le_mul (Real.sqrt_le_sqrt hu_sq_sum) (Real.sqrt_le_sqrt hv_sq_sum)
                        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
                  _ ≤ Real.sqrt (Δ_b : ℝ) *
                        (Real.sqrt ((Δ_a : ℝ) * (Δ_b : ℝ)) +
                          Real.sqrt (16 * C_J * ((2 : ℝ) ^ P₁₄.primeFactors.card) *
                            ((Δ_a : ℝ) ^ 2) * ((2 : ℝ) ^ (k b)) *
                            (((2 : ℝ) ^ (k a)) ^ (-(5 : ℝ) / 32)))) :=
                      mul_le_mul_of_nonneg_left
                        (sqrt_add_le_sqrt_add_sqrt (by positivity) (by positivity))
                        (Real.sqrt_nonneg _)
              -- Simplify both square-root terms cleanly
              have hterm1 :
                  Real.sqrt (Δ_b : ℝ) * Real.sqrt ((Δ_a : ℝ) * (Δ_b : ℝ)) ≤
                    2 * ((2 : ℝ) ^ P₁₄.primeFactors.card) *
                      ((Δ_a : ℝ) * (Δ_b : ℝ)) * (M : ℝ) ^ ((1 : ℝ) / 2) *
                      (((2 : ℝ) ^ (k a)) ^ (-(5 : ℝ) / 64)) := by
                have hMΔa_r : (M : ℝ) * (Δ_a : ℝ) = (2 : ℝ) ^ (k a) := by
                  have : ((M * Δ_a : ℕ) : ℝ) = ((2 ^ (k a) : ℕ) : ℝ) := by rw [hMΔa]
                  simpa using this
                have hsqrt_Δa : Real.sqrt (Δ_a : ℝ) =
                    (Δ_a : ℝ) * (M : ℝ) ^ ((1 : ℝ) / 2) *
                      (((2 : ℝ) ^ (k a)) ^ (-(1 : ℝ) / 2)) := by
                  have hΔa_pos_r : (0 : ℝ) < (Δ_a : ℝ) := by positivity
                  have hM_pos_r : (0 : ℝ) < (M : ℝ) := by positivity
                  rw [Real.sqrt_eq_rpow, ← hMΔa_r,
                    Real.mul_rpow hM_pos_r.le hΔa_pos_r.le, mul_assoc]
                  have : (M : ℝ) ^ ((1 : ℝ) / 2) *
                      (((M : ℝ) ^ (-(1 : ℝ) / 2)) * ((Δ_a : ℝ) ^ (-(1 : ℝ) / 2))) =
                      (Δ_a : ℝ) ^ (-(1 : ℝ) / 2) := by
                    rw [← mul_assoc, ← Real.rpow_add hM_pos_r]
                    norm_num
                  rw [this]
                  calc (Δ_a : ℝ) ^ ((1 : ℝ) / 2)
                      = (Δ_a : ℝ) ^ ((1 : ℝ) + (-(1 : ℝ) / 2)) := by norm_num
                    _ = (Δ_a : ℝ) ^ (1 : ℝ) * (Δ_a : ℝ) ^ (-(1 : ℝ) / 2) :=
                        Real.rpow_add hΔa_pos_r _ _
                    _ = (Δ_a : ℝ) * (Δ_a : ℝ) ^ (-(1 : ℝ) / 2) := by rw [Real.rpow_one]
                have hlhs_eq :
                    Real.sqrt (Δ_b : ℝ) * Real.sqrt ((Δ_a : ℝ) * (Δ_b : ℝ)) =
                      ((Δ_a : ℝ) * (Δ_b : ℝ)) * (M : ℝ) ^ ((1 : ℝ) / 2) *
                        (((2 : ℝ) ^ (k a)) ^ (-(1 : ℝ) / 2)) := by
                  rw [Real.sqrt_mul (Nat.cast_nonneg Δ_a), mul_comm (Real.sqrt (Δ_a : ℝ)),
                    ← mul_assoc, Real.mul_self_sqrt (Nat.cast_nonneg Δ_b), hsqrt_Δa]
                  ring
                rw [hlhs_eq]
                have hexp_ka : (((2 : ℝ) ^ (k a)) ^ (-(1 : ℝ) / 2)) ≤
                    (((2 : ℝ) ^ (k a)) ^ (-(5 : ℝ) / 64)) :=
                  Real.rpow_le_rpow_of_exponent_le
                    (one_le_pow₀ (by norm_num)) (by norm_num)
                have h2P_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ P₁₄.primeFactors.card :=
                  one_le_pow₀ (by norm_num)
                have h1_le_2P : (1 : ℝ) ≤ 2 * ((2 : ℝ) ^ P₁₄.primeFactors.card) := by linarith
                calc ((Δ_a : ℝ) * (Δ_b : ℝ)) * (M : ℝ) ^ ((1 : ℝ) / 2) *
                      (((2 : ℝ) ^ (k a)) ^ (-(1 : ℝ) / 2))
                    ≤ ((Δ_a : ℝ) * (Δ_b : ℝ)) * (M : ℝ) ^ ((1 : ℝ) / 2) *
                        (((2 : ℝ) ^ (k a)) ^ (-(5 : ℝ) / 64)) :=
                      mul_le_mul_of_nonneg_left hexp_ka (by positivity)
                  _ = 1 * (((Δ_a : ℝ) * (Δ_b : ℝ)) * (M : ℝ) ^ ((1 : ℝ) / 2) *
                        (((2 : ℝ) ^ (k a)) ^ (-(5 : ℝ) / 64))) := (one_mul _).symm
                  _ ≤ (2 * ((2 : ℝ) ^ P₁₄.primeFactors.card)) *
                        (((Δ_a : ℝ) * (Δ_b : ℝ)) * (M : ℝ) ^ ((1 : ℝ) / 2) *
                          (((2 : ℝ) ^ (k a)) ^ (-(5 : ℝ) / 64))) :=
                      mul_le_mul_of_nonneg_right h1_le_2P (by positivity)
                  _ = 2 * ((2 : ℝ) ^ P₁₄.primeFactors.card) *
                        ((Δ_a : ℝ) * (Δ_b : ℝ)) * (M : ℝ) ^ ((1 : ℝ) / 2) *
                        (((2 : ℝ) ^ (k a)) ^ (-(5 : ℝ) / 64)) := by ring
              have hterm2 :
                  Real.sqrt (Δ_b : ℝ) *
                    Real.sqrt (16 * C_J * ((2 : ℝ) ^ P₁₄.primeFactors.card) *
                      ((Δ_a : ℝ) ^ 2) * ((2 : ℝ) ^ (k b)) *
                      (((2 : ℝ) ^ (k a)) ^ (-(5 : ℝ) / 32))) ≤
                    8 * Real.sqrt C_J * ((2 : ℝ) ^ P₁₄.primeFactors.card) *
                      ((Δ_a : ℝ) * (Δ_b : ℝ)) * (M : ℝ) ^ ((1 : ℝ) / 2) *
                      (((2 : ℝ) ^ (k a)) ^ (-(5 : ℝ) / 64)) := by
                have hMΔb_r : (2 : ℝ) ^ (k b) = (M : ℝ) * (Δ_b : ℝ) := by
                  have : ((2 ^ (k b) : ℕ) : ℝ) = ((M * Δ_b : ℕ) : ℝ) := by rw [hMΔb]
                  simpa using this
                have h2P_sq : ((2 : ℝ) ^ P₁₄.primeFactors.card) ≤
                    ((2 : ℝ) ^ P₁₄.primeFactors.card) ^ 2 := by
                  have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ P₁₄.primeFactors.card := one_le_pow₀ (by norm_num)
                  nlinarith
                have hinside_le :
                    16 * C_J * ((2 : ℝ) ^ P₁₄.primeFactors.card) *
                      ((Δ_a : ℝ) ^ 2) * ((2 : ℝ) ^ (k b)) *
                      (((2 : ℝ) ^ (k a)) ^ (-(5 : ℝ) / 32)) ≤
                    ((4 * Real.sqrt C_J * ((2 : ℝ) ^ P₁₄.primeFactors.card) * (Δ_a : ℝ) *
                        (((2 : ℝ) ^ (k a)) ^ (-(5 : ℝ) / 64))) ^ 2) *
                      ((M : ℝ) * (Δ_b : ℝ)) := by
                  rw [hMΔb_r]
                  have hsq_rpow : ((((2 : ℝ) ^ (k a)) ^ (-(5 : ℝ) / 64))) ^ 2 =
                      (((2 : ℝ) ^ (k a)) ^ (-(5 : ℝ) / 32)) := by
                    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]
                    norm_num
                  have hsq_CJ : (Real.sqrt C_J) ^ 2 = C_J := Real.sq_sqrt hCJ_pos.le
                  have hrew_rhs :
                      ((4 * Real.sqrt C_J * ((2 : ℝ) ^ P₁₄.primeFactors.card) * (Δ_a : ℝ) *
                          (((2 : ℝ) ^ (k a)) ^ (-(5 : ℝ) / 64))) ^ 2) *
                        ((M : ℝ) * (Δ_b : ℝ)) =
                      16 * (Real.sqrt C_J ^ 2) * (((2 : ℝ) ^ P₁₄.primeFactors.card) ^ 2) *
                        ((Δ_a : ℝ) ^ 2) * ((M : ℝ) * (Δ_b : ℝ)) *
                        (((((2 : ℝ) ^ (k a)) ^ (-(5 : ℝ) / 64))) ^ 2) := by ring
                  rw [hrew_rhs, hsq_CJ, hsq_rpow]
                  have hpos_fac : 0 ≤ 16 * C_J * ((Δ_a : ℝ) ^ 2) * ((M : ℝ) * (Δ_b : ℝ)) *
                      (((2 : ℝ) ^ (k a)) ^ (-(5 : ℝ) / 32)) := by positivity
                  nlinarith
                calc Real.sqrt (Δ_b : ℝ) *
                      Real.sqrt (16 * C_J * ((2 : ℝ) ^ P₁₄.primeFactors.card) *
                        ((Δ_a : ℝ) ^ 2) * ((2 : ℝ) ^ (k b)) *
                        (((2 : ℝ) ^ (k a)) ^ (-(5 : ℝ) / 32)))
                    ≤ Real.sqrt (Δ_b : ℝ) *
                        Real.sqrt (((4 * Real.sqrt C_J * ((2 : ℝ) ^ P₁₄.primeFactors.card) *
                            (Δ_a : ℝ) * (((2 : ℝ) ^ (k a)) ^ (-(5 : ℝ) / 64))) ^ 2) *
                          ((M : ℝ) * (Δ_b : ℝ))) :=
                      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hinside_le) (Real.sqrt_nonneg _)
                  _ = Real.sqrt (Δ_b : ℝ) *
                        ((4 * Real.sqrt C_J * ((2 : ℝ) ^ P₁₄.primeFactors.card) *
                            (Δ_a : ℝ) * (((2 : ℝ) ^ (k a)) ^ (-(5 : ℝ) / 64))) *
                          (Real.sqrt (M : ℝ) * Real.sqrt (Δ_b : ℝ))) := by
                      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity),
                        Real.sqrt_mul (Nat.cast_nonneg M)]
                  _ = 4 * Real.sqrt C_J * ((2 : ℝ) ^ P₁₄.primeFactors.card) *
                        ((Δ_a : ℝ) * (Real.sqrt (Δ_b : ℝ) * Real.sqrt (Δ_b : ℝ))) *
                        (M : ℝ) ^ ((1 : ℝ) / 2) *
                        (((2 : ℝ) ^ (k a)) ^ (-(5 : ℝ) / 64)) := by
                      rw [← Real.sqrt_eq_rpow]; ring
                  _ ≤ 8 * Real.sqrt C_J * ((2 : ℝ) ^ P₁₄.primeFactors.card) *
                        ((Δ_a : ℝ) * (Δ_b : ℝ)) * (M : ℝ) ^ ((1 : ℝ) / 2) *
                        (((2 : ℝ) ^ (k a)) ^ (-(5 : ℝ) / 64)) := by
                      rw [Real.mul_self_sqrt (Nat.cast_nonneg Δ_b)]
                      have : 0 ≤ Real.sqrt C_J * ((2 : ℝ) ^ P₁₄.primeFactors.card) *
                          ((Δ_a : ℝ) * (Δ_b : ℝ)) * (M : ℝ) ^ ((1 : ℝ) / 2) *
                          (((2 : ℝ) ^ (k a)) ^ (-(5 : ℝ) / 64)) := by positivity
                      linarith
              rw [mul_add] at habs_cs
              change |∑ y ∈ Sy, uF y * vF y| ≤ _
              exact habs_cs.trans ((add_le_add hterm1 hterm2).trans_eq (by ring))
            rw [hcell_decouple]
            calc |∑ r_x ∈ R4, _|
                ≤ ∑ r_x ∈ R4, |∑ y ∈ Ib.filter _, _| := Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ _r_x ∈ R4,
                    ((2 + 8 * Real.sqrt C_J) *
                      ((2 : ℝ) ^ P₁₄.primeFactors.card) *
                      ((Δ_a : ℝ) * (Δ_b : ℝ)) * (M : ℝ) ^ ((1 : ℝ) / 2) *
                      (((2 : ℝ) ^ (k a)) ^ (-(5 : ℝ) / 64))) :=
                  Finset.sum_le_sum hper_rx
              _ = (8 + 32 * Real.sqrt C_J) *
                    ((2 : ℝ) ^ P₁₄.primeFactors.card) *
                    ((Δ_a : ℝ) * (Δ_b : ℝ)) * (M : ℝ) ^ ((1 : ℝ) / 2) *
                    (((2 : ℝ) ^ (k a)) ^ (-(5 : ℝ) / 64)) := by
                  rw [Finset.sum_const, hR4_card, nsmul_eq_mul]; push_cast; ring
          -- Sum over ≤ M^2 interior cells
          have hint_card : (intCells.card : ℝ) ≤ (M : ℝ) ^ 2 := by
            have hnat : intCells.card ≤ M ^ 2 := by
              calc intCells.card ≤ cells.card := Finset.card_filter_le _ _
                _ = M ^ 2 := by simp [cells, sq]
            exact_mod_cast hnat
          have hM2_Δ : ((M : ℝ) ^ 2) * ((Δ_a : ℝ) * (Δ_b : ℝ)) ≤ (X : ℝ) / (P₁₄ : ℝ) := by
            have h1 : ((M : ℝ) ^ 2) * ((Δ_a : ℝ) * (Δ_b : ℝ)) =
                (((M * Δ_a : ℕ) : ℝ) * ((M * Δ_b : ℕ) : ℝ)) := by push_cast; ring
            rw [h1, hMΔa, hMΔb, ← Nat.cast_mul]
            refine (by exact_mod_cast hY_ge : ((2 ^ (k a) * 2 ^ (k b) : ℕ) : ℝ) ≤ (Y : ℝ)).trans ?_
            dsimp [Y]
            rw [le_div_iff₀ (by positivity)]
            exact_mod_cast Nat.div_mul_le_self X P₁₄
          have hlog_save :
              (M : ℝ) ^ ((1 : ℝ) / 2) * (((2 : ℝ) ^ (k a)) ^ (-(5 : ℝ) / 64)) ≤
                2 * (Real.log (X : ℝ)) ^ (-(37 : ℝ)) := by
            have hka_log : (Real.log (X : ℝ)) ^ (640 : ℕ) ≤ (2 : ℝ) ^ (k a) :=
              hk1_gt.le.trans (pow_le_pow_right₀ (by norm_num) hka_ge_k1)
            have hka_neg : (((2 : ℝ) ^ (k a)) ^ (-(5 : ℝ) / 64)) ≤
                (Real.log (X : ℝ)) ^ (-(50 : ℝ)) := by
              rw [show -(5 : ℝ) / 64 = -((5 : ℝ) / 64) by ring,
                Real.rpow_neg (by positivity), Real.rpow_neg hlogX_pos.le]
              have hinv := inv_anti₀ (Real.rpow_pos_of_pos (by positivity) ((5 : ℝ) / 64))
                (Real.rpow_le_rpow (by positivity) hka_log (by norm_num))
              refine hinv.trans_eq ?_
              rw [← Real.rpow_natCast (Real.log (X : ℝ)) 640, ← Real.rpow_mul hlogX_pos.le]
              norm_num
            rw [← Real.sqrt_eq_rpow]
            calc Real.sqrt (M : ℝ) * (((2 : ℝ) ^ (k a)) ^ (-(5 : ℝ) / 64))
                ≤ (2 * (Real.log (X : ℝ)) ^ (13 : ℕ)) * (Real.log (X : ℝ)) ^ (-(50 : ℝ)) :=
                  mul_le_mul hM_sqrt_le hka_neg (by positivity) (by positivity)
              _ = 2 * ((Real.log (X : ℝ)) ^ (13 : ℕ) * (Real.log (X : ℝ)) ^ (-(50 : ℝ))) := by ring
              _ = 2 * (Real.log (X : ℝ)) ^ (-(37 : ℝ)) := by
                  rw [← Real.rpow_natCast (Real.log (X : ℝ)) 13, ← Real.rpow_add hlogX_pos]
                  norm_num
          have hlog37_le26 : (Real.log (X : ℝ)) ^ (-(37 : ℝ)) ≤ (Real.log (X : ℝ)) ^ (-(26 : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le hlogX_ge1 (by norm_num)
          -- Wait: factor of 2 from hlog_save? Wait: in hper_rx we had (2 + 8 * √C_J) and 4 * (2 + 8 * √C_J) = 8 + 32 * √C_J!
          -- Wait: with 2 * (log X)^{-37} ≤ 2 * (log X)^{-26} — let's use log X > 2 so 2 * (log X)^{-37} = 2 * (log X)^{-11} * (log X)^{-26} ≤ (log X)^{-26}!!
          have h2_log37_le26 : 2 * (Real.log (X : ℝ)) ^ (-(37 : ℝ)) ≤
              (Real.log (X : ℝ)) ^ (-(26 : ℝ)) := by
            have h11 : 2 * (Real.log (X : ℝ)) ^ (-(11 : ℝ)) ≤ 1 := by
              rw [Real.rpow_neg hlogX_pos.le]
              have hge2 : (2 : ℝ) ≤ (Real.log (X : ℝ)) ^ (11 : ℝ) := by
                calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
                  _ ≤ (Real.log (X : ℝ)) ^ (1 : ℝ) :=
                      Real.rpow_le_rpow (by norm_num) hlogX_gt2.le zero_le_one
                  _ ≤ (Real.log (X : ℝ)) ^ (11 : ℝ) :=
                      Real.rpow_le_rpow_of_exponent_le hlogX_ge1 (by norm_num)
              rw [← div_eq_mul_inv, div_le_one (by positivity)]
              exact hge2
            calc 2 * (Real.log (X : ℝ)) ^ (-(37 : ℝ))
                = (2 * (Real.log (X : ℝ)) ^ (-(11 : ℝ))) * (Real.log (X : ℝ)) ^ (-(26 : ℝ)) := by
                  rw [mul_assoc, ← Real.rpow_add hlogX_pos]; norm_num
              _ ≤ 1 * (Real.log (X : ℝ)) ^ (-(26 : ℝ)) :=
                  mul_le_mul_of_nonneg_right h11 (by positivity)
              _ = (Real.log (X : ℝ)) ^ (-(26 : ℝ)) := one_mul _
          calc |∑ uv ∈ intCells, ∑ xy ∈ validXY.filter (fun xy ↦ cellOf xy = uv), fTerm xy|
              ≤ ∑ uv ∈ intCells, |∑ xy ∈ validXY.filter (fun xy ↦ cellOf xy = uv), fTerm xy| :=
                Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _uv ∈ intCells,
                  ((8 + 32 * Real.sqrt C_J) *
                    ((2 : ℝ) ^ P₁₄.primeFactors.card) *
                    ((Δ_a : ℝ) * (Δ_b : ℝ)) * (M : ℝ) ^ ((1 : ℝ) / 2) *
                    (((2 : ℝ) ^ (k a)) ^ (-(5 : ℝ) / 64))) :=
                Finset.sum_le_sum hper_int
            _ = (intCells.card : ℝ) *
                  ((8 + 32 * Real.sqrt C_J) *
                    ((2 : ℝ) ^ P₁₄.primeFactors.card) *
                    ((Δ_a : ℝ) * (Δ_b : ℝ)) * (M : ℝ) ^ ((1 : ℝ) / 2) *
                    (((2 : ℝ) ^ (k a)) ^ (-(5 : ℝ) / 64))) := by
                rw [Finset.sum_const, nsmul_eq_mul]
            _ = ((8 + 32 * Real.sqrt C_J) * ((2 : ℝ) ^ P₁₄.primeFactors.card)) *
                  ((intCells.card : ℝ) * ((Δ_a : ℝ) * (Δ_b : ℝ))) *
                  ((M : ℝ) ^ ((1 : ℝ) / 2) * (((2 : ℝ) ^ (k a)) ^ (-(5 : ℝ) / 64))) := by ring
            _ ≤ ((8 + 32 * Real.sqrt C_J) * ((2 : ℝ) ^ P₁₄.primeFactors.card)) *
                  ((X : ℝ) / (P₁₄ : ℝ)) * (Real.log (X : ℝ)) ^ (-(26 : ℝ)) := by
                have hc1 : (intCells.card : ℝ) * ((Δ_a : ℝ) * (Δ_b : ℝ)) ≤ (X : ℝ) / (P₁₄ : ℝ) :=
                  (mul_le_mul_of_nonneg_right hint_card (by positivity)).trans hM2_Δ
                have hc2 : (M : ℝ) ^ ((1 : ℝ) / 2) * (((2 : ℝ) ^ (k a)) ^ (-(5 : ℝ) / 64)) ≤
                    (Real.log (X : ℝ)) ^ (-(26 : ℝ)) := hlog_save.trans h2_log37_le26
                have hprod12 :
                    ((intCells.card : ℝ) * ((Δ_a : ℝ) * (Δ_b : ℝ))) *
                      ((M : ℝ) ^ ((1 : ℝ) / 2) * (((2 : ℝ) ^ (k a)) ^ (-(5 : ℝ) / 64))) ≤
                    ((X : ℝ) / (P₁₄ : ℝ)) * (Real.log (X : ℝ)) ^ (-(26 : ℝ)) :=
                  mul_le_mul hc1 hc2 (by positivity) (by positivity)
                calc ((8 + 32 * Real.sqrt C_J) * ((2 : ℝ) ^ P₁₄.primeFactors.card)) *
                      ((intCells.card : ℝ) * ((Δ_a : ℝ) * (Δ_b : ℝ))) *
                      ((M : ℝ) ^ ((1 : ℝ) / 2) * (((2 : ℝ) ^ (k a)) ^ (-(5 : ℝ) / 64)))
                    = ((8 + 32 * Real.sqrt C_J) * ((2 : ℝ) ^ P₁₄.primeFactors.card)) *
                        (((intCells.card : ℝ) * ((Δ_a : ℝ) * (Δ_b : ℝ))) *
                          ((M : ℝ) ^ ((1 : ℝ) / 2) * (((2 : ℝ) ^ (k a)) ^ (-(5 : ℝ) / 64)))) := by
                      ring
                  _ ≤ ((8 + 32 * Real.sqrt C_J) * ((2 : ℝ) ^ P₁₄.primeFactors.card)) *
                        (((X : ℝ) / (P₁₄ : ℝ)) * (Real.log (X : ℝ)) ^ (-(26 : ℝ))) :=
                      mul_le_mul_of_nonneg_left hprod12 (by positivity)
                  _ = ((8 + 32 * Real.sqrt C_J) * ((2 : ℝ) ^ P₁₄.primeFactors.card)) *
                        ((X : ℝ) / (P₁₄ : ℝ)) * (Real.log (X : ℝ)) ^ (-(26 : ℝ)) := by ring
            _ = (8 + 32 * Real.sqrt C_J) * ((2 : ℝ) ^ P₁₄.primeFactors.card) *
                  ((X : ℝ) / (P₁₄ : ℝ)) * (Real.log (X : ℝ)) ^ (-(26 : ℝ)) := by ring
        -- Combine interior + non-interior across cells
        rw [hbij_xy, ← Finset.sum_fiberwise_of_maps_to hmaps_cell,
          ← Finset.sum_filter_add_sum_filter_not cells (fun uv ↦ xMax uv.1 * yMax uv.2 ≤ Y),
          abs_mul, abs_mul, abs_of_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ (4 : ℝ)⁻¹) _)]
        have hs1 := abs_signRestA_le_one D₀ a b
        have h2P_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ P₁₄.primeFactors.card := one_le_pow₀ (by norm_num)
        have hnonInt_2P :
            4 * ((X : ℝ) / (P₁₄ : ℝ)) * (Real.log (X : ℝ)) ^ (-(26 : ℝ)) ≤
              4 * ((2 : ℝ) ^ P₁₄.primeFactors.card) *
                ((X : ℝ) / (P₁₄ : ℝ)) * (Real.log (X : ℝ)) ^ (-(26 : ℝ)) := by
          have : 0 ≤ ((X : ℝ) / (P₁₄ : ℝ)) * (Real.log (X : ℝ)) ^ (-(26 : ℝ)) := by positivity
          nlinarith
        have hpow_comb :
            ((4 : ℝ)⁻¹) ^ P₁₄.primeFactors.card * (2 : ℝ) ^ P₁₄.primeFactors.card =
              ((2 : ℝ)⁻¹) ^ P₁₄.primeFactors.card := by
          rw [← mul_pow]; norm_num
        calc (((4 : ℝ)⁻¹) ^ P₁₄.primeFactors.card * |signRestA D₀ a b|) *
              |(∑ uv ∈ intCells, ∑ xy ∈ validXY.filter (fun xy ↦ cellOf xy = uv), fTerm xy) +
                (∑ uv ∈ extBdryCells, ∑ xy ∈ validXY.filter (fun xy ↦ cellOf xy = uv), fTerm xy)|
            ≤ (((4 : ℝ)⁻¹) ^ P₁₄.primeFactors.card * 1) *
                (B_coef * ((2 : ℝ) ^ P₁₄.primeFactors.card) *
                  ((X : ℝ) / (P₁₄ : ℝ)) * (Real.log (X : ℝ)) ^ (-(26 : ℝ))) := by
              refine mul_le_mul (mul_le_mul_of_nonneg_left hs1 (by positivity)) ?_
                (abs_nonneg _) (by positivity)
              calc |(∑ uv ∈ intCells, _) + (∑ uv ∈ extBdryCells, _)|
                  ≤ |∑ uv ∈ intCells, _| + |∑ uv ∈ extBdryCells, _| := abs_add_le _ _
                _ ≤ B_coef * ((2 : ℝ) ^ P₁₄.primeFactors.card) *
                      ((X : ℝ) / (P₁₄ : ℝ)) * (Real.log (X : ℝ)) ^ (-(26 : ℝ)) := by
                    dsimp [B_coef]; linarith [hint_bound, hnonInt_bound, hnonInt_2P]
          _ = B_coef * (X : ℝ) * (Real.log (X : ℝ)) ^ (-(26 : ℝ)) *
                ((((4 : ℝ)⁻¹) ^ P₁₄.primeFactors.card * (2 : ℝ) ^ P₁₄.primeFactors.card)) /
                (P₁₄ : ℝ) := by ring
          _ = B_coef * (X : ℝ) * (Real.log (X : ℝ)) ^ (-(26 : ℝ)) *
                (((2 : ℝ)⁻¹) ^ P₁₄.primeFactors.card) / (P₁₄ : ℝ) := by rw [hpow_comb]
      · -- Y < 2^{k_a} * 2^{k_b}: fiber is empty!
        have hempty : F_k.filter (fun D ↦ projRest D = D₀) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro D hDFk hproj
          obtain ⟨hDA, hbox⟩ := Finset.mem_filter.mp hDFk
          obtain ⟨hDa, _, hleX, _⟩ := mem_validTuples_iff.mp (Finset.mem_filter.mp hDA).1
          have hadm_x : AdmissibleAll (D a) := (Finset.mem_filter.mp (hDa a)).2
          have hadm_y : AdmissibleAll (D b) := (Finset.mem_filter.mp (hDa b)).2
          have hx_ge := (Finset.mem_Icc.mp ((nat_log_two_eq_iff hadm_x.pos).mp (congrFun hbox a))).1
          have hy_ge := (Finset.mem_Icc.mp ((nat_log_two_eq_iff hadm_y.pos).mp (congrFun hbox b))).1
          have hrest_eq : ∏ c ∈ Rest, D c = P₁₄ := by
            rw [← hP₁₄_def]
            refine Finset.prod_congr rfl fun c hc ↦ ?_
            obtain ⟨hca, hcb⟩ := mem_restFin16_iff.mp hc
            have := congrFun hproj c
            simpa [projRest, hcb, hca] using this
          have hprod_all : ∏ c : Fin 16, D c = D a * D b * P₁₄ := by
            rw [prod_fin16_eq_prod_restFin16 D hab, hrest_eq]; ring
          have hxy_Y : D a * D b ≤ Y :=
            (Nat.le_div_iff_mul_le hP_pos).mpr (by rw [← hprod_all]; exact hleX)
          exact hY_ge ((Nat.mul_le_mul hx_ge hy_ge).trans hxy_Y)
        rw [hempty, Finset.sum_empty, abs_zero]
        dsimp [B_coef]; positivity
    -- Sum over D₀ ∈ restTuples grouped by P₁₄ ∈ (Icc 1 X).filter Squarefree (14^ω * 2^{-ω} = 7^ω)
    let P_sq := (Finset.Icc 1 X).filter Squarefree
    have hmaps_P : ∀ D₀ ∈ restTuples, (∏ c ∈ Rest, D₀ c) ∈ P_sq := by
      intro D₀ hD₀
      obtain ⟨hD₀_pi, hcop₀, hP_le_X⟩ := mem_restTuplesA_iff.mp hD₀
      have hadm_r : ∀ c ∈ Rest, AdmissibleAll (D₀ c) := fun c hc ↦ by
        obtain ⟨hca, hcb⟩ := mem_restFin16_iff.mp hc
        have hnot_ab : ¬(c = a ∨ c = b) := not_or.mpr ⟨hca, hcb⟩
        have := hD₀_pi c
        simp only [hnot_ab, ↓reduceIte, Finset.mem_filter] at this
        exact this.2
      obtain ⟨hadm_P, _⟩ := admissibleAll_prod_and_omega Rest D₀ hadm_r hcop₀
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hadm_P.pos, hP_le_X⟩, hadm_P.1⟩
    have hsub_tf : ∀ P ∈ P_sq,
        restTuples.filter (fun D₀ ↦ ∏ c ∈ Rest, D₀ c = P) ⊆ tupleFiber Rest P := by
      intro P hP D₀ hD₀
      obtain ⟨hP_Icc, _⟩ := Finset.mem_filter.mp hP
      have hP0 : P ≠ 0 := by have := (Finset.mem_Icc.mp hP_Icc).1; omega
      obtain ⟨hD₀_rt, hprod⟩ := Finset.mem_filter.mp hD₀
      obtain ⟨hD₀_pi, _, _⟩ := mem_restTuplesA_iff.mp hD₀_rt
      rw [tupleFiber, Finset.mem_filter, Fintype.mem_piFinset]
      refine ⟨fun c ↦ ?_, hprod⟩
      by_cases hcR : c ∈ Rest
      · simp only [hcR, ↓reduceIte, Nat.mem_divisors]
        exact ⟨hprod ▸ Finset.dvd_prod_of_mem D₀ hcR, hP0⟩
      · simp only [hcR, ↓reduceIte]
        have hcab : c = a ∨ c = b := by
          by_contra hnot; push Not at hnot
          exact hcR (mem_restFin16_iff.mpr ⟨hnot.1, hnot.2⟩)
        have := hD₀_pi c
        simpa [hcab] using this
    have hsum_P :
        (∑ D₀ ∈ restTuples,
          (((2 : ℝ)⁻¹) ^ (∏ c ∈ Rest, D₀ c).primeFactors.card) /
            ((∏ c ∈ Rest, D₀ c : ℕ) : ℝ)) ≤
        ((2 : ℝ) ^ (7 : ℕ)) * (Real.log (X : ℝ)) ^ (7 : ℕ) := by
      rw [← Finset.sum_fiberwise_of_maps_to hmaps_P]
      calc (∑ P ∈ P_sq, ∑ D₀ ∈ restTuples.filter (fun D₀ ↦ ∏ c ∈ Rest, D₀ c = P),
              (((2 : ℝ)⁻¹) ^ (∏ c ∈ Rest, D₀ c).primeFactors.card) /
                ((∏ c ∈ Rest, D₀ c : ℕ) : ℝ))
          ≤ ∑ P ∈ P_sq, ((7 : ℝ) ^ P.primeFactors.card) / (P : ℝ) := by
            refine Finset.sum_le_sum fun P hP ↦ ?_
            obtain ⟨hP_Icc, hP_sq⟩ := Finset.mem_filter.mp hP
            have hP0 : P ≠ 0 := by have := (Finset.mem_Icc.mp hP_Icc).1; omega
            have hcongr :
                (∑ D₀ ∈ restTuples.filter (fun D₀ ↦ ∏ c ∈ Rest, D₀ c = P),
                  (((2 : ℝ)⁻¹) ^ (∏ c ∈ Rest, D₀ c).primeFactors.card) /
                    ((∏ c ∈ Rest, D₀ c : ℕ) : ℝ)) =
                ((restTuples.filter (fun D₀ ↦ ∏ c ∈ Rest, D₀ c = P)).card : ℝ) *
                  ((((2 : ℝ)⁻¹) ^ P.primeFactors.card) / (P : ℝ)) := by
              rw [Finset.sum_congr rfl (fun D₀ hD₀ ↦ by rw [(Finset.mem_filter.mp hD₀).2]),
                Finset.sum_const, nsmul_eq_mul]
            rw [hcongr]
            have hcard_le :
                (restTuples.filter (fun D₀ ↦ ∏ c ∈ Rest, D₀ c = P)).card ≤
                  14 ^ P.primeFactors.card := by
              calc _ ≤ (tupleFiber Rest P).card := Finset.card_le_card (hsub_tf P hP)
                _ ≤ Rest.card ^ P.primeFactors.card := card_tupleFiber_le_pow_omega Rest hP_sq hP0
                _ = 14 ^ P.primeFactors.card := by rw [hRest_card]
            calc ((restTuples.filter (fun D₀ ↦ ∏ c ∈ Rest, D₀ c = P)).card : ℝ) *
                    ((((2 : ℝ)⁻¹) ^ P.primeFactors.card) / (P : ℝ))
                ≤ ((14 : ℝ) ^ P.primeFactors.card) *
                    ((((2 : ℝ)⁻¹) ^ P.primeFactors.card) / (P : ℝ)) := by
                  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                  exact_mod_cast hcard_le
              _ = (((14 * (2 : ℝ)⁻¹) ^ P.primeFactors.card)) / (P : ℝ) := by
                  rw [mul_pow]; ring
              _ = ((7 : ℝ) ^ P.primeFactors.card) / (P : ℝ) := by norm_num
        _ ≤ (1 + Real.log (X : ℝ)) ^ 7 := sum_pow_omega_div_self_le_log_pow 7 (by omega)
        _ ≤ (2 * Real.log (X : ℝ)) ^ (7 : ℕ) :=
            pow_le_pow_left₀ (by positivity) (by linarith) 7
        _ = ((2 : ℝ) ^ (7 : ℕ)) * (Real.log (X : ℝ)) ^ (7 : ℕ) := mul_pow _ _ 7
    rw [← Finset.sum_fiberwise_of_maps_to hmaps_rest]
    calc |∑ D₀ ∈ restTuples, ∑ D ∈ F_k.filter (fun D ↦ projRest D = D₀),
            (∏ a : Fin 16, ((4 : ℝ)⁻¹) ^ (D a).primeFactors.card) * pi3Term D|
        ≤ ∑ D₀ ∈ restTuples, |∑ D ∈ F_k.filter (fun D ↦ projRest D = D₀),
            (∏ a : Fin 16, ((4 : ℝ)⁻¹) ^ (D a).primeFactors.card) * pi3Term D| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ D₀ ∈ restTuples,
            (B_coef * (X : ℝ) * (Real.log (X : ℝ)) ^ (-(26 : ℝ)) *
              (((2 : ℝ)⁻¹) ^ (∏ c ∈ Rest, D₀ c).primeFactors.card) /
              ((∏ c ∈ Rest, D₀ c : ℕ) : ℝ)) :=
          Finset.sum_le_sum hinner_D0
      _ = (B_coef * (X : ℝ) * (Real.log (X : ℝ)) ^ (-(26 : ℝ))) *
            (∑ D₀ ∈ restTuples,
              (((2 : ℝ)⁻¹) ^ (∏ c ∈ Rest, D₀ c).primeFactors.card) /
                ((∏ c ∈ Rest, D₀ c : ℕ) : ℝ)) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ ≤ (B_coef * (X : ℝ) * (Real.log (X : ℝ)) ^ (-(26 : ℝ))) *
            (((2 : ℝ) ^ (7 : ℕ)) * (Real.log (X : ℝ)) ^ (7 : ℕ)) :=
          mul_le_mul_of_nonneg_left hsum_P (by dsimp [B_coef]; positivity)
      _ = B_coef * ((2 : ℝ) ^ (7 : ℕ)) * (X : ℝ) *
            ((Real.log (X : ℝ)) ^ (-(26 : ℝ)) * (Real.log (X : ℝ)) ^ (7 : ℕ)) := by ring
      _ = B_coef * ((2 : ℝ) ^ (7 : ℕ)) * (X : ℝ) * (Real.log (X : ℝ)) ^ (-(19 : ℝ)) := by
          rw [← Real.rpow_natCast (Real.log (X : ℝ)) 7, ← Real.rpow_add hlogX_pos]
          norm_num
  -- Sum over all k ∈ boxesA (≤ 3^16 (log X)^{16} boxes, net exponent 16 - 19 = -3 ≤ -5/8)
  have hboxesA_card : (boxesA.card : ℝ) ≤ ((3 : ℝ) ^ (16 : ℕ)) * (Real.log (X : ℝ)) ^ (16 : ℕ) :=
    (by exact_mod_cast (Finset.card_filter_le (allBoxes X) _) :
      (boxesA.card : ℝ) ≤ ((allBoxes X).card : ℝ)).trans (card_allBoxes_le hX16)
  have hlog_exp_le :
      (Real.log (X : ℝ)) ^ (16 : ℕ) * (Real.log (X : ℝ)) ^ (-(19 : ℝ)) ≤
        (Real.log (X : ℝ)) ^ (-(5 : ℝ) / 8) := by
    rw [← Real.rpow_natCast (Real.log (X : ℝ)) 16, ← Real.rpow_add hlogX_pos]
    exact Real.rpow_le_rpow_of_exponent_le hlogX_ge1 (by norm_num)
  rw [← Finset.sum_fiberwise_of_maps_to hmaps_box]
  calc |∑ k ∈ boxesA, ∑ D ∈ caseA.filter (fun D ↦ boxOf D = k),
          (∏ a : Fin 16, ((4 : ℝ)⁻¹) ^ (D a).primeFactors.card) * pi3Term D|
      ≤ ∑ k ∈ boxesA, |∑ D ∈ caseA.filter (fun D ↦ boxOf D = k),
          (∏ a : Fin 16, ((4 : ℝ)⁻¹) ^ (D a).primeFactors.card) * pi3Term D| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k ∈ boxesA,
          (B_coef * ((2 : ℝ) ^ (7 : ℕ)) * (X : ℝ) * (Real.log (X : ℝ)) ^ (-(19 : ℝ))) :=
        Finset.sum_le_sum hper_box
    _ = (boxesA.card : ℝ) *
          (B_coef * ((2 : ℝ) ^ (7 : ℕ)) * (X : ℝ) * (Real.log (X : ℝ)) ^ (-(19 : ℝ))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (((3 : ℝ) ^ (16 : ℕ)) * (Real.log (X : ℝ)) ^ (16 : ℕ)) *
          (B_coef * ((2 : ℝ) ^ (7 : ℕ)) * (X : ℝ) * (Real.log (X : ℝ)) ^ (-(19 : ℝ))) :=
        mul_le_mul_of_nonneg_right hboxesA_card (by dsimp [B_coef]; positivity)
    _ = C_A * (X : ℝ) *
          ((Real.log (X : ℝ)) ^ (16 : ℕ) * (Real.log (X : ℝ)) ^ (-(19 : ℝ))) := by
        dsimp [C_A]; ring
    _ ≤ C_A * (X : ℝ) * (Real.log (X : ℝ)) ^ (-(5 : ℝ) / 8) :=
        mul_le_mul_of_nonneg_left hlog_exp_le (by dsimp [C_A, B_coef]; positivity)

/-! ## Section 4: Master Asymptotic `2`-Selmer Moments and Rank-Density Corollaries -/

private theorem one_le_sixteen_mul_log_log_pow_four {X : ℕ} (hX : 16 ≤ X) :
    (1 : ℝ) ≤ 16 * (Real.log (Real.log (X : ℝ))) ^ 4 := by
  have hll := half_lt_log_log_of_ge_sixteen hX
  have hpow : ((1 / 2 : ℝ) ^ 4) ≤ (Real.log (Real.log (X : ℝ))) ^ 4 :=
    pow_le_pow_left₀ (by norm_num) hll.le 4
  linarith

/-- **Linked Jacobi-Symbol Oscillation Theorem**:
`∑_{n ∈ S(X, h)} pi3LinkedRem n = O(X (log X)^{-5/8} (log log X)^4)` uniformly for `h ∈ {5, 13}`
and all `X ≥ 16`. -/
theorem abs_sum_pi3LinkedRem_le :
    ∃ C : ℝ, 0 < C ∧ ∀ {h : ℕ}, (h = 5 ∨ h = 13) → ∀ X : ℕ, 16 ≤ X →
      |∑ n ∈ pi3SampleFinset h X, pi3LinkedRem n| ≤
        C * (X : ℝ) * (Real.log (X : ℝ)) ^ (-(5 : ℝ) / 8) *
          (Real.log (Real.log (X : ℝ))) ^ 4 := by
  obtain ⟨C_C, hCC_pos, X_C, hXC_16, hC⟩ := abs_sum_caseC_eventually_le
  obtain ⟨C_B, hCB_pos, hB⟩ := abs_sum_caseB_le
  obtain ⟨C_A, hCA_pos, hA⟩ := abs_sum_caseA_le
  let errFn (X : ℕ) : ℝ :=
    (X : ℝ) * (Real.log (X : ℝ)) ^ (-(5 : ℝ) / 8) * (Real.log (Real.log (X : ℝ))) ^ 4
  let finSet : Finset (ℕ × ℕ) := ({5, 13} : Finset ℕ) ×ˢ Finset.Ico 16 X_C
  let termFin (p : ℕ × ℕ) : ℝ :=
    |∑ n ∈ pi3SampleFinset p.1 p.2, pi3LinkedRem n| / errFn p.2
  let C_fin : ℝ := ∑ p ∈ finSet, termFin p
  have hCfin_nn : 0 ≤ C_fin := by
    refine Finset.sum_nonneg fun p hp ↦ ?_
    have hX16 : 16 ≤ p.2 := (Finset.mem_Ico.mp (Finset.mem_product.mp hp).2).1
    have hlog := two_lt_log_of_ge_sixteen hX16
    have hll := half_lt_log_log_of_ge_sixteen hX16
    exact div_nonneg (abs_nonneg _) (by dsimp [errFn]; positivity)
  let C_large : ℝ := C_C + 16 * C_B + 16 * C_A
  let C : ℝ := C_large + C_fin
  refine ⟨C, by dsimp [C, C_large]; positivity, fun {h} hh X hX16 ↦ ?_⟩
  have hX_pos : (0 : ℝ) < (X : ℝ) := by positivity
  have hlog := two_lt_log_of_ge_sixteen hX16
  have hll := half_lt_log_log_of_ge_sixteen hX16
  have herr_pos : 0 < errFn X := by dsimp [errFn]; positivity
  by_cases hX_ge : X_C ≤ X
  · rw [sum_pi3LinkedRem_eq_validTuples_sum]
    let linkedT := (validTuples h X).filter (fun D ↦ isUnlinkedSet (activeSupp D) = false)
    have hsplit1 :
        (∑ D ∈ linkedT, (∏ a : Fin 16, ((4 : ℝ)⁻¹) ^ (D a).primeFactors.card) * pi3Term D) =
          (∑ D ∈ (validTuples h X).filter
              (fun D ↦ isUnlinkedSet (activeSupp D) = false ∧
                ∀ b ∈ linkedSet (activeSupp D), D b < 2 ^ cutK₂ X),
            (∏ a : Fin 16, ((4 : ℝ)⁻¹) ^ (D a).primeFactors.card) * pi3Term D) +
          (∑ D ∈ (validTuples h X).filter
              (fun D ↦ isUnlinkedSet (activeSupp D) = false ∧
                ¬(∀ b ∈ linkedSet (activeSupp D), D b < 2 ^ cutK₂ X)),
            (∏ a : Fin 16, ((4 : ℝ)⁻¹) ^ (D a).primeFactors.card) * pi3Term D) := by
      rw [← Finset.sum_filter_add_sum_filter_not linkedT
        (fun D ↦ ∀ b ∈ linkedSet (activeSupp D), D b < 2 ^ cutK₂ X),
        Finset.filter_filter, Finset.filter_filter]
    let largeT := (validTuples h X).filter
      (fun D ↦ isUnlinkedSet (activeSupp D) = false ∧
        ¬(∀ b ∈ linkedSet (activeSupp D), D b < 2 ^ cutK₂ X))
    have hsplit2 :
        (∑ D ∈ largeT, (∏ a : Fin 16, ((4 : ℝ)⁻¹) ^ (D a).primeFactors.card) * pi3Term D) =
          (∑ D ∈ (validTuples h X).filter
              (fun D ↦ isUnlinkedSet (activeSupp D) = false ∧
                (¬∀ b ∈ linkedSet (activeSupp D), D b < 2 ^ cutK₂ X) ∧
                hasTwoMidLinked X (boxOf D)),
            (∏ a : Fin 16, ((4 : ℝ)⁻¹) ^ (D a).primeFactors.card) * pi3Term D) +
          (∑ D ∈ (validTuples h X).filter
              (fun D ↦ isUnlinkedSet (activeSupp D) = false ∧
                (¬∀ b ∈ linkedSet (activeSupp D), D b < 2 ^ cutK₂ X) ∧
                ¬hasTwoMidLinked X (boxOf D)),
            (∏ a : Fin 16, ((4 : ℝ)⁻¹) ^ (D a).primeFactors.card) * pi3Term D) := by
      rw [← Finset.sum_filter_add_sum_filter_not largeT
        (fun D ↦ hasTwoMidLinked X (boxOf D)),
        Finset.filter_filter, Finset.filter_filter]
      have hsL : (validTuples h X).filter
          (fun D ↦ (isUnlinkedSet (activeSupp D) = false ∧
            ¬(∀ b ∈ linkedSet (activeSupp D), D b < 2 ^ cutK₂ X)) ∧
            hasTwoMidLinked X (boxOf D)) =
          (validTuples h X).filter
          (fun D ↦ isUnlinkedSet (activeSupp D) = false ∧
            (¬∀ b ∈ linkedSet (activeSupp D), D b < 2 ^ cutK₂ X) ∧
            hasTwoMidLinked X (boxOf D)) := by
        ext D; simp only [Finset.mem_filter, and_assoc]
      have hsR : (validTuples h X).filter
          (fun D ↦ (isUnlinkedSet (activeSupp D) = false ∧
            ¬(∀ b ∈ linkedSet (activeSupp D), D b < 2 ^ cutK₂ X)) ∧
            ¬hasTwoMidLinked X (boxOf D)) =
          (validTuples h X).filter
          (fun D ↦ isUnlinkedSet (activeSupp D) = false ∧
            (¬∀ b ∈ linkedSet (activeSupp D), D b < 2 ^ cutK₂ X) ∧
            ¬hasTwoMidLinked X (boxOf D)) := by
        ext D; simp only [Finset.mem_filter, and_assoc]
      rw [hsL, hsR]
    rw [hsplit1, hsplit2]
    have hbC := hC h X hX_ge
    have hbB := hB hh X hX16
    have hbA := hA hh X hX16
    have h16ll := one_le_sixteen_mul_log_log_pow_four hX16
    have hbase_le :
        (X : ℝ) * (Real.log (X : ℝ)) ^ (-(5 : ℝ) / 8) ≤ 16 * errFn X := by
      dsimp [errFn]
      have hpos : 0 ≤ (X : ℝ) * (Real.log (X : ℝ)) ^ (-(5 : ℝ) / 8) := by positivity
      calc (X : ℝ) * (Real.log (X : ℝ)) ^ (-(5 : ℝ) / 8)
          = ((X : ℝ) * (Real.log (X : ℝ)) ^ (-(5 : ℝ) / 8)) * 1 := (mul_one _).symm
        _ ≤ ((X : ℝ) * (Real.log (X : ℝ)) ^ (-(5 : ℝ) / 8)) *
              (16 * (Real.log (Real.log (X : ℝ))) ^ 4) :=
            mul_le_mul_of_nonneg_left h16ll hpos
        _ = 16 * ((X : ℝ) * (Real.log (X : ℝ)) ^ (-(5 : ℝ) / 8) *
              (Real.log (Real.log (X : ℝ))) ^ 4) := by ring
    calc |(_ : ℝ) + ((_ : ℝ) + (_ : ℝ))|
        ≤ |∑ D ∈ (validTuples h X).filter
              (fun D ↦ isUnlinkedSet (activeSupp D) = false ∧
                ∀ b ∈ linkedSet (activeSupp D), D b < 2 ^ cutK₂ X), _| +
          (|∑ D ∈ (validTuples h X).filter
              (fun D ↦ isUnlinkedSet (activeSupp D) = false ∧
                (¬∀ b ∈ linkedSet (activeSupp D), D b < 2 ^ cutK₂ X) ∧
                hasTwoMidLinked X (boxOf D)), _| +
           |∑ D ∈ (validTuples h X).filter
              (fun D ↦ isUnlinkedSet (activeSupp D) = false ∧
                (¬∀ b ∈ linkedSet (activeSupp D), D b < 2 ^ cutK₂ X) ∧
                ¬hasTwoMidLinked X (boxOf D)), _|) :=
          (abs_add_le _ _).trans (add_le_add le_rfl (abs_add_le _ _))
      _ ≤ C_C * errFn X +
            (C_A * ((X : ℝ) * (Real.log (X : ℝ)) ^ (-(5 : ℝ) / 8)) +
             C_B * ((X : ℝ) * (Real.log (X : ℝ)) ^ (-(5 : ℝ) / 8))) := by
          have hbC' : |∑ D ∈ (validTuples h X).filter
              (fun D ↦ isUnlinkedSet (activeSupp D) = false ∧
                ∀ b ∈ linkedSet (activeSupp D), D b < 2 ^ cutK₂ X),
              (∏ a : Fin 16, ((4 : ℝ)⁻¹) ^ (D a).primeFactors.card) * pi3Term D| ≤
              C_C * errFn X := by
            refine hbC.trans_eq ?_
            dsimp [errFn]; ring
          have hbA' : |∑ D ∈ (validTuples h X).filter
              (fun D ↦ isUnlinkedSet (activeSupp D) = false ∧
                (¬∀ b ∈ linkedSet (activeSupp D), D b < 2 ^ cutK₂ X) ∧
                hasTwoMidLinked X (boxOf D)),
              (∏ a : Fin 16, ((4 : ℝ)⁻¹) ^ (D a).primeFactors.card) * pi3Term D| ≤
              C_A * ((X : ℝ) * (Real.log (X : ℝ)) ^ (-(5 : ℝ) / 8)) := by
            refine hbA.trans_eq (by ring)
          have hbB' : |∑ D ∈ (validTuples h X).filter
              (fun D ↦ isUnlinkedSet (activeSupp D) = false ∧
                (¬∀ b ∈ linkedSet (activeSupp D), D b < 2 ^ cutK₂ X) ∧
                ¬hasTwoMidLinked X (boxOf D)),
              (∏ a : Fin 16, ((4 : ℝ)⁻¹) ^ (D a).primeFactors.card) * pi3Term D| ≤
              C_B * ((X : ℝ) * (Real.log (X : ℝ)) ^ (-(5 : ℝ) / 8)) := by
            refine hbB.trans_eq (by ring)
          exact add_le_add hbC' (add_le_add hbA' hbB')
      _ ≤ (C_large + C_fin) * errFn X := by
          dsimp [C_large]
          nlinarith [hCA_pos, hCB_pos, hCfin_nn, herr_pos, hbase_le]
      _ = C * (X : ℝ) * (Real.log (X : ℝ)) ^ (-(5 : ℝ) / 8) *
            (Real.log (Real.log (X : ℝ))) ^ 4 := by dsimp [C, errFn]; ring
  · -- Finite range 16 ≤ X < X_C
    have hp_mem : (h, X) ∈ finSet := by
      rw [Finset.mem_product]
      refine ⟨?_, Finset.mem_Ico.mpr ⟨hX16, by omega⟩⟩
      rcases hh with rfl | rfl <;> simp
    have hdiv_le : termFin (h, X) ≤ C_fin := by
      refine Finset.single_le_sum (f := termFin) (fun q hq ↦ ?_) hp_mem
      have hq16 : 16 ≤ q.2 := (Finset.mem_Ico.mp (Finset.mem_product.mp hq).2).1
      have hl1 := two_lt_log_of_ge_sixteen hq16
      have hl2 := half_lt_log_log_of_ge_sixteen hq16
      have heq_pos : 0 < errFn q.2 := by dsimp [errFn]; positivity
      exact div_nonneg (abs_nonneg _) heq_pos.le
    have hmul_le : |∑ n ∈ pi3SampleFinset h X, pi3LinkedRem n| ≤ C_fin * errFn X :=
      (div_le_iff₀ herr_pos).mp hdiv_le
    calc |∑ n ∈ pi3SampleFinset h X, pi3LinkedRem n|
        ≤ C_fin * errFn X := hmul_le
      _ ≤ (C_large + C_fin) * errFn X := by
          have : 0 ≤ C_large := by dsimp [C_large]; positivity
          nlinarith
      _ = C * (X : ℝ) * (Real.log (X : ℝ)) ^ (-(5 : ℝ) / 8) *
            (Real.log (Real.log (X : ℝ))) ^ 4 := by dsimp [C, errFn]; ring

/-- **Refutation and Exact Replacement of Bhowmick–Pal Theorem 1.2 (`2^{s(E_{n, π/3})}` Moment)**:
Relative to `TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis`, for `h ∈ {5, 13}` and all `X ≥ 16`,
`∑_{n ∈ S(X, h)} 2^{s(E_{n, π/3})} = (4 or 5) · # S(X, h) + O(X (log X)^{-5/8} (log log X)^4)`,
with true main constants **`4`** (`h = 5`) and **`5`** (`h = 13`), refuting the claimed constant `9`. -/
theorem abs_sum_two_pow_selmerRankPi3_sub_main_le :
    ∃ C : ℝ, 0 < C ∧ ∀ {h : ℕ}, (h = 5 ∨ h = 13) → ∀ X : ℕ, 16 ≤ X →
      |(∑ n ∈ pi3SampleFinset h X, (2 : ℝ) ^ selmerRankPi3 n) -
        (if h = 5 then (4 : ℝ) else 5) * ((pi3SampleFinset h X).card : ℝ)| ≤
      C * (X : ℝ) * (Real.log (X : ℝ)) ^ (-(5 : ℝ) / 8) *
        (Real.log (Real.log (X : ℝ))) ^ 4 := by
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := sum_half_pow_omegaFiveMod12_le
  obtain ⟨C₂, hC₂_pos, hC₂⟩ := sum_omegaFiveMod12_eq_zero_le
  obtain ⟨C₃, hC₃_pos, hC₃⟩ := sum_three_quarters_pow_omega_le
  obtain ⟨C₄, hC₄_pos, hC₄⟩ := abs_sum_pi3LinkedRem_le
  let C : ℝ := (2 : ℝ)⁻¹ * (16 * (8 * C₁ + 6 * C₂ + 13440 * C₃) + C₄)
  refine ⟨C, by dsimp [C]; positivity, fun {h} hh X hX16 ↦ ?_⟩
  have hX3 : 3 ≤ X := by omega
  have hlog := two_lt_log_of_ge_sixteen hX16
  have hll := half_lt_log_log_of_ge_sixteen hX16
  have h16ll := one_le_sixteen_mul_log_log_pow_four hX16
  let errFn : ℝ :=
    (X : ℝ) * (Real.log (X : ℝ)) ^ (-(5 : ℝ) / 8) * (Real.log (Real.log (X : ℝ))) ^ 4
  have hbase_le : (X : ℝ) * (Real.log (X : ℝ)) ^ (-(5 : ℝ) / 8) ≤ 16 * errFn := by
    dsimp [errFn]
    have hpos : 0 ≤ (X : ℝ) * (Real.log (X : ℝ)) ^ (-(5 : ℝ) / 8) := by positivity
    calc (X : ℝ) * (Real.log (X : ℝ)) ^ (-(5 : ℝ) / 8)
        = ((X : ℝ) * (Real.log (X : ℝ)) ^ (-(5 : ℝ) / 8)) * 1 := (mul_one _).symm
      _ ≤ ((X : ℝ) * (Real.log (X : ℝ)) ^ (-(5 : ℝ) / 8)) *
            (16 * (Real.log (Real.log (X : ℝ))) ^ 4) :=
          mul_le_mul_of_nonneg_left h16ll hpos
      _ = 16 * ((X : ℝ) * (Real.log (X : ℝ)) ^ (-(5 : ℝ) / 8) *
            (Real.log (Real.log (X : ℝ))) ^ 4) := by ring
  have hident :
      2 * ((∑ n ∈ pi3SampleFinset h X, (2 : ℝ) ^ selmerRankPi3 n) -
            (if h = 5 then (4 : ℝ) else 5) * ((pi3SampleFinset h X).card : ℝ)) =
        8 * (∑ n ∈ pi3SampleFinset h X, ((2 : ℝ)⁻¹) ^ omegaFiveMod12 n) +
        6 * (∑ n ∈ pi3SampleFinset h X, if omegaFiveMod12 n = 0 then (1 : ℝ) else 0) +
        (∑ n ∈ pi3SampleFinset h X, pi3SmallUnlinkedRem n) +
        (∑ n ∈ pi3SampleFinset h X, pi3LinkedRem n) := by
    have hpt : ∀ n ∈ pi3SampleFinset h X,
        2 * ((2 : ℝ) ^ selmerRankPi3 n) - (if h = 5 then (8 : ℝ) else 10) =
          8 * ((2 : ℝ)⁻¹) ^ omegaFiveMod12 n +
          6 * (if omegaFiveMod12 n = 0 then (1 : ℝ) else 0) +
          pi3SmallUnlinkedRem n + pi3LinkedRem n := by
      intro n hn
      have hadm := (mem_pi3SampleFinset_iff.mp hn).2.2
      have hmain := two_mul_two_pow_selmerRankPi3_eq_main_plus_rem hh hadm
      have h6 : (if omegaFiveMod12 n = 0 then (6 : ℝ) else 0) =
          6 * (if omegaFiveMod12 n = 0 then (1 : ℝ) else 0) := by split_ifs <;> ring
      linarith
    have hsum_pt := Finset.sum_congr rfl hpt
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_const, nsmul_eq_mul] at hsum_pt
    have h8_10 : ((pi3SampleFinset h X).card : ℝ) * (if h = 5 then (8 : ℝ) else 10) =
        2 * ((if h = 5 then (4 : ℝ) else 5) * ((pi3SampleFinset h X).card : ℝ)) := by
      split_ifs <;> ring
    linarith
  have habs_small :
      |∑ n ∈ pi3SampleFinset h X, pi3SmallUnlinkedRem n| ≤
        13440 * C₃ * ((X : ℝ) * (Real.log (X : ℝ)) ^ (-(5 : ℝ) / 8)) := by
    calc |∑ n ∈ pi3SampleFinset h X, pi3SmallUnlinkedRem n|
        ≤ ∑ n ∈ pi3SampleFinset h X, |pi3SmallUnlinkedRem n| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ n ∈ pi3SampleFinset h X, 13440 * ((3 : ℝ) / 4) ^ n.primeFactors.card :=
          Finset.sum_le_sum fun n hn ↦
            abs_pi3SmallUnlinkedRem_le hh (mem_pi3SampleFinset_iff.mp hn).2.2
      _ = 13440 * (∑ n ∈ pi3SampleFinset h X, ((3 : ℝ) / 4) ^ n.primeFactors.card) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ 13440 * (C₃ * (X : ℝ) * (Real.log (X : ℝ)) ^ (-(5 : ℝ) / 8)) :=
          mul_le_mul_of_nonneg_left (hC₃ h X hX3) (by norm_num)
      _ = 13440 * C₃ * ((X : ℝ) * (Real.log (X : ℝ)) ^ (-(5 : ℝ) / 8)) := by ring
  have h1_nn : 0 ≤ ∑ n ∈ pi3SampleFinset h X, ((2 : ℝ)⁻¹) ^ omegaFiveMod12 n :=
    Finset.sum_nonneg fun _ _ ↦ by positivity
  have h2_nn : 0 ≤ ∑ n ∈ pi3SampleFinset h X, if omegaFiveMod12 n = 0 then (1 : ℝ) else 0 :=
    Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity
  have h2abs :
      2 * |(∑ n ∈ pi3SampleFinset h X, (2 : ℝ) ^ selmerRankPi3 n) -
            (if h = 5 then (4 : ℝ) else 5) * ((pi3SampleFinset h X).card : ℝ)| ≤
        (16 * (8 * C₁ + 6 * C₂ + 13440 * C₃) + C₄) * errFn := by
    have habs_eq :
        2 * |(∑ n ∈ pi3SampleFinset h X, (2 : ℝ) ^ selmerRankPi3 n) -
              (if h = 5 then (4 : ℝ) else 5) * ((pi3SampleFinset h X).card : ℝ)| =
          |2 * ((∑ n ∈ pi3SampleFinset h X, (2 : ℝ) ^ selmerRankPi3 n) -
                (if h = 5 then (4 : ℝ) else 5) * ((pi3SampleFinset h X).card : ℝ))| := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    rw [habs_eq, hident]
    have hb1 := hC₁ h X hX3
    have hb2 := hC₂ h X hX3
    have hb4 := hC₄ hh X hX16
    calc |8 * (∑ n ∈ pi3SampleFinset h X, ((2 : ℝ)⁻¹) ^ omegaFiveMod12 n) +
            6 * (∑ n ∈ pi3SampleFinset h X, if omegaFiveMod12 n = 0 then (1 : ℝ) else 0) +
            (∑ n ∈ pi3SampleFinset h X, pi3SmallUnlinkedRem n) +
            (∑ n ∈ pi3SampleFinset h X, pi3LinkedRem n)|
        ≤ |8 * (∑ n ∈ pi3SampleFinset h X, ((2 : ℝ)⁻¹) ^ omegaFiveMod12 n) +
            6 * (∑ n ∈ pi3SampleFinset h X, if omegaFiveMod12 n = 0 then (1 : ℝ) else 0)| +
          |∑ n ∈ pi3SampleFinset h X, pi3SmallUnlinkedRem n| +
          |∑ n ∈ pi3SampleFinset h X, pi3LinkedRem n| := by
          have t1 := abs_add_le
            (8 * (∑ n ∈ pi3SampleFinset h X, ((2 : ℝ)⁻¹) ^ omegaFiveMod12 n) +
              6 * (∑ n ∈ pi3SampleFinset h X, if omegaFiveMod12 n = 0 then (1 : ℝ) else 0) +
              (∑ n ∈ pi3SampleFinset h X, pi3SmallUnlinkedRem n))
            (∑ n ∈ pi3SampleFinset h X, pi3LinkedRem n)
          have t2 := abs_add_le
            (8 * (∑ n ∈ pi3SampleFinset h X, ((2 : ℝ)⁻¹) ^ omegaFiveMod12 n) +
              6 * (∑ n ∈ pi3SampleFinset h X, if omegaFiveMod12 n = 0 then (1 : ℝ) else 0))
            (∑ n ∈ pi3SampleFinset h X, pi3SmallUnlinkedRem n)
          linarith
      _ = 8 * (∑ n ∈ pi3SampleFinset h X, ((2 : ℝ)⁻¹) ^ omegaFiveMod12 n) +
          6 * (∑ n ∈ pi3SampleFinset h X, if omegaFiveMod12 n = 0 then (1 : ℝ) else 0) +
          |∑ n ∈ pi3SampleFinset h X, pi3SmallUnlinkedRem n| +
          |∑ n ∈ pi3SampleFinset h X, pi3LinkedRem n| := by
          rw [abs_of_nonneg (by positivity)]
      _ ≤ (8 * C₁ + 6 * C₂ + 13440 * C₃) * ((X : ℝ) * (Real.log (X : ℝ)) ^ (-(5 : ℝ) / 8)) +
          C₄ * errFn := by
          dsimp [errFn] at hb4 ⊢
          linarith
      _ ≤ (16 * (8 * C₁ + 6 * C₂ + 13440 * C₃) + C₄) * errFn := by
          nlinarith [hC₁_pos, hC₂_pos, hC₃_pos, hbase_le]
  have hgoal :
      |(∑ n ∈ pi3SampleFinset h X, (2 : ℝ) ^ selmerRankPi3 n) -
        (if h = 5 then (4 : ℝ) else 5) * ((pi3SampleFinset h X).card : ℝ)| ≤ C * errFn := by
    dsimp [C]; linarith
  simpa [errFn, mul_assoc] using hgoal

/-- **`2`-Selmer Cardinality Moment Scaling (`# Sel^{(2)}(E_{n, π/3}/ℚ) = 4 · 2^{s(E_{n, π/3})}`)**:
converts any upper bound `E` on `|(∑_{n ∈ S(X, h)} 2^{s(E_{n, π/3})}) - (4 or 5) · # S(X, h)|`
into the `4 · E` bound on `|(∑_{n ∈ S(X, h)} # Sel^{(2)}(E_{n, π/3}/ℚ)) - (16 or 20) · # S(X, h)|`. -/
theorem abs_sum_selmerCardPi3_sub_main_le_of_rank_bound {h X : ℕ} (hh : h = 5 ∨ h = 13)
    {E : ℝ}
    (hE : |(∑ n ∈ pi3SampleFinset h X, (2 : ℝ) ^ selmerRankPi3 n) -
      (if h = 5 then (4 : ℝ) else 5) * ((pi3SampleFinset h X).card : ℝ)| ≤ E) :
    |(∑ n ∈ pi3SampleFinset h X, (selmerCardPi3 n : ℝ)) -
      (if h = 5 then (16 : ℝ) else 20) * ((pi3SampleFinset h X).card : ℝ)| ≤ 4 * E := by
  have hrew :
      (∑ n ∈ pi3SampleFinset h X, (selmerCardPi3 n : ℝ)) -
        (if h = 5 then (16 : ℝ) else 20) * ((pi3SampleFinset h X).card : ℝ) =
      4 * ((∑ n ∈ pi3SampleFinset h X, (2 : ℝ) ^ selmerRankPi3 n) -
        (if h = 5 then (4 : ℝ) else 5) * ((pi3SampleFinset h X).card : ℝ)) := by
    have hpt : ∀ n ∈ pi3SampleFinset h X,
        (selmerCardPi3 n : ℝ) = 4 * (2 : ℝ) ^ selmerRankPi3 n := fun n hn ↦ by
      exact_mod_cast (selmerCardPi3_eq_four_mul_two_pow hh (mem_pi3SampleFinset_iff.mp hn).2.2).1
    rw [Finset.sum_congr rfl hpt, ← Finset.mul_sum]
    split_ifs <;> ring
  rw [hrew, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  exact mul_le_mul_of_nonneg_left hE (by norm_num)

/-- **Exact `(2π/3)`-Congruent `2`-Selmer Moment (`8` on `S(X, 5)`, `10` on `S(X, 13)`)**:
combining `abs_sum_two_pow_selmerRankPi3_sub_main_le` with `selmerRankTwoPi3_eq_succ`
(cf. Bhowmick, *Proc. Math. Sci.* 136:61, Dec 7, 2026). -/
theorem abs_sum_two_pow_selmerRankTwoPi3_sub_main_le :
    ∃ C : ℝ, 0 < C ∧ ∀ {h : ℕ}, (h = 5 ∨ h = 13) → ∀ X : ℕ, 16 ≤ X →
      |(∑ n ∈ pi3SampleFinset h X, (2 : ℝ) ^ selmerRankTwoPi3 n) -
        (if h = 5 then (8 : ℝ) else 10) * ((pi3SampleFinset h X).card : ℝ)| ≤
      C * (X : ℝ) * (Real.log (X : ℝ)) ^ (-(5 : ℝ) / 8) *
        (Real.log (Real.log (X : ℝ))) ^ 4 := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := abs_sum_two_pow_selmerRankPi3_sub_main_le
  refine ⟨2 * C₀, by positivity, fun {h} hh X hX16 ↦ ?_⟩
  have hrew :
      (∑ n ∈ pi3SampleFinset h X, (2 : ℝ) ^ selmerRankTwoPi3 n) -
        (if h = 5 then (8 : ℝ) else 10) * ((pi3SampleFinset h X).card : ℝ) =
      2 * ((∑ n ∈ pi3SampleFinset h X, (2 : ℝ) ^ selmerRankPi3 n) -
        (if h = 5 then (4 : ℝ) else 5) * ((pi3SampleFinset h X).card : ℝ)) := by
    have hpt : ∀ n ∈ pi3SampleFinset h X,
        (2 : ℝ) ^ selmerRankTwoPi3 n = 2 * (2 : ℝ) ^ selmerRankPi3 n := by
      intro n hn
      rw [selmerRankTwoPi3_eq_succ hh (mem_pi3SampleFinset_iff.mp hn).2.2, pow_succ']
    rw [Finset.sum_congr rfl hpt, ← Finset.mul_sum]
    split_ifs <;> ring
  rw [hrew, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  calc 2 * |(∑ n ∈ pi3SampleFinset h X, (2 : ℝ) ^ selmerRankPi3 n) -
          (if h = 5 then (4 : ℝ) else 5) * ((pi3SampleFinset h X).card : ℝ)|
      ≤ 2 * (C₀ * (X : ℝ) * (Real.log (X : ℝ)) ^ (-(5 : ℝ) / 8) *
          (Real.log (Real.log (X : ℝ))) ^ 4) :=
        mul_le_mul_of_nonneg_left (hC₀ hh X hX16) (by norm_num)
    _ = (2 * C₀) * (X : ℝ) * (Real.log (X : ℝ)) ^ (-(5 : ℝ) / 8) *
          (Real.log (Real.log (X : ℝ))) ^ 4 := by ring

/-- **Quantitative Normalized Average Theorem (`O((log X)^{-1/8} (log log X)^4)`)**:
combining `abs_sum_two_pow_selmerRankPi3_sub_main_le` with `card_pi3SampleFinset_lower_bound`. -/
theorem avg_two_pow_selmerRankPi3_sub_le :
    ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, 16 ≤ X₀ ∧
      ∀ {h : ℕ}, (h = 5 ∨ h = 13) → ∀ X : ℕ, X₀ ≤ X →
        0 < (pi3SampleFinset h X).card ∧
        |(∑ n ∈ pi3SampleFinset h X, (2 : ℝ) ^ selmerRankPi3 n) /
            ((pi3SampleFinset h X).card : ℝ) - (if h = 5 then (4 : ℝ) else 5)| ≤
          C * (Real.log (X : ℝ)) ^ (-(1 : ℝ) / 8) *
            (Real.log (Real.log (X : ℝ))) ^ 4 := by
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := abs_sum_two_pow_selmerRankPi3_sub_main_le
  obtain ⟨c₀, hc₀_pos, X₁, hX₁⟩ := card_pi3SampleFinset_lower_bound
  let X₀ : ℕ := max 16 X₁
  refine ⟨C₁ / c₀, by positivity, X₀, le_max_left 16 X₁, fun {h} hh X hX ↦ ?_⟩
  have hX16 : 16 ≤ X := (le_max_left 16 X₁).trans hX
  have hX_lb := hX₁ hh X ((le_max_right 16 X₁).trans hX)
  have hX_pos : (0 : ℝ) < (X : ℝ) := by positivity
  have hlog := two_lt_log_of_ge_sixteen hX16
  have hlog_pos : 0 < Real.log (X : ℝ) := by linarith
  have hcard_pos_r : 0 < ((pi3SampleFinset h X).card : ℝ) :=
    lt_of_lt_of_le (by positivity) hX_lb
  have hcard_pos : 0 < (pi3SampleFinset h X).card := by exact_mod_cast hcard_pos_r
  refine ⟨hcard_pos, ?_⟩
  have hdiff_eq :
      (∑ n ∈ pi3SampleFinset h X, (2 : ℝ) ^ selmerRankPi3 n) /
          ((pi3SampleFinset h X).card : ℝ) - (if h = 5 then (4 : ℝ) else 5) =
        ((∑ n ∈ pi3SampleFinset h X, (2 : ℝ) ^ selmerRankPi3 n) -
          (if h = 5 then (4 : ℝ) else 5) * ((pi3SampleFinset h X).card : ℝ)) /
          ((pi3SampleFinset h X).card : ℝ) := by
    field_simp [hcard_pos_r.ne']
  rw [hdiff_eq, abs_div, abs_of_pos hcard_pos_r]
  calc |(∑ n ∈ pi3SampleFinset h X, (2 : ℝ) ^ selmerRankPi3 n) -
          (if h = 5 then (4 : ℝ) else 5) * ((pi3SampleFinset h X).card : ℝ)| /
          ((pi3SampleFinset h X).card : ℝ)
      ≤ (C₁ * (X : ℝ) * (Real.log (X : ℝ)) ^ (-(5 : ℝ) / 8) *
          (Real.log (Real.log (X : ℝ))) ^ 4) /
          (c₀ * (X : ℝ) / Real.sqrt (Real.log (X : ℝ))) := by
        exact div_le_div₀ (by positivity) (hC₁ hh X hX16) (by positivity) hX_lb
    _ = (C₁ / c₀) *
          ((Real.log (X : ℝ)) ^ (-(5 : ℝ) / 8) * (Real.log (X : ℝ)) ^ ((1 : ℝ) / 2)) *
          (Real.log (Real.log (X : ℝ))) ^ 4 := by
        rw [Real.sqrt_eq_rpow]
        have hsqrt_ne : (Real.log (X : ℝ)) ^ ((1 : ℝ) / 2) ≠ 0 := by positivity
        field_simp [hX_pos.ne', hc₀_pos.ne', hsqrt_ne]
    _ = (C₁ / c₀) * (Real.log (X : ℝ)) ^ (-(1 : ℝ) / 8) *
          (Real.log (Real.log (X : ℝ))) ^ 4 := by
        rw [← Real.rpow_add hlog_pos]; norm_num

private theorem tendsto_log_neg_eighth_mul_log_log_four :
    Filter.Tendsto
      (fun X : ℕ ↦ (Real.log (X : ℝ)) ^ (-(1 : ℝ) / 8) *
        (Real.log (Real.log (X : ℝ))) ^ 4)
      Filter.atTop (nhds 0) := by
  have ht_rpow : Filter.Tendsto
      (fun X : ℕ ↦ ((Real.log (X : ℝ)) ^ ((1 : ℝ) / 16))⁻¹)
      Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 16)).comp
        (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))
  have ht_scaled : Filter.Tendsto
      (fun X : ℕ ↦ ((64 : ℝ) ^ 4) * ((Real.log (X : ℝ)) ^ ((1 : ℝ) / 16))⁻¹)
      Filter.atTop (nhds 0) := by
    simpa using ht_rpow.const_mul ((64 : ℝ) ^ 4)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht_scaled ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 16] with X hX16
    have := two_lt_log_of_ge_sixteen hX16
    have := half_lt_log_log_of_ge_sixteen hX16
    positivity
  · filter_upwards [Filter.eventually_ge_atTop 16] with X hX16
    have hlog := two_lt_log_of_ge_sixteen hX16
    have hlog_pos : 0 < Real.log (X : ℝ) := by linarith
    have hll_pos : 0 < Real.log (Real.log (X : ℝ)) :=
      lt_trans (by norm_num) (half_lt_log_log_of_ge_sixteen hX16)
    have hll_le : Real.log (Real.log (X : ℝ)) ≤
        64 * (Real.log (X : ℝ)) ^ ((1 : ℝ) / 64) := by
      have h := Real.log_le_rpow_div hlog_pos.le (by norm_num : (0 : ℝ) < 1 / 64)
      linarith
    have hll4_le : (Real.log (Real.log (X : ℝ))) ^ 4 ≤
        ((64 : ℝ) ^ 4) * (Real.log (X : ℝ)) ^ ((1 : ℝ) / 16) := by
      calc (Real.log (Real.log (X : ℝ))) ^ 4
          ≤ (64 * (Real.log (X : ℝ)) ^ ((1 : ℝ) / 64)) ^ 4 :=
            pow_le_pow_left₀ hll_pos.le hll_le 4
        _ = ((64 : ℝ) ^ 4) * (((Real.log (X : ℝ)) ^ ((1 : ℝ) / 64)) ^ (4 : ℕ)) := mul_pow _ _ 4
        _ = ((64 : ℝ) ^ 4) * (Real.log (X : ℝ)) ^ ((1 : ℝ) / 16) := by
            rw [← Real.rpow_natCast ((Real.log (X : ℝ)) ^ ((1 : ℝ) / 64)) 4, ← Real.rpow_mul hlog_pos.le]; norm_num
    calc (Real.log (X : ℝ)) ^ (-(1 : ℝ) / 8) * (Real.log (Real.log (X : ℝ))) ^ 4
        ≤ (Real.log (X : ℝ)) ^ (-(1 : ℝ) / 8) *
            (((64 : ℝ) ^ 4) * (Real.log (X : ℝ)) ^ ((1 : ℝ) / 16)) :=
          mul_le_mul_of_nonneg_left hll4_le (by positivity)
      _ = ((64 : ℝ) ^ 4) *
            ((Real.log (X : ℝ)) ^ (-(1 : ℝ) / 8) * (Real.log (X : ℝ)) ^ ((1 : ℝ) / 16)) := by ring
      _ = ((64 : ℝ) ^ 4) * ((Real.log (X : ℝ)) ^ ((1 : ℝ) / 16))⁻¹ := by
          rw [← Real.rpow_add hlog_pos,
            show -(1 : ℝ) / 8 + 1 / 16 = -((1 : ℝ) / 16) by norm_num,
            Real.rpow_neg hlog_pos.le]

/-- **True Asymptotic `2`-Selmer Moment Limit for `E_{n, π/3}` (`4` on `S(X, 5)`, `5` on `S(X, 13)`)**. -/
theorem tendsto_avg_two_pow_selmerRankPi3 {h : ℕ} (hh : h = 5 ∨ h = 13) :
    Filter.Tendsto
      (fun X : ℕ ↦ (∑ n ∈ pi3SampleFinset h X, (2 : ℝ) ^ selmerRankPi3 n) /
        ((pi3SampleFinset h X).card : ℝ))
      Filter.atTop (nhds (if h = 5 then (4 : ℝ) else 5)) := by
  obtain ⟨C, hC_pos, X₀, _, hbound⟩ := avg_two_pow_selmerRankPi3_sub_le
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have ht : Filter.Tendsto
      (fun X : ℕ ↦ C * ((Real.log (X : ℝ)) ^ (-(1 : ℝ) / 8) *
        (Real.log (Real.log (X : ℝ))) ^ 4))
      Filter.atTop (nhds 0) := by
    simpa using tendsto_log_neg_eighth_mul_log_log_four.const_mul C
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
  filter_upwards [Filter.eventually_ge_atTop X₀] with X hX
  rw [Real.norm_eq_abs, ← mul_assoc]
  exact (hbound hh X hX).2

/-- **True Asymptotic `2`-Selmer Moment Limit for `E_{n, 2π/3}` (`8` on `S(X, 5)`, `10` on `S(X, 13)`)**. -/
theorem tendsto_avg_two_pow_selmerRankTwoPi3 {h : ℕ} (hh : h = 5 ∨ h = 13) :
    Filter.Tendsto
      (fun X : ℕ ↦ (∑ n ∈ pi3SampleFinset h X, (2 : ℝ) ^ selmerRankTwoPi3 n) /
        ((pi3SampleFinset h X).card : ℝ))
      Filter.atTop (nhds (if h = 5 then (8 : ℝ) else 10)) := by
  have hrew :
      (fun X : ℕ ↦ (∑ n ∈ pi3SampleFinset h X, (2 : ℝ) ^ selmerRankTwoPi3 n) /
        ((pi3SampleFinset h X).card : ℝ)) =
      (fun X : ℕ ↦ 2 * ((∑ n ∈ pi3SampleFinset h X, (2 : ℝ) ^ selmerRankPi3 n) /
        ((pi3SampleFinset h X).card : ℝ))) := by
    funext X
    have hpt : ∀ n ∈ pi3SampleFinset h X,
        (2 : ℝ) ^ selmerRankTwoPi3 n = 2 * (2 : ℝ) ^ selmerRankPi3 n := fun n hn ↦ by
      rw [selmerRankTwoPi3_eq_succ hh (mem_pi3SampleFinset_iff.mp hn).2.2, pow_succ']
    rw [Finset.sum_congr rfl hpt, ← Finset.mul_sum, mul_div_assoc]
  rw [hrew, show (if h = 5 then (8 : ℝ) else 10) = 2 * (if h = 5 then (4 : ℝ) else 5) by
    split_ifs <;> norm_num]
  exact (tendsto_avg_two_pow_selmerRankPi3 hh).const_mul 2

/-- **Positive-Density Exact `2`-Selmer Rank-`1` Corollary on `S(X, 13)`**:
combining the corrected moment `5` with Wei–Guo's parity theorem (`arXiv:2210.01678`, Theorem 1.3;
Bhowmick–Pal Theorem 6.1) shows that at least `1 / 2 - O((log X)^{-1/8} (log log X)^4)` of
`n ∈ S(X, 13)` have **exact `2`-Selmer rank `s(E_{n, π/3}) = 1`** (`# Sel^{(2)}(E_{n, π/3}/ℚ) = 8`,
and `s(E_{n, 2π/3}) = 2`), sharpening Bhowmick–Pal Corollary 6.8 (`arXiv:2602.08912v2`, p. 16,
which gave density `≥ 1 / 3` for `s(n) ∈ {1, 3}` from `9 > 8`). -/
theorem density_selmerRankPi3_eq_one_on_thirteen :
    ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, 16 ≤ X₀ ∧
      ∀ X : ℕ, X₀ ≤ X →
        0 < (pi3SampleFinset 13 X).card ∧
        (1 / 2 : ℝ) - C * (Real.log (X : ℝ)) ^ (-(1 : ℝ) / 8) *
            (Real.log (Real.log (X : ℝ))) ^ 4 ≤
          (((pi3SampleFinset 13 X).filter
            (fun n ↦ selmerRankPi3 n = 1 ∧ selmerCardPi3 n = 8)).card : ℝ) /
            ((pi3SampleFinset 13 X).card : ℝ) := by
  obtain ⟨C₀, hC₀_pos, X₀, hX₀_16, havg⟩ := avg_two_pow_selmerRankPi3_sub_le
  refine ⟨C₀ / 6, by positivity, X₀, hX₀_16, fun X hX ↦ ?_⟩
  obtain ⟨hcard_pos, hdiff⟩ := havg (Or.inr rfl) X hX
  have hne5 : (13 : ℕ) ≠ 5 := by decide
  simp only [hne5, ↓reduceIte] at hdiff
  have hcard_pos_r : (0 : ℝ) < ((pi3SampleFinset 13 X).card : ℝ) := by exact_mod_cast hcard_pos
  refine ⟨hcard_pos, ?_⟩
  let S := pi3SampleFinset 13 X
  let S1 := S.filter (fun n ↦ selmerRankPi3 n = 1 ∧ selmerCardPi3 n = 8)
  let S_hi := S.filter (fun n ↦ ¬(selmerRankPi3 n = 1 ∧ selmerCardPi3 n = 8))
  have hpart : (S1.card : ℝ) + (S_hi.card : ℝ) = (S.card : ℝ) := by
    exact_mod_cast Finset.card_filter_add_card_filter_not (s := S)
      (fun n ↦ selmerRankPi3 n = 1 ∧ selmerCardPi3 n = 8)
  have hpt : ∀ n ∈ S,
      (if ¬(selmerRankPi3 n = 1 ∧ selmerCardPi3 n = 8) then (6 : ℝ) else 0) ≤
        (2 : ℝ) ^ selmerRankPi3 n - 2 := by
    intro n hn
    have hadm := (mem_pi3SampleFinset_iff.mp hn).2.2
    obtain ⟨hodd, hge1, _⟩ := odd_selmerRankPi3_of_admissible_thirteen hadm
    have hcard_eq := (selmerCardPi3_eq_four_mul_two_pow (Or.inr rfl) hadm).1
    by_cases h1 : selmerRankPi3 n = 1
    · have hc8 : selmerCardPi3 n = 8 := by rw [hcard_eq, h1]; norm_num
      simp only [h1, hc8, and_self, not_true_eq_false, ↓reduceIte]
      norm_num
    · have hnot : ¬(selmerRankPi3 n = 1 ∧ selmerCardPi3 n = 8) := fun h ↦ h1 h.1
      have hge3 : 3 ≤ selmerRankPi3 n := by
        rcases hodd with ⟨k, hk⟩; omega
      have hpow8 : (8 : ℝ) ≤ (2 : ℝ) ^ selmerRankPi3 n := by
        calc (8 : ℝ) = (2 : ℝ) ^ 3 := by norm_num
          _ ≤ (2 : ℝ) ^ selmerRankPi3 n := pow_le_pow_right₀ (by norm_num) hge3
      simp only [hnot, not_false_eq_true, ↓reduceIte]
      linarith
  have hsum_hi : 6 * (S_hi.card : ℝ) ≤
      (∑ n ∈ S, (2 : ℝ) ^ selmerRankPi3 n) - 2 * (S.card : ℝ) := by
    have h1 := Finset.sum_le_sum hpt
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm,
      Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_comm _ 2] at h1
    exact h1
  have hub := (abs_le.mp hdiff).2
  have hdiv_hi :
      (S_hi.card : ℝ) / (S.card : ℝ) ≤
        (1 / 2 : ℝ) + (C₀ / 6) * (Real.log (X : ℝ)) ^ (-(1 : ℝ) / 8) *
          (Real.log (Real.log (X : ℝ))) ^ 4 := by
    have h1 : 6 * ((S_hi.card : ℝ) / (S.card : ℝ)) ≤
        (∑ n ∈ S, (2 : ℝ) ^ selmerRankPi3 n) / (S.card : ℝ) - 2 := by
      rw [← mul_div_assoc]
      calc (6 * (S_hi.card : ℝ)) / (S.card : ℝ)
          ≤ ((∑ n ∈ S, (2 : ℝ) ^ selmerRankPi3 n) - 2 * (S.card : ℝ)) / (S.card : ℝ) :=
            div_le_div_of_nonneg_right hsum_hi hcard_pos_r.le
        _ = (∑ n ∈ S, (2 : ℝ) ^ selmerRankPi3 n) / (S.card : ℝ) - 2 := by
            rw [sub_div, mul_div_cancel_right₀ _ hcard_pos_r.ne']
    linarith
  have hdiv_part : (S1.card : ℝ) / (S.card : ℝ) + (S_hi.card : ℝ) / (S.card : ℝ) = 1 := by
    rw [← add_div, hpart, div_self hcard_pos_r.ne']
  linarith

/-- **Low-Rank Density Corollary on `S(X, 5)` (`≥ 4 / 5 - o(1)`)**:
combining the corrected moment `4` with Wei–Guo's parity theorem shows that at least
`4 / 5 - O((log X)^{-1/8} (log log X)^4)` of `n ∈ S(X, 5)` satisfy `selmerRankPi3 n ∈ {0, 2}`,
improving Bhowmick–Pal Corollary 6.3 (`arXiv:2602.08912v2`, p. 16) from `7 / 16 = 0.4375` to
**`4 / 5 = 0.8`**. -/
theorem density_selmerRankPi3_le_two_on_five :
    ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, 16 ≤ X₀ ∧
      ∀ X : ℕ, X₀ ≤ X →
        0 < (pi3SampleFinset 5 X).card ∧
        (4 / 5 : ℝ) - C * (Real.log (X : ℝ)) ^ (-(1 : ℝ) / 8) *
            (Real.log (Real.log (X : ℝ))) ^ 4 ≤
          (((pi3SampleFinset 5 X).filter
            (fun n ↦ selmerRankPi3 n = 0 ∨ selmerRankPi3 n = 2)).card : ℝ) /
            ((pi3SampleFinset 5 X).card : ℝ) := by
  obtain ⟨C₀, hC₀_pos, X₀, hX₀_16, havg⟩ := avg_two_pow_selmerRankPi3_sub_le
  refine ⟨C₀ / 15, by positivity, X₀, hX₀_16, fun X hX ↦ ?_⟩
  obtain ⟨hcard_pos, hdiff⟩ := havg (Or.inl rfl) X hX
  simp only [↓reduceIte] at hdiff
  have hcard_pos_r : (0 : ℝ) < ((pi3SampleFinset 5 X).card : ℝ) := by exact_mod_cast hcard_pos
  refine ⟨hcard_pos, ?_⟩
  let S := pi3SampleFinset 5 X
  let Slow := S.filter (fun n ↦ selmerRankPi3 n = 0 ∨ selmerRankPi3 n = 2)
  let Shi := S.filter (fun n ↦ ¬(selmerRankPi3 n = 0 ∨ selmerRankPi3 n = 2))
  have hpart : (Slow.card : ℝ) + (Shi.card : ℝ) = (S.card : ℝ) := by
    exact_mod_cast Finset.card_filter_add_card_filter_not (s := S)
      (fun n ↦ selmerRankPi3 n = 0 ∨ selmerRankPi3 n = 2)
  have hpt : ∀ n ∈ S,
      (if ¬(selmerRankPi3 n = 0 ∨ selmerRankPi3 n = 2) then (15 : ℝ) else 0) ≤
        (2 : ℝ) ^ selmerRankPi3 n - 1 := by
    intro n hn
    have hadm := (mem_pi3SampleFinset_iff.mp hn).2.2
    have hev := even_selmerRankPi3_of_admissible_five hadm
    by_cases hlow : selmerRankPi3 n = 0 ∨ selmerRankPi3 n = 2
    · simp only [hlow, not_true_eq_false, ↓reduceIte]
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ selmerRankPi3 n := one_le_pow₀ (by norm_num)
      linarith
    · simp only [hlow, not_false_eq_true, ↓reduceIte]
      have hge4 : 4 ≤ selmerRankPi3 n := by
        rcases hev with ⟨k, hk⟩; omega
      have hpow16 : (16 : ℝ) ≤ (2 : ℝ) ^ selmerRankPi3 n := by
        calc (16 : ℝ) = (2 : ℝ) ^ 4 := by norm_num
          _ ≤ (2 : ℝ) ^ selmerRankPi3 n := pow_le_pow_right₀ (by norm_num) hge4
      linarith
  have hsum_hi : 15 * (Shi.card : ℝ) ≤
      (∑ n ∈ S, (2 : ℝ) ^ selmerRankPi3 n) - (S.card : ℝ) := by
    have h1 := Finset.sum_le_sum hpt
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm,
      Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one] at h1
    exact h1
  have hub := (abs_le.mp hdiff).2
  have hdiv_hi :
      (Shi.card : ℝ) / (S.card : ℝ) ≤
        (1 / 5 : ℝ) + (C₀ / 15) * (Real.log (X : ℝ)) ^ (-(1 : ℝ) / 8) *
          (Real.log (Real.log (X : ℝ))) ^ 4 := by
    have h1 : 15 * ((Shi.card : ℝ) / (S.card : ℝ)) ≤
        (∑ n ∈ S, (2 : ℝ) ^ selmerRankPi3 n) / (S.card : ℝ) - 1 := by
      rw [← mul_div_assoc]
      calc (15 * (Shi.card : ℝ)) / (S.card : ℝ)
          ≤ ((∑ n ∈ S, (2 : ℝ) ^ selmerRankPi3 n) - (S.card : ℝ)) / (S.card : ℝ) :=
            div_le_div_of_nonneg_right hsum_hi hcard_pos_r.le
        _ = (∑ n ∈ S, (2 : ℝ) ^ selmerRankPi3 n) / (S.card : ℝ) - 1 := by
            rw [sub_div, div_self hcard_pos_r.ne']
    linarith
  have hdiv_part : (Slow.card : ℝ) / (S.card : ℝ) + (Shi.card : ℝ) / (S.card : ℝ) = 1 := by
    rw [← add_div, hpart, div_self hcard_pos_r.ne']
  linarith

private theorem nat_two_mul_le_two_thirds_pow_sub_one (k : ℕ) :
    ((2 * k : ℕ) : ℝ) ≤ (2 / 3 : ℝ) * ((2 : ℝ) ^ (2 * k) - 1) := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    have hy : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * k) := one_le_pow₀ (by norm_num)
    have hstep : (2 : ℝ) ^ (2 * (k + 1)) = 4 * (2 : ℝ) ^ (2 * k) := by
      have hexp : 2 * (k + 1) = 2 * k + 2 := by ring
      rw [hexp, pow_add]
      ring
    push_cast at ih ⊢
    linarith

private theorem nat_two_mul_add_one_le_secant (k : ℕ) :
    ((2 * k + 1 : ℕ) : ℝ) ≤ 1 + (1 / 3 : ℝ) * ((2 : ℝ) ^ (2 * k + 1) - 2) := by
  have h := nat_two_mul_le_two_thirds_pow_sub_one k
  have hpow : (2 : ℝ) ^ (2 * k + 1) = 2 * (2 : ℝ) ^ (2 * k) := by rw [pow_succ']
  push_cast at h ⊢
  linarith

/-- **Parity-Secant Mean `2`-Selmer Rank Corollary (`≤ 2 + o(1)` on Both `S(X, 5)` and `S(X, 13)`)**:
combining the corrected moments (`4` and `5`) with Wei–Guo's `2`-Selmer parity (`s` even on
`S(X, 5)`, odd on `S(X, 13)`) improves Bhowmick–Pal Corollaries 6.2 & 6.7 (`arXiv:2602.08912v2`,
pp. 15–16, `∑_{n ∈ S(X, 5)} s(n) ≤ (9 / 2) # S(X, 5) + O(...)` and
`∑_{n ∈ S(X, 13)} s(n) ≤ (10 / 3) # S(X, 13) + O(...)`) to mean `2`-Selmer rank
**`≤ 2 + O((log X)^{-1/8} (log log X)^4)`** across both residue classes `h ∈ {5, 13}`. -/
theorem mean_selmerRankPi3_le :
    ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, 16 ≤ X₀ ∧
      ∀ {h : ℕ}, (h = 5 ∨ h = 13) → ∀ X : ℕ, X₀ ≤ X →
        0 < (pi3SampleFinset h X).card ∧
        (∑ n ∈ pi3SampleFinset h X, (selmerRankPi3 n : ℝ)) /
            ((pi3SampleFinset h X).card : ℝ) ≤
          2 + C * (Real.log (X : ℝ)) ^ (-(1 : ℝ) / 8) *
            (Real.log (Real.log (X : ℝ))) ^ 4 := by
  obtain ⟨C₀, hC₀_pos, X₀, hX₀_16, havg⟩ := avg_two_pow_selmerRankPi3_sub_le
  refine ⟨C₀, hC₀_pos, X₀, hX₀_16, fun {h} hh X hX ↦ ?_⟩
  obtain ⟨hcard_pos, hdiff⟩ := havg hh X hX
  have hcard_pos_r : (0 : ℝ) < ((pi3SampleFinset h X).card : ℝ) := by exact_mod_cast hcard_pos
  refine ⟨hcard_pos, ?_⟩
  have hub := (abs_le.mp hdiff).2
  rcases hh with rfl | rfl
  · simp only [↓reduceIte] at hub
    have hpt : ∀ n ∈ pi3SampleFinset 5 X,
        (selmerRankPi3 n : ℝ) ≤ (2 / 3 : ℝ) * ((2 : ℝ) ^ selmerRankPi3 n - 1) := by
      intro n hn
      rcases even_selmerRankPi3_of_admissible_five (mem_pi3SampleFinset_iff.mp hn).2.2 with ⟨k, hk⟩
      rw [hk, ← two_mul]
      exact nat_two_mul_le_two_thirds_pow_sub_one k
    have hsum := Finset.sum_le_sum hpt
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one] at hsum
    have hdiv :
        (∑ n ∈ pi3SampleFinset 5 X, (selmerRankPi3 n : ℝ)) /
            ((pi3SampleFinset 5 X).card : ℝ) ≤
          (2 / 3 : ℝ) * ((∑ n ∈ pi3SampleFinset 5 X, (2 : ℝ) ^ selmerRankPi3 n) /
            ((pi3SampleFinset 5 X).card : ℝ) - 1) := by
      calc (∑ n ∈ pi3SampleFinset 5 X, (selmerRankPi3 n : ℝ)) /
              ((pi3SampleFinset 5 X).card : ℝ)
          ≤ ((2 / 3 : ℝ) * ((∑ n ∈ pi3SampleFinset 5 X, (2 : ℝ) ^ selmerRankPi3 n) -
              ((pi3SampleFinset 5 X).card : ℝ))) / ((pi3SampleFinset 5 X).card : ℝ) :=
            div_le_div_of_nonneg_right hsum hcard_pos_r.le
        _ = (2 / 3 : ℝ) * ((∑ n ∈ pi3SampleFinset 5 X, (2 : ℝ) ^ selmerRankPi3 n) /
              ((pi3SampleFinset 5 X).card : ℝ) - 1) := by
            field_simp [hcard_pos_r.ne']
    have herr_nn : 0 ≤ C₀ * (Real.log (X : ℝ)) ^ (-(1 : ℝ) / 8) *
        (Real.log (Real.log (X : ℝ))) ^ 4 := by
      have hX16 := hX₀_16.trans hX
      have := two_lt_log_of_ge_sixteen hX16
      have := half_lt_log_log_of_ge_sixteen hX16
      positivity
    linarith
  · have hne5 : (13 : ℕ) ≠ 5 := by decide
    simp only [hne5, ↓reduceIte] at hub
    have hpt : ∀ n ∈ pi3SampleFinset 13 X,
        (selmerRankPi3 n : ℝ) ≤ 1 + (1 / 3 : ℝ) * ((2 : ℝ) ^ selmerRankPi3 n - 2) := by
      intro n hn
      rcases (odd_selmerRankPi3_of_admissible_thirteen (mem_pi3SampleFinset_iff.mp hn).2.2).1 with
        ⟨k, hk⟩
      rw [hk]
      exact nat_two_mul_add_one_le_secant k
    have hsum := Finset.sum_le_sum hpt
    have hrew_rhs :
        (∑ n ∈ pi3SampleFinset 13 X, ((1 : ℝ) +
          (1 / 3 : ℝ) * ((2 : ℝ) ^ selmerRankPi3 n - 2))) =
        ((pi3SampleFinset 13 X).card : ℝ) +
          (1 / 3 : ℝ) * ((∑ n ∈ pi3SampleFinset 13 X, (2 : ℝ) ^ selmerRankPi3 n) -
            2 * ((pi3SampleFinset 13 X).card : ℝ)) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
        Finset.sum_const, nsmul_eq_mul, mul_one, Finset.sum_const, nsmul_eq_mul, mul_comm _ 2]
    rw [hrew_rhs] at hsum
    have hdiv :
        (∑ n ∈ pi3SampleFinset 13 X, (selmerRankPi3 n : ℝ)) /
            ((pi3SampleFinset 13 X).card : ℝ) ≤
          1 + (1 / 3 : ℝ) * ((∑ n ∈ pi3SampleFinset 13 X, (2 : ℝ) ^ selmerRankPi3 n) /
            ((pi3SampleFinset 13 X).card : ℝ) - 2) := by
      calc (∑ n ∈ pi3SampleFinset 13 X, (selmerRankPi3 n : ℝ)) /
              ((pi3SampleFinset 13 X).card : ℝ)
          ≤ (((pi3SampleFinset 13 X).card : ℝ) +
              (1 / 3 : ℝ) * ((∑ n ∈ pi3SampleFinset 13 X, (2 : ℝ) ^ selmerRankPi3 n) -
                2 * ((pi3SampleFinset 13 X).card : ℝ))) / ((pi3SampleFinset 13 X).card : ℝ) :=
            div_le_div_of_nonneg_right hsum hcard_pos_r.le
        _ = 1 + (1 / 3 : ℝ) * ((∑ n ∈ pi3SampleFinset 13 X, (2 : ℝ) ^ selmerRankPi3 n) /
              ((pi3SampleFinset 13 X).card : ℝ) - 2) := by
            field_simp [hcard_pos_r.ne']
    have herr_nn : 0 ≤ C₀ * (Real.log (X : ℝ)) ^ (-(1 : ℝ) / 8) *
        (Real.log (Real.log (X : ℝ))) ^ 4 := by
      have hX16 := hX₀_16.trans hX
      have := two_lt_log_of_ge_sixteen hX16
      have := half_lt_log_log_of_ge_sixteen hX16
      positivity
    linarith

end TruthMines.Pi3CongruentSelmerAsymptotics
