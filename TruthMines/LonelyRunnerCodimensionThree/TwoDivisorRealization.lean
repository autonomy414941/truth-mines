import TruthMines.LonelyRunnerCodimensionThree.FourColumnCompression
import TruthMines.LonelyRunnerCodimensionThree.AccumulationPoints

set_option autoImplicit false

/-!
# Unimodular Subset-Sum Realization and Four-Runner Two-Divisor Contact Theorem

This module advances the `[0, 1 / 4]` codimension-three to four-runner realization bridge on two
complementary fronts:

1. **Unimodular Tangential Subset-Sum & Two-Factor Realization
   (`mem_colLatticeCoset_fourColCompression_of_gcd_dvd_of_abs_det_eq_one`,
   `subset_sum_realization_of_abs_det_eq_one`,
   `two_factor_codim3_realization_of_abs_det_eq_one`)**:
   Whenever `|det2Int v_a v_b| = 1`, membership of the boundary parity point `t₁` in
   `colLatticeCoset (fourColCompression A N q Q v_a v_b)` holds for *every* `q : Fin 2 → ℤ` as soon
   as `((Int.gcd A N : ℕ) : ℤ) ∣ m_star 0`. Combining this with vertex subset-sum merging and
   `two_factor_subset_sum_obstruction` proves `ρ / 2 ∈ lonelyRunnerSpectrum 1 4` unconditionally
   whenever the non-admissible transverse sums are covered by at most two non-unit divisors of `N`
   (in particular whenever `N / gcd(kp, N)` has at most two distinct prime factors).

2. **Four-Runner Two-Divisor Contact Realization (`quantized_divisor_distInt_step`,
   `four_runner_two_divisor_spectrum_mem`, `four_runner_two_divisor_spectrum_mem_of_contact`)**:
   Four-runner generalization of Lemma 12.6 of Yi, Gill, Kim & Bu (`arXiv:2610.40694v3`): given a
   `3`D contact pair `(Q₁, Q₂)` at `(N, k)` (`N = k + 2 * kp`) and a unit `g` mod `N` satisfying
   `N ∣ (g * Q₁ + d₁)` and `N ∣ (g * Q₂ + d₂)` for positive divisors `d₁, d₂ ∣ N` with quantized
   divisor-step slack `d_r * k ≤ N * (((kp - 1) % d_r) + 1)`, the four-speed subtorus
   `T_{(g, N - g, d₁, d₂)} ⊆ (ℝ/ℤ)^4` achieves exact center distance `k / (2 * N) ∈ S_1(𝕋^4)`.
   This realizes the `4`-prime shifted-facet obstructions (such as `N = 330, kp = 103`,
   `Q' = (-2, -15)`, `T_{(1, 329, 2, 15)}`, where `Z_1 ∩ Γ = ∅` on the original active facet).
-/

namespace TruthMines.LonelyRunnerCodimensionThree

open TruthMines.LonelyRunnerSpectralGap

/-! ### Section 1: Unimodular Tangential Subset-Sum & Two-Factor Realization -/

/-- When `|det2Int v_a v_b| = 1`, `t₁ = zonotopeParity(tileMatrix3D N Q v_a v_b) + 2 • m_star` lies
in `colLatticeCoset (fourColCompression A N q Q v_a v_b)` for *any* `q : Fin 2 → ℤ` as soon as
`((Int.gcd A N : ℕ) : ℤ) ∣ m_star 0`. -/
theorem mem_colLatticeCoset_fourColCompression_of_gcd_dvd_of_abs_det_eq_one
    {A N : ℤ} (q : Fin 2 → ℤ) {Q v_a v_b : Fin 2 → ℤ}
    (hdet : |det2Int v_a v_b| = 1)
    {t₁ m_star : Fin 3 → ℤ}
    (hm_star : ∀ s : Fin 3, t₁ s = zonotopeParity (tileMatrix3D N Q v_a v_b) s + 2 * m_star s)
    (hgcd : ((Int.gcd A N : ℕ) : ℤ) ∣ m_star 0) :
    (fun s ↦ (t₁ s : ℝ)) ∈ colLatticeCoset (fourColCompression A N q Q v_a v_b) := by
  rcases hgcd with ⟨l, hl⟩
  let d : ℤ := Int.gcdA A N * l
  let c₁ : ℤ := Int.gcdB A N * l
  let c₀ : ℤ := c₁ + d
  have hrow0 : A * c₀ + (N - A) * c₁ = m_star 0 := by
    have hbez : ((Int.gcd A N : ℕ) : ℤ) = A * Int.gcdA A N + N * Int.gcdB A N :=
      Int.gcd_eq_gcd_ab A N
    calc
      A * c₀ + (N - A) * c₁ = (A * Int.gcdA A N + N * Int.gcdB A N) * l := by
        dsimp [c₀, c₁, d]; ring
      _ = ((Int.gcd A N : ℕ) : ℤ) * l := by rw [← hbez]
      _ = m_star 0 := hl.symm
  let ds : ℤ := det2Int v_a v_b
  have hds_sq : ds * ds = 1 := by
    have habs : ds = 1 ∨ ds = -1 := abs_eq (by norm_num : (0 : ℤ) ≤ 1) |>.mp hdet
    rcases habs with h | h <;> (rw [h]; ring)
  let rem : Fin 2 → ℤ := fun r ↦ m_star r.succ - (q r * c₀ + (Q r - q r) * c₁)
  let c₂ : ℤ := ds * det2Int rem v_b
  let c₃ : ℤ := ds * det2Int v_a rem
  have hrows : ∀ r : Fin 2,
      q r * c₀ + (Q r - q r) * c₁ + v_a r * c₂ + v_b r * c₃ = m_star r.succ := by
    intro r
    have hcr : v_a r * c₂ + v_b r * c₃ = rem r := by
      calc
        v_a r * c₂ + v_b r * c₃ =
            ds * (det2Int rem v_b * v_a r + det2Int v_a rem * v_b r) := by
          dsimp [c₂, c₃]; ring
        _ = ds * (ds * rem r) := by rw [← cramer2Int v_a v_b rem r]
        _ = (ds * ds) * rem r := by ring
        _ = rem r := by rw [hds_sq, one_mul]
    rw [add_assoc (q r * c₀ + (Q r - q r) * c₁), hcr]
    dsimp [rem]; ring
  refine ⟨![c₀, c₁, c₂, c₃], fun s ↦ ?_⟩
  dsimp only
  rw [zonotopeParity_fourColCompression, hm_star s]
  congr 1
  dsimp [intMatVec]
  rw [Fin.sum_univ_four]
  fin_cases s
  · change (zonotopeParity (tileMatrix3D N Q v_a v_b) 0 + 2 * m_star 0 : ℤ) =
      zonotopeParity (tileMatrix3D N Q v_a v_b) 0 +
        2 * (fourColCompression A N q Q v_a v_b 0 0 * c₀ +
          fourColCompression A N q Q v_a v_b 0 1 * c₁ +
          fourColCompression A N q Q v_a v_b 0 2 * c₂ +
          fourColCompression A N q Q v_a v_b 0 3 * c₃)
    simp only [fourColCompression, ↓reduceDIte, zero_mul, add_zero]
    rw [hrow0]
  · dsimp [fourColCompression]
    exact congrArg (fun v ↦ zonotopeParity (tileMatrix3D N Q v_a v_b) 1 + 2 * v) (hrows 0).symm
  · dsimp [fourColCompression]
    exact congrArg (fun v ↦ zonotopeParity (tileMatrix3D N Q v_a v_b) 2 + 2 * v) (hrows 1).symm

/-- **Subset-Sum Vertex Realization (`|det(v_a, v_b)| = 1`)**:
on a `2`-tangential tile decomposition with `|det2Int v_a v_b| = 1`, any nonempty subset
`S ⊆ I_pos` whose transverse column sum `A_S = ∑ j ∈ S, C₁ 0 j` satisfies
`((Int.gcd A_S N : ℕ) : ℤ) ∣ m_star 0` immediately yields `ρ / 2 ∈ lonelyRunnerSpectrum 1 4`. -/
theorem subset_sum_realization_of_abs_det_eq_one
    {n : ℕ} {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    {C₁ : Fin 3 → Fin n → ℤ}
    (hdisj₁ : fullParityCoset C₁ ∩ openZonotope ρ C₁ = ∅)
    {I_pos : Finset (Fin n)} (hpos_entries : ∀ j ∈ I_pos, 1 ≤ C₁ 0 j)
    {N : ℤ} {q_nt : Fin n → Fin 2 → ℤ} {Q v_a v_b : Fin 2 → ℤ}
    (hdet : |det2Int v_a v_b| = 1)
    {t₁ m_star : Fin 3 → ℤ}
    (hm_star : ∀ s : Fin 3, t₁ s = zonotopeParity (tileMatrix3D N Q v_a v_b) s + 2 * m_star s)
    (hpar_eq : fullParityCoset (tileMatrix3D N Q v_a v_b) = fullParityCoset C₁)
    (ht₁_tile : (fun s ↦ (t₁ s : ℝ)) ∈ closedZonotope ρ (tileMatrix3D N Q v_a v_b))
    (hopen_sub : ∀ (A : ℤ) (q : Fin 2 → ℤ) (μ : Fin n → ℝ),
      (∀ j ∈ I_pos, 0 ≤ μ j ∧ μ j ≤ 1) →
      (A : ℝ) = (∑ j ∈ I_pos, μ j * (C₁ 0 j : ℝ)) →
      (∀ r : Fin 2, (q r : ℝ) = ∑ j ∈ I_pos, μ j * (q_nt j r : ℝ)) →
      openZonotope ρ (fourColCompression A N q Q v_a v_b) ⊆ openZonotope ρ C₁)
    {S : Finset (Fin n)} (hS_sub : S ⊆ I_pos) (hS_ne : S.Nonempty)
    (hgcd : ((Int.gcd (∑ j ∈ S, C₁ 0 j) N : ℕ) : ℤ) ∣ m_star 0) :
    ρ / 2 ∈ lonelyRunnerSpectrum 1 4 := by
   classical
  let A : ℤ := ∑ j ∈ S, C₁ 0 j
  let q : Fin 2 → ℤ := fun r ↦ ∑ j ∈ S, q_nt j r
  let μ : Fin n → ℝ := fun j ↦ if j ∈ S then 1 else 0
  have hA_pos : 1 ≤ A := by
    rcases hS_ne with ⟨j₀, hj₀⟩
    calc
      (1 : ℤ) ≤ C₁ 0 j₀ := hpos_entries j₀ (hS_sub hj₀)
      _ ≤ ∑ j ∈ S, C₁ 0 j :=
        Finset.single_le_sum (fun j hj ↦ by linarith [hpos_entries j (hS_sub hj)]) hj₀
  have hA_nz : A ≠ 0 := by omega
  have hdet_nz : det2Int v_a v_b ≠ 0 := by
    intro hz; rw [hz, abs_zero] at hdet; norm_num at hdet
  have hμ_bnd : ∀ j ∈ I_pos, 0 ≤ μ j ∧ μ j ≤ 1 := by
    intro j _
    dsimp [μ]
    split_ifs <;> constructor <;> norm_num
  have hA_sum : (A : ℝ) = ∑ j ∈ I_pos, μ j * (C₁ 0 j : ℝ) := by
    dsimp [A, μ]
    push_cast
    simp_rw [ite_mul, one_mul, zero_mul]
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hS_sub]
  have hq_sum : ∀ r : Fin 2, (q r : ℝ) = ∑ j ∈ I_pos, μ j * (q_nt j r : ℝ) := by
    intro r
    dsimp [q, μ]
    push_cast
    simp_rw [ite_mul, one_mul, zero_mul]
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hS_sub]
  exact lonelyRunnerSpectrum_one_four_of_mem_Z1_gamma hρ0 hρ1 hdisj₁ hA_nz hdet_nz
    hpar_eq ht₁_tile (hopen_sub A q μ hμ_bnd hA_sum hq_sum)
    (mem_colLatticeCoset_fourColCompression_of_gcd_dvd_of_abs_det_eq_one q hdet hm_star hgcd)

/-- **Unconditional Two-Factor Codimension-Three Realization (`|det(v_a, v_b)| = 1`)**:
whenever `|det2Int v_a v_b| = 1`, `∑ j ∈ I_pos, C₁ 0 j * z j = 1`, and at most two non-unit
divisors `B₁, B₂` of `N` cover all integers `a` failing `((Int.gcd a N : ℕ) : ℤ) ∣ m_star 0`,
`ρ / 2 ∈ lonelyRunnerSpectrum 1 4` holds unconditionally. -/
theorem two_factor_codim3_realization_of_abs_det_eq_one
    {n : ℕ} {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    {C₁ : Fin 3 → Fin n → ℤ}
    (hdisj₁ : fullParityCoset C₁ ∩ openZonotope ρ C₁ = ∅)
    {I_pos : Finset (Fin n)} (hcard : 2 ≤ I_pos.card)
    (hpos_entries : ∀ j ∈ I_pos, 1 ≤ C₁ 0 j)
    {z : Fin n → ℤ} (hbez : (∑ j ∈ I_pos, C₁ 0 j * z j) = 1)
    {N : ℤ} (hN_eq : N = ∑ j ∈ I_pos, C₁ 0 j)
    {q_nt : Fin n → Fin 2 → ℤ} {Q v_a v_b : Fin 2 → ℤ}
    (hdet : |det2Int v_a v_b| = 1)
    {t₁ m_star : Fin 3 → ℤ}
    (hm_star : ∀ s : Fin 3, t₁ s = zonotopeParity (tileMatrix3D N Q v_a v_b) s + 2 * m_star s)
    (hpar_eq : fullParityCoset (tileMatrix3D N Q v_a v_b) = fullParityCoset C₁)
    (ht₁_tile : (fun s ↦ (t₁ s : ℝ)) ∈ closedZonotope ρ (tileMatrix3D N Q v_a v_b))
    (hopen_sub : ∀ (A : ℤ) (q : Fin 2 → ℤ) (μ : Fin n → ℝ),
      (∀ j ∈ I_pos, 0 ≤ μ j ∧ μ j ≤ 1) →
      (A : ℝ) = (∑ j ∈ I_pos, μ j * (C₁ 0 j : ℝ)) →
      (∀ r : Fin 2, (q r : ℝ) = ∑ j ∈ I_pos, μ j * (q_nt j r : ℝ)) →
      openZonotope ρ (fourColCompression A N q Q v_a v_b) ⊆ openZonotope ρ C₁)
    {B₁ B₂ : ℤ} (hB₁ : ¬ (B₁ ∣ 1)) (hB₂ : ¬ (B₂ ∣ 1))
    (hB₁_N : B₁ ∣ N) (hB₂_N : B₂ ∣ N)
    (hcover : ∀ a : ℤ, ¬ (((Int.gcd a N : ℕ) : ℤ) ∣ m_star 0) → B₁ ∣ a ∨ B₂ ∣ a) :
    ρ / 2 ∈ lonelyRunnerSpectrum 1 4 := by
  obtain ⟨S, hS_sub, hS_ne, _, hnot₁, hnot₂⟩ :=
    two_factor_subset_sum_obstruction I_pos hcard (fun j ↦ C₁ 0 j) z hbez hB₁ hB₂
      (hN_eq ▸ hB₁_N) (hN_eq ▸ hB₂_N)
  have hgcd : ((Int.gcd (∑ j ∈ S, C₁ 0 j) N : ℕ) : ℤ) ∣ m_star 0 := by
    by_contra hng
    rcases hcover (∑ j ∈ S, C₁ 0 j) hng with h1 | h2
    · exact hnot₁ h1
    · exact hnot₂ h2
  exact subset_sum_realization_of_abs_det_eq_one hρ0 hρ1 hdisj₁ hpos_entries hdet
    hm_star hpar_eq ht₁_tile hopen_sub hS_sub hS_ne hgcd

/-! ### Section 2: Four-Runner Two-Divisor Contact Realization -/

lemma distInt_add_le (a b : ℝ) : distInt (a + b) ≤ distInt a + |b| := by
  have h := (abs_le.mp (abs_distInt_sub_distInt_le (a + b) a)).2
  have heq : (a + b) - a = b := by ring
  rw [heq] at h
  linarith

/-- For an integer `a` and positive integer `q`, `q * distInt ((a : ℝ) / q)` equals the integer
`min (a % q) (q - a % q)`. -/
lemma mul_distInt_int_div_eq {a q : ℤ} (hq : 0 < q) :
    (q : ℝ) * distInt ((a : ℝ) / (q : ℝ)) = ((min (a % q) (q - a % q) : ℤ) : ℝ) := by
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hdecomp : (a : ℝ) / (q : ℝ) = ((a % q : ℤ) : ℝ) / (q : ℝ) + ((a / q : ℤ) : ℝ) := by
    have hdiv : q * (a / q) + a % q = a := Int.mul_ediv_add_emod a q
    have hdivR : (q : ℝ) * ((a / q : ℤ) : ℝ) + ((a % q : ℤ) : ℝ) = (a : ℝ) := by
      exact_mod_cast hdiv
    field_simp [ne_of_gt hqR]
    linarith
  rw [hdecomp, distInt_add_int]
  have hr0 : 0 ≤ a % q := Int.emod_nonneg a (ne_of_gt hq)
  have hr1 : a % q < q := Int.emod_lt_of_pos a hq
  have hfr : Int.fract (((a % q : ℤ) : ℝ) / (q : ℝ)) = ((a % q : ℤ) : ℝ) / (q : ℝ) := by
    rw [Int.fract_eq_iff]
    refine ⟨div_nonneg (by exact_mod_cast hr0) (le_of_lt hqR), ?_, ⟨0, by push_cast; ring⟩⟩
    rw [div_lt_one hqR]
    exact_mod_cast hr1
  unfold distInt
  rw [hfr]
  by_cases hle : a % q ≤ q - a % q
  · have hleR : ((a % q : ℤ) : ℝ) / (q : ℝ) ≤ 1 - ((a % q : ℤ) : ℝ) / (q : ℝ) := by
      have : (2 : ℝ) * ((a % q : ℤ) : ℝ) ≤ (q : ℝ) := by
        have h2 : 2 * (a % q) ≤ q := by omega
        exact_mod_cast h2
      rw [le_sub_iff_add_le, ← two_mul, ← mul_div_assoc, div_le_one hqR]
      exact this
    rw [min_eq_left hleR, min_eq_left hle, mul_div_cancel₀ _ (ne_of_gt hqR)]
  · push Not at hle
    have hleR : 1 - ((a % q : ℤ) : ℝ) / (q : ℝ) ≤ ((a % q : ℤ) : ℝ) / (q : ℝ) := by
      have : (q : ℝ) ≤ (2 : ℝ) * ((a % q : ℤ) : ℝ) := by
        have h2 : q ≤ 2 * (a % q) := by omega
        exact_mod_cast h2
      rw [sub_le_iff_le_add, ← two_mul, ← mul_div_assoc, one_le_div hqR]
      exact this
    rw [min_eq_right hleR, min_eq_right (le_of_lt hle)]
    push_cast
    field_simp [ne_of_gt hqR]

/-- **Quantized Divisor-Step Slack Lemma**:
if `1 ≤ d`, `d ∣ N` (`0 < N`), `Int.gcd g N = 1`, and `N ∣ (g * Q + d)`, then `d ∣ Q`, so
`N * distInt ((j * Q : ℝ) / N)` is an integer multiple of `d`; hence
`distInt ((j * Q : ℝ) / N) < (kp : ℝ) / N` (`1 ≤ kp`) and `d * k ≤ N * (((kp - 1) % d) + 1)` imply
`distInt ((j * Q : ℝ) / N) + (d * k : ℝ) / ((N : ℝ) ^ 2) ≤ (kp : ℝ) / N`. -/
lemma quantized_divisor_distInt_step
    {N k kp g d Q j : ℤ} (hN : 0 < N) (_hkp : 1 ≤ kp) (hd : 1 ≤ d)
    (hdN : d ∣ N) (hgN : Int.gcd g N = 1) (hQ : N ∣ (g * Q + d))
    (hslack : d * k ≤ N * (((kp - 1) % d) + 1))
    (hlt : distInt ((j * Q : ℝ) / (N : ℝ)) < (kp : ℝ) / (N : ℝ)) :
    distInt ((j * Q : ℝ) / (N : ℝ)) + (d * k : ℝ) / ((N : ℝ) ^ 2) ≤ (kp : ℝ) / (N : ℝ) := by
  -- Show `d ∣ Q` using Bézout `g * gcdA g N + N * gcdB g N = 1`
  have hdQ : d ∣ Q := by
    have hd_gQ : d ∣ g * Q := by
      have hd_sum : d ∣ (g * Q + d) := dvd_trans hdN hQ
      have : g * Q = (g * Q + d) - d := by ring
      rw [this]
      exact dvd_sub hd_sum (dvd_refl d)
    have hbez : ((Int.gcd g N : ℕ) : ℤ) = g * Int.gcdA g N + N * Int.gcdB g N :=
      Int.gcd_eq_gcd_ab g N
    rw [hgN] at hbez
    have h1 : (1 : ℤ) = g * Int.gcdA g N + N * Int.gcdB g N := by simpa using hbez
    have hQ_eq : Q = (g * Q) * Int.gcdA g N + N * (Q * Int.gcdB g N) := by
      calc
        Q = 1 * Q := (one_mul Q).symm
        _ = (g * Int.gcdA g N + N * Int.gcdB g N) * Q := by rw [← h1]
        _ = (g * Q) * Int.gcdA g N + N * (Q * Int.gcdB g N) := by ring
    rw [hQ_eq]
    exact dvd_add (dvd_mul_of_dvd_left hd_gQ _) (dvd_mul_of_dvd_left hdN _)
  rcases hdN with ⟨N', hN'⟩
  rcases hdQ with ⟨Q', hQ'⟩
  have hN'_pos : 0 < N' := by
    by_contra hle
    push Not at hle
    have : d * N' ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by omega) hle
    omega
  have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  have hNR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hN'R : (0 : ℝ) < (N' : ℝ) := by exact_mod_cast hN'_pos
  have hfrac_eq : (j * Q : ℝ) / (N : ℝ) = ((j * Q' : ℤ) : ℝ) / (N' : ℝ) := by
    rw [hN', hQ']
    push_cast
    field_simp [hdR, ne_of_gt hN'R]
  let s : ℤ := min ((j * Q') % N') (N' - (j * Q') % N')
  have hN_dist : (N : ℝ) * distInt ((j * Q : ℝ) / (N : ℝ)) = ((d * s : ℤ) : ℝ) := by
    have hfq : (j * Q : ℝ) / (N : ℝ) = ((j * Q' : ℤ) : ℝ) / (N' : ℝ) := hfrac_eq
    rw [hfq, hN', Int.cast_mul, mul_assoc, mul_distInt_int_div_eq hN'_pos]
    dsimp [s]; push_cast; ring
  have hds_lt_kp : d * s < kp := by
    have hmul_lt : (N : ℝ) * distInt ((j * Q : ℝ) / (N : ℝ)) < (N : ℝ) * ((kp : ℝ) / (N : ℝ)) :=
      mul_lt_mul_of_pos_left hlt hNR
    rw [hN_dist, mul_div_cancel₀ _ (ne_of_gt hNR)] at hmul_lt
    exact_mod_cast hmul_lt
  have hds_le : d * s ≤ kp - (((kp - 1) % d) + 1) := by
    have hle1 : d * s ≤ kp - 1 := by omega
    have hs_le : s ≤ (kp - 1) / d :=
      (Int.le_ediv_iff_mul_le (by omega : 0 < d)).mpr (by linarith)
    have hmul_le : d * s ≤ d * ((kp - 1) / d) :=
      mul_le_mul_of_nonneg_left hs_le (by omega)
    have hdiv_mod : d * ((kp - 1) / d) + (kp - 1) % d = kp - 1 :=
      Int.mul_ediv_add_emod (kp - 1) d
    linarith
  have hcomb : (N : ℝ) * ((d * s : ℤ) : ℝ) + (d * k : ℝ) ≤ (N : ℝ) * (kp : ℝ) := by
    have hZ : N * (d * s) + d * k ≤ N * kp := by
      have h1 : N * (d * s) ≤ N * (kp - (((kp - 1) % d) + 1)) :=
        mul_le_mul_of_nonneg_left hds_le (by omega)
      linarith
    exact_mod_cast hZ
  -- Divide by `N^2 > 0`
  have hN2_pos : (0 : ℝ) < (N : ℝ) ^ 2 := sq_pos_of_pos hNR
  rw [← le_sub_iff_add_le']
  have hdist_eq : distInt ((j * Q : ℝ) / (N : ℝ)) = ((d * s : ℤ) : ℝ) / (N : ℝ) := by
    field_simp [ne_of_gt hNR]
    linarith [hN_dist]
  rw [hdist_eq]
  have hrhs : (kp : ℝ) / (N : ℝ) - ((d * s : ℤ) : ℝ) / (N : ℝ) =
      ((N : ℝ) * (kp : ℝ) - (N : ℝ) * ((d * s : ℤ) : ℝ)) / ((N : ℝ) ^ 2) := by
    field_simp [ne_of_gt hNR]
  rw [hrhs, div_le_div_iff_of_pos_right hN2_pos]
  linarith

/-- **Four-Runner Two-Divisor Realization Theorem** (four-runner generalization of Lemma 12.6 of
Yi, Gill, Kim & Bu, `arXiv:2610.40694v3`):
given `1 ≤ k`, `1 ≤ kp`, `N = k + 2 * kp`, a unit `1 ≤ g < N` (`Int.gcd g N = 1`), positive
divisors `d₁, d₂ ∣ N`, and `Q₁, Q₂ : ℤ` with `N ∣ (g * Q₁ + d₁)` and `N ∣ (g * Q₂ + d₂)` satisfying
the boundary lower bounds at `kp` and the joint interior upper bounds on `kp < j < N - kp`, the
four-runner subtorus `T_{(g, N - g, d₁, d₂)} ⊆ (ℝ/ℤ)^4` has exact center distance
`k / (2 * N) ∈ lonelyRunnerSpectrum 1 4`. -/
theorem four_runner_two_divisor_spectrum_mem
    {N k kp g d₁ d₂ Q₁ Q₂ : ℤ}
    (hk : 1 ≤ k) (hkp : 1 ≤ kp) (hN_eq : N = k + 2 * kp)
    (hg1 : 1 ≤ g) (hgN_lt : g < N) (hgN : Int.gcd g N = 1)
    (hd₁ : 1 ≤ d₁) (hd₂ : 1 ≤ d₂)
    (hQ₁ : N ∣ (g * Q₁ + d₁)) (hQ₂ : N ∣ (g * Q₂ + d₂))
    (hbot₁ : (kp : ℝ) / (N : ℝ) ≤ distInt ((kp * Q₁ : ℝ) / (N : ℝ)))
    (hbot₂ : (kp : ℝ) / (N : ℝ) ≤ distInt ((kp * Q₂ : ℝ) / (N : ℝ)))
    (htop : ∀ j : ℤ, kp < j → j < N - kp →
      distInt ((j * Q₁ : ℝ) / (N : ℝ)) + (d₁ * k : ℝ) / ((N : ℝ) ^ 2) ≤ (kp : ℝ) / (N : ℝ) ∨
      distInt ((j * Q₂ : ℝ) / (N : ℝ)) + (d₂ * k : ℝ) / ((N : ℝ) ^ 2) ≤ (kp : ℝ) / (N : ℝ)) :
    (k : ℝ) / (2 * (N : ℝ)) ∈ lonelyRunnerSpectrum 1 4 := by
  have hN_pos : 0 < N := by omega
  have hNR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
  have hk_div_eq : (k : ℝ) / (2 * (N : ℝ)) = 1 / 2 - (kp : ℝ) / (N : ℝ) := by
    have hNR_eq : (N : ℝ) = (k : ℝ) + 2 * (kp : ℝ) := by exact_mod_cast hN_eq
    field_simp [ne_of_gt hNR]
    linarith
  let u : Fin 1 → Fin 4 → ℤ := fun _ ↦ ![g, N - g, d₁, d₂]
  have hlin : LinearIndependent ℝ (fun r : Fin 1 ↦ fun i : Fin 4 ↦ (u r i : ℝ)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc r
    fin_cases r
    have h0 := congrArg (fun f : Fin 4 → ℝ ↦ f 0) hc
    simp only [Fin.sum_univ_one, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, u,
      Matrix.cons_val_zero] at h0
    have hgnz : (g : ℝ) ≠ 0 := by exact_mod_cast (by omega : g ≠ 0)
    exact (mul_eq_zero.mp h0).resolve_right hgnz
  have hdim : IsSubtorusOfDim 1 4 (subtorusFromGenerators u) := ⟨u, hlin, rfl⟩
  have hprop : IsProperSubtorus (subtorusFromGenerators u) := by
    rw [isProperSubtorus_subtorusFromGenerators_iff]
    intro i
    refine ⟨0, ?_⟩
    fin_cases i <;> (dsimp [u]; omega)
  refine ⟨subtorusFromGenerators u, hdim, hprop, ?_⟩
  apply le_antisymm
  · -- Upper bound on `k / (2 * N)` (`≤ subtorusCenterDist`): every `y ∈ U` has some runner `≤ kp / N`
    refine le_csInf ⟨pointCenterDist 0, 0, zero_mem_subtorusFromGenerators u, rfl⟩ ?_
    rintro _ ⟨y, ⟨α, z, hyz⟩, rfl⟩
    let t : ℝ := α 0
    have hy_dist : ∀ i : Fin 4, distInt (y i - 1 / 2) = 1 / 2 - distInt (t * (u 0 i : ℝ)) := by
      intro i
      have hyi : y i = t * (u 0 i : ℝ) + (z i : ℝ) := by
        simpa [Fin.sum_univ_one, t] using hyz i
      have hsub : y i - 1 / 2 = (t * (u 0 i : ℝ) - 1 / 2) + (z i : ℝ) := by linarith
      rw [hsub, distInt_add_int, distInt_sub_half]
    suffices hex : ∃ i : Fin 4, distInt (t * (u 0 i : ℝ)) ≤ (kp : ℝ) / (N : ℝ) by
      rcases hex with ⟨i, hi⟩
      have hle_pcd : distInt (y i - 1 / 2) ≤ pointCenterDist y := le_pointCenterDist y i
      rw [hy_dist i] at hle_pcd
      linarith [hk_div_eq]
    by_contra h_all_gt
    push Not at h_all_gt
    have hgt0 : (kp : ℝ) / (N : ℝ) < distInt (t * (g : ℝ)) := by
      simpa [u] using h_all_gt 0
    have hgt1 : (kp : ℝ) / (N : ℝ) < distInt (t * ((N - g : ℤ) : ℝ)) := by
      simpa [u] using h_all_gt 1
    let x : ℝ := Int.fract (t * (g : ℝ))
    let x' : ℝ := Int.fract (-(t * ((N - g : ℤ) : ℝ)))
    have hx_bounds : (kp : ℝ) / (N : ℝ) < x ∧ x < 1 - (kp : ℝ) / (N : ℝ) := by
      unfold distInt at hgt0
      exact ⟨lt_of_lt_of_le hgt0 (min_le_left _ _), by linarith [lt_of_lt_of_le hgt0 (min_le_right _ _)]⟩
    have hx'_bounds : (kp : ℝ) / (N : ℝ) < x' ∧ x' < 1 - (kp : ℝ) / (N : ℝ) := by
      rw [← distInt_neg] at hgt1
      unfold distInt at hgt1
      exact ⟨lt_of_lt_of_le hgt1 (min_le_left _ _), by linarith [lt_of_lt_of_le hgt1 (min_le_right _ _)]⟩
    let θ : ℝ := x - x'
    have hθ_abs : |θ| < (k : ℝ) / (N : ℝ) := by
      have h1 : 1 - 2 * ((kp : ℝ) / (N : ℝ)) = (k : ℝ) / (N : ℝ) := by
        have hNR_eq : (N : ℝ) = (k : ℝ) + 2 * (kp : ℝ) := by exact_mod_cast hN_eq
        field_simp [ne_of_gt hNR]; linarith
      rw [abs_lt]
      exact ⟨by linarith [hx_bounds.1, hx'_bounds.2, h1],
             by linarith [hx_bounds.2, hx'_bounds.1, h1]⟩
    let m : ℤ := ⌊t * (g : ℝ)⌋ - ⌊-(t * ((N - g : ℤ) : ℝ))⌋
    have hm_eq : (m : ℝ) = t * (N : ℝ) - θ := by
      dsimp [m, θ, x, x']
      have hf1 := Int.floor_add_fract (t * (g : ℝ))
      have hf2 := Int.floor_add_fract (-(t * ((N - g : ℤ) : ℝ)))
      push_cast at hf2 ⊢
      linarith
    let j : ℤ := g * m - N * ⌊t * (g : ℝ)⌋
    have hj_real : ((j : ℤ) : ℝ) / (N : ℝ) =
        (1 - (g : ℝ) / (N : ℝ)) * x + ((g : ℝ) / (N : ℝ)) * x' := by
      have htg : t * (g : ℝ) = (⌊t * (g : ℝ)⌋ : ℝ) + x :=
        (Int.floor_add_fract (t * (g : ℝ))).symm
      dsimp [j]
      push_cast
      rw [hm_eq]
      dsimp [θ]
      field_simp [ne_of_gt hNR]
      rw [mul_comm (g : ℝ) t]
      linear_combination (N : ℝ) * htg
    have hg_div_pos : 0 < (g : ℝ) / (N : ℝ) := div_pos (by exact_mod_cast hg1) hNR
    have hg_div_lt1 : (g : ℝ) / (N : ℝ) < 1 := (div_lt_one hNR).mpr (by exact_mod_cast hgN_lt)
    have hkp_lt_j : kp < j := by
      have hltR : (kp : ℝ) / (N : ℝ) < ((j : ℤ) : ℝ) / (N : ℝ) := by
        rw [hj_real]
        have h1 : (1 - (g : ℝ) / (N : ℝ)) * ((kp : ℝ) / (N : ℝ)) <
            (1 - (g : ℝ) / (N : ℝ)) * x :=
          mul_lt_mul_of_pos_left hx_bounds.1 (by linarith)
        have h2 : ((g : ℝ) / (N : ℝ)) * ((kp : ℝ) / (N : ℝ)) <
            ((g : ℝ) / (N : ℝ)) * x' :=
          mul_lt_mul_of_pos_left hx'_bounds.1 hg_div_pos
        linarith
      have hmul := mul_lt_mul_of_pos_left hltR hNR
      rw [mul_div_cancel₀ _ (ne_of_gt hNR), mul_div_cancel₀ _ (ne_of_gt hNR)] at hmul
      exact_mod_cast hmul
    have hj_lt_Nkp : j < N - kp := by
      have hltR : ((j : ℤ) : ℝ) / (N : ℝ) < ((N - kp : ℤ) : ℝ) / (N : ℝ) := by
        have hrhs : ((N - kp : ℤ) : ℝ) / (N : ℝ) = 1 - (kp : ℝ) / (N : ℝ) := by
          push_cast; field_simp [ne_of_gt hNR]
        rw [hrhs, hj_real]
        have h1 : (1 - (g : ℝ) / (N : ℝ)) * x <
            (1 - (g : ℝ) / (N : ℝ)) * (1 - (kp : ℝ) / (N : ℝ)) :=
          mul_lt_mul_of_pos_left hx_bounds.2 (by linarith)
        have h2 : ((g : ℝ) / (N : ℝ)) * x' <
            ((g : ℝ) / (N : ℝ)) * (1 - (kp : ℝ) / (N : ℝ)) :=
          mul_lt_mul_of_pos_left hx'_bounds.2 hg_div_pos
        linarith
      have hmul := mul_lt_mul_of_pos_left hltR hNR
      rw [mul_div_cancel₀ _ (ne_of_gt hNR), mul_div_cancel₀ _ (ne_of_gt hNR)] at hmul
      exact_mod_cast hmul
    have hdiv_bound : ∀ (d Q : ℤ), 1 ≤ d → N ∣ (g * Q + d) →
        distInt ((j * Q : ℝ) / (N : ℝ)) + (d * k : ℝ) / ((N : ℝ) ^ 2) ≤ (kp : ℝ) / (N : ℝ) →
        distInt (t * (d : ℝ)) < (kp : ℝ) / (N : ℝ) := by
      intro d Q hd hQ hstep
      have hdvd_dm : N ∣ (d * m + j * Q) := by
        have hid : d * m + j * Q = (g * Q + d) * m - Q * (N * ⌊t * (g : ℝ)⌋) := by
          dsimp [j]; ring
        rw [hid]
        exact dvd_sub (dvd_mul_of_dvd_left hQ m)
          (dvd_mul_of_dvd_right (dvd_mul_right N _) Q)
      rcases hdvd_dm with ⟨w, hw⟩
      have hdm_dist : distInt ((d * m : ℝ) / (N : ℝ)) = distInt ((j * Q : ℝ) / (N : ℝ)) := by
        have heq : (d * m : ℝ) / (N : ℝ) = -((j * Q : ℝ) / (N : ℝ)) + (w : ℝ) := by
          have hwR : (d : ℝ) * (m : ℝ) + (j : ℝ) * (Q : ℝ) = (N : ℝ) * (w : ℝ) := by
            exact_mod_cast hw
          field_simp [ne_of_gt hNR]
          linarith
        rw [heq, distInt_add_int, distInt_neg]
      have htd_eq : t * (d : ℝ) = (d * m : ℝ) / (N : ℝ) + ((d : ℝ) * θ / (N : ℝ)) := by
        have ht_eq : t = ((m : ℝ) + θ) / (N : ℝ) := by
          field_simp [ne_of_gt hNR]; linarith [hm_eq]
        rw [ht_eq]
        field_simp [ne_of_gt hNR]
      have hd_posR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
      have herr_lt : |(d : ℝ) * θ / (N : ℝ)| < (d * k : ℝ) / ((N : ℝ) ^ 2) := by
        rw [abs_div, abs_mul, abs_of_pos hd_posR, abs_of_pos hNR]
        have h1 : (d : ℝ) * |θ| < (d : ℝ) * ((k : ℝ) / (N : ℝ)) :=
          mul_lt_mul_of_pos_left hθ_abs hd_posR
        have h2 : (d : ℝ) * ((k : ℝ) / (N : ℝ)) / (N : ℝ) = (d * k : ℝ) / ((N : ℝ) ^ 2) := by
          field_simp [ne_of_gt hNR]
        rw [← h2]
        exact div_lt_div_of_pos_right h1 hNR
      calc
        distInt (t * (d : ℝ)) ≤
            distInt ((d * m : ℝ) / (N : ℝ)) + |(d : ℝ) * θ / (N : ℝ)| := by
          rw [htd_eq]; exact distInt_add_le _ _
        _ = distInt ((j * Q : ℝ) / (N : ℝ)) + |(d : ℝ) * θ / (N : ℝ)| := by rw [hdm_dist]
        _ < distInt ((j * Q : ℝ) / (N : ℝ)) + (d * k : ℝ) / ((N : ℝ) ^ 2) := by linarith
        _ ≤ (kp : ℝ) / (N : ℝ) := hstep
    rcases htop j hkp_lt_j hj_lt_Nkp with h1 | h2
    · have hlt := hdiv_bound d₁ Q₁ hd₁ hQ₁ h1
      have hgt2 : (kp : ℝ) / (N : ℝ) < distInt (t * (d₁ : ℝ)) := by simpa [u] using h_all_gt 2
      linarith
    · have hlt := hdiv_bound d₂ Q₂ hd₂ hQ₂ h2
      have hgt3 : (kp : ℝ) / (N : ℝ) < distInt (t * (d₂ : ℝ)) := by simpa [u] using h_all_gt 3
      linarith
  · -- Lower bound on loneliness / upper bound `subtorusCenterDist ≤ k / (2 * N)` at `t = m / N`
    rw [hk_div_eq, subtorusCenterDist_le_iff_exists (by decide : 0 < 4) hdim]
    let m : ℤ := kp * Int.gcdA g N
    have hgm_sub : g * m - kp = -(N * (kp * Int.gcdB g N)) := by
      have hbez : ((Int.gcd g N : ℕ) : ℤ) = g * Int.gcdA g N + N * Int.gcdB g N :=
        Int.gcd_eq_gcd_ab g N
      rw [hgN] at hbez
      have h1 : (1 : ℤ) = g * Int.gcdA g N + N * Int.gcdB g N := by simpa using hbez
      calc
        g * m - kp = (g * Int.gcdA g N - 1) * kp := by dsimp [m]; ring
        _ = (-(N * Int.gcdB g N)) * kp := by
          have : g * Int.gcdA g N - 1 = -(N * Int.gcdB g N) := by linarith
          rw [this]
        _ = -(N * (kp * Int.gcdB g N)) := by ring
    let x : Fin 4 → ℝ := fun i ↦ ((m : ℝ) / (N : ℝ)) * (u 0 i : ℝ)
    refine ⟨x, ⟨fun _ ↦ (m : ℝ) / (N : ℝ), 0, fun i ↦ by simp [x]⟩, ?_⟩
    have hkp_dist : distInt ((kp : ℝ) / (N : ℝ)) = (kp : ℝ) / (N : ℝ) := by
      have h0 : 0 ≤ (kp : ℝ) / (N : ℝ) := div_nonneg (by exact_mod_cast (by omega : 0 ≤ kp)) (le_of_lt hNR)
      have hhalf : (kp : ℝ) / (N : ℝ) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ hNR (by norm_num : (0 : ℝ) < 2)]
        have : 2 * kp ≤ N := by omega
        exact_mod_cast (by linarith : kp * 2 ≤ 1 * N)
      have hfr : Int.fract ((kp : ℝ) / (N : ℝ)) = (kp : ℝ) / (N : ℝ) :=
        Int.fract_eq_iff.mpr ⟨h0, by linarith, ⟨0, by push_cast; ring⟩⟩
      unfold distInt
      rw [hfr, min_eq_left (by linarith)]
    have hx0 : distInt (x 0) = (kp : ℝ) / (N : ℝ) := by
      have heq : x 0 = (kp : ℝ) / (N : ℝ) + ((-(kp * Int.gcdB g N) : ℤ) : ℝ) := by
        dsimp [x, u]
        have hgmR : (g : ℝ) * (m : ℝ) - (kp : ℝ) = -((N : ℝ) * ((kp * Int.gcdB g N : ℤ) : ℝ)) := by
          exact_mod_cast hgm_sub
        push_cast at hgmR ⊢
        field_simp [ne_of_gt hNR]
        linarith
      rw [heq, distInt_add_int, hkp_dist]
    have hx1 : distInt (x 1) = (kp : ℝ) / (N : ℝ) := by
      have heq : x 1 = -(x 0) + (m : ℝ) := by
        dsimp [x, u]; push_cast; field_simp [ne_of_gt hNR]; ring
      rw [heq, distInt_add_int, distInt_neg, hx0]
    have hdiv_bot : ∀ (d Q : ℤ), N ∣ (g * Q + d) →
        (kp : ℝ) / (N : ℝ) ≤ distInt ((kp * Q : ℝ) / (N : ℝ)) →
        (kp : ℝ) / (N : ℝ) ≤ distInt (((m : ℝ) / (N : ℝ)) * (d : ℝ)) := by
      intro d Q hQ hbot
      have hdvd : N ∣ (d * m + kp * Q) := by
        have hid : d * m + kp * Q = (g * Q + d) * m - Q * (g * m - kp) := by ring
        rw [hid, hgm_sub]
        exact dvd_sub (dvd_mul_of_dvd_left hQ m)
          (dvd_mul_of_dvd_right (dvd_neg.mpr (dvd_mul_right N _)) Q)
      rcases hdvd with ⟨w, hw⟩
      have heq : ((m : ℝ) / (N : ℝ)) * (d : ℝ) = -((kp * Q : ℝ) / (N : ℝ)) + (w : ℝ) := by
        have hwR : (d : ℝ) * (m : ℝ) + (kp : ℝ) * (Q : ℝ) = (N : ℝ) * (w : ℝ) := by
          exact_mod_cast hw
        field_simp [ne_of_gt hNR]; linarith
      rw [heq, distInt_add_int, distInt_neg]
      exact hbot
    intro i
    fin_cases i
    · exact le_of_eq hx0.symm
    · exact le_of_eq hx1.symm
    · exact hdiv_bot d₁ Q₁ hQ₁ hbot₁
    · exact hdiv_bot d₂ Q₂ hQ₂ hbot₂

/-- Direct contact corollary combining `quantized_divisor_distInt_step` with
`four_runner_two_divisor_spectrum_mem`. -/
theorem four_runner_two_divisor_spectrum_mem_of_contact
    {N k kp g d₁ d₂ Q₁ Q₂ : ℤ}
    (hk : 1 ≤ k) (hkp : 1 ≤ kp) (hN_eq : N = k + 2 * kp)
    (hg1 : 1 ≤ g) (hgN_lt : g < N) (hgN : Int.gcd g N = 1)
    (hd₁ : 1 ≤ d₁) (hd₂ : 1 ≤ d₂) (hd₁N : d₁ ∣ N) (hd₂N : d₂ ∣ N)
    (hQ₁ : N ∣ (g * Q₁ + d₁)) (hQ₂ : N ∣ (g * Q₂ + d₂))
    (hslack₁ : d₁ * k ≤ N * (((kp - 1) % d₁) + 1))
    (hslack₂ : d₂ * k ≤ N * (((kp - 1) % d₂) + 1))
    (hbot₁ : (kp : ℝ) / (N : ℝ) ≤ distInt ((kp * Q₁ : ℝ) / (N : ℝ)))
    (hbot₂ : (kp : ℝ) / (N : ℝ) ≤ distInt ((kp * Q₂ : ℝ) / (N : ℝ)))
    (hcontact : ∀ j : ℤ, kp < j → j < N - kp →
      distInt ((j * Q₁ : ℝ) / (N : ℝ)) < (kp : ℝ) / (N : ℝ) ∨
      distInt ((j * Q₂ : ℝ) / (N : ℝ)) < (kp : ℝ) / (N : ℝ)) :
    (k : ℝ) / (2 * (N : ℝ)) ∈ lonelyRunnerSpectrum 1 4 := by
  have hN_pos : 0 < N := by omega
  refine four_runner_two_divisor_spectrum_mem hk hkp hN_eq hg1 hgN_lt hgN hd₁ hd₂ hQ₁ hQ₂
    hbot₁ hbot₂ (fun j hj1 hj2 ↦ ?_)
  rcases hcontact j hj1 hj2 with h1 | h2
  · exact Or.inl (quantized_divisor_distInt_step hN_pos hkp hd₁ hd₁N hgN hQ₁ hslack₁ h1)
  · exact Or.inr (quantized_divisor_distInt_step hN_pos hkp hd₂ hd₂N hgN hQ₂ hslack₂ h2)

end TruthMines.LonelyRunnerCodimensionThree
