import TruthMines.LonelyRunnerCodimensionThree.TwoDivisorRealization

set_option autoImplicit false

/-!
# Primitive Tangential Hermite Normal Form, `distInt` Contact Bridge & Pinch Obstruction

This module connects the `3`D Carathéodory parallelogram tile decomposition of `ZonotopeContact3D`
to the `1`D cyclic `distInt` framework of `TwoDivisorRealization`:

1. **`k = 1` Odd-Modulus Base Case (`one_div_two_mul_odd_mem_lonelyRunnerSpectrum_one_four`)**:
   Every odd modulus `N = 1 + 2 * kp` (`1 ≤ kp`) satisfies
   `1 / (2 * N) ∈ lonelyRunnerSpectrum 1 4` via `T_{(1, N - 1, 1, 1)}`.
2. **Non-Primitive Tangential Step-Down & `2`D Unimodular HNF
   (`exists_primitive_hnf_two_tangential_tile_3d`)**:
   Divides out any non-unit common divisor of either active tangential vector by parity-preserving
   integer rounding into one transverse column, and normalizes the two primitive tangential vectors
   via an explicit unimodular row change on rows `1, 2` to `v_a = ![1, 0]` and `v_b = ![h, ds]`
   with `1 ≤ ds`, `0 ≤ h < ds`, and `Int.gcd h ds = 1` (in particular `v_b = ![0, 1]` when `ds = 1`).
3. **Standard Tile `distInt` Contact & Primitivity (`tileMatrix3D_std_contact_bounds`,
   `contact_vector_primitive_3d`)**:
   Translates `tileMatrix3D N Q ![1, 0] ![0, 1]` boundary attainment and interior parity-coset
   avoidance into `distInt` inequalities across `kp ≤ j ≤ N - kp`, and proves that every attaining
   contact vector `t₁ = (k, m₁, m₂)` is primitive in `ℤ^3` (`Int.gcd k (Int.gcd m₁ m₂) = 1`).
4. **Pinch Divisibility Obstruction (`fourColCompression_std_pinch_eq_zero`,
   `dvd_transverse_of_pinch_slice`)**:
   At any interior slice `kp < j < N - kp` where `distInt (j * Q 0 / N) = kp / N` while
   `kp / N < distInt (j * Q 1 / N)`, every admissible `4`-column compression
   `fourColCompression A N q Q ![1, 0] ![0, 1]` (`1 ≤ A ≤ N - 1`) satisfies `A * Q 0 - N * q 0 = 0`
   and hence `(N / Int.gcd (Q 0) N) ∣ A`.
-/

namespace TruthMines.LonelyRunnerCodimensionThree

open TruthMines.LonelyRunnerSpectralGap

/-! ### Section 1: `k = 1` Universal Odd-Modulus Base Case -/

/-- For every `1 ≤ kp` and `N = 1 + 2 * kp`, `(1 : ℝ) / (2 * N) ∈ lonelyRunnerSpectrum 1 4`,
realized by `T_{(1, N - 1, 1, 1)}`. -/
theorem one_div_two_mul_odd_mem_lonelyRunnerSpectrum_one_four
    {N kp : ℤ} (hkp : 1 ≤ kp) (hN_eq : N = 1 + 2 * kp) :
    (1 : ℝ) / (2 * (N : ℝ)) ∈ lonelyRunnerSpectrum 1 4 := by
  have hN_pos : 0 < N := by omega
  have hNR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
  have hgN : Int.gcd 1 N = 1 := by simp
  have hQ : N ∣ (1 * (N - 1) + 1) := ⟨1, by ring⟩
  have hslack : (1 : ℤ) * 1 ≤ N * (((kp - 1) % 1) + 1) := by
    rw [Int.emod_one]; omega
  have hbot : (kp : ℝ) / (N : ℝ) ≤ distInt (((kp * (N - 1) : ℤ) : ℝ) / (N : ℝ)) := by
    have hmul : (N : ℝ) * distInt (((kp * (N - 1) : ℤ) : ℝ) / (N : ℝ)) = (kp : ℝ) := by
      rw [mul_distInt_int_div_eq hN_pos]
      have hmod : (kp * (N - 1)) % N = N - kp := by
        have heq : kp * (N - 1) = (N - kp) + N * (kp - 1) := by ring
        rw [heq, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
      rw [hmod]
      have hmin : min (N - kp) (N - (N - kp)) = kp := by
        rw [min_eq_right (by omega)]; omega
      exact_mod_cast hmin
    rw [div_le_iff₀ hNR, mul_comm]
    linarith
  have hbot' : (kp : ℝ) / (N : ℝ) ≤ distInt ((kp : ℝ) * ((N - 1 : ℤ) : ℝ) / (N : ℝ)) := by
    simpa [Int.cast_mul] using hbot
  simpa using four_runner_two_divisor_spectrum_mem_of_contact
    (le_refl 1) hkp hN_eq (le_refl 1) (by omega) hgN (le_refl 1) (le_refl 1)
    (one_dvd N) (one_dvd N) hQ hQ hslack hslack hbot' hbot' (fun j hj1 hj2 ↦ by omega)
/-! ### Section 2: Parity-Preserving Rounding & Primitive Tangential Reduction -/

/-- For `1 ≤ e` and `|α| ≤ e`, there exists an integer `s₀` with `|s₀| ≤ e - 1`,
`2 ∣ (e - 1 - s₀)`, and `|α - s₀| ≤ 1`. -/
lemma parity_rounding_step {e : ℤ} (he : 1 ≤ e) {α : ℝ} (hα : |α| ≤ (e : ℝ)) :
    ∃ s₀ : ℤ, |s₀| ≤ e - 1 ∧ 2 ∣ (e - 1 - s₀) ∧ |α - (s₀ : ℝ)| ≤ 1 := by
  have hα_bnd : -(e : ℝ) ≤ α ∧ α ≤ (e : ℝ) := abs_le.mp hα
  let fl : ℤ := ⌊(α + (e : ℝ)) / 2⌋
  have hfl_nonneg : 0 ≤ fl := Int.floor_nonneg.mpr (by linarith)
  let m : ℤ := min (e - 1) fl
  have hm0 : 0 ≤ m := le_min (by omega) hfl_nonneg
  have hm1 : m ≤ e - 1 := min_le_left _ _
  let s₀ : ℤ := 2 * m - (e - 1)
  refine ⟨s₀, ?_, ⟨e - 1 - m, by dsimp [s₀]; ring⟩, ?_⟩
  · rw [abs_le]
    dsimp [s₀]; omega
  · rw [abs_le]
    by_cases hle : fl ≤ e - 1
    · have hm_eq : m = fl := min_eq_right hle
      have h1 : (fl : ℝ) ≤ (α + (e : ℝ)) / 2 := Int.floor_le _
      have h2 : (α + (e : ℝ)) / 2 < (fl : ℝ) + 1 := Int.lt_floor_add_one _
      have hsR : (s₀ : ℝ) = 2 * (fl : ℝ) - ((e : ℝ) - 1) := by
        dsimp [s₀]; rw [hm_eq]; push_cast; ring
      rw [hsR]
      constructor <;> linarith
    · push Not at hle
      have he_le_fl : e ≤ fl := by omega
      have heR : (e : ℝ) ≤ (α + (e : ℝ)) / 2 :=
        le_trans (by exact_mod_cast he_le_fl) (Int.floor_le _)
      have hα_eq : α = (e : ℝ) := by linarith
      have hm_eq : m = e - 1 := min_eq_left (by omega)
      have hsR : (s₀ : ℝ) = (e : ℝ) - 1 := by
        dsimp [s₀]; rw [hm_eq]; push_cast; ring
      rw [hα_eq, hsR]
      constructor <;> linarith

/-- Dividing a nonzero `2`D integer vector `v` by `e = Int.gcd (v 0) (v 1)` produces `1 ≤ e`,
`v r = e * v' r`, and `Int.gcd (v' 0) (v' 1) = 1`. -/
lemma extract_primitive_vec2 {v : Fin 2 → ℤ} (hv : v 0 ≠ 0 ∨ v 1 ≠ 0) :
    ∃ (e : ℤ) (v' : Fin 2 → ℤ),
      1 ≤ e ∧ (∀ r : Fin 2, v r = e * v' r) ∧ Int.gcd (v' 0) (v' 1) = 1 := by
  let g : ℕ := Int.gcd (v 0) (v 1)
  have hg_pos : 0 < g := by
    rcases hv with h0 | h1
    · exact Nat.gcd_pos_of_pos_left _ (Int.natAbs_pos.mpr h0)
    · exact Nat.gcd_pos_of_pos_right _ (Int.natAbs_pos.mpr h1)
  let e : ℤ := (g : ℤ)
  have he1 : 1 ≤ e := by dsimp [e]; exact_mod_cast hg_pos
  have hd0 : e ∣ v 0 := Int.gcd_dvd_left (v 0) (v 1)
  have hd1 : e ∣ v 1 := Int.gcd_dvd_right (v 0) (v 1)
  let v' : Fin 2 → ℤ := fun r ↦ v r / e
  have hv_eq : ∀ r : Fin 2, v r = e * v' r := by
    intro r
    fin_cases r
    · exact (Int.mul_ediv_cancel' hd0).symm
    · exact (Int.mul_ediv_cancel' hd1).symm
  have hcop : Int.gcd (v' 0) (v' 1) = 1 := by
    have hmul : Int.gcd (e * v' 0) (e * v' 1) = e.natAbs * Int.gcd (v' 0) (v' 1) :=
      Int.gcd_mul_left e (v' 0) (v' 1)
    rw [← hv_eq 0, ← hv_eq 1] at hmul
    have hnat : e.natAbs = g := Int.natAbs_natCast g
    rw [hnat] at hmul
    have hg_eq : g * 1 = g * Int.gcd (v' 0) (v' 1) := by
      simpa [g] using hmul
    exact (Nat.mul_right_inj (ne_of_gt hg_pos)).mp hg_eq |>.symm
  exact ⟨e, v', he1, hv_eq, hcop⟩

/-- Upgrades `exists_two_tangential_tile_3d` so that both tangential vectors `v'_a, v'_b` are
primitive in `ℤ^2` (`Int.gcd (v'_a 0) (v'_a 1) = 1` and `Int.gcd (v'_b 0) (v'_b 1) = 1`). -/
theorem exists_primitive_two_tangential_tile_3d {n : ℕ} {ρ : ℝ} (hρ_pos : 0 < ρ)
    {C₁ : Fin 3 → Fin n → ℤ} {t₁ : Fin 3 → ℤ} {a b : Fin n}
    (hC₁_nonneg : ∀ j : Fin n, 0 ≤ C₁ 0 j)
    (htwo_pos : ∃ j₁ j₂ : Fin n, j₁ ≠ j₂ ∧ 1 ≤ C₁ 0 j₁ ∧ 1 ≤ C₁ 0 j₂)
    (ht₁_cl : (fun s ↦ (t₁ s : ℝ)) ∈ closedZonotope ρ C₁)
    (hρ_eq : ρ = (t₁ 0 : ℝ) / ((∑ j : Fin n, C₁ 0 j : ℤ) : ℝ))
    (ha0 : C₁ 0 a = 0) (hb0 : C₁ 0 b = 0)
    (hdet_ab : det2Int (fun r ↦ C₁ r.succ a) (fun r ↦ C₁ r.succ b) ≠ 0) :
    ∃ (j₀ : Fin n) (q_nt : Fin n → Fin 2 → ℤ) (v'_a v'_b : Fin 2 → ℤ),
      let I_pos := Finset.univ.filter (fun j : Fin n ↦ 1 ≤ C₁ 0 j)
      let N := ∑ j ∈ I_pos, C₁ 0 j
      let Q : Fin 2 → ℤ := fun r ↦ ∑ j ∈ I_pos, q_nt j r
      j₀ ∈ I_pos ∧ 2 ≤ I_pos.card ∧
      Int.gcd (v'_a 0) (v'_a 1) = 1 ∧ Int.gcd (v'_b 0) (v'_b 1) = 1 ∧
      det2Int v'_a v'_b ≠ 0 ∧
      N = ∑ j : Fin n, C₁ 0 j ∧
      fullParityCoset (tileMatrix3D N Q v'_a v'_b) = fullParityCoset C₁ ∧
      (fun s ↦ (t₁ s : ℝ)) ∈ closedZonotope ρ (tileMatrix3D N Q v'_a v'_b) ∧
      (∀ (u_pos : Fin n → ℝ) (u_a u_b : ℝ),
        (∀ j ∈ I_pos, |u_pos j| < ρ) → |u_a| < ρ → |u_b| < ρ →
        ![∑ j ∈ I_pos, (C₁ 0 j : ℝ) * u_pos j,
          (∑ j ∈ I_pos, (q_nt j 0 : ℝ) * u_pos j) + (v'_a 0 : ℝ) * u_a + (v'_b 0 : ℝ) * u_b,
          (∑ j ∈ I_pos, (q_nt j 1 : ℝ) * u_pos j) + (v'_a 1 : ℝ) * u_a + (v'_b 1 : ℝ) * u_b] ∈
            openZonotope ρ C₁) ∧
      (∀ (A : ℤ) (q : Fin 2 → ℤ) (μ : Fin n → ℝ),
        (∀ j ∈ I_pos, 0 ≤ μ j ∧ μ j ≤ 1) →
        (A : ℝ) = (∑ j ∈ I_pos, μ j * (C₁ 0 j : ℝ)) →
        (∀ r : Fin 2, (q r : ℝ) = ∑ j ∈ I_pos, μ j * (q_nt j r : ℝ)) →
        openZonotope ρ (fourColCompression A N q Q v'_a v'_b) ⊆ openZonotope ρ C₁) := by
  obtain ⟨a', b', j₀, ε, q_nt0, hj₀_mem, hcard_pos, ha'I, hb'I, hab', hdet0,
    hε_pm, hq_nt0_def, hN_eq, hpar0, hcl0, _⟩ :=
    exists_two_tangential_tile_3d hρ_pos hC₁_nonneg htwo_pos ht₁_cl hρ_eq ha0 hb0 hdet_ab
  let I_pos : Finset (Fin n) := Finset.univ.filter (fun j : Fin n ↦ 1 ≤ C₁ 0 j)
  let I_zero : Finset (Fin n) := Finset.univ.filter (fun j : Fin n ↦ C₁ 0 j = 0)
  let I_rem : Finset (Fin n) := (I_zero.erase a').erase b'
  let N : ℤ := ∑ j ∈ I_pos, C₁ 0 j
  let Q₀ : Fin 2 → ℤ := fun r ↦ ∑ j ∈ I_pos, q_nt0 j r
  let v_a : Fin 2 → ℤ := fun r ↦ C₁ r.succ a'
  let v_b : Fin 2 → ℤ := fun r ↦ C₁ r.succ b'
  have hva_nz : v_a 0 ≠ 0 ∨ v_a 1 ≠ 0 := by
    by_contra hz; push Not at hz
    apply hdet0; dsimp [det2Int, v_a] at hz ⊢; rw [hz.1, hz.2]; ring
  have hvb_nz : v_b 0 ≠ 0 ∨ v_b 1 ≠ 0 := by
    by_contra hz; push Not at hz
    apply hdet0; dsimp [det2Int, v_b] at hz ⊢; rw [hz.1, hz.2]; ring
  obtain ⟨e_a, v'_a, hea1, hva_eq, hva_cop⟩ := extract_primitive_vec2 hva_nz
  obtain ⟨e_b, v'_b, heb1, hvb_eq, hvb_cop⟩ := extract_primitive_vec2 hvb_nz
  have hdet' : det2Int v'_a v'_b ≠ 0 := by
    intro hz
    apply hdet0
    have : det2Int v_a v_b = e_a * e_b * det2Int v'_a v'_b := by
      dsimp [det2Int]; rw [hva_eq 0, hva_eq 1, hvb_eq 0, hvb_eq 1]; ring
    rw [this, hz, mul_zero]
  -- Extract `u_tile` from `t₁ ∈ closedZonotope ρ (tileMatrix3D N Q₀ v_a v_b)`
  rcases hcl0 with ⟨u_tile, hu_tile, ht_tile⟩
  have hN_pos : 0 < N := by
    rcases htwo_pos with ⟨j₁, j₂, hne, hj₁, hj₂⟩
    have h1 : j₁ ∈ I_pos := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj₁⟩
    calc
      (0 : ℤ) < 1 := zero_lt_one
      _ ≤ C₁ 0 j₁ := hj₁
      _ ≤ ∑ j ∈ I_pos, C₁ 0 j := Finset.single_le_sum (fun j _ ↦ hC₁_nonneg j) h1
  have hNR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
  have hu0_eq : u_tile 0 = ρ := by
    have h0 : (t₁ 0 : ℝ) = (N : ℝ) * u_tile 0 := by
      have h0' := ht_tile 0
      rw [Fin.sum_univ_three] at h0'
      simp only [tileMatrix3D, ↓reduceDIte, Int.cast_zero, zero_mul, add_zero] at h0'
      exact h0'
    have ht0 : (t₁ 0 : ℝ) = ρ * (N : ℝ) := by
      have hN_eq' : N = ∑ j : Fin n, C₁ 0 j := hN_eq
      rw [hρ_eq, ← hN_eq']; field_simp [ne_of_gt hNR]
    nlinarith
  let α_a : ℝ := (e_a : ℝ) * (u_tile 1 / ρ)
  let α_b : ℝ := (e_b : ℝ) * (u_tile 2 / ρ)
  have hα_a : |α_a| ≤ (e_a : ℝ) := by
    dsimp [α_a]
    rw [abs_mul, abs_div, abs_of_pos (by exact_mod_cast (by omega : 0 < e_a)), abs_of_pos hρ_pos]
    have : |u_tile 1| / ρ ≤ 1 := (div_le_one hρ_pos).mpr (hu_tile 1)
    nlinarith [show (0 : ℝ) ≤ (e_a : ℝ) by exact_mod_cast (by omega : 0 ≤ e_a)]
  have hα_b : |α_b| ≤ (e_b : ℝ) := by
    dsimp [α_b]
    rw [abs_mul, abs_div, abs_of_pos (by exact_mod_cast (by omega : 0 < e_b)), abs_of_pos hρ_pos]
    have : |u_tile 2| / ρ ≤ 1 := (div_le_one hρ_pos).mpr (hu_tile 2)
    nlinarith [show (0 : ℝ) ≤ (e_b : ℝ) by exact_mod_cast (by omega : 0 ≤ e_b)]
  obtain ⟨s_a, hsa_bnd, ⟨ka_par, hka_par⟩, hsa_approx⟩ := parity_rounding_step hea1 hα_a
  obtain ⟨s_b, hsb_bnd, ⟨kb_par, hkb_par⟩, hsb_approx⟩ := parity_rounding_step heb1 hα_b
  let q_nt : Fin n → Fin 2 → ℤ := fun j r ↦
    q_nt0 j r + if j = j₀ then s_a * v'_a r + s_b * v'_b r else 0
  let Q : Fin 2 → ℤ := fun r ↦ ∑ j ∈ I_pos, q_nt j r
  have hQ_eq : ∀ r : Fin 2, Q r = Q₀ r + s_a * v'_a r + s_b * v'_b r := by
    intro r
    dsimp [Q, Q₀, q_nt]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq' I_pos j₀, ite_eq_left_iff.mpr (fun h ↦ absurd hj₀_mem h)]; ring
  have hmulti : ∀ (u_pos : Fin n → ℝ) (u_a u_b : ℝ),
      (∀ j ∈ I_pos, |u_pos j| < ρ) → |u_a| < ρ → |u_b| < ρ →
      ![∑ j ∈ I_pos, (C₁ 0 j : ℝ) * u_pos j,
        (∑ j ∈ I_pos, (q_nt j 0 : ℝ) * u_pos j) + (v'_a 0 : ℝ) * u_a + (v'_b 0 : ℝ) * u_b,
        (∑ j ∈ I_pos, (q_nt j 1 : ℝ) * u_pos j) + (v'_a 1 : ℝ) * u_a + (v'_b 1 : ℝ) * u_b] ∈
          openZonotope ρ C₁ := by
    have hpart_disj : Disjoint I_pos I_zero := by
      rw [Finset.disjoint_left]
      intro j hj1 hj0
      have h1 := (Finset.mem_filter.mp hj1).2
      have h0 := (Finset.mem_filter.mp hj0).2
      omega
    have hpart_union : I_pos ∪ I_zero = Finset.univ := by
      ext j
      simp only [I_pos, I_zero, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        iff_true]
      have := hC₁_nonneg j
      omega
    have hb'_er : b' ∈ I_zero.erase a' := Finset.mem_erase.mpr ⟨hab'.symm, hb'I⟩
    have hI_zero_decomp : ∀ f : Fin n → ℝ,
        (∑ j ∈ I_zero, f j) = f a' + f b' + ∑ l ∈ I_rem, f l := by
      intro f
      rw [← Finset.add_sum_erase _ _ ha'I, ← Finset.add_sum_erase _ _ hb'_er]
      dsimp [I_rem]; ring
    intro u_pos u_a u_b hu_pos_lt hu_a hu_b
    have heaR : (0 : ℝ) < (e_a : ℝ) := by exact_mod_cast (by omega : 0 < e_a)
    have hebR : (0 : ℝ) < (e_b : ℝ) := by exact_mod_cast (by omega : 0 < e_b)
    let u_w : Fin n → ℝ := fun j ↦
      if j ∈ I_pos then u_pos j
      else if j = a' then ((s_a : ℝ) * u_pos j₀ + u_a) / (e_a : ℝ)
      else if j = b' then ((s_b : ℝ) * u_pos j₀ + u_b) / (e_b : ℝ)
      else (ε j : ℝ) * u_pos j₀
    refine ⟨u_w, fun j ↦ ?_, fun s ↦ ?_⟩
    · dsimp [u_w]
      split_ifs with h1 h2 h3
      · exact hu_pos_lt j h1
      · rw [abs_div, abs_of_pos heaR, div_lt_iff₀ heaR]
        have hsaR : |(s_a : ℝ)| ≤ (e_a : ℝ) - 1 := by exact_mod_cast hsa_bnd
        calc
          |(s_a : ℝ) * u_pos j₀ + u_a|
            ≤ |(s_a : ℝ)| * |u_pos j₀| + |u_a| := by
              rw [← abs_mul]; exact abs_add_le _ _
          _ ≤ ((e_a : ℝ) - 1) * ρ + |u_a| := by
              nlinarith [abs_nonneg (s_a : ℝ), hu_pos_lt j₀ hj₀_mem]
          _ < ((e_a : ℝ) - 1) * ρ + ρ := by linarith [hu_a]
          _ = ρ * (e_a : ℝ) := by ring
      · rw [abs_div, abs_of_pos hebR, div_lt_iff₀ hebR]
        have hsbR : |(s_b : ℝ)| ≤ (e_b : ℝ) - 1 := by exact_mod_cast hsb_bnd
        calc
          |(s_b : ℝ) * u_pos j₀ + u_b|
            ≤ |(s_b : ℝ)| * |u_pos j₀| + |u_b| := by
              rw [← abs_mul]; exact abs_add_le _ _
          _ ≤ ((e_b : ℝ) - 1) * ρ + |u_b| := by
              nlinarith [abs_nonneg (s_b : ℝ), hu_pos_lt j₀ hj₀_mem]
          _ < ((e_b : ℝ) - 1) * ρ + ρ := by linarith [hu_b]
          _ = ρ * (e_b : ℝ) := by ring
      · have hj_zero : j ∈ I_zero := by
          have : j ∈ I_pos ∪ I_zero := by rw [hpart_union]; exact Finset.mem_univ j
          exact (Finset.mem_union.mp this).resolve_left h1
        have hj_rem : j ∈ I_rem :=
          Finset.mem_erase.mpr ⟨h3, Finset.mem_erase.mpr ⟨h2, hj_zero⟩⟩
        rw [abs_mul]
        have habs_ε : |(ε j : ℝ)| = 1 := by
          rcases hε_pm j hj_rem with he | he <;> simp [he]
        rw [habs_ε, one_mul]
        exact hu_pos_lt j₀ hj₀_mem
    · conv_rhs => rw [← hpart_union, Finset.sum_union hpart_disj]
      have hpos_eq : ∀ f : Fin n → ℝ,
          (∑ j ∈ I_pos, f j * u_w j) = ∑ j ∈ I_pos, f j * u_pos j :=
        fun f ↦ Finset.sum_congr rfl fun j hj ↦ by simp [u_w, hj]
      have ha'_not_pos : a' ∉ I_pos := Finset.disjoint_right.mp hpart_disj ha'I
      have hb'_not_pos : b' ∉ I_pos := Finset.disjoint_right.mp hpart_disj hb'I
      have hzero_eq : ∀ f : Fin n → ℝ,
          (∑ j ∈ I_zero, f j * u_w j) =
            f a' * (((s_a : ℝ) * u_pos j₀ + u_a) / (e_a : ℝ)) +
              f b' * (((s_b : ℝ) * u_pos j₀ + u_b) / (e_b : ℝ)) +
              u_pos j₀ * ∑ l ∈ I_rem, (ε l : ℝ) * f l := by
        intro f
        rw [hI_zero_decomp (fun j ↦ f j * u_w j)]
        have hwa : u_w a' = ((s_a : ℝ) * u_pos j₀ + u_a) / (e_a : ℝ) := by
          simp [u_w, ha'_not_pos]
        have hwb : u_w b' = ((s_b : ℝ) * u_pos j₀ + u_b) / (e_b : ℝ) := by
          simp [u_w, hb'_not_pos, hab'.symm]
        rw [hwa, hwb]
        congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun l hl ↦ ?_
        have hlb : l ≠ b' := (Finset.mem_erase.mp hl).1
        have hla : l ≠ a' := (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1
        have hl0 : l ∈ I_zero := (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).2
        have hlnp : l ∉ I_pos := Finset.disjoint_right.mp hpart_disj hl0
        simp [u_w, hlnp, hla, hlb]
        ring
      have hr : ∀ r : Fin 2,
          (∑ j ∈ I_pos, (q_nt j r : ℝ) * u_pos j) +
            (v'_a r : ℝ) * u_a + (v'_b r : ℝ) * u_b =
            (∑ j ∈ I_pos, (C₁ r.succ j : ℝ) * u_pos j) +
              ((C₁ r.succ a' : ℝ) * (((s_a : ℝ) * u_pos j₀ + u_a) / (e_a : ℝ)) +
                (C₁ r.succ b' : ℝ) * (((s_b : ℝ) * u_pos j₀ + u_b) / (e_b : ℝ)) +
                u_pos j₀ * ∑ l ∈ I_rem, (ε l : ℝ) * (C₁ r.succ l : ℝ)) := by
        intro r
        have hca : (C₁ r.succ a' : ℝ) * (((s_a : ℝ) * u_pos j₀ + u_a) / (e_a : ℝ)) =
            (v'_a r : ℝ) * ((s_a : ℝ) * u_pos j₀ + u_a) := by
          have : C₁ r.succ a' = e_a * v'_a r := hva_eq r
          rw [this]; push_cast; field_simp [ne_of_gt heaR]
        have hcb : (C₁ r.succ b' : ℝ) * (((s_b : ℝ) * u_pos j₀ + u_b) / (e_b : ℝ)) =
            (v'_b r : ℝ) * ((s_b : ℝ) * u_pos j₀ + u_b) := by
          have : C₁ r.succ b' = e_b * v'_b r := hvb_eq r
          rw [this]; push_cast; field_simp [ne_of_gt hebR]
        rw [hca, hcb]
        have hqnt_sum : (∑ j ∈ I_pos, (C₁ r.succ j : ℝ) * u_pos j) +
            u_pos j₀ * ((s_a : ℝ) * (v'_a r : ℝ) + (s_b : ℝ) * (v'_b r : ℝ) +
              ∑ l ∈ I_rem, (ε l : ℝ) * (C₁ r.succ l : ℝ)) =
              ∑ j ∈ I_pos, (q_nt j r : ℝ) * u_pos j := by
          have hq_exp : ∀ j ∈ I_pos,
              q_nt j r = C₁ r.succ j +
                if j = j₀ then s_a * v'_a r + s_b * v'_b r + ∑ l ∈ I_rem, ε l * C₁ r.succ l
                else 0 := by
            intro j hj
            dsimp [q_nt]
            rw [hq_nt0_def j hj r]
            split_ifs <;> ring
          calc
            (∑ j ∈ I_pos, (C₁ r.succ j : ℝ) * u_pos j) +
                u_pos j₀ * ((s_a : ℝ) * (v'_a r : ℝ) + (s_b : ℝ) * (v'_b r : ℝ) +
                  ∑ l ∈ I_rem, (ε l : ℝ) * (C₁ r.succ l : ℝ))
              = ∑ j ∈ I_pos, ((C₁ r.succ j : ℝ) +
                  if j = j₀ then (s_a : ℝ) * (v'_a r : ℝ) + (s_b : ℝ) * (v'_b r : ℝ) +
                    ∑ l ∈ I_rem, (ε l : ℝ) * (C₁ r.succ l : ℝ)
                  else 0) * u_pos j := by
                have hj₀_I : j₀ ∈ I_pos := hj₀_mem
                simp_rw [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul]
                rw [Finset.sum_ite_eq' I_pos j₀]
                simp only [hj₀_I, ↓reduceIte, mul_comm]
            _ = ∑ j ∈ I_pos, (q_nt j r : ℝ) * u_pos j := by
                refine Finset.sum_congr rfl fun j hj ↦ ?_
                rw [hq_exp j hj]
                split_ifs <;> (push_cast; ring)
        rw [← hqnt_sum]; ring
      fin_cases s
      · change (∑ j ∈ I_pos, (C₁ 0 j : ℝ) * u_pos j) =
          (∑ j ∈ I_pos, (C₁ 0 j : ℝ) * u_w j) + ∑ j ∈ I_zero, (C₁ 0 j : ℝ) * u_w j
        rw [hpos_eq, hzero_eq]
        have h0z : ∀ j ∈ I_zero, (C₁ 0 j : ℝ) = 0 := fun j hj ↦ by
          exact_mod_cast (Finset.mem_filter.mp hj).2
        have hrem0 : (∑ l ∈ I_rem, (ε l : ℝ) * (C₁ 0 l : ℝ)) = 0 :=
          Finset.sum_eq_zero fun l hl ↦ by
            have hl0 : l ∈ I_zero := (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).2
            rw [h0z l hl0, mul_zero]
        rw [h0z a' ha'I, h0z b' hb'I, hrem0]; ring
      · change (∑ j ∈ I_pos, (q_nt j 0 : ℝ) * u_pos j) + (v'_a 0 : ℝ) * u_a + (v'_b 0 : ℝ) * u_b =
          (∑ j ∈ I_pos, (C₁ (0 : Fin 2).succ j : ℝ) * u_w j) +
            ∑ j ∈ I_zero, (C₁ (0 : Fin 2).succ j : ℝ) * u_w j
        rw [hpos_eq, hzero_eq]; exact hr 0
      · change (∑ j ∈ I_pos, (q_nt j 1 : ℝ) * u_pos j) + (v'_a 1 : ℝ) * u_a + (v'_b 1 : ℝ) * u_b =
          (∑ j ∈ I_pos, (C₁ (1 : Fin 2).succ j : ℝ) * u_w j) +
            ∑ j ∈ I_zero, (C₁ (1 : Fin 2).succ j : ℝ) * u_w j
        rw [hpos_eq, hzero_eq]; exact hr 1
  refine ⟨j₀, q_nt, v'_a, v'_b, hj₀_mem, hcard_pos, hva_cop, hvb_cop, hdet', hN_eq, ?_, ?_,
    hmulti, ?_⟩
  · -- 1. Parity coset equality
    rw [← hpar0]
    have hdiff : ∀ s : Fin 3, ∃ kp_s : ℤ,
        zonotopeParity (tileMatrix3D N Q₀ v_a v_b) s -
          zonotopeParity (tileMatrix3D N Q v'_a v'_b) s = 2 * kp_s := by
      intro s
      fin_cases s
      · refine ⟨0, ?_⟩
        change zonotopeParity (tileMatrix3D N Q₀ v_a v_b) 0 -
          zonotopeParity (tileMatrix3D N Q v'_a v'_b) 0 = 2 * 0
        rw [zonotopeParity_tileMatrix3D_zero, zonotopeParity_tileMatrix3D_zero]
        ring
      · refine ⟨ka_par * v'_a 0 + kb_par * v'_b 0, ?_⟩
        change zonotopeParity (tileMatrix3D N Q₀ v_a v_b) (0 : Fin 2).succ -
          zonotopeParity (tileMatrix3D N Q v'_a v'_b) (0 : Fin 2).succ = _
        rw [zonotopeParity_tileMatrix3D_succ, zonotopeParity_tileMatrix3D_succ,
          hQ_eq 0, hva_eq 0, hvb_eq 0]
        linear_combination v'_a 0 * hka_par + v'_b 0 * hkb_par
      · refine ⟨ka_par * v'_a 1 + kb_par * v'_b 1, ?_⟩
        change zonotopeParity (tileMatrix3D N Q₀ v_a v_b) (1 : Fin 2).succ -
          zonotopeParity (tileMatrix3D N Q v'_a v'_b) (1 : Fin 2).succ = _
        rw [zonotopeParity_tileMatrix3D_succ, zonotopeParity_tileMatrix3D_succ,
          hQ_eq 1, hva_eq 1, hvb_eq 1]
        linear_combination v'_a 1 * hka_par + v'_b 1 * hkb_par
    choose kp_s hkp_s using hdiff
    ext t
    dsimp [fullParityCoset]
    constructor
    · rintro ⟨w, htw⟩
      refine ⟨fun s ↦ w s - kp_s s, fun s ↦ ?_⟩
      rw [htw s]
      have hsR : (zonotopeParity (tileMatrix3D N Q₀ v_a v_b) s : ℝ) -
          (zonotopeParity (tileMatrix3D N Q v'_a v'_b) s : ℝ) = 2 * (kp_s s : ℝ) := by
        exact_mod_cast hkp_s s
      push_cast; linarith
    · rintro ⟨w, htw⟩
      refine ⟨fun s ↦ w s + kp_s s, fun s ↦ ?_⟩
      rw [htw s]
      have hsR : (zonotopeParity (tileMatrix3D N Q₀ v_a v_b) s : ℝ) -
          (zonotopeParity (tileMatrix3D N Q v'_a v'_b) s : ℝ) = 2 * (kp_s s : ℝ) := by
        exact_mod_cast hkp_s s
      push_cast; linarith
  · -- 2. Closed zonotope attainment on `tileMatrix3D N Q v'_a v'_b`
    refine ⟨![ρ, ρ * (α_a - (s_a : ℝ)), ρ * (α_b - (s_b : ℝ))], fun i ↦ ?_, fun s ↦ ?_⟩
    · fin_cases i
      · simp [abs_of_pos hρ_pos]
      · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
        rw [abs_mul, abs_of_pos hρ_pos]; nlinarith [hsa_approx]
      · simp only [Fin.reduceFinMk, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
        rw [abs_mul, abs_of_pos hρ_pos]; nlinarith [hsb_approx]
    · have hρ_nz : ρ ≠ 0 := ne_of_gt hρ_pos
      have hr_eq : ∀ r : Fin 2,
          (t₁ r.succ : ℝ) =
            (Q r : ℝ) * ρ + (v'_a r : ℝ) * (ρ * (α_a - (s_a : ℝ))) +
              (v'_b r : ℝ) * (ρ * (α_b - (s_b : ℝ))) := by
        intro r
        have htr := ht_tile r.succ
        rw [Fin.sum_univ_three] at htr
        have hne : r.succ ≠ 0 := Fin.succ_ne_zero r
        simp only [tileMatrix3D, hne, ↓reduceDIte, Fin.pred_succ] at htr
        change (t₁ r.succ : ℝ) = (Q₀ r : ℝ) * u_tile 0 + (v_a r : ℝ) * u_tile 1 +
          (v_b r : ℝ) * u_tile 2 at htr
        rw [htr, hu0_eq, hQ_eq r, hva_eq r, hvb_eq r]
        dsimp [α_a, α_b]
        push_cast
        field_simp [hρ_nz]
        ring
      rw [Fin.sum_univ_three]
      fin_cases s
      · change (t₁ 0 : ℝ) = _
        have h0 := ht_tile 0
        rw [Fin.sum_univ_three] at h0
        dsimp [tileMatrix3D] at h0 ⊢
        push_cast at h0 ⊢
        rw [h0, hu0_eq]; ring
      · exact hr_eq 0
      · exact hr_eq 1
  · -- 3. Direct `Z_1` open-zonotope containment into `openZonotope ρ C₁`
    intro A q μ hμ hA hq t ht
    rcases ht with ⟨u', hu', htu'⟩
    let u_pos : Fin n → ℝ := fun j ↦ μ j * u' 0 + (1 - μ j) * u' 1
    have hu_pos_lt : ∀ j ∈ I_pos, |u_pos j| < ρ := by
      intro j hj
      rcases hμ j hj with ⟨h0, h1⟩
      have h1m : 0 ≤ 1 - μ j := by linarith
      dsimp [u_pos]
      by_cases hμ0 : μ j = 0
      · rw [hμ0]; simpa using hu' 1
      · have hμ_pos : 0 < μ j := lt_of_le_of_ne h0 (Ne.symm hμ0)
        calc
          |μ j * u' 0 + (1 - μ j) * u' 1|
            ≤ |μ j * u' 0| + |(1 - μ j) * u' 1| := abs_add_le _ _
          _ = μ j * |u' 0| + (1 - μ j) * |u' 1| := by
              rw [abs_mul, abs_mul, abs_of_nonneg h0, abs_of_nonneg h1m]
          _ < μ j * ρ + (1 - μ j) * ρ :=
              add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left (hu' 0) hμ_pos)
                (mul_le_mul_of_nonneg_left (le_of_lt (hu' 1)) h1m)
          _ = ρ := by ring
    have hmem := hmulti u_pos (u' 2) (u' 3) hu_pos_lt (hu' 2) (hu' 3)
    have hlin : ∀ f : Fin n → ℝ,
        (∑ j ∈ I_pos, f j * u_pos j) =
          (∑ j ∈ I_pos, μ j * f j) * u' 0 +
            ((∑ j ∈ I_pos, f j) - ∑ j ∈ I_pos, μ j * f j) * u' 1 := by
      intro f
      rw [sub_mul, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul,
        ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ by dsimp [u_pos]; ring
    have ht_eq : t = ![∑ j ∈ I_pos, (C₁ 0 j : ℝ) * u_pos j,
        (∑ j ∈ I_pos, (q_nt j 0 : ℝ) * u_pos j) + (v'_a 0 : ℝ) * u' 2 + (v'_b 0 : ℝ) * u' 3,
        (∑ j ∈ I_pos, (q_nt j 1 : ℝ) * u_pos j) + (v'_a 1 : ℝ) * u' 2 + (v'_b 1 : ℝ) * u' 3] := by
      ext s
      rw [htu' s, Fin.sum_univ_four]
      fin_cases s
      · simp only [Fin.zero_eta, Matrix.cons_val_zero, fourColCompression, ↓reduceDIte,
          Int.cast_zero, zero_mul, add_zero]
        rw [hlin (fun j ↦ (C₁ 0 j : ℝ)), ← hA]
        change _ * u' 0 + ((((∑ j ∈ I_pos, C₁ 0 j : ℤ) - A : ℤ) : ℝ) * u' 1) = _
        push_cast; ring
      · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, fourColCompression]
        rw [hlin (fun j ↦ (q_nt j 0 : ℝ)), ← hq 0]
        change (q 0 : ℝ) * u' 0 + ((((∑ j ∈ I_pos, q_nt j 0 : ℤ) - q 0 : ℤ) : ℝ) * u' 1) +
          (v'_a 0 : ℝ) * u' 2 + (v'_b 0 : ℝ) * u' 3 = _
        push_cast; ring
      · simp only [Fin.reduceFinMk, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
          fourColCompression]
        rw [hlin (fun j ↦ (q_nt j 1 : ℝ)), ← hq 1]
        change (q 1 : ℝ) * u' 0 + ((((∑ j ∈ I_pos, q_nt j 1 : ℤ) - q 1 : ℤ) : ℝ) * u' 1) +
          (v'_a 1 : ℝ) * u' 2 + (v'_b 1 : ℝ) * u' 3 = _
        push_cast; ring
    rwa [ht_eq]
/-! ### Section 3: `2`D Unimodular Tangential Hermite Normal Form -/

/-- Explicit `GL_2(ℤ)` normalization of two non-collinear primitive vectors `v_a, v_b ∈ ℤ^2` to
`![1, 0]` and `![h, ds]` with `1 ≤ ds = |det2Int v_a v_b|`, `0 ≤ h < ds`, and `Int.gcd h ds = 1`. -/
lemma hnf2_primitive_pair {v_a v_b : Fin 2 → ℤ}
    (ha_cop : Int.gcd (v_a 0) (v_a 1) = 1)
    (hb_cop : Int.gcd (v_b 0) (v_b 1) = 1)
    (hdet : det2Int v_a v_b ≠ 0) :
    let ds : ℤ := |det2Int v_a v_b|
    ∃ (h : ℤ) (L₂ L₂_inv : (Fin 2 → ℤ) → (Fin 2 → ℤ)),
      1 ≤ ds ∧ 0 ≤ h ∧ h < ds ∧ Int.gcd h ds = 1 ∧
      (∀ w : Fin 2 → ℤ, L₂_inv (L₂ w) = w) ∧
      (∀ z : Fin 2 → ℤ, L₂ (L₂_inv z) = z) ∧
      (∀ x y : Fin 2 → ℤ, L₂ (fun r ↦ x r + y r) = fun r ↦ L₂ x r + L₂ y r) ∧
      (∀ (c : ℤ) (x : Fin 2 → ℤ), L₂ (fun r ↦ c * x r) = fun r ↦ c * L₂ x r) ∧
      L₂ v_a = ![1, 0] ∧ L₂ v_b = ![h, ds] := by
  intro ds
  have hds_pos : 0 < ds := abs_pos.mpr hdet
  have hds1 : 1 ≤ ds := by omega
  let u₀ : ℤ := Int.gcdA (v_a 0) (v_a 1)
  let u₁ : ℤ := Int.gcdB (v_a 0) (v_a 1)
  have hbez : v_a 0 * u₀ + v_a 1 * u₁ = 1 := by
    have h := Int.gcd_eq_gcd_ab (v_a 0) (v_a 1)
    rw [ha_cop] at h
    simpa using h.symm
  let σ : ℤ := if 0 < det2Int v_a v_b then 1 else -1
  have hσ_sq : σ * σ = 1 := by
    dsimp [σ]; split_ifs <;> ring
  have hσ_det : σ * det2Int v_a v_b = ds := by
    dsimp [σ, ds]
    split_ifs with hp
    · rw [abs_of_pos hp]; ring
    · have hneg : det2Int v_a v_b < 0 := lt_of_le_of_ne (le_of_not_gt hp) hdet
      rw [abs_of_neg hneg]; ring
  let b₀ : ℤ := u₀ * v_b 0 + u₁ * v_b 1
  let sh : ℤ := b₀ / ds
  let h : ℤ := b₀ % ds
  have hh0 : 0 ≤ h := Int.emod_nonneg b₀ (ne_of_gt hds_pos)
  have hh_lt : h < ds := Int.emod_lt_of_pos b₀ hds_pos
  have hb₀_decomp : b₀ - sh * ds = h := by
    have := Int.mul_ediv_add_emod b₀ ds
    dsimp [sh, h]; linarith
  let L₂ : (Fin 2 → ℤ) → (Fin 2 → ℤ) := fun w ↦
    ![(u₀ * w 0 + u₁ * w 1) - sh * (σ * (-v_a 1 * w 0 + v_a 0 * w 1)),
      σ * (-v_a 1 * w 0 + v_a 0 * w 1)]
  let L₂_inv : (Fin 2 → ℤ) → (Fin 2 → ℤ) := fun z ↦
    ![v_a 0 * (z 0 + sh * z 1) - u₁ * (σ * z 1),
      v_a 1 * (z 0 + sh * z 1) + u₀ * (σ * z 1)]
  have hleft : ∀ w : Fin 2 → ℤ, L₂_inv (L₂ w) = w := by
    intro w; ext r; fin_cases r
    · change v_a 0 * (L₂ w 0 + sh * L₂ w 1) - u₁ * (σ * L₂ w 1) = w 0
      dsimp [L₂]
      calc
        v_a 0 * (u₀ * w 0 + u₁ * w 1 - sh * (σ * (-v_a 1 * w 0 + v_a 0 * w 1)) +
            sh * (σ * (-v_a 1 * w 0 + v_a 0 * w 1))) -
          u₁ * (σ * (σ * (-v_a 1 * w 0 + v_a 0 * w 1)))
          = (v_a 0 * u₀ + (σ * σ) * v_a 1 * u₁) * w 0 +
              (1 - σ * σ) * v_a 0 * u₁ * w 1 := by ring
        _ = w 0 := by rw [hσ_sq]; linear_combination w 0 * hbez
    · change v_a 1 * (L₂ w 0 + sh * L₂ w 1) + u₀ * (σ * L₂ w 1) = w 1
      dsimp [L₂]
      calc
        v_a 1 * (u₀ * w 0 + u₁ * w 1 - sh * (σ * (-v_a 1 * w 0 + v_a 0 * w 1)) +
            sh * (σ * (-v_a 1 * w 0 + v_a 0 * w 1))) +
          u₀ * (σ * (σ * (-v_a 1 * w 0 + v_a 0 * w 1)))
          = (1 - σ * σ) * v_a 1 * u₀ * w 0 +
              ((σ * σ) * v_a 0 * u₀ + v_a 1 * u₁) * w 1 := by ring
        _ = w 1 := by rw [hσ_sq]; linear_combination w 1 * hbez
  have hright : ∀ z : Fin 2 → ℤ, L₂ (L₂_inv z) = z := by
    intro z; ext r; fin_cases r
    · change (u₀ * L₂_inv z 0 + u₁ * L₂_inv z 1) -
        sh * (σ * (-v_a 1 * L₂_inv z 0 + v_a 0 * L₂_inv z 1)) = z 0
      dsimp [L₂_inv]
      have h1 : -v_a 1 * (v_a 0 * (z 0 + sh * z 1) - u₁ * (σ * z 1)) +
          v_a 0 * (v_a 1 * (z 0 + sh * z 1) + u₀ * (σ * z 1)) =
            (v_a 0 * u₀ + v_a 1 * u₁) * (σ * z 1) := by ring
      rw [h1, hbez, one_mul]
      calc
        u₀ * (v_a 0 * (z 0 + sh * z 1) - u₁ * (σ * z 1)) +
            u₁ * (v_a 1 * (z 0 + sh * z 1) + u₀ * (σ * z 1)) - sh * (σ * (σ * z 1))
          = (v_a 0 * u₀ + v_a 1 * u₁) * z 0 +
              ((v_a 0 * u₀ + v_a 1 * u₁) - σ * σ) * sh * z 1 := by ring
        _ = z 0 := by rw [hbez, hσ_sq]; ring
    · change σ * (-v_a 1 * L₂_inv z 0 + v_a 0 * L₂_inv z 1) = z 1
      dsimp [L₂_inv]
      calc
        σ * (-v_a 1 * (v_a 0 * (z 0 + sh * z 1) - u₁ * (σ * z 1)) +
            v_a 0 * (v_a 1 * (z 0 + sh * z 1) + u₀ * (σ * z 1)))
          = (σ * σ) * (v_a 0 * u₀ + v_a 1 * u₁) * z 1 := by ring
        _ = z 1 := by rw [hσ_sq, hbez]; ring
  have hadd : ∀ x y : Fin 2 → ℤ, L₂ (fun r ↦ x r + y r) = fun r ↦ L₂ x r + L₂ y r := by
    intro x y; ext r; fin_cases r <;> (dsimp [L₂]; ring)
  have hsmul : ∀ (c : ℤ) (x : Fin 2 → ℤ), L₂ (fun r ↦ c * x r) = fun r ↦ c * L₂ x r := by
    intro c x; ext r; fin_cases r <;> (dsimp [L₂]; ring)
  have hLa : L₂ v_a = ![1, 0] := by
    ext r; fin_cases r
    · dsimp [L₂]; linear_combination hbez
    · dsimp [L₂]; ring
  have hLb : L₂ v_b = ![h, ds] := by
    have hdet_vb : -v_a 1 * v_b 0 + v_a 0 * v_b 1 = det2Int v_a v_b := by
      dsimp [det2Int]; ring
    ext r; fin_cases r
    · change (u₀ * v_b 0 + u₁ * v_b 1) - sh * (σ * (-v_a 1 * v_b 0 + v_a 0 * v_b 1)) = h
      rw [hdet_vb, hσ_det]; exact hb₀_decomp
    · change σ * (-v_a 1 * v_b 0 + v_a 0 * v_b 1) = ds
      rw [hdet_vb, hσ_det]
  have hh_cop : Int.gcd h ds = 1 := by
    let g : ℤ := (Int.gcd h ds : ℤ)
    have hg_h : g ∣ h := Int.gcd_dvd_left h ds
    have hg_ds : g ∣ ds := Int.gcd_dvd_right h ds
    have hvb_inv : v_b = L₂_inv ![h, ds] := by rw [← hLb, hleft]
    have hg_vb0 : g ∣ v_b 0 := by
      rw [hvb_inv]; dsimp [L₂_inv]
      exact dvd_sub (dvd_mul_of_dvd_right (dvd_add hg_h (dvd_mul_of_dvd_right hg_ds sh)) _)
        (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hg_ds σ) _)
    have hg_vb1 : g ∣ v_b 1 := by
      rw [hvb_inv]; dsimp [L₂_inv]
      exact dvd_add (dvd_mul_of_dvd_right (dvd_add hg_h (dvd_mul_of_dvd_right hg_ds sh)) _)
        (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hg_ds σ) _)
    have hg_1 : g ∣ 1 := by
      have hb := Int.gcd_eq_gcd_ab (v_b 0) (v_b 1)
      rw [hb_cop] at hb
      have h1 : (1 : ℤ) = v_b 0 * Int.gcdA (v_b 0) (v_b 1) + v_b 1 * Int.gcdB (v_b 0) (v_b 1) := by
        simpa using hb
      rw [h1]
      exact dvd_add (dvd_mul_of_dvd_left hg_vb0 _) (dvd_mul_of_dvd_left hg_vb1 _)
    have hnonneg : 0 ≤ g := Nat.cast_nonneg _
    have hle1 : g ≤ 1 := Int.le_of_dvd zero_lt_one hg_1
    have hpos : 0 < g := by
      dsimp [g]
      exact_mod_cast Nat.gcd_pos_of_pos_right h.natAbs (Int.natAbs_pos.mpr (ne_of_gt hds_pos))
    have hg_eq1 : g = 1 := by omega
    exact Int.ofNat.inj hg_eq1
  exact ⟨h, L₂, L₂_inv, hds1, hh0, hh_lt, hh_cop, hleft, hright, hadd, hsmul, hLa, hLb⟩

/-! ### Section 4: Standard `3`D Tile `distInt` Contact Equivalence & Contact Primitivity -/

/-- Exact `distInt` boundary and interior cyclic-orbit conditions extracted from
`tileMatrix3D N Q ![1, 0] ![0, 1]` at `ρ = k / N` (`N = k + 2 * kp`). -/
theorem tileMatrix3D_std_contact_bounds
    {N k kp : ℤ} (hk : 1 ≤ k) (hkp : 1 ≤ kp) (hN_eq : N = k + 2 * kp)
    {Q : Fin 2 → ℤ} {t₁ : Fin 3 → ℤ} (ht₁0 : t₁ 0 = k)
    (ht₁_par : (fun s ↦ (t₁ s : ℝ)) ∈ fullParityCoset (tileMatrix3D N Q ![1, 0] ![0, 1]))
    (ht₁_cl : (fun s ↦ (t₁ s : ℝ)) ∈
      closedZonotope ((k : ℝ) / (N : ℝ)) (tileMatrix3D N Q ![1, 0] ![0, 1]))
    (hdisj : fullParityCoset (tileMatrix3D N Q ![1, 0] ![0, 1]) ∩
      openZonotope ((k : ℝ) / (N : ℝ)) (tileMatrix3D N Q ![1, 0] ![0, 1]) = ∅) :
    (∀ r : Fin 2, 2 ∣ (t₁ r.succ - (Q r + 1))) ∧
    (∀ r : Fin 2, |k * Q r - N * t₁ r.succ| ≤ k) ∧
    (∀ r : Fin 2, (kp : ℝ) / (N : ℝ) ≤ distInt (((kp * Q r : ℤ) : ℝ) / (N : ℝ))) ∧
    (∀ j : ℤ, kp < j → j < N - kp →
      distInt (((j * Q 0 : ℤ) : ℝ) / (N : ℝ)) ≤ (kp : ℝ) / (N : ℝ) ∨
      distInt (((j * Q 1 : ℤ) : ℝ) / (N : ℝ)) ≤ (kp : ℝ) / (N : ℝ)) := by
  have hN_pos : 0 < N := by omega
  have hNR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
  have hpar_succ : ∀ r : Fin 2,
      zonotopeParity (tileMatrix3D N Q ![1, 0] ![0, 1]) r.succ = Q r + 1 := by
    intro r
    rw [zonotopeParity_tileMatrix3D_succ]
    fin_cases r <;> simp
  -- 1. Parity of `t₁ r.succ`
  rcases ht₁_par with ⟨w_t, hw_t⟩
  have ht_mod : ∀ r : Fin 2, t₁ r.succ = Q r + 1 + 2 * w_t r.succ := by
    intro r
    have hr := hw_t r.succ
    rw [hpar_succ r] at hr
    change ((t₁ r.succ : ℤ) : ℝ) = ((Q r + 1 + 2 * w_t r.succ : ℤ) : ℝ) at hr
    exact_mod_cast hr
  -- 2. `|k * Q r - N * t₁ r.succ| ≤ k`
  rcases ht₁_cl with ⟨u, hu, htu⟩
  have hu0 : u 0 = (k : ℝ) / (N : ℝ) := by
    have h0 := htu 0
    rw [Fin.sum_univ_three] at h0
    simp only [tileMatrix3D, ↓reduceDIte, Int.cast_zero, zero_mul, add_zero] at h0
    rw [ht₁0] at h0
    field_simp [ne_of_gt hNR] at h0 ⊢
    linarith
  have htr_u : ∀ r : Fin 2, (t₁ r.succ : ℝ) = (Q r : ℝ) * ((k : ℝ) / (N : ℝ)) + u r.succ := by
    intro r
    have hr := htu r.succ
    rw [Fin.sum_univ_three] at hr
    have hne : r.succ ≠ 0 := Fin.succ_ne_zero r
    simp only [tileMatrix3D, hne, ↓reduceDIte, Fin.pred_succ] at hr
    fin_cases r
    · change (t₁ 1 : ℝ) = (Q 0 : ℝ) * ((k : ℝ) / (N : ℝ)) + u 1
      dsimp at hr
      push_cast at hr
      rw [hr, hu0]; ring
    · change (t₁ 2 : ℝ) = (Q 1 : ℝ) * ((k : ℝ) / (N : ℝ)) + u 2
      dsimp at hr
      push_cast at hr
      rw [hr, hu0]; ring
  have habs_c : ∀ r : Fin 2, |k * Q r - N * t₁ r.succ| ≤ k := by
    intro r
    have h1 : |(N : ℝ) * u r.succ| ≤ (k : ℝ) := by
      rw [abs_mul, abs_of_pos hNR]
      have h2 := mul_le_mul_of_nonneg_left (hu r.succ) (le_of_lt hNR)
      have h3 : (N : ℝ) * ((k : ℝ) / (N : ℝ)) = (k : ℝ) := mul_div_cancel₀ _ (ne_of_gt hNR)
      linarith
    have heq : (N : ℝ) * u r.succ = -(((k * Q r - N * t₁ r.succ : ℤ) : ℝ)) := by
      have hr := htr_u r
      push_cast; field_simp [ne_of_gt hNR] at hr; linarith
    rw [heq, abs_neg] at h1
    exact_mod_cast h1
  -- 3. Boundary `distInt` lower bound at `kp`
  have hbot : ∀ r : Fin 2, (kp : ℝ) / (N : ℝ) ≤ distInt (((kp * Q r : ℤ) : ℝ) / (N : ℝ)) := by
    intro r
    have hur_le1 : |u r.succ| ≤ 1 := by
      refine le_trans (hu r.succ) ?_
      rw [div_le_one hNR]
      exact_mod_cast (by omega : k ≤ N)
    have hd_u : distInt ((1 - u r.succ) / 2) = (1 - |u r.succ|) / 2 :=
      distInt_half_sub_half_mul hur_le1
    have hrel : (1 - u r.succ) / 2 =
        -(((kp * Q r : ℤ) : ℝ) / (N : ℝ)) + ((-(w_t r.succ) : ℤ) : ℝ) := by
      have hr := htr_u r
      have hm : (t₁ r.succ : ℝ) = (Q r : ℝ) + 1 + 2 * (w_t r.succ : ℝ) := by
        exact_mod_cast ht_mod r
      have hNR_eq : (N : ℝ) = (k : ℝ) + 2 * (kp : ℝ) := by exact_mod_cast hN_eq
      rw [div_eq_iff (by norm_num : (2 : ℝ) ≠ 0)]
      push_cast
      field_simp [ne_of_gt hNR] at hr ⊢
      linear_combination hr - (N : ℝ) * hm - (Q r : ℝ) * hNR_eq
    rw [hrel, distInt_add_int, distInt_neg] at hd_u
    rw [hd_u]
    have hNR_eq : (N : ℝ) = (k : ℝ) + 2 * (kp : ℝ) := by exact_mod_cast hN_eq
    have hub : |u r.succ| ≤ (k : ℝ) / (N : ℝ) := hu r.succ
    have hk_eq : (1 - (k : ℝ) / (N : ℝ)) / 2 = (kp : ℝ) / (N : ℝ) := by
      field_simp [ne_of_gt hNR]; linarith
    linarith
  -- 4. Interior `distInt` upper bound on `kp < j < N - kp`
  have hint : ∀ j : ℤ, kp < j → j < N - kp →
      distInt (((j * Q 0 : ℤ) : ℝ) / (N : ℝ)) ≤ (kp : ℝ) / (N : ℝ) ∨
      distInt (((j * Q 1 : ℤ) : ℝ) / (N : ℝ)) ≤ (kp : ℝ) / (N : ℝ) := by
    intro j hj1 hj2
    by_contra hboth
    push Not at hboth
    rcases hboth with ⟨hgt0, hgt1⟩
    let x : Fin 2 → ℝ := fun r ↦ ((j * Q r : ℤ) : ℝ) / (N : ℝ)
    let fl : Fin 2 → ℤ := fun r ↦ ⌊x r⌋
    let u_int : Fin 3 → ℝ :=
      ![((N - 2 * j : ℤ) : ℝ) / (N : ℝ),
        2 * x 0 - 2 * (fl 0 : ℝ) - 1,
        2 * x 1 - 2 * (fl 1 : ℝ) - 1]
    have hu_int_lt : ∀ i : Fin 3, |u_int i| < (k : ℝ) / (N : ℝ) := by
      intro i
      have hNR_eq : (N : ℝ) = (k : ℝ) + 2 * (kp : ℝ) := by exact_mod_cast hN_eq
      fin_cases i
      · dsimp [u_int]
        rw [abs_div, abs_of_pos hNR, div_lt_div_iff_of_pos_right hNR]
        have habsZ : |N - 2 * j| < k := by rw [abs_lt]; omega
        exact_mod_cast habsZ
      · change |2 * x 0 - 2 * (fl 0 : ℝ) - 1| < (k : ℝ) / (N : ℝ)
        have habs_eq : |2 * x 0 - 2 * (fl 0 : ℝ) - 1| = 1 - 2 * distInt (x 0) := by
          have : 2 * x 0 - 2 * (fl 0 : ℝ) - 1 = -(1 + 2 * (⌊x 0⌋ : ℝ) - 2 * x 0) := by
            dsimp [fl]; ring
          rw [this, abs_neg, abs_one_add_two_floor_sub_two_mul]
        rw [habs_eq]
        have hk_eq : 1 - 2 * ((kp : ℝ) / (N : ℝ)) = (k : ℝ) / (N : ℝ) := by
          field_simp [ne_of_gt hNR]; linarith
        linarith
      · change |2 * x 1 - 2 * (fl 1 : ℝ) - 1| < (k : ℝ) / (N : ℝ)
        have habs_eq : |2 * x 1 - 2 * (fl 1 : ℝ) - 1| = 1 - 2 * distInt (x 1) := by
          have : 2 * x 1 - 2 * (fl 1 : ℝ) - 1 = -(1 + 2 * (⌊x 1⌋ : ℝ) - 2 * x 1) := by
            dsimp [fl]; ring
          rw [this, abs_neg, abs_one_add_two_floor_sub_two_mul]
        rw [habs_eq]
        have hk_eq : 1 - 2 * ((kp : ℝ) / (N : ℝ)) = (k : ℝ) / (N : ℝ) := by
          field_simp [ne_of_gt hNR]; linarith
        linarith
    let t_hit : Fin 3 → ℝ := fun s ↦
      ∑ i : Fin 3, (tileMatrix3D N Q ![1, 0] ![0, 1] s i : ℝ) * u_int i
    have hmem_open : t_hit ∈
        openZonotope ((k : ℝ) / (N : ℝ)) (tileMatrix3D N Q ![1, 0] ![0, 1]) :=
      ⟨u_int, hu_int_lt, fun _ ↦ rfl⟩
    have hmem_par : t_hit ∈ fullParityCoset (tileMatrix3D N Q ![1, 0] ![0, 1]) := by
      refine ⟨![-j, -(fl 0) - 1, -(fl 1) - 1], fun s ↦ ?_⟩
      dsimp [t_hit, u_int, x]
      rw [Fin.sum_univ_three]
      fin_cases s
      · simp only [Fin.zero_eta, tileMatrix3D, ↓reduceDIte, Matrix.cons_val_zero,
          zonotopeParity_tileMatrix3D_zero, Int.cast_zero, zero_mul, add_zero]
        push_cast; field_simp [ne_of_gt hNR]; ring
      · change (tileMatrix3D N Q ![1, 0] ![0, 1] 1 0 : ℝ) * (((N - 2 * j : ℤ) : ℝ) / (N : ℝ)) +
          (tileMatrix3D N Q ![1, 0] ![0, 1] 1 1 : ℝ) *
            (2 * (((j * Q 0 : ℤ) : ℝ) / (N : ℝ)) - 2 * (fl 0 : ℝ) - 1) +
          (tileMatrix3D N Q ![1, 0] ![0, 1] 1 2 : ℝ) *
            (2 * (((j * Q 1 : ℤ) : ℝ) / (N : ℝ)) - 2 * (fl 1 : ℝ) - 1) =
          ((zonotopeParity (tileMatrix3D N Q ![1, 0] ![0, 1]) (0 : Fin 2).succ +
            2 * (-(fl 0) - 1) : ℤ) : ℝ)
        rw [hpar_succ 0]
        dsimp [tileMatrix3D]
        push_cast; field_simp [ne_of_gt hNR]; ring
      · change (tileMatrix3D N Q ![1, 0] ![0, 1] 2 0 : ℝ) * (((N - 2 * j : ℤ) : ℝ) / (N : ℝ)) +
          (tileMatrix3D N Q ![1, 0] ![0, 1] 2 1 : ℝ) *
            (2 * (((j * Q 0 : ℤ) : ℝ) / (N : ℝ)) - 2 * (fl 0 : ℝ) - 1) +
          (tileMatrix3D N Q ![1, 0] ![0, 1] 2 2 : ℝ) *
            (2 * (((j * Q 1 : ℤ) : ℝ) / (N : ℝ)) - 2 * (fl 1 : ℝ) - 1) =
          ((zonotopeParity (tileMatrix3D N Q ![1, 0] ![0, 1]) (1 : Fin 2).succ +
            2 * (-(fl 1) - 1) : ℤ) : ℝ)
        rw [hpar_succ 1]
        dsimp [tileMatrix3D]
        push_cast; field_simp [ne_of_gt hNR]; ring
    have hhit : t_hit ∈ fullParityCoset (tileMatrix3D N Q ![1, 0] ![0, 1]) ∩
        openZonotope ((k : ℝ) / (N : ℝ)) (tileMatrix3D N Q ![1, 0] ![0, 1]) :=
      ⟨hmem_par, hmem_open⟩
    rw [hdisj] at hhit
    exact hhit
  exact ⟨fun r ↦ ⟨w_t r.succ, by linarith [ht_mod r]⟩, habs_c, hbot, hint⟩

/-- **Contact Vector Primitivity Theorem**:
for any valid standard `3`D cyclic contact tile `(N, k, Q)` (`1 ≤ k`, `1 ≤ kp`, `N = k + 2 * kp`)
with boundary parity contact point `t₁ = (k, m₁, m₂)`, `t₁` is primitive in `ℤ^3`:
`Int.gcd k (Int.gcd (t₁ 1) (t₁ 2)) = 1`. -/
theorem contact_vector_primitive_3d
    {N k kp : ℤ} (hk : 1 ≤ k) (hkp : 1 ≤ kp) (hN_eq : N = k + 2 * kp)
    {Q : Fin 2 → ℤ} {t₁ : Fin 3 → ℤ} (ht₁0 : t₁ 0 = k)
    (ht₁_par : (fun s ↦ (t₁ s : ℝ)) ∈ fullParityCoset (tileMatrix3D N Q ![1, 0] ![0, 1]))
    (ht₁_cl : (fun s ↦ (t₁ s : ℝ)) ∈
      closedZonotope ((k : ℝ) / (N : ℝ)) (tileMatrix3D N Q ![1, 0] ![0, 1]))
    (hdisj : fullParityCoset (tileMatrix3D N Q ![1, 0] ![0, 1]) ∩
      openZonotope ((k : ℝ) / (N : ℝ)) (tileMatrix3D N Q ![1, 0] ![0, 1]) = ∅) :
    Int.gcd k (((Int.gcd (t₁ 1) (t₁ 2) : ℕ) : ℤ)) = 1 := by
  obtain ⟨hpar_t, habs_c, _, hint⟩ :=
    tileMatrix3D_std_contact_bounds hk hkp hN_eq ht₁0 ht₁_par ht₁_cl hdisj
  let g : ℕ := Int.gcd k (((Int.gcd (t₁ 1) (t₁ 2) : ℕ) : ℤ))
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left _ (Int.natAbs_pos.mpr (by omega : k ≠ 0))
  by_contra hne1
  have hg_ge2 : 2 ≤ g := by omega
  let d : ℤ := (g : ℤ)
  have hd_ge2 : 2 ≤ d := by dsimp [d]; exact_mod_cast hg_ge2
  have hd_k : d ∣ k := Int.gcd_dvd_left k _
  have hd_g12 : d ∣ ((Int.gcd (t₁ 1) (t₁ 2) : ℕ) : ℤ) := Int.gcd_dvd_right k _
  have hd_t : ∀ r : Fin 2, d ∣ t₁ r.succ := by
    intro r; fin_cases r
    · exact dvd_trans hd_g12 (Int.gcd_dvd_left (t₁ 1) (t₁ 2))
    · exact dvd_trans hd_g12 (Int.gcd_dvd_right (t₁ 1) (t₁ 2))
  rcases hd_k with ⟨i, hi_eq⟩
  have hi_pos : 1 ≤ i := by
    by_contra hle0
    have : d * i ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega)
    omega
  have hi_lt_k : i < k := by
    have : 2 * i ≤ d * i := mul_le_mul_of_nonneg_right hd_ge2 (by omega)
    omega
  let j : ℤ := kp + i
  have hj1 : kp < j := by omega
  have hj2 : j < N - kp := by omega
  have hN_pos : 0 < N := by omega
  have hNR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hNR_eq : (N : ℝ) = (k : ℝ) + 2 * (kp : ℝ) := by exact_mod_cast hN_eq
  have hgt_both : ∀ r : Fin 2,
      (kp : ℝ) / (N : ℝ) < distInt (((j * Q r : ℤ) : ℝ) / (N : ℝ)) := by
    intro r
    rcases hpar_t r with ⟨w_r, hw_r⟩
    rcases hd_t r with ⟨m'_r, hm'_r⟩
    let c_r : ℤ := k * Q r - N * t₁ r.succ
    have hc_abs : |(c_r : ℝ)| ≤ (k : ℝ) := by exact_mod_cast habs_c r
    have hdR_ge2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_ge2
    let u_r : ℝ := ((c_r : ℝ) * ((d : ℝ) - 2)) / ((d : ℝ) * (N : ℝ))
    have hu_lt : |u_r| < (k : ℝ) / (N : ℝ) := by
      dsimp [u_r]
      rw [abs_div, abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ (d : ℝ) - 2),
        abs_mul, abs_of_pos hdR, abs_of_pos hNR]
      have h1 : |(c_r : ℝ)| * ((d : ℝ) - 2) < (k : ℝ) * (d : ℝ) := by
        have hle : |(c_r : ℝ)| * ((d : ℝ) - 2) ≤ (k : ℝ) * ((d : ℝ) - 2) :=
          mul_le_mul_of_nonneg_right hc_abs (by linarith)
        have hlt : (k : ℝ) * ((d : ℝ) - 2) < (k : ℝ) * (d : ℝ) :=
          mul_lt_mul_of_pos_left (by linarith) (by exact_mod_cast (by omega : 0 < k))
        linarith
      rw [← div_div, div_lt_div_iff_of_pos_right hNR, div_lt_iff₀ hdR]
      exact h1
    have hu_le1 : |u_r| ≤ 1 := by
      refine le_trans (le_of_lt hu_lt) ?_
      rw [div_le_one hNR]
      exact_mod_cast (by omega : k ≤ N)
    have hfrac_id : ((j * Q r : ℤ) : ℝ) / (N : ℝ) =
        (1 - u_r) / 2 + ((m'_r - w_r - 1 : ℤ) : ℝ) := by
      have hcR : (c_r : ℝ) = (k : ℝ) * (Q r : ℝ) - (N : ℝ) * (t₁ r.succ : ℝ) := by
        dsimp [c_r]; push_cast; ring
      have hkR : (k : ℝ) = (d : ℝ) * (i : ℝ) := by exact_mod_cast hi_eq
      have htR : (t₁ r.succ : ℝ) = (d : ℝ) * (m'_r : ℝ) := by exact_mod_cast hm'_r
      have hwR : (t₁ r.succ : ℝ) = (Q r : ℝ) + 1 + 2 * (w_r : ℝ) := by
        have : t₁ r.succ = Q r + 1 + 2 * w_r := by linarith
        exact_mod_cast this
      have hjR : (j : ℝ) = (kp : ℝ) + (i : ℝ) := by dsimp [j]; push_cast; ring
      have h2kp : (kp : ℝ) = ((N : ℝ) - (d : ℝ) * (i : ℝ)) / 2 := by
        linarith [hNR_eq, hkR]
      have hw_eq : (w_r : ℝ) = ((d : ℝ) * (m'_r : ℝ) - (Q r : ℝ) - 1) / 2 := by
        linarith [htR, hwR]
      dsimp [u_r]
      push_cast
      rw [hjR, hcR, hkR, htR, h2kp, hw_eq]
      field_simp [ne_of_gt hdR, ne_of_gt hNR]
      ring
    rw [hfrac_id, distInt_add_int, distInt_half_sub_half_mul hu_le1]
    have hk_eq : (1 - (k : ℝ) / (N : ℝ)) / 2 = (kp : ℝ) / (N : ℝ) := by
      field_simp [ne_of_gt hNR]; linarith
    linarith
  rcases hint j hj1 hj2 with h0 | h1
  · linarith [hgt_both 0]
  · linarith [hgt_both 1]
private def liftRow23 (L : (Fin 2 → ℤ) → (Fin 2 → ℤ)) (v : Fin 3 → ℤ) : Fin 3 → ℤ
  | ⟨0, _⟩ => v 0
  | ⟨1, _⟩ => L (fun r ↦ v r.succ) 0
  | ⟨2, _⟩ => L (fun r ↦ v r.succ) 1

private def liftRow23R (m00 m01 m10 m11 : ℤ) (v : Fin 3 → ℝ) : Fin 3 → ℝ
  | ⟨0, _⟩ => v 0
  | ⟨1, _⟩ => (m00 : ℝ) * v 1 + (m01 : ℝ) * v 2
  | ⟨2, _⟩ => (m10 : ℝ) * v 1 + (m11 : ℝ) * v 2

private def mapMat23 {m : ℕ} (L : (Fin 2 → ℤ) → (Fin 2 → ℤ)) (C : Fin 3 → Fin m → ℤ) :
    Fin 3 → Fin m → ℤ :=
  fun s j ↦ liftRow23 L (fun s' ↦ C s' j) s

/-- Matrix-level `2`D Tangential Hermite Normal Form Theorem:
upgrades `exists_primitive_two_tangential_tile_3d` by applying an explicit unimodular row change on
rows `1, 2` (fixing row `0`) so that the two active tangential vectors become `![1, 0]` and
`![h, ds]` with `1 ≤ ds`, `0 ≤ h < ds`, and `Int.gcd h ds = 1` (hence `![0, 1]` whenever `ds = 1`),
while preserving surjectivity of `intMatVec`, row `0`, and disjointness of `fullParityCoset` from
`openZonotope`. -/
theorem exists_primitive_hnf_two_tangential_tile_3d {n : ℕ} {ρ : ℝ} (hρ_pos : 0 < ρ)
    {C₁ : Fin 3 → Fin n → ℤ} {t₁ : Fin 3 → ℤ} {a b : Fin n}
    (hsurj₁ : Function.Surjective (intMatVec C₁))
    (hdisj₁ : fullParityCoset C₁ ∩ openZonotope ρ C₁ = ∅)
    (hC₁_nonneg : ∀ j : Fin n, 0 ≤ C₁ 0 j)
    (htwo_pos : ∃ j₁ j₂ : Fin n, j₁ ≠ j₂ ∧ 1 ≤ C₁ 0 j₁ ∧ 1 ≤ C₁ 0 j₂)
    (ht₁_par : (fun s ↦ (t₁ s : ℝ)) ∈ fullParityCoset C₁)
    (ht₁_cl : (fun s ↦ (t₁ s : ℝ)) ∈ closedZonotope ρ C₁)
    (hρ_eq : ρ = (t₁ 0 : ℝ) / ((∑ j : Fin n, C₁ 0 j : ℤ) : ℝ))
    (ha0 : C₁ 0 a = 0) (hb0 : C₁ 0 b = 0)
    (hdet_ab : det2Int (fun r ↦ C₁ r.succ a) (fun r ↦ C₁ r.succ b) ≠ 0) :
    ∃ (C₂ : Fin 3 → Fin n → ℤ) (t₂ : Fin 3 → ℤ) (j₀ : Fin n)
      (q_nt : Fin n → Fin 2 → ℤ) (h ds : ℤ),
      let I_pos := Finset.univ.filter (fun j : Fin n ↦ 1 ≤ C₂ 0 j)
      let N := ∑ j ∈ I_pos, C₂ 0 j
      let Q : Fin 2 → ℤ := fun r ↦ ∑ j ∈ I_pos, q_nt j r
      (∀ j : Fin n, C₂ 0 j = C₁ 0 j) ∧
      t₂ 0 = t₁ 0 ∧
      Function.Surjective (intMatVec C₂) ∧
      fullParityCoset C₂ ∩ openZonotope ρ C₂ = ∅ ∧
      (fun s ↦ (t₂ s : ℝ)) ∈ fullParityCoset C₂ ∧
      j₀ ∈ I_pos ∧ 2 ≤ I_pos.card ∧
      1 ≤ ds ∧ 0 ≤ h ∧ h < ds ∧ Int.gcd h ds = 1 ∧
      N = ∑ j : Fin n, C₂ 0 j ∧
      fullParityCoset (tileMatrix3D N Q ![1, 0] ![h, ds]) = fullParityCoset C₂ ∧
      (fun s ↦ (t₂ s : ℝ)) ∈ closedZonotope ρ (tileMatrix3D N Q ![1, 0] ![h, ds]) ∧
      (∀ (u_pos : Fin n → ℝ) (u_a u_b : ℝ),
        (∀ j ∈ I_pos, |u_pos j| < ρ) → |u_a| < ρ → |u_b| < ρ →
        ![∑ j ∈ I_pos, (C₂ 0 j : ℝ) * u_pos j,
          (∑ j ∈ I_pos, (q_nt j 0 : ℝ) * u_pos j) + u_a + (h : ℝ) * u_b,
          (∑ j ∈ I_pos, (q_nt j 1 : ℝ) * u_pos j) + (ds : ℝ) * u_b] ∈
            openZonotope ρ C₂) ∧
      (∀ (A : ℤ) (q : Fin 2 → ℤ) (μ : Fin n → ℝ),
        (∀ j ∈ I_pos, 0 ≤ μ j ∧ μ j ≤ 1) →
        (A : ℝ) = (∑ j ∈ I_pos, μ j * (C₂ 0 j : ℝ)) →
        (∀ r : Fin 2, (q r : ℝ) = ∑ j ∈ I_pos, μ j * (q_nt j r : ℝ)) →
        openZonotope ρ (fourColCompression A N q Q ![1, 0] ![h, ds]) ⊆ openZonotope ρ C₂) := by
  obtain ⟨j₀, q_nt1, v'_a, v'_b, hj₀_mem, hcard_pos, hva_cop, hvb_cop, hdet',
    hN_eq, hpar1, hcl1, hmulti1, hopen1⟩ :=
    exists_primitive_two_tangential_tile_3d hρ_pos hC₁_nonneg htwo_pos ht₁_cl hρ_eq ha0 hb0 hdet_ab
  obtain ⟨h, L₂, L₂_inv, hds1, hh0, hh_lt, hh_cop, hleft2, hright2, hadd2, hsmul2, hLa, hLb⟩ :=
    hnf2_primitive_pair hva_cop hvb_cop hdet'
  have hleft3 : ∀ v : Fin 3 → ℤ, liftRow23 L₂_inv (liftRow23 L₂ v) = v := by
    intro v
    have hw : (fun r : Fin 2 ↦ liftRow23 L₂ v r.succ) = L₂ (fun r ↦ v r.succ) := by
      ext r; fin_cases r <;> rfl
    ext s; fin_cases s
    · rfl
    · change L₂_inv (fun r ↦ liftRow23 L₂ v r.succ) 0 = v 1; rw [hw, hleft2]; rfl
    · change L₂_inv (fun r ↦ liftRow23 L₂ v r.succ) 1 = v 2; rw [hw, hleft2]; rfl
  have hright3 : ∀ v : Fin 3 → ℤ, liftRow23 L₂ (liftRow23 L₂_inv v) = v := by
    intro v
    have hw : (fun r : Fin 2 ↦ liftRow23 L₂_inv v r.succ) = L₂_inv (fun r ↦ v r.succ) := by
      ext r; fin_cases r <;> rfl
    ext s; fin_cases s
    · rfl
    · change L₂ (fun r ↦ liftRow23 L₂_inv v r.succ) 0 = v 1; rw [hw, hright2]; rfl
    · change L₂ (fun r ↦ liftRow23 L₂_inv v r.succ) 1 = v 2; rw [hw, hright2]; rfl
  have hadd3 : ∀ x y : Fin 3 → ℤ,
      liftRow23 L₂ (fun s ↦ x s + y s) = fun s ↦ liftRow23 L₂ x s + liftRow23 L₂ y s := by
    intro x y; ext s; fin_cases s
    · rfl
    · dsimp [liftRow23]; rw [hadd2]
    · dsimp [liftRow23]; rw [hadd2]
  have hsmul3 : ∀ (c : ℤ) (x : Fin 3 → ℤ),
      liftRow23 L₂ (fun s ↦ c * x s) = fun s ↦ c * liftRow23 L₂ x s := by
    intro c x; ext s; fin_cases s
    · rfl
    · dsimp [liftRow23]; rw [hsmul2]
    · dsimp [liftRow23]; rw [hsmul2]
  have hzero3 : liftRow23 L₂ (fun _ ↦ 0) = fun _ ↦ 0 := by
    have hz := hsmul3 0 (fun _ ↦ 0)
    ext s
    have hs := congrArg (fun f ↦ f s) hz
    dsimp at hs ⊢
    linarith
  have hsum3 : ∀ {m : ℕ} (S : Finset (Fin m)) (f : Fin m → Fin 3 → ℤ),
      liftRow23 L₂ (fun s ↦ ∑ i ∈ S, f i s) = fun s ↦ ∑ i ∈ S, liftRow23 L₂ (f i) s := by
    intro m S f
    induction S using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact hzero3
    | @insert i S hi ih =>
      have hfn : (fun s ↦ ∑ k ∈ insert i S, f k s) =
          fun s ↦ f i s + ∑ k ∈ S, f k s := by
        ext s; exact Finset.sum_insert hi
      rw [hfn, hadd3, ih]
      ext s; dsimp; rw [Finset.sum_insert hi]
  have hL₂_mat : ∀ w : Fin 2 → ℤ,
      L₂ w = ![L₂ ![1, 0] 0 * w 0 + L₂ ![0, 1] 0 * w 1,
               L₂ ![1, 0] 1 * w 0 + L₂ ![0, 1] 1 * w 1] := by
    intro w
    have hw_decomp : w = fun r ↦ w 0 * (![1, 0] : Fin 2 → ℤ) r + w 1 * (![0, 1] : Fin 2 → ℤ) r := by
      ext r; fin_cases r <;> simp
    conv_lhs => rw [hw_decomp]
    rw [hadd2, hsmul2, hsmul2]
    ext r; fin_cases r <;> (dsimp; ring)
  have hL₂_inv_add : ∀ x y : Fin 2 → ℤ,
      L₂_inv (fun r ↦ x r + y r) = fun r ↦ L₂_inv x r + L₂_inv y r := by
    intro x y
    apply_fun L₂ using fun a b h ↦ by rw [← hleft2 a, ← hleft2 b, h]
    rw [hright2, hadd2, hright2, hright2]
  have hL₂_inv_smul : ∀ (c : ℤ) (x : Fin 2 → ℤ),
      L₂_inv (fun r ↦ c * x r) = fun r ↦ c * L₂_inv x r := by
    intro c x
    apply_fun L₂ using fun a b h ↦ by rw [← hleft2 a, ← hleft2 b, h]
    rw [hright2, hsmul2, hright2]
  have hL₂_inv_mat : ∀ z : Fin 2 → ℤ,
      L₂_inv z = ![L₂_inv ![1, 0] 0 * z 0 + L₂_inv ![0, 1] 0 * z 1,
                   L₂_inv ![1, 0] 1 * z 0 + L₂_inv ![0, 1] 1 * z 1] := by
    intro z
    have hz_decomp : z = fun r ↦ z 0 * (![1, 0] : Fin 2 → ℤ) r + z 1 * (![0, 1] : Fin 2 → ℤ) r := by
      ext r; fin_cases r <;> simp
    conv_lhs => rw [hz_decomp]
    rw [hL₂_inv_add, hL₂_inv_smul, hL₂_inv_smul]
    ext r; fin_cases r <;> (dsimp; ring)
  have hMN_00 : L₂ ![1, 0] 0 * L₂_inv ![1, 0] 0 + L₂ ![0, 1] 0 * L₂_inv ![1, 0] 1 = 1 := by
    have := congrArg (fun f ↦ f 0) (hright2 ![1, 0])
    rw [hL₂_inv_mat, hL₂_mat] at this; simpa using this
  have hMN_01 : L₂ ![1, 0] 0 * L₂_inv ![0, 1] 0 + L₂ ![0, 1] 0 * L₂_inv ![0, 1] 1 = 0 := by
    have := congrArg (fun f ↦ f 0) (hright2 ![0, 1])
    rw [hL₂_inv_mat, hL₂_mat] at this; simpa using this
  have hMN_10 : L₂ ![1, 0] 1 * L₂_inv ![1, 0] 0 + L₂ ![0, 1] 1 * L₂_inv ![1, 0] 1 = 0 := by
    have := congrArg (fun f ↦ f 1) (hright2 ![1, 0])
    rw [hL₂_inv_mat, hL₂_mat] at this; simpa using this
  have hMN_11 : L₂ ![1, 0] 1 * L₂_inv ![0, 1] 0 + L₂ ![0, 1] 1 * L₂_inv ![0, 1] 1 = 1 := by
    have := congrArg (fun f ↦ f 1) (hright2 ![0, 1])
    rw [hL₂_inv_mat, hL₂_mat] at this; simpa using this
  have hNM_00 : L₂_inv ![1, 0] 0 * L₂ ![1, 0] 0 + L₂_inv ![0, 1] 0 * L₂ ![1, 0] 1 = 1 := by
    have := congrArg (fun f ↦ f 0) (hleft2 ![1, 0])
    rw [hL₂_mat, hL₂_inv_mat] at this; simpa using this
  have hNM_01 : L₂_inv ![1, 0] 0 * L₂ ![0, 1] 0 + L₂_inv ![0, 1] 0 * L₂ ![0, 1] 1 = 0 := by
    have := congrArg (fun f ↦ f 0) (hleft2 ![0, 1])
    rw [hL₂_mat, hL₂_inv_mat] at this; simpa using this
  have hNM_10 : L₂_inv ![1, 0] 1 * L₂ ![1, 0] 0 + L₂_inv ![0, 1] 1 * L₂ ![1, 0] 1 = 0 := by
    have := congrArg (fun f ↦ f 1) (hleft2 ![1, 0])
    rw [hL₂_mat, hL₂_inv_mat] at this; simpa using this
  have hNM_11 : L₂_inv ![1, 0] 1 * L₂ ![0, 1] 0 + L₂_inv ![0, 1] 1 * L₂ ![0, 1] 1 = 1 := by
    have := congrArg (fun f ↦ f 1) (hleft2 ![0, 1])
    rw [hL₂_mat, hL₂_inv_mat] at this; simpa using this
  have hL₃R_left : ∀ v : Fin 3 → ℝ,
      liftRow23R (L₂_inv ![1, 0] 0) (L₂_inv ![0, 1] 0) (L₂_inv ![1, 0] 1) (L₂_inv ![0, 1] 1)
        (liftRow23R (L₂ ![1, 0] 0) (L₂ ![0, 1] 0) (L₂ ![1, 0] 1) (L₂ ![0, 1] 1) v) = v := by
    intro v; ext s; fin_cases s
    · rfl
    · dsimp [liftRow23R]
      have h1 : (L₂_inv ![1, 0] 0 : ℝ) * (L₂ ![1, 0] 0 : ℝ) +
          (L₂_inv ![0, 1] 0 : ℝ) * (L₂ ![1, 0] 1 : ℝ) = 1 := by exact_mod_cast hNM_00
      have h2 : (L₂_inv ![1, 0] 0 : ℝ) * (L₂ ![0, 1] 0 : ℝ) +
          (L₂_inv ![0, 1] 0 : ℝ) * (L₂ ![0, 1] 1 : ℝ) = 0 := by exact_mod_cast hNM_01
      linear_combination v 1 * h1 + v 2 * h2
    · dsimp [liftRow23R]
      have h1 : (L₂_inv ![1, 0] 1 : ℝ) * (L₂ ![1, 0] 0 : ℝ) +
          (L₂_inv ![0, 1] 1 : ℝ) * (L₂ ![1, 0] 1 : ℝ) = 0 := by exact_mod_cast hNM_10
      have h2 : (L₂_inv ![1, 0] 1 : ℝ) * (L₂ ![0, 1] 0 : ℝ) +
          (L₂_inv ![0, 1] 1 : ℝ) * (L₂ ![0, 1] 1 : ℝ) = 1 := by exact_mod_cast hNM_11
      linear_combination v 1 * h1 + v 2 * h2
  have hL₃R_right : ∀ v : Fin 3 → ℝ,
      liftRow23R (L₂ ![1, 0] 0) (L₂ ![0, 1] 0) (L₂ ![1, 0] 1) (L₂ ![0, 1] 1)
        (liftRow23R (L₂_inv ![1, 0] 0) (L₂_inv ![0, 1] 0) (L₂_inv ![1, 0] 1) (L₂_inv ![0, 1] 1) v) = v := by
    intro v; ext s; fin_cases s
    · rfl
    · dsimp [liftRow23R]
      have h1 : (L₂ ![1, 0] 0 : ℝ) * (L₂_inv ![1, 0] 0 : ℝ) +
          (L₂ ![0, 1] 0 : ℝ) * (L₂_inv ![1, 0] 1 : ℝ) = 1 := by exact_mod_cast hMN_00
      have h2 : (L₂ ![1, 0] 0 : ℝ) * (L₂_inv ![0, 1] 0 : ℝ) +
          (L₂ ![0, 1] 0 : ℝ) * (L₂_inv ![0, 1] 1 : ℝ) = 0 := by exact_mod_cast hMN_01
      linear_combination v 1 * h1 + v 2 * h2
    · dsimp [liftRow23R]
      have h1 : (L₂ ![1, 0] 1 : ℝ) * (L₂_inv ![1, 0] 0 : ℝ) +
          (L₂ ![0, 1] 1 : ℝ) * (L₂_inv ![1, 0] 1 : ℝ) = 0 := by exact_mod_cast hMN_10
      have h2 : (L₂ ![1, 0] 1 : ℝ) * (L₂_inv ![0, 1] 0 : ℝ) +
          (L₂ ![0, 1] 1 : ℝ) * (L₂_inv ![0, 1] 1 : ℝ) = 1 := by exact_mod_cast hMN_11
      linear_combination v 1 * h1 + v 2 * h2
  have hL₃_cast : ∀ v : Fin 3 → ℤ,
      (fun s ↦ (liftRow23 L₂ v s : ℝ)) =
        liftRow23R (L₂ ![1, 0] 0) (L₂ ![0, 1] 0) (L₂ ![1, 0] 1) (L₂ ![0, 1] 1)
          (fun s ↦ (v s : ℝ)) := by
    intro v; ext s; fin_cases s
    · rfl
    · dsimp [liftRow23, liftRow23R]; rw [hL₂_mat]; dsimp; push_cast; ring
    · dsimp [liftRow23, liftRow23R]; rw [hL₂_mat]; dsimp; push_cast; ring
  have hmap_lin : ∀ {m : ℕ} (C : Fin 3 → Fin m → ℤ) (u : Fin m → ℝ),
      (fun s ↦ ∑ j : Fin m, (mapMat23 L₂ C s j : ℝ) * u j) =
        liftRow23R (L₂ ![1, 0] 0) (L₂ ![0, 1] 0) (L₂ ![1, 0] 1) (L₂ ![0, 1] 1)
          (fun s ↦ ∑ j : Fin m, (C s j : ℝ) * u j) := by
    intro m C u
    ext s
    have hcol : ∀ j : Fin m,
        (fun s' ↦ (mapMat23 L₂ C s' j : ℝ)) =
          liftRow23R (L₂ ![1, 0] 0) (L₂ ![0, 1] 0) (L₂ ![1, 0] 1) (L₂ ![0, 1] 1)
            (fun s' ↦ (C s' j : ℝ)) :=
      fun j ↦ hL₃_cast (fun s' ↦ C s' j)
    fin_cases s
    · rfl
    · change (∑ j : Fin m, (mapMat23 L₂ C 1 j : ℝ) * u j) =
        (L₂ ![1, 0] 0 : ℝ) * (∑ j : Fin m, (C 1 j : ℝ) * u j) +
          (L₂ ![0, 1] 0 : ℝ) * (∑ j : Fin m, (C 2 j : ℝ) * u j)
      have hj : ∀ j : Fin m,
          (mapMat23 L₂ C 1 j : ℝ) =
            (L₂ ![1, 0] 0 : ℝ) * (C 1 j : ℝ) + (L₂ ![0, 1] 0 : ℝ) * (C 2 j : ℝ) :=
        fun j ↦ congrArg (fun f ↦ f 1) (hcol j)
      simp_rw [hj, add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
    · change (∑ j : Fin m, (mapMat23 L₂ C 2 j : ℝ) * u j) =
        (L₂ ![1, 0] 1 : ℝ) * (∑ j : Fin m, (C 1 j : ℝ) * u j) +
          (L₂ ![0, 1] 1 : ℝ) * (∑ j : Fin m, (C 2 j : ℝ) * u j)
      have hj : ∀ j : Fin m,
          (mapMat23 L₂ C 2 j : ℝ) =
            (L₂ ![1, 0] 1 : ℝ) * (C 1 j : ℝ) + (L₂ ![0, 1] 1 : ℝ) * (C 2 j : ℝ) :=
        fun j ↦ congrArg (fun f ↦ f 2) (hcol j)
      simp_rw [hj, add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hmap_par : ∀ {m : ℕ} (C : Fin 3 → Fin m → ℤ),
      zonotopeParity (mapMat23 L₂ C) = liftRow23 L₂ (zonotopeParity C) := by
    intro m C
    change (fun s ↦ ∑ j : Fin m, liftRow23 L₂ (fun s' ↦ C s' j) s) =
      liftRow23 L₂ (fun s ↦ ∑ j : Fin m, C s j)
    exact (hsum3 Finset.univ (fun j s ↦ C s j)).symm
  have hmap_parCoset : ∀ {m : ℕ} (C : Fin 3 → Fin m → ℤ) (t : Fin 3 → ℝ),
      liftRow23R (L₂ ![1, 0] 0) (L₂ ![0, 1] 0) (L₂ ![1, 0] 1) (L₂ ![0, 1] 1) t ∈
        fullParityCoset (mapMat23 L₂ C) ↔ t ∈ fullParityCoset C := by
    intro m C t
    constructor
    · rintro ⟨w, hw⟩
      refine ⟨liftRow23 L₂_inv w, fun s ↦ ?_⟩
      have hvec :
          liftRow23R (L₂ ![1, 0] 0) (L₂ ![0, 1] 0) (L₂ ![1, 0] 1) (L₂ ![0, 1] 1) t =
            liftRow23R (L₂ ![1, 0] 0) (L₂ ![0, 1] 0) (L₂ ![1, 0] 1) (L₂ ![0, 1] 1)
              (fun s' ↦ ((zonotopeParity C s' + 2 * liftRow23 L₂_inv w s' : ℤ) : ℝ)) := by
        ext s'
        rw [hw s', hmap_par C]
        have hcast := congrArg (fun f ↦ f s')
          (hL₃_cast (fun k ↦ zonotopeParity C k + 2 * liftRow23 L₂_inv w k))
        dsimp at hcast
        rw [← hcast]
        have h2 : liftRow23 L₂ (fun k ↦ zonotopeParity C k + 2 * liftRow23 L₂_inv w k) s' =
            liftRow23 L₂ (zonotopeParity C) s' + 2 * w s' := by
          rw [hadd3, hsmul3, hright3]
        exact_mod_cast h2.symm
      have hinv := congrArg
        (liftRow23R (L₂_inv ![1, 0] 0) (L₂_inv ![0, 1] 0) (L₂_inv ![1, 0] 1) (L₂_inv ![0, 1] 1))
        hvec
      rw [hL₃R_left, hL₃R_left] at hinv
      exact congrArg (fun f ↦ f s) hinv
    · rintro ⟨w, hw⟩
      refine ⟨liftRow23 L₂ w, fun s ↦ ?_⟩
      have ht_eq : t = fun s' ↦ ((zonotopeParity C s' + 2 * w s' : ℤ) : ℝ) := funext hw
      rw [ht_eq]
      have hcast := congrArg (fun f ↦ f s)
        (hL₃_cast (fun s' ↦ zonotopeParity C s' + 2 * w s'))
      dsimp at hcast
      rw [← hcast, hadd3, hsmul3, hmap_par]
  have hmap_closed : ∀ {m : ℕ} (C : Fin 3 → Fin m → ℤ) (t : Fin 3 → ℝ),
      liftRow23R (L₂ ![1, 0] 0) (L₂ ![0, 1] 0) (L₂ ![1, 0] 1) (L₂ ![0, 1] 1) t ∈
        closedZonotope ρ (mapMat23 L₂ C) ↔ t ∈ closedZonotope ρ C := by
    intro m C t
    constructor
    · rintro ⟨u, hu, htu⟩
      refine ⟨u, hu, fun s ↦ ?_⟩
      have hvec :
          liftRow23R (L₂ ![1, 0] 0) (L₂ ![0, 1] 0) (L₂ ![1, 0] 1) (L₂ ![0, 1] 1) t =
            liftRow23R (L₂ ![1, 0] 0) (L₂ ![0, 1] 0) (L₂ ![1, 0] 1) (L₂ ![0, 1] 1)
              (fun s' ↦ ∑ j : Fin m, (C s' j : ℝ) * u j) := by
        rw [← hmap_lin]; exact funext htu
      have hinv := congrArg
        (liftRow23R (L₂_inv ![1, 0] 0) (L₂_inv ![0, 1] 0) (L₂_inv ![1, 0] 1) (L₂_inv ![0, 1] 1))
        hvec
      rw [hL₃R_left, hL₃R_left] at hinv
      exact congrArg (fun f ↦ f s) hinv
    · rintro ⟨u, hu, htu⟩
      refine ⟨u, hu, fun s ↦ ?_⟩
      have ht_eq : t = fun s' ↦ ∑ j : Fin m, (C s' j : ℝ) * u j := funext htu
      rw [ht_eq]
      exact congrArg (fun f ↦ f s) (hmap_lin C u).symm
  have hmap_open : ∀ {m : ℕ} (C : Fin 3 → Fin m → ℤ) (t : Fin 3 → ℝ),
      liftRow23R (L₂ ![1, 0] 0) (L₂ ![0, 1] 0) (L₂ ![1, 0] 1) (L₂ ![0, 1] 1) t ∈
        openZonotope ρ (mapMat23 L₂ C) ↔ t ∈ openZonotope ρ C := by
    intro m C t
    constructor
    · rintro ⟨u, hu, htu⟩
      refine ⟨u, hu, fun s ↦ ?_⟩
      have hvec :
          liftRow23R (L₂ ![1, 0] 0) (L₂ ![0, 1] 0) (L₂ ![1, 0] 1) (L₂ ![0, 1] 1) t =
            liftRow23R (L₂ ![1, 0] 0) (L₂ ![0, 1] 0) (L₂ ![1, 0] 1) (L₂ ![0, 1] 1)
              (fun s' ↦ ∑ j : Fin m, (C s' j : ℝ) * u j) := by
        rw [← hmap_lin]; exact funext htu
      have hinv := congrArg
        (liftRow23R (L₂_inv ![1, 0] 0) (L₂_inv ![0, 1] 0) (L₂_inv ![1, 0] 1) (L₂_inv ![0, 1] 1))
        hvec
      rw [hL₃R_left, hL₃R_left] at hinv
      exact congrArg (fun f ↦ f s) hinv
    · rintro ⟨u, hu, htu⟩
      refine ⟨u, hu, fun s ↦ ?_⟩
      have ht_eq : t = fun s' ↦ ∑ j : Fin m, (C s' j : ℝ) * u j := funext htu
      rw [ht_eq]
      exact congrArg (fun f ↦ f s) (hmap_lin C u).symm
  have hzero2 : L₂ (fun _ ↦ 0) = fun _ ↦ 0 := by
    have hz := hsmul2 0 (fun _ ↦ 0)
    ext r
    have hr := congrArg (fun f ↦ f r) hz
    dsimp at hr ⊢
    linarith
  have hsum2 : ∀ (S : Finset (Fin n)) (f : Fin n → Fin 2 → ℤ),
      L₂ (fun r ↦ ∑ j ∈ S, f j r) = fun r ↦ ∑ j ∈ S, L₂ (f j) r := by
    intro S f
    induction S using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact hzero2
    | @insert j S hj ih =>
      have hfn : (fun r ↦ ∑ i ∈ insert j S, f i r) = fun r ↦ f j r + ∑ i ∈ S, f i r := by
        ext r; exact Finset.sum_insert hj
      rw [hfn, hadd2, ih]
      ext r; dsimp; rw [Finset.sum_insert hj]
  have hQ₂_eq :
      (fun r ↦ ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ 1 ≤ C₁ 0 j), L₂ (q_nt1 j) r) =
        L₂ (fun r ↦ ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ 1 ≤ C₁ 0 j), q_nt1 j r) :=
    (hsum2 _ q_nt1).symm
  have htile_map : ∀ (N₀ : ℤ) (Q₀ : Fin 2 → ℤ),
      tileMatrix3D N₀ (L₂ Q₀) ![1, 0] ![h, |det2Int v'_a v'_b|] =
        mapMat23 L₂ (tileMatrix3D N₀ Q₀ v'_a v'_b) := by
    intro N₀ Q₀
    ext s i
    rw [← hLa, ← hLb]
    fin_cases i <;> fin_cases s <;> rfl
  refine ⟨mapMat23 L₂ C₁, liftRow23 L₂ t₁, j₀, fun j ↦ L₂ (q_nt1 j), h, |det2Int v'_a v'_b|,
    fun _ ↦ rfl, rfl, ?_, ?_, ?_, hj₀_mem, hcard_pos,
    hds1, hh0, hh_lt, hh_cop, hN_eq, ?_, ?_, ?_, ?_⟩
  · intro y
    rcases hsurj₁ (liftRow23 L₂_inv y) with ⟨z, hz⟩
    refine ⟨z, ?_⟩
    have hmv : intMatVec (mapMat23 L₂ C₁) z = liftRow23 L₂ (intMatVec C₁ z) := by
      have h1 : ∀ j : Fin n, (fun s ↦ liftRow23 L₂ (fun s' ↦ C₁ s' j) s * z j) =
          liftRow23 L₂ (fun s' ↦ C₁ s' j * z j) := by
        intro j
        have hsm := hsmul3 (z j) (fun s' ↦ C₁ s' j)
        ext s
        have hs := congrArg (fun f ↦ f s) hsm
        dsimp at hs ⊢
        have hcomm : (fun s' ↦ z j * C₁ s' j) = fun s' ↦ C₁ s' j * z j := by
          ext s'; ring
        rw [hcomm] at hs
        linarith
      change (fun s ↦ ∑ j : Fin n, liftRow23 L₂ (fun s' ↦ C₁ s' j) s * z j) =
        liftRow23 L₂ (fun s ↦ ∑ j : Fin n, C₁ s j * z j)
      have h2 : (fun s ↦ ∑ j : Fin n, liftRow23 L₂ (fun s' ↦ C₁ s' j) s * z j) =
          fun s ↦ ∑ j : Fin n, liftRow23 L₂ (fun s' ↦ C₁ s' j * z j) s := by
        ext s; refine Finset.sum_congr rfl fun j _ ↦ congrArg (fun f ↦ f s) (h1 j)
      rw [h2, ← hsum3]
    rw [hmv, hz, hright3]
  · ext t
    simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
    intro hpar hopen
    have ht_eq : t =
        liftRow23R (L₂ ![1, 0] 0) (L₂ ![0, 1] 0) (L₂ ![1, 0] 1) (L₂ ![0, 1] 1)
          (liftRow23R (L₂_inv ![1, 0] 0) (L₂_inv ![0, 1] 0) (L₂_inv ![1, 0] 1) (L₂_inv ![0, 1] 1) t) :=
      (hL₃R_right t).symm
    rw [ht_eq] at hpar hopen
    have hp1 := (hmap_parCoset C₁ _).mp hpar
    have ho1 := (hmap_open C₁ _).mp hopen
    have hmem : _ ∈ fullParityCoset C₁ ∩ openZonotope ρ C₁ := ⟨hp1, ho1⟩
    rw [hdisj₁] at hmem
    exact hmem
  · rw [hL₃_cast, hmap_parCoset]
    exact ht₁_par
  · change fullParityCoset
      (tileMatrix3D
        (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ 1 ≤ C₁ 0 j), C₁ 0 j)
        (fun r ↦ ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ 1 ≤ C₁ 0 j), L₂ (q_nt1 j) r)
        ![1, 0] ![h, |det2Int v'_a v'_b|]) = fullParityCoset (mapMat23 L₂ C₁)
    rw [hQ₂_eq, htile_map]
    ext t
    have ht_eq : t =
        liftRow23R (L₂ ![1, 0] 0) (L₂ ![0, 1] 0) (L₂ ![1, 0] 1) (L₂ ![0, 1] 1)
          (liftRow23R (L₂_inv ![1, 0] 0) (L₂_inv ![0, 1] 0) (L₂_inv ![1, 0] 1) (L₂_inv ![0, 1] 1) t) :=
      (hL₃R_right t).symm
    conv_lhs => rw [ht_eq]
    conv_rhs => rw [ht_eq]
    rw [hmap_parCoset, hmap_parCoset, hpar1]
  · change (fun s ↦ (liftRow23 L₂ t₁ s : ℝ)) ∈
      closedZonotope ρ
        (tileMatrix3D
          (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ 1 ≤ C₁ 0 j), C₁ 0 j)
          (fun r ↦ ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ 1 ≤ C₁ 0 j), L₂ (q_nt1 j) r)
          ![1, 0] ![h, |det2Int v'_a v'_b|])
    rw [hQ₂_eq, htile_map, hL₃_cast, hmap_closed]
    exact hcl1
  · intro u_pos u_a u_b hu_pos hu_a hu_b
    let I_pos1 : Finset (Fin n) := Finset.univ.filter (fun j : Fin n ↦ 1 ≤ C₁ 0 j)
    have h1_mem := hmulti1 u_pos u_a u_b hu_pos hu_a hu_b
    have hmapped := (hmap_open C₁
      ![∑ j ∈ I_pos1, (C₁ 0 j : ℝ) * u_pos j,
        (∑ j ∈ I_pos1, (q_nt1 j 0 : ℝ) * u_pos j) + (v'_a 0 : ℝ) * u_a + (v'_b 0 : ℝ) * u_b,
        (∑ j ∈ I_pos1, (q_nt1 j 1 : ℝ) * u_pos j) + (v'_a 1 : ℝ) * u_a + (v'_b 1 : ℝ) * u_b]).mpr
      h1_mem
    have hnt_exp : ∀ j : Fin n,
        (L₂ (q_nt1 j) 0 : ℝ) =
          (L₂ ![1, 0] 0 : ℝ) * (q_nt1 j 0 : ℝ) + (L₂ ![0, 1] 0 : ℝ) * (q_nt1 j 1 : ℝ) ∧
        (L₂ (q_nt1 j) 1 : ℝ) =
          (L₂ ![1, 0] 1 : ℝ) * (q_nt1 j 0 : ℝ) + (L₂ ![0, 1] 1 : ℝ) * (q_nt1 j 1 : ℝ) := by
      intro j
      rw [hL₂_mat (q_nt1 j)]
      constructor <;> (dsimp; push_cast; ring)
    have hva_L0 : (L₂ ![1, 0] 0 : ℝ) * (v'_a 0 : ℝ) + (L₂ ![0, 1] 0 : ℝ) * (v'_a 1 : ℝ) = 1 := by
      have := congrArg (fun f ↦ (f 0 : ℝ)) hLa
      rw [hL₂_mat v'_a] at this; simpa using this
    have hva_L1 : (L₂ ![1, 0] 1 : ℝ) * (v'_a 0 : ℝ) + (L₂ ![0, 1] 1 : ℝ) * (v'_a 1 : ℝ) = 0 := by
      have := congrArg (fun f ↦ (f 1 : ℝ)) hLa
      rw [hL₂_mat v'_a] at this; simpa using this
    have hvb_L0 : (L₂ ![1, 0] 0 : ℝ) * (v'_b 0 : ℝ) + (L₂ ![0, 1] 0 : ℝ) * (v'_b 1 : ℝ) = (h : ℝ) := by
      have := congrArg (fun f ↦ (f 0 : ℝ)) hLb
      rw [hL₂_mat v'_b] at this; simpa using this
    have hvb_L1 : (L₂ ![1, 0] 1 : ℝ) * (v'_b 0 : ℝ) + (L₂ ![0, 1] 1 : ℝ) * (v'_b 1 : ℝ) =
        ((|det2Int v'_a v'_b| : ℤ) : ℝ) := by
      have := congrArg (fun f ↦ (f 1 : ℝ)) hLb
      rw [hL₂_mat v'_b] at this; exact_mod_cast (show L₂ ![1, 0] 1 * v'_b 0 + L₂ ![0, 1] 1 * v'_b 1 = |det2Int v'_a v'_b| by
        have h1 := congrArg (fun f ↦ f 1) hLb; rw [hL₂_mat v'_b] at h1; simpa using h1)
    have hvec_eq :
        ![∑ j ∈ I_pos1, (mapMat23 L₂ C₁ 0 j : ℝ) * u_pos j,
          (∑ j ∈ I_pos1, (L₂ (q_nt1 j) 0 : ℝ) * u_pos j) + u_a + (h : ℝ) * u_b,
          (∑ j ∈ I_pos1, (L₂ (q_nt1 j) 1 : ℝ) * u_pos j) + ((|det2Int v'_a v'_b| : ℤ) : ℝ) * u_b] =
        liftRow23R (L₂ ![1, 0] 0) (L₂ ![0, 1] 0) (L₂ ![1, 0] 1) (L₂ ![0, 1] 1)
          ![∑ j ∈ I_pos1, (C₁ 0 j : ℝ) * u_pos j,
            (∑ j ∈ I_pos1, (q_nt1 j 0 : ℝ) * u_pos j) + (v'_a 0 : ℝ) * u_a + (v'_b 0 : ℝ) * u_b,
            (∑ j ∈ I_pos1, (q_nt1 j 1 : ℝ) * u_pos j) + (v'_a 1 : ℝ) * u_a + (v'_b 1 : ℝ) * u_b] := by
      ext s
      fin_cases s
      · rfl
      · dsimp [liftRow23R]
        simp_rw [fun j ↦ (hnt_exp j).1, add_mul, Finset.sum_add_distrib]
        have hs0 : (∑ j ∈ I_pos1, (L₂ ![1, 0] 0 : ℝ) * (q_nt1 j 0 : ℝ) * u_pos j) =
            (L₂ ![1, 0] 0 : ℝ) * ∑ j ∈ I_pos1, (q_nt1 j 0 : ℝ) * u_pos j := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
        have hs1 : (∑ j ∈ I_pos1, (L₂ ![0, 1] 0 : ℝ) * (q_nt1 j 1 : ℝ) * u_pos j) =
            (L₂ ![0, 1] 0 : ℝ) * ∑ j ∈ I_pos1, (q_nt1 j 1 : ℝ) * u_pos j := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
        rw [hs0, hs1]
        linear_combination u_a * hva_L0.symm + u_b * hvb_L0.symm
      · dsimp [liftRow23R]
        simp_rw [fun j ↦ (hnt_exp j).2, add_mul, Finset.sum_add_distrib]
        have hs0 : (∑ j ∈ I_pos1, (L₂ ![1, 0] 1 : ℝ) * (q_nt1 j 0 : ℝ) * u_pos j) =
            (L₂ ![1, 0] 1 : ℝ) * ∑ j ∈ I_pos1, (q_nt1 j 0 : ℝ) * u_pos j := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
        have hs1 : (∑ j ∈ I_pos1, (L₂ ![0, 1] 1 : ℝ) * (q_nt1 j 1 : ℝ) * u_pos j) =
            (L₂ ![0, 1] 1 : ℝ) * ∑ j ∈ I_pos1, (q_nt1 j 1 : ℝ) * u_pos j := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
        rw [hs0, hs1]
        linear_combination u_a * hva_L1.symm + u_b * hvb_L1.symm
    change ![∑ j ∈ I_pos1, (mapMat23 L₂ C₁ 0 j : ℝ) * u_pos j,
        (∑ j ∈ I_pos1, (L₂ (q_nt1 j) 0 : ℝ) * u_pos j) + u_a + (h : ℝ) * u_b,
        (∑ j ∈ I_pos1, (L₂ (q_nt1 j) 1 : ℝ) * u_pos j) + ((|det2Int v'_a v'_b| : ℤ) : ℝ) * u_b] ∈
      openZonotope ρ (mapMat23 L₂ C₁)
    rwa [hvec_eq]
  · intro A q₂ μ hμ hA hq₂ t ht
    let I_pos1 : Finset (Fin n) := Finset.univ.filter (fun j : Fin n ↦ 1 ≤ C₁ 0 j)
    let N : ℤ := ∑ j ∈ I_pos1, C₁ 0 j
    let Q₁ : Fin 2 → ℤ := fun r ↦ ∑ j ∈ I_pos1, q_nt1 j r
    let q₁ : Fin 2 → ℤ := L₂_inv q₂
    have hq₂_L : q₂ = L₂ q₁ := (hright2 q₂).symm
    have hfour_map :
        fourColCompression A N q₂ (L₂ Q₁) ![1, 0] ![h, |det2Int v'_a v'_b|] =
          mapMat23 L₂ (fourColCompression A N q₁ Q₁ v'_a v'_b) := by
      ext s i
      rw [hq₂_L, ← hLa, ← hLb]
      fin_cases i
      · fin_cases s <;> rfl
      · fin_cases s
        · rfl
        · change L₂ Q₁ 0 - L₂ q₁ 0 = L₂ (fun r ↦ Q₁ r - q₁ r) 0
          have hsub : (fun r ↦ Q₁ r - q₁ r) = fun r ↦ Q₁ r + (-1) * q₁ r := by ext r; ring
          rw [hsub, hadd2, hsmul2]; ring
        · change L₂ Q₁ 1 - L₂ q₁ 1 = L₂ (fun r ↦ Q₁ r - q₁ r) 1
          have hsub : (fun r ↦ Q₁ r - q₁ r) = fun r ↦ Q₁ r + (-1) * q₁ r := by ext r; ring
          rw [hsub, hadd2, hsmul2]; ring
      · fin_cases s <;> rfl
      · fin_cases s <;> rfl
    have hq₁_sum : ∀ r : Fin 2, (q₁ r : ℝ) = ∑ j ∈ I_pos1, μ j * (q_nt1 j r : ℝ) := by
      have hq₂_0 : (q₂ 0 : ℝ) = ∑ j ∈ I_pos1, μ j * (L₂ (q_nt1 j) 0 : ℝ) := hq₂ 0
      have hq₂_1 : (q₂ 1 : ℝ) = ∑ j ∈ I_pos1, μ j * (L₂ (q_nt1 j) 1 : ℝ) := hq₂ 1
      have hnt : ∀ j : Fin n,
          (L₂ (q_nt1 j) 0 : ℝ) =
            (L₂ ![1, 0] 0 : ℝ) * (q_nt1 j 0 : ℝ) + (L₂ ![0, 1] 0 : ℝ) * (q_nt1 j 1 : ℝ) ∧
          (L₂ (q_nt1 j) 1 : ℝ) =
            (L₂ ![1, 0] 1 : ℝ) * (q_nt1 j 0 : ℝ) + (L₂ ![0, 1] 1 : ℝ) * (q_nt1 j 1 : ℝ) := by
        intro j
        rw [hL₂_mat (q_nt1 j)]
        constructor <;> (dsimp; push_cast; ring)
      have hq₂_0_exp : (q₂ 0 : ℝ) =
          (L₂ ![1, 0] 0 : ℝ) * (∑ j ∈ I_pos1, μ j * (q_nt1 j 0 : ℝ)) +
            (L₂ ![0, 1] 0 : ℝ) * (∑ j ∈ I_pos1, μ j * (q_nt1 j 1 : ℝ)) := by
        rw [hq₂_0]
        simp_rw [fun j ↦ (hnt j).1, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
        congr 1 <;> (refine Finset.sum_congr rfl fun j _ ↦ by ring)
      have hq₂_1_exp : (q₂ 1 : ℝ) =
          (L₂ ![1, 0] 1 : ℝ) * (∑ j ∈ I_pos1, μ j * (q_nt1 j 0 : ℝ)) +
            (L₂ ![0, 1] 1 : ℝ) * (∑ j ∈ I_pos1, μ j * (q_nt1 j 1 : ℝ)) := by
        rw [hq₂_1]
        simp_rw [fun j ↦ (hnt j).2, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
        congr 1 <;> (refine Finset.sum_congr rfl fun j _ ↦ by ring)
      intro r
      dsimp [q₁]
      rw [hL₂_inv_mat q₂]
      fin_cases r
      · dsimp; push_cast
        rw [hq₂_0_exp, hq₂_1_exp]
        have h1 : (L₂_inv ![1, 0] 0 : ℝ) * (L₂ ![1, 0] 0 : ℝ) +
            (L₂_inv ![0, 1] 0 : ℝ) * (L₂ ![1, 0] 1 : ℝ) = 1 := by exact_mod_cast hNM_00
        have h2 : (L₂_inv ![1, 0] 0 : ℝ) * (L₂ ![0, 1] 0 : ℝ) +
            (L₂_inv ![0, 1] 0 : ℝ) * (L₂ ![0, 1] 1 : ℝ) = 0 := by exact_mod_cast hNM_01
        linear_combination (∑ j ∈ I_pos1, μ j * (q_nt1 j 0 : ℝ)) * h1 +
          (∑ j ∈ I_pos1, μ j * (q_nt1 j 1 : ℝ)) * h2
      · dsimp; push_cast
        rw [hq₂_0_exp, hq₂_1_exp]
        have h1 : (L₂_inv ![1, 0] 1 : ℝ) * (L₂ ![1, 0] 0 : ℝ) +
            (L₂_inv ![0, 1] 1 : ℝ) * (L₂ ![1, 0] 1 : ℝ) = 0 := by exact_mod_cast hNM_10
        have h2 : (L₂_inv ![1, 0] 1 : ℝ) * (L₂ ![0, 1] 0 : ℝ) +
            (L₂_inv ![0, 1] 1 : ℝ) * (L₂ ![0, 1] 1 : ℝ) = 1 := by exact_mod_cast hNM_11
        linear_combination (∑ j ∈ I_pos1, μ j * (q_nt1 j 0 : ℝ)) * h1 +
          (∑ j ∈ I_pos1, μ j * (q_nt1 j 1 : ℝ)) * h2
    have ht' : t ∈ openZonotope ρ
        (fourColCompression A N q₂ (L₂ Q₁) ![1, 0] ![h, |det2Int v'_a v'_b|]) := by
      change t ∈ openZonotope ρ
        (fourColCompression A N q₂
          (fun r ↦ ∑ j ∈ I_pos1, L₂ (q_nt1 j) r) ![1, 0] ![h, |det2Int v'_a v'_b|]) at ht
      rwa [hQ₂_eq] at ht
    rw [hfour_map] at ht'
    have ht_eq : t =
        liftRow23R (L₂ ![1, 0] 0) (L₂ ![0, 1] 0) (L₂ ![1, 0] 1) (L₂ ![0, 1] 1)
          (liftRow23R (L₂_inv ![1, 0] 0) (L₂_inv ![0, 1] 0) (L₂_inv ![1, 0] 1) (L₂_inv ![0, 1] 1) t) :=
      (hL₃R_right t).symm
    rw [ht_eq] at ht' ⊢
    rw [hmap_open] at ht' ⊢
    exact hopen1 A q₁ μ hμ hA hq₁_sum ht'

/-! ### Section 5: Pinch Slice Divisibility Obstruction Lemma -/

/-- **Pinch Slice Zero-Detuning Lemma**:
if `fourColCompression A N q Q ![1, 0] ![0, 1]` (`1 ≤ A ≤ N - 1`, `N = k + 2 * kp`, `1 ≤ k`,
`1 ≤ kp`) avoids `fullParityCoset` on `openZonotope (k / N)`, and at some interior slice
`kp < j < N - kp` we have `distInt (j * Q 0 / N) = kp / N` while `kp / N < distInt (j * Q 1 / N)`,
then `A * Q 0 - N * q 0 = 0`. -/
theorem fourColCompression_std_pinch_eq_zero
    {N k kp A : ℤ} (hk : 1 ≤ k) (_hkp : 1 ≤ kp) (hN_eq : N = k + 2 * kp)
    (hA1 : 1 ≤ A) (hA2 : A ≤ N - 1)
    {q Q : Fin 2 → ℤ}
    (hdisj : fullParityCoset (fourColCompression A N q Q ![1, 0] ![0, 1]) ∩
      openZonotope ((k : ℝ) / (N : ℝ)) (fourColCompression A N q Q ![1, 0] ![0, 1]) = ∅)
    {j : ℤ} (hj1 : kp < j) (hj2 : j < N - kp)
    (hpinch0 : distInt (((j * Q 0 : ℤ) : ℝ) / (N : ℝ)) = (kp : ℝ) / (N : ℝ))
    (hopen1 : (kp : ℝ) / (N : ℝ) < distInt (((j * Q 1 : ℤ) : ℝ) / (N : ℝ))) :
    A * Q 0 - N * q 0 = 0 := by
  by_contra hW0_ne
  have hN_pos : 0 < N := by omega
  have hNR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
  have hkR_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  let B : ℤ := N - A
  have hB_pos : 0 < B := by omega
  have hAR : (0 : ℝ) < (A : ℝ) := by exact_mod_cast (by omega : 0 < A)
  have hBR : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB_pos
  let W₀ : ℤ := A * Q 0 - N * q 0
  let W₁ : ℤ := A * Q 1 - N * q 1
  have hW0_abs_pos : (0 : ℝ) < |(W₀ : ℝ)| := abs_pos.mpr (by exact_mod_cast hW0_ne)
  let ρ : ℝ := (k : ℝ) / (N : ℝ)
  have hρ_pos : 0 < ρ := div_pos hkR_pos hNR
  have hNR_eq : (N : ℝ) = (k : ℝ) + 2 * (kp : ℝ) := by exact_mod_cast hN_eq
  have hρ_id : 1 - 2 * ((kp : ℝ) / (N : ℝ)) = ρ := by
    dsimp [ρ]; field_simp [ne_of_gt hNR]; linarith
  let x : Fin 2 → ℝ := fun r ↦ ((j * Q r : ℤ) : ℝ) / (N : ℝ)
  let fl : Fin 2 → ℤ := fun r ↦ ⌊x r⌋
  let u₀ : ℝ := ((N - 2 * j : ℤ) : ℝ) / (N : ℝ)
  let ub₀ : ℝ := 2 * x 0 - 2 * (fl 0 : ℝ) - 1
  let ub₁ : ℝ := 2 * x 1 - 2 * (fl 1 : ℝ) - 1
  have hu₀_lt : |u₀| < ρ := by
    dsimp [u₀, ρ]
    rw [abs_div, abs_of_pos hNR, div_lt_div_iff_of_pos_right hNR]
    have : |N - 2 * j| < k := by rw [abs_lt]; omega
    exact_mod_cast this
  have hub₀_eq : |ub₀| = ρ := by
    have : ub₀ = -(1 + 2 * (⌊x 0⌋ : ℝ) - 2 * x 0) := by dsimp [ub₀, fl]; ring
    rw [this, abs_neg, abs_one_add_two_floor_sub_two_mul, hpinch0, hρ_id]
  have hub₁_lt : |ub₁| < ρ := by
    have : ub₁ = -(1 + 2 * (⌊x 1⌋ : ℝ) - 2 * x 1) := by dsimp [ub₁, fl]; ring
    rw [this, abs_neg, abs_one_add_two_floor_sub_two_mul]
    linarith [hopen1, hρ_id]
  let η₀ : ℝ := ρ - |u₀|
  let η₁ : ℝ := ρ - |ub₁|
  have hη₀ : 0 < η₀ := by dsimp [η₀]; linarith
  have hη₁ : 0 < η₁ := by dsimp [η₁]; linarith
  have hW1_den_pos : (0 : ℝ) < |(W₁ : ℝ)| + 1 := by linarith [abs_nonneg (W₁ : ℝ)]
  let eps : ℝ := (1 / 2) * min ρ
    (min (|(W₀ : ℝ)| * η₀ / (B : ℝ))
      (min (|(W₀ : ℝ)| * η₀ / (A : ℝ)) (|(W₀ : ℝ)| * η₁ / (|(W₁ : ℝ)| + 1))))
  have heps_pos : 0 < eps := by
    dsimp [eps]
    refine mul_pos (by norm_num) (lt_min hρ_pos (lt_min ?_ (lt_min ?_ ?_)))
    · exact div_pos (mul_pos hW0_abs_pos hη₀) hBR
    · exact div_pos (mul_pos hW0_abs_pos hη₀) hAR
    · exact div_pos (mul_pos hW0_abs_pos hη₁) hW1_den_pos
  have heps_lt_ρ : eps < ρ := by
    have : eps ≤ (1 / 2) * ρ := mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)
    linarith
  have heps_B : eps < |(W₀ : ℝ)| * η₀ / (B : ℝ) := by
    have h1 : eps ≤ (1 / 2) * (|(W₀ : ℝ)| * η₀ / (B : ℝ)) :=
      mul_le_mul_of_nonneg_left (le_trans (min_le_right _ _) (min_le_left _ _)) (by norm_num)
    have hp : 0 < |(W₀ : ℝ)| * η₀ / (B : ℝ) := div_pos (mul_pos hW0_abs_pos hη₀) hBR
    linarith
  have heps_A : eps < |(W₀ : ℝ)| * η₀ / (A : ℝ) := by
    have h1 : eps ≤ (1 / 2) * (|(W₀ : ℝ)| * η₀ / (A : ℝ)) :=
      mul_le_mul_of_nonneg_left
        (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))) (by norm_num)
    have hp : 0 < |(W₀ : ℝ)| * η₀ / (A : ℝ) := div_pos (mul_pos hW0_abs_pos hη₀) hAR
    linarith
  have heps_W1 : eps < |(W₀ : ℝ)| * η₁ / (|(W₁ : ℝ)| + 1) := by
    have h1 : eps ≤ (1 / 2) * (|(W₀ : ℝ)| * η₁ / (|(W₁ : ℝ)| + 1)) :=
      mul_le_mul_of_nonneg_left
        (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))) (by norm_num)
    have hp : 0 < |(W₀ : ℝ)| * η₁ / (|(W₁ : ℝ)| + 1) :=
      div_pos (mul_pos hW0_abs_pos hη₁) hW1_den_pos
    linarith
  let σ : ℝ := if 0 ≤ ub₀ then -1 else 1
  have hσ_abs : |σ| = 1 := by dsimp [σ]; split_ifs <;> norm_num
  let δ : ℝ := σ * ((A : ℝ) * (B : ℝ) / (W₀ : ℝ)) * eps
  have hW0R_ne : (W₀ : ℝ) ≠ 0 := by exact_mod_cast hW0_ne
  let u_pert : Fin 4 → ℝ :=
    ![u₀ + δ / (A : ℝ), u₀ - δ / (B : ℝ),
      ub₀ + δ * (W₀ : ℝ) / ((A : ℝ) * (B : ℝ)),
      ub₁ + δ * (W₁ : ℝ) / ((A : ℝ) * (B : ℝ))]
  have hu_pert_lt : ∀ i : Fin 4, |u_pert i| < ρ := by
    intro i; fin_cases i
    · dsimp [u_pert]
      have hdA : |δ / (A : ℝ)| < η₀ := by
        dsimp [δ]
        have hsimpl : σ * ((A : ℝ) * (B : ℝ) / (W₀ : ℝ)) * eps / (A : ℝ) =
            σ * ((B : ℝ) * eps / (W₀ : ℝ)) := by field_simp [ne_of_gt hAR, hW0R_ne]
        rw [hsimpl, abs_mul, hσ_abs, one_mul, abs_div, abs_mul, abs_of_pos hBR, abs_of_pos heps_pos]
        rw [div_lt_iff₀ hW0_abs_pos]
        have := (lt_div_iff₀ hBR).mp heps_B
        linarith
      linarith [abs_add_le u₀ (δ / (A : ℝ))]
    · dsimp [u_pert]
      have hdB : |-(δ / (B : ℝ))| < η₀ := by
        rw [abs_neg]
        dsimp [δ]
        have hsimpl : σ * ((A : ℝ) * (B : ℝ) / (W₀ : ℝ)) * eps / (B : ℝ) =
            σ * ((A : ℝ) * eps / (W₀ : ℝ)) := by field_simp [ne_of_gt hBR, hW0R_ne]
        rw [hsimpl, abs_mul, hσ_abs, one_mul, abs_div, abs_mul, abs_of_pos hAR, abs_of_pos heps_pos]
        rw [div_lt_iff₀ hW0_abs_pos]
        have := (lt_div_iff₀ hAR).mp heps_A
        linarith
      have hsub : u₀ - δ / (B : ℝ) = u₀ + -(δ / (B : ℝ)) := by ring
      rw [hsub]
      linarith [abs_add_le u₀ (-(δ / (B : ℝ)))]
    · dsimp [u_pert]
      have hsimpl : δ * (W₀ : ℝ) / ((A : ℝ) * (B : ℝ)) = σ * eps := by
        dsimp [δ]; field_simp [ne_of_gt hAR, ne_of_gt hBR, hW0R_ne]
      rw [hsimpl]
      dsimp [σ]
      split_ifs with h0
      · have hub_val : ub₀ = ρ := by rw [← abs_of_nonneg h0]; exact hub₀_eq
        rw [hub_val]
        have : -1 * eps = -eps := by ring
        rw [this, abs_of_pos (by linarith)]
        linarith
      · push Not at h0
        have hub_val : ub₀ = -ρ := by
          have := hub₀_eq; rw [abs_of_neg h0] at this; linarith
        rw [hub_val]
        have : -ρ + 1 * eps = -(ρ - eps) := by ring
        rw [this, abs_neg, abs_of_pos (by linarith)]
        linarith
    · dsimp [u_pert]
      have hsimpl : δ * (W₁ : ℝ) / ((A : ℝ) * (B : ℝ)) = σ * ((W₁ : ℝ) * eps / (W₀ : ℝ)) := by
        dsimp [δ]; field_simp [ne_of_gt hAR, ne_of_gt hBR, hW0R_ne]
      have hdW1 : |δ * (W₁ : ℝ) / ((A : ℝ) * (B : ℝ))| < η₁ := by
        rw [hsimpl, abs_mul, hσ_abs, one_mul, abs_div, abs_mul, abs_of_pos heps_pos]
        rw [div_lt_iff₀ hW0_abs_pos]
        have h1 := (lt_div_iff₀ hW1_den_pos).mp heps_W1
        have h2 : |(W₁ : ℝ)| * eps ≤ (|(W₁ : ℝ)| + 1) * eps := by nlinarith
        nlinarith [abs_nonneg (W₁ : ℝ)]
      linarith [abs_add_le ub₁ (δ * (W₁ : ℝ) / ((A : ℝ) * (B : ℝ)))]
  let t_hit : Fin 3 → ℝ := fun s ↦
    ∑ i : Fin 4, (fourColCompression A N q Q ![1, 0] ![0, 1] s i : ℝ) * u_pert i
  have hmem_open : t_hit ∈ openZonotope ρ (fourColCompression A N q Q ![1, 0] ![0, 1]) :=
    ⟨u_pert, hu_pert_lt, fun _ ↦ rfl⟩
  have hmem_par : t_hit ∈ fullParityCoset (fourColCompression A N q Q ![1, 0] ![0, 1]) := by
    have hNsubA_pos : (0 : ℝ) < (N : ℝ) - (A : ℝ) := by
      dsimp [B] at hBR; push_cast at hBR; linarith
    have hNsubA : (N : ℝ) - (A : ℝ) ≠ 0 := ne_of_gt hNsubA_pos
    have hnegAaddN : -(A : ℝ) + (N : ℝ) ≠ 0 := by linarith
    rw [fullParityCoset_fourColCompression]
    refine ⟨![-j, -(fl 0) - 1, -(fl 1) - 1], fun s ↦ ?_⟩
    dsimp [t_hit, u_pert, u₀, ub₀, ub₁, x, B, W₀, W₁]
    rw [Fin.sum_univ_four]
    fin_cases s
    · dsimp [fourColCompression]
      rw [zonotopeParity_tileMatrix3D_zero]
      push_cast; field_simp [ne_of_gt hAR, hNsubA, hnegAaddN, ne_of_gt hNR]; ring
    · change (fourColCompression A N q Q ![1, 0] ![0, 1] 1 0 : ℝ) * _ +
        (fourColCompression A N q Q ![1, 0] ![0, 1] 1 1 : ℝ) * _ +
        (fourColCompression A N q Q ![1, 0] ![0, 1] 1 2 : ℝ) * _ +
        (fourColCompression A N q Q ![1, 0] ![0, 1] 1 3 : ℝ) * _ =
        ((zonotopeParity (tileMatrix3D N Q ![1, 0] ![0, 1]) (0 : Fin 2).succ +
          2 * (-(fl 0) - 1) : ℤ) : ℝ)
      rw [zonotopeParity_tileMatrix3D_succ]
      dsimp [fourColCompression]
      push_cast; field_simp [ne_of_gt hAR, hNsubA, hnegAaddN, ne_of_gt hNR]; ring
    · change (fourColCompression A N q Q ![1, 0] ![0, 1] 2 0 : ℝ) * _ +
        (fourColCompression A N q Q ![1, 0] ![0, 1] 2 1 : ℝ) * _ +
        (fourColCompression A N q Q ![1, 0] ![0, 1] 2 2 : ℝ) * _ +
        (fourColCompression A N q Q ![1, 0] ![0, 1] 2 3 : ℝ) * _ =
        ((zonotopeParity (tileMatrix3D N Q ![1, 0] ![0, 1]) (1 : Fin 2).succ +
          2 * (-(fl 1) - 1) : ℤ) : ℝ)
      rw [zonotopeParity_tileMatrix3D_succ]
      dsimp [fourColCompression]
      push_cast; field_simp [ne_of_gt hAR, hNsubA, hnegAaddN, ne_of_gt hNR]; ring
  have hhit : t_hit ∈ fullParityCoset (fourColCompression A N q Q ![1, 0] ![0, 1]) ∩
      openZonotope ρ (fourColCompression A N q Q ![1, 0] ![0, 1]) :=
    ⟨hmem_par, hmem_open⟩
  rw [hdisj] at hhit
  exact hhit

/-- **Pinch Slice Divisibility Corollary**:
under the hypotheses of `fourColCompression_std_pinch_eq_zero`, `(N / Int.gcd (Q 0) N) ∣ A`. -/
theorem dvd_transverse_of_pinch_slice
    {N k kp A : ℤ} (hk : 1 ≤ k) (hkp : 1 ≤ kp) (hN_eq : N = k + 2 * kp)
    (hA1 : 1 ≤ A) (hA2 : A ≤ N - 1)
    {q Q : Fin 2 → ℤ}
    (hdisj : fullParityCoset (fourColCompression A N q Q ![1, 0] ![0, 1]) ∩
      openZonotope ((k : ℝ) / (N : ℝ)) (fourColCompression A N q Q ![1, 0] ![0, 1]) = ∅)
    {j : ℤ} (hj1 : kp < j) (hj2 : j < N - kp)
    (hpinch0 : distInt (((j * Q 0 : ℤ) : ℝ) / (N : ℝ)) = (kp : ℝ) / (N : ℝ))
    (hopen1 : (kp : ℝ) / (N : ℝ) < distInt (((j * Q 1 : ℤ) : ℝ) / (N : ℝ))) :
    (N / ((Int.gcd (Q 0) N : ℕ) : ℤ)) ∣ A := by
  have hW0 := fourColCompression_std_pinch_eq_zero hk hkp hN_eq hA1 hA2 hdisj hj1 hj2 hpinch0 hopen1
  have hN_ne : N ≠ 0 := by omega
  let g : ℤ := ((Int.gcd (Q 0) N : ℕ) : ℤ)
  have hg_pos : 0 < g := by
    dsimp [g]; exact_mod_cast Nat.gcd_pos_of_pos_right (Q 0).natAbs (Int.natAbs_pos.mpr hN_ne)
  have hgQ : g ∣ Q 0 := Int.gcd_dvd_left (Q 0) N
  have hgN : g ∣ N := Int.gcd_dvd_right (Q 0) N
  let Q' : ℤ := Q 0 / g
  let N' : ℤ := N / g
  have hQ_eq : Q 0 = g * Q' := (Int.mul_ediv_cancel' hgQ).symm
  have hN_dec : N = g * N' := (Int.mul_ediv_cancel' hgN).symm
  have hcop : Int.gcd Q' N' = 1 := by
    have hmul : Int.gcd (g * Q') (g * N') = g.natAbs * Int.gcd Q' N' := Int.gcd_mul_left g Q' N'
    rw [← hQ_eq, ← hN_dec] at hmul
    have hmulZ : ((Int.gcd (Q 0) N : ℕ) : ℤ) = g * ((Int.gcd Q' N' : ℕ) : ℤ) := by
      rw [hmul, Nat.cast_mul, Int.natAbs_of_nonneg (le_of_lt hg_pos)]
    have h1 : ((Int.gcd Q' N' : ℕ) : ℤ) = 1 := by
      have : g * (((Int.gcd Q' N' : ℕ) : ℤ) - 1) = 0 := by dsimp [g] at hmulZ ⊢; linarith
      have := (mul_eq_zero.mp this).resolve_left (ne_of_gt hg_pos)
      linarith
    exact_mod_cast h1
  have hAQ' : A * Q' = N' * q 0 := by
    have : g * (A * Q' - N' * q 0) = 0 := by
      have hsub : g * (A * Q' - N' * q 0) = A * Q 0 - N * q 0 := by
        rw [hQ_eq, hN_dec]; ring
      rw [hsub, hW0]
    have := (mul_eq_zero.mp this).resolve_left (ne_of_gt hg_pos)
    linarith
  have hbez := Int.gcd_eq_gcd_ab Q' N'
  rw [hcop] at hbez
  have h1 : (1 : ℤ) = Q' * Int.gcdA Q' N' + N' * Int.gcdB Q' N' := by simpa using hbez
  have hA_id : A = N' * (q 0 * Int.gcdA Q' N' + A * Int.gcdB Q' N') := by
    calc
      A = A * 1 := (mul_one A).symm
      _ = A * (Q' * Int.gcdA Q' N' + N' * Int.gcdB Q' N') := by rw [← h1]
      _ = (A * Q') * Int.gcdA Q' N' + N' * (A * Int.gcdB Q' N') := by ring
      _ = N' * (q 0 * Int.gcdA Q' N' + A * Int.gcdB Q' N') := by rw [hAQ']; ring
  exact ⟨q 0 * Int.gcdA Q' N' + A * Int.gcdB Q' N', hA_id⟩

end TruthMines.LonelyRunnerCodimensionThree
