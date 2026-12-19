import TruthMines.LonelyRunnerCodimensionThree.ZonotopeContact3D

set_option autoImplicit false

/-!
# Four-Column Sublattice Compression, `Γ`-Unit Parametrization & Subset-Sum Obstructions

This module builds on `ZonotopeContact3D` to establish the `4`-column compression kernel and
closed-zonotope algebra, the closed-form unit parametrization of the `Γ`-coset, the `Z_1 ∩ Γ`
realization theorem, and the two-factor subset-sum obstruction.
-/

namespace TruthMines.LonelyRunnerCodimensionThree

open TruthMines.LonelyRunnerSpectralGap

/-! ### Section 4: Four-Column Compression Algebra, Closed-Form `Γ`-Unit Parametrization & Realization -/

lemma minorKernelVec3_fourColCompression_zero (A N : ℤ) (q Q v_a v_b : Fin 2 → ℤ) :
    minorKernelVec3 (fourColCompression A N q Q v_a v_b) 0 = (N - A) * det2Int v_a v_b := by
  dsimp [minorKernelVec3, det3Int, det2Int, fourColCompression]
  ring

lemma minorKernelVec3_fourColCompression_one (A N : ℤ) (q Q v_a v_b : Fin 2 → ℤ) :
    minorKernelVec3 (fourColCompression A N q Q v_a v_b) 1 = -(A * det2Int v_a v_b) := by
  dsimp [minorKernelVec3, det3Int, det2Int, fourColCompression]
  ring

lemma minorKernelVec3_fourColCompression_two (A N : ℤ) (q Q v_a v_b : Fin 2 → ℤ) :
    minorKernelVec3 (fourColCompression A N q Q v_a v_b) 2 =
      det2Int (fun r ↦ A * Q r - N * q r) v_b := by
  dsimp [minorKernelVec3, det3Int, det2Int, fourColCompression]
  ring

lemma minorKernelVec3_fourColCompression_three (A N : ℤ) (q Q v_a v_b : Fin 2 → ℤ) :
    minorKernelVec3 (fourColCompression A N q Q v_a v_b) 3 =
      det2Int v_a (fun r ↦ A * Q r - N * q r) := by
  dsimp [minorKernelVec3, det3Int, det2Int, fourColCompression]
  ring

lemma rank_fourColCompression {A N : ℤ} (hA : A ≠ 0) {q Q v_a v_b : Fin 2 → ℤ}
    (hdet : det2Int v_a v_b ≠ 0) :
    ∃ j₀ : Fin 4, minorKernelVec3 (fourColCompression A N q Q v_a v_b) j₀ ≠ 0 := by
  refine ⟨1, ?_⟩
  rw [minorKernelVec3_fourColCompression_one]
  exact neg_ne_zero.mpr (mul_ne_zero hA hdet)

lemma closedZonotope_tile_subset_fourColCompression
    (A N : ℤ) (q Q v_a v_b : Fin 2 → ℤ) (ρ : ℝ) :
    closedZonotope ρ (tileMatrix3D N Q v_a v_b) ⊆
      closedZonotope ρ (fourColCompression A N q Q v_a v_b) := by
  intro t ⟨u, hu, htu⟩
  refine ⟨![u 0, u 0, u 1, u 2], fun i ↦ ?_, fun s ↦ ?_⟩
  · fin_cases i <;> simpa using hu _
  · rw [htu s, Fin.sum_univ_three, Fin.sum_univ_four]
    fin_cases s <;>
      (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, tileMatrix3D, fourColCompression,
        ↓reduceDIte, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons]; push_cast; ring)

/-- `2`D integer Cramer identity decomposing `det(v_a, v_b) • y` in `(v_a, v_b)`. -/
lemma cramer2Int (v_a v_b y : Fin 2 → ℤ) (r : Fin 2) :
    det2Int v_a v_b * y r = det2Int y v_b * v_a r + det2Int v_a y * v_b r := by
  fin_cases r <;> (dsimp [det2Int]; ring)

/-- Any `4`-column compression `fourColCompression A N q Q v_a v_b` (`A ≠ 0`, `det2Int v_a v_b ≠ 0`,
`0 ≤ ρ < 1`) whose column-sublattice parity coset contains the tile boundary point `t₁` while
missing `openZonotope ρ (fourColCompression A N q Q v_a v_b)` realizes
`ρ / 2 ∈ lonelyRunnerSpectrum 1 4`. -/
theorem fourColCompression_realization_of_disjoint
    {A N : ℤ} (hA : A ≠ 0) {q Q v_a v_b : Fin 2 → ℤ} (hdet : det2Int v_a v_b ≠ 0)
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    {t₁ : Fin 3 → ℤ}
    (ht₁_tile : (fun s ↦ (t₁ s : ℝ)) ∈ closedZonotope ρ (tileMatrix3D N Q v_a v_b))
    (ht₁_cos : (fun s ↦ (t₁ s : ℝ)) ∈ colLatticeCoset (fourColCompression A N q Q v_a v_b))
    (hdisj : colLatticeCoset (fourColCompression A N q Q v_a v_b) ∩
      openZonotope ρ (fourColCompression A N q Q v_a v_b) = ∅) :
    ρ / 2 ∈ lonelyRunnerSpectrum 1 4 := by
  refine four_column_zonotope_realization (fourColCompression A N q Q v_a v_b)
    (rank_fourColCompression hA hdet) hρ0 hρ1 ?_ hdisj
  exact ⟨fun s ↦ (t₁ s : ℝ), ht₁_cos,
    closedZonotope_tile_subset_fourColCompression A N q Q v_a v_b ρ ht₁_tile⟩

/-- **Closed-Form Unit Parametrization of the `Γ`-Coset**:
Given `0 < k`, `2 * k ≤ N`, `2 ∣ (N - k)` (`kp := (N - k) / 2`), `ds := det2Int v_a v_b ≠ 0`,
and `t₁ = zonotopeParity (tileMatrix3D N Q v_a v_b) + 2 • m_star` with `t₁ 0 = k`
(so `m_star 0 = -kp`), let `g₀ := (Int.gcd kp N : ℤ)`, `N₁ := N / g₀`, and `kp₁ := kp / g₀`.
Then `0 < g₀`, `3 ≤ N₁`, `Int.gcd kp₁ N₁ = 1`, and for every integer `v` with
`Int.gcd v (N₁ * ds) = 1` and every `m_a m_b : ℤ`, there exist `1 ≤ A ≤ N - 1` and
`q : Fin 2 → ℤ` such that:
1. `(fun s ↦ (t₁ s : ℝ)) ∈ colLatticeCoset (fourColCompression A N q Q v_a v_b)`, and
2. Setting `W := fun r ↦ A * Q r - N * q r` and
   `R_star := fun r ↦ -(kp * Q r + N * m_star r.succ)`, we have the exact identities
   `det2Int W v_b = v * det2Int R_star v_b + N * ds * m_a` and
   `det2Int v_a W = v * det2Int v_a R_star + N * ds * m_b`. -/
theorem gamma_unit_parametrization
    {N k : ℤ} (hk_pos : 0 < k) (h2k_le : 2 * k ≤ N) (h2_dvd : 2 ∣ (N - k))
    {Q v_a v_b : Fin 2 → ℤ} (_hdet : det2Int v_a v_b ≠ 0)
    {t₁ m_star : Fin 3 → ℤ} (ht₁0 : t₁ 0 = k)
    (hm_star : ∀ s : Fin 3, t₁ s = zonotopeParity (tileMatrix3D N Q v_a v_b) s + 2 * m_star s) :
    let kp : ℤ := (N - k) / 2
    let g₀ : ℤ := (Int.gcd kp N : ℤ)
    let N₁ : ℤ := N / g₀
    let kp₁ : ℤ := kp / g₀
    let ds : ℤ := det2Int v_a v_b
    let R_star : Fin 2 → ℤ := fun r ↦ -(kp * Q r + N * m_star r.succ)
    0 < g₀ ∧ 3 ≤ N₁ ∧ Int.gcd kp₁ N₁ = 1 ∧
    (∀ (v m_a m_b : ℤ), Int.gcd v (N₁ * ds) = 1 →
      let A₁ : ℤ := (-kp₁ * v) % N₁
      let A : ℤ := g₀ * A₁
      ∃ q : Fin 2 → ℤ,
        1 ≤ A ∧ A ≤ N - 1 ∧
        (fun s ↦ (t₁ s : ℝ)) ∈ colLatticeCoset (fourColCompression A N q Q v_a v_b) ∧
        det2Int (fun r ↦ A * Q r - N * q r) v_b = v * det2Int R_star v_b + N * ds * m_a ∧
        det2Int v_a (fun r ↦ A * Q r - N * q r) = v * det2Int v_a R_star + N * ds * m_b) := by
  intro kp g₀ N₁ kp₁ ds R_star
  rcases h2_dvd with ⟨kp', hkp'⟩
  have hkp_eq : kp = kp' := by
    dsimp [kp]; rw [hkp', Int.mul_ediv_cancel_left _ (by decide : (2 : ℤ) ≠ 0)]
  have hN_k : N - k = 2 * kp := by rw [hkp_eq]; exact hkp'
  have hkp_pos : 0 < kp := by omega
  have h2kp_lt : 2 * kp < N := by omega
  have hN_ne : N ≠ 0 := by omega
  have hg₀_pos : 0 < g₀ := by
    dsimp [g₀]
    exact_mod_cast Nat.gcd_pos_of_pos_right kp.natAbs (Int.natAbs_pos.mpr hN_ne)
  have hg₀_dvd_kp : g₀ ∣ kp := Int.gcd_dvd_left kp N
  have hg₀_dvd_N : g₀ ∣ N := Int.gcd_dvd_right kp N
  have hN_eq : N = g₀ * N₁ := (Int.mul_ediv_cancel' hg₀_dvd_N).symm
  have hkp_decomp : kp = g₀ * kp₁ := (Int.mul_ediv_cancel' hg₀_dvd_kp).symm
  have h2kp₁_lt : 2 * kp₁ < N₁ := by
    have hlt : g₀ * (2 * kp₁) < g₀ * N₁ := by linarith
    exact lt_of_mul_lt_mul_left hlt (le_of_lt hg₀_pos)
  have hkp₁_pos : 0 < kp₁ := by
    have hlt : g₀ * 0 < g₀ * kp₁ := by linarith
    exact lt_of_mul_lt_mul_left hlt (le_of_lt hg₀_pos)
  have hN₁_ge3 : 3 ≤ N₁ := by omega
  have hkp₁_cop : Int.gcd kp₁ N₁ = 1 := by
    have hg : (Int.gcd (g₀ * kp₁) (g₀ * N₁) : ℤ) = g₀ := by
      rw [← hkp_decomp, ← hN_eq]
    have hmul : Int.gcd (g₀ * kp₁) (g₀ * N₁) = g₀.natAbs * Int.gcd kp₁ N₁ := by
      rw [Int.gcd_mul_left]
    have hmulZ : (Int.gcd (g₀ * kp₁) (g₀ * N₁) : ℤ) = g₀ * (Int.gcd kp₁ N₁ : ℤ) := by
      rw [hmul, Nat.cast_mul, Int.natAbs_of_nonneg (le_of_lt hg₀_pos)]
    rw [hg] at hmulZ
    have h1 : (Int.gcd kp₁ N₁ : ℤ) = 1 := by
      have : g₀ * ((Int.gcd kp₁ N₁ : ℤ) - 1) = 0 := by linarith
      have := (mul_eq_zero.mp this).resolve_left (ne_of_gt hg₀_pos)
      linarith
    exact_mod_cast h1
  have hm_star0 : m_star 0 = -kp := by
    have h0 := hm_star 0
    rw [ht₁0, zonotopeParity_tileMatrix3D_zero] at h0
    omega
  refine ⟨hg₀_pos, hN₁_ge3, hkp₁_cop, ?_⟩
  intro v m_a m_b hv_cop
  let A₁ : ℤ := (-kp₁ * v) % N₁
  let A : ℤ := g₀ * A₁
  let u : ℤ := v.gcdA (N₁ * ds)
  let w : ℤ := v.gcdB (N₁ * ds)
  have hbez_v : v * u + (N₁ * ds) * w = 1 := by
    rw [← Int.gcd_eq_gcd_ab, hv_cop]; rfl
  have hbez_kp : kp₁ * kp₁.gcdA N₁ + N₁ * kp₁.gcdB N₁ = 1 := by
    rw [← Int.gcd_eq_gcd_ab, hkp₁_cop]; rfl
  have hN₁_pos : 0 < N₁ := by omega
  have hA₁_nonneg : 0 ≤ A₁ := Int.emod_nonneg (-kp₁ * v) (ne_of_gt hN₁_pos)
  have hA₁_lt : A₁ < N₁ := Int.emod_lt_of_pos (-kp₁ * v) hN₁_pos
  have hA₁_ne0 : A₁ ≠ 0 := by
    intro h0
    rcases Int.dvd_of_emod_eq_zero h0 with ⟨q_div, hq_div⟩
    have hprod : (kp₁ * kp₁.gcdA N₁ + N₁ * kp₁.gcdB N₁) * (v * u + (N₁ * ds) * w) = 1 := by
      rw [hbez_kp, hbez_v]; ring
    have hkpv : kp₁ * v = -(N₁ * q_div) := by linarith
    have hdvd1 : N₁ ∣ 1 := by
      refine ⟨-q_div * kp₁.gcdA N₁ * u + kp₁ * kp₁.gcdA N₁ * ds * w +
        kp₁.gcdB N₁ * (v * u + (N₁ * ds) * w), ?_⟩
      calc
        (1 : ℤ) = (kp₁ * v) * (kp₁.gcdA N₁ * u) + kp₁ * kp₁.gcdA N₁ * (N₁ * ds) * w +
            N₁ * kp₁.gcdB N₁ * (v * u + (N₁ * ds) * w) := by
          rw [← hprod]; ring
        _ = N₁ * (-q_div * kp₁.gcdA N₁ * u + kp₁ * kp₁.gcdA N₁ * ds * w +
            kp₁.gcdB N₁ * (v * u + (N₁ * ds) * w)) := by
          rw [hkpv]; ring
    have hle1 : N₁ ≤ 1 := Int.le_of_dvd zero_lt_one hdvd1
    omega
  have hA₁_ge1 : 1 ≤ A₁ := by omega
  have hA_ge1 : 1 ≤ A := by
    have : 1 * 1 ≤ g₀ * A₁ := mul_le_mul (by omega) hA₁_ge1 zero_le_one (le_of_lt hg₀_pos)
    linarith
  have hA_le : A ≤ N - 1 := by
    have h1 : g₀ * A₁ ≤ g₀ * (N₁ - 1) :=
      mul_le_mul_of_nonneg_left (by omega) (le_of_lt hg₀_pos)
    have h2 : g₀ * (N₁ - 1) = N - g₀ := by rw [hN_eq]; ring
    dsimp [A]; omega
  let q_quot : ℤ := (-kp₁ * v) / N₁
  have hA₁_def : A₁ = -kp₁ * v - N₁ * q_quot := Int.emod_def (-kp₁ * v) N₁
  let c₂ : ℤ := u * q_quot - kp₁ * ds * w
  have huA₁ : u * A₁ + c₂ * N₁ = -kp₁ := by
    dsimp [c₂]
    rw [hA₁_def]
    calc
      u * (-kp₁ * v - N₁ * q_quot) + (u * q_quot - kp₁ * ds * w) * N₁
        = -kp₁ * (v * u + (N₁ * ds) * w) := by ring
      _ = -kp₁ := by rw [hbez_v]; ring
  let m_a_tot : ℤ := A₁ * w * det2Int Q v_b - m_a
  let m_b_tot : ℤ := A₁ * w * det2Int v_a Q - m_b
  let rhs : Fin 2 → ℤ := fun r ↦ m_star r.succ - c₂ * Q r
  let q : Fin 2 → ℤ := fun r ↦ v * rhs r + m_a_tot * v_a r + m_b_tot * v_b r
  let z : Fin 4 → ℤ :=
    ![u + c₂, c₂, N₁ * w * det2Int rhs v_b - u * m_a_tot,
      N₁ * w * det2Int v_a rhs - u * m_b_tot]
  refine ⟨q, hA_ge1, hA_le, ?_, ?_, ?_⟩
  · refine ⟨z, fun s ↦ ?_⟩
    dsimp only
    rw [hm_star s, zonotopeParity_fourColCompression]
    suffices hmat : intMatVec (fourColCompression A N q Q v_a v_b) z s = m_star s by
      rw [hmat]
    dsimp [intMatVec]
    rw [Fin.sum_univ_four]
    have hsucc : ∀ r : Fin 2,
        fourColCompression A N q Q v_a v_b r.succ 0 * z 0 +
          fourColCompression A N q Q v_a v_b r.succ 1 * z 1 +
          fourColCompression A N q Q v_a v_b r.succ 2 * z 2 +
          fourColCompression A N q Q v_a v_b r.succ 3 * z 3 = m_star r.succ := by
      intro r
      have hne : r.succ ≠ 0 := Fin.succ_ne_zero r
      simp only [fourColCompression, hne, ↓reduceDIte, Fin.pred_succ, z,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.tail_cons, Matrix.head_cons]
      have hcram := cramer2Int v_a v_b rhs r
      dsimp [q, ds] at hcram ⊢
      calc
        (v * rhs r + m_a_tot * v_a r + m_b_tot * v_b r) * (u + c₂) +
            (Q r - (v * rhs r + m_a_tot * v_a r + m_b_tot * v_b r)) * c₂ +
            v_a r * (N₁ * w * det2Int rhs v_b - u * m_a_tot) +
            v_b r * (N₁ * w * det2Int v_a rhs - u * m_b_tot)
          = v * u * rhs r + N₁ * w * (det2Int rhs v_b * v_a r + det2Int v_a rhs * v_b r) +
              c₂ * Q r := by ring
        _ = (v * u + (N₁ * ds) * w) * rhs r + c₂ * Q r := by
              rw [← hcram]; dsimp [ds]; ring
        _ = m_star r.succ := by rw [hbez_v]; dsimp [rhs]; ring
    fin_cases s
    · simp only [Fin.zero_eta, fourColCompression, ↓reduceDIte, z,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.tail_cons, Matrix.head_cons, zero_mul, add_zero]
      rw [hm_star0, hN_eq, hkp_decomp]
      dsimp [A]
      calc
        g₀ * A₁ * (u + c₂) + (g₀ * N₁ - g₀ * A₁) * c₂
          = g₀ * (u * A₁ + c₂ * N₁) := by ring
        _ = -(g₀ * kp₁) := by rw [huA₁]; ring
    · exact hsucc 0
    · exact hsucc 1
  · have hdet_vb : det2Int v_b v_b = 0 := by dsimp [det2Int]; ring
    have hq_vb : det2Int q v_b =
        v * (det2Int (fun r ↦ m_star r.succ) v_b - c₂ * det2Int Q v_b) + m_a_tot * ds := by
      dsimp [q, rhs, ds, det2Int]; ring
    have hW_vb : det2Int (fun r ↦ A * Q r - N * q r) v_b =
        A * det2Int Q v_b - N * det2Int q v_b := by
      dsimp [det2Int]; ring
    have hR_vb : det2Int R_star v_b =
        -(kp * det2Int Q v_b + N * det2Int (fun r ↦ m_star r.succ) v_b) := by
      dsimp [R_star, det2Int]; ring
    rw [hW_vb, hq_vb, hR_vb]
    dsimp [m_a_tot, A]
    rw [hN_eq, hkp_decomp]
    calc
      g₀ * A₁ * det2Int Q v_b -
          g₀ * N₁ * (v * (det2Int (fun r ↦ m_star r.succ) v_b - c₂ * det2Int Q v_b) +
            (A₁ * w * det2Int Q v_b - m_a) * ds)
        = g₀ * (A₁ * (1 - (N₁ * ds) * w) + v * (c₂ * N₁)) * det2Int Q v_b -
            v * (g₀ * N₁) * det2Int (fun r ↦ m_star r.succ) v_b + (g₀ * N₁) * ds * m_a := by
              ring
      _ = g₀ * (v * (u * A₁ + c₂ * N₁)) * det2Int Q v_b -
            v * (g₀ * N₁) * det2Int (fun r ↦ m_star r.succ) v_b + (g₀ * N₁) * ds * m_a := by
              have h1 : 1 - (N₁ * ds) * w = v * u := by linarith [hbez_v]
              rw [h1]; ring
      _ = v * -(g₀ * kp₁ * det2Int Q v_b + g₀ * N₁ * det2Int (fun r ↦ m_star r.succ) v_b) +
            g₀ * N₁ * ds * m_a := by
              rw [huA₁]; ring
  · have hva_q : det2Int v_a q =
        v * (det2Int v_a (fun r ↦ m_star r.succ) - c₂ * det2Int v_a Q) + m_b_tot * ds := by
      dsimp [q, rhs, ds, det2Int]; ring
    have hva_W : det2Int v_a (fun r ↦ A * Q r - N * q r) =
        A * det2Int v_a Q - N * det2Int v_a q := by
      dsimp [det2Int]; ring
    have hva_R : det2Int v_a R_star =
        -(kp * det2Int v_a Q + N * det2Int v_a (fun r ↦ m_star r.succ)) := by
      dsimp [R_star, det2Int]; ring
    rw [hva_W, hva_q, hva_R]
    dsimp [m_b_tot, A]
    rw [hN_eq, hkp_decomp]
    calc
      g₀ * A₁ * det2Int v_a Q -
          g₀ * N₁ * (v * (det2Int v_a (fun r ↦ m_star r.succ) - c₂ * det2Int v_a Q) +
            (A₁ * w * det2Int v_a Q - m_b) * ds)
        = g₀ * (A₁ * (1 - (N₁ * ds) * w) + v * (c₂ * N₁)) * det2Int v_a Q -
            v * (g₀ * N₁) * det2Int v_a (fun r ↦ m_star r.succ) + (g₀ * N₁) * ds * m_b := by
              ring
      _ = g₀ * (v * (u * A₁ + c₂ * N₁)) * det2Int v_a Q -
            v * (g₀ * N₁) * det2Int v_a (fun r ↦ m_star r.succ) + (g₀ * N₁) * ds * m_b := by
              have h1 : 1 - (N₁ * ds) * w = v * u := by linarith [hbez_v]
              rw [h1]; ring
      _ = v * -(g₀ * kp₁ * det2Int v_a Q + g₀ * N₁ * det2Int v_a (fun r ↦ m_star r.succ)) +
            g₀ * N₁ * ds * m_b := by
              rw [huA₁]; ring

/-! ### Section 5: `Z_1 ∩ Γ` Containment Realization & Two-Factor Subset-Sum Obstruction -/

/-- **`Z_1 ∩ Γ` Realization Lemma**:
whenever `Z_1` contains an integer point `(A, q)` (`A ≠ 0`) satisfying
`(fun s ↦ (t₁ s : ℝ)) ∈ colLatticeCoset (fourColCompression A N q Q v_a v_b)`, we immediately
obtain `ρ / 2 ∈ lonelyRunnerSpectrum 1 4`. -/
theorem lonelyRunnerSpectrum_one_four_of_mem_Z1_gamma
    {n : ℕ} {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    {C₁ : Fin 3 → Fin n → ℤ}
    (hdisj₁ : fullParityCoset C₁ ∩ openZonotope ρ C₁ = ∅)
    {A N : ℤ} (hA : A ≠ 0) {q Q v_a v_b : Fin 2 → ℤ} (hdet : det2Int v_a v_b ≠ 0)
    {t₁ : Fin 3 → ℤ}
    (hpar_eq : fullParityCoset (tileMatrix3D N Q v_a v_b) = fullParityCoset C₁)
    (ht₁_tile : (fun s ↦ (t₁ s : ℝ)) ∈ closedZonotope ρ (tileMatrix3D N Q v_a v_b))
    (hopen_sub : openZonotope ρ (fourColCompression A N q Q v_a v_b) ⊆ openZonotope ρ C₁)
    (ht₁_cos : (fun s ↦ (t₁ s : ℝ)) ∈ colLatticeCoset (fourColCompression A N q Q v_a v_b)) :
    ρ / 2 ∈ lonelyRunnerSpectrum 1 4 := by
  refine fourColCompression_realization_of_disjoint hA hdet hρ0 hρ1 ht₁_tile ht₁_cos ?_
  ext t
  simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
  intro hcos hopen
  have hcos_full : t ∈ fullParityCoset C₁ := by
    rw [← hpar_eq, ← fullParityCoset_fourColCompression A N q Q v_a v_b]
    exact colLatticeCoset_subset_fullParityCoset _ hcos
  have hmem : t ∈ fullParityCoset C₁ ∩ openZonotope ρ C₁ := ⟨hcos_full, hopen_sub hopen⟩
  rw [hdisj₁] at hmem
  exact hmem

/-- **Two-Factor Subset-Sum Obstruction**:
Given `2 ≤ I_pos.card`, `(∑ j ∈ I_pos, A j * z j) = 1`, and two non-unit integers `p, q : ℤ`
(`¬ p ∣ 1`, `¬ q ∣ 1`) both dividing `∑ j ∈ I_pos, A j`, there exists a nonempty proper subset
`S ⊂ I_pos` whose subset sum `∑ j ∈ S, A j` is divisible by neither `p` nor `q`. -/
theorem two_factor_subset_sum_obstruction {α : Type*} [DecidableEq α]
    (I_pos : Finset α) (hcard : 2 ≤ I_pos.card)
    (A z : α → ℤ) (hbez : (∑ j ∈ I_pos, A j * z j) = 1)
    {p q : ℤ} (hp1 : ¬ (p ∣ 1)) (hq1 : ¬ (q ∣ 1))
    (_hpN : p ∣ ∑ j ∈ I_pos, A j) (hqN : q ∣ ∑ j ∈ I_pos, A j) :
    ∃ S ⊆ I_pos, S.Nonempty ∧ S ≠ I_pos ∧
      ¬ (p ∣ ∑ j ∈ S, A j) ∧ ¬ (q ∣ ∑ j ∈ S, A j) := by
  by_contra h_all
  push Not at h_all
  have h_sing : ∀ j ∈ I_pos, p ∣ A j ∨ q ∣ A j := by
    intro j hj
    have hsub : ({j} : Finset α) ⊆ I_pos := Finset.singleton_subset_iff.mpr hj
    have hne_all : ({j} : Finset α) ≠ I_pos := by
      intro heq
      have : I_pos.card = 1 := by rw [← heq, Finset.card_singleton]
      omega
    by_contra hneither
    push Not at hneither
    have hq_div := h_all {j} hsub (Finset.singleton_nonempty j) hne_all (by simpa using hneither.1)
    exact hneither.2 (by simpa using hq_div)
  let P_only : Finset α := I_pos.filter (fun j ↦ ¬ (q ∣ A j))
  let Q_only : Finset α := I_pos.filter (fun j ↦ ¬ (p ∣ A j))
  have hP_ne : P_only.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hq_all : ∀ j ∈ I_pos, q ∣ A j := by
      intro j hj
      by_contra hnq
      have : j ∈ P_only := Finset.mem_filter.mpr ⟨hj, hnq⟩
      rw [hempty] at this
      exact Finset.notMem_empty j this
    apply hq1
    rw [← hbez]
    exact Finset.dvd_sum fun j hj ↦ dvd_mul_of_dvd_left (hq_all j hj) (z j)
  have hQ_ne : Q_only.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hp_all : ∀ j ∈ I_pos, p ∣ A j := by
      intro j hj
      by_contra hnp
      have : j ∈ Q_only := Finset.mem_filter.mpr ⟨hj, hnp⟩
      rw [hempty] at this
      exact Finset.notMem_empty j this
    apply hp1
    rw [← hbez]
    exact Finset.dvd_sum fun j hj ↦ dvd_mul_of_dvd_left (hp_all j hj) (z j)
  rcases hP_ne with ⟨j_p, hj_p⟩
  rcases hQ_ne with ⟨j_q, hj_q⟩
  have hj_p_I : j_p ∈ I_pos := (Finset.mem_filter.mp hj_p).1
  have hnq_jp : ¬ (q ∣ A j_p) := (Finset.mem_filter.mp hj_p).2
  have hp_jp : p ∣ A j_p := (h_sing j_p hj_p_I).resolve_right hnq_jp
  have hj_q_I : j_q ∈ I_pos := (Finset.mem_filter.mp hj_q).1
  have hnp_jq : ¬ (p ∣ A j_q) := (Finset.mem_filter.mp hj_q).2
  have hq_jq : q ∣ A j_q := (h_sing j_q hj_q_I).resolve_left hnp_jq
  have hjp_ne_jq : j_p ≠ j_q := fun h ↦ hnq_jp (h ▸ hq_jq)
  -- Show `q ∣ ∑ j ∈ P_only, A j`, forcing `2 ≤ P_only.card`
  let Q_div : Finset α := I_pos.filter (fun j ↦ q ∣ A j)
  have hpart_q : P_only ∪ Q_div = I_pos := by
    ext j
    simp only [P_only, Q_div, Finset.mem_union, Finset.mem_filter]
    tauto
  have hdisj_q : Disjoint P_only Q_div := by
    rw [Finset.disjoint_left]
    intro j h1 h2
    exact (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  have hq_Psum : q ∣ ∑ j ∈ P_only, A j := by
    have hsum_eq : (∑ j ∈ P_only, A j) = (∑ j ∈ I_pos, A j) - ∑ j ∈ Q_div, A j := by
      rw [← hpart_q, Finset.sum_union hdisj_q]; ring
    rw [hsum_eq]
    exact dvd_sub hqN (Finset.dvd_sum fun j hj ↦ (Finset.mem_filter.mp hj).2)
  have hex_jp2 : ∃ j_p2 ∈ P_only, j_p2 ≠ j_p := by
    by_contra h_only1
    push Not at h_only1
    have hP_eq : P_only = {j_p} := by
      ext j
      simp only [Finset.mem_singleton]
      exact ⟨fun hj ↦ h_only1 j hj, fun h ↦ h ▸ hj_p⟩
    rw [hP_eq, Finset.sum_singleton] at hq_Psum
    exact hnq_jp hq_Psum
  rcases hex_jp2 with ⟨j_p2, hj_p2, hne_p2⟩
  have hj_p2_I : j_p2 ∈ I_pos := (Finset.mem_filter.mp hj_p2).1
  have hnq_jp2 : ¬ (q ∣ A j_p2) := (Finset.mem_filter.mp hj_p2).2
  have hne_p2_q : j_p2 ≠ j_q := fun h ↦ hnq_jp2 (h ▸ hq_jq)
  let S : Finset α := {j_p, j_q}
  have hS_sub : S ⊆ I_pos := by
    intro x hx
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have hS_ne_I : S ≠ I_pos := by
    intro heq
    have : j_p2 ∈ S := heq ▸ hj_p2_I
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with h | h
    · exact hne_p2 h
    · exact hne_p2_q h
  have hS_sum : (∑ j ∈ S, A j) = A j_p + A j_q := Finset.sum_pair hjp_ne_jq
  have hnp_S : ¬ (p ∣ ∑ j ∈ S, A j) := by
    rw [hS_sum]
    intro hdvd
    have : p ∣ ((A j_p + A j_q) - A j_p) := dvd_sub hdvd hp_jp
    rw [add_sub_cancel_left] at this
    exact hnp_jq this
  have hnq_S : ¬ (q ∣ ∑ j ∈ S, A j) := by
    rw [hS_sum]
    intro hdvd
    have : q ∣ ((A j_p + A j_q) - A j_q) := dvd_sub hdvd hq_jq
    rw [add_sub_cancel_right] at this
    exact hnq_jp this
  exact hnq_S (h_all S hS_sub ⟨j_p, by simp [S]⟩ hS_ne_I hnp_S)

end TruthMines.LonelyRunnerCodimensionThree
