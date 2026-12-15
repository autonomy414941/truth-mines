import TruthMines.AbsolutePPTSeparability.CurvedBoundaryStates

/-!
# Hyperplane Escape from `conv(P_{m,n} ∪ BALL_{m,n})` Across All Dimensions `2 ≤ m ≤ n`

Proves that the full-rank rational curved determinantal APPT boundary spectrum
`curvedOrderedTuple (m * n) 1 (1 / 4) = (8, 4, ..., 4, 1) / (4mn + 1)` lies strictly outside all
previously known general-dimension sufficient conditions for `ASEP_{m,n}` — including the **entire
convex hull** `conv(P_{m,n} ∪ BALL_{m,n})` of the Ahiable–Kothakonda–Winter / Tran inscribed linear
polytope (`C_m(x) ≥ 0`) and the Gurvits–Barnum Frobenius ball (`(mn - 1) ∑ x_k^2 ≤ 1`), as well as
Arunachalam–Johnston–Russo's rank-deficient region (`λ_{mn} = 0`).
-/

set_option autoImplicit false

open scoped BigOperators

namespace TruthMines.AbsolutePPTSeparability

/-- Ordered `N`-tuple version of the curved determinantal boundary spectrum (`4 ≤ N`, `0 < b`,
`0 ≤ δ ≤ b`), sorted in nonincreasing order `(b + 2√(bδ), b, ..., b, δ) / Z`. -/
noncomputable def curvedOrderedTuple (N : ℕ) (b δ : ℝ) (k : Fin N) : ℝ :=
  let Z := ((N : ℝ) - 1) * b + 2 * Real.sqrt (b * δ) + δ
  (if k.1 = 0 then b + 2 * Real.sqrt (b * δ)
   else if k.1 = N - 1 then δ
   else b) / Z

/-- Ahiable–Kothakonda–Winter (Theorem 6.2) / Anh T. Tran (`arXiv:2611.01492`, Theorem C)
inscribed linear polytope functional on ordered spectra `x : Fin (m * n) → ℝ` (`2 ≤ m ≤ n`). -/
def inscribedPolytopeFunctional {m n : ℕ} (hm : 2 ≤ m) (hmn : m ≤ n)
    (x : Fin (m * n) → ℝ) : ℝ :=
  have h2m : 2 * m ≤ m * n :=
    le_trans (Nat.mul_le_mul_right m hm) (Nat.mul_le_mul_left m hmn)
  2 * x ⟨m * n - 1, by omega⟩ +
    (∑ j : Fin (m - 1), x ⟨m * n - 2 - j.1, by omega⟩) -
    (∑ j : Fin (m - 1), x ⟨j.1, by omega⟩)

/-- Separating linear functional `L(x) = 2 x_{N - 1} + x_1 - x_0` on `Fin N → ℝ` (`4 ≤ N`). -/
def curvedSeparatingFunctional {N : ℕ} (hN : 4 ≤ N) (x : Fin N → ℝ) : ℝ :=
  2 * x ⟨N - 1, by omega⟩ + x ⟨1, by omega⟩ - x ⟨0, by omega⟩

/-- Gurvits–Barnum separable Frobenius ball `(N - 1) ∑ x_k^2 ≤ (∑ x_k)^2`. -/
def InGurvitsBarnumBall {N : ℕ} (x : Fin N → ℝ) : Prop :=
  ((N : ℝ) - 1) * (∑ k : Fin N, (x k) ^ 2) ≤ (∑ k : Fin N, x k) ^ 2

private theorem curvedSeparating_ge_of_polytope {m n : ℕ} (hm : 2 ≤ m) (hmn : m ≤ n)
    {x : Fin (m * n) → ℝ} (hx_anti : Antitone x)
    (hx_poly : 0 ≤ inscribedPolytopeFunctional hm hmn x) :
    0 ≤ curvedSeparatingFunctional (Nat.mul_le_mul hm (le_trans hm hmn)) x := by
  have h2m : 2 * m ≤ m * n :=
    le_trans (Nat.mul_le_mul_right m hm) (Nat.mul_le_mul_left m hmn)
  have hdiff : inscribedPolytopeFunctional hm hmn x ≤
      curvedSeparatingFunctional (Nat.mul_le_mul hm (le_trans hm hmn)) x := by
    unfold inscribedPolytopeFunctional curvedSeparatingFunctional
    dsimp only
    let e : Fin (m - 1) ≃ Fin ((m - 2) + 1) := finCongr (by omega)
    have hhi_split : (∑ j : Fin (m - 1), x ⟨j.1, by omega⟩) =
        x ⟨0, by omega⟩ + ∑ i : Fin (m - 2), x ⟨i.1 + 1, by omega⟩ := by
      rw [← Equiv.sum_comp e.symm, Fin.sum_univ_succ]
      rfl
    have hlo_le : (∑ j : Fin (m - 1), x ⟨m * n - 2 - j.1, by omega⟩) ≤
        x ⟨1, by omega⟩ + ∑ i : Fin (m - 2), x ⟨i.1 + 1, by omega⟩ := by
      rw [← Equiv.sum_comp e.symm, Fin.sum_univ_succ]
      have hhead : x ⟨m * n - 2 - 0, by omega⟩ ≤ x ⟨1, by omega⟩ :=
        hx_anti (show (1 : ℕ) ≤ m * n - 2 - 0 by omega)
      have htail : (∑ i : Fin (m - 2), x ⟨m * n - 2 - (i.1 + 1), by omega⟩) ≤
          ∑ i : Fin (m - 2), x ⟨i.1 + 1, by omega⟩ :=
        Finset.sum_le_sum fun i _ => hx_anti
          (show i.1 + 1 ≤ m * n - 2 - (i.1 + 1) by have := i.isLt; omega)
      exact add_le_add hhead htail
    linarith
  linarith

private theorem curvedSeparating_gt_of_ball {N : ℕ} (hN : 4 ≤ N)
    {y : Fin N → ℝ} (hy_anti : Antitone y) (hy_sum : (∑ k : Fin N, y k) = 1)
    (hy_ball : InGurvitsBarnumBall y) :
    -((2 : ℝ) / (4 * (N : ℝ) + 1)) < curvedSeparatingFunctional hN y := by
  have hNR : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  let k0 : Fin N := ⟨0, by omega⟩
  let k1 : Fin N := ⟨1, by omega⟩
  let klast : Fin N := ⟨N - 1, by omega⟩
  have hk0_last : k0 ≠ klast := by
    intro h; have := congrArg Fin.val h; dsimp [k0, klast] at this; omega
  let S_mid : Finset (Fin N) := (Finset.univ.erase k0).erase klast
  have hmem_l : klast ∈ (Finset.univ : Finset (Fin N)).erase k0 :=
    Finset.mem_erase.mpr ⟨hk0_last.symm, Finset.mem_univ _⟩
  have hcard_mid : (S_mid.card : ℝ) = (N : ℝ) - 2 := by
    dsimp [S_mid]
    rw [Finset.card_erase_of_mem hmem_l, Finset.card_erase_of_mem (Finset.mem_univ k0),
      Finset.card_univ, Fintype.card_fin]
    have hN2 : 2 ≤ N := by omega
    rw [Nat.sub_sub, Nat.cast_sub hN2]; norm_num
  have hsum_mid : (∑ k ∈ S_mid, y k) = 1 - y k0 - y klast := by
    have h1 := Finset.add_sum_erase ((Finset.univ : Finset (Fin N)).erase k0) y hmem_l
    have h2 := Finset.add_sum_erase (Finset.univ : Finset (Fin N)) y (Finset.mem_univ k0)
    dsimp [S_mid]; linarith [hy_sum]
  have hmid_avg : (1 - y k0 - y klast) / ((N : ℝ) - 2) ≤ y k1 := by
    have hrest_le : (∑ k ∈ S_mid, y k) ≤ ((N : ℝ) - 2) * y k1 := by
      calc (∑ k ∈ S_mid, y k) ≤ ∑ _k ∈ S_mid, y k1 := by
            refine Finset.sum_le_sum fun k hk => hy_anti ?_
            have hk_ne_0 : k ≠ k0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
            have : k.1 ≠ 0 := fun h => hk_ne_0 (Fin.ext h)
            show (1 : ℕ) ≤ k.1; omega
        _ = (S_mid.card : ℝ) * y k1 := by simp [Finset.sum_const, nsmul_eq_mul]
        _ = ((N : ℝ) - 2) * y k1 := by rw [hcard_mid]
    rw [hsum_mid] at hrest_le
    exact (div_le_iff₀ (by linarith)).mpr (by linarith)
  have hsq_lower :
      (y k0) ^ 2 + (y klast) ^ 2 + (1 - y k0 - y klast) ^ 2 / ((N : ℝ) - 2) ≤
        ∑ k : Fin N, (y k) ^ 2 := by
    have hsplit : (∑ k : Fin N, (y k) ^ 2) =
        (y k0) ^ 2 + (y klast) ^ 2 + ∑ k ∈ S_mid, (y k) ^ 2 := by
      have h1 := Finset.add_sum_erase ((Finset.univ : Finset (Fin N)).erase k0)
        (fun k => (y k) ^ 2) hmem_l
      have h2 := Finset.add_sum_erase (Finset.univ : Finset (Fin N))
        (fun k => (y k) ^ 2) (Finset.mem_univ k0)
      dsimp [S_mid]; linarith
    let μ : ℝ := (1 - y k0 - y klast) / ((N : ℝ) - 2)
    have hvar : 0 ≤ ∑ k ∈ S_mid, (y k - μ) ^ 2 := Finset.sum_nonneg fun k _ => sq_nonneg _
    have hvar_exp : (∑ k ∈ S_mid, (y k - μ) ^ 2) =
        (∑ k ∈ S_mid, (y k) ^ 2) - (1 - y k0 - y klast) ^ 2 / ((N : ℝ) - 2) := by
      have h1 : (∑ k ∈ S_mid, (y k - μ) ^ 2) =
          (∑ k ∈ S_mid, (y k) ^ 2) - 2 * μ * (∑ k ∈ S_mid, y k) + (S_mid.card : ℝ) * μ ^ 2 := by
        trans (∑ k ∈ S_mid, (y k) ^ 2) - (∑ k ∈ S_mid, 2 * μ * y k) + ∑ _k ∈ S_mid, μ ^ 2
        · simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k _ => by ring
        · rw [← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
      rw [h1, hsum_mid, hcard_mid]
      dsimp [μ]
      have : ((N : ℝ) - 2) ≠ 0 := by linarith
      field_simp; ring
    linarith
  unfold InGurvitsBarnumBall at hy_ball
  rw [hy_sum, one_pow] at hy_ball
  have hN2_pos : 0 < (N : ℝ) - 2 := by linarith
  have hQ : ((N : ℝ) - 1) *
      (((N : ℝ) - 2) * ((y k0) ^ 2 + (y klast) ^ 2) + (1 - y k0 - y klast) ^ 2) ≤
      (N : ℝ) - 2 := by
    have hball_2d : ((N : ℝ) - 1) *
        ((y k0) ^ 2 + (y klast) ^ 2 + (1 - y k0 - y klast) ^ 2 / ((N : ℝ) - 2)) ≤ 1 :=
      le_trans (mul_le_mul_of_nonneg_left hsq_lower (by linarith)) hy_ball
    have h1 := mul_le_mul_of_nonneg_left hball_2d hN2_pos.le
    have h2 : ((N : ℝ) - 2) * (((N : ℝ) - 1) *
        ((y k0) ^ 2 + (y klast) ^ 2 + (1 - y k0 - y klast) ^ 2 / ((N : ℝ) - 2))) =
        ((N : ℝ) - 1) *
          (((N : ℝ) - 2) * ((y k0) ^ 2 + (y klast) ^ 2) + (1 - y k0 - y klast) ^ 2) := by
      have : ((N : ℝ) - 2) ≠ 0 := hN2_pos.ne'
      field_simp
    linarith
  by_contra hnot
  push Not at hnot
  have hF_le : 2 * y klast + (1 - y k0 - y klast) / ((N : ℝ) - 2) - y k0 ≤
      -((2 : ℝ) / (4 * (N : ℝ) + 1)) := by
    unfold curvedSeparatingFunctional at hnot
    change 2 * y klast + y k1 - y k0 ≤ _ at hnot
    linarith
  let u0 : ℝ := y k0 - 1 / (N : ℝ)
  let ul : ℝ := y klast - 1 / (N : ℝ)
  have hN_ne : (N : ℝ) ≠ 0 := by linarith
  have h4N1_pos : 0 < 4 * (N : ℝ) + 1 := by linarith
  have hQ_u : (N : ℝ) * ((N : ℝ) - 1) * (((N : ℝ) - 1) * (u0 ^ 2 + ul ^ 2) + 2 * u0 * ul) ≤
      (N : ℝ) - 2 := by
    have hid : (N : ℝ) * (((N : ℝ) - 1) *
        (((N : ℝ) - 2) * ((y k0) ^ 2 + (y klast) ^ 2) + (1 - y k0 - y klast) ^ 2) -
          ((N : ℝ) - 2)) =
        (N : ℝ) * ((N : ℝ) - 1) * (((N : ℝ) - 1) * (u0 ^ 2 + ul ^ 2) + 2 * u0 * ul) -
          ((N : ℝ) - 2) := by
      dsimp [u0, ul]; field_simp; ring
    have h1 : (N : ℝ) * (((N : ℝ) - 1) *
        (((N : ℝ) - 2) * ((y k0) ^ 2 + (y klast) ^ 2) + (1 - y k0 - y klast) ^ 2) -
          ((N : ℝ) - 2)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
    linarith
  let A : ℝ := (N : ℝ) * (4 * (N : ℝ) + 1) * ((2 * (N : ℝ) - 5) * ul - ((N : ℝ) - 1) * u0)
  let B : ℝ := (10 * (N : ℝ) + 2) * ((N : ℝ) - 2)
  have hAB : A + B ≤ 0 := by
    have hid : A + B =
        ((N : ℝ) - 2) * (N : ℝ) * (4 * (N : ℝ) + 1) *
          (2 * y klast + (1 - y k0 - y klast) / ((N : ℝ) - 2) - y k0 +
            (2 : ℝ) / (4 * (N : ℝ) + 1)) := by
      dsimp [A, B, u0, ul]
      have : ((N : ℝ) - 2) ≠ 0 := hN2_pos.ne'
      have : (4 * (N : ℝ) + 1) ≠ 0 := h4N1_pos.ne'
      field_simp; ring
    rw [hid]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
  have hB_pos : 0 < B := by dsimp [B]; positivity
  have hB_le_A : B ^ 2 ≤ A ^ 2 := by nlinarith
  have hCS_id :
      ((5 * (N : ℝ) - 8) * ((N : ℝ) - 1)) *
        (((N : ℝ) - 1) * (u0 ^ 2 + ul ^ 2) + 2 * u0 * ul) -
      (N : ℝ) * ((2 * (N : ℝ) - 5) * ul - ((N : ℝ) - 1) * u0) ^ 2 =
      ((N : ℝ) - 2) * (((N : ℝ) + 2) * ul + 2 * ((N : ℝ) - 1) * u0) ^ 2 := by
    ring
  have hA_le : A ^ 2 ≤ (5 * (N : ℝ) - 8) * ((N : ℝ) - 2) * (4 * (N : ℝ) + 1) ^ 2 := by
    have h1 : (N : ℝ) ^ 2 * ((2 * (N : ℝ) - 5) * ul - ((N : ℝ) - 1) * u0) ^ 2 ≤
        (5 * (N : ℝ) - 8) * ((N : ℝ) - 2) := by
      have hnn : 0 ≤ ((N : ℝ) - 2) * (((N : ℝ) + 2) * ul + 2 * ((N : ℝ) - 1) * u0) ^ 2 :=
        mul_nonneg hN2_pos.le (sq_nonneg _)
      have h2 : (N : ℝ) * ((2 * (N : ℝ) - 5) * ul - ((N : ℝ) - 1) * u0) ^ 2 ≤
          ((5 * (N : ℝ) - 8) * ((N : ℝ) - 1)) *
            (((N : ℝ) - 1) * (u0 ^ 2 + ul ^ 2) + 2 * u0 * ul) := by linarith
      have h3 := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ N by linarith)
      have h4 := mul_le_mul_of_nonneg_left hQ_u (show (0 : ℝ) ≤ 5 * (N : ℝ) - 8 by linarith)
      linarith [show (N : ℝ) * (((5 * (N : ℝ) - 8) * ((N : ℝ) - 1)) *
          (((N : ℝ) - 1) * (u0 ^ 2 + ul ^ 2) + 2 * u0 * ul)) =
        (5 * (N : ℝ) - 8) * ((N : ℝ) * ((N : ℝ) - 1) *
          (((N : ℝ) - 1) * (u0 ^ 2 + ul ^ 2) + 2 * u0 * ul)) by ring,
        show (N : ℝ) * ((N : ℝ) * ((2 * (N : ℝ) - 5) * ul - ((N : ℝ) - 1) * u0) ^ 2) =
          (N : ℝ) ^ 2 * ((2 * (N : ℝ) - 5) * ul - ((N : ℝ) - 1) * u0) ^ 2 by ring]
    have h5 := mul_le_mul_of_nonneg_right h1 (sq_nonneg (4 * (N : ℝ) + 1))
    calc A ^ 2 = ((N : ℝ) ^ 2 * ((2 * (N : ℝ) - 5) * ul - ((N : ℝ) - 1) * u0) ^ 2) *
            (4 * (N : ℝ) + 1) ^ 2 := by dsimp [A]; ring
      _ ≤ (5 * (N : ℝ) - 8) * ((N : ℝ) - 2) * (4 * (N : ℝ) + 1) ^ 2 := h5
  have hgap : 0 < B ^ 2 - (5 * (N : ℝ) - 8) * ((N : ℝ) - 2) * (4 * (N : ℝ) + 1) ^ 2 := by
    have hpoly : B ^ 2 - (5 * (N : ℝ) - 8) * ((N : ℝ) - 2) * (4 * (N : ℝ) + 1) ^ 2 =
        ((N : ℝ) - 2) * (N : ℝ) *
          (20 * ((N : ℝ) - 4) ^ 2 + 88 * ((N : ℝ) - 4) + 15) := by
      dsimp [B]; ring
    rw [hpoly]
    have hsub4 : 0 ≤ (N : ℝ) - 4 := by linarith
    have hpos1 : 0 < ((N : ℝ) - 2) * (N : ℝ) := by positivity
    have hpos2 : 0 < 20 * ((N : ℝ) - 4) ^ 2 + 88 * ((N : ℝ) - 4) + 15 := by positivity
    exact mul_pos hpos1 hpos2
  linarith

/-- **Hyperplane Separation from `conv(P_{m,n} ∪ BALL_{m,n})` Across All Dimensions `2 ≤ m ≤ n`**:
the full-rank rational curved APPT boundary spectrum `curvedOrderedTuple (m * n) 1 (1 / 4)`
strictly violates the Gurvits–Barnum Frobenius ball, strictly violates Tran's inscribed linear
polytope `inscribedPolytopeFunctional`, and is separated by `curvedSeparatingFunctional` from
every convex combination `θ • x + (1 - θ) • y` (`0 ≤ θ ≤ 1`) of any ordered polytope spectrum `x`
and any ordered Gurvits–Barnum ball spectrum `y`. -/
theorem curvedQuarter_escapes_convexHull {m n : ℕ} (hm : 2 ≤ m) (hmn : m ≤ n) :
    let N := m * n
    (∀ k : Fin N, 0 < curvedOrderedTuple N 1 (1 / 4) k) ∧
    ¬ InGurvitsBarnumBall (curvedOrderedTuple N 1 (1 / 4)) ∧
    inscribedPolytopeFunctional hm hmn (curvedOrderedTuple N 1 (1 / 4)) < 0 ∧
    ∀ (x y : Fin N → ℝ) (θ : ℝ),
      0 ≤ θ → θ ≤ 1 →
      Antitone x → 0 ≤ inscribedPolytopeFunctional hm hmn x →
      Antitone y → (∑ k : Fin N, y k) = 1 → InGurvitsBarnumBall y →
      curvedOrderedTuple N 1 (1 / 4) ≠ fun k => θ * x k + (1 - θ) * y k := by
  intro N
  have hN : 4 ≤ N := Nat.mul_le_mul hm (le_trans hm hmn)
  have hNR : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hsqrt_quarter : Real.sqrt ((1 : ℝ) * (1 / 4)) = (1 : ℝ) / 2 := by
    have : (1 : ℝ) * (1 / 4) = ((1 : ℝ) / 2) ^ 2 := by norm_num
    rw [this, Real.sqrt_sq (by norm_num)]
  let Z : ℝ := (N : ℝ) + 1 / 4
  have hZ_eq : ((N : ℝ) - 1) * 1 + 2 * Real.sqrt (1 * (1 / 4)) + 1 / 4 = Z := by
    rw [hsqrt_quarter]; dsimp [Z]; ring
  have hZ_pos : 0 < Z := by dsimp [Z]; linarith
  have htuple : ∀ k : Fin N, curvedOrderedTuple N 1 (1 / 4) k =
      (if k.1 = 0 then (2 : ℝ) else if k.1 = N - 1 then (1 : ℝ) / 4 else 1) / Z := by
    intro k
    unfold curvedOrderedTuple
    dsimp only
    rw [hZ_eq, hsqrt_quarter]
    congr 1
    split_ifs <;> norm_num
  have hfull : ∀ k : Fin N, 0 < curvedOrderedTuple N 1 (1 / 4) k := by
    intro k; rw [htuple k]; apply div_pos _ hZ_pos; split_ifs <;> norm_num
  let k0 : Fin N := ⟨0, by omega⟩
  let klast : Fin N := ⟨N - 1, by omega⟩
  have hk0_last : k0 ≠ klast := by
    intro h; have := congrArg Fin.val h; dsimp [k0, klast] at this; omega
  have hnot_ball : ¬ InGurvitsBarnumBall (curvedOrderedTuple N 1 (1 / 4)) := by
    unfold InGurvitsBarnumBall
    have hpt1 : ∀ k : Fin N, curvedOrderedTuple N 1 (1 / 4) k =
        (1 + (if k = k0 then (1 : ℝ) else 0) - (if k = klast then (3 : ℝ) / 4 else 0)) / Z := by
      intro k
      rw [htuple k]
      congr 1
      by_cases h0 : k = k0
      · subst h0; simp [k0, hk0_last]; norm_num
      · have h0v : k.1 ≠ 0 := fun h => h0 (Fin.ext h)
        by_cases hl : k = klast
        · subst hl; simp [klast, h0, h0v]; norm_num
        · have hlv : k.1 ≠ N - 1 := fun h => hl (Fin.ext h)
          simp [h0, h0v, hl, hlv]
    have hpt2 : ∀ k : Fin N, (curvedOrderedTuple N 1 (1 / 4) k) ^ 2 =
        (1 + (if k = k0 then (3 : ℝ) else 0) - (if k = klast then (15 : ℝ) / 16 else 0)) /
          Z ^ 2 := by
      intro k
      rw [htuple k, div_pow]
      congr 1
      by_cases h0 : k = k0
      · subst h0; simp [k0, hk0_last]; norm_num
      · have h0v : k.1 ≠ 0 := fun h => h0 (Fin.ext h)
        by_cases hl : k = klast
        · subst hl; simp [klast, h0, h0v]; norm_num
        · have hlv : k.1 ≠ N - 1 := fun h => hl (Fin.ext h)
          simp [h0, h0v, hl, hlv]
    have hs1 : (∑ k : Fin N, curvedOrderedTuple N 1 (1 / 4) k) = 1 := by
      simp_rw [hpt1, ← Finset.sum_div]
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte]
      have : (N : ℝ) * 1 + 1 - 3 / 4 = Z := by dsimp [Z]; ring
      rw [this, div_self hZ_pos.ne']
    have hs2 : (∑ k : Fin N, (curvedOrderedTuple N 1 (1 / 4) k) ^ 2) =
        ((N : ℝ) + 33 / 16) / Z ^ 2 := by
      simp_rw [hpt2, ← Finset.sum_div]
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte]
      congr 1; ring
    rw [hs1, hs2]
    intro hle
    have hZ2_pos : 0 < Z ^ 2 := sq_pos_of_pos hZ_pos
    have hmul : ((N : ℝ) - 1) * ((N : ℝ) + 33 / 16) ≤ Z ^ 2 := by
      have h1 : (((N : ℝ) - 1) * ((N : ℝ) + 33 / 16)) / Z ^ 2 ≤ 1 := by
        calc (((N : ℝ) - 1) * ((N : ℝ) + 33 / 16)) / Z ^ 2
            = ((N : ℝ) - 1) * (((N : ℝ) + 33 / 16) / Z ^ 2) := mul_div_assoc _ _ _
          _ ≤ 1 ^ 2 := hle
          _ = 1 := one_pow 2
      have h2 := (div_le_iff₀ hZ2_pos).mp h1
      linarith
    dsimp [Z] at hmul
    nlinarith
  have hm_sub_pos : 1 ≤ m - 1 := by omega
  have h2m_le : 2 * m ≤ N :=
    le_trans (Nat.mul_le_mul_right m hm) (Nat.mul_le_mul_left m hmn)
  have hpoly_neg : inscribedPolytopeFunctional hm hmn (curvedOrderedTuple N 1 (1 / 4)) < 0 := by
    unfold inscribedPolytopeFunctional
    dsimp only
    have hmid_lo : (∑ j : Fin (m - 1),
        curvedOrderedTuple N 1 (1 / 4) ⟨N - 2 - j.1, by omega⟩) =
        ((m - 1 : ℕ) : ℝ) * (1 / Z) := by
      have hval : ∀ j : Fin (m - 1),
          curvedOrderedTuple N 1 (1 / 4) ⟨N - 2 - j.1, by omega⟩ = 1 / Z := by
        intro j
        rw [htuple]
        have := j.isLt
        have hne0 : N - 2 - j.1 ≠ 0 := by omega
        have hnel : N - 2 - j.1 ≠ N - 1 := by omega
        simp [hne0, hnel]
      simp_rw [hval, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hmid_hi : (∑ j : Fin (m - 1),
        curvedOrderedTuple N 1 (1 / 4) ⟨j.1, by omega⟩) =
        (((m - 1 : ℕ) : ℝ) + 1) * (1 / Z) := by
      have hval : ∀ j : Fin (m - 1),
          curvedOrderedTuple N 1 (1 / 4) ⟨j.1, by omega⟩ =
            (1 + if j = ⟨0, hm_sub_pos⟩ then (1 : ℝ) else 0) / Z := by
        intro j
        rw [htuple]
        congr 1
        have := j.isLt
        have hnel : j.1 ≠ N - 1 := by omega
        by_cases hj0 : j.1 = 0
        · have hjeq : j = ⟨0, hm_sub_pos⟩ := Fin.ext hj0
          simp [hjeq]; norm_num
        · have hjne : j ≠ ⟨0, hm_sub_pos⟩ := fun h => hj0 (congrArg Fin.val h)
          simp [hj0, hnel, hjne]
      simp_rw [hval, ← Finset.sum_div]
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      ring
    have hlast_val : curvedOrderedTuple N 1 (1 / 4) ⟨N - 1, by omega⟩ = ((1 : ℝ) / 4) / Z := by
      rw [htuple]
      have hne0 : N - 1 ≠ 0 := by omega
      change (if N - 1 = 0 then (2 : ℝ) else if N - 1 = N - 1 then (1 : ℝ) / 4 else 1) / Z = _
      simp [hne0]
    change 2 * curvedOrderedTuple N 1 (1 / 4) ⟨N - 1, by omega⟩ +
        (∑ j : Fin (m - 1), curvedOrderedTuple N 1 (1 / 4) ⟨N - 2 - j.1, by omega⟩) -
        (∑ j : Fin (m - 1), curvedOrderedTuple N 1 (1 / 4) ⟨j.1, by omega⟩) < 0
    rw [hlast_val, hmid_lo, hmid_hi]
    have hcalc : 2 * (((1 : ℝ) / 4) / Z) + ((m - 1 : ℕ) : ℝ) * (1 / Z) -
        (((m - 1 : ℕ) : ℝ) + 1) * (1 / Z) = -((1 : ℝ) / (2 * Z)) := by ring
    rw [hcalc]
    have : 0 < (1 : ℝ) / (2 * Z) := div_pos one_pos (by positivity)
    linarith
  refine ⟨hfull, hnot_ball, hpoly_neg, ?_⟩
  intro x y θ hθ0 hθ1 hx_anti hx_poly hy_anti hy_sum hy_ball heq
  have hL_poly : 0 ≤ curvedSeparatingFunctional hN x :=
    curvedSeparating_ge_of_polytope hm hmn hx_anti hx_poly
  have hL_ball : -((2 : ℝ) / (4 * (N : ℝ) + 1)) < curvedSeparatingFunctional hN y :=
    curvedSeparating_gt_of_ball hN hy_anti hy_sum hy_ball
  have hL_curv : curvedSeparatingFunctional hN (curvedOrderedTuple N 1 (1 / 4)) =
      -((2 : ℝ) / (4 * (N : ℝ) + 1)) := by
    unfold curvedSeparatingFunctional
    have h0v : curvedOrderedTuple N 1 (1 / 4) ⟨0, by omega⟩ = 2 / Z := by
      rw [htuple]; change (if (0 : ℕ) = 0 then _ else _) / Z = _; simp
    have h1v : curvedOrderedTuple N 1 (1 / 4) ⟨1, by omega⟩ = 1 / Z := by
      rw [htuple]
      have h1l : (1 : ℕ) ≠ N - 1 := by omega
      change (if (1 : ℕ) = 0 then (2 : ℝ) else if (1 : ℕ) = N - 1 then 1 / 4 else 1) / Z = _
      simp [h1l]
    have hlv : curvedOrderedTuple N 1 (1 / 4) ⟨N - 1, by omega⟩ = ((1 : ℝ) / 4) / Z := by
      rw [htuple]
      have hl0 : N - 1 ≠ 0 := by omega
      change (if N - 1 = 0 then (2 : ℝ) else if N - 1 = N - 1 then (1 : ℝ) / 4 else 1) / Z = _
      simp [hl0]
    rw [h0v, h1v, hlv]
    dsimp [Z]
    have : (4 * (N : ℝ) + 1) ≠ 0 := by linarith
    have : ((N : ℝ) + 1 / 4) ≠ 0 := hZ_pos.ne'
    field_simp; ring
  have hL_comb : curvedSeparatingFunctional hN (fun k => θ * x k + (1 - θ) * y k) =
      θ * curvedSeparatingFunctional hN x + (1 - θ) * curvedSeparatingFunctional hN y := by
    unfold curvedSeparatingFunctional; ring
  have hcurv_eq := congrArg (curvedSeparatingFunctional hN) heq
  rw [hL_curv, hL_comb] at hcurv_eq
  by_cases hθ_one : θ = 1
  · subst hθ_one
    have : 0 < (2 : ℝ) / (4 * (N : ℝ) + 1) := by positivity
    linarith
  · have h1mθ : 0 < 1 - θ := sub_pos.mpr (lt_of_le_of_ne hθ1 hθ_one)
    have hterm1 : 0 ≤ θ * curvedSeparatingFunctional hN x := mul_nonneg hθ0 hL_poly
    have hterm2 : (1 - θ) * (-((2 : ℝ) / (4 * (N : ℝ) + 1))) <
        (1 - θ) * curvedSeparatingFunctional hN y :=
      mul_lt_mul_of_pos_left hL_ball h1mθ
    have hneg_c : -((2 : ℝ) / (4 * (N : ℝ) + 1)) ≤
        (1 - θ) * (-((2 : ℝ) / (4 * (N : ℝ) + 1))) := by
      have : 0 < (2 : ℝ) / (4 * (N : ℝ) + 1) := by positivity
      nlinarith
    linarith

end TruthMines.AbsolutePPTSeparability
