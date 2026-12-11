import TruthMines.RamanujanTauPrimeValuesAndAbcBounds.SharpAbcLayerExponentsAndTheoremOneUpgrade

/-!
# Unconditional `Ω(X^{13/22})` and `Ω(X^{6/11})` Hyperelliptic Lattice Barriers

In `Lemma 11` and `Lemma 12` of Angdinata, Chen, Ono et al. (`arXiv:2603.29970v3`), the first two
even prime-power layers `S_1(X)` (`τ(p^2)`) and `S_2(X)` (`τ(p^4)`) are relaxed to all integer
points near the hyperelliptic curves `y^2 = x^{11} ± ℓ` and `u^2 = 5 x^{22} ± 4 ℓ`:
`N_2(X) := #{(x, y) ∈ ℤ_{≥ 1} × ℤ : 1 ≤ |x^{11} - y^2| ≤ X}` and
`N_4(X) := #{(x, u) ∈ ℤ_{≥ 1} × ℤ : 1 ≤ |5 x^{22} - u^2| ≤ 4 X}`.

This module proves unconditionally that both lattice relaxations saturate their upper bounds:
1. **`first_hyperelliptic_box_lower_at_pow`**: for every `m ≥ 1`, `N_2(m^{22})` contains at least
   `m^{13} = (m^{22})^{13/22}` integer points in `[1, m^2] × [0, m^{11}]`, so `N_2(X)` cannot satisfy
   `O(X^θ)` for any `θ < 13/22`.
2. **`second_hyperelliptic_box_lower_at_pow`**: using `5 x^{22} ≠ u^2` for all `x ≥ 1`, for every
   `m ≥ 1`, `N_4(2 m^{22})` contains at least `4 m^{12} + m > 4 m^{12}` integer points in
   `[1, m] × [-2 m^{11}, 2 m^{11}]`, so `N_4(X)` cannot satisfy `O(X^θ)` for any `θ < 6/11`.
3. **`first_lattice_relaxation_blocks_theorem_one_upgrade`**: any method factoring through
   `S_1(X) ≤ A_2(X) ≤ N_2(X)` is unconditionally blocked above `X^{13/22}` and cannot reach our
   upgraded `O(X^{1/2} log X)` bound (`1/2 < 13/22`).
-/

set_option autoImplicit false

open scoped BigOperators

namespace TruthMines.RamanujanTauPrimeValuesAndAbcBounds

/-! ## Hyperelliptic lattice point sets and parameter-free finite boxes -/

/-- Full lattice set `{(x, y) ∈ ℕ × ℤ : 1 ≤ x ∧ 1 ≤ |x^{11} - y^2| ≤ X}` (`N_2(X)` of `Lemma 11`). -/
def firstHyperellipticLatticeSet (X : ℝ) : Set (ℕ × ℤ) :=
  {p | 1 ≤ p.1 ∧ 1 ≤ |(p.1 : ℤ) ^ 11 - p.2 ^ 2| ∧
    (|(p.1 : ℤ) ^ 11 - p.2 ^ 2| : ℝ) ≤ X}

/-- Full lattice set `{(x, u) ∈ ℕ × ℤ : 1 ≤ x ∧ 1 ≤ |5 x^{22} - u^2| ≤ 4 X}` (`N_4(X)` of `Lemma 12`). -/
def secondHyperellipticLatticeSet (X : ℝ) : Set (ℕ × ℤ) :=
  {p | 1 ≤ p.1 ∧ 1 ≤ |5 * (p.1 : ℤ) ^ 22 - p.2 ^ 2| ∧
    (|5 * (p.1 : ℤ) ^ 22 - p.2 ^ 2| : ℝ) ≤ 4 * X}

/-- Finite sub-box of `firstHyperellipticLatticeSet X` on `[1, M_x] × [-M_y, M_y]`. -/
noncomputable def firstHyperellipticLowBoxFinset (M_x M_y : ℕ) (X : ℝ) : Finset (ℕ × ℤ) :=
  open Classical in
  ((Finset.Icc 1 M_x) ×ˢ (Finset.Icc (- (M_y : ℤ)) (M_y : ℤ))).filter
    (fun p ↦ 1 ≤ |(p.1 : ℤ) ^ 11 - p.2 ^ 2| ∧ (|(p.1 : ℤ) ^ 11 - p.2 ^ 2| : ℝ) ≤ X)

/-- Finite sub-box of `secondHyperellipticLatticeSet X` on `[1, M_x] × [-M_y, M_y]`. -/
noncomputable def secondHyperellipticLowBoxFinset (M_x M_y : ℕ) (X : ℝ) : Finset (ℕ × ℤ) :=
  open Classical in
  ((Finset.Icc 1 M_x) ×ˢ (Finset.Icc (- (M_y : ℤ)) (M_y : ℤ))).filter
    (fun p ↦ 1 ≤ |5 * (p.1 : ℤ) ^ 22 - p.2 ^ 2| ∧
      (|5 * (p.1 : ℤ) ^ 22 - p.2 ^ 2| : ℝ) ≤ 4 * X)

/-- Parameter-free finite lattice box inside `N_2(X)` (`M_x = M_y = ⌊X⌋₊`). -/
noncomputable def firstHyperellipticBoxFinset (X : ℝ) : Finset (ℕ × ℤ) :=
  firstHyperellipticLowBoxFinset ⌊X⌋₊ ⌊X⌋₊ X

/-- Cardinality of `firstHyperellipticBoxFinset X` (a finite lower bound on `N_2(X)`). -/
noncomputable def firstHyperellipticBoxCount (X : ℝ) : ℕ :=
  (firstHyperellipticBoxFinset X).card

/-- Parameter-free finite lattice box inside `N_4(X)` (`M_x = M_y = ⌊X⌋₊`). -/
noncomputable def secondHyperellipticBoxFinset (X : ℝ) : Finset (ℕ × ℤ) :=
  secondHyperellipticLowBoxFinset ⌊X⌋₊ ⌊X⌋₊ X

/-- Cardinality of `secondHyperellipticBoxFinset X` (a finite lower bound on `N_4(X)`). -/
noncomputable def secondHyperellipticBoxCount (X : ℝ) : ℕ :=
  (secondHyperellipticBoxFinset X).card

/-- Every element of `firstHyperellipticBoxFinset X` belongs to `firstHyperellipticLatticeSet X`. -/
lemma firstHyperellipticBox_subset_latticeSet (X : ℝ) :
    (↑(firstHyperellipticBoxFinset X) : Set (ℕ × ℤ)) ⊆ firstHyperellipticLatticeSet X := by
  classical
  intro p hp
  rw [Finset.mem_coe] at hp
  unfold firstHyperellipticBoxFinset firstHyperellipticLowBoxFinset at hp
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
  exact ⟨hp.1.1.1, hp.2.1, hp.2.2⟩

/-- Every element of `secondHyperellipticBoxFinset X` belongs to `secondHyperellipticLatticeSet X`. -/
lemma secondHyperellipticBox_subset_latticeSet (X : ℝ) :
    (↑(secondHyperellipticBoxFinset X) : Set (ℕ × ℤ)) ⊆ secondHyperellipticLatticeSet X := by
  classical
  intro p hp
  rw [Finset.mem_coe] at hp
  unfold secondHyperellipticBoxFinset secondHyperellipticLowBoxFinset at hp
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
  exact ⟨hp.1.1.1, hp.2.1, hp.2.2⟩

/-! ## Elementary irrationality `5 x^{22} ≠ u^2` for `x ≥ 1` -/

private lemma five_mul_sq_eq_sq_implies_zero :
    ∀ v : ℕ, ∀ w : ℕ, 5 * v ^ 2 = w ^ 2 → v = 0 := by
  intro v
  induction v using Nat.strong_induction_on with
  | h v ih =>
    intro w heq
    by_cases hv0 : v = 0
    · exact hv0
    · exfalso
      have hp5 : Nat.Prime 5 := by decide
      have h5_w2 : 5 ∣ w ^ 2 := ⟨v ^ 2, heq.symm⟩
      rcases hp5.dvd_of_dvd_pow h5_w2 with ⟨w', rfl⟩
      have hv2_eq : v ^ 2 = 5 * w' ^ 2 := by
        have : 5 * v ^ 2 = 5 * (5 * w' ^ 2) := by
          calc
            5 * v ^ 2 = (5 * w') ^ 2 := heq
            _ = 5 * (5 * w' ^ 2) := by ring
        omega
      have h5_v2 : 5 ∣ v ^ 2 := ⟨w' ^ 2, hv2_eq⟩
      rcases hp5.dvd_of_dvd_pow h5_v2 with ⟨v', hv'⟩
      have hv'_lt : v' < v := by omega
      have hdesc : 5 * v' ^ 2 = w' ^ 2 := by
        rw [hv'] at hv2_eq
        have : 25 * v' ^ 2 = 5 * w' ^ 2 := by linarith
        omega
      have hv'0 : v' = 0 := ih v' hv'_lt w' hdesc
      omega

/-- For every `x ≥ 1` and every `u : ℤ`, `5 x^{22} ≠ u^2`, so `1 ≤ |5 x^{22} - u^2|`. -/
theorem five_mul_even_pow_ne_sq {x : ℕ} (hx : 1 ≤ x) (u : ℤ) :
    5 * (x : ℤ) ^ 22 ≠ u ^ 2 := by
  intro heq
  have hu_int : 5 * ((x ^ 11 : ℕ) : ℤ) ^ 2 = ((u.natAbs : ℤ) ^ 2) := by
    rw [Int.natAbs_sq]
    push_cast
    calc
      5 * ((x : ℤ) ^ 11) ^ 2 = 5 * (x : ℤ) ^ 22 := by ring
      _ = u ^ 2 := heq
  have hu_nat : 5 * (x ^ 11) ^ 2 = (u.natAbs) ^ 2 := by exact_mod_cast hu_int
  have hx11_zero := five_mul_sq_eq_sq_implies_zero (x ^ 11) u.natAbs hu_nat
  have hx11_pos : 1 ≤ x ^ 11 := Nat.one_le_pow 11 x (by omega)
  omega

/-! ## Unconditional `m^{13}` and `4 m^{12} + m` lower bounds along `X = m^{22}` and `X = 2 m^{22}` -/

/-- **Unconditional `m^{13}` Lower Bound on `N_2(m^{22})`**:
For every `m ≥ 1`, `firstHyperellipticBoxCount ((m : ℝ)^{22}) ≥ m^{13}`. -/
theorem first_hyperelliptic_box_lower_at_pow (m : ℕ) (hm : 1 ≤ m) :
    m ^ 13 ≤ firstHyperellipticBoxCount ((m : ℝ) ^ (22 : ℕ)) := by
  classical
  set X : ℝ := (m : ℝ) ^ (22 : ℕ)
  have hfloor : ⌊X⌋₊ = m ^ 22 := by
    have hcast : X = ((m ^ 22 : ℕ) : ℝ) := by dsimp [X]; push_cast; rfl
    rw [hcast, Nat.floor_natCast]
  -- Build `[1, m^2]` fibered by non-negative `y ∈ [0, m^{11}]` with `y^2 ≠ x^{11}`.
  let fiber : ℕ → Finset ℤ := fun x ↦
    (Finset.Icc (0 : ℤ) ((m ^ 11 : ℕ) : ℤ)).filter (fun y ↦ (x : ℤ) ^ 11 ≠ y ^ 2)
  let witness : Finset (ℕ × ℤ) :=
    (Finset.Icc 1 (m ^ 2)).biUnion (fun x ↦ (fiber x).image (fun y ↦ (x, y)))
  have hsub : witness ⊆ firstHyperellipticBoxFinset X := by
    intro p hp
    dsimp [witness] at hp
    rw [Finset.mem_biUnion] at hp
    rcases hp with ⟨x, hx_mem, hp_img⟩
    rw [Finset.mem_image] at hp_img
    rcases hp_img with ⟨y, hy_mem, rfl⟩
    dsimp [fiber] at hy_mem
    simp only [Finset.mem_filter, Finset.mem_Icc] at hx_mem hy_mem
    unfold firstHyperellipticBoxFinset firstHyperellipticLowBoxFinset
    rw [hfloor]
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
    have hm2_le : m ^ 2 ≤ m ^ 22 := Nat.pow_le_pow_right (by omega) (by omega)
    have hm11_le : m ^ 11 ≤ m ^ 22 := Nat.pow_le_pow_right (by omega) (by omega)
    have hx_le : x ≤ m ^ 22 := le_trans hx_mem.2 hm2_le
    have hy_upper : y ≤ ((m ^ 22 : ℕ) : ℤ) :=
      le_trans hy_mem.1.2 (by exact_mod_cast hm11_le)
    have hy_lower : - ((m ^ 22 : ℕ) : ℤ) ≤ y := by
      have : (0 : ℤ) ≤ ((m ^ 22 : ℕ) : ℤ) := by positivity
      linarith [hy_mem.1.1]
    have hdiff_ne : (x : ℤ) ^ 11 - y ^ 2 ≠ 0 := sub_ne_zero.mpr hy_mem.2
    have habs_ge_one : 1 ≤ |(x : ℤ) ^ 11 - y ^ 2| := by
      have hpos : 0 < |(x : ℤ) ^ 11 - y ^ 2| := abs_pos.mpr hdiff_ne
      omega
    have hx11_bounds : 0 ≤ (x : ℤ) ^ 11 ∧ (x : ℤ) ^ 11 ≤ ((m ^ 22 : ℕ) : ℤ) := by
      refine ⟨by positivity, ?_⟩
      have hnat : x ^ 11 ≤ m ^ 22 := by
        calc
          x ^ 11 ≤ (m ^ 2) ^ 11 := Nat.pow_le_pow_left hx_mem.2 11
          _ = m ^ 22 := by ring
      exact_mod_cast hnat
    have hy2_bounds : 0 ≤ y ^ 2 ∧ y ^ 2 ≤ ((m ^ 22 : ℕ) : ℤ) := by
      refine ⟨sq_nonneg y, ?_⟩
      have h1 : y ^ 2 ≤ (((m ^ 11 : ℕ) : ℤ)) ^ 2 :=
        pow_le_pow_left₀ hy_mem.1.1 hy_mem.1.2 2
      have h2 : (((m ^ 11 : ℕ) : ℤ)) ^ 2 = ((m ^ 22 : ℕ) : ℤ) := by
        push_cast; ring
      rwa [h2] at h1
    have habs_le_int : |(x : ℤ) ^ 11 - y ^ 2| ≤ ((m ^ 22 : ℕ) : ℤ) := by
      rw [abs_le]
      exact ⟨by linarith, by linarith⟩
    have habs_le_X : (|(x : ℤ) ^ 11 - y ^ 2| : ℝ) ≤ X := by
      have hX_eq : X = (((m ^ 22 : ℕ) : ℤ) : ℝ) := by dsimp [X]; push_cast; rfl
      rw [hX_eq]
      exact_mod_cast habs_le_int
    exact ⟨⟨⟨hx_mem.1, hx_le⟩, ⟨hy_lower, hy_upper⟩⟩, ⟨habs_ge_one, habs_le_X⟩⟩
  -- Each fiber has cardinality `≥ m^{11}`.
  have hfiber_card : ∀ x ∈ Finset.Icc 1 (m ^ 2), m ^ 11 ≤ (fiber x).card := by
    intro x _
    set S_all : Finset ℤ := Finset.Icc (0 : ℤ) ((m ^ 11 : ℕ) : ℤ)
    set S_bad : Finset ℤ := S_all.filter (fun y ↦ (x : ℤ) ^ 11 = y ^ 2)
    have hbad_le_one : S_bad.card ≤ 1 := by
      rw [Finset.card_le_one]
      intro y1 hy1 y2 hy2
      dsimp [S_bad, S_all] at hy1 hy2
      simp only [Finset.mem_filter, Finset.mem_Icc] at hy1 hy2
      have hsq_eq : y1 ^ 2 = y2 ^ 2 := hy1.2.symm.trans hy2.2
      nlinarith [hy1.1.1, hy2.1.1]
    have hcov : S_all ⊆ fiber x ∪ S_bad := by
      intro y hy
      rw [Finset.mem_union]
      by_cases h : (x : ℤ) ^ 11 = y ^ 2
      · exact Or.inr (Finset.mem_filter.mpr ⟨hy, h⟩)
      · exact Or.inl (Finset.mem_filter.mpr ⟨hy, h⟩)
    have hcard_cov : S_all.card ≤ (fiber x).card + S_bad.card :=
      le_trans (Finset.card_le_card hcov) (Finset.card_union_le _ _)
    have hall_card : S_all.card = m ^ 11 + 1 := by
      dsimp [S_all]
      rw [Int.card_Icc]
      have h1 : (m : ℤ) ^ 11 + 1 - 0 = Nat.cast (m ^ 11 + 1) := by
        push_cast; ring
      rw [h1, Int.toNat_natCast]
    omega
  have hdisj : Set.PairwiseDisjoint (↑(Finset.Icc 1 (m ^ 2)) : Set ℕ)
      (fun x ↦ (fiber x).image (fun y ↦ (x, y))) := by
    intro x1 _ x2 _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    rw [Finset.mem_image] at hp1 hp2
    rcases hp1 with ⟨y1, _, rfl⟩
    rcases hp2 with ⟨y2, _, heq⟩
    exact hne (Prod.mk.inj heq).1.symm
  have hwit_card : m ^ 13 ≤ witness.card := by
    dsimp [witness]
    rw [Finset.card_biUnion hdisj]
    have himg_eq : ∀ x : ℕ, ((fiber x).image (fun y ↦ (x, y))).card = (fiber x).card := by
      intro x
      exact Finset.card_image_of_injective (fiber x) (fun y1 y2 h ↦ (Prod.mk.inj h).2)
    simp_rw [himg_eq]
    calc
      m ^ 13 = m ^ 2 * m ^ 11 := by ring
      _ = ∑ _x ∈ Finset.Icc 1 (m ^ 2), m ^ 11 := by simp
      _ ≤ ∑ x ∈ Finset.Icc 1 (m ^ 2), (fiber x).card := Finset.sum_le_sum hfiber_card
  exact le_trans hwit_card (Finset.card_le_card hsub)

/-- **Unconditional `4 m^{12} + m` Lower Bound on `N_4(2 m^{22})`**:
For every `m ≥ 1`, `secondHyperellipticBoxCount (2 * (m : ℝ)^{22}) ≥ 4 m^{12} + m`. -/
theorem second_hyperelliptic_box_lower_at_pow (m : ℕ) (hm : 1 ≤ m) :
    4 * m ^ 12 + m ≤ secondHyperellipticBoxCount (2 * (m : ℝ) ^ (22 : ℕ)) := by
  classical
  set X : ℝ := 2 * (m : ℝ) ^ (22 : ℕ)
  have hfloor : ⌊X⌋₊ = 2 * m ^ 22 := by
    have hcast : X = ((2 * m ^ 22 : ℕ) : ℝ) := by dsimp [X]; push_cast; rfl
    rw [hcast, Nat.floor_natCast]
  set M_u : ℤ := (2 * (m ^ 11 : ℕ) : ℤ)
  let rect : Finset (ℕ × ℤ) :=
    (Finset.Icc 1 m) ×ˢ (Finset.Icc (- M_u) M_u)
  have hsub : rect ⊆ secondHyperellipticBoxFinset X := by
    intro p hp
    dsimp [rect] at hp
    simp only [Finset.mem_product, Finset.mem_Icc] at hp
    rcases hp with ⟨⟨hx1, hxm⟩, ⟨hu_low, hu_high⟩⟩
    unfold secondHyperellipticBoxFinset secondHyperellipticLowBoxFinset
    rw [hfloor]
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
    have hm_pos : 1 ≤ m ^ 22 := Nat.one_le_pow 22 m (by omega)
    have hm_le_2m22 : m ≤ 2 * m ^ 22 := by
      have : m ^ 1 ≤ m ^ 22 := Nat.pow_le_pow_right (by omega) (by omega)
      rw [pow_one] at this
      omega
    have hm11_le_m22 : m ^ 11 ≤ m ^ 22 := Nat.pow_le_pow_right (by omega) (by omega)
    have hMu_le : M_u ≤ ((2 * m ^ 22 : ℕ) : ℤ) := by
      dsimp [M_u]
      have h1 : ((m ^ 11 : ℕ) : ℤ) ≤ ((m ^ 22 : ℕ) : ℤ) := Nat.cast_le.mpr hm11_le_m22
      have h2 : ((2 * m ^ 22 : ℕ) : ℤ) = 2 * ((m ^ 22 : ℕ) : ℤ) := by push_cast; rfl
      linarith
    have hne_sq : 5 * (p.1 : ℤ) ^ 22 - p.2 ^ 2 ≠ 0 :=
      sub_ne_zero.mpr (five_mul_even_pow_ne_sq hx1 p.2)
    have habs_ge_one : 1 ≤ |5 * (p.1 : ℤ) ^ 22 - p.2 ^ 2| := by
      have hpos : 0 < |5 * (p.1 : ℤ) ^ 22 - p.2 ^ 2| := abs_pos.mpr hne_sq
      omega
    have hx22_le : 5 * (p.1 : ℤ) ^ 22 ≤ 5 * ((m ^ 22 : ℕ) : ℤ) := by
      have hnat : p.1 ^ 22 ≤ m ^ 22 := Nat.pow_le_pow_left hxm 22
      have hint : (p.1 : ℤ) ^ 22 ≤ ((m ^ 22 : ℕ) : ℤ) := by exact_mod_cast hnat
      linarith
    have hu2_le : p.2 ^ 2 ≤ 4 * ((m ^ 22 : ℕ) : ℤ) := by
      have habs_u : |p.2| ≤ M_u := abs_le.mpr ⟨hu_low, hu_high⟩
      have hsq : p.2 ^ 2 ≤ M_u ^ 2 := by
        rw [← sq_abs p.2]
        exact pow_le_pow_left₀ (abs_nonneg p.2) habs_u 2
      have hMu2 : M_u ^ 2 = 4 * ((m ^ 22 : ℕ) : ℤ) := by
        dsimp [M_u]
        ring
      rwa [hMu2] at hsq
    have habs_le_int : |5 * (p.1 : ℤ) ^ 22 - p.2 ^ 2| ≤ 8 * ((m ^ 22 : ℕ) : ℤ) := by
      have hx0 : 0 ≤ 5 * (p.1 : ℤ) ^ 22 := by positivity
      have hu0 : 0 ≤ p.2 ^ 2 := sq_nonneg p.2
      rw [abs_le]
      exact ⟨by linarith, by linarith⟩
    have habs_le_4X : (|5 * (p.1 : ℤ) ^ 22 - p.2 ^ 2| : ℝ) ≤ 4 * X := by
      have h4X : 4 * X = ((8 * ((m ^ 22 : ℕ) : ℤ) : ℤ) : ℝ) := by
        dsimp [X]; push_cast; ring
      rw [h4X]
      exact_mod_cast habs_le_int
    exact ⟨⟨⟨hx1, le_trans hxm hm_le_2m22⟩, ⟨by linarith, by linarith⟩⟩,
      ⟨habs_ge_one, habs_le_4X⟩⟩
  have hrect_card : rect.card = 4 * m ^ 12 + m := by
    dsimp [rect]
    rw [Finset.card_product, Nat.card_Icc, Int.card_Icc]
    have h2Mu : (M_u + 1 - (- M_u)).toNat = 4 * m ^ 11 + 1 := by
      have h1 : M_u + 1 - (- M_u) = ((4 * m ^ 11 + 1 : ℕ) : ℤ) := by
        dsimp [M_u]
        ring
      rw [h1, Int.toNat_natCast]
    rw [show m + 1 - 1 = m by omega, h2Mu]
    ring
  rw [← hrect_card]
  exact Finset.card_le_card hsub

/-! ## Asymptotic `Ω(X^{13/22})` and `Ω(X^{6/11})` Method Obstruction Theorems -/

/-- **First Hyperelliptic Lattice Barrier (`N_2(X) ≠ O(X^θ)` for all `θ < 13/22`)**:
No exponent `θ < 13/22` can bound `firstHyperellipticBoxCount X` (and a fortiori `N_2(X)`). -/
theorem no_sub_thirteen_twentySeconds_bound_on_first_lattice
    {θ : ℝ} (hθ : θ < (13 : ℝ) / 22) :
    ¬ (∃ X_min C : ℝ, 0 < C ∧
        ∀ X : ℝ, X_min ≤ X → (firstHyperellipticBoxCount X : ℝ) ≤ C * X ^ θ) := by
  rintro ⟨X_min, C, hC_pos, hbound⟩
  set δ : ℝ := (13 : ℝ) - 22 * θ
  have hδ_pos : 0 < δ := by dsimp [δ]; linarith
  set B_arch : ℝ := max (max 1 X_min) ((C + 1) ^ ((1 : ℝ) / δ))
  set m : ℕ := ⌊B_arch⌋₊ + 1
  have hm_pos : 1 ≤ m := by omega
  have hm_gt_B : B_arch < (m : ℝ) := by
    dsimp [m]; push_cast; exact Nat.lt_floor_add_one B_arch
  have hm_real_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
  set X : ℝ := (m : ℝ) ^ (22 : ℕ)
  have hm_le_X : (m : ℝ) ≤ X := by
    dsimp [X]
    have : m ^ 1 ≤ m ^ 22 := Nat.pow_le_pow_right hm_pos (by omega)
    rw [pow_one] at this
    exact_mod_cast this
  have hX_ge_min : X_min ≤ X := by
    have h1 : X_min ≤ B_arch := le_trans (le_max_right 1 X_min) (le_max_left _ _)
    linarith
  have hupper := hbound X hX_ge_min
  have hlower : ((m : ℝ) ^ (13 : ℝ)) ≤ (firstHyperellipticBoxCount X : ℝ) := by
    rw [show (13 : ℝ) = ((13 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hnat : m ^ 13 ≤ firstHyperellipticBoxCount X :=
      first_hyperelliptic_box_lower_at_pow m hm_pos
    exact_mod_cast hnat
  have hXθ_eq : X ^ θ = (m : ℝ) ^ (22 * θ) := by
    dsimp [X]
    rw [← Real.rpow_natCast (m : ℝ) 22, ← Real.rpow_mul (le_of_lt hm_real_pos)]
    norm_num
  rw [hXθ_eq] at hupper
  have hm_delta_le : (m : ℝ) ^ δ ≤ C := by
    have hpow_pos : 0 < (m : ℝ) ^ (22 * θ) := Real.rpow_pos_of_pos hm_real_pos _
    apply le_of_mul_le_mul_right _ hpow_pos
    have hsplit : (m : ℝ) ^ δ * (m : ℝ) ^ (22 * θ) = (m : ℝ) ^ (13 : ℝ) := by
      rw [← Real.rpow_add hm_real_pos]
      congr 1
      dsimp [δ]
      ring
    rw [hsplit]
    exact le_trans hlower hupper
  have hm_delta_gt : C + 1 ≤ (m : ℝ) ^ δ := by
    have hbase : (C + 1) ^ ((1 : ℝ) / δ) ≤ (m : ℝ) :=
      le_trans (le_max_right _ _) (le_of_lt hm_gt_B)
    have hpow := Real.rpow_le_rpow (by positivity) hbase (le_of_lt hδ_pos)
    rw [← Real.rpow_mul (by positivity : 0 ≤ C + 1),
      one_div_mul_cancel (ne_of_gt hδ_pos), Real.rpow_one] at hpow
    exact hpow
  linarith

/-- **Second Hyperelliptic Lattice Barrier (`N_4(X) ≠ O(X^θ)` for all `θ < 6/11`)**:
No exponent `θ < 6/11` can bound `secondHyperellipticBoxCount X` (and a fortiori `N_4(X)`). -/
theorem no_sub_six_elevenths_bound_on_second_lattice
    {θ : ℝ} (hθ : θ < (6 : ℝ) / 11) :
    ¬ (∃ X_min C : ℝ, 0 < C ∧
        ∀ X : ℝ, X_min ≤ X → (secondHyperellipticBoxCount X : ℝ) ≤ C * X ^ θ) := by
  rintro ⟨X_min, C, hC_pos, hbound⟩
  set δ : ℝ := (12 : ℝ) - 22 * θ
  have hδ_pos : 0 < δ := by dsimp [δ]; linarith
  set C_scaled : ℝ := C * ((2 : ℝ) ^ θ)
  have hC_scaled_pos : 0 < C_scaled := mul_pos hC_pos (Real.rpow_pos_of_pos (by norm_num) θ)
  set B_arch : ℝ := max (max 1 X_min) ((C_scaled + 1) ^ ((1 : ℝ) / δ))
  set m : ℕ := ⌊B_arch⌋₊ + 1
  have hm_pos : 1 ≤ m := by omega
  have hm_gt_B : B_arch < (m : ℝ) := by
    dsimp [m]; push_cast; exact Nat.lt_floor_add_one B_arch
  have hm_real_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
  set X : ℝ := 2 * (m : ℝ) ^ (22 : ℕ)
  have hm_le_X : (m : ℝ) ≤ X := by
    dsimp [X]
    have h1 : m ^ 1 ≤ m ^ 22 := Nat.pow_le_pow_right hm_pos (by omega)
    rw [pow_one] at h1
    have h2 : (m : ℝ) ≤ (m : ℝ) ^ (22 : ℕ) := by exact_mod_cast h1
    have h3 : (0 : ℝ) ≤ (m : ℝ) ^ (22 : ℕ) := by positivity
    linarith
  have hX_ge_min : X_min ≤ X := by
    have h1 : X_min ≤ B_arch := le_trans (le_max_right 1 X_min) (le_max_left _ _)
    linarith
  have hupper := hbound X hX_ge_min
  have hlower : ((m : ℝ) ^ (12 : ℝ)) ≤ (secondHyperellipticBoxCount X : ℝ) := by
    rw [show (12 : ℝ) = ((12 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hnat : m ^ 12 ≤ secondHyperellipticBoxCount X :=
      le_trans (by omega : m ^ 12 ≤ 4 * m ^ 12 + m) (second_hyperelliptic_box_lower_at_pow m hm_pos)
    exact_mod_cast hnat
  have hXθ_eq : C * (X ^ θ) = C_scaled * ((m : ℝ) ^ (22 * θ)) := by
    dsimp [X, C_scaled]
    rw [Real.mul_rpow (by norm_num) (by positivity),
      ← Real.rpow_natCast (m : ℝ) 22, ← Real.rpow_mul (le_of_lt hm_real_pos)]
    norm_num
    ring
  rw [hXθ_eq] at hupper
  have hm_delta_le : (m : ℝ) ^ δ ≤ C_scaled := by
    have hpow_pos : 0 < (m : ℝ) ^ (22 * θ) := Real.rpow_pos_of_pos hm_real_pos _
    apply le_of_mul_le_mul_right _ hpow_pos
    have hsplit : (m : ℝ) ^ δ * (m : ℝ) ^ (22 * θ) = (m : ℝ) ^ (12 : ℝ) := by
      rw [← Real.rpow_add hm_real_pos]
      congr 1
      dsimp [δ]
      ring
    rw [hsplit]
    exact le_trans hlower hupper
  have hm_delta_gt : C_scaled + 1 ≤ (m : ℝ) ^ δ := by
    have hbase : (C_scaled + 1) ^ ((1 : ℝ) / δ) ≤ (m : ℝ) :=
      le_trans (le_max_right _ _) (le_of_lt hm_gt_B)
    have hpow := Real.rpow_le_rpow (by positivity) hbase (le_of_lt hδ_pos)
    rw [← Real.rpow_mul (by positivity : 0 ≤ C_scaled + 1),
      one_div_mul_cancel (ne_of_gt hδ_pos), Real.rpow_one] at hpow
    exact hpow
  linarith

/-- **Strict Method Separation Between `S_1(X)` and the `Lemma 11` Relaxation `N_2(X)`**:
Assuming `AbcConjecture`, `S_1(X) = O(X^{1/4})`, whereas `firstHyperellipticBoxCount X` (inside
`N_2(X)`) fails `O(X^{1/2 + ε})` for every `0 ≤ ε < 1/11` — proving that relaxing `S_1(X)` to
`N_2(X)` cannot prove `S(X) = O(X^{1/2 + ε})`. -/
theorem first_lattice_relaxation_blocks_theorem_one_upgrade
    (hAbc : AbcConjecture)
    {τ : ℕ → ℤ} (hH : IsWeightTwelveHeckeEigenSeq τ)
    {ε : ℝ} (hε : ε < (1 : ℝ) / 11) :
    (∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 1 ≤ X →
      (tauLayerPrimeValueCount τ 1 X : ℝ) ≤ C * X ^ ((1 : ℝ) / 4)) ∧
    ¬ (∃ X_min C : ℝ, 0 < C ∧
        ∀ X : ℝ, X_min ≤ X →
          (firstHyperellipticBoxCount X : ℝ) ≤ C * X ^ ((1 : ℝ) / 2 + ε)) := by
  refine ⟨?_, no_sub_thirteen_twentySeconds_bound_on_first_lattice (by linarith)⟩
  rcases abc_first_layer_prime_value_count_bound hAbc hH ((1 : ℝ) / 36) (by norm_num)
    with ⟨C, hC_pos, hC⟩
  refine ⟨C, hC_pos, fun X hX ↦ ?_⟩
  have hexp : (2 : ℝ) / 9 + (1 : ℝ) / 36 = (1 : ℝ) / 4 := by norm_num
  simpa only [hexp] using hC X hX

end TruthMines.RamanujanTauPrimeValuesAndAbcBounds
