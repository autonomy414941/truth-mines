import TruthMines.LonelyRunnerCodimensionThree.TopBandStabilization

set_option autoImplicit false

/-!
# Zonotope Duality and Closed-Form Three- and Four-Runner Realizations

This module establishes the general `d`-dimensional character-zonotope duality for
`charSubtorus C`, primitivity of boundary lattice-coset minimizers, monotonicity
`S_1(𝕋^n) ⊆ S_1(𝕋^{n + 1})` via speed duplication, and kernel-minor `3`-runner (`2 × 3`) and
`4`-runner (`3 × 4`) sublattice zonotope realization theorems without `3 × 3` Hermite Normal Form
basis construction.
-/

namespace TruthMines.LonelyRunnerCodimensionThree

open TruthMines.LonelyRunnerSpectralGap

/-- Sum of columns `ω(C)_s = ∑_j C_{s, j}` determining the parity coset `ω(C) + 2ℤ^d`. -/
def zonotopeParity {d m : ℕ} (C : Fin d → Fin m → ℤ) : Fin d → ℤ :=
  fun s ↦ ∑ j : Fin m, C s j

/-- Closed scaled zonotope `ρ Z(C) = {C u : u ∈ [-ρ, ρ]^m} ⊆ ℝ^d`. -/
def closedZonotope {d m : ℕ} (ρ : ℝ) (C : Fin d → Fin m → ℤ) : Set (Fin d → ℝ) :=
  {t | ∃ u : Fin m → ℝ, (∀ j : Fin m, |u j| ≤ ρ) ∧
    ∀ s : Fin d, t s = ∑ j : Fin m, (C s j : ℝ) * u j}

/-- Open scaled zonotope `int(ρ Z(C)) = {C u : u ∈ (-ρ, ρ)^m} ⊆ ℝ^d`. -/
def openZonotope {d m : ℕ} (ρ : ℝ) (C : Fin d → Fin m → ℤ) : Set (Fin d → ℝ) :=
  {t | ∃ u : Fin m → ℝ, (∀ j : Fin m, |u j| < ρ) ∧
    ∀ s : Fin d, t s = ∑ j : Fin m, (C s j : ℝ) * u j}

/-- Full integer parity coset `(ω(C) + 2ℤ^d) ⊆ ℝ^d`. -/
def fullParityCoset {d m : ℕ} (C : Fin d → Fin m → ℤ) : Set (Fin d → ℝ) :=
  {t | ∃ w : Fin d → ℤ, ∀ s : Fin d, t s = ((zonotopeParity C s + 2 * w s : ℤ) : ℝ)}

/-- Column-sublattice parity coset `(ω(C) + 2 · colSpan_ℤ(C)) ⊆ ℝ^d`. -/
def colLatticeCoset {d m : ℕ} (C : Fin d → Fin m → ℤ) : Set (Fin d → ℝ) :=
  {t | ∃ z : Fin m → ℤ,
    ∀ s : Fin d, t s = ((zonotopeParity C s + 2 * intMatVec C z s : ℤ) : ℝ)}

lemma colLatticeCoset_subset_fullParityCoset {d m : ℕ} (C : Fin d → Fin m → ℤ) :
    colLatticeCoset C ⊆ fullParityCoset C := by
  rintro t ⟨z, ht⟩
  exact ⟨intMatVec C z, ht⟩

lemma fullParityCoset_eq_colLatticeCoset_of_surjective {d m : ℕ} {C : Fin d → Fin m → ℤ}
    (hsurj : Function.Surjective (intMatVec C)) :
    fullParityCoset C = colLatticeCoset C := by
  apply Set.Subset.antisymm
  · rintro t ⟨w, ht⟩
    rcases hsurj w with ⟨z, rfl⟩
    exact ⟨z, ht⟩
  · exact colLatticeCoset_subset_fullParityCoset C

/-! ### Section 1: Monotonicity `S_1(𝕋^n) ⊆ S_1(𝕋^{n + 1})` and `0 ∈ S_1(𝕋^4)` -/

/-- Exact value of `distInt ((1 - u) / 2)` for `|u| ≤ 1`: `(1 - |u|) / 2`. -/
lemma distInt_half_sub_half_mul {u : ℝ} (hu : |u| ≤ 1) :
    distInt ((1 - u) / 2) = (1 - |u|) / 2 := by
  have hu1 : -1 ≤ u ∧ u ≤ 1 := abs_le.mp hu
  have hsh : distInt ((1 - u) / 2 - 1 / 2) = 1 / 2 - distInt ((1 - u) / 2) :=
    distInt_sub_half ((1 - u) / 2)
  have heq : (1 - u) / 2 - 1 / 2 = -(u / 2) := by ring
  rw [heq, distInt_neg] at hsh
  have hd_half : distInt (u / 2) = |u| / 2 := by
    by_cases h0 : 0 ≤ u
    · have hfr : Int.fract (u / 2) = u / 2 :=
        Int.fract_eq_iff.mpr ⟨by linarith, by linarith, ⟨0, by push_cast; ring⟩⟩
      unfold distInt
      rw [hfr, abs_of_nonneg h0, min_eq_left (by linarith)]
    · push Not at h0
      have hpos : 0 < -u := by linarith
      have heq2 : distInt (u / 2) = distInt ((-u) / 2) := by
        have : u / 2 = -((-u) / 2) := by ring
        rw [this, distInt_neg]
      rw [heq2]
      have hfr : Int.fract ((-u) / 2) = (-u) / 2 :=
        Int.fract_eq_iff.mpr ⟨by linarith, by linarith, ⟨0, by push_cast; ring⟩⟩
      unfold distInt
      rw [hfr, abs_of_neg h0, min_eq_left (by linarith)]
  linarith

/-- Dual encoding of any `x : ℝ` as `1 + 2 ⌊x⌋ - 2 x ∈ (-1, 1]` with `|u| = 1 - 2 distInt x`. -/
lemma abs_one_add_two_floor_sub_two_mul (x : ℝ) :
    |1 + 2 * (⌊x⌋ : ℝ) - 2 * x| = 1 - 2 * distInt x := by
  have hf_eq : (⌊x⌋ : ℝ) + Int.fract x = x := Int.floor_add_fract x
  have hf0 : 0 ≤ Int.fract x := Int.fract_nonneg x
  have hf1 : Int.fract x < 1 := Int.fract_lt_one x
  have hexpr : 1 + 2 * (⌊x⌋ : ℝ) - 2 * x = 1 - 2 * Int.fract x := by linarith
  rw [hexpr]
  unfold distInt
  by_cases hlt : Int.fract x ≤ 1 / 2
  · rw [abs_of_nonneg (by linarith), min_eq_left (by linarith)]
  · push Not at hlt
    rw [abs_of_neg (by linarith), min_eq_right (by linarith)]
    ring

/-- `0 ∈ S_1(𝕋^4)` witnessed by `T_{(1, 1, 1, 1)}` at `t = 1 / 2`. -/
lemma zero_mem_lonelyRunnerSpectrum_one_four :
    (0 : ℝ) ∈ lonelyRunnerSpectrum 1 4 := by
  let u : Fin 1 → Fin 4 → ℤ := fun _ _ ↦ 1
  have hlin : LinearIndependent ℝ (fun r : Fin 1 ↦ fun i : Fin 4 ↦ (u r i : ℝ)) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg r
    fin_cases r
    have h0 := congrArg (fun f : Fin 4 → ℝ ↦ f 0) hg
    simpa [u] using h0
  have hdim : IsSubtorusOfDim 1 4 (subtorusFromGenerators u) := ⟨u, hlin, rfl⟩
  have hprop : IsProperSubtorus (subtorusFromGenerators u) := by
    rw [isProperSubtorus_subtorusFromGenerators_iff]
    intro i
    exact ⟨0, by decide⟩
  refine ⟨subtorusFromGenerators u, hdim, hprop, ?_⟩
  apply le_antisymm
  · refine le_csInf ?_ ?_
    · exact ⟨pointCenterDist 0, 0, zero_mem_subtorusFromGenerators u, rfl⟩
    · rintro _ ⟨x, _, rfl⟩
      have h0 : distInt (x 0 - 1 / 2) ≤ pointCenterDist x := le_pointCenterDist x 0
      linarith [distInt_nonneg (x 0 - 1 / 2)]
  · have hzero : (0 : ℝ) = 1 / 2 - 1 / 2 := by ring
    rw [hzero, subtorusCenterDist_le_iff_exists (by decide : 0 < 4) hdim]
    refine ⟨fun _ ↦ (1 : ℝ) / 2, ⟨fun _ ↦ (1 : ℝ) / 2, 0, fun i ↦ by simp [u]⟩, ?_⟩
    intro i
    have hd : distInt ((1 : ℝ) / 2) = 1 / 2 := by
      have hfr : Int.fract ((1 : ℝ) / 2) = 1 / 2 :=
        Int.fract_eq_iff.mpr ⟨by norm_num, by norm_num, ⟨0, by push_cast; ring⟩⟩
      unfold distInt; rw [hfr]; norm_num
    linarith

/-- Duplicating the last runner speed embeds `S_1(𝕋^n) ⊆ S_1(𝕋^{n + 1})` for every `n ≥ 1`. -/
lemma lonelyRunnerSpectrum_one_mono_succ {n : ℕ} (hn : 1 ≤ n) :
    lonelyRunnerSpectrum 1 n ⊆ lonelyRunnerSpectrum 1 (n + 1) := by
  rintro d ⟨U, ⟨u, hlin, rfl⟩, hprop, rfl⟩
  have hpos : 0 < n := Nat.lt_of_lt_of_le Nat.zero_lt_one hn
  have hprop' : ∀ i : Fin n, u 0 i ≠ 0 := by
    rw [isProperSubtorus_subtorusFromGenerators_iff] at hprop
    intro i
    rcases hprop i with ⟨r, hr⟩
    fin_cases r
    exact hr
  let lastIdx : Fin n := ⟨n - 1, Nat.sub_lt hpos Nat.zero_lt_one⟩
  let u' : Fin 1 → Fin (n + 1) → ℤ := fun _ j ↦
    if h : (j : ℕ) < n then u 0 ⟨j, h⟩ else u 0 lastIdx
  have hlin' : LinearIndependent ℝ (fun r : Fin 1 ↦ fun j : Fin (n + 1) ↦ (u' r j : ℝ)) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg r
    fin_cases r
    have h0 := congrArg (fun f : Fin (n + 1) → ℝ ↦ f ⟨0, Nat.zero_lt_succ n⟩) hg
    simp only [Fin.sum_univ_one, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h0
    have hu'0 : u' 0 ⟨0, Nat.zero_lt_succ n⟩ = u 0 ⟨0, hpos⟩ := by simp [u', hpos]
    rw [hu'0] at h0
    have hnz : (u 0 ⟨0, hpos⟩ : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (hprop' ⟨0, hpos⟩)
    exact (mul_eq_zero.mp h0).resolve_right hnz
  have hdim : IsSubtorusOfDim 1 n (subtorusFromGenerators u) := ⟨u, hlin, rfl⟩
  have hdim' : IsSubtorusOfDim 1 (n + 1) (subtorusFromGenerators u') := ⟨u', hlin', rfl⟩
  have hprop_u' : IsProperSubtorus (subtorusFromGenerators u') := by
    rw [isProperSubtorus_subtorusFromGenerators_iff]
    intro j
    refine ⟨0, ?_⟩
    dsimp [u']
    split_ifs with hj
    · exact hprop' ⟨j, hj⟩
    · exact hprop' lastIdx
  refine ⟨subtorusFromGenerators u', hdim', hprop_u', ?_⟩
  apply le_antisymm
  · obtain ⟨x, hx, _, hx_cd, _, _⟩ := exists_mem_attains_loneliness_and_centerDist u'
    rw [← hx_cd]
    rcases hx with ⟨α, z, hxz⟩
    let x0 : Fin n → ℝ := fun i ↦ α 0 * (u 0 i : ℝ)
    have hx0_mem : x0 ∈ subtorusFromGenerators u := by
      refine ⟨α, 0, fun i ↦ ?_⟩
      simp [x0]
    have hcd_le : subtorusCenterDist (subtorusFromGenerators u) ≤ pointCenterDist x0 := by
      refine csInf_le ⟨0, ?_⟩ ⟨x0, hx0_mem, rfl⟩
      rintro _ ⟨y, _, rfl⟩
      linarith [le_pointCenterDist y ⟨0, hpos⟩, distInt_nonneg (y ⟨0, hpos⟩ - 1 / 2)]
    refine hcd_le.trans ?_
    rw [pointCenterDist_le_iff hpos]
    intro i
    let j : Fin (n + 1) := ⟨i.1, Nat.lt_succ_of_lt i.2⟩
    have hj : distInt (x j - 1 / 2) ≤ pointCenterDist x := le_pointCenterDist x j
    have heq : distInt (x j - 1 / 2) = distInt (x0 i - 1 / 2) := by
      have hxj : x j = x0 i + (z j : ℝ) := by
        have h1 := hxz j
        simp only [Fin.sum_univ_one] at h1
        have hu'j : u' 0 j = u 0 i := by simp [u', j, i.2]
        rw [h1, hu'j]
      have : x j - 1 / 2 = (x0 i - 1 / 2) + (z j : ℝ) := by linarith
      rw [this, distInt_add_int]
    rwa [heq] at hj
  · obtain ⟨x, hx, _, hx_cd, _, _⟩ := exists_mem_attains_loneliness_and_centerDist u
    rw [← hx_cd]
    rcases hx with ⟨α, z, hxz⟩
    let x' : Fin (n + 1) → ℝ := fun j ↦ α 0 * (u' 0 j : ℝ)
    have hx'_mem : x' ∈ subtorusFromGenerators u' := by
      refine ⟨α, 0, fun j ↦ ?_⟩
      simp [x']
    have hcd_le : subtorusCenterDist (subtorusFromGenerators u') ≤ pointCenterDist x' := by
      refine csInf_le ⟨0, ?_⟩ ⟨x', hx'_mem, rfl⟩
      rintro _ ⟨y, _, rfl⟩
      linarith [le_pointCenterDist y 0, distInt_nonneg (y 0 - 1 / 2)]
    refine hcd_le.trans ?_
    rw [pointCenterDist_le_iff (Nat.succ_pos n)]
    intro j
    dsimp [x', u']
    split_ifs with hj
    · let i : Fin n := ⟨j.1, hj⟩
      have hi : distInt (x i - 1 / 2) ≤ pointCenterDist x := le_pointCenterDist x i
      have heq : distInt (x i - 1 / 2) = distInt (α 0 * (u 0 i : ℝ) - 1 / 2) := by
        have hxi := hxz i
        simp only [Fin.sum_univ_one] at hxi
        have : x i - 1 / 2 = (α 0 * (u 0 i : ℝ) - 1 / 2) + (z i : ℝ) := by linarith
        rw [this, distInt_add_int]
      rwa [← heq]
    · have hi : distInt (x lastIdx - 1 / 2) ≤ pointCenterDist x := le_pointCenterDist x lastIdx
      have heq : distInt (x lastIdx - 1 / 2) = distInt (α 0 * (u 0 lastIdx : ℝ) - 1 / 2) := by
        have hxi := hxz lastIdx
        simp only [Fin.sum_univ_one] at hxi
        have : x lastIdx - 1 / 2 = (α 0 * (u 0 lastIdx : ℝ) - 1 / 2) + (z lastIdx : ℝ) := by
          linarith
        rw [this, distInt_add_int]
      rwa [← heq]

/-! ### Section 2: General `d`-Dimensional Character-Zonotope Duality and Primitivity -/

/-- A point in `(ω(C) + 2ℤ^d) ∩ closedZonotope ρ C` (`0 ≤ ρ ≤ 1`) immediately yields a point
`x ∈ charSubtorus C` with `pointLoneliness x ≥ (1 - ρ) / 2`. -/
lemma exists_mem_charSubtorus_loneliness_ge_of_mem_closedZonotope
    {d n : ℕ} (hn : 0 < n) {C : Fin d → Fin n → ℤ} {ρ : ℝ} (hρ1 : ρ ≤ 1)
    {t : Fin d → ℝ} (hcos : t ∈ fullParityCoset C) (hzon : t ∈ closedZonotope ρ C) :
    ∃ x ∈ charSubtorus C, (1 - ρ) / 2 ≤ pointLoneliness x := by
  rcases hcos with ⟨w, hw⟩
  rcases hzon with ⟨u, hu, htu⟩
  let x : Fin n → ℝ := fun j ↦ (1 - u j) / 2
  refine ⟨x, ?_, ?_⟩
  · intro s
    refine ⟨-w s, ?_⟩
    have hsum : (∑ j : Fin n, (C s j : ℝ) * x j) =
        ((∑ j : Fin n, (C s j : ℝ)) - ∑ j : Fin n, (C s j : ℝ) * u j) / 2 := by
      have hmul : ((∑ j : Fin n, (C s j : ℝ)) - ∑ j : Fin n, (C s j : ℝ) * u j) / 2 =
          ∑ j : Fin n, ((C s j : ℝ) - (C s j : ℝ) * u j) / 2 := by
        rw [← Finset.sum_sub_distrib, Finset.sum_div]
      rw [hmul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp [x]; ring
    rw [hsum, ← htu s, hw s]
    dsimp [zonotopeParity]
    push_cast
    ring
  · rw [le_pointLoneliness_iff hn]
    intro j
    have huj1 : |u j| ≤ 1 := (hu j).trans hρ1
    dsimp [x]
    rw [distInt_half_sub_half_mul huj1]
    linarith [hu j]

/-- Any point `x ∈ charSubtorus C` maps to `(ω(C) + 2ℤ^d)` via `u_j = 1 + 2 ⌊x_j⌋ - 2 x_j`
with `|u_j| = 1 - 2 distInt (x_j)`. -/
lemma exists_mem_fullParityCoset_of_mem_charSubtorus
    {d n : ℕ} {C : Fin d → Fin n → ℤ} {x : Fin n → ℝ} (hx : x ∈ charSubtorus C) :
    ∃ (t : Fin d → ℝ) (u : Fin n → ℝ),
      t ∈ fullParityCoset C ∧
      (∀ j : Fin n, |u j| = 1 - 2 * distInt (x j)) ∧
      (∀ s : Fin d, t s = ∑ j : Fin n, (C s j : ℝ) * u j) := by
  choose m hm using hx
  let u : Fin n → ℝ := fun j ↦ 1 + 2 * (⌊x j⌋ : ℝ) - 2 * x j
  let w : Fin d → ℤ := fun s ↦ intMatVec C (fun j ↦ ⌊x j⌋) s - m s
  let t : Fin d → ℝ := fun s ↦ ∑ j : Fin n, (C s j : ℝ) * u j
  refine ⟨t, u, ⟨w, fun s ↦ ?_⟩, fun j ↦ abs_one_add_two_floor_sub_two_mul (x j),
    fun _ ↦ rfl⟩
  dsimp [t, u, w, zonotopeParity, intMatVec]
  have h1 : (∑ j : Fin n, (C s j : ℝ) * (1 + 2 * (⌊x j⌋ : ℝ) - 2 * x j)) =
      (∑ j : Fin n, (C s j : ℝ)) + 2 * (∑ j : Fin n, (C s j : ℝ) * (⌊x j⌋ : ℝ)) -
        2 * (∑ j : Fin n, (C s j : ℝ) * x j) := by
    have ha : ∀ j : Fin n, (C s j : ℝ) * (1 + 2 * (⌊x j⌋ : ℝ) - 2 * x j) =
        (C s j : ℝ) + 2 * ((C s j : ℝ) * (⌊x j⌋ : ℝ)) - 2 * ((C s j : ℝ) * x j) := by
      intro j; ring
    simp_rw [ha, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [h1, hm s]
  push_cast
  ring

/-- If `(ω(C) + 2ℤ^d) ∩ openZonotope ρ C = ∅`, then every `x ∈ charSubtorus C` satisfies
`pointLoneliness x ≤ (1 - ρ) / 2`. -/
lemma pointLoneliness_le_of_disjoint_openZonotope
    {d n : ℕ} (_hn : 0 < n) {C : Fin d → Fin n → ℤ} {ρ : ℝ}
    (hdisj : fullParityCoset C ∩ openZonotope ρ C = ∅)
    {x : Fin n → ℝ} (hx : x ∈ charSubtorus C) :
    pointLoneliness x ≤ (1 - ρ) / 2 := by
  by_contra hlt
  push Not at hlt
  obtain ⟨t, u, hcos, hu, htu⟩ := exists_mem_fullParityCoset_of_mem_charSubtorus hx
  have hopen : t ∈ openZonotope ρ C := by
    refine ⟨u, fun j ↦ ?_, htu⟩
    rw [hu j]
    have hj : (1 - ρ) / 2 < distInt (x j) := lt_of_lt_of_le hlt (pointLoneliness_le x j)
    linarith
  have hmem : t ∈ fullParityCoset C ∩ openZonotope ρ C := ⟨hcos, hopen⟩
  rw [hdisj] at hmem
  exact hmem

/-- **Character-Zonotope Duality for Connected Subtori**: if `charSubtorus C` (`0 < n`) is a
`k`-dimensional subtorus (`IsSubtorusOfDim k n (charSubtorus C)`), then setting
`ρ := 2 * subtorusCenterDist (charSubtorus C) = 1 - 2 * subtorusMaxLoneliness (charSubtorus C)`
gives `0 ≤ ρ ≤ 1`, `(fullParityCoset C ∩ openZonotope ρ C) = ∅`, and there exists an integer vector
`w : Fin d → ℤ` such that `(ω(C) + 2w) ∈ closedZonotope ρ C` — and moreover `w` is primitive in the
sense that for `0 < ρ`, no integer `g ≥ 2` divides all coordinates of `ω(C) + 2w`. -/
theorem charSubtorus_zonotope_duality {d k n : ℕ} (hn : 0 < n) {C : Fin d → Fin n → ℤ}
    (hdim : IsSubtorusOfDim k n (charSubtorus C)) :
    let ρ : ℝ := 2 * subtorusCenterDist (charSubtorus C)
    0 ≤ ρ ∧ ρ ≤ 1 ∧
    ρ = 1 - 2 * subtorusMaxLoneliness (charSubtorus C) ∧
    fullParityCoset C ∩ openZonotope ρ C = ∅ ∧
    ∃ w : Fin d → ℤ,
      (fun s ↦ ((zonotopeParity C s + 2 * w s : ℤ) : ℝ)) ∈ closedZonotope ρ C ∧
      (0 < ρ → ∀ g : ℤ, 2 ≤ g → ¬ (∀ s : Fin d, g ∣ (zonotopeParity C s + 2 * w s))) := by
  intro ρ
  rcases hdim with ⟨u_gen, hlin, hU_eq⟩
  obtain ⟨x_opt, hx_mem_gen, hml_eq, hcd_eq, _, _⟩ :=
    exists_mem_attains_loneliness_and_centerDist u_gen
  have hx_mem : x_opt ∈ charSubtorus C := hU_eq.symm ▸ hx_mem_gen
  have hrel : subtorusCenterDist (charSubtorus C) =
      1 / 2 - subtorusMaxLoneliness (charSubtorus C) :=
    subtorusCenterDist_eq_half_sub_maxLoneliness ⟨u_gen, hlin, hU_eq⟩
  have hcd_nonneg : 0 ≤ subtorusCenterDist (charSubtorus C) := by
    rw [hU_eq, ← hcd_eq]
    linarith [le_pointCenterDist x_opt ⟨0, hn⟩, distInt_nonneg (x_opt ⟨0, hn⟩ - 1 / 2)]
  have hml_nonneg : 0 ≤ subtorusMaxLoneliness (charSubtorus C) := by
    rw [hU_eq, ← hml_eq]
    rw [le_pointLoneliness_iff hn]
    intro i; exact distInt_nonneg _
  have hρ0 : 0 ≤ ρ := by dsimp [ρ]; linarith
  have hρ1 : ρ ≤ 1 := by dsimp [ρ]; linarith
  have hρ_ml : ρ = 1 - 2 * subtorusMaxLoneliness (charSubtorus C) := by dsimp [ρ]; linarith
  have hdisj : fullParityCoset C ∩ openZonotope ρ C = ∅ := by
    ext t
    simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
    intro hcos hopen
    rcases hopen with ⟨u, hu, htu⟩
    have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    let ρ' : ℝ := Finset.univ.sup' hne (fun j ↦ |u j|)
    have hρ'_lt : ρ' < ρ := (Finset.sup'_lt_iff hne).mpr fun j _ ↦ hu j
    have hρ'1 : ρ' ≤ 1 := le_of_lt (lt_of_lt_of_le hρ'_lt hρ1)
    have hclosed' : t ∈ closedZonotope ρ' C :=
      ⟨u, fun j ↦ Finset.le_sup' (fun i ↦ |u i|) (Finset.mem_univ j), htu⟩
    obtain ⟨y, hy_mem, hy_ge⟩ :=
      exists_mem_charSubtorus_loneliness_ge_of_mem_closedZonotope hn hρ'1 hcos hclosed'
    have hy_le : pointLoneliness y ≤ subtorusMaxLoneliness (charSubtorus C) := by
      refine le_csSup ⟨1 / 2, ?_⟩ ⟨y, hy_mem, rfl⟩
      rintro _ ⟨z, _, rfl⟩
      linarith [pointLoneliness_le z ⟨0, hn⟩, distInt_le_half (z ⟨0, hn⟩)]
    linarith
  obtain ⟨t_opt, u_opt, ⟨w, hw⟩, hu_opt, htu_opt⟩ :=
    exists_mem_fullParityCoset_of_mem_charSubtorus hx_mem
  have ht_closed : (fun s ↦ ((zonotopeParity C s + 2 * w s : ℤ) : ℝ)) ∈ closedZonotope ρ C := by
    refine ⟨u_opt, fun j ↦ ?_, fun s ↦ (hw s).symm.trans (htu_opt s)⟩
    rw [hu_opt j, hρ_ml, hU_eq, ← hml_eq]
    have hj : pointLoneliness x_opt ≤ distInt (x_opt j) := pointLoneliness_le x_opt j
    linarith
  refine ⟨hρ0, hρ1, hρ_ml, hdisj, w, ht_closed, ?_⟩
  intro hρ_pos g hg2 hdiv
  choose q hq using hdiv
  rcases ht_closed with ⟨u0, hu0, htu0⟩
  let c : ℝ := ((g - 2 : ℤ) : ℝ) / (g : ℝ)
  have hg_pos : (0 : ℝ) < (g : ℝ) := by exact_mod_cast (by omega : 0 < g)
  have hc_nonneg : 0 ≤ c := by
    apply div_nonneg
    · exact_mod_cast (by omega : 0 ≤ g - 2)
    · exact le_of_lt hg_pos
  have hc_lt_one : c < 1 := by
    rw [div_lt_one hg_pos]
    push_cast; linarith
  let t' : Fin d → ℝ := fun s ↦ ((zonotopeParity C s + 2 * (w s - q s) : ℤ) : ℝ)
  have ht'_cos : t' ∈ fullParityCoset C := ⟨fun s ↦ w s - q s, fun _ ↦ rfl⟩
  have ht'_open : t' ∈ openZonotope ρ C := by
    refine ⟨fun j ↦ c * u0 j, fun j ↦ ?_, fun s ↦ ?_⟩
    · rw [abs_mul, abs_of_nonneg hc_nonneg]
      calc
        c * |u0 j| ≤ c * ρ := mul_le_mul_of_nonneg_left (hu0 j) hc_nonneg
        _ < 1 * ρ := mul_lt_mul_of_pos_right hc_lt_one hρ_pos
        _ = ρ := one_mul ρ
    · have hts : (zonotopeParity C s : ℝ) + 2 * (w s : ℝ) = (g : ℝ) * (q s : ℝ) := by
        have hcast : ((zonotopeParity C s + 2 * w s : ℤ) : ℝ) = ((g * q s : ℤ) : ℝ) :=
          congrArg (Int.cast : ℤ → ℝ) (hq s)
        push_cast at hcast
        exact hcast
      have ht's : t' s = c * ((zonotopeParity C s + 2 * w s : ℤ) : ℝ) := by
        dsimp [t', c]
        push_cast
        have hgw : (zonotopeParity C s : ℝ) + 2 * ((w s : ℝ) - (q s : ℝ)) =
            ((zonotopeParity C s : ℝ) + 2 * (w s : ℝ)) - 2 * (q s : ℝ) := by ring
        rw [hgw, hts]
        field_simp [ne_of_gt hg_pos]
      have htu0_s : ((zonotopeParity C s + 2 * w s : ℤ) : ℝ) =
          ∑ j : Fin n, (C s j : ℝ) * u0 j := htu0 s
      rw [ht's, htu0_s, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hmem : t' ∈ fullParityCoset C ∩ openZonotope ρ C := ⟨ht'_cos, ht'_open⟩
  rw [hdisj] at hmem
  exact hmem

/-! ### Section 3: Kernel-Minor `3`-Runner (`2 × 3`) and `4`-Runner (`3 × 4`) Realizations -/

/-- `2 × 2` integer determinant `a₀ b₁ - a₁ b₀`. -/
def det2Int (a b : Fin 2 → ℤ) : ℤ :=
  a 0 * b 1 - a 1 * b 0

/-- `3 × 3` integer determinant of three column vectors `a, b, c : Fin 3 → ℤ`. -/
def det3Int (a b c : Fin 3 → ℤ) : ℤ :=
  a 0 * (b 1 * c 2 - b 2 * c 1) -
  a 1 * (b 0 * c 2 - b 2 * c 0) +
  a 2 * (b 0 * c 1 - b 1 * c 0)

/-- Signed `2 × 2` minor vector in `ker_ℤ(C')` for `C' : Fin 2 → Fin 3 → ℤ`. -/
def minorKernelVec2 (C' : Fin 2 → Fin 3 → ℤ) : Fin 3 → ℤ :=
  ![C' 0 1 * C' 1 2 - C' 1 1 * C' 0 2,
    -(C' 0 0 * C' 1 2 - C' 1 0 * C' 0 2),
    C' 0 0 * C' 1 1 - C' 1 0 * C' 0 1]

/-- Signed `3 × 3` minor vector in `ker_ℤ(C')` for `C' : Fin 3 → Fin 4 → ℤ`. -/
def minorKernelVec3 (C' : Fin 3 → Fin 4 → ℤ) : Fin 4 → ℤ :=
  ![det3Int (fun s ↦ C' s 1) (fun s ↦ C' s 2) (fun s ↦ C' s 3),
    -det3Int (fun s ↦ C' s 0) (fun s ↦ C' s 2) (fun s ↦ C' s 3),
    det3Int (fun s ↦ C' s 0) (fun s ↦ C' s 1) (fun s ↦ C' s 3),
    -det3Int (fun s ↦ C' s 0) (fun s ↦ C' s 1) (fun s ↦ C' s 2)]

lemma intMatVec_minorKernelVec2 (C' : Fin 2 → Fin 3 → ℤ) :
    intMatVec C' (minorKernelVec2 C') = 0 := by
  ext s
  fin_cases s <;>
    simp [intMatVec, minorKernelVec2, Fin.sum_univ_three] <;>
    ring

lemma intMatVec_minorKernelVec3 (C' : Fin 3 → Fin 4 → ℤ) :
    intMatVec C' (minorKernelVec3 C') = 0 := by
  ext s
  fin_cases s <;>
    simp [intMatVec, minorKernelVec3, det3Int, Fin.sum_univ_four] <;>
    ring

lemma kernel_proportional_minorKernelVec2 {C' : Fin 2 → Fin 3 → ℤ} {x : Fin 3 → ℝ}
    (hx : ∀ s : Fin 2, (∑ j : Fin 3, (C' s j : ℝ) * x j) = 0) (i j : Fin 3) :
    (minorKernelVec2 C' j : ℝ) * x i = (minorKernelVec2 C' i : ℝ) * x j := by
  have h0 := hx 0
  have h1 := hx 1
  simp only [Fin.sum_univ_three] at h0 h1
  have hdet_zero : ∀ a : Fin 2 → ℝ,
      ((C' 0 0 : ℝ) * x 0 + (C' 0 1 : ℝ) * x 1 + (C' 0 2 : ℝ) * x 2) * a 1 -
      ((C' 1 0 : ℝ) * x 0 + (C' 1 1 : ℝ) * x 1 + (C' 1 2 : ℝ) * x 2) * a 0 = 0 := by
    intro a; rw [h0, h1]; ring
  fin_cases i <;> fin_cases j
  · rfl
  · have h := hdet_zero (fun s ↦ (C' s 2 : ℝ))
    simp only [minorKernelVec2] at h ⊢; push_cast; linarith
  · have h := hdet_zero (fun s ↦ (C' s 1 : ℝ))
    simp only [minorKernelVec2] at h ⊢; push_cast; linarith
  · have h := hdet_zero (fun s ↦ (C' s 2 : ℝ))
    simp only [minorKernelVec2] at h ⊢; push_cast; linarith
  · rfl
  · have h := hdet_zero (fun s ↦ (C' s 0 : ℝ))
    simp only [minorKernelVec2] at h ⊢; push_cast; linarith
  · have h := hdet_zero (fun s ↦ (C' s 1 : ℝ))
    simp only [minorKernelVec2] at h ⊢; push_cast; linarith
  · have h := hdet_zero (fun s ↦ (C' s 0 : ℝ))
    simp only [minorKernelVec2] at h ⊢; push_cast; linarith
  · rfl

lemma kernel_proportional_minorKernelVec3 {C' : Fin 3 → Fin 4 → ℤ} {x : Fin 4 → ℝ}
    (hx : ∀ s : Fin 3, (∑ j : Fin 4, (C' s j : ℝ) * x j) = 0) (i j : Fin 4) :
    (minorKernelVec3 C' j : ℝ) * x i = (minorKernelVec3 C' i : ℝ) * x j := by
  have h0 := hx 0
  have h1 := hx 1
  have h2 := hx 2
  simp only [Fin.sum_univ_four] at h0 h1 h2
  have hdet_zero : ∀ a b : Fin 3 → ℝ,
      ((C' 0 0 : ℝ) * x 0 + (C' 0 1 : ℝ) * x 1 + (C' 0 2 : ℝ) * x 2 + (C' 0 3 : ℝ) * x 3) *
        (a 1 * b 2 - a 2 * b 1) -
      ((C' 1 0 : ℝ) * x 0 + (C' 1 1 : ℝ) * x 1 + (C' 1 2 : ℝ) * x 2 + (C' 1 3 : ℝ) * x 3) *
        (a 0 * b 2 - a 2 * b 0) +
      ((C' 2 0 : ℝ) * x 0 + (C' 2 1 : ℝ) * x 1 + (C' 2 2 : ℝ) * x 2 + (C' 2 3 : ℝ) * x 3) *
        (a 0 * b 1 - a 1 * b 0) = 0 := by
    intro a b
    rw [h0, h1, h2]
    ring
  fin_cases i <;> fin_cases j
  · rfl
  · have h := hdet_zero (fun s ↦ (C' s 2 : ℝ)) (fun s ↦ (C' s 3 : ℝ))
    simp only [minorKernelVec3, det3Int] at h ⊢; push_cast; linarith
  · have h := hdet_zero (fun s ↦ (C' s 1 : ℝ)) (fun s ↦ (C' s 3 : ℝ))
    simp only [minorKernelVec3, det3Int] at h ⊢; push_cast; linarith
  · have h := hdet_zero (fun s ↦ (C' s 1 : ℝ)) (fun s ↦ (C' s 2 : ℝ))
    simp only [minorKernelVec3, det3Int] at h ⊢; push_cast; linarith
  · have h := hdet_zero (fun s ↦ (C' s 2 : ℝ)) (fun s ↦ (C' s 3 : ℝ))
    simp only [minorKernelVec3, det3Int] at h ⊢; push_cast; linarith
  · rfl
  · have h := hdet_zero (fun s ↦ (C' s 0 : ℝ)) (fun s ↦ (C' s 3 : ℝ))
    simp only [minorKernelVec3, det3Int] at h ⊢; push_cast; linarith
  · have h := hdet_zero (fun s ↦ (C' s 0 : ℝ)) (fun s ↦ (C' s 2 : ℝ))
    simp only [minorKernelVec3, det3Int] at h ⊢; push_cast; linarith
  · have h := hdet_zero (fun s ↦ (C' s 1 : ℝ)) (fun s ↦ (C' s 3 : ℝ))
    simp only [minorKernelVec3, det3Int] at h ⊢; push_cast; linarith
  · have h := hdet_zero (fun s ↦ (C' s 0 : ℝ)) (fun s ↦ (C' s 3 : ℝ))
    simp only [minorKernelVec3, det3Int] at h ⊢; push_cast; linarith
  · rfl
  · have h := hdet_zero (fun s ↦ (C' s 0 : ℝ)) (fun s ↦ (C' s 1 : ℝ))
    simp only [minorKernelVec3, det3Int] at h ⊢; push_cast; linarith
  · have h := hdet_zero (fun s ↦ (C' s 1 : ℝ)) (fun s ↦ (C' s 2 : ℝ))
    simp only [minorKernelVec3, det3Int] at h ⊢; push_cast; linarith
  · have h := hdet_zero (fun s ↦ (C' s 0 : ℝ)) (fun s ↦ (C' s 2 : ℝ))
    simp only [minorKernelVec3, det3Int] at h ⊢; push_cast; linarith
  · have h := hdet_zero (fun s ↦ (C' s 0 : ℝ)) (fun s ↦ (C' s 1 : ℝ))
    simp only [minorKernelVec3, det3Int] at h ⊢; push_cast; linarith
  · rfl

/-- **General `(d + 1)`-Runner Kernel Realization**: if `v : Fin m → ℤ` (`0 < m`) satisfies
`v ≠ 0`, `intMatVec C' v = 0`, and `ker_ℝ(C') = ℝ · v`, while `0 ≤ ρ < 1`,
`colLatticeCoset C' ∩ closedZonotope ρ C'` is nonempty, and
`colLatticeCoset C' ∩ openZonotope ρ C' = ∅`, then `T_v` is a proper `1`-dimensional subtorus of
`𝕋^m` with `subtorusCenterDist T_v = ρ / 2 ∈ lonelyRunnerSpectrum 1 m`. -/
theorem kernel_line_zonotope_realization {d m : ℕ} (hm : 0 < m)
    (C' : Fin d → Fin m → ℤ) (v : Fin m → ℤ)
    (hv_nz : ∃ j₀ : Fin m, v j₀ ≠ 0)
    (hv_ker : intMatVec C' v = 0)
    (hv_span : ∀ x : Fin m → ℝ, (∀ s : Fin d, (∑ j : Fin m, (C' s j : ℝ) * x j) = 0) →
      ∀ i j : Fin m, (v j : ℝ) * x i = (v i : ℝ) * x j)
    {ρ : ℝ} (_hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hatt : (colLatticeCoset C' ∩ closedZonotope ρ C').Nonempty)
    (hdisj : colLatticeCoset C' ∩ openZonotope ρ C' = ∅) :
    ρ / 2 ∈ lonelyRunnerSpectrum 1 m := by
  rcases hv_nz with ⟨j₀, hvj₀⟩
  rcases hatt with ⟨t_star, ⟨z_star, htz⟩, ⟨u_star, hu_star, htu⟩⟩
  let x_ker : Fin m → ℝ := fun j ↦ 1 + 2 * (z_star j : ℝ) - u_star j
  have hx_ker : ∀ s : Fin d, (∑ j : Fin m, (C' s j : ℝ) * x_ker j) = 0 := by
    intro s
    have hsum : (∑ j : Fin m, (C' s j : ℝ) * x_ker j) =
        (∑ j : Fin m, (C' s j : ℝ)) + 2 * (∑ j : Fin m, (C' s j : ℝ) * (z_star j : ℝ)) -
          (∑ j : Fin m, (C' s j : ℝ) * u_star j) := by
      have ha : ∀ j : Fin m, (C' s j : ℝ) * x_ker j =
          (C' s j : ℝ) + 2 * ((C' s j : ℝ) * (z_star j : ℝ)) - (C' s j : ℝ) * u_star j := by
        intro j; dsimp [x_ker]; ring
      simp_rw [ha, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hsum, ← htu s, htz s]
    dsimp [zonotopeParity, intMatVec]
    push_cast
    ring
  have hvj₀R : (v j₀ : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hvj₀
  let τ : ℝ := x_ker j₀ / (2 * (v j₀ : ℝ))
  have hτ_eq : ∀ j : Fin m, 2 * τ * (v j : ℝ) = x_ker j := by
    intro j
    have hprop := hv_span x_ker hx_ker j j₀
    dsimp [τ]
    have : 2 * (x_ker j₀ / (2 * (v j₀ : ℝ))) * (v j : ℝ) =
        ((v j : ℝ) * x_ker j₀) / (v j₀ : ℝ) := by
      field_simp [hvj₀R]
    rw [this, ← hprop, mul_div_cancel_left₀ _ hvj₀R]
  have hv_all_nz : ∀ j : Fin m, v j ≠ 0 := by
    intro j hj0
    have hxj : x_ker j = 0 := by
      have h := hτ_eq j
      rw [hj0, Int.cast_zero, mul_zero] at h
      exact h.symm
    have hustar_eq : u_star j = ((1 + 2 * z_star j : ℤ) : ℝ) := by
      dsimp [x_ker] at hxj
      push_cast
      linarith
    have hodd_ge : (1 : ℝ) ≤ |((1 + 2 * z_star j : ℤ) : ℝ)| := by
      have hnz_int : (1 + 2 * z_star j : ℤ) ≠ 0 := by omega
      have h1 : (1 : ℤ) ≤ |1 + 2 * z_star j| := Int.one_le_abs hnz_int
      exact_mod_cast h1
    have hle : |u_star j| ≤ ρ := hu_star j
    rw [hustar_eq] at hle
    linarith
  let u_gen : Fin 1 → Fin m → ℤ := fun _ ↦ v
  have hlin : LinearIndependent ℝ (fun r : Fin 1 ↦ fun j : Fin m ↦ (u_gen r j : ℝ)) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg r
    fin_cases r
    have h0 := congrArg (fun f : Fin m → ℝ ↦ f j₀) hg
    simpa [u_gen, hvj₀R] using h0
  have hdim : IsSubtorusOfDim 1 m (subtorusFromGenerators u_gen) := ⟨u_gen, hlin, rfl⟩
  have hprop : IsProperSubtorus (subtorusFromGenerators u_gen) := by
    rw [isProperSubtorus_subtorusFromGenerators_iff]
    intro j
    exact ⟨0, hv_all_nz j⟩
  refine ⟨subtorusFromGenerators u_gen, hdim, hprop, ?_⟩
  have hrel := subtorusCenterDist_eq_half_sub_maxLoneliness hdim
  suffices hml : subtorusMaxLoneliness (subtorusFromGenerators u_gen) = (1 - ρ) / 2 by
    linarith
  apply le_antisymm
  · obtain ⟨x, hx, hml_eq, _, _, _⟩ := exists_mem_attains_loneliness_and_centerDist u_gen
    rw [← hml_eq]
    by_contra hgt
    push Not at hgt
    rcases hx with ⟨α, z, hxz⟩
    let n_fl : Fin m → ℤ := fun j ↦ ⌊x j⌋
    let u_w : Fin m → ℝ := fun j ↦ 1 + 2 * (n_fl j : ℝ) - 2 * x j
    let t_w : Fin d → ℝ := fun s ↦ ∑ j : Fin m, (C' s j : ℝ) * u_w j
    have ht_open : t_w ∈ openZonotope ρ C' := by
      refine ⟨u_w, fun j ↦ ?_, fun _ ↦ rfl⟩
      dsimp [u_w, n_fl]
      rw [abs_one_add_two_floor_sub_two_mul (x j)]
      have hj : (1 - ρ) / 2 < distInt (x j) := lt_of_lt_of_le hgt (pointLoneliness_le x j)
      linarith
    have hker_sum : ∀ s : Fin d, (∑ j : Fin m, (C' s j : ℝ) * (v j : ℝ)) = 0 := by
      intro s
      have hs := congrArg (fun f : Fin d → ℤ ↦ (f s : ℝ)) hv_ker
      dsimp [intMatVec] at hs
      push_cast at hs
      exact hs
    have ht_cos : t_w ∈ colLatticeCoset C' := by
      refine ⟨fun j ↦ n_fl j - z j, fun s ↦ ?_⟩
      dsimp [t_w, u_w]
      have hx_exp : ∀ j : Fin m, x j = α 0 * (v j : ℝ) + (z j : ℝ) := by
        intro j
        have h := hxz j
        simpa [u_gen, Fin.sum_univ_one] using h
      have h1 : (∑ j : Fin m, (C' s j : ℝ) * (1 + 2 * (n_fl j : ℝ) - 2 * x j)) =
          (∑ j : Fin m, (C' s j : ℝ)) +
            2 * (∑ j : Fin m, (C' s j : ℝ) * ((n_fl j : ℝ) - (z j : ℝ))) -
            2 * α 0 * (∑ j : Fin m, (C' s j : ℝ) * (v j : ℝ)) := by
        have ha : ∀ j : Fin m, (C' s j : ℝ) * (1 + 2 * (n_fl j : ℝ) - 2 * x j) =
            (C' s j : ℝ) + 2 * ((C' s j : ℝ) * ((n_fl j : ℝ) - (z j : ℝ))) -
              2 * α 0 * ((C' s j : ℝ) * (v j : ℝ)) := by
          intro j; rw [hx_exp j]; ring
        simp_rw [ha, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [h1, hker_sum s]
      dsimp [zonotopeParity, intMatVec]
      push_cast
      ring
    have hmem : t_w ∈ colLatticeCoset C' ∩ openZonotope ρ C' := ⟨ht_cos, ht_open⟩
    rw [hdisj] at hmem
    exact hmem
  · rw [le_subtorusMaxLoneliness_iff_exists hm hdim]
    let x_wit : Fin m → ℝ := fun j ↦ (1 - u_star j) / 2
    refine ⟨x_wit, ?_, ?_⟩
    · refine ⟨fun _ ↦ τ, -z_star, fun j ↦ ?_⟩
      simp only [Fin.sum_univ_one, Pi.neg_apply, Int.cast_neg]
      have h := hτ_eq j
      dsimp [x_wit, x_ker, u_gen] at h ⊢
      linarith
    · intro j
      have huj1 : |u_star j| ≤ 1 := (hu_star j).trans (le_of_lt hρ1)
      dsimp [x_wit]
      rw [distInt_half_sub_half_mul huj1]
      linarith [hu_star j]

/-- **`3`-Runner (`2 × 3`) Sublattice Zonotope Realization**: any rank-`2` integer matrix
`C' : Fin 2 → Fin 3 → ℤ` whose column-sublattice parity coset attains `0 ≤ ρ < 1` on
`closedZonotope ρ C'` while missing `openZonotope ρ C'` realizes `ρ / 2 ∈ S_1(𝕋^3) ⊆ S_1(𝕋^4)`. -/
theorem three_column_zonotope_realization (C' : Fin 2 → Fin 3 → ℤ)
    (hrank : ∃ j₀ : Fin 3, minorKernelVec2 C' j₀ ≠ 0)
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hatt : (colLatticeCoset C' ∩ closedZonotope ρ C').Nonempty)
    (hdisj : colLatticeCoset C' ∩ openZonotope ρ C' = ∅) :
    ρ / 2 ∈ lonelyRunnerSpectrum 1 3 ∧ ρ / 2 ∈ lonelyRunnerSpectrum 1 4 := by
  have h3 : ρ / 2 ∈ lonelyRunnerSpectrum 1 3 :=
    kernel_line_zonotope_realization (by decide : 0 < 3) C' (minorKernelVec2 C') hrank
      (intMatVec_minorKernelVec2 C') (fun _ hx ↦ kernel_proportional_minorKernelVec2 hx)
      hρ0 hρ1 hatt hdisj
  exact ⟨h3, lonelyRunnerSpectrum_one_mono_succ (by decide : 1 ≤ 3) h3⟩

/-- **`4`-Runner (`3 × 4`) Sublattice Zonotope Realization**: any rank-`3` integer matrix
`C' : Fin 3 → Fin 4 → ℤ` whose column-sublattice parity coset attains `0 ≤ ρ < 1` on
`closedZonotope ρ C'` while missing `openZonotope ρ C'` realizes `ρ / 2 ∈ S_1(𝕋^4)`. -/
theorem four_column_zonotope_realization (C' : Fin 3 → Fin 4 → ℤ)
    (hrank : ∃ j₀ : Fin 4, minorKernelVec3 C' j₀ ≠ 0)
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hatt : (colLatticeCoset C' ∩ closedZonotope ρ C').Nonempty)
    (hdisj : colLatticeCoset C' ∩ openZonotope ρ C' = ∅) :
    ρ / 2 ∈ lonelyRunnerSpectrum 1 4 :=
  kernel_line_zonotope_realization (by decide : 0 < 4) C' (minorKernelVec3 C') hrank
    (intMatVec_minorKernelVec3 C') (fun _ hx ↦ kernel_proportional_minorKernelVec3 hx)
    hρ0 hρ1 hatt hdisj

end TruthMines.LonelyRunnerCodimensionThree
