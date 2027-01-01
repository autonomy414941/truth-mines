module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

public import Mathlib.Algebra.BigOperators.Field

public import TruthMines.Core.Geometry.UnitCircleDistance

public import TruthMines.Results.LonelyRunnerCodimensionThree.Statement
public import TruthMines.Results.LonelyRunnerCodimensionThree.ThreeRunners
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dimension.RankNullity
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.Data.Fin.SuccPred
public import Mathlib.Algebra.EuclideanDomain.Int
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Order.IntermediateValue

open TruthMines.Core.Geometry.UnitCircleDistance

set_option autoImplicit false

/-!
# Higher-Dimensional Lonely Runner Subtorus Spectra, Character Duality, and Coalescing

Exact formalization of the higher-dimensional Lonely Runner view-obstruction spectra `S_k(𝕋^n)`
of Giri & Kravitz (*Math. Proc. Cambridge Philos. Soc.* 180(2), 2026, 343–361, §1.4 & Problem 1.6)
and Trakulthongchai (`arXiv:2611.38398v1`, §1.1 & Conjecture 1.1):

* `subtorusFromGenerators u`, `IsSubtorusOfDim k n U`, `IsProperSubtorus U`, and
  `HasFreeCoordinate U`: connected `k`-dimensional subtori of `(ℝ/ℤ)^n` lifted to `ℤ^n`-periodic
  subsets of `ℝ^n`.
* `pointCenterDist`, `pointLoneliness`, `subtorusCenterDist` (`D(U)`), `subtorusMaxLoneliness`
  (`ML(U)`), and `lonelyRunnerSpectrum k n` (`S_k(𝕋^n)`): compactness attainment on `[0, 1]^k`
  and exact duality `D(U) = 1 / 2 - ML(U)`.
* Saturated integer-lattice Smith normal form duality between `IsSubtorusOfDim k n U` and
  surjective character matrices `C : Fin (n - k) → Fin n → ℤ`.
* Purely algebraic rational maximum-slope proof of the subtorus coalescing theorem and the
  codimension-`≤ 2` threshold `ML(Δ₀) ≥ 1 / 4` (`D(Δ₀) ≤ 1 / 4`).
-/

@[expose] public section

namespace TruthMines.LonelyRunnerCodimensionThree

open scoped BigOperators
open Module

/-! ### Section 1: Subtori of `(ℝ/ℤ)^n`, `D(U)`, `ML(U)`, and `S_k(𝕋^n)` -/

/-! ### Basic pointwise, compactness, and properness lemmas -/

lemma zero_mem_subtorusFromGenerators {k n : ℕ} (u : Fin k → Fin n → ℤ) :
    (0 : Fin n → ℝ) ∈ subtorusFromGenerators u :=
  ⟨0, 0, fun i ↦ by simp⟩

lemma add_int_mem_subtorusFromGenerators {k n : ℕ} {u : Fin k → Fin n → ℤ}
    {x : Fin n → ℝ} (hx : x ∈ subtorusFromGenerators u) (w : Fin n → ℤ) :
    (fun i ↦ x i + (w i : ℝ)) ∈ subtorusFromGenerators u := by
  rcases hx with ⟨α, z, hxz⟩
  refine ⟨α, z + w, fun i ↦ ?_⟩
  dsimp only
  rw [hxz i]
  simp [Pi.add_apply]
  ring

private lemma univ_fin_nonempty_iff {n : ℕ} :
    (Finset.univ : Finset (Fin n)).Nonempty ↔ 0 < n := by
  constructor
  · rintro ⟨i, _⟩; exact Nat.pos_of_ne_zero (fun h0 ↦ Fin.elim0 (h0 ▸ i))
  · intro hn; exact ⟨⟨0, hn⟩, Finset.mem_univ _⟩

lemma le_pointLoneliness_iff {n : ℕ} (hn : 0 < n) {δ : ℝ} {x : Fin n → ℝ} :
    δ ≤ pointLoneliness x ↔ ∀ i : Fin n, δ ≤ distInt (x i) := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := univ_fin_nonempty_iff.mpr hn
  simp only [pointLoneliness, hne, ↓reduceDIte, Finset.le_inf'_iff, Finset.mem_univ,
    forall_true_left]

lemma pointLoneliness_le {n : ℕ} (x : Fin n → ℝ) (i : Fin n) :
    pointLoneliness x ≤ distInt (x i) := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨i, Finset.mem_univ i⟩
  simp only [pointLoneliness, hne, ↓reduceDIte]
  exact Finset.inf'_le _ (Finset.mem_univ i)

lemma pointCenterDist_le_iff {n : ℕ} (hn : 0 < n) {d : ℝ} {x : Fin n → ℝ} :
    pointCenterDist x ≤ d ↔ ∀ i : Fin n, distInt (x i - 1 / 2) ≤ d := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := univ_fin_nonempty_iff.mpr hn
  simp only [pointCenterDist, hne, ↓reduceDIte, Finset.sup'_le_iff, Finset.mem_univ,
    forall_true_left]

lemma le_pointCenterDist {n : ℕ} (x : Fin n → ℝ) (i : Fin n) :
    distInt (x i - 1 / 2) ≤ pointCenterDist x := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨i, Finset.mem_univ i⟩
  simp only [pointCenterDist, hne, ↓reduceDIte]
  exact Finset.le_sup' (fun j : Fin n ↦ distInt (x j - 1 / 2)) (Finset.mem_univ i)

lemma pointCenterDist_eq_half_sub_pointLoneliness {n : ℕ} (x : Fin n → ℝ) :
    pointCenterDist x = 1 / 2 - pointLoneliness x := by
  by_cases hn : 0 < n
  · apply le_antisymm
    · rw [pointCenterDist_le_iff hn]
      intro i
      rw [distInt_sub_half]
      linarith [pointLoneliness_le x i]
    · have hle : 1 / 2 - pointCenterDist x ≤ pointLoneliness x := by
        rw [le_pointLoneliness_iff hn]
        intro i
        have h := le_pointCenterDist x i
        rw [distInt_sub_half] at h
        linarith
      linarith
  · have hnot : ¬ (Finset.univ : Finset (Fin n)).Nonempty :=
      fun h ↦ hn (univ_fin_nonempty_iff.mp h)
    simp only [pointCenterDist, pointLoneliness, hnot, ↓reduceDIte]
    ring

lemma continuous_pointLoneliness {n : ℕ} : Continuous (pointLoneliness (n := n)) := by
  rw [Metric.continuous_iff]
  intro x ε hε
  refine ⟨ε, hε, fun y hy ↦ ?_⟩
  rw [Real.dist_eq]
  by_cases hn : 0 < n
  · have hbd : ∀ (a b : Fin n → ℝ),
        pointLoneliness a - pointLoneliness b ≤ dist a b := by
      intro a b
      have hle : pointLoneliness a - dist a b ≤ pointLoneliness b := by
        rw [le_pointLoneliness_iff hn]
        intro i
        have h1 := pointLoneliness_le a i
        have h2 := abs_distInt_sub_distInt_le (a i) (b i)
        have h3 : |a i - b i| ≤ dist a b := by
          simpa [Real.dist_eq] using dist_le_pi_dist a b i
        have h4 := (abs_le.mp (le_trans h2 h3)).2
        linarith
      linarith
    have hle_dist : |pointLoneliness y - pointLoneliness x| ≤ dist y x := by
      rw [abs_sub_le_iff]
      refine ⟨hbd y x, ?_⟩
      rw [dist_comm]
      exact hbd x y
    exact lt_of_le_of_lt hle_dist hy
  · have hnot : ¬ (Finset.univ : Finset (Fin n)).Nonempty :=
      fun h ↦ hn (univ_fin_nonempty_iff.mp h)
    simp only [pointLoneliness, hnot, ↓reduceDIte, sub_self, abs_zero]
    exact hε

/-- Compactness attainment: on every `subtorusFromGenerators u`, `pointLoneliness` attains its
maximum at some `x ∈ subtorusFromGenerators u`, equal to `subtorusMaxLoneliness`, and
`pointCenterDist` attains its minimum at the same `x`, equal to `subtorusCenterDist`. -/
lemma exists_mem_attains_loneliness_and_centerDist {k n : ℕ} (u : Fin k → Fin n → ℤ) :
    ∃ x ∈ subtorusFromGenerators u,
      pointLoneliness x = subtorusMaxLoneliness (subtorusFromGenerators u) ∧
      pointCenterDist x = subtorusCenterDist (subtorusFromGenerators u) ∧
      (∀ y ∈ subtorusFromGenerators u, pointLoneliness y ≤ pointLoneliness x) ∧
      (∀ y ∈ subtorusFromGenerators u, pointCenterDist x ≤ pointCenterDist y) := by
  let K : Set (Fin k → ℝ) := Set.pi Set.univ (fun _ ↦ Set.Icc (0 : ℝ) 1)
  have hK_comp : IsCompact K := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hK_ne : K.Nonempty := ⟨0, fun _ _ ↦ ⟨le_rfl, zero_le_one⟩⟩
  let φ : (Fin k → ℝ) → (Fin n → ℝ) := fun α i ↦ ∑ r : Fin k, α r * (u r i : ℝ)
  have hφ_cont : Continuous φ :=
    continuous_pi fun i ↦ continuous_finsetSum _ fun r _ ↦
      (continuous_apply r).mul continuous_const
  have hf_cont : ContinuousOn (pointLoneliness ∘ φ) K :=
    (continuous_pointLoneliness.comp hφ_cont).continuousOn
  rcases hK_comp.exists_isMaxOn hK_ne hf_cont with ⟨α₀, hα₀K, hmax⟩
  let x₀ := φ α₀
  have hx₀_mem : x₀ ∈ subtorusFromGenerators u := ⟨α₀, 0, fun i ↦ by simp [x₀, φ]⟩
  have hbound : ∀ y ∈ subtorusFromGenerators u, pointLoneliness y ≤ pointLoneliness x₀ := by
    rintro y ⟨α, z, hy⟩
    let α' : Fin k → ℝ := fun r ↦ Int.fract (α r)
    have hα'K : α' ∈ K := fun r _ ↦ ⟨Int.fract_nonneg _, le_of_lt (Int.fract_lt_one _)⟩
    have hpt_eq : pointLoneliness y = pointLoneliness (φ α') := by
      have hdist_eq : ∀ i : Fin n, distInt (y i) = distInt (φ α' i) := by
        intro i
        let m : ℤ := (∑ r : Fin k, ⌊α r⌋ * u r i) + z i
        have hyi : y i = φ α' i + (m : ℝ) := by
          rw [hy i]
          dsimp [φ, α', m]
          push_cast
          have hsum : ∑ r : Fin k, α r * (u r i : ℝ) =
              ∑ r : Fin k, ((⌊α r⌋ : ℝ) + Int.fract (α r)) * (u r i : ℝ) := by
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            rw [Int.floor_add_fract]
          rw [hsum]
          have hsplit : ∑ r : Fin k, ((⌊α r⌋ : ℝ) + Int.fract (α r)) * (u r i : ℝ) =
              (∑ r : Fin k, Int.fract (α r) * (u r i : ℝ)) +
              (∑ r : Fin k, (⌊α r⌋ : ℝ) * (u r i : ℝ)) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun r _ ↦ by ring
          linarith
        rw [hyi, distInt_add_int]
      by_cases hn : 0 < n
      · apply le_antisymm
        · rw [le_pointLoneliness_iff hn]
          intro i; rw [← hdist_eq i]; exact pointLoneliness_le y i
        · rw [le_pointLoneliness_iff hn]
          intro i; rw [hdist_eq i]; exact pointLoneliness_le (φ α') i
      · have hnot : ¬ (Finset.univ : Finset (Fin n)).Nonempty :=
          fun h ↦ hn (univ_fin_nonempty_iff.mp h)
        simp only [pointLoneliness, hnot, ↓reduceDIte]
    rw [hpt_eq]
    exact hmax hα'K
  have hsup : pointLoneliness x₀ = subtorusMaxLoneliness (subtorusFromGenerators u) := by
    unfold subtorusMaxLoneliness
    symm
    refine IsGreatest.csSup_eq ⟨⟨x₀, hx₀_mem, rfl⟩, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    exact hbound y hy
  have hbound_c : ∀ y ∈ subtorusFromGenerators u, pointCenterDist x₀ ≤ pointCenterDist y := by
    intro y hy
    rw [pointCenterDist_eq_half_sub_pointLoneliness,
      pointCenterDist_eq_half_sub_pointLoneliness]
    linarith [hbound y hy]
  have hinf : pointCenterDist x₀ = subtorusCenterDist (subtorusFromGenerators u) := by
    unfold subtorusCenterDist
    symm
    refine IsLeast.csInf_eq ⟨⟨x₀, hx₀_mem, rfl⟩, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    exact hbound_c y hy
  exact ⟨x₀, hx₀_mem, hsup, hinf, hbound, hbound_c⟩

lemma subtorusCenterDist_eq_half_sub_maxLoneliness {n : ℕ} {U : Set (Fin n → ℝ)}
    {k : ℕ} (hU : IsSubtorusOfDim k n U) :
    subtorusCenterDist U = 1 / 2 - subtorusMaxLoneliness U := by
  rcases hU with ⟨u, _, rfl⟩
  rcases exists_mem_attains_loneliness_and_centerDist u with ⟨x₀, _, hml, hd, _, _⟩
  rw [← hml, ← hd, pointCenterDist_eq_half_sub_pointLoneliness]

lemma subtorusCenterDist_le_iff_exists {k n : ℕ} (hn : 0 < n) {U : Set (Fin n → ℝ)}
    (hU : IsSubtorusOfDim k n U) {δ : ℝ} :
    subtorusCenterDist U ≤ 1 / 2 - δ ↔ ∃ x ∈ U, ∀ i : Fin n, δ ≤ distInt (x i) := by
  rcases hU with ⟨u, _, rfl⟩
  rcases exists_mem_attains_loneliness_and_centerDist u with ⟨x₀, hx₀, _, hd, hb_ml, _⟩
  rw [← hd, pointCenterDist_eq_half_sub_pointLoneliness]
  constructor
  · intro hle
    have hδ : δ ≤ pointLoneliness x₀ := by linarith
    exact ⟨x₀, hx₀, (le_pointLoneliness_iff hn).mp hδ⟩
  · rintro ⟨y, hy, hyδ⟩
    have h1 : δ ≤ pointLoneliness y := (le_pointLoneliness_iff hn).mpr hyδ
    have h2 : pointLoneliness y ≤ pointLoneliness x₀ := hb_ml y hy
    linarith

lemma le_subtorusMaxLoneliness_iff_exists {k n : ℕ} (hn : 0 < n) {U : Set (Fin n → ℝ)}
    (hU : IsSubtorusOfDim k n U) {δ : ℝ} :
    δ ≤ subtorusMaxLoneliness U ↔ ∃ x ∈ U, ∀ i : Fin n, δ ≤ distInt (x i) := by
  rw [← subtorusCenterDist_le_iff_exists hn hU,
    subtorusCenterDist_eq_half_sub_maxLoneliness hU]
  constructor <;> intro h <;> linarith

/-- If no column of `u : Fin k → Fin n → ℤ` is identically zero, some integer linear combination
of the rows of `u` is nonzero in every coordinate. -/
lemma exists_linear_comb_all_nonzero {k n : ℕ} (u : Fin k → Fin n → ℤ)
    (hcol : ∀ i : Fin n, ∃ r : Fin k, u r i ≠ 0) :
    ∃ c : Fin k → ℤ, ∀ i : Fin n, (∑ r : Fin k, c r * u r i) ≠ 0 := by
  let B : ℤ := 1 + ∑ r : Fin k, ∑ i : Fin n, |u r i|
  let M : ℤ := 2 * B
  have hB_pos : 1 ≤ B := by
    have : 0 ≤ ∑ r : Fin k, ∑ i : Fin n, |u r i| :=
      Finset.sum_nonneg fun r _ ↦ Finset.sum_nonneg fun i _ ↦ abs_nonneg _
    linarith
  refine ⟨fun r ↦ M ^ (r : ℕ), fun i ↦ ?_⟩
  let S : Finset (Fin k) := Finset.univ.filter fun r ↦ u r i ≠ 0
  have hS_ne : S.Nonempty := by
    rcases hcol i with ⟨r, hr⟩
    exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr⟩⟩
  let r₀ := S.max' hS_ne
  have hr₀_mem : r₀ ∈ S := Finset.max'_mem S hS_ne
  have hr₀_nz : u r₀ i ≠ 0 := (Finset.mem_filter.mp hr₀_mem).2
  have habs_r₀ : 1 ≤ |u r₀ i| := Int.one_le_abs hr₀_nz
  have hhi : ∀ r : Fin k, r₀ < r → u r i = 0 := by
    intro r hlt
    by_contra hnz
    have hm : r ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ r, hnz⟩
    exact not_le_of_gt hlt (Finset.le_max' S r hm)
  have hterm_le : ∀ r : Fin k, |u r i| ≤ B - 1 := by
    intro r
    have h1 : |u r i| ≤ ∑ j : Fin n, |u r j| :=
      Finset.single_le_sum (f := fun j : Fin n ↦ |u r j|)
        (fun j _ ↦ abs_nonneg _) (Finset.mem_univ i)
    have h2 : ∑ j : Fin n, |u r j| ≤ ∑ s : Fin k, ∑ j : Fin n, |u s j| :=
      Finset.single_le_sum (f := fun s : Fin k ↦ ∑ j : Fin n, |u s j|)
        (fun s _ ↦ Finset.sum_nonneg fun j _ ↦ abs_nonneg _)
        (Finset.mem_univ r)
    dsimp [B]; linarith
  have hsplit : (∑ r : Fin k, M ^ (r : ℕ) * u r i) = M ^ (r₀ : ℕ) * u r₀ i +
      ∑ r ∈ Finset.univ.filter (fun r : Fin k ↦ r < r₀), M ^ (r : ℕ) * u r i := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun r : Fin k ↦ r < r₀)]
    have hrest : ∑ r ∈ Finset.univ.filter (fun r : Fin k ↦ ¬ r < r₀), M ^ (r : ℕ) * u r i =
        M ^ (r₀ : ℕ) * u r₀ i := by
      rw [Finset.sum_eq_single r₀]
      · intro r hr hne
        have hge : r₀ ≤ r := not_lt.mp (Finset.mem_filter.mp hr).2
        have hgt : r₀ < r := lt_of_le_of_ne hge (Ne.symm hne)
        simp [hhi r hgt]
      · intro hnot
        exact (hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ r₀, lt_irrefl r₀⟩)).elim
    linarith
  have hgeom : ∀ d : ℕ, (∑ m ∈ Finset.range d, M ^ m * (B - 1)) < M ^ d := by
    intro d
    induction d with
    | zero => simp
    | succ d ih =>
      rw [Finset.sum_range_succ, pow_succ]
      have hMd_pos : 0 < M ^ d := pow_pos (by dsimp [M]; omega) d
      dsimp [M] at ih ⊢
      nlinarith
  have hsmall_le :
      |∑ r ∈ Finset.univ.filter (fun r : Fin k ↦ r < r₀), M ^ (r : ℕ) * u r i| ≤
        ∑ m ∈ Finset.range (r₀ : ℕ), M ^ m * (B - 1) := by
    let J := Finset.univ.filter (fun r : Fin k ↦ r < r₀)
    calc
      |∑ r ∈ J, M ^ (r : ℕ) * u r i|
        ≤ ∑ r ∈ J, |M ^ (r : ℕ) * u r i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ r ∈ J, M ^ (r : ℕ) * (B - 1) := by
          refine Finset.sum_le_sum fun r _ ↦ ?_
          have hM_nn : 0 ≤ M ^ (r : ℕ) := pow_nonneg (by dsimp [M]; omega) _
          rw [abs_mul, abs_of_nonneg hM_nn]
          exact Int.mul_le_mul_of_nonneg_left (hterm_le r) hM_nn
      _ = ∑ m ∈ J.image (fun r : Fin k ↦ (r : ℕ)), M ^ m * (B - 1) := by
          symm
          exact Finset.sum_image fun r₁ _ r₂ _ h ↦ Fin.ext h
      _ ≤ ∑ m ∈ Finset.range (r₀ : ℕ), M ^ m * (B - 1) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun m _ _ ↦
            Int.mul_nonneg (pow_nonneg (by dsimp [M]; omega) m) (by omega))
          intro m hm
          rcases Finset.mem_image.mp hm with ⟨r, hr, rfl⟩
          exact Finset.mem_range.mpr (Finset.mem_filter.mp hr).2
  have hlt_main :
      |∑ r ∈ Finset.univ.filter (fun r : Fin k ↦ r < r₀), M ^ (r : ℕ) * u r i| <
        |M ^ (r₀ : ℕ) * u r₀ i| := by
    have hM_pos : 0 < M ^ (r₀ : ℕ) := pow_pos (by dsimp [M]; omega) _
    rw [abs_mul, abs_of_pos hM_pos]
    calc
      |∑ r ∈ Finset.univ.filter (fun r : Fin k ↦ r < r₀), M ^ (r : ℕ) * u r i|
        < M ^ (r₀ : ℕ) := lt_of_le_of_lt hsmall_le (hgeom (r₀ : ℕ))
      _ = M ^ (r₀ : ℕ) * 1 := (mul_one _).symm
      _ ≤ M ^ (r₀ : ℕ) * |u r₀ i| := Int.mul_le_mul_of_nonneg_left habs_r₀ (le_of_lt hM_pos)
  intro hV0
  rw [hsplit] at hV0
  have habs_eq :
      |∑ r ∈ Finset.univ.filter (fun r : Fin k ↦ r < r₀), M ^ (r : ℕ) * u r i| =
        |M ^ (r₀ : ℕ) * u r₀ i| := by
    have : ∑ r ∈ Finset.univ.filter (fun r : Fin k ↦ r < r₀), M ^ (r : ℕ) * u r i =
        -(M ^ (r₀ : ℕ) * u r₀ i) := by omega
    rw [this, abs_neg]
  exact ne_of_lt hlt_main habs_eq

/-- Properness criterion on integer generators: `subtorusFromGenerators u` is proper if and only
if no coordinate column of `u` is identically zero. -/
lemma isProperSubtorus_subtorusFromGenerators_iff {k n : ℕ} (u : Fin k → Fin n → ℤ) :
    IsProperSubtorus (subtorusFromGenerators u) ↔ ∀ i : Fin n, ∃ r : Fin k, u r i ≠ 0 := by
  constructor
  · rintro ⟨x, ⟨α, z, hx⟩, hpos⟩ i
    by_contra hall
    have hall' : ∀ r : Fin k, u r i = 0 := fun r ↦ by
      by_contra hnz; exact hall ⟨r, hnz⟩
    have hxi : x i = (z i : ℝ) := by
      rw [hx i]
      have : (∑ r : Fin k, α r * (u r i : ℝ)) = 0 :=
        Finset.sum_eq_zero fun r _ ↦ by simp [hall' r]
      linarith
    have := hpos i
    rw [hxi, distInt_int_cast] at this
    exact lt_irrefl 0 this
  · intro hcol
    rcases exists_linear_comb_all_nonzero u hcol with ⟨c, hV_nz⟩
    let V : Fin n → ℤ := fun i ↦ ∑ r : Fin k, c r * u r i
    let D : ℤ := 1 + 2 * ∑ i : Fin n, |V i|
    have hD_pos : 0 < D := by
      have : 0 ≤ ∑ i : Fin n, |V i| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      dsimp [D]; omega
    let t : ℝ := 1 / (D : ℝ)
    refine ⟨fun i ↦ t * (V i : ℝ), ?_, ?_⟩
    · refine ⟨fun r ↦ t * (c r : ℝ), 0, fun i ↦ ?_⟩
      dsimp [V]
      push_cast
      simp [Finset.mul_sum, mul_assoc]
    · intro i
      have hVi_le : |V i| ≤ ∑ j : Fin n, |V j| :=
        Finset.single_le_sum (f := fun j : Fin n ↦ |V j|)
          (fun j _ ↦ abs_nonneg _) (Finset.mem_univ i)
      have h2Vi_lt : 2 * |V i| < D := by dsimp [D]; omega
      have hVi_nz : (V i : ℝ) ≠ 0 := by exact_mod_cast hV_nz i
      have hDR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD_pos
      rw [distInt_pos_iff_not_int]
      rintro ⟨z, hz⟩
      dsimp only at hz
      have habs_lt : |t * (V i : ℝ)| < 1 := by
        dsimp [t]
        rw [one_div_mul_eq_div, abs_div, abs_of_pos hDR, div_lt_one hDR]
        have : |(V i : ℝ)| = ((|V i| : ℤ) : ℝ) := by exact_mod_cast (rfl : |V i| = |V i|)
        rw [this]
        have hltD : |V i| < D := by omega
        exact_mod_cast hltD
      have hz0 : z = 0 := by
        rw [hz] at habs_lt
        have habs_z : ((|z| : ℤ) : ℝ) < ((1 : ℤ) : ℝ) := by simpa using habs_lt
        have h1 : |z| < 1 := Int.cast_lt.mp habs_z
        cases le_total 0 z with
        | inl hnn => rw [abs_of_nonneg hnn] at h1; omega
        | inr hnp => rw [abs_of_nonpos hnp] at h1; omega
      rw [hz0] at hz
      dsimp [t] at hz
      have : (V i : ℝ) = 0 := by
        have hmul := congrArg (· * (D : ℝ)) hz
        push_cast at hmul
        field_simp [ne_of_gt hDR] at hmul
        linarith
      exact hVi_nz this

/-! ### Section 2: Saturated Integer Lattices and Surjective Character-Matrix Duality -/

/-- Integer matrix-vector product `(C z)_s = ∑_j C_{s, j} z_j`. -/
def intMatVec {d n : ℕ} (C : Fin d → Fin n → ℤ) (z : Fin n → ℤ) : Fin d → ℤ :=
  fun s ↦ ∑ j : Fin n, C s j * z j

/-- Closed subgroup `{x ∈ ℝ^n : C x ∈ ℤ^d}` cut out by an integer character matrix `C`. -/
def charSubtorus {d n : ℕ} (C : Fin d → Fin n → ℤ) : Set (Fin n → ℝ) :=
  {x | ∀ s : Fin d, ∃ m : ℤ, (∑ j : Fin n, (C s j : ℝ) * x j) = (m : ℝ)}

/-- A `ℤ`-submodule `N ≤ ℤ^n` is *saturated* if `m • z ∈ N` (`m ≠ 0`) implies `z ∈ N`. -/
def IsSaturatedIntSubmodule {n : ℕ} (N : Submodule ℤ (Fin n → ℤ)) : Prop :=
  ∀ (m : ℤ) (z : Fin n → ℤ), m ≠ 0 → m • z ∈ N → z ∈ N

/-- Smith normal form for saturated submodules of `ℤ^n`: every saturated submodule `N ≤ ℤ^n` is
spanned by the first `k` vectors of a global `ℤ`-basis `bM` of `ℤ^n` (`k ≤ n`). -/
lemma exists_basis_of_saturated {n : ℕ} (N : Submodule ℤ (Fin n → ℤ))
    (hsat : IsSaturatedIntSubmodule N) :
    ∃ (k : ℕ) (hkn : k ≤ n) (bM : Basis (Fin n) ℤ (Fin n → ℤ)),
      N = Submodule.span ℤ (Set.range fun r : Fin k ↦ bM (Fin.castLE hkn r)) := by
  obtain ⟨k, o, hko, bO, bN, a, ha⟩ :=
    N.exists_smith_normal_form_of_le (Pi.basisFun ℤ (Fin n)) ⊤ le_top
  have hno : n = o := by
    let bM0 : Basis (Fin o) ℤ (Fin n → ℤ) := bO.map (LinearEquiv.ofTop ⊤ rfl)
    have h1 := Module.finrank_eq_card_basis bM0
    have h2 := Module.finrank_eq_card_basis (Pi.basisFun ℤ (Fin n))
    simp at h1 h2
    omega
  subst hno
  let bM : Basis (Fin n) ℤ (Fin n → ℤ) := bO.map (LinearEquiv.ofTop ⊤ rfl)
  have hsnf : ∀ r : Fin k, (bN r : Fin n → ℤ) = a r • bM (Fin.castLE hko r) := by
    intro r; simpa [bM] using ha r
  refine ⟨k, hko, bM, le_antisymm ?_ ?_⟩
  · intro z hz
    have hrepr := bN.sum_repr ⟨z, hz⟩
    have hz_eq : z = ∑ r : Fin k, (bN.repr ⟨z, hz⟩ r * a r) • bM (Fin.castLE hko r) := by
      have hcoe := congrArg (Subtype.val : N → (Fin n → ℤ)) hrepr.symm
      rw [AddSubmonoidClass.coe_finsetSum] at hcoe
      refine hcoe.trans ?_
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      change bN.repr ⟨z, hz⟩ r • (bN r : Fin n → ℤ) = _
      rw [hsnf r, smul_smul]
    rw [hz_eq]
    refine Submodule.sum_mem _ fun r _ ↦ Submodule.smul_mem _ _ ?_
    exact Submodule.subset_span ⟨r, rfl⟩
  · rw [Submodule.span_le]
    rintro _ ⟨r, rfl⟩
    have hbn_nz : (bN r : Fin n → ℤ) ≠ 0 := by
      intro h0
      exact bN.ne_zero r (Subtype.ext h0)
    have ha_nz : a r ≠ 0 := by
      intro h0
      rw [hsnf r, h0, zero_smul] at hbn_nz
      exact hbn_nz rfl
    have hmem : a r • bM (Fin.castLE hko r) ∈ N := by
      rw [← hsnf r]; exact (bN r).2
    exact hsat (a r) (bM (Fin.castLE hko r)) ha_nz hmem

/-- Exact matrix inverse identities for any `ℤ`-basis `bM` of `ℤ^n`, castable to `ℚ` and `ℝ`. -/
lemma int_basis_dual_identities {n : ℕ} (bM : Basis (Fin n) ℤ (Fin n → ℤ)) :
    let A : Fin n → Fin n → ℤ := fun i j ↦ bM i j
    let B : Fin n → Fin n → ℤ := fun j i ↦ bM.repr (Pi.single j 1) i
    (∀ i i' : Fin n, (∑ j : Fin n, B j i' * A i j) = if i = i' then 1 else 0) ∧
    (∀ j j' : Fin n, (∑ i : Fin n, B j i * A i j') = if j = j' then 1 else 0) := by
  intro A B
  constructor
  · intro i i'
    have h1 : bM i = ∑ j : Fin n, A i j • (Pi.single j 1 : Fin n → ℤ) := by
      ext j
      simp [A, Finset.sum_apply, Pi.single_apply]
    have h2 := congrArg (fun v ↦ bM.repr v i') h1
    rw [bM.repr_self, Finsupp.single_apply] at h2
    rw [map_sum] at h2
    have h3 : (∑ x : Fin n, bM.repr (A i x • Pi.single x 1)) i' =
        ∑ j : Fin n, A i j * B j i' := by
      rw [Finsupp.finsetSum_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [LinearEquiv.map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
    calc
      ∑ j : Fin n, B j i' * A i j = ∑ j : Fin n, A i j * B j i' :=
        Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
      _ = if i = i' then 1 else 0 := (h2.trans h3).symm
  · intro j j'
    have h1 := bM.sum_repr (Pi.single j 1)
    have h2 := congrArg (fun v ↦ v j') h1
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply] at h2
    simpa [A, B, eq_comm] using h2

/-- Casting a `ℤ`-basis `bM` of `ℤ^n` to a field `K` (`ℚ` or `ℝ`) yields a `K`-basis of `K^n`. -/
noncomputable def fieldBasisOfIntBasis {n : ℕ} (K : Type*) [Field K] [CharZero K]
    (bM : Basis (Fin n) ℤ (Fin n → ℤ)) : Basis (Fin n) K (Fin n → K) :=
  Basis.ofEquivFun
    { toFun := fun x i ↦ ∑ j : Fin n, ((bM.repr (Pi.single j 1) i : ℤ) : K) * x j
      map_add' := fun x y ↦ by
        ext i; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c x ↦ by
        ext i; simp [Finset.mul_sum, mul_left_comm]
      invFun := fun y j ↦ ∑ i : Fin n, y i * ((bM i j : ℤ) : K)
      left_inv := fun x ↦ by
        rcases int_basis_dual_identities bM with ⟨_, hBA⟩
        ext j'
        dsimp only
        calc
          ∑ i : Fin n, (∑ j : Fin n, ((bM.repr (Pi.single j 1) i : ℤ) : K) * x j) *
              ((bM i j' : ℤ) : K)
            = ∑ j : Fin n, x j *
                (∑ i : Fin n, ((bM.repr (Pi.single j 1) i : ℤ) : K) * ((bM i j' : ℤ) : K)) := by
              simp_rw [Finset.sum_mul]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ ↦ by ring
          _ = x j' := by
              have h_id : ∀ j : Fin n,
                  (∑ i : Fin n, ((bM.repr (Pi.single j 1) i : ℤ) : K) * ((bM i j' : ℤ) : K)) =
                    if j = j' then 1 else 0 := by
                intro j
                have hZ := hBA j j'
                have hK : ((∑ i : Fin n, bM.repr (Pi.single j 1) i * bM i j' : ℤ) : K) =
                    ((if j = j' then (1 : ℤ) else 0 : ℤ) : K) := by exact_mod_cast hZ
                push_cast at hK
                simpa using hK
              simp [h_id]
      right_inv := fun y ↦ by
        rcases int_basis_dual_identities bM with ⟨hAB, _⟩
        ext i'
        dsimp only
        calc
          ∑ j : Fin n, ((bM.repr (Pi.single j 1) i' : ℤ) : K) *
              (∑ i : Fin n, y i * ((bM i j : ℤ) : K))
            = ∑ i : Fin n, y i *
                (∑ j : Fin n, ((bM.repr (Pi.single j 1) i' : ℤ) : K) * ((bM i j : ℤ) : K)) := by
              simp_rw [Finset.mul_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              refine Finset.sum_congr rfl fun j _ ↦ by ring
          _ = y i' := by
              have h_id : ∀ i : Fin n,
                  (∑ j : Fin n, ((bM.repr (Pi.single j 1) i' : ℤ) : K) * ((bM i j : ℤ) : K)) =
                    if i = i' then 1 else 0 := by
                intro i
                have hZ := hAB i i'
                have hK : ((∑ j : Fin n, bM.repr (Pi.single j 1) i' * bM i j : ℤ) : K) =
                    ((if i = i' then (1 : ℤ) else 0 : ℤ) : K) := by exact_mod_cast hZ
                push_cast at hK
                simpa using hK
              simp [h_id] }

@[simp]
lemma fieldBasisOfIntBasis_apply {n : ℕ} (K : Type*) [Field K] [CharZero K]
    (bM : Basis (Fin n) ℤ (Fin n → ℤ)) (i : Fin n) (j : Fin n) :
    fieldBasisOfIntBasis K bM i j = ((bM i j : ℤ) : K) := by
  let e : (Fin n → K) ≃ₗ[K] (Fin n → K) := (fieldBasisOfIntBasis K bM).equivFun
  have h1 : fieldBasisOfIntBasis K bM = Basis.ofEquivFun e := by
    dsimp [e]; exact (Basis.ofEquivFun_equivFun _).symm
  rw [h1]
  have h2 := congrArg (fun f : Fin n → (Fin n → K) ↦ f i j) (Basis.coe_ofEquivFun e)
  rw [h2]
  have h3 : e.symm (Pi.single i (1 : K)) j =
      ∑ i' : Fin n, (Pi.single i (1 : K) : Fin n → K) i' * ((bM i' j : ℤ) : K) := by
    dsimp [e, fieldBasisOfIntBasis]
    rw [Basis.equivFun_ofEquivFun]
    rfl
  rw [h3]
  simp [Pi.single_apply]

@[simp]
lemma fieldBasisOfIntBasis_repr_apply {n : ℕ} (K : Type*) [Field K] [CharZero K]
    (bM : Basis (Fin n) ℤ (Fin n → ℤ)) (x : Fin n → K) (i : Fin n) :
    (fieldBasisOfIntBasis K bM).repr x i =
      ∑ j : Fin n, ((bM.repr (Pi.single j 1) i : ℤ) : K) * x j :=
  rfl

/-- **Direction 1 of Character-Matrix Duality**: every `k`-dimensional subtorus `U ⊆ (ℝ/ℤ)^n` has
`k ≤ n` and admits a surjective integer character matrix `C : Fin (n - k) → Fin n → ℤ` such that
`U = charSubtorus C`, where:
* `HasFreeCoordinate U ↔ ∃ j : Fin n, ∀ s : Fin (n - k), C s j = 0`,
* `IsProperSubtorus U → ∀ j : Fin n, ¬ ∃ μ : Fin (n - k) → ℚ, ∀ l : Fin n, ∑ s, μ s * C s l = δ_{l, j}`. -/
lemma exists_surjective_charMatrix_of_isSubtorusOfDim {k n : ℕ} {U : Set (Fin n → ℝ)}
    (hU : IsSubtorusOfDim k n U) :
    ∃ (_ : k ≤ n) (C : Fin (n - k) → Fin n → ℤ),
      Function.Surjective (intMatVec C) ∧
      U = charSubtorus C ∧
      ((∃ j : Fin n, ∀ s : Fin (n - k), C s j = 0) → HasFreeCoordinate U) ∧
      (IsProperSubtorus U → ∀ j : Fin n,
        ¬ ∃ μ : Fin (n - k) → ℚ, ∀ l : Fin n,
          (∑ s : Fin (n - k), μ s * (C s l : ℚ)) = if l = j then 1 else 0) := by
  rcases hU with ⟨u, hli, rfl⟩
  have hkn : k ≤ n := by
    have hcard := hli.fintype_card_le_finrank
    simpa [Module.finrank_pi] using hcard
  let uR : Fin k → (Fin n → ℝ) := fun r j ↦ (u r j : ℝ)
  let E : Submodule ℝ (Fin n → ℝ) := Submodule.span ℝ (Set.range uR)
  have hdimE : Module.finrank ℝ E = k := by
    simpa using finrank_span_eq_card hli
  let N : Submodule ℤ (Fin n → ℤ) :=
    { carrier := {z | (fun j ↦ (z j : ℝ)) ∈ E}
      add_mem' := fun {a b} ha hb ↦ by
        change (fun j ↦ ((a + b) j : ℝ)) ∈ E
        have : (fun j ↦ ((a + b) j : ℝ)) = (fun j ↦ (a j : ℝ)) + (fun j ↦ (b j : ℝ)) := by
          ext j; simp
        rw [this]; exact E.add_mem ha hb
      zero_mem' := by
        change (fun j : Fin n ↦ ((0 : Fin n → ℤ) j : ℝ)) ∈ E
        have : (fun j : Fin n ↦ ((0 : Fin n → ℤ) j : ℝ)) = 0 := by ext; simp
        rw [this]; exact E.zero_mem
      smul_mem' := fun c {a} ha ↦ by
        change (fun j ↦ ((c • a) j : ℝ)) ∈ E
        have : (fun j ↦ ((c • a) j : ℝ)) = (c : ℝ) • (fun j ↦ (a j : ℝ)) := by
          ext j; simp
        rw [this]; exact E.smul_mem (c : ℝ) ha }
  have hN_sat : IsSaturatedIntSubmodule N := by
    intro m z hm hmz
    have hR : (m : ℝ) ≠ 0 := by exact_mod_cast hm
    have hmem : (m : ℝ) • (fun j ↦ (z j : ℝ)) ∈ E := by
      have : (m : ℝ) • (fun j ↦ (z j : ℝ)) = (fun j ↦ ((m • z) j : ℝ)) := by ext j; simp
      rw [this]; exact hmz
    have := E.smul_mem (m : ℝ)⁻¹ hmem
    rwa [inv_smul_smul₀ hR] at this
  rcases exists_basis_of_saturated N hN_sat with ⟨k', hk'n, bM, hN_eq⟩
  let bMR := fieldBasisOfIntBasis ℝ bM
  let vR : Fin k' → (Fin n → ℝ) := fun r ↦ bMR (Fin.castLE hk'n r)
  have hvR_li : LinearIndependent ℝ vR := bMR.linearIndependent.comp _ (Fin.castLE_injective hk'n)
  have hE_eq : E = Submodule.span ℝ (Set.range vR) := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨r, rfl⟩
      have hur : u r ∈ N := Submodule.subset_span ⟨r, rfl⟩
      rw [hN_eq] at hur
      refine Submodule.span_induction (p := fun z _ ↦ (fun j ↦ (z j : ℝ)) ∈ Submodule.span ℝ (Set.range vR))
        ?_ ?_ ?_ ?_ hur
      · rintro _ ⟨s, rfl⟩
        have : (fun j ↦ (bM (Fin.castLE hk'n s) j : ℝ)) = vR s := by
          ext j; simp [vR, bMR]
        rw [this]; exact Submodule.subset_span ⟨s, rfl⟩
      · have : (fun j : Fin n ↦ ((0 : Fin n → ℤ) j : ℝ)) = 0 := by ext; simp
        rw [this]; exact Submodule.zero_mem _
      · intro a b _ _ ha hb
        have : (fun j ↦ ((a + b) j : ℝ)) = (fun j ↦ (a j : ℝ)) + (fun j ↦ (b j : ℝ)) := by
          ext j; simp
        rw [this]; exact Submodule.add_mem _ ha hb
      · intro c a _ ha
        have : (fun j ↦ ((c • a) j : ℝ)) = (c : ℝ) • (fun j ↦ (a j : ℝ)) := by ext j; simp
        rw [this]; exact Submodule.smul_mem _ (c : ℝ) ha
    · rw [Submodule.span_le]
      rintro _ ⟨s, rfl⟩
      have hbs : bM (Fin.castLE hk'n s) ∈ N := by
        rw [hN_eq]; exact Submodule.subset_span ⟨s, rfl⟩
      have : vR s = (fun j ↦ (bM (Fin.castLE hk'n s) j : ℝ)) := by ext j; simp [vR, bMR]
      rw [this]; exact hbs
  have hkk' : k = k' := by
    have hdim2 : Module.finrank ℝ E = k' := by
      rw [hE_eq]; simpa using finrank_span_eq_card hvR_li
    omega
  subst hkk'
  let idxCompl : Fin (n - k) → Fin n := fun s ↦ ⟨k + s.1, by omega⟩
  let C : Fin (n - k) → Fin n → ℤ := fun s j ↦ bM.repr (Pi.single j 1) (idxCompl s)
  rcases int_basis_dual_identities bM with ⟨hAB, _⟩
  refine ⟨hkn, C, ?_, ?_, ?_, ?_⟩
  · -- Surjectivity of `intMatVec C`:
    intro y
    refine ⟨fun j ↦ ∑ s : Fin (n - k), y s * bM (idxCompl s) j, ?_⟩
    ext s'
    dsimp [intMatVec, C]
    calc
      ∑ j : Fin n, bM.repr (Pi.single j 1) (idxCompl s') *
          (∑ s : Fin (n - k), y s * bM (idxCompl s) j)
        = ∑ s : Fin (n - k), y s *
            (∑ j : Fin n, bM.repr (Pi.single j 1) (idxCompl s') * bM (idxCompl s) j) := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          refine Finset.sum_congr rfl fun j _ ↦ by ring
      _ = y s' := by
          have hid : ∀ s : Fin (n - k),
              (∑ j : Fin n, bM.repr (Pi.single j 1) (idxCompl s') * bM (idxCompl s) j) =
                if s = s' then 1 else 0 := by
            intro s
            rw [hAB (idxCompl s) (idxCompl s')]
            have hinj : idxCompl s = idxCompl s' ↔ s = s' := by
              constructor
              · intro h; ext; have := congrArg Fin.val h; dsimp [idxCompl] at this; omega
              · intro h; rw [h]
            simp [hinj]
          simp [hid]
  · -- `subtorusFromGenerators u = charSubtorus C`:
    have hU_eq_vR : subtorusFromGenerators u =
        {x | ∃ (β : Fin k → ℝ) (z : Fin n → ℤ),
          ∀ j : Fin n, x j = (∑ r : Fin k, β r * vR r j) + (z j : ℝ)} := by
      ext x
      constructor
      · rintro ⟨α, z, hx⟩
        have hmemE : (∑ r : Fin k, α r • uR r) ∈ E :=
          Submodule.sum_mem _ fun r _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, rfl⟩)
        rw [hE_eq, Submodule.mem_span_range_iff_exists_fun] at hmemE
        rcases hmemE with ⟨β, hβ⟩
        refine ⟨β, z, fun j ↦ ?_⟩
        rw [hx j]
        have hj := congrArg (fun f ↦ f j) hβ.symm
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, uR] at hj
        linarith
      · rintro ⟨β, z, hx⟩
        have hmemE : (∑ r : Fin k, β r • vR r) ∈ Submodule.span ℝ (Set.range vR) :=
          Submodule.sum_mem _ fun r _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, rfl⟩)
        rw [← hE_eq, Submodule.mem_span_range_iff_exists_fun] at hmemE
        rcases hmemE with ⟨α, hα⟩
        refine ⟨α, z, fun j ↦ ?_⟩
        rw [hx j]
        have hj := congrArg (fun f ↦ f j) hα.symm
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, uR] at hj
        linarith
    rw [hU_eq_vR]
    ext x
    constructor
    · rintro ⟨β, z, hx⟩ s
      refine ⟨intMatVec C z s, ?_⟩
      have horth : ∀ r : Fin k, ∑ j : Fin n, (C s j : ℝ) * vR r j = 0 := by
        intro r
        have hZ := hAB (Fin.castLE hk'n r) (idxCompl s)
        have hne : Fin.castLE hk'n r ≠ idxCompl s := by
          intro h; have := congrArg Fin.val h; dsimp [idxCompl] at this; omega
        simp [hne] at hZ
        have hR : ((∑ j : Fin n, C s j * bM (Fin.castLE hk'n r) j : ℤ) : ℝ) = 0 := by
          exact_mod_cast hZ
        push_cast at hR
        simpa [vR, bMR] using hR
      calc
        ∑ j : Fin n, (C s j : ℝ) * x j
          = (∑ r : Fin k, β r * (∑ j : Fin n, (C s j : ℝ) * vR r j)) +
              ∑ j : Fin n, (C s j : ℝ) * (z j : ℝ) := by
            simp_rw [hx, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
            rw [Finset.sum_comm]
            congr 1
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            refine Finset.sum_congr rfl fun j _ ↦ by ring
        _ = ((intMatVec C z s : ℤ) : ℝ) := by
            simp [horth, intMatVec]
    · intro hxC
      choose m hm using hxC
      let z : Fin n → ℤ := fun j ↦ ∑ s : Fin (n - k), m s * bM (idxCompl s) j
      let y : Fin n → ℝ := fun j ↦ x j - (z j : ℝ)
      have hy_repr : ∀ s : Fin (n - k), bMR.repr y (idxCompl s) = 0 := by
        intro s'
        rw [fieldBasisOfIntBasis_repr_apply]
        dsimp [y, z]
        have hCz : ∑ j : Fin n, (C s' j : ℝ) * (z j : ℝ) = (m s' : ℝ) := by
          have hZ : (∑ j : Fin n, C s' j * z j) = m s' := by
            dsimp [z, C]
            calc
              ∑ j : Fin n, bM.repr (Pi.single j 1) (idxCompl s') *
                  (∑ s : Fin (n - k), m s * bM (idxCompl s) j)
                = ∑ s : Fin (n - k), m s *
                    (∑ j : Fin n, bM.repr (Pi.single j 1) (idxCompl s') * bM (idxCompl s) j) := by
                  simp_rw [Finset.mul_sum]
                  rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun s _ ↦ ?_
                  refine Finset.sum_congr rfl fun j _ ↦ by ring
              _ = m s' := by
                  have hid : ∀ s : Fin (n - k),
                      (∑ j : Fin n, bM.repr (Pi.single j 1) (idxCompl s') * bM (idxCompl s) j) =
                        if s = s' then 1 else 0 := by
                    intro s
                    rw [hAB (idxCompl s) (idxCompl s')]
                    have hinj : idxCompl s = idxCompl s' ↔ s = s' := by
                      constructor
                      · intro h; ext; have := congrArg Fin.val h; dsimp [idxCompl] at this; omega
                      · intro h; rw [h]
                    simp [hinj]
                  simp [hid]
          exact_mod_cast hZ
        have hCx : ∑ j : Fin n, (C s' j : ℝ) * x j = (m s' : ℝ) := hm s'
        calc
          ∑ j : Fin n, ((bM.repr (Pi.single j 1) (idxCompl s') : ℤ) : ℝ) * (x j - (z j : ℝ))
            = (∑ j : Fin n, (C s' j : ℝ) * x j) - (∑ j : Fin n, (C s' j : ℝ) * (z j : ℝ)) := by
              dsimp [C]; simp [mul_sub, Finset.sum_sub_distrib]
          _ = 0 := by rw [hCx, hCz, sub_self]
      let β : Fin k → ℝ := fun r ↦ bMR.repr y (Fin.castLE hk'n r)
      refine ⟨β, z, fun j ↦ ?_⟩
      have hy_sum := congrArg (fun f ↦ f j) (bMR.sum_repr y).symm
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hy_sum
      -- Split `∑ i : Fin n, bMR.repr y i * bMR i j` into `i < k` and `i ≥ k` (where `repr = 0`):
      have hsplit : (∑ i : Fin n, bMR.repr y i * bMR i j) = ∑ r : Fin k, β r * vR r j := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n ↦ i.1 < k)]
        have hzero : ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ ¬ i.1 < k),
            bMR.repr y i * bMR i j = 0 := by
          refine Finset.sum_eq_zero fun i hi ↦ ?_
          have hge : k ≤ i.1 := not_lt.mp (Finset.mem_filter.mp hi).2
          let s : Fin (n - k) := ⟨i.1 - k, by omega⟩
          have his : idxCompl s = i := by ext; dsimp [idxCompl, s]; omega
          rw [← his, hy_repr s, zero_mul]
        rw [hzero, add_zero]
        have himg : Finset.univ.filter (fun i : Fin n ↦ i.1 < k) =
            Finset.univ.image (Fin.castLE hk'n) := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          constructor
          · intro hlt; exact ⟨⟨i.1, hlt⟩, rfl⟩
          · rintro ⟨r, rfl⟩; exact r.2
        rw [himg, Finset.sum_image (fun r₁ _ r₂ _ h ↦ Fin.castLE_injective hk'n h)]
      dsimp [y] at hy_sum
      linarith
  · -- Zero column of `C` implies `HasFreeCoordinate`:
    rintro ⟨j₀, hj₀⟩
    refine ⟨j₀, fun x hx t ↦ ?_⟩
    have hsingle_N : (Pi.single j₀ (1 : ℤ) : Fin n → ℤ) ∈ N := by
      have hrepr := bM.sum_repr (Pi.single j₀ 1)
      rw [← hrepr, hN_eq]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n ↦ i.1 < k)]
      have hzero : ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ ¬ i.1 < k),
          bM.repr (Pi.single j₀ 1) i • bM i = 0 := by
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        have hge : k ≤ i.1 := not_lt.mp (Finset.mem_filter.mp hi).2
        let s : Fin (n - k) := ⟨i.1 - k, by omega⟩
        have his : idxCompl s = i := by ext; dsimp [idxCompl, s]; omega
        have hc0 : bM.repr (Pi.single j₀ 1) i = 0 := by rw [← his]; exact hj₀ s
        rw [hc0, zero_smul]
      rw [hzero, add_zero]
      refine Submodule.sum_mem _ fun i hi ↦ Submodule.smul_mem _ _ ?_
      have hlt : i.1 < k := (Finset.mem_filter.mp hi).2
      exact Submodule.subset_span ⟨⟨i.1, hlt⟩, by ext; simp⟩
    have hsingle_E : (Pi.single j₀ (1 : ℝ) : Fin n → ℝ) ∈ E := by
      have : (Pi.single j₀ (1 : ℝ) : Fin n → ℝ) =
          (fun j ↦ ((Pi.single j₀ (1 : ℤ) : Fin n → ℤ) j : ℝ)) := by
        ext j; by_cases h : j = j₀ <;> simp [h]
      rw [this]; exact hsingle_N
    rw [Submodule.mem_span_range_iff_exists_fun] at hsingle_E
    rcases hsingle_E with ⟨γ, hγ⟩
    rcases hx with ⟨α, z, hxz⟩
    refine ⟨fun r ↦ α r + (t - x j₀) * γ r, z, fun j ↦ ?_⟩
    have hj := congrArg (fun f ↦ f j) hγ.symm
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, uR] at hj
    have hcomb : ∀ c : ℝ,
        (∑ r : Fin k, α r * (u r j : ℝ)) + (z j : ℝ) +
          c * (∑ r : Fin k, γ r * (u r j : ℝ)) =
        (∑ r : Fin k, (α r + c * γ r) * (u r j : ℝ)) + (z j : ℝ) := by
      intro c
      have hs : (∑ r : Fin k, α r * (u r j : ℝ)) + c * (∑ r : Fin k, γ r * (u r j : ℝ)) =
          ∑ r : Fin k, (α r + c * γ r) * (u r j : ℝ) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun r _ ↦ by ring
      linarith
    by_cases hjj : j = j₀
    · subst hjj
      simp only [Function.update_self, Pi.single_eq_same] at hj ⊢
      calc
        t = x j + (t - x j) * 1 := by ring
        _ = (∑ r : Fin k, α r * (u r j : ℝ)) + (z j : ℝ) +
            (t - x j) * (∑ r : Fin k, γ r * (u r j : ℝ)) := by rw [← hxz j, ← hj]
        _ = (∑ r : Fin k, (α r + (t - x j) * γ r) * (u r j : ℝ)) + (z j : ℝ) := hcomb (t - x j)
    · simp only [Function.update_of_ne hjj, Pi.single_eq_of_ne hjj] at hj ⊢
      calc
        x j = (∑ r : Fin k, α r * (u r j : ℝ)) + (z j : ℝ) + (t - x j₀) * 0 := by
          rw [hxz j]; ring
        _ = (∑ r : Fin k, α r * (u r j : ℝ)) + (z j : ℝ) +
            (t - x j₀) * (∑ r : Fin k, γ r * (u r j : ℝ)) := by rw [← hj]
        _ = (∑ r : Fin k, (α r + (t - x j₀) * γ r) * (u r j : ℝ)) + (z j : ℝ) := hcomb (t - x j₀)
  · -- Properness forbids `e_j ∈ row_span_ℚ(C)`:
    rintro hprop j₀ ⟨μ, hμ⟩
    rw [isProperSubtorus_subtorusFromGenerators_iff] at hprop
    rcases hprop j₀ with ⟨r₀, hr₀⟩
    have hurN : u r₀ ∈ N := Submodule.subset_span ⟨r₀, rfl⟩
    have hCur : ∀ s : Fin (n - k), ∑ l : Fin n, C s l * u r₀ l = 0 := by
      intro s
      rw [hN_eq] at hurN
      refine Submodule.span_induction (p := fun z _ ↦ ∑ l : Fin n, C s l * z l = 0)
        ?_ ?_ ?_ ?_ hurN
      · rintro _ ⟨t, rfl⟩
        have hZ := hAB (Fin.castLE hk'n t) (idxCompl s)
        have hne : Fin.castLE hk'n t ≠ idxCompl s := by
          intro h; have := congrArg Fin.val h; dsimp [idxCompl] at this; omega
        simp [hne] at hZ
        exact hZ
      · simp
      · intro a b _ _ ha hb; simp [mul_add, Finset.sum_add_distrib, ha, hb]
      · intro c a _ ha
        calc ∑ l : Fin n, C s l * (c * a l) = c * ∑ l : Fin n, C s l * a l := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ ↦ by ring
          _ = 0 := by rw [ha, mul_zero]
    have hval : (u r₀ j₀ : ℚ) = 0 := by
      calc
        (u r₀ j₀ : ℚ)
          = ∑ l : Fin n, (if l = j₀ then (1 : ℚ) else 0) * (u r₀ l : ℚ) := by simp
        _ = ∑ l : Fin n, (∑ s : Fin (n - k), μ s * (C s l : ℚ)) * (u r₀ l : ℚ) := by
            refine Finset.sum_congr rfl fun l _ ↦ by rw [hμ l]
        _ = ∑ s : Fin (n - k), μ s * (∑ l : Fin n, (C s l : ℚ) * (u r₀ l : ℚ)) := by
            simp_rw [Finset.sum_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun s _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun l _ ↦ by ring
        _ = 0 := by
            refine Finset.sum_eq_zero fun s _ ↦ ?_
            have h0Q : (∑ l : Fin n, (C s l : ℚ) * (u r₀ l : ℚ)) = 0 := by
              exact_mod_cast hCur s
            rw [h0Q, mul_zero]
    exact hr₀ (by exact_mod_cast hval)

/-- **Direction 2 of Character-Matrix Duality (Kernel Identity Component & `ℚ`-Orthogonality)**:
for any `d × m` integer matrix `C : Fin d → Fin m → ℤ`, the saturated integer kernel
`{z ∈ ℤ^m : C z = 0}` admits a `ℤ`-basis `u' : Fin k' → Fin m → ℤ` of rank `k'` satisfying
`m ≤ k' + d`, `IsSubtorusOfDim k' m (subtorusFromGenerators u')`,
`subtorusFromGenerators u' ⊆ charSubtorus C`, and exact `ℚ`-duality: any integer vector
`w : Fin m → ℤ` orthogonal to all rows of `u'` lies in the `ℚ`-row-span of `C`. -/
lemma kernel_subtorus_of_intMatrix {d m : ℕ} (C : Fin d → Fin m → ℤ) :
    ∃ (k' : ℕ) (u' : Fin k' → Fin m → ℤ),
      m ≤ k' + d ∧
      LinearIndependent ℚ (fun r : Fin k' ↦ fun l : Fin m ↦ (u' r l : ℚ)) ∧
      (∀ r : Fin k', intMatVec C (u' r) = 0) ∧
      IsSubtorusOfDim k' m (subtorusFromGenerators u') ∧
      subtorusFromGenerators u' ⊆ charSubtorus C ∧
      (∀ w : Fin m → ℤ, (∀ r : Fin k', (∑ l : Fin m, u' r l * w l) = 0) →
        ∃ μ : Fin d → ℚ, ∀ l : Fin m, (w l : ℚ) = ∑ s : Fin d, μ s * (C s l : ℚ)) := by
  let N : Submodule ℤ (Fin m → ℤ) :=
    { carrier := {z | intMatVec C z = 0}
      add_mem' := fun {a b} ha hb ↦ by
        change intMatVec C (a + b) = 0
        ext s
        have ha_s := congrArg (fun f ↦ f s) ha
        have hb_s := congrArg (fun f ↦ f s) hb
        dsimp [intMatVec] at ha_s hb_s ⊢
        simp [mul_add, Finset.sum_add_distrib, ha_s, hb_s]
      zero_mem' := by
        change intMatVec C 0 = 0
        ext s; simp [intMatVec]
      smul_mem' := fun c {a} ha ↦ by
        change intMatVec C (c • a) = 0
        ext s
        have ha_s := congrArg (fun f ↦ f s) ha
        dsimp [intMatVec] at ha_s ⊢
        calc
          ∑ l : Fin m, C s l * (c * a l) = c * ∑ l : Fin m, C s l * a l := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ ↦ by ring
          _ = 0 := by rw [ha_s, mul_zero] }
  have hN_sat : IsSaturatedIntSubmodule N := by
    intro c z hc hcz
    change intMatVec C z = 0
    ext s
    have hcs := congrArg (fun f ↦ f s) hcz
    dsimp [intMatVec] at hcs ⊢
    have hmul : c * (∑ l : Fin m, C s l * z l) = 0 := by
      calc
        c * (∑ l : Fin m, C s l * z l) = ∑ l : Fin m, C s l * (c * z l) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ ↦ by ring
        _ = 0 := hcs
    exact (mul_eq_zero.mp hmul).resolve_left hc
  rcases exists_basis_of_saturated N hN_sat with ⟨k', hk'm, bM, hN_eq⟩
  let u' : Fin k' → Fin m → ℤ := fun r ↦ bM (Fin.castLE hk'm r)
  have hu'_ker : ∀ r : Fin k', intMatVec C (u' r) = 0 := by
    intro r
    have hmem : u' r ∈ N := by
      rw [hN_eq]; exact Submodule.subset_span ⟨r, rfl⟩
    exact hmem
  have hu'_liQ : LinearIndependent ℚ (fun r : Fin k' ↦ fun l : Fin m ↦ (u' r l : ℚ)) := by
    have hbQ := (fieldBasisOfIntBasis ℚ bM).linearIndependent.comp _ (Fin.castLE_injective hk'm)
    have heq : ((fieldBasisOfIntBasis ℚ bM : Fin m → Fin m → ℚ) ∘ Fin.castLE hk'm) =
        (fun r : Fin k' ↦ fun l : Fin m ↦ (u' r l : ℚ)) := by
      ext r l; simp [u']
    rwa [heq] at hbQ
  have hu'_liR : LinearIndependent ℝ (fun r : Fin k' ↦ fun l : Fin m ↦ (u' r l : ℝ)) := by
    have hbR := (fieldBasisOfIntBasis ℝ bM).linearIndependent.comp _ (Fin.castLE_injective hk'm)
    have heq : ((fieldBasisOfIntBasis ℝ bM : Fin m → Fin m → ℝ) ∘ Fin.castLE hk'm) =
        (fun r : Fin k' ↦ fun l : Fin m ↦ (u' r l : ℝ)) := by
      ext r l; simp [u']
    rwa [heq] at hbR
  let L : (Fin m → ℚ) →ₗ[ℚ] (Fin d → ℚ) :=
    { toFun := fun v s ↦ ∑ l : Fin m, (C s l : ℚ) * v l
      map_add' := fun x y ↦ by ext s; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c x ↦ by
        ext s; simp [Finset.mul_sum, mul_left_comm] }
  let u'Q : Fin k' → (Fin m → ℚ) := fun r l ↦ (u' r l : ℚ)
  have hker_eq : LinearMap.ker L = Submodule.span ℚ (Set.range u'Q) := by
    apply le_antisymm
    · intro v hv
      let D : ℕ := ∏ l : Fin m, (v l).den
      have hD_pos : 0 < D := Finset.prod_pos fun l _ ↦ (v l).pos
      have hDQ_nz : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hD_pos)
      let q : Fin m → ℕ := fun l ↦ D / (v l).den
      let z : Fin m → ℤ := fun l ↦ (v l).num * (q l : ℤ)
      have hz_eq : ∀ l : Fin m, (z l : ℚ) = (D : ℚ) * v l := by
        intro l
        have hdvd : (v l).den ∣ D := Finset.dvd_prod_of_mem _ (Finset.mem_univ l)
        have hden_nz : ((v l).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (v l).den_nz
        have hmul_den : ((v l).den : ℚ) * v l = ((v l).num : ℚ) := by
          conv_lhs => arg 2; rw [← (v l).num_div_den]
          exact mul_div_cancel₀ _ hden_nz
        have hD_nat : D = q l * (v l).den := (Nat.div_mul_cancel hdvd).symm
        have hD_eq : (D : ℚ) = (q l : ℚ) * ((v l).den : ℚ) := by
          exact_mod_cast hD_nat
        have hzl_cast : (z l : ℚ) = ((v l).num : ℚ) * (q l : ℚ) := by
          dsimp [z]; push_cast; rfl
        rw [hzl_cast, hD_eq, mul_assoc, hmul_den, mul_comm]
      have hz_N : z ∈ N := by
        change intMatVec C z = 0
        ext s
        have hvs : L v s = 0 := congrArg (fun f ↦ f s) hv
        have hQ : ((intMatVec C z s : ℤ) : ℚ) = 0 := by
          dsimp [intMatVec, L] at hvs ⊢
          push_cast
          calc
            ∑ l : Fin m, (C s l : ℚ) * (z l : ℚ)
              = (D : ℚ) * ∑ l : Fin m, (C s l : ℚ) * v l := by
                simp_rw [hz_eq]
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun l _ ↦ by ring
            _ = 0 := by rw [hvs, mul_zero]
        exact_mod_cast hQ
      rw [hN_eq, Submodule.mem_span_range_iff_exists_fun] at hz_N
      rcases hz_N with ⟨c, hc⟩
      rw [Submodule.mem_span_range_iff_exists_fun]
      refine ⟨fun r ↦ (c r : ℚ) / (D : ℚ), ?_⟩
      ext l
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, u'Q]
      have hzl := congrArg (fun f ↦ f l) hc.symm
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hzl
      have hzlQ : (z l : ℚ) = ∑ r : Fin k', (c r : ℚ) * (u' r l : ℚ) := by
        exact_mod_cast hzl
      rw [hz_eq l] at hzlQ
      calc
        ∑ r : Fin k', ((c r : ℚ) / (D : ℚ)) * (u' r l : ℚ)
          = (∑ r : Fin k', (c r : ℚ) * (u' r l : ℚ)) / (D : ℚ) := by
            rw [Finset.sum_div]
            refine Finset.sum_congr rfl fun r _ ↦ by ring
        _ = ((D : ℚ) * v l) / (D : ℚ) := by rw [← hzlQ]
        _ = v l := mul_div_cancel_left₀ (v l) hDQ_nz
    · rw [Submodule.span_le]
      rintro _ ⟨r, rfl⟩
      ext s
      dsimp [L, u'Q]
      have h0 : intMatVec C (u' r) s = 0 := congrArg (fun f ↦ f s) (hu'_ker r)
      dsimp [intMatVec] at h0
      exact_mod_cast h0
  have hm_le : m ≤ k' + d := by
    have hrn := LinearMap.finrank_range_add_finrank_ker L
    have hdom : Module.finrank ℚ (Fin m → ℚ) = m := by simp
    have hcod : Module.finrank ℚ (LinearMap.range L) ≤ d := by
      calc
        Module.finrank ℚ (LinearMap.range L) ≤ Module.finrank ℚ (Fin d → ℚ) :=
          Submodule.finrank_le _
        _ = d := by simp
    have hker_dim : Module.finrank ℚ (LinearMap.ker L) = k' := by
      rw [hker_eq]
      simpa using finrank_span_eq_card hu'_liQ
    omega
  refine ⟨k', u', hm_le, hu'_liQ, hu'_ker, ⟨u', hu'_liR, rfl⟩, ?_, ?_⟩
  · -- `subtorusFromGenerators u' ⊆ charSubtorus C`:
    rintro x ⟨α, z, hx⟩ s
    refine ⟨intMatVec C z s, ?_⟩
    have horth : ∀ r : Fin k', ∑ l : Fin m, (C s l : ℝ) * (u' r l : ℝ) = 0 := by
      intro r
      have h0 : intMatVec C (u' r) s = 0 := congrArg (fun f ↦ f s) (hu'_ker r)
      dsimp [intMatVec] at h0
      exact_mod_cast h0
    calc
      ∑ l : Fin m, (C s l : ℝ) * x l
        = (∑ r : Fin k', α r * (∑ l : Fin m, (C s l : ℝ) * (u' r l : ℝ))) +
            ∑ l : Fin m, (C s l : ℝ) * (z l : ℝ) := by
          simp_rw [hx, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
          rw [Finset.sum_comm]
          congr 1
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          refine Finset.sum_congr rfl fun l _ ↦ by ring
      _ = ((intMatVec C z s : ℤ) : ℝ) := by simp [horth, intMatVec]
  · -- `ℚ`-orthogonality:
    intro w hw
    let πw : (Fin m → ℚ) →ₗ[ℚ] ℚ :=
      { toFun := fun v ↦ ∑ l : Fin m, v l * (w l : ℚ)
        map_add' := fun x y ↦ by simp [add_mul, Finset.sum_add_distrib]
        map_smul' := fun c x ↦ by simp [Finset.mul_sum, mul_assoc] }
    have hker_le : LinearMap.ker L ≤ LinearMap.ker πw := by
      rw [hker_eq, Submodule.span_le]
      rintro _ ⟨r, rfl⟩
      change (∑ l : Fin m, (u' r l : ℚ) * (w l : ℚ)) = 0
      exact_mod_cast hw r
    let f₀ : ((Fin m → ℚ) ⧸ LinearMap.ker L) →ₗ[ℚ] ℚ := (LinearMap.ker L).liftQ πw hker_le
    let f₁ : LinearMap.range L →ₗ[ℚ] ℚ := f₀.comp L.quotKerEquivRange.symm.toLinearMap
    rcases f₁.exists_extend with ⟨F, hF⟩
    refine ⟨fun s ↦ F (Pi.single s 1), fun l ↦ ?_⟩
    let el : Fin m → ℚ := Pi.single l 1
    have hFL1 : F (L el) = (w l : ℚ) := by
      have hmem : L el ∈ LinearMap.range L := LinearMap.mem_range_self L el
      have hsub : F (L el) = (F.comp (LinearMap.range L).subtype) ⟨L el, hmem⟩ := rfl
      rw [hsub, hF]
      change f₀ (L.quotKerEquivRange.symm ⟨L el, hmem⟩) = (w l : ℚ)
      rw [LinearMap.quotKerEquivRange_symm_apply_image]
      change ((LinearMap.ker L).liftQ πw hker_le) (Submodule.Quotient.mk el) = (w l : ℚ)
      rw [Submodule.liftQ_apply]
      dsimp [πw, el]
      simp [Pi.single_apply]
    have hLel : L el = ∑ s : Fin d, (C s l : ℚ) • (Pi.single s 1 : Fin d → ℚ) := by
      ext s
      dsimp [L, el]
      simp [Pi.single_apply]
    have hFL2 : F (L el) = ∑ s : Fin d, F (Pi.single s 1) * (C s l : ℚ) := by
      rw [hLel, map_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [LinearMap.map_smul, smul_eq_mul, mul_comm]
    exact hFL1.symm.trans hFL2

/-! ### Section 3: Rational Maximum-Slope Coalescing and the Codimension-`≤ 2` Bound -/

/-- **Subtorus Coalescing Theorem for Codimension `≤ 2` via Rational Maximum-Slope Pivoting**:
for any `k × m` integer matrix `u : Fin k → Fin m → ℤ` with `m ≤ k + 2`, `ℚ`-linearly independent
rows, and no identically zero column, there exists an integer row combination `c : Fin k → ℤ`
whose speeds `w j = ∑_r c_r u_{r, j}` are all nonzero and assume at most `3` distinct absolute
values (compare Giri & Kravitz 2026, Proposition 3.2; Yi, Gill, Kim & Bu 2026, Lemma 2.5). -/
lemma codim_le_two_coalescing :
    ∀ (m k : ℕ) (u : Fin k → Fin m → ℤ),
      m ≤ k + 2 →
      LinearIndependent ℚ (fun r : Fin k ↦ fun j : Fin m ↦ (u r j : ℚ)) →
      (∀ j : Fin m, ∃ r : Fin k, u r j ≠ 0) →
      ∃ c : Fin k → ℤ,
        (∀ j : Fin m, (∑ r : Fin k, c r * u r j) ≠ 0) ∧
        (Finset.univ.image (fun j : Fin m ↦ (∑ r : Fin k, c r * u r j).natAbs)).card ≤ 3 := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro k u hmk hli hcol
    by_cases hm3 : m ≤ 3
    · rcases exists_linear_comb_all_nonzero u hcol with ⟨c, hc_nz⟩
      refine ⟨c, hc_nz, ?_⟩
      calc
        (Finset.univ.image (fun j : Fin m ↦ (∑ r : Fin k, c r * u r j).natAbs)).card
          ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_image_le
        _ = m := by simp
        _ ≤ 3 := hm3
    · rcases Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0) with ⟨m', rfl⟩
      have hk2 : 2 ≤ k := by omega
      let a : Fin (m' + 1) := ⟨0, by omega⟩
      let colQ : Fin (m' + 1) → (Fin k → ℚ) := fun j r ↦ (u r j : ℚ)
      have hcolQ_nz : ∀ j : Fin (m' + 1), colQ j ≠ 0 := by
        intro j h0
        rcases hcol j with ⟨r, hr⟩
        have hr0 : (u r j : ℚ) = 0 := congrArg (fun f ↦ f r) h0
        exact hr (by exact_mod_cast hr0)
      -- Since `k ≥ 2` and the `k` rows of `u` are `ℚ`-linearly independent, not all columns
      -- are `ℚ`-multiples of `colQ a`:
      have hex_b0 : ∃ b₀ : Fin (m' + 1), ¬ ∃ γ : ℚ, colQ b₀ = γ • colQ a := by
        by_contra hall
        have hall' : ∀ j : Fin (m' + 1), ∃ γ : ℚ, colQ j = γ • colQ a := fun j ↦ by
          by_contra hj; exact hall ⟨j, hj⟩
        choose γ hγ using hall'
        let rowQ : Fin k → (Fin (m' + 1) → ℚ) := fun r j ↦ (u r j : ℚ)
        have hspan : Submodule.span ℚ (Set.range rowQ) ≤ Submodule.span ℚ ({γ} : Set _) := by
          rw [Submodule.span_le]
          rintro _ ⟨r, rfl⟩
          have hr_eq : rowQ r = (u r a : ℚ) • γ := by
            ext j
            have hj := congrArg (fun f ↦ f r) (hγ j)
            dsimp [rowQ, colQ] at hj ⊢
            rw [hj, mul_comm]
          rw [hr_eq]
          exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
        have hdim_row : Module.finrank ℚ (Submodule.span ℚ (Set.range rowQ)) = k := by
          simpa using finrank_span_eq_card hli
        have hdim_le : Module.finrank ℚ (Submodule.span ℚ (Set.range rowQ)) ≤ 1 := by
          calc
            Module.finrank ℚ (Submodule.span ℚ (Set.range rowQ))
              ≤ Module.finrank ℚ (Submodule.span ℚ ({γ} : Set _)) := Submodule.finrank_mono hspan
            _ ≤ 1 := le_trans (finrank_span_le_card ({γ} : Set _)) (by simp)
        omega
      rcases hex_b0 with ⟨b₀, hb₀⟩
      have huniq : ∀ (α₁ β₁ α₂ β₂ : ℚ),
          α₁ • colQ a + β₁ • colQ b₀ = α₂ • colQ a + β₂ • colQ b₀ →
          α₁ = α₂ ∧ β₁ = β₂ := by
        intro α₁ β₁ α₂ β₂ heq
        have hβ : β₁ = β₂ := by
          by_contra hne
          have hsub : β₁ - β₂ ≠ 0 := sub_ne_zero.mpr hne
          have hb0_eq : colQ b₀ = ((α₂ - α₁) / (β₁ - β₂)) • colQ a := by
            ext r
            have hr := congrArg (fun f ↦ f r) heq
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hr
            have hmul : (β₁ - β₂) * colQ b₀ r = (α₂ - α₁) * colQ a r := by linarith
            calc
              colQ b₀ r = ((β₁ - β₂) * colQ b₀ r) / (β₁ - β₂) :=
                (mul_div_cancel_left₀ _ hsub).symm
              _ = ((α₂ - α₁) / (β₁ - β₂)) * colQ a r := by rw [hmul, div_mul_eq_mul_div]
          exact hb₀ ⟨(α₂ - α₁) / (β₁ - β₂), hb0_eq⟩
        subst hβ
        have hα_smul : (α₁ - α₂) • colQ a = 0 := by
          ext r
          have hr := congrArg (fun f ↦ f r) heq
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hr ⊢
          linarith
        rcases smul_eq_zero.mp hα_smul with h0 | hca
        · exact ⟨sub_eq_zero.mp h0, rfl⟩
        · exact (hcolQ_nz a hca).elim
      -- Filter columns lying in `span_ℚ(colQ a, colQ b₀) \ ℚ · colQ a` and maximize `|α / β|`:
      let inPlane (j : Fin (m' + 1)) : Prop :=
        ∃ α β : ℚ, β ≠ 0 ∧ colQ j = α • colQ a + β • colQ b₀
      classical
      let J : Finset (Fin (m' + 1)) := Finset.univ.filter inPlane
      have hb₀_in : inPlane b₀ := ⟨0, 1, one_ne_zero, by simp⟩
      have hJ_ne : J.Nonempty := ⟨b₀, Finset.mem_filter.mpr ⟨Finset.mem_univ b₀, hb₀_in⟩⟩
      let slope (j : Fin (m' + 1)) : ℚ :=
        if hj : inPlane j then
          let α := hj.choose
          let β := hj.choose_spec.choose
          |α / β|
        else 0
      have hslope_eq : ∀ (j : Fin (m' + 1)) (α β : ℚ),
          β ≠ 0 → colQ j = α • colQ a + β • colQ b₀ → slope j = |α / β| := by
        intro j α β hβ hj_eq
        have hj : inPlane j := ⟨α, β, hβ, hj_eq⟩
        simp only [slope, hj, ↓reduceDIte]
        have hspec := hj.choose_spec.choose_spec
        rcases huniq hj.choose hj.choose_spec.choose α β (hspec.2.symm.trans hj_eq) with ⟨rfl, rfl⟩
        rfl
      rcases J.exists_max_image slope hJ_ne with ⟨b, hbJ, hb_max⟩
      have hb_in : inPlane b := (Finset.mem_filter.mp hbJ).2
      rcases hb_in with ⟨αb, βb, hβb_nz, hb_eq⟩
      have hb_slope : slope b = |αb / βb| := hslope_eq b αb βb hβb_nz hb_eq
      have hb_ne_a : b ≠ a := by
        intro hba
        rw [hba] at hb_eq
        have ha_eq : colQ a = (1 : ℚ) • colQ a + (0 : ℚ) • colQ b₀ := by simp
        rcases huniq αb βb 1 0 (hb_eq.symm.trans ha_eq) with ⟨_, hβ0⟩
        exact hβb_nz hβ0
      let σ : ℤ := if 0 ≤ αb then 1 else -1
      have hσ_add : |(σ : ℚ) + αb| = 1 + |αb| := by
        dsimp [σ]
        split_ifs with hnn
        · rw [abs_of_nonneg hnn]
          have hpos : (0 : ℚ) ≤ (1 : ℤ) + αb := by push_cast; linarith
          rw [abs_of_nonneg hpos]; push_cast; ring
        · have hlt : αb < 0 := lt_of_not_ge hnn
          rw [abs_of_neg hlt]
          have hneg : ((-1 : ℤ) : ℚ) + αb < 0 := by push_cast; linarith
          rw [abs_of_neg hneg]; push_cast; ring
      let ϕ : Fin k → ℤ := fun r ↦ σ * u r a + u r b
      let ϕQ : Fin k → ℚ := fun r ↦ (ϕ r : ℚ)
      have hϕQ_eq : ϕQ = ((σ : ℚ) + αb) • colQ a + βb • colQ b₀ := by
        ext r
        have hbr : (u r b : ℚ) = αb * (u r a : ℚ) + βb * (u r b₀ : ℚ) := by
          simpa [colQ] using congrArg (fun f ↦ f r) hb_eq
        change ((σ * u r a + u r b : ℤ) : ℚ) =
          ((σ : ℚ) + αb) * (u r a : ℚ) + βb * (u r b₀ : ℚ)
        push_cast
        rw [hbr]
        ring
      -- Crucial maximum-slope property: NO column `colQ j` is `ℚ`-proportional to `ϕQ`!
      have hnot_prop : ∀ (j : Fin (m' + 1)) (μ : ℚ), colQ j ≠ μ • ϕQ := by
        intro j μ hprop
        have hμ_nz : μ ≠ 0 := by
          intro h0; rw [h0, zero_smul] at hprop; exact hcolQ_nz j hprop
        have hj_decomp : colQ j = (μ * ((σ : ℚ) + αb)) • colQ a + (μ * βb) • colQ b₀ := by
          rw [hprop, hϕQ_eq, smul_add, smul_smul, smul_smul]
        have hμβ_nz : μ * βb ≠ 0 := mul_ne_zero hμ_nz hβb_nz
        have hj_in : j ∈ J :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ j, ⟨_, _, hμβ_nz, hj_decomp⟩⟩
        have hj_slope : slope j = (1 + |αb|) / |βb| := by
          rw [hslope_eq j (μ * ((σ : ℚ) + αb)) (μ * βb) hμβ_nz hj_decomp]
          rw [mul_div_mul_left _ _ hμ_nz, abs_div, hσ_add]
        have hle := hb_max j hj_in
        rw [hj_slope, hb_slope, abs_div] at hle
        have hβ_pos : (0 : ℚ) < |βb| := abs_pos.mpr hβb_nz
        have hgt : |αb| / |βb| < (1 + |αb|) / |βb| :=
          div_lt_div_of_pos_right (by linarith) hβ_pos
        exact not_le_of_gt hgt hle
      -- Project onto `ker_ℤ(ϕ)` using `kernel_subtorus_of_intMatrix`:
      let Cϕ : Fin 1 → Fin k → ℤ := fun _ r ↦ ϕ r
      rcases kernel_subtorus_of_intMatrix Cϕ with
        ⟨k', B, hk_le, hB_liQ, hB_ker, _, _, hB_orth⟩
      let uM : Fin k' → Fin (m' + 1) → ℤ := fun s j ↦ ∑ r : Fin k, B s r * u r j
      -- In `uM`, columns `a` and `b` satisfy `uM s b = -σ * uM s a`:
      have huM_ab : ∀ s : Fin k', uM s b = (-σ) * uM s a := by
        intro s
        have h0 : intMatVec Cϕ (B s) 0 = 0 := congrArg (fun f ↦ f 0) (hB_ker s)
        dsimp [intMatVec, Cϕ, ϕ] at h0
        have hsum : (∑ r : Fin k, (σ * u r a + u r b) * B s r) =
            σ * uM s a + uM s b := by
          dsimp [uM]
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun r _ ↦ by ring
        rw [hsum] at h0
        have h1 : uM s b = -(σ * uM s a) := by omega
        linarith
      -- No column of `uM` is identically zero:
      have huM_col : ∀ j : Fin (m' + 1), ∃ s : Fin k', uM s j ≠ 0 := by
        intro j
        by_contra hall0
        have hall0' : ∀ s : Fin k', uM s j = 0 := fun s ↦ by
          by_contra hs; exact hall0 ⟨s, hs⟩
        rcases hB_orth (fun r ↦ u r j) hall0' with ⟨μ, hμ⟩
        have hprop : colQ j = (μ 0) • ϕQ := by
          ext r
          simpa [colQ, ϕQ, Cϕ] using hμ r
        exact hnot_prop j (μ 0) hprop
      -- Drop column `b` (`b ≠ a`) to pass from `m' + 1` to `m'`:
      let u' : Fin k' → Fin m' → ℤ := fun s i ↦ uM s (b.succAbove i)
      rcases Fin.exists_succAbove_eq hb_ne_a.symm with ⟨i₀, hi₀⟩
      have hu'_col : ∀ i : Fin m', ∃ s : Fin k', u' s i ≠ 0 :=
        fun i ↦ huM_col (b.succAbove i)
      have hu'_liQ : LinearIndependent ℚ (fun s : Fin k' ↦ fun i : Fin m' ↦ (u' s i : ℚ)) := by
        rw [Fintype.linearIndependent_iff]
        intro q hq
        have huM_zero : ∀ j : Fin (m' + 1), ∑ s : Fin k', q s * (uM s j : ℚ) = 0 := by
          intro j
          by_cases hjb : j = b
          · subst hjb
            have ha0 : ∑ s : Fin k', q s * (uM s a : ℚ) = 0 := by
              rw [← hi₀]
              have h := congrArg (fun f ↦ f i₀) hq
              simpa [u'] using h
            calc
              ∑ s : Fin k', q s * (uM s j : ℚ)
                = ((-σ : ℤ) : ℚ) * ∑ s : Fin k', q s * (uM s a : ℚ) := by
                  simp_rw [huM_ab]
                  push_cast
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun s _ ↦ by ring
              _ = 0 := by rw [ha0, mul_zero]
          · rcases Fin.exists_succAbove_eq hjb with ⟨i, rfl⟩
            have h := congrArg (fun f ↦ f i) hq
            simpa [u'] using h
        have hrow_zero : ∑ r : Fin k, (∑ s : Fin k', q s * (B s r : ℚ)) •
            (fun j : Fin (m' + 1) ↦ (u r j : ℚ)) = 0 := by
          ext j
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
          have hj := huM_zero j
          dsimp [uM] at hj
          push_cast at hj
          rw [← hj]
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun s _ ↦
            Finset.sum_congr rfl fun r _ ↦ by ring
        have hB_zero : ∑ s : Fin k', q s • (fun r : Fin k ↦ (B s r : ℚ)) = 0 := by
          ext r
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
          exact Fintype.linearIndependent_iff.mp hli _ hrow_zero r
        exact Fintype.linearIndependent_iff.mp hB_liQ q hB_zero
      have hm'_le : m' ≤ k' + 2 := by omega
      rcases ih m' (Nat.lt_succ_self m') k' u' hm'_le hu'_liQ hu'_col with ⟨c', hc'_nz, hc'_card⟩
      let c : Fin k → ℤ := fun r ↦ ∑ s : Fin k', c' s * B s r
      have hcw_eq : ∀ j : Fin (m' + 1),
          (∑ r : Fin k, c r * u r j) = ∑ s : Fin k', c' s * uM s j := by
        intro j
        dsimp [c, uM]
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s _ ↦
          Finset.sum_congr rfl fun r _ ↦ by ring
      have hcb_eq : (∑ r : Fin k, c r * u r b) = (-σ) * (∑ r : Fin k, c r * u r a) := by
        rw [hcw_eq b, hcw_eq a]
        simp_rw [huM_ab]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ ↦ by ring
      refine ⟨c, ?_, ?_⟩
      · intro j
        by_cases hjb : j = b
        · subst hjb
          rw [hcb_eq]
          have hσ_nz : -σ ≠ 0 := by
            dsimp [σ]; split_ifs <;> norm_num
          have ha_nz : (∑ r : Fin k, c r * u r a) ≠ 0 := by
            rw [hcw_eq a, ← hi₀]
            exact hc'_nz i₀
          exact mul_ne_zero hσ_nz ha_nz
        · rcases Fin.exists_succAbove_eq hjb with ⟨i, rfl⟩
          rw [hcw_eq]
          exact hc'_nz i
      · have himg_sub :
            Finset.univ.image (fun j : Fin (m' + 1) ↦ (∑ r : Fin k, c r * u r j).natAbs) ⊆
              Finset.univ.image (fun i : Fin m' ↦ (∑ s : Fin k', c' s * u' s i).natAbs) := by
          intro v hv
          rcases Finset.mem_image.mp hv with ⟨j, _, rfl⟩
          by_cases hjb : j = b
          · subst hjb
            refine Finset.mem_image.mpr ⟨i₀, Finset.mem_univ i₀, ?_⟩
            have hnat_σ : (-σ).natAbs = 1 := by
              dsimp [σ]; split_ifs <;> rfl
            rw [hcb_eq, Int.natAbs_mul, hnat_σ, one_mul, hcw_eq a, ← hi₀]
          · rcases Fin.exists_succAbove_eq hjb with ⟨i, rfl⟩
            refine Finset.mem_image.mpr ⟨i, Finset.mem_univ i, ?_⟩
            rw [hcw_eq]
        exact le_trans (Finset.card_le_card himg_sub) hc'_card

/-- **Codimension-`≤ 2` Subtorus Loneliness Bound (`ML(U) ≥ 1 / 4`, `D(U) ≤ 1 / 4`)**:
every proper `k`-dimensional subtorus `U ⊆ (ℝ/ℤ)^n` with `0 < n ≤ k + 2` satisfies
`1 / 4 ≤ subtorusMaxLoneliness U` and `subtorusCenterDist U ≤ 1 / 4`
(Giri & Kravitz 2026, Proposition 3.2; Yi, Gill, Kim & Bu 2026, Lemma 2.5). -/
theorem codim_le_two_loneliness_ge_quarter {k n : ℕ} (hn : 0 < n) (hnk : n ≤ k + 2)
    {U : Set (Fin n → ℝ)} (hU : IsSubtorusOfDim k n U) (hprop : IsProperSubtorus U) :
    1 / 4 ≤ subtorusMaxLoneliness U ∧ subtorusCenterDist U ≤ 1 / 4 := by
  have hex : ∃ x ∈ U, ∀ j : Fin n, 1 / 4 ≤ distInt (x j) := by
    rcases hU with ⟨u, hli, rfl⟩
    have hcol : ∀ j : Fin n, ∃ r : Fin k, u r j ≠ 0 :=
      (isProperSubtorus_subtorusFromGenerators_iff u).mp hprop
    have hliQ : LinearIndependent ℚ (fun r : Fin k ↦ fun j : Fin n ↦ (u r j : ℚ)) := by
      rw [Fintype.linearIndependent_iff] at hli ⊢
      intro q hq r
      have hR : ∑ s : Fin k, (q s : ℝ) • (fun j : Fin n ↦ (u s j : ℝ)) = 0 := by
        ext j
        have hj := congrArg (fun f ↦ f j) hq
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hj ⊢
        exact_mod_cast hj
      exact Rat.cast_eq_zero.mp (hli (fun s ↦ (q s : ℝ)) hR r)
    rcases codim_le_two_coalescing n k u hnk hliQ hcol with ⟨c, hc_nz, hc_card⟩
    rcases lonely_runner_le_three_distinct_abs (fun j : Fin n ↦ ∑ r : Fin k, c r * u r j)
        hc_nz hc_card with ⟨t, ht⟩
    refine ⟨fun j ↦ t * ((∑ r : Fin k, c r * u r j : ℤ) : ℝ), ?_, ht⟩
    refine ⟨fun r ↦ t * (c r : ℝ), 0, fun j ↦ ?_⟩
    push_cast
    simp [Finset.mul_sum, mul_assoc]
  have hml : 1 / 4 ≤ subtorusMaxLoneliness U :=
    (le_subtorusMaxLoneliness_iff_exists hn hU).mpr hex
  have hd : subtorusCenterDist U ≤ 1 / 4 := by
    rw [subtorusCenterDist_eq_half_sub_maxLoneliness hU]
    linarith
  exact ⟨hml, hd⟩

end TruthMines.LonelyRunnerCodimensionThree
