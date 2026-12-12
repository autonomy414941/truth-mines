import Mathlib.Topology.Order.IntermediateValue
import TruthMines.LittlewoodConjecture.FibonacciLatticeAndCoprimeSieve

/-!
# Continuum Golden-Ratio Interval in the Multiplicative Dirichlet Spectrum (`Schleischitz Problem 4`)

In *"Disproof of the uniform Littlewood conjecture"* (`arXiv:2603.12611v1`, Section 10.1,
Problem 4, March 13, 2026), Johannes Schleischitz introduced the **multiplicative Dirichlet
spectrum**
`𝕊_UL := { L(ξ, ζ) : (ξ, ζ) ∈ ℝ² }`,
where `L(ξ, ζ) := limsup_{Q → ∞} Q · min_{1 ≤ q ≤ ⌊Q⌋} ‖q ξ‖ · ‖q ζ‖` is the uniform Littlewood
constant, noted that only `|𝕊_UL| ≥ 2` (`{0} ⊊ 𝕊_UL ⊆ [0, 1 / 2]`) was rigorously known,
suggested that `𝕊_UL` contains some non-degenerate interval `[0, c]` (`0 < c ≤ 1 / 2`), and
remarked that his Theorem 2.1 indicated `𝕊_UL` might equal `[0, 1 / 2]`. Moshchevitin
(`arXiv:2605.26188v1`, Theorem 1) constructed pairs `(α, β)` satisfying
`L(α, β) ≥ 2 / (3 + √5) = (3 - √5) / 2 ≈ 0.381966`, without proving exact equality or interval
containment in `𝕊_UL`.

This module establishes:

1. **Golden-Ratio Continuum Interval Containment & Global Spectrum Sandwich**:
   `[0, 2 / (3 + √5)] = [0, (3 - √5) / 2] ⊆ 𝕊_UL ⊆ [0, 2 / 5]`,
   proving for the first time that `𝕊_UL` contains a non-degenerate interval `[0, c]`, extending
   it all the way to Moshchevitin's golden-ratio constant `2 / (3 + √5)`, proving exact attainment
   `2 / (3 + √5) ∈ 𝕊_UL`, and refuting Schleischitz's Problem 4 suggestion `𝕊_UL = [0, 1 / 2]`
   (every `c > 2 / 5`, including `1 / 2`, lies outside `𝕊_UL`).
2. **Dense Continuum Exact Level-Set & Classical Littlewood Compatibility Theorem**:
   For every target `c ∈ [0, 2 / (3 + √5)]` and every non-empty open rectangle
   `(a₁, b₁) × (a₂, b₂) ⊆ ℝ²`, there exists an injective Cantor embedding
   `f : (ℕ → Bool) → ℝ × ℝ` whose image lies in `(a₁, b₁) × (a₂, b₂)` such that every `ω`
   simultaneously satisfies `L((f ω).1, (f ω).2) = c` and `LittlewoodPair (f ω).1 (f ω).2`
   (`liminf_{q → ∞} q · ‖q ξ‖ · ‖q ζ‖ = 0`).
3. **Mathlib-Primitive Parity Statement**:
   Zero-custom-definition reformulation using only `Filter.limsup`, `Finset.Icc`, `sInf`,
   `Real.sqrt 5`, and `Function.Injective`.
-/

set_option autoImplicit false

namespace TruthMines.LittlewoodConjecture

/-! ## Section 1: The Multiplicative Dirichlet Spectrum and Global `[0, 2 / 5]` Enclosure -/

/-- **The Multiplicative Dirichlet Spectrum** (`𝕊_UL` in Schleischitz `arXiv:2603.12611v1`,
Section 10.1, Problem 4):
`multiplicativeDirichletSpectrum = { L(x, y) : (x, y) ∈ ℝ² }`. -/
def multiplicativeDirichletSpectrum : Set ℝ :=
  Set.range (fun p : ℝ × ℝ => uniformLittlewoodConstant p.1 p.2)

theorem uniformLittlewoodScale_isBoundedUnder_le (x y : ℝ) :
    Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
      (fun Q : ℝ => uniformLittlewoodScale Q x y) := by
  refine ⟨2 / 5, Filter.eventually_map.mpr ?_⟩
  filter_upwards [Filter.eventually_ge_atTop (2 : ℝ)] with Q hQ
  exact le_of_lt (uniformLittlewoodScale_lt_two_fifths hQ x y)

theorem uniformLittlewoodConstant_nonneg (x y : ℝ) :
    0 ≤ uniformLittlewoodConstant x y := by
  refine Filter.le_limsup_of_frequently_le ?_ (uniformLittlewoodScale_isBoundedUnder_le x y)
  rw [Filter.frequently_atTop]
  intro B
  refine ⟨max B 1, le_max_left B 1, ?_⟩
  exact uniformLittlewoodScale_nonneg (by positivity) x y

theorem multiplicativeDirichletSpectrum_subset_Icc :
    multiplicativeDirichletSpectrum ⊆ Set.Icc 0 (2 / 5) := by
  rintro _ ⟨⟨x, y⟩, rfl⟩
  exact ⟨uniformLittlewoodConstant_nonneg x y, uniformLittlewoodConstant_le_two_fifths x y⟩

/-- Every `c > 2 / 5` lies outside `𝕊_UL`; in particular `1 / 2 ∉ 𝕊_UL`, refuting Schleischitz's
Problem 4 suggestion (`arXiv:2603.12611v1`, Section 10.1) that `𝕊_UL` might equal `[0, 1 / 2]`. -/
theorem notMem_multiplicativeDirichletSpectrum_of_two_fifths_lt {c : ℝ} (hc : 2 / 5 < c) :
    c ∉ multiplicativeDirichletSpectrum := by
  intro hmem
  have hle := (multiplicativeDirichletSpectrum_subset_Icc hmem).2
  linarith

theorem half_notMem_multiplicativeDirichletSpectrum :
    (1 / 2 : ℝ) ∉ multiplicativeDirichletSpectrum :=
  notMem_multiplicativeDirichletSpectrum_of_two_fifths_lt (by norm_num)

/-! ## Section 2: Lipschitz Perturbation and Window-Maximum Intermediate Value Theorem -/

/-- `nearestIntDist` is `1`-Lipschitz on `ℝ`: `|‖x‖ - ‖y‖| ≤ |x - y|`. -/
theorem abs_nearestIntDist_sub_le (x y : ℝ) :
    |nearestIntDist x - nearestIntDist y| ≤ |x - y| := by
  have h_le_abs : ∀ u : ℝ, nearestIntDist u ≤ |u| := by
    intro u
    simpa using nearestIntDist_le_abs_sub_int u 0
  have h1 : nearestIntDist x - nearestIntDist y ≤ |x - y| := by
    have ha := nearestIntDist_add_le y (x - y)
    rw [add_sub_cancel] at ha
    linarith [h_le_abs (x - y)]
  have h2 : nearestIntDist y - nearestIntDist x ≤ |x - y| := by
    have hb := nearestIntDist_add_le x (y - x)
    rw [add_sub_cancel] at hb
    have hsymm : |y - x| = |x - y| := abs_sub_comm y x
    linarith [h_le_abs (y - x), hsymm]
  exact abs_sub_le_iff.mpr ⟨h1, h2⟩

/-- Finite-scale perturbation inequality for `uniformLittlewoodMinNat N`:
`|V_N(x₁, y₁) - V_N(x₂, y₂)| ≤ N · (|x₁ - x₂| + |y₁ - y₂|)`. -/
theorem abs_uniformLittlewoodMinNat_sub_le (N : ℕ) (x1 y1 x2 y2 : ℝ) :
    |uniformLittlewoodMinNat N x1 y1 - uniformLittlewoodMinNat N x2 y2| ≤
      (N : ℝ) * (|x1 - x2| + |y1 - y2|) := by
  by_cases hN : 1 ≤ N
  · have hterm' : ∀ (a b u v : ℝ), ∀ q ∈ Finset.Icc 1 N,
        nearestIntDist ((q : ℝ) * u) * nearestIntDist ((q : ℝ) * v) -
          nearestIntDist ((q : ℝ) * a) * nearestIntDist ((q : ℝ) * b) ≤
          (N : ℝ) * (|a - u| + |b - v|) := by
        intro a b u v q hq
        have hqN : (q : ℝ) ≤ (N : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hq).2
        have hda : |nearestIntDist ((q : ℝ) * a) - nearestIntDist ((q : ℝ) * u)| ≤
            (N : ℝ) * |a - u| := by
          calc
            |nearestIntDist ((q : ℝ) * a) - nearestIntDist ((q : ℝ) * u)|
                ≤ |(q : ℝ) * a - (q : ℝ) * u| := abs_nearestIntDist_sub_le _ _
            _ = (q : ℝ) * |a - u| := by
                  rw [← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg q)]
            _ ≤ (N : ℝ) * |a - u| := mul_le_mul_of_nonneg_right hqN (abs_nonneg _)
        have hdb : |nearestIntDist ((q : ℝ) * b) - nearestIntDist ((q : ℝ) * v)| ≤
            (N : ℝ) * |b - v| := by
          calc
            |nearestIntDist ((q : ℝ) * b) - nearestIntDist ((q : ℝ) * v)|
                ≤ |(q : ℝ) * b - (q : ℝ) * v| := abs_nearestIntDist_sub_le _ _
            _ = (q : ℝ) * |b - v| := by
                  rw [← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg q)]
            _ ≤ (N : ℝ) * |b - v| := mul_le_mul_of_nonneg_right hqN (abs_nonneg _)
        have hid :
            nearestIntDist ((q : ℝ) * u) * nearestIntDist ((q : ℝ) * v) -
              nearestIntDist ((q : ℝ) * a) * nearestIntDist ((q : ℝ) * b) =
            nearestIntDist ((q : ℝ) * u) *
              (nearestIntDist ((q : ℝ) * v) - nearestIntDist ((q : ℝ) * b)) +
            (nearestIntDist ((q : ℝ) * u) - nearestIntDist ((q : ℝ) * a)) *
              nearestIntDist ((q : ℝ) * b) := by ring
        have hu_half := nearestIntDist_le_half ((q : ℝ) * u)
        have hb_half := nearestIntDist_le_half ((q : ℝ) * b)
        rw [abs_sub_comm] at hda hdb
        have h1 : nearestIntDist ((q : ℝ) * v) - nearestIntDist ((q : ℝ) * b) ≤
            (N : ℝ) * |b - v| := (le_abs_self _).trans hdb
        have h2 : nearestIntDist ((q : ℝ) * u) - nearestIntDist ((q : ℝ) * a) ≤
            (N : ℝ) * |a - u| := (le_abs_self _).trans hda
        have hm1 : nearestIntDist ((q : ℝ) * u) *
            (nearestIntDist ((q : ℝ) * v) - nearestIntDist ((q : ℝ) * b)) ≤
            (1 / 2) * ((N : ℝ) * |b - v|) := by
          by_cases hpos : 0 ≤ nearestIntDist ((q : ℝ) * v) - nearestIntDist ((q : ℝ) * b)
          · exact mul_le_mul hu_half h1 hpos (by norm_num)
          · exact (mul_nonpos_of_nonneg_of_nonpos (nearestIntDist_nonneg _)
              (le_of_lt (not_le.mp hpos))).trans (by positivity)
        have hm2 : (nearestIntDist ((q : ℝ) * u) - nearestIntDist ((q : ℝ) * a)) *
            nearestIntDist ((q : ℝ) * b) ≤
            ((N : ℝ) * |a - u|) * (1 / 2) := by
          by_cases hpos : 0 ≤ nearestIntDist ((q : ℝ) * u) - nearestIntDist ((q : ℝ) * a)
          · exact mul_le_mul h2 hb_half (nearestIntDist_nonneg _)
              (mul_nonneg (Nat.cast_nonneg N) (abs_nonneg _))
          · exact (mul_nonpos_of_nonpos_of_nonneg (le_of_lt (not_le.mp hpos))
              (nearestIntDist_nonneg _)).trans (by positivity)
        have hN_nonneg : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
        have habs_nonneg : 0 ≤ |a - u| + |b - v| := add_nonneg (abs_nonneg _) (abs_nonneg _)
        nlinarith
    have hbound : ∀ a b u v : ℝ,
        uniformLittlewoodMinNat N a b ≤
          uniformLittlewoodMinNat N u v + (N : ℝ) * (|a - u| + |b - v|) := by
      intro a b u v
      rcases Finset.exists_mem_eq_inf' (Finset.nonempty_Icc.mpr hN)
        (fun q => nearestIntDist ((q : ℝ) * u) * nearestIntDist ((q : ℝ) * v)) with ⟨q0, hq0, hmin⟩
      have huv_eq : uniformLittlewoodMinNat N u v =
          nearestIntDist ((q0 : ℝ) * u) * nearestIntDist ((q0 : ℝ) * v) := by
        simp only [uniformLittlewoodMinNat, hN, ↓reduceDIte]
        exact hmin
      have hab_le := uniformLittlewoodMinNat_le_of_mem
        (Finset.mem_Icc.mp hq0).1 (Finset.mem_Icc.mp hq0).2 a b
      have hq_diff := hterm' u v a b q0 hq0
      rw [abs_sub_comm u a, abs_sub_comm v b] at hq_diff
      rw [huv_eq]
      linarith [hab_le, hq_diff]
    have h1 := hbound x1 y1 x2 y2
    have h2 := hbound x2 y2 x1 y1
    rw [abs_sub_comm x2 x1, abs_sub_comm y2 y1] at h2
    exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  · have hN0 : N = 0 := by omega
    subst hN0
    unfold uniformLittlewoodMinNat
    simp

/-- Finite-scale perturbation inequality for `uniformLittlewoodScale Q` on `0 ≤ Q ≤ F`:
`|F_Q(x₁, y₁) - F_Q(x₂, y₂)| ≤ F² · (|x₁ - x₂| + |y₁ - y₂|)`. -/
theorem abs_uniformLittlewoodScale_sub_le {Q : ℝ} {F : ℕ}
    (hQ0 : 0 ≤ Q) (hQF : Q ≤ (F : ℝ)) (x1 y1 x2 y2 : ℝ) :
    |uniformLittlewoodScale Q x1 y1 - uniformLittlewoodScale Q x2 y2| ≤
      ((F : ℝ) ^ 2) * (|x1 - x2| + |y1 - y2|) := by
  unfold uniformLittlewoodScale
  rw [← mul_sub, abs_mul, abs_of_nonneg hQ0]
  have hfloor_le : (⌊Q⌋₊ : ℝ) ≤ (F : ℝ) :=
    (Nat.floor_le hQ0).trans hQF
  have hmin := abs_uniformLittlewoodMinNat_sub_le ⌊Q⌋₊ x1 y1 x2 y2
  calc
    Q * |uniformLittlewoodMinNat ⌊Q⌋₊ x1 y1 - uniformLittlewoodMinNat ⌊Q⌋₊ x2 y2|
        ≤ (F : ℝ) * ((⌊Q⌋₊ : ℝ) * (|x1 - x2| + |y1 - y2|)) :=
          mul_le_mul hQF hmin (abs_nonneg _) (Nat.cast_nonneg F)
    _ ≤ (F : ℝ) * ((F : ℝ) * (|x1 - x2| + |y1 - y2|)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hfloor_le (add_nonneg (abs_nonneg _) (abs_nonneg _)))
            (Nat.cast_nonneg F)
    _ = ((F : ℝ) ^ 2) * (|x1 - x2| + |y1 - y2|) := by ring

/-- Discrete window-supremum functional `max_{q₀ ≤ N ≤ M} (N + 1) · V_N(x, y)` governing
`sup_{Q ∈ [q₀, M + 1)} F_Q(x, y)`. -/
noncomputable def windowMaxScale (q0 M : ℕ) (hq : q0 ≤ M) (x y : ℝ) : ℝ :=
  (Finset.Icc q0 M).sup' (Finset.nonempty_Icc.mpr hq)
    (fun N => ((N + 1 : ℕ) : ℝ) * uniformLittlewoodMinNat N x y)

theorem uniformLittlewoodScale_le_windowMaxScale {q0 M : ℕ} (hq : q0 ≤ M)
    {Q : ℝ} (hQ_lo : (q0 : ℝ) ≤ Q) (hQ_hi : Q < ((M + 1 : ℕ) : ℝ)) (x y : ℝ) :
    uniformLittlewoodScale Q x y ≤ windowMaxScale q0 M hq x y := by
  have hQ0 : 0 ≤ Q := (Nat.cast_nonneg q0).trans hQ_lo
  set N : ℕ := ⌊Q⌋₊
  have hN_lo : q0 ≤ N := Nat.le_floor hQ_lo
  have hN_lt : N < M + 1 := (Nat.floor_lt hQ0).mpr hQ_hi
  have hN_hi : N ≤ M := by omega
  have hQ_le_N1 : Q ≤ ((N + 1 : ℕ) : ℝ) := by
    push_cast
    exact le_of_lt (Nat.lt_floor_add_one Q)
  calc
    uniformLittlewoodScale Q x y
        = Q * uniformLittlewoodMinNat N x y := rfl
    _ ≤ ((N + 1 : ℕ) : ℝ) * uniformLittlewoodMinNat N x y :=
          mul_le_mul_of_nonneg_right hQ_le_N1 (uniformLittlewoodMinNat_nonneg N x y)
    _ ≤ windowMaxScale q0 M hq x y :=
          Finset.le_sup' (fun k => ((k + 1 : ℕ) : ℝ) * uniformLittlewoodMinNat k x y)
            (Finset.mem_Icc.mpr ⟨hN_lo, hN_hi⟩)

theorem exists_scale_near_windowMaxScale {q0 M : ℕ} (hq1 : 1 ≤ q0) (hq : q0 ≤ M) (x y : ℝ) :
    ∃ Q : ℝ, (q0 : ℝ) ≤ Q ∧ Q < ((M + 1 : ℕ) : ℝ) ∧
      windowMaxScale q0 M hq x y - 1 / (2 * ((M + 1 : ℕ) : ℝ)) ≤
        uniformLittlewoodScale Q x y := by
  rcases Finset.exists_mem_eq_sup' (Finset.nonempty_Icc.mpr hq)
    (fun N => ((N + 1 : ℕ) : ℝ) * uniformLittlewoodMinNat N x y) with ⟨N, hN_mem, hsup⟩
  have hN_bounds := Finset.mem_Icc.mp hN_mem
  have hM1_pos : (0 : ℝ) < ((M + 1 : ℕ) : ℝ) := by positivity
  have hM1_ge2 : (2 : ℝ) ≤ ((M + 1 : ℕ) : ℝ) := by
    have : 2 ≤ M + 1 := by omega
    exact_mod_cast this
  set δ : ℝ := 1 / (2 * ((M + 1 : ℕ) : ℝ))
  have hδ_pos : 0 < δ := by dsimp [δ]; positivity
  have hδ_lt1 : δ < 1 := by
    dsimp [δ]
    rw [div_lt_one (by positivity)]
    linarith
  set Q : ℝ := ((N + 1 : ℕ) : ℝ) - δ
  have hN_le_Q : (N : ℝ) ≤ Q := by
    dsimp [Q]; push_cast; linarith
  have hQ_lt_N1 : Q < (N : ℝ) + 1 := by
    dsimp [Q]; push_cast; linarith
  have hQ_nonneg : 0 ≤ Q := (Nat.cast_nonneg N).trans hN_le_Q
  have hfloor : ⌊Q⌋₊ = N := (Nat.floor_eq_iff hQ_nonneg).mpr ⟨hN_le_Q, hQ_lt_N1⟩
  refine ⟨Q, ?_, ?_, ?_⟩
  · exact (show (q0 : ℝ) ≤ (N : ℝ) by exact_mod_cast hN_bounds.1).trans hN_le_Q
  · refine hQ_lt_N1.trans_le ?_
    have : N + 1 ≤ M + 1 := by omega
    exact_mod_cast this
  · unfold uniformLittlewoodScale
    rw [hfloor]
    change windowMaxScale q0 M hq x y - δ ≤ (((N + 1 : ℕ) : ℝ) - δ) * uniformLittlewoodMinNat N x y
    rw [show windowMaxScale q0 M hq x y = ((N + 1 : ℕ) : ℝ) * uniformLittlewoodMinNat N x y from hsup]
    have hV_le_one : uniformLittlewoodMinNat N x y ≤ 1 := by
      have h1 := uniformLittlewoodMinNat_le_of_mem (le_refl 1) (hq1.trans hN_bounds.1) x y
      rw [Nat.cast_one] at h1
      have hx := nearestIntDist_le_half ((1 : ℝ) * x)
      have hy := nearestIntDist_le_half ((1 : ℝ) * y)
      nlinarith [h1, hx, hy, nearestIntDist_nonneg ((1 : ℝ) * x),
        nearestIntDist_nonneg ((1 : ℝ) * y)]
    nlinarith [hδ_pos, hV_le_one]

theorem abs_windowMaxScale_sub_le {q0 M : ℕ} (hq : q0 ≤ M) (x1 x2 y : ℝ) :
    |windowMaxScale q0 M hq x1 y - windowMaxScale q0 M hq x2 y| ≤
      (((M + 1 : ℕ) : ℝ) ^ 2) * |x1 - x2| := by
  have hside : ∀ a b : ℝ,
      windowMaxScale q0 M hq a y ≤
        windowMaxScale q0 M hq b y + (((M + 1 : ℕ) : ℝ) ^ 2) * |a - b| := by
    intro a b
    unfold windowMaxScale
    rw [Finset.sup'_le_iff]
    intro N hN
    have hNM : N ≤ M := (Finset.mem_Icc.mp hN).2
    have hN1_le : ((N + 1 : ℕ) : ℝ) ≤ ((M + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : N + 1 ≤ M + 1)
    have hN_le : (N : ℝ) ≤ ((M + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : N ≤ M + 1)
    have hpert := abs_uniformLittlewoodMinNat_sub_le N a y b y
    rw [sub_self, abs_zero, add_zero] at hpert
    have hV : uniformLittlewoodMinNat N a y ≤
        uniformLittlewoodMinNat N b y + (N : ℝ) * |a - b| := by
      linarith [(le_abs_self _).trans hpert]
    have hmul : ((N + 1 : ℕ) : ℝ) * uniformLittlewoodMinNat N a y ≤
        ((N + 1 : ℕ) : ℝ) * uniformLittlewoodMinNat N b y +
          ((N + 1 : ℕ) : ℝ) * ((N : ℝ) * |a - b|) := by
      nlinarith [Nat.cast_nonneg (α := ℝ) (N + 1)]
    have hsup_b : ((N + 1 : ℕ) : ℝ) * uniformLittlewoodMinNat N b y ≤
        (Finset.Icc q0 M).sup' (Finset.nonempty_Icc.mpr hq)
          (fun k => ((k + 1 : ℕ) : ℝ) * uniformLittlewoodMinNat k b y) :=
      Finset.le_sup' (fun k => ((k + 1 : ℕ) : ℝ) * uniformLittlewoodMinNat k b y) hN
    have hprod_le : ((N + 1 : ℕ) : ℝ) * ((N : ℝ) * |a - b|) ≤
        (((M + 1 : ℕ) : ℝ) ^ 2) * |a - b| := by
      have h1 : ((N + 1 : ℕ) : ℝ) * (N : ℝ) ≤ ((M + 1 : ℕ) : ℝ) ^ 2 := by
        rw [sq]
        exact mul_le_mul hN1_le hN_le (Nat.cast_nonneg N) (Nat.cast_nonneg (M + 1))
      simpa [mul_assoc] using mul_le_mul_of_nonneg_right h1 (abs_nonneg (a - b))
    linarith
  have h1 := hside x1 x2
  have h2 := hside x2 x1
  rw [abs_sub_comm x2 x1] at h2
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

theorem continuous_windowMaxScale_left {q0 M : ℕ} (hq : q0 ≤ M) (y : ℝ) :
    Continuous (fun x : ℝ => windowMaxScale q0 M hq x y) := by
  rw [Metric.continuous_iff]
  intro x ε hε
  set L : ℝ := ((M + 1 : ℕ) : ℝ) ^ 2
  have hL_pos : 0 < L := by dsimp [L]; positivity
  refine ⟨ε / L, div_pos hε hL_pos, fun x' hx' => ?_⟩
  rw [Real.dist_eq] at hx' ⊢
  calc
    |windowMaxScale q0 M hq x' y - windowMaxScale q0 M hq x y|
        ≤ L * |x' - x| := abs_windowMaxScale_sub_le hq x' x y
    _ < L * (ε / L) := mul_lt_mul_of_pos_left hx' hL_pos
    _ = ε := mul_div_cancel₀ ε (ne_of_gt hL_pos)

/-- **IVT Rational-Bridge Window Target Lemma**:
Given `c ∈ [0, 2 / (3 + √5)]`, an open box `(l', u') × (v', w')`, and a denominator threshold
`q₀ ≥ 1` with a rational `p₀ / q₀ ∈ (l', u')`, for all sufficiently large odd-Fibonacci lattice
points `(r, a, b)` in `(l', u') × (v', w')` (`q₀ < F_{2r + 1}`), there exists `x_* ∈ (l', u')`
such that `windowMaxScale q₀ (F_{2r + 1} - 1) _ x_* (b / F_{2r + 1}) = c`. -/
private theorem exists_ivt_window_target {c l' u' : ℝ}
    (hc0 : 0 ≤ c) (hc_hi : c ≤ goldenLittlewoodConstant)
    {q0 : ℕ} (hq0_pos : 1 ≤ q0) {p0 : ℤ}
    (hp0_lo : l' < (p0 : ℝ) / (q0 : ℝ)) (hp0_hi : (p0 : ℝ) / (q0 : ℝ) < u')
    {r : ℕ} (hr1 : 1 ≤ r) (hqF : q0 ≤ Nat.fib (2 * r + 1) - 1)
    {a b : ℤ} (hcop : IsCoprime a (Nat.fib (2 * r + 1) : ℤ))
    (hcong : (Nat.fib (2 * r) : ℤ) * a ≡ b [ZMOD (Nat.fib (2 * r + 1) : ℤ)])
    (ha_lo : l' < (a : ℝ) / (Nat.fib (2 * r + 1) : ℝ))
    (ha_hi : (a : ℝ) / (Nat.fib (2 * r + 1) : ℝ) < u') :
    ∃ x_star : ℝ, l' < x_star ∧ x_star < u' ∧
      windowMaxScale q0 (Nat.fib (2 * r + 1) - 1) hqF x_star
        ((b : ℝ) / (Nat.fib (2 * r + 1) : ℝ)) = c := by
  set F : ℕ := Nat.fib (2 * r + 1)
  have hF2 : 2 ≤ F := by
    dsimp [F]
    have hm := Nat.fib_mono (show 3 ≤ 2 * r + 1 by omega)
    have hf3 : Nat.fib 3 = 2 := by decide
    omega
  set x0 : ℝ := (a : ℝ) / (F : ℝ)
  set x1 : ℝ := (p0 : ℝ) / (q0 : ℝ)
  set y0 : ℝ := (b : ℝ) / (F : ℝ)
  let γ : ℝ → ℝ := fun s => (1 - s) * x0 + s * x1
  let g : ℝ → ℝ := fun s => windowMaxScale q0 (F - 1) hqF (γ s) y0
  have hγ_cont : Continuous γ := by
    dsimp [γ]
    exact ((continuous_const.sub continuous_id).mul continuous_const).add
      (continuous_id.mul continuous_const)
  have hg_cont : ContinuousOn g (Set.Icc 0 1) :=
    ((continuous_windowMaxScale_left hqF y0).comp hγ_cont).continuousOn
  have hg1 : g 1 = 0 := by
    dsimp [g, γ]
    rw [sub_self, zero_mul, one_mul, zero_add]
    apply le_antisymm
    · unfold windowMaxScale
      rw [Finset.sup'_le_iff]
      intro N hN
      have hqN : q0 ≤ N := (Finset.mem_Icc.mp hN).1
      have hV0 : uniformLittlewoodMinNat N x1 y0 ≤ 0 := by
        have hle := uniformLittlewoodMinNat_le_of_mem hq0_pos hqN x1 y0
        have hqx1 : (q0 : ℝ) * x1 = (p0 : ℝ) := by
          dsimp [x1]
          exact mul_div_cancel₀ (p0 : ℝ) (by positivity)
        rw [hqx1, nearestIntDist_intCast, zero_mul] at hle
        exact hle
      have hV_eq0 : uniformLittlewoodMinNat N x1 y0 = 0 :=
        le_antisymm hV0 (uniformLittlewoodMinNat_nonneg N x1 y0)
      rw [hV_eq0, mul_zero]
    · rcases Finset.exists_mem_eq_sup' (Finset.nonempty_Icc.mpr hqF)
        (fun N => ((N + 1 : ℕ) : ℝ) * uniformLittlewoodMinNat N x1 y0) with ⟨N, _, hsup⟩
      unfold windowMaxScale
      rw [hsup]
      exact mul_nonneg (Nat.cast_nonneg _) (uniformLittlewoodMinNat_nonneg N x1 y0)
  have hg0 : c ≤ g 0 := by
    dsimp [g, γ]
    rw [sub_zero, one_mul, zero_mul, add_zero]
    have hmem : F - 1 ∈ Finset.Icc q0 (F - 1) := Finset.mem_Icc.mpr ⟨hqF, le_rfl⟩
    have hle_sup : ((F - 1 + 1 : ℕ) : ℝ) * uniformLittlewoodMinNat (F - 1) x0 y0 ≤
        windowMaxScale q0 (F - 1) hqF x0 y0 :=
      Finset.le_sup' (fun k => ((k + 1 : ℕ) : ℝ) * uniformLittlewoodMinNat k x0 y0) hmem
    have hF_sub : F - 1 + 1 = F := by omega
    rw [hF_sub] at hle_sup
    have hexact := uniformLittlewoodMinNat_fib_rational_eq hr1 hcop hcong
    dsimp [x0, y0, F] at hle_sup
    rw [hexact] at hle_sup
    have hF_pos : (0 : ℝ) < (Nat.fib (2 * r + 1) : ℝ) := by
      have : 0 < F := by omega
      dsimp [F] at this
      positivity
    have hcancel : (Nat.fib (2 * r + 1) : ℝ) *
        ((Nat.fib (2 * r - 1) : ℝ) / ((Nat.fib (2 * r + 1) : ℝ) ^ 2)) =
        (Nat.fib (2 * r - 1) : ℝ) / (Nat.fib (2 * r + 1) : ℝ) := by
      rw [sq]
      field_simp
    rw [hcancel] at hle_sup
    have hgt_gold := (oddFib_ratio_bounds hr1).1
    linarith
  have hc_mem : c ∈ Set.Icc (g 1) (g 0) := by
    rw [hg1]
    exact ⟨hc0, hg0⟩
  have hivt := intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1) hg_cont hc_mem
  rcases hivt with ⟨s, ⟨hs0, hs1⟩, hgs⟩
  have hx0_lo' : l' < x0 := ha_lo
  have hx0_hi' : x0 < u' := ha_hi
  have hx1_lo' : l' < x1 := hp0_lo
  have hx1_hi' : x1 < u' := hp0_hi
  refine ⟨γ s, ?_, ?_, hgs⟩
  · dsimp [γ]
    by_cases hs : s = 0
    · subst hs; linarith
    · have hs_pos : 0 < s := lt_of_le_of_ne hs0 (Ne.symm hs)
      have h1 : (1 - s) * l' ≤ (1 - s) * x0 :=
        mul_le_mul_of_nonneg_left (le_of_lt hx0_lo') (by linarith)
      have h2 : s * l' < s * x1 := mul_lt_mul_of_pos_left hx1_lo' hs_pos
      linarith
  · dsimp [γ]
    by_cases hs : s = 0
    · subst hs; linarith
    · have hs_pos : 0 < s := lt_of_le_of_ne hs0 (Ne.symm hs)
      have h1 : (1 - s) * x0 ≤ (1 - s) * u' :=
        mul_le_mul_of_nonneg_left (le_of_lt hx0_hi') (by linarith)
      have h2 : s * x1 < s * u' := mul_lt_mul_of_pos_left hx1_hi' hs_pos
      linarith

/-! ## Section 3: Primitive-Recursive Cantor Tree Construction and Main Spectrum Theorems -/

/-- Stage data at depth `n` in the Cantor-Fibonacci tree for target `c ∈ [0, 2 / (3 + √5)]`. -/
private structure SpectrumStage where
  l : ℝ
  u : ℝ
  v : ℝ
  w : ℝ
  r : ℕ
  b : ℤ
  hl_lt_u : l < u
  hr2 : 2 ≤ r
  hy_lo : v < (b : ℝ) / (Nat.fib (2 * r + 1) : ℝ)
  hy_hi : (b : ℝ) / (Nat.fib (2 * r + 1) : ℝ) < w

/-- Single-step Cantor-Fibonacci stage transition with exact window control on `[F(n), F(n + 1))`,
Littlewood denominator control at `q = F(n)`, and binary sub-interval separation. -/
private theorem exists_next_spectrum_stage {c : ℝ}
    (hc0 : 0 ≤ c) (hc_hi : c ≤ goldenLittlewoodConstant)
    (n : ℕ) (S : SpectrumStage) (bit : Bool) :
    ∃ S' : SpectrumStage,
      (let Δ := (S.u - S.l) / 5
       if bit then S.l + 3 * Δ ≤ S'.l ∧ S'.u ≤ S.l + 4 * Δ
       else S.l + Δ ≤ S'.l ∧ S'.u ≤ S.l + 2 * Δ) ∧
      S.v ≤ S'.v ∧ S'.w ≤ S.w ∧
      Nat.fib (2 * S.r + 1) < Nat.fib (2 * S'.r + 1) ∧
      (∀ x y : ℝ, S'.v ≤ y → y ≤ S'.w →
        (Nat.fib (2 * S.r + 1) : ℝ) *
          nearestIntDist ((Nat.fib (2 * S.r + 1) : ℝ) * x) *
          nearestIntDist ((Nat.fib (2 * S.r + 1) : ℝ) * y) ≤
          1 / (2 * ((n + 2 : ℕ) : ℝ))) ∧
      (∀ x y Q : ℝ, S'.l ≤ x → x ≤ S'.u → S'.v ≤ y → y ≤ S'.w →
        (Nat.fib (2 * S.r + 1) : ℝ) ≤ Q → Q < (Nat.fib (2 * S'.r + 1) : ℝ) →
        uniformLittlewoodScale Q x y ≤ c + 1 / ((n + 2 : ℕ) : ℝ)) ∧
      (∃ Q_star : ℝ, ((n + 2 : ℕ) : ℝ) ≤ Q_star ∧
        ∀ x y : ℝ, S'.l ≤ x → x ≤ S'.u → S'.v ≤ y → y ≤ S'.w →
          c - 1 / ((n + 2 : ℕ) : ℝ) ≤ uniformLittlewoodScale Q_star x y) := by
  set Δ : ℝ := (S.u - S.l) / 5
  have hΔ_pos : 0 < Δ := by dsimp [Δ]; linarith [S.hl_lt_u]
  set l' : ℝ := if bit then S.l + 3 * Δ else S.l + Δ
  set u' : ℝ := if bit then S.l + 4 * Δ else S.l + 2 * Δ
  have hl'_lt_u' : l' < u' := by
    by_cases hb : bit <;> simp [l', u', hb] <;> linarith
  set Fn : ℕ := Nat.fib (2 * S.r + 1)
  have hFn2 : 2 ≤ Fn := by
    dsimp [Fn]
    have hm := Nat.fib_mono (show 3 ≤ 2 * S.r + 1 by linarith [S.hr2])
    have hf3 : Nat.fib 3 = 2 := by decide
    omega
  have hFn_pos : (0 : ℝ) < (Fn : ℝ) := by positivity
  -- Choose bridge denominator `q0 > Fn` large enough that `round` lands inside `(l', u')`
  set q0 : ℕ := max (Fn + n + 2) (⌈2 / (u' - l')⌉₊ + 1)
  have hq0_ge_Fn : Fn + n + 2 ≤ q0 := le_max_left _ _
  have hq0_pos : 1 ≤ q0 := by omega
  have hq0_pos_r : (0 : ℝ) < (q0 : ℝ) := by positivity
  have hq0_width : 2 / (u' - l') < (q0 : ℝ) := by
    have h1 : 2 / (u' - l') < ((⌈2 / (u' - l')⌉₊ + 1 : ℕ) : ℝ) := by
      push_cast; linarith [Nat.le_ceil (2 / (u' - l'))]
    exact h1.trans_le (by exact_mod_cast (le_max_right (Fn + n + 2) (⌈2 / (u' - l')⌉₊ + 1)))
  have hwidth_mul : 2 < (q0 : ℝ) * (u' - l') :=
    (div_lt_iff₀ (by linarith)).mp hq0_width
  set p0 : ℤ := round (((l' + u') / 2) * (q0 : ℝ))
  have hp0_dist : |(p0 : ℝ) - ((l' + u') / 2) * (q0 : ℝ)| ≤ 1 / 2 := by
    rw [abs_sub_comm]; exact abs_sub_round _
  rw [abs_le] at hp0_dist
  have hp0_lo : l' < (p0 : ℝ) / (q0 : ℝ) := by
    rw [lt_div_iff₀ hq0_pos_r]; linarith
  have hp0_hi : (p0 : ℝ) / (q0 : ℝ) < u' := by
    rw [div_lt_iff₀ hq0_pos_r]; linarith
  -- Shrink y-interval around `yn = S.b / Fn` to kill the bridge `[Fn, q0)` and Littlewood at `q = Fn`
  set yn : ℝ := (S.b : ℝ) / (Fn : ℝ)
  set δy : ℝ := min (min ((yn - S.v) / 2) ((S.w - yn) / 2))
    (1 / (((n + 2 : ℕ) : ℝ) * (q0 : ℝ) * (Fn : ℝ)))
  have hδy_pos : 0 < δy := by
    refine lt_min (lt_min ?_ ?_) ?_
    · linarith [S.hy_lo]
    · linarith [S.hy_hi]
    · positivity
  set v1 : ℝ := yn - δy
  set w1 : ℝ := yn + δy
  have hv1_lt_w1 : v1 < w1 := by dsimp [v1, w1]; linarith
  have hv1_ge : S.v ≤ v1 := by
    have : δy ≤ (yn - S.v) / 2 := (min_le_left _ _).trans (min_le_left _ _)
    dsimp [v1]; linarith [S.hy_lo]
  have hw1_le : w1 ≤ S.w := by
    have : δy ≤ (S.w - yn) / 2 := (min_le_left _ _).trans (min_le_right _ _)
    dsimp [w1]; linarith [S.hy_hi]
  have hδy_bridge : δy * (Fn : ℝ) ≤ 1 / (((n + 2 : ℕ) : ℝ) * (q0 : ℝ)) := by
    have hle : δy ≤ 1 / (((n + 2 : ℕ) : ℝ) * (q0 : ℝ) * (Fn : ℝ)) := min_le_right _ _
    calc
      δy * (Fn : ℝ) ≤ (1 / (((n + 2 : ℕ) : ℝ) * (q0 : ℝ) * (Fn : ℝ))) * (Fn : ℝ) :=
        mul_le_mul_of_nonneg_right hle (le_of_lt hFn_pos)
      _ = 1 / (((n + 2 : ℕ) : ℝ) * (q0 : ℝ)) := by
        field_simp
  -- Pick next coprime Fibonacci lattice point `(r', a', b')` in `(l', u') × (v1, w1)`
  rcases exists_coprime_fib_lattice_in_box hl'_lt_u' hv1_lt_w1 (S.r + q0 + 2) with
    ⟨r', a', b', hr'_ge, hr'2, hcop', hcong', ha'_lo, ha'_hi, hb'_lo, hb'_hi⟩
  set F' : ℕ := Nat.fib (2 * r' + 1)
  have hF'_gt_q0 : q0 + 1 ≤ F' := by
    have hlin : q0 + 1 ≤ 2 * r' := by omega
    have hfib : 2 * r' ≤ F' := by
      dsimp [F']
      have hle : ∀ k : ℕ, k ≤ Nat.fib (k + 1) := by
        intro k
        induction k with
        | zero => simp
        | succ m ih =>
            rcases m with _ | t
            · decide
            · have hs : Nat.fib (t + 1 + 1 + 1) =
                  Nat.fib (t + 1) + Nat.fib (t + 1 + 1) := by
                simpa [show t + 1 + 1 + 1 = (t + 1) + 2 by omega] using
                  Nat.fib_add_two (n := t + 1)
              have hp : 1 ≤ Nat.fib (t + 1) := by
                have hm := Nat.fib_mono (show 1 ≤ t + 1 by omega)
                have hf1 : Nat.fib 1 = 1 := by decide
                omega
              omega
      exact hle (2 * r')
    exact hlin.trans hfib
  have hF'_pos_nat : 0 < F' := by omega
  have hqF' : q0 ≤ F' - 1 := by omega
  have hFn_lt_F' : Fn < F' := by omega
  -- Apply IVT on `[q0, F')` to find `x_* ∈ (l', u')` with `windowMaxScale = c`
  rcases exists_ivt_window_target hc0 hc_hi hq0_pos hp0_lo hp0_hi (by omega : 1 ≤ r')
    hqF' hcop' hcong' ha'_lo ha'_hi with ⟨x_star, hx_lo, hx_hi, hx_eq_c⟩
  set y' : ℝ := (b' : ℝ) / (F' : ℝ)
  -- Shrink `[l2, u2] ⊆ (l', u')` around `x_*` and `[v2, w2] ⊆ (v1, w1)` around `y'`
  have hF'_pos : (0 : ℝ) < (F' : ℝ) := by positivity
  set δp : ℝ := min
    (min (min ((x_star - l') / 2) ((u' - x_star) / 2))
         (min ((y' - v1) / 2) ((w1 - y') / 2)))
    (1 / (4 * ((n + 2 : ℕ) : ℝ) * ((F' : ℝ) ^ 2)))
  have hδp_pos : 0 < δp := by
    refine lt_min (lt_min (lt_min ?_ ?_) (lt_min ?_ ?_)) ?_
    · linarith
    · linarith
    · linarith
    · linarith
    · positivity
  have hδp_pert : ((F' : ℝ) ^ 2) * (2 * δp) ≤ 1 / (2 * ((n + 2 : ℕ) : ℝ)) := by
    have hle : δp ≤ 1 / (4 * ((n + 2 : ℕ) : ℝ) * ((F' : ℝ) ^ 2)) := min_le_right _ _
    calc
      ((F' : ℝ) ^ 2) * (2 * δp)
          ≤ ((F' : ℝ) ^ 2) * (2 * (1 / (4 * ((n + 2 : ℕ) : ℝ) * ((F' : ℝ) ^ 2)))) :=
            mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
      _ = 1 / (2 * ((n + 2 : ℕ) : ℝ)) := by
            field_simp
            ring
  let S' : SpectrumStage := {
    l := x_star - δp
    u := x_star + δp
    v := y' - δp
    w := y' + δp
    r := r'
    b := b'
    hl_lt_u := by linarith
    hr2 := hr'2
    hy_lo := by dsimp [y']; linarith
    hy_hi := by dsimp [y']; linarith
  }
  have hS'_l_ge : l' ≤ S'.l := by
    have : δp ≤ (x_star - l') / 2 :=
      ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _)
    change l' ≤ x_star - δp; linarith
  have hS'_u_le : S'.u ≤ u' := by
    have : δp ≤ (u' - x_star) / 2 :=
      ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _)
    change x_star + δp ≤ u'; linarith
  have hS'_v_ge : v1 ≤ S'.v := by
    have : δp ≤ (y' - v1) / 2 :=
      ((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
    change v1 ≤ y' - δp; linarith
  have hS'_w_le : S'.w ≤ w1 := by
    have : δp ≤ (w1 - y') / 2 :=
      ((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
    change y' + δp ≤ w1; linarith
  have hy_bridge_dist : ∀ y : ℝ, S'.v ≤ y → y ≤ S'.w →
      nearestIntDist ((Fn : ℝ) * y) ≤ 1 / (((n + 2 : ℕ) : ℝ) * (q0 : ℝ)) := by
    intro y hy_lo hy_hi
    have hv_lo : v1 ≤ y := hS'_v_ge.trans hy_lo
    have hw_hi : y ≤ w1 := hy_hi.trans hS'_w_le
    have habs_y : |y - yn| ≤ δy := abs_le.mpr ⟨by dsimp [v1] at hv_lo; linarith,
      by dsimp [w1] at hw_hi; linarith⟩
    calc
      nearestIntDist ((Fn : ℝ) * y)
          ≤ |(Fn : ℝ) * y - (S.b : ℝ)| := nearestIntDist_le_abs_sub_int _ S.b
      _ = (Fn : ℝ) * |y - yn| := by
            have hid : (Fn : ℝ) * y - (S.b : ℝ) = (Fn : ℝ) * (y - yn) := by
              dsimp [yn]; field_simp
            rw [hid, abs_mul, abs_of_pos hFn_pos]
      _ ≤ (Fn : ℝ) * δy := mul_le_mul_of_nonneg_left habs_y (le_of_lt hFn_pos)
      _ = δy * (Fn : ℝ) := mul_comm _ _
      _ ≤ 1 / (((n + 2 : ℕ) : ℝ) * (q0 : ℝ)) := hδy_bridge
  refine ⟨S', ?_, hv1_ge.trans hS'_v_ge, hS'_w_le.trans hw1_le, hFn_lt_F', ?_, ?_, ?_⟩
  · by_cases hb : bit <;> simp [hb, l', u', Δ] at hS'_l_ge hS'_u_le ⊢ <;>
      exact ⟨hS'_l_ge, hS'_u_le⟩
  · intro x y hy_lo hy_hi
    have hdist_y := hy_bridge_dist y hy_lo hy_hi
    have hdist_x := nearestIntDist_le_half ((Fn : ℝ) * x)
    have hFn_le_q0 : (Fn : ℝ) ≤ (q0 : ℝ) := by exact_mod_cast (by omega : Fn ≤ q0)
    calc
      (Fn : ℝ) * nearestIntDist ((Fn : ℝ) * x) * nearestIntDist ((Fn : ℝ) * y)
          ≤ (q0 : ℝ) * (1 / 2) * (1 / (((n + 2 : ℕ) : ℝ) * (q0 : ℝ))) := by
            have h1 : (Fn : ℝ) * nearestIntDist ((Fn : ℝ) * x) ≤ (q0 : ℝ) * (1 / 2) :=
              mul_le_mul hFn_le_q0 hdist_x (nearestIntDist_nonneg _) (le_of_lt hq0_pos_r)
            exact mul_le_mul h1 hdist_y (nearestIntDist_nonneg _) (by positivity)
      _ = 1 / (2 * ((n + 2 : ℕ) : ℝ)) := by
            field_simp
  · intro x y Q hx_lo hx_hi hy_lo hy_hi hQ_lo hQ_hi
    by_cases hQ_bridge : Q < (q0 : ℝ)
    · -- Bridge sub-window `[Fn, q0)`
      have hQ0 : 0 ≤ Q := (le_of_lt hFn_pos).trans hQ_lo
      have hFn_le_floor : Fn ≤ ⌊Q⌋₊ := Nat.le_floor hQ_lo
      have hV := uniformLittlewoodMinNat_le_of_mem (by omega : 1 ≤ Fn) hFn_le_floor x y
      have hdist_y := hy_bridge_dist y hy_lo hy_hi
      have hdist_x := nearestIntDist_le_half ((Fn : ℝ) * x)
      unfold uniformLittlewoodScale
      calc
        Q * uniformLittlewoodMinNat ⌊Q⌋₊ x y
            ≤ (q0 : ℝ) * ((1 / 2) * (1 / (((n + 2 : ℕ) : ℝ) * (q0 : ℝ)))) := by
              have hprod : uniformLittlewoodMinNat ⌊Q⌋₊ x y ≤
                  (1 / 2) * (1 / (((n + 2 : ℕ) : ℝ) * (q0 : ℝ))) :=
                hV.trans (mul_le_mul hdist_x hdist_y (nearestIntDist_nonneg _) (by norm_num))
              exact mul_le_mul (le_of_lt hQ_bridge) hprod
                (uniformLittlewoodMinNat_nonneg _ x y) (le_of_lt hq0_pos_r)
        _ = 1 / (2 * ((n + 2 : ℕ) : ℝ)) := by field_simp
        _ ≤ c + 1 / ((n + 2 : ℕ) : ℝ) := by
              have hhalf : 1 / (2 * ((n + 2 : ℕ) : ℝ)) ≤ 1 / ((n + 2 : ℕ) : ℝ) := by
                rw [one_div_le_one_div (by positivity) (by positivity)]
                linarith [show (0 : ℝ) < ((n + 2 : ℕ) : ℝ) by positivity]
              linarith
    · -- Active sub-window `[q0, F')`
      have hq0_le_Q : (q0 : ℝ) ≤ Q := not_lt.mp hQ_bridge
      have hQ0 : 0 ≤ Q := (le_of_lt hq0_pos_r).trans hq0_le_Q
      have hF'_eq : ((F' - 1 + 1 : ℕ) : ℝ) = (F' : ℝ) := by
        exact_mod_cast (show F' - 1 + 1 = F' by omega)
      have hcenter_le : uniformLittlewoodScale Q x_star y' ≤ c := by
        have h1 := uniformLittlewoodScale_le_windowMaxScale hqF' hq0_le_Q
          (by rw [hF'_eq]; exact hQ_hi) x_star y'
        rwa [hx_eq_c] at h1
      have hpert := abs_uniformLittlewoodScale_sub_le hQ0 (le_of_lt hQ_hi) x y x_star y'
      have hx_abs : |x - x_star| ≤ δp :=
        abs_le.mpr ⟨by change x_star - δp ≤ x at hx_lo; linarith,
          by change x ≤ x_star + δp at hx_hi; linarith⟩
      have hy_abs : |y - y'| ≤ δp :=
        abs_le.mpr ⟨by change y' - δp ≤ y at hy_lo; linarith,
          by change y ≤ y' + δp at hy_hi; linarith⟩
      have hdiff_le : uniformLittlewoodScale Q x y - uniformLittlewoodScale Q x_star y' ≤
          1 / (2 * ((n + 2 : ℕ) : ℝ)) := by
        have h1 : ((F' : ℝ) ^ 2) * (|x - x_star| + |y - y'|) ≤ ((F' : ℝ) ^ 2) * (2 * δp) :=
          mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
        exact ((le_abs_self _).trans hpert).trans (h1.trans hδp_pert)
      have hhalf : 1 / (2 * ((n + 2 : ℕ) : ℝ)) ≤ 1 / ((n + 2 : ℕ) : ℝ) := by
        rw [one_div_le_one_div (by positivity) (by positivity)]
        linarith [show (0 : ℝ) < ((n + 2 : ℕ) : ℝ) by positivity]
      linarith
  · -- Witness `Q_* ∈ [q0, F')` attaining `≥ c - 1 / (n + 2)` uniformly on `[S'.l, S'.u] × [S'.v, S'.w]`
    have hF'_eq : ((F' - 1 + 1 : ℕ) : ℝ) = (F' : ℝ) := by
      exact_mod_cast (show F' - 1 + 1 = F' by omega)
    rcases exists_scale_near_windowMaxScale hq0_pos hqF' x_star y' with
      ⟨Q_star, hQ_lo, hQ_hi, hQ_near⟩
    rw [hF'_eq] at hQ_hi hQ_near
    rw [hx_eq_c] at hQ_near
    have hQ_ge_n2 : ((n + 2 : ℕ) : ℝ) ≤ Q_star := by
      have : ((n + 2 : ℕ) : ℝ) ≤ (q0 : ℝ) := by exact_mod_cast (by omega : n + 2 ≤ q0)
      exact this.trans hQ_lo
    refine ⟨Q_star, hQ_ge_n2, ?_⟩
    intro x y hx_lo hx_hi hy_lo hy_hi
    have hQ0 : 0 ≤ Q_star := (by positivity : (0 : ℝ) ≤ ((n + 2 : ℕ) : ℝ)).trans hQ_ge_n2
    have hpert := abs_uniformLittlewoodScale_sub_le hQ0 (le_of_lt hQ_hi) x_star y' x y
    have hx_abs : |x_star - x| ≤ δp := by
      rw [abs_sub_comm]
      exact abs_le.mpr ⟨by change x_star - δp ≤ x at hx_lo; linarith,
        by change x ≤ x_star + δp at hx_hi; linarith⟩
    have hy_abs : |y' - y| ≤ δp := by
      rw [abs_sub_comm]
      exact abs_le.mpr ⟨by change y' - δp ≤ y at hy_lo; linarith,
        by change y ≤ y' + δp at hy_hi; linarith⟩
    have hdiff_le : uniformLittlewoodScale Q_star x_star y' -
        uniformLittlewoodScale Q_star x y ≤ 1 / (2 * ((n + 2 : ℕ) : ℝ)) := by
      have h1 : ((F' : ℝ) ^ 2) * (|x_star - x| + |y' - y|) ≤ ((F' : ℝ) ^ 2) * (2 * δp) :=
        mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
      exact ((le_abs_self _).trans hpert).trans (h1.trans hδp_pert)
    have hF'_ge_n2 : ((n + 2 : ℕ) : ℝ) ≤ (F' : ℝ) := by
      exact_mod_cast (by omega : n + 2 ≤ F')
    have hgap_F' : 1 / (2 * (F' : ℝ)) ≤ 1 / (2 * ((n + 2 : ℕ) : ℝ)) := by
      rw [one_div_le_one_div (by positivity) (by positivity)]
      linarith
    have hsum_half : 1 / (2 * ((n + 2 : ℕ) : ℝ)) + 1 / (2 * ((n + 2 : ℕ) : ℝ)) =
        1 / ((n + 2 : ℕ) : ℝ) := by
      field_simp; ring
    linarith

/-- **Dense Continuum Exact Level-Set & Classical Littlewood Compatibility Theorem**:
For every target `c ∈ [0, 2 / (3 + √5)]` and every non-empty open rectangle
`(a₁, b₁) × (a₂, b₂) ⊆ ℝ²`, there exists an injective embedding `f : (ℕ → Bool) → ℝ × ℝ` such
that for every `ω : ℕ → Bool`:
1. `(f ω).1 ∈ Set.Ioo a₁ b₁` and `(f ω).2 ∈ Set.Ioo a₂ b₂`,
2. `uniformLittlewoodConstant (f ω).1 (f ω).2 = c`,
3. `LittlewoodPair (f ω).1 (f ω).2`. -/
theorem exists_cantor_embedding_exact_level_and_littlewood {c a1 b1 a2 b2 : ℝ}
    (hc0 : 0 ≤ c) (hc_hi : c ≤ goldenLittlewoodConstant)
    (h1 : a1 < b1) (h2 : a2 < b2) :
    ∃ f : (ℕ → Bool) → ℝ × ℝ,
      Function.Injective f ∧
      ∀ ω : ℕ → Bool,
        (f ω).1 ∈ Set.Ioo a1 b1 ∧
        (f ω).2 ∈ Set.Ioo a2 b2 ∧
        uniformLittlewoodConstant (f ω).1 (f ω).2 = c ∧
        LittlewoodPair (f ω).1 (f ω).2 := by
  -- Build initial stage `S0` inside `(a1, b1) × (a2, b2)`
  set l0 : ℝ := a1 + (b1 - a1) / 4
  set u0 : ℝ := b1 - (b1 - a1) / 4
  set v0 : ℝ := a2 + (b2 - a2) / 4
  set w0 : ℝ := b2 - (b2 - a2) / 4
  have hl0_lt_u0 : l0 < u0 := by dsimp [l0, u0]; linarith
  have hv0_lt_w0 : v0 < w0 := by dsimp [v0, w0]; linarith
  rcases exists_coprime_fib_lattice_in_box hl0_lt_u0 hv0_lt_w0 2 with
    ⟨r0, _a0, b0, _, hr0_2, _, _, _, _, hb0_lo, hb0_hi⟩
  let S0 : SpectrumStage := {
    l := l0
    u := u0
    v := v0
    w := w0
    r := r0
    b := b0
    hl_lt_u := hl0_lt_u0
    hr2 := hr0_2
    hy_lo := hb0_lo
    hy_hi := hb0_hi
  }
  choose nextStage hnext using
    fun (n : ℕ) (S : SpectrumStage) (bit : Bool) =>
      exists_next_spectrum_stage hc0 hc_hi n S bit
  let seq : (ℕ → Bool) → ℕ → SpectrumStage :=
    fun ω k => Nat.recOn k S0 (fun m prev => nextStage m prev (ω m))
  have hseq_zero : ∀ ω : ℕ → Bool, seq ω 0 = S0 := fun _ => rfl
  have hseq_succ : ∀ (ω : ℕ → Bool) (n : ℕ),
      seq ω (n + 1) = nextStage n (seq ω n) (ω n) := fun _ _ => rfl
  have hl_step : ∀ (ω : ℕ → Bool) (n : ℕ), (seq ω n).l ≤ (seq ω (n + 1)).l := by
    intro ω n
    have h := (hnext n (seq ω n) (ω n)).1
    have hΔ : 0 < ((seq ω n).u - (seq ω n).l) / 5 := by linarith [(seq ω n).hl_lt_u]
    rw [hseq_succ]
    cases hb : ω n
    · simp only [hb, Bool.false_eq_true, ↓reduceIte] at h
      linarith [h.1]
    · simp only [hb, ↓reduceIte] at h
      linarith [h.1]
  have hu_step : ∀ (ω : ℕ → Bool) (n : ℕ), (seq ω (n + 1)).u ≤ (seq ω n).u := by
    intro ω n
    have h := (hnext n (seq ω n) (ω n)).1
    have hΔ : 0 < ((seq ω n).u - (seq ω n).l) / 5 := by linarith [(seq ω n).hl_lt_u]
    rw [hseq_succ]
    cases hb : ω n
    · simp only [hb, Bool.false_eq_true, ↓reduceIte] at h
      linarith [h.2]
    · simp only [hb, ↓reduceIte] at h
      linarith [h.2]
  have hv_step : ∀ (ω : ℕ → Bool) (n : ℕ), (seq ω n).v ≤ (seq ω (n + 1)).v :=
    fun ω n => (hnext n (seq ω n) (ω n)).2.1
  have hw_step : ∀ (ω : ℕ → Bool) (n : ℕ), (seq ω (n + 1)).w ≤ (seq ω n).w :=
    fun ω n => (hnext n (seq ω n) (ω n)).2.2.1
  have hl_mono : ∀ ω : ℕ → Bool, Monotone (fun n => (seq ω n).l) :=
    fun ω => monotone_nat_of_le_succ (hl_step ω)
  have hu_anti : ∀ ω : ℕ → Bool, Antitone (fun n => (seq ω n).u) :=
    fun ω => antitone_nat_of_succ_le (hu_step ω)
  have hv_mono : ∀ ω : ℕ → Bool, Monotone (fun n => (seq ω n).v) :=
    fun ω => monotone_nat_of_le_succ (hv_step ω)
  have hw_anti : ∀ ω : ℕ → Bool, Antitone (fun n => (seq ω n).w) :=
    fun ω => antitone_nat_of_succ_le (hw_step ω)
  have hlu_cross : ∀ (ω : ℕ → Bool) (m n : ℕ), (seq ω m).l ≤ (seq ω n).u := by
    intro ω m n
    calc
      (seq ω m).l ≤ (seq ω (max m n)).l := hl_mono ω (le_max_left m n)
      _ ≤ (seq ω (max m n)).u := le_of_lt (seq ω (max m n)).hl_lt_u
      _ ≤ (seq ω n).u := hu_anti ω (le_max_right m n)
  have hvw_cross : ∀ (ω : ℕ → Bool) (m n : ℕ), (seq ω m).v ≤ (seq ω n).w := by
    intro ω m n
    calc
      (seq ω m).v ≤ (seq ω (max m n)).v := hv_mono ω (le_max_left m n)
      _ ≤ (seq ω (max m n)).w := le_of_lt ((seq ω (max m n)).hy_lo.trans (seq ω (max m n)).hy_hi)
      _ ≤ (seq ω n).w := hw_anti ω (le_max_right m n)
  let f : (ℕ → Bool) → ℝ × ℝ := fun ω =>
    (⨆ n : ℕ, (seq ω n).l, ⨆ n : ℕ, (seq ω n).v)
  have hfx_in : ∀ (ω : ℕ → Bool) (n : ℕ), (seq ω n).l ≤ (f ω).1 ∧ (f ω).1 ≤ (seq ω n).u := by
    intro ω n
    have hbdd : BddAbove (Set.range (fun k : ℕ => (seq ω k).l)) := by
      refine ⟨(seq ω 0).u, ?_⟩
      rintro _ ⟨k, rfl⟩
      exact hlu_cross ω k 0
    exact ⟨le_ciSup hbdd n, ciSup_le fun k => hlu_cross ω k n⟩
  have hfy_in : ∀ (ω : ℕ → Bool) (n : ℕ), (seq ω n).v ≤ (f ω).2 ∧ (f ω).2 ≤ (seq ω n).w := by
    intro ω n
    have hbdd : BddAbove (Set.range (fun k : ℕ => (seq ω k).v)) := by
      refine ⟨(seq ω 0).w, ?_⟩
      rintro _ ⟨k, rfl⟩
      exact hvw_cross ω k 0
    exact ⟨le_ciSup hbdd n, ciSup_le fun k => hvw_cross ω k n⟩
  have hF_strict : ∀ (ω : ℕ → Bool) (n : ℕ),
      Nat.fib (2 * (seq ω n).r + 1) < Nat.fib (2 * (seq ω (n + 1)).r + 1) :=
    fun ω n => (hnext n (seq ω n) (ω n)).2.2.2.1
  have hF_growth : ∀ (ω : ℕ → Bool) (n : ℕ), n ≤ Nat.fib (2 * (seq ω n).r + 1) := by
    intro ω n
    induction n with
    | zero => omega
    | succ k ih =>
        have hlt := hF_strict ω k
        omega
  refine ⟨f, ?_, ?_⟩
  · -- Injectivity of `f` on `ℕ → Bool`
    intro ω1 ω2 hfeq
    by_contra hne
    have hex_diff : ∃ k : ℕ, ω1 k ≠ ω2 k := Function.ne_iff.mp hne
    classical
    set n : ℕ := Nat.find hex_diff
    have hn_diff : ω1 n ≠ ω2 n := Nat.find_spec hex_diff
    have hseq_eq : ∀ k ≤ n, seq ω1 k = seq ω2 k := by
      intro k hk
      induction k with
      | zero => rfl
      | succ m ih =>
          have hm_lt : m < n := Nat.lt_of_succ_le hk
          have hbit_eq : ω1 m = ω2 m := not_ne_iff.mp (Nat.find_min hex_diff hm_lt)
          rw [hseq_succ, hseq_succ, ih (le_of_lt hm_lt), hbit_eq]
    have hSn : seq ω1 n = seq ω2 n := hseq_eq n le_rfl
    have hb1 := (hnext n (seq ω1 n) (ω1 n)).1
    have hb2 := (hnext n (seq ω2 n) (ω2 n)).1
    have hx1 := hfx_in ω1 (n + 1)
    have hx2 := hfx_in ω2 (n + 1)
    have hx_eq : (f ω1).1 = (f ω2).1 := congrArg Prod.fst hfeq
    set S := seq ω1 n
    have hΔ_pos : 0 < (S.u - S.l) / 5 := by linarith [S.hl_lt_u]
    cases h1 : ω1 n
    · -- `ω1 n = false`, so `ω2 n = true`
      have h2t : ω2 n = true := by cases h2 : ω2 n <;> simp_all
      change (if ω1 n = true then _ else _) at hb1
      change (if ω2 n = true then _ else _) at hb2
      rw [h1] at hb1
      simp only [Bool.false_eq_true, ↓reduceIte] at hb1
      rw [h2t, ← hSn] at hb2
      simp only [↓reduceIte] at hb2
      rw [hseq_succ, h1] at hx1
      rw [hseq_succ, ← hSn, h2t] at hx2
      linarith [hb1.2, hb2.1, hx1.2, hx2.1]
    · -- `ω1 n = true`, so `ω2 n = false`
      have h2f : ω2 n = false := by cases h2 : ω2 n <;> simp_all
      change (if ω1 n = true then _ else _) at hb1
      change (if ω2 n = true then _ else _) at hb2
      rw [h1] at hb1
      simp only [↓reduceIte] at hb1
      rw [h2f, ← hSn] at hb2
      simp only [Bool.false_eq_true, ↓reduceIte] at hb2
      rw [hseq_succ, h1] at hx1
      rw [hseq_succ, ← hSn, h2f] at hx2
      linarith [hb1.1, hb2.2, hx1.1, hx2.2]
  · intro ω
    have hx0 := hfx_in ω 0
    have hy0 := hfy_in ω 0
    rw [hseq_zero] at hx0 hy0
    refine ⟨?_, ?_, ?_, ?_⟩
    · refine ⟨?_, ?_⟩
      · have hlo : l0 ≤ (f ω).1 := hx0.1
        dsimp [l0] at hlo; linarith
      · have hhi : (f ω).1 ≤ u0 := hx0.2
        dsimp [u0] at hhi; linarith
    · refine ⟨?_, ?_⟩
      · have hlo : v0 ≤ (f ω).2 := hy0.1
        dsimp [v0] at hlo; linarith
      · have hhi : (f ω).2 ≤ w0 := hy0.2
        dsimp [w0] at hhi; linarith
    · -- Exact level `uniformLittlewoodConstant (f ω).1 (f ω).2 = c`
      apply le_antisymm
      · -- Show `L ≤ c + ε` for every `ε > 0`
        by_contra hgt
        have hlt_L : c < uniformLittlewoodConstant (f ω).1 (f ω).2 := not_le.mp hgt
        set ε : ℝ := (uniformLittlewoodConstant (f ω).1 (f ω).2 - c) / 2
        have hε_pos : 0 < ε := by dsimp [ε]; linarith
        set N0 : ℕ := ⌈1 / ε⌉₊
        have hN0_eps : 1 / ((N0 + 2 : ℕ) : ℝ) ≤ ε := by
          rw [div_le_iff₀ (by positivity)]
          have h1 : 1 / ε ≤ ((N0 + 2 : ℕ) : ℝ) := by
            dsimp [N0]; push_cast; linarith [Nat.le_ceil (1 / ε)]
          have h2 := (div_le_iff₀ hε_pos).mp h1
          linarith
        have hev : ∀ᶠ Q in Filter.atTop,
            uniformLittlewoodScale Q (f ω).1 (f ω).2 ≤ c + ε := by
          filter_upwards [Filter.eventually_ge_atTop
            (Nat.fib (2 * (seq ω N0).r + 1) : ℝ)] with Q hQ
          -- Find stage `n ≥ N0` with `F(n) ≤ Q < F(n + 1)`
          have hex_stage : ∃ m : ℕ, N0 ≤ m ∧ Q < (Nat.fib (2 * (seq ω m).r + 1) : ℝ) := by
            refine ⟨max N0 (⌊Q⌋₊ + 1), le_max_left _ _, ?_⟩
            have hlt_fl : Q < ((⌊Q⌋₊ + 1 : ℕ) : ℝ) := by
              push_cast; exact Nat.lt_floor_add_one Q
            have hle_m : ⌊Q⌋₊ + 1 ≤ Nat.fib (2 * (seq ω (max N0 (⌊Q⌋₊ + 1))).r + 1) :=
              (le_max_right N0 (⌊Q⌋₊ + 1)).trans (hF_growth ω _)
            exact hlt_fl.trans_le (by exact_mod_cast hle_m)
          classical
          set m : ℕ := Nat.find hex_stage
          have hm_spec : N0 ≤ m ∧ Q < (Nat.fib (2 * (seq ω m).r + 1) : ℝ) :=
            Nat.find_spec hex_stage
          have hm_gt_N0 : N0 < m := by
            by_contra hle
            have heq : m = N0 := by omega
            rw [heq] at hm_spec
            linarith [hm_spec.2]
          set n : ℕ := m - 1
          have hm_eq : m = n + 1 := by omega
          have hn_ge_N0 : N0 ≤ n := by omega
          have hQ_ge_Fn : (Nat.fib (2 * (seq ω n).r + 1) : ℝ) ≤ Q := by
            by_contra hlt_Fn
            exact Nat.find_min hex_stage (show n < m by omega) ⟨hn_ge_N0, not_le.mp hlt_Fn⟩
          have hQ_lt_Fn1 : Q < (Nat.fib (2 * (seq ω (n + 1)).r + 1) : ℝ) := by
            rw [← hm_eq]; exact hm_spec.2
          have hstage_ub := (hnext n (seq ω n) (ω n)).2.2.2.2.2.1
            (f ω).1 (f ω).2 Q (hfx_in ω (n + 1)).1 (hfx_in ω (n + 1)).2
            (hfy_in ω (n + 1)).1 (hfy_in ω (n + 1)).2 hQ_ge_Fn hQ_lt_Fn1
          have hmono_inv : 1 / ((n + 2 : ℕ) : ℝ) ≤ 1 / ((N0 + 2 : ℕ) : ℝ) := by
            rw [one_div_le_one_div (by positivity) (by positivity)]
            exact_mod_cast (by omega : N0 + 2 ≤ n + 2)
          linarith
        have hL_le := uniformLittlewoodConstant_le_of_eventually_le hev
        dsimp [ε] at hL_le
        linarith
      · -- Show `c - ε ≤ L` for every `ε > 0`
        by_contra hlt
        have hL_lt : uniformLittlewoodConstant (f ω).1 (f ω).2 < c := not_le.mp hlt
        set ε : ℝ := (c - uniformLittlewoodConstant (f ω).1 (f ω).2) / 2
        have hε_pos : 0 < ε := by dsimp [ε]; linarith
        have hfreq : ∃ᶠ Q in Filter.atTop,
            c - ε ≤ uniformLittlewoodScale Q (f ω).1 (f ω).2 := by
          rw [Filter.frequently_atTop]
          intro B
          set n : ℕ := max ⌈1 / ε⌉₊ ⌈B⌉₊
          rcases (hnext n (seq ω n) (ω n)).2.2.2.2.2.2 with ⟨Q_star, hQ_ge_n2, hQ_lb⟩
          refine ⟨Q_star, ?_, ?_⟩
          · have hB_le : B ≤ ((n + 2 : ℕ) : ℝ) := by
              have h1 : B ≤ (⌈B⌉₊ : ℝ) := Nat.le_ceil B
              have h2 : (⌈B⌉₊ : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by
                exact_mod_cast (by dsimp [n]; omega : ⌈B⌉₊ ≤ n + 2)
              exact h1.trans h2
            exact hB_le.trans hQ_ge_n2
          · have hlb := hQ_lb (f ω).1 (f ω).2 (hfx_in ω (n + 1)).1 (hfx_in ω (n + 1)).2
              (hfy_in ω (n + 1)).1 (hfy_in ω (n + 1)).2
            have hinv_le : 1 / ((n + 2 : ℕ) : ℝ) ≤ ε := by
              rw [div_le_iff₀ (by positivity)]
              have h1 : 1 / ε ≤ ((n + 2 : ℕ) : ℝ) := by
                have hc1 : 1 / ε ≤ (⌈1 / ε⌉₊ : ℝ) := Nat.le_ceil (1 / ε)
                have hc2 : (⌈1 / ε⌉₊ : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by
                  exact_mod_cast (by dsimp [n]; omega : ⌈1 / ε⌉₊ ≤ n + 2)
                exact hc1.trans hc2
              have h2 := (div_le_iff₀ hε_pos).mp h1
              linarith
            linarith
        have hL_ge : c - ε ≤ uniformLittlewoodConstant (f ω).1 (f ω).2 :=
          Filter.le_limsup_of_frequently_le hfreq
            (uniformLittlewoodScale_isBoundedUnder_le (f ω).1 (f ω).2)
        dsimp [ε] at hL_ge
        linarith
    · -- `LittlewoodPair (f ω).1 (f ω).2`
      intro ε hε N
      set n : ℕ := max N ⌈1 / ε⌉₊
      set q : ℕ := Nat.fib (2 * (seq ω n).r + 1)
      have hq_ge_n : n ≤ q := hF_growth ω n
      have hq1 : 1 ≤ q := by
        have hm := Nat.fib_mono (show 1 ≤ 2 * (seq ω n).r + 1 by omega)
        have hf1 : Nat.fib 1 = 1 := by decide
        omega
      have hlit := (hnext n (seq ω n) (ω n)).2.2.2.2.1 (f ω).1 (f ω).2
        (hfy_in ω (n + 1)).1 (hfy_in ω (n + 1)).2
      refine ⟨q, (le_max_left N _).trans hq_ge_n, hq1, ?_⟩
      have hinv_lt : 1 / (2 * ((n + 2 : ℕ) : ℝ)) < ε := by
        rw [div_lt_iff₀ (by positivity)]
        have h1 : 1 / ε ≤ ((n + 2 : ℕ) : ℝ) := by
          have hc1 : 1 / ε ≤ (⌈1 / ε⌉₊ : ℝ) := Nat.le_ceil (1 / ε)
          have hc2 : (⌈1 / ε⌉₊ : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by
            exact_mod_cast (by dsimp [n]; omega : ⌈1 / ε⌉₊ ≤ n + 2)
          exact hc1.trans hc2
        have h3 : 1 ≤ ((n + 2 : ℕ) : ℝ) * ε := (div_le_iff₀ hε).mp h1
        nlinarith [hε]
      exact hlit.trans_lt hinv_lt

/-- **Golden-Ratio Continuum Interval in the Multiplicative Dirichlet Spectrum**
(advancing Schleischitz `arXiv:2603.12611v1`, Section 10.1, Problem 4):
`[0, 2 / (3 + √5)] ⊆ 𝕊_UL ⊆ [0, 2 / 5]`. -/
theorem Icc_golden_subset_multiplicativeDirichletSpectrum :
    Set.Icc 0 goldenLittlewoodConstant ⊆ multiplicativeDirichletSpectrum := by
  intro c ⟨hc0, hc_hi⟩
  rcases exists_cantor_embedding_exact_level_and_littlewood hc0 hc_hi
    (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1) with ⟨f, _, hf⟩
  exact ⟨f (fun _ => false), (hf (fun _ => false)).2.2.1⟩

/-- **Exact Attainment of Moshchevitin's Golden-Ratio Constant `2 / (3 + √5)`**:
`2 / (3 + √5) ∈ 𝕊_UL` (sharpening Moshchevitin `arXiv:2605.26188v1`, Theorem 1 from `≥` to `=`). -/
theorem goldenLittlewoodConstant_mem_multiplicativeDirichletSpectrum :
    goldenLittlewoodConstant ∈ multiplicativeDirichletSpectrum := by
  apply Icc_golden_subset_multiplicativeDirichletSpectrum
  exact ⟨by linarith [goldenLittlewoodConstant_bounds.1], le_rfl⟩

/-- **Global Golden-Ratio Sandwich for `𝕊_UL`**:
`[0, 2 / (3 + √5)] ⊆ 𝕊_UL ∧ 𝕊_UL ⊆ [0, 2 / 5]` with `2 / (3 + √5) = (3 - √5) / 2`. -/
theorem multiplicativeDirichletSpectrum_golden_sandwich :
    Set.Icc 0 (2 / (3 + Real.sqrt 5)) ⊆ multiplicativeDirichletSpectrum ∧
      multiplicativeDirichletSpectrum ⊆ Set.Icc 0 (2 / 5) ∧
      2 / (3 + Real.sqrt 5) = (3 - Real.sqrt 5) / 2 :=
  ⟨Icc_golden_subset_multiplicativeDirichletSpectrum,
    multiplicativeDirichletSpectrum_subset_Icc,
    goldenLittlewoodConstant_eq⟩

/-! ## Section 4: Zero-Custom-Definition Mathlib-Primitive Parity Theorem -/

/-- **Claim-to-Lean Parity Theorem (Zero Project-Specific Definitions)**:
For every `c ∈ [0, 2 / (3 + √5)]` and every non-empty open rectangle `(a₁, b₁) × (a₂, b₂) ⊆ ℝ²`,
there exists an injective Cantor map `f : (ℕ → Bool) → ℝ × ℝ` into `(a₁, b₁) × (a₂, b₂)` on which
the uniform Littlewood `limsup` equals `c` identically while Littlewood's `liminf = 0` criterion
holds simultaneously, and globally every `(x, y) ∈ ℝ²` has uniform Littlewood `limsup` in
`[0, 2 / 5]`. -/
theorem schleischitz_problem4_continuum_interval_mathlib_primitives :
    (∀ c a1 b1 a2 b2 : ℝ,
      0 ≤ c → c ≤ 2 / (3 + Real.sqrt 5) → a1 < b1 → a2 < b2 →
        ∃ f : (ℕ → Bool) → ℝ × ℝ,
          Function.Injective f ∧
          ∀ ω : ℕ → Bool,
            a1 < (f ω).1 ∧ (f ω).1 < b1 ∧
            a2 < (f ω).2 ∧ (f ω).2 < b2 ∧
            Filter.limsup
              (fun Q : ℝ =>
                if hN : 1 ≤ ⌊Q⌋₊ then
                  Q * (Finset.Icc 1 ⌊Q⌋₊).inf' (Finset.nonempty_Icc.mpr hN)
                    (fun q : ℕ =>
                      |(q : ℝ) * (f ω).1 - (round ((q : ℝ) * (f ω).1) : ℝ)| *
                      |(q : ℝ) * (f ω).2 - (round ((q : ℝ) * (f ω).2) : ℝ)|)
                else 0)
              Filter.atTop = c ∧
            ∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ q : ℕ,
              N ≤ q ∧ 1 ≤ q ∧
              (q : ℝ) * |(q : ℝ) * (f ω).1 - (round ((q : ℝ) * (f ω).1) : ℝ)| *
                |(q : ℝ) * (f ω).2 - (round ((q : ℝ) * (f ω).2) : ℝ)| < ε) ∧
    (∀ x y : ℝ,
      0 ≤ Filter.limsup
        (fun Q : ℝ =>
          if hN : 1 ≤ ⌊Q⌋₊ then
            Q * (Finset.Icc 1 ⌊Q⌋₊).inf' (Finset.nonempty_Icc.mpr hN)
              (fun q : ℕ =>
                |(q : ℝ) * x - (round ((q : ℝ) * x) : ℝ)| *
                |(q : ℝ) * y - (round ((q : ℝ) * y) : ℝ)|)
          else 0)
        Filter.atTop ∧
      Filter.limsup
        (fun Q : ℝ =>
          if hN : 1 ≤ ⌊Q⌋₊ then
            Q * (Finset.Icc 1 ⌊Q⌋₊).inf' (Finset.nonempty_Icc.mpr hN)
              (fun q : ℕ =>
                |(q : ℝ) * x - (round ((q : ℝ) * x) : ℝ)| *
                |(q : ℝ) * y - (round ((q : ℝ) * y) : ℝ)|)
          else 0)
        Filter.atTop ≤ 2 / 5) := by
  have hfun_eq : ∀ x y : ℝ,
      (fun Q : ℝ =>
        if hN : 1 ≤ ⌊Q⌋₊ then
          Q * (Finset.Icc 1 ⌊Q⌋₊).inf' (Finset.nonempty_Icc.mpr hN)
            (fun q : ℕ =>
              |(q : ℝ) * x - (round ((q : ℝ) * x) : ℝ)| *
              |(q : ℝ) * y - (round ((q : ℝ) * y) : ℝ)|)
        else 0) = (fun Q : ℝ => uniformLittlewoodScale Q x y) := by
    intro x y
    funext Q
    unfold uniformLittlewoodScale uniformLittlewoodMinNat nearestIntDist
    split_ifs <;> ring
  refine ⟨?_, ?_⟩
  · intro c a1 b1 a2 b2 hc0 hc_hi h1 h2
    rcases exists_cantor_embedding_exact_level_and_littlewood hc0 hc_hi h1 h2 with ⟨f, hinj, hf⟩
    refine ⟨f, hinj, fun ω => ?_⟩
    rcases hf ω with ⟨⟨ha1, hb1⟩, ⟨ha2, hb2⟩, hL, hlit⟩
    refine ⟨ha1, hb1, ha2, hb2, ?_, hlit⟩
    rw [hfun_eq]
    exact hL
  · intro x y
    rw [hfun_eq]
    exact ⟨uniformLittlewoodConstant_nonneg x y, uniformLittlewoodConstant_le_two_fifths x y⟩

end TruthMines.LittlewoodConjecture
