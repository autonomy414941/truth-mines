module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.Order.MonotoneConvergence
public import TruthMines.YangMills4DMassGap.HypercubicAxisSwap

/-!
# Non-Perturbative All-`β` 4D `SU(N)` Static Quark–Antiquark Potential Positivity, Bachas Concavity & String Tension

Proves across **all couplings `β > 0`** and all `N ≥ 2` in 4D `SU(N)` Wilson lattice gauge theory:
1. **Strict All-Coupling Non-Abelian Static Potential Floor**
   (`finiteStaticPotential_ge_centerRate`, `finiteStaticPotential_ge_max_centerRate`):
   Zero separation satisfies `finiteStaticPotential N L β x₀ 0 T = 0`, every positive finite-`T`
   Wilson loop (`1 ≤ R < L 0`, `1 ≤ T ≤ L 1`, `N ≥ 2`, `β > 0`) satisfies
   `finiteStaticPotential N L β x₀ R T ≥ -log (1 - e^{-12β}) > 0`, and when `1 ≤ T < L 1` both
   axes combine to give the Simon–Yaffe perimeter-type lower bound
   `finiteStaticPotential N L β x₀ R T ≥ max 1 (R / T) * (-log (1 - e^{-12β}))`.
2. **Exact 4D `SU(N)` Bachas Spatial Concavity** (`finiteStaticPotential_concave_even`):
   On even extent `L 0 = 2 * M`, the single positivity hypothesis `0 < (⟨W_{(2r)×T}⟩_{N, L, β}).re`
   (`1 ≤ r`, `r + 1 ≤ M`, `1 ≤ T`) automatically forces strict positivity of both neighbor loops
   `(2(r - 1)) × T` and `(2(r + 1)) × T` and establishes
   `2 * V_{N, L, β}(2r; T) ≥ V_{N, L, β}(2(r - 1); T) + V_{N, L, β}(2(r + 1); T)`.
3. **Thermodynamic-Limit Monotonicity, Subadditivity & Asymptotic String Tension**
   (`isStaticPotentialProfile_of_tendsto_wilson`, `staticPotential_monotone`,
   `staticPotential_slope_antitone`, `staticPotential_subadditive`,
   `staticPotential_tendsto_stringTension_and_lowerBound`,
   `asymptoticStringTension_linearPlusPerimeter_eq`):
   Every thermodynamic/large-`T` limit `V : ℕ → ℝ` of `finiteStaticPotential` inherits `V 0 = 0`,
   `0 ≤ V r`, and concavity, which rigorously forces everywhere-attractive monotonicity
   `V r ≤ V (r + 1)`, subadditivity `V (a + b) ≤ V a + V b`, existence of the asymptotic string
   tension `σ(V) = ⨅ r ≥ 1, V r / r = lim_{r → ∞} V r / r ≥ 0`, and `V r ≥ σ(V) * r` (covering both
   strictly confining `σ > 0` and screened perimeter `σ = 0` profiles, witnessed explicitly by
   `asymptoticStringTension_linearPlusPerimeter_eq`).
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.YangMills4DMassGap

open MeasureTheory Set Finset Matrix Filter
open scoped BigOperators Matrix Topology

/-! ## Section 3: All-`β` Static Quark–Antiquark Potential Positivity, Bachas Concavity & String Tension -/

theorem rectWilsonLoop_zero_width {N : ℕ} (hN : 1 ≤ N) {L : Fin 4 → ℕ}
    (x₀ : Site4D L) (T : ℕ) (U : GaugeConfig N L) :
    rectWilsonLoop x₀ 0 T U = 1 := by
  have hNr : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hhol : rectLoopHolonomy x₀ 0 T U = 1 := by
    unfold rectLoopHolonomy
    simp [lineHolonomy, shiftSiteN]
  unfold rectWilsonLoop
  rw [hhol]
  change ((1 : Matrix (Fin N) (Fin N) ℂ).trace) / (N : ℂ) = 1
  simp [Matrix.trace_one, hNr]

theorem wilsonExpectationC_rectWilsonLoop_zero_width {N : ℕ} (hN : 1 ≤ N)
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] (β : ℝ) (x₀ : Site4D L) (T : ℕ) :
    wilsonExpectationC N L β (rectWilsonLoop x₀ 0 T) = 1 := by
  have hZ : (partitionFunction N L β : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt (partitionFunction_pos N L β))
  unfold wilsonExpectationC
  simp_rw [rectWilsonLoop_zero_width hN x₀ T, mul_one]
  rw [integral_complex_ofReal]
  exact div_self hZ

/-- Finite-`T` static quark–antiquark potential extracted from `R × T` rectangular Wilson loops:
`V_{N, L, β}(R; T) = -log ((⟨W_{R×T}⟩_{N, L, β}).re) / T`. -/
noncomputable def finiteStaticPotential (N : ℕ) (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)]
    (β : ℝ) (x₀ : Site4D L) (R T : ℕ) : ℝ :=
  -Real.log ((wilsonExpectationC N L β (rectWilsonLoop x₀ R T)).re) / (T : ℝ)

theorem finiteStaticPotential_zero_width {N : ℕ} (hN : 1 ≤ N)
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] (β : ℝ) (x₀ : Site4D L) (T : ℕ) :
    finiteStaticPotential N L β x₀ 0 T = 0 := by
  unfold finiteStaticPotential
  rw [wilsonExpectationC_rectWilsonLoop_zero_width hN β x₀ T]
  simp

/-- **Strict All-Coupling Lower Bound on the 4D `SU(N)` Static Quark–Antiquark Potential**:
For every `N ≥ 2`, `1 ≤ R < L 0`, `1 ≤ T ≤ L 1`, and `β > 0`, whenever
`0 < (⟨W_{R×T}⟩_{N, L, β}).re`, the finite-`T` static potential satisfies
`finiteStaticPotential N L β x₀ R T ≥ -log (1 - e^{-12β}) > 0`. -/
theorem finiteStaticPotential_ge_centerRate {N : ℕ} (hN : 2 ≤ N)
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (x₀ : Site4D L) {R T : ℕ} (hR1 : 1 ≤ R) (hRL : R < L 0)
    (hT1 : 1 ≤ T) (hTL : T ≤ L 1) {β : ℝ} (hβ : 0 < β)
    (hpos : 0 < (wilsonExpectationC N L β (rectWilsonLoop x₀ R T)).re) :
    0 < -Real.log (1 - Real.exp (-12 * β)) ∧
      -Real.log (1 - Real.exp (-12 * β)) ≤ finiteStaticPotential N L β x₀ R T := by
  have hexp_lt : Real.exp (-12 * β) < 1 :=
    Real.exp_lt_one_iff.mpr (by linarith)
  have hq_pos : 0 < 1 - Real.exp (-12 * β) := by linarith
  have hq_lt_one : 1 - Real.exp (-12 * β) < 1 := by
    have := Real.exp_pos (-12 * β)
    linarith
  have hrate_pos : 0 < -Real.log (1 - Real.exp (-12 * β)) :=
    neg_pos.mpr (Real.log_neg hq_pos hq_lt_one)
  refine ⟨hrate_pos, ?_⟩
  have hre_le_norm :
      (wilsonExpectationC N L β (rectWilsonLoop x₀ R T)).re ≤
        ‖wilsonExpectationC N L β (rectWilsonLoop x₀ R T)‖ :=
    le_trans (le_abs_self _) (Complex.abs_re_le_norm _)
  have hnorm_le := norm_wilsonExpectationC_rectWilsonLoop_le_temporal hN (le_of_lt hβ) x₀
    hR1 hRL hTL
  have hlog_le :
      Real.log ((wilsonExpectationC N L β (rectWilsonLoop x₀ R T)).re) ≤
        (T : ℝ) * Real.log (1 - Real.exp (-12 * β)) := by
    calc Real.log ((wilsonExpectationC N L β (rectWilsonLoop x₀ R T)).re)
        ≤ Real.log ((1 - Real.exp (-12 * β)) ^ T) :=
          Real.log_le_log hpos (le_trans hre_le_norm hnorm_le)
      _ = (T : ℝ) * Real.log (1 - Real.exp (-12 * β)) := Real.log_pow _ T
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
  unfold finiteStaticPotential
  rw [le_div_iff₀ hT_pos]
  linarith

/-- **Two-Axis Simon–Yaffe Perimeter-Type Lower Bound on the 4D `SU(N)` Finite-`T` Static Potential**:
When both loop dimensions are non-winding (`1 ≤ R < L 0`, `1 ≤ T < L 1`, `N ≥ 2`, `β > 0`) and
`0 < (⟨W_{R×T}⟩_{N, L, β}).re`, combining spatial and temporal `ℤ_N` center-vortex factorization
yields `max 1 (R / T) * (-log (1 - e^{-12β})) ≤ finiteStaticPotential N L β x₀ R T`. -/
theorem finiteStaticPotential_ge_max_centerRate {N : ℕ} (hN : 2 ≤ N)
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (x₀ : Site4D L) {R T : ℕ} (hR1 : 1 ≤ R) (hRL : R < L 0)
    (hT1 : 1 ≤ T) (hTL : T < L 1) {β : ℝ} (hβ : 0 < β)
    (hpos : 0 < (wilsonExpectationC N L β (rectWilsonLoop x₀ R T)).re) :
    0 < -Real.log (1 - Real.exp (-12 * β)) ∧
      max 1 ((R : ℝ) / (T : ℝ)) * (-Real.log (1 - Real.exp (-12 * β))) ≤
        finiteStaticPotential N L β x₀ R T := by
  have h1 := finiteStaticPotential_ge_centerRate hN x₀ hR1 hRL hT1 (le_of_lt hTL) hβ hpos
  refine ⟨h1.1, ?_⟩
  rw [max_mul_of_nonneg _ _ (le_of_lt h1.1), one_mul]
  refine max_le h1.2 ?_
  have hre_le_norm :
      (wilsonExpectationC N L β (rectWilsonLoop x₀ R T)).re ≤
        ‖wilsonExpectationC N L β (rectWilsonLoop x₀ R T)‖ :=
    Complex.re_le_norm _
  have hnorm_le := le_trans
    (norm_wilsonExpectationC_rectWilsonLoop_le_min hN (le_of_lt hβ) x₀ hR1 hRL hT1 hTL)
    (min_le_left _ _)
  have hlog_le :
      Real.log ((wilsonExpectationC N L β (rectWilsonLoop x₀ R T)).re) ≤
        (R : ℝ) * Real.log (1 - Real.exp (-12 * β)) := by
    calc Real.log ((wilsonExpectationC N L β (rectWilsonLoop x₀ R T)).re)
        ≤ Real.log ((1 - Real.exp (-12 * β)) ^ R) :=
          Real.log_le_log hpos (le_trans hre_le_norm hnorm_le)
      _ = (R : ℝ) * Real.log (1 - Real.exp (-12 * β)) := Real.log_pow _ R
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
  unfold finiteStaticPotential
  rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hT_pos]
  linarith

/-- **Non-Perturbative All-`β` Bachas Spatial Concavity of the 4D `SU(N)` Static Potential**:
On any 4D periodic torus with `L 0 = 2 * M`, for all `1 ≤ N`, `β ∈ ℝ`, `1 ≤ r` with `r + 1 ≤ M`,
and `1 ≤ T`, the single positivity hypothesis `0 < (⟨W_{(2r)×T}⟩_{N, L, β}).re` automatically
implies strict positivity of both neighbors `(2(r - 1)) × T` and `(2(r + 1)) × T` and proves
`2 * V_{N, L, β}(2r; T) ≥ V_{N, L, β}(2(r - 1); T) + V_{N, L, β}(2(r + 1); T)`. -/
theorem finiteStaticPotential_concave_even {N : ℕ} (hN : 1 ≤ N)
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {M : ℕ} (heven : L 0 = 2 * M) (β : ℝ)
    (x₀ : Site4D L) {r T : ℕ} (hr1 : 1 ≤ r) (hrM : r + 1 ≤ M) (hT : 1 ≤ T)
    (hpos : 0 < (wilsonExpectationC N L β (rectWilsonLoop x₀ (2 * r) T)).re) :
    0 < (wilsonExpectationC N L β (rectWilsonLoop x₀ (2 * (r - 1)) T)).re ∧
    0 < (wilsonExpectationC N L β (rectWilsonLoop x₀ (2 * (r + 1)) T)).re ∧
    finiteStaticPotential N L β x₀ (2 * (r - 1)) T +
        finiteStaticPotential N L β x₀ (2 * (r + 1)) T ≤
      2 * finiteStaticPotential N L β x₀ (2 * r) T := by
  let xBase : Site4D L := Function.update x₀ 0 0
  have hxBase : xBase 0 = 0 := by simp [xBase]
  have hsp : ∀ (k : ℕ) (μ : Fin 4), μ ≠ 0 → (shiftSiteBack0 xBase k) μ = x₀ μ := by
    intro k μ hμ; simp [shiftSiteBack0, xBase, Function.update_of_ne hμ]
  have hnonneg_prev :
      0 ≤ (wilsonExpectationC N L β (rectWilsonLoop x₀ (2 * (r - 1)) T)).re := by
    rw [← wilsonExpectationC_rectWilsonLoop_shift0_eq β _ x₀ (hsp (r - 1)) (2 * (r - 1)) T]
    exact (rectWilsonLoop_even_expectation_nonneg hN heven β hxBase (by omega) T).2
  have hnonneg_next :
      0 ≤ (wilsonExpectationC N L β (rectWilsonLoop x₀ (2 * (r + 1)) T)).re := by
    rw [← wilsonExpectationC_rectWilsonLoop_shift0_eq β _ x₀ (hsp (r + 1)) (2 * (r + 1)) T]
    exact (rectWilsonLoop_even_expectation_nonneg hN heven β hxBase hrM T).2
  have hlc := rectWilsonLoop_expectation_logConvex hN heven β x₀ hr1 hrM T
  have hsq_pos : 0 < ((wilsonExpectationC N L β (rectWilsonLoop x₀ (2 * r) T)).re) ^ 2 :=
    sq_pos_of_pos hpos
  have hprod_pos :
      0 < (wilsonExpectationC N L β (rectWilsonLoop x₀ (2 * (r - 1)) T)).re *
          (wilsonExpectationC N L β (rectWilsonLoop x₀ (2 * (r + 1)) T)).re :=
    lt_of_lt_of_le hsq_pos hlc
  have hpos_prev :
      0 < (wilsonExpectationC N L β (rectWilsonLoop x₀ (2 * (r - 1)) T)).re := by
    rcases lt_or_eq_of_le hnonneg_prev with hlt | heq
    · exact hlt
    · rw [← heq, zero_mul] at hprod_pos; exact False.elim (lt_irrefl 0 hprod_pos)
  have hpos_next :
      0 < (wilsonExpectationC N L β (rectWilsonLoop x₀ (2 * (r + 1)) T)).re := by
    rcases lt_or_eq_of_le hnonneg_next with hlt | heq
    · exact hlt
    · rw [← heq, mul_zero] at hprod_pos; exact False.elim (lt_irrefl 0 hprod_pos)
  refine ⟨hpos_prev, hpos_next, ?_⟩
  have hlog_ineq :
      2 * Real.log ((wilsonExpectationC N L β (rectWilsonLoop x₀ (2 * r) T)).re) ≤
        Real.log ((wilsonExpectationC N L β (rectWilsonLoop x₀ (2 * (r - 1)) T)).re) +
          Real.log ((wilsonExpectationC N L β (rectWilsonLoop x₀ (2 * (r + 1)) T)).re) := by
    have h1 := Real.log_le_log hsq_pos hlc
    rw [Real.log_pow, Nat.cast_ofNat,
      Real.log_mul (ne_of_gt hpos_prev) (ne_of_gt hpos_next)] at h1
    exact h1
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
  unfold finiteStaticPotential
  rw [← add_div, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hT_pos)

/-- Structural axioms inherited by any thermodynamic/infinite-`T` static quark–antiquark potential
profile `V : ℕ → ℝ` of 4D `SU(N)` Wilson lattice gauge theory. -/
structure IsStaticPotentialProfile (V : ℕ → ℝ) : Prop where
  zero_at_zero : V 0 = 0
  nonneg : ∀ r : ℕ, 0 ≤ V r
  concave : ∀ r : ℕ, 1 ≤ r → V (r - 1) + V (r + 1) ≤ 2 * V r

/-- Concrete linear-plus-perimeter potential profile (`V(0) = 0`, `V(r) = σ r + c` for `r ≥ 1`
with `σ, c ≥ 0`), encompassing both strictly confining (`σ > 0`) and screened perimeter (`σ = 0`)
concave regimes. -/
theorem isStaticPotentialProfile_linearPlusPerimeter {σ c : ℝ} (hσ : 0 ≤ σ) (hc : 0 ≤ c) :
    IsStaticPotentialProfile (fun r : ℕ => if r = 0 then 0 else σ * (r : ℝ) + c) where
  zero_at_zero := by simp
  nonneg r := by
    split_ifs with h
    · exact le_rfl
    · positivity
  concave r hr := by
    by_cases hr1 : r = 1
    · subst hr1
      simp
      linarith
    · have hr_ne : r ≠ 0 := by omega
      have hsub_ne : r - 1 ≠ 0 := by omega
      simp [hr_ne, hsub_ne, Nat.cast_sub hr]
      linarith

/-- Pointwise thermodynamic / large-`T` limits of 4D `SU(N)` `finiteStaticPotential` profiles
automatically satisfy `IsStaticPotentialProfile`. -/
theorem isStaticPotentialProfile_of_tendsto_wilson
    {N : ℕ} (hN : 2 ≤ N)
    (Lseq : ℕ → Fin 4 → ℕ) [∀ k μ, NeZero (Lseq k μ)]
    (Mseq : ℕ → ℕ) (heven : ∀ k, Lseq k 0 = 2 * Mseq k)
    (hM_tendsto : Tendsto Mseq atTop atTop)
    (β : ℝ) (hβ : 0 < β)
    (xseq : ∀ k, Site4D (Lseq k))
    (Tseq : ℕ → ℕ) (hT1 : ∀ k, 1 ≤ Tseq k) (hTL : ∀ k, Tseq k ≤ Lseq k 1)
    (hpos : ∀ r : ℕ, 1 ≤ r → ∀ᶠ k in atTop,
      0 < (wilsonExpectationC N (Lseq k) β (rectWilsonLoop (xseq k) (2 * r) (Tseq k))).re)
    {V : ℕ → ℝ}
    (hlim : ∀ r : ℕ,
      Tendsto (fun k => finiteStaticPotential N (Lseq k) β (xseq k) (2 * r) (Tseq k))
        atTop (nhds (V r))) :
    IsStaticPotentialProfile V where
  zero_at_zero := by
    have h0 : (fun k => finiteStaticPotential N (Lseq k) β (xseq k) (2 * 0) (Tseq k)) =
        fun _ => (0 : ℝ) := by
      funext k
      simpa using finiteStaticPotential_zero_width (by omega : 1 ≤ N) β (xseq k) (Tseq k)
    have ht0 := hlim 0
    rw [h0] at ht0
    exact tendsto_nhds_unique ht0 tendsto_const_nhds
  nonneg r := by
    by_cases hr : r = 0
    · subst hr
      have h0 : (fun k => finiteStaticPotential N (Lseq k) β (xseq k) (2 * 0) (Tseq k)) =
          fun _ => (0 : ℝ) := by
        funext k
        simpa using finiteStaticPotential_zero_width (by omega : 1 ≤ N) β (xseq k) (Tseq k)
      have ht0 := hlim 0
      rw [h0] at ht0
      rw [tendsto_nhds_unique ht0 tendsto_const_nhds]
    · have hr1 : 1 ≤ r := by omega
      have hM_ev : ∀ᶠ k in atTop, r + 1 ≤ Mseq k := hM_tendsto.eventually_ge_atTop (r + 1)
      have hev : ∀ᶠ k in atTop,
          0 ≤ finiteStaticPotential N (Lseq k) β (xseq k) (2 * r) (Tseq k) := by
        filter_upwards [hM_ev, hpos r hr1] with k hkM hkpos
        have hRL : 2 * r < Lseq k 0 := by rw [heven k]; omega
        have hge := finiteStaticPotential_ge_centerRate hN (xseq k)
          (by omega : 1 ≤ 2 * r) hRL (hT1 k) (hTL k) hβ hkpos
        exact le_trans (le_of_lt hge.1) hge.2
      exact ge_of_tendsto (hlim r) hev
  concave r hr1 := by
    have hM_ev : ∀ᶠ k in atTop, r + 1 ≤ Mseq k := hM_tendsto.eventually_ge_atTop (r + 1)
    have hev : ∀ᶠ k in atTop,
        finiteStaticPotential N (Lseq k) β (xseq k) (2 * (r - 1)) (Tseq k) +
          finiteStaticPotential N (Lseq k) β (xseq k) (2 * (r + 1)) (Tseq k) ≤
        2 * finiteStaticPotential N (Lseq k) β (xseq k) (2 * r) (Tseq k) := by
      filter_upwards [hM_ev, hpos r hr1] with k hkM hkpos
      exact (finiteStaticPotential_concave_even (by omega : 1 ≤ N) (heven k) β (xseq k)
        hr1 hkM (hT1 k) hkpos).2.2
    exact le_of_tendsto_of_tendsto
      ((hlim (r - 1)).add (hlim (r + 1)))
      (tendsto_const_nhds.mul (hlim r))
      hev

/-- Discrete first differences `V (r + 1) - V r` of a concave profile are antitone. -/
theorem staticPotential_diff_antitone {V : ℕ → ℝ} (hV : IsStaticPotentialProfile V) :
    Antitone (fun r : ℕ => V (r + 1) - V r) := by
  refine antitone_nat_of_succ_le fun r => ?_
  have hc := hV.concave (r + 1) (by omega)
  simp only [Nat.add_sub_cancel] at hc
  linarith

/-- **Everywhere-Attractive Monotonicity of the Static Quark–Antiquark Potential**:
Concavity plus non-negativity rigorously forces `V r ≤ V (r + 1)` at every distance `r : ℕ`
(the quark–antiquark force is never repulsive). -/
theorem staticPotential_monotone {V : ℕ → ℝ} (hV : IsStaticPotentialProfile V) :
    Monotone V := by
  refine monotone_nat_of_le_succ fun r => ?_
  by_contra hnot
  have hlt : V (r + 1) < V r := lt_of_not_ge hnot
  set δ : ℝ := V r - V (r + 1) with hδ_def
  have hδ_pos : 0 < δ := by linarith
  have hanti := staticPotential_diff_antitone hV
  have hbound : ∀ k : ℕ, V (r + k) ≤ V r - (k : ℝ) * δ := by
    intro k
    induction k with
    | zero => simp
    | succ m ih =>
      have hstep : V (r + m + 1) - V (r + m) ≤ V (r + 1) - V r :=
        hanti (Nat.le_add_right r m)
      rw [← Nat.add_assoc]
      push_cast
      linarith
  obtain ⟨K, hK⟩ := exists_nat_gt (V r / δ)
  have hneg : V (r + K) < 0 := by
    have hmul : V r < (K : ℝ) * δ := (div_lt_iff₀ hδ_pos).mp hK
    linarith [hbound K]
  linarith [hV.nonneg (r + K)]

/-- Secant slopes `V r / r` (`r ≥ 1`) of `V` are non-increasing with separation `r`. -/
theorem staticPotential_slope_antitone {V : ℕ → ℝ} (hV : IsStaticPotentialProfile V) :
    Antitone (fun r : { r : ℕ // 1 ≤ r } => V r.1 / (r.1 : ℝ)) := by
  have hanti_diff := staticPotential_diff_antitone hV
  have hstep : ∀ m : ℕ, 1 ≤ m → V (m + 1) / ((m + 1 : ℕ) : ℝ) ≤ V m / (m : ℝ) := by
    intro m hm
    have htel : (m : ℝ) * (V (m + 1) - V m) ≤ V m := by
      have hsum_eq : ∑ j ∈ Finset.range m, (V (j + 1) - V j) = V m := by
        rw [Finset.sum_range_sub, hV.zero_at_zero, sub_zero]
      have hsum_ge : ∑ _j ∈ Finset.range m, (V (m + 1) - V m) ≤
          ∑ j ∈ Finset.range m, (V (j + 1) - V j) := by
        refine Finset.sum_le_sum fun j hj => ?_
        exact hanti_diff (le_of_lt (Finset.mem_range.mp hj))
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, hsum_eq] at hsum_ge
      exact hsum_ge
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [div_le_div_iff₀ hm1_pos hm_pos]
    push_cast at htel ⊢
    linarith
  intro ⟨a, ha⟩ ⟨b, hb⟩ hab
  change a ≤ b at hab
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction k with
  | zero => simp
  | succ n ih =>
    exact le_trans (hstep (a + n) (by omega)) (ih (by omega) (by omega))

/-- **Subadditivity of the Static Quark–Antiquark Potential** (absence of super-linear screening):
`V (a + b) ≤ V a + V b` for all `a, b : ℕ`. -/
theorem staticPotential_subadditive {V : ℕ → ℝ} (hV : IsStaticPotentialProfile V) (a b : ℕ) :
    V (a + b) ≤ V a + V b := by
  by_cases ha : a = 0
  · subst ha; simp [hV.zero_at_zero]
  · by_cases hb : b = 0
    · subst hb; simp [hV.zero_at_zero]
    · have ha1 : 1 ≤ a := by omega
      have hb1 : 1 ≤ b := by omega
      have hab1 : 1 ≤ a + b := by omega
      have hanti := staticPotential_slope_antitone hV
      have hsa : V (a + b) / ((a + b : ℕ) : ℝ) ≤ V a / (a : ℝ) :=
        hanti (a := ⟨a, ha1⟩) (b := ⟨a + b, hab1⟩) (Nat.le_add_right a b)
      have hsb : V (a + b) / ((a + b : ℕ) : ℝ) ≤ V b / (b : ℝ) :=
        hanti (a := ⟨b, hb1⟩) (b := ⟨a + b, hab1⟩) (Nat.le_add_left b a)
      have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr (by omega)
      have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (by omega)
      have hab_pos : (0 : ℝ) < ((a + b : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have h1 : (a : ℝ) * (V (a + b) / ((a + b : ℕ) : ℝ)) ≤ V a := by
        have := mul_le_mul_of_nonneg_left hsa (le_of_lt ha_pos)
        rwa [mul_div_cancel₀ _ (ne_of_gt ha_pos)] at this
      have h2 : (b : ℝ) * (V (a + b) / ((a + b : ℕ) : ℝ)) ≤ V b := by
        have := mul_le_mul_of_nonneg_left hsb (le_of_lt hb_pos)
        rwa [mul_div_cancel₀ _ (ne_of_gt hb_pos)] at this
      have hsum : (((a + b : ℕ) : ℝ)) * (V (a + b) / ((a + b : ℕ) : ℝ)) = V (a + b) :=
        mul_div_cancel₀ _ (ne_of_gt hab_pos)
      push_cast at h1 h2 hsum
      linarith

/-- Asymptotic string tension `σ(V) := inf_{r ≥ 1} V(r) / r` of a static potential profile. -/
noncomputable def asymptoticStringTension (V : ℕ → ℝ) : ℝ :=
  ⨅ r : { r : ℕ // 1 ≤ r }, V r.1 / (r.1 : ℝ)

/-- **Existence of the Asymptotic String Tension & Non-Screening Linear Confinement Lower Bound**:
For every `V` satisfying `IsStaticPotentialProfile V`:
1. `0 ≤ asymptoticStringTension V`;
2. `lim_{r → ∞} V(r + 1) / (r + 1) = asymptoticStringTension V`;
3. `asymptoticStringTension V * r ≤ V r` for all `r : ℕ`. -/
theorem staticPotential_tendsto_stringTension_and_lowerBound
    {V : ℕ → ℝ} (hV : IsStaticPotentialProfile V) :
    0 ≤ asymptoticStringTension V ∧
    Tendsto (fun n : ℕ => V (n + 1) / ((n + 1 : ℕ) : ℝ)) atTop
      (nhds (asymptoticStringTension V)) ∧
    ∀ r : ℕ, asymptoticStringTension V * (r : ℝ) ≤ V r := by
  let f : { r : ℕ // 1 ≤ r } → ℝ := fun r => V r.1 / (r.1 : ℝ)
  have hf_nonneg : ∀ r : { r : ℕ // 1 ≤ r }, 0 ≤ f r := fun r =>
    div_nonneg (hV.nonneg r.1) (Nat.cast_nonneg r.1)
  have hbdd : BddBelow (Set.range f) := ⟨0, by rintro _ ⟨r, rfl⟩; exact hf_nonneg r⟩
  have hne : Nonempty { r : ℕ // 1 ≤ r } := ⟨⟨1, le_rfl⟩⟩
  have hσ_nonneg : 0 ≤ asymptoticStringTension V :=
    le_ciInf hf_nonneg
  have hlim_sub : Tendsto f atTop (nhds (asymptoticStringTension V)) :=
    tendsto_atTop_ciInf (staticPotential_slope_antitone hV) hbdd
  have hmap : Tendsto (fun n : ℕ => (⟨n + 1, by omega⟩ : { r : ℕ // 1 ≤ r })) atTop atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro b
    refine ⟨b.1, fun a ha => ?_⟩
    change b.1 ≤ a + 1
    omega
  refine ⟨hσ_nonneg, hlim_sub.comp hmap, fun r => ?_⟩
  by_cases hr : r = 0
  · subst hr; simp [hV.zero_at_zero]
  · have hr1 : 1 ≤ r := by omega
    have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
    have hle : asymptoticStringTension V ≤ V r / (r : ℝ) :=
      ciInf_le hbdd ⟨r, hr1⟩
    exact (le_div_iff₀ hr_pos).mp hle

/-- Exact recovery `asymptoticStringTension V = σ` on the linear-plus-perimeter family
`V(0) = 0`, `V(r) = σ r + c` (`σ, c ≥ 0`), witnessing both strictly confining (`σ > 0`) and
screened (`σ = 0`) concave static-potential profiles. -/
theorem asymptoticStringTension_linearPlusPerimeter_eq {σ c : ℝ} (hσ : 0 ≤ σ) (hc : 0 ≤ c) :
    asymptoticStringTension (fun r : ℕ => if r = 0 then 0 else σ * (r : ℝ) + c) = σ := by
  let V : ℕ → ℝ := fun r => if r = 0 then 0 else σ * (r : ℝ) + c
  have hlim1 := (staticPotential_tendsto_stringTension_and_lowerBound
    (isStaticPotentialProfile_linearPlusPerimeter hσ hc)).2.1
  have hfn : (fun n : ℕ => V (n + 1) / ((n + 1 : ℕ) : ℝ)) =
      fun n : ℕ => σ + c / ((n + 1 : ℕ) : ℝ) := by
    funext n
    have hne : n + 1 ≠ 0 := Nat.succ_ne_zero n
    have hpos : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hne
    dsimp only [V]
    simp only [hne, ↓reduceIte]
    field_simp [hpos]
  have hdiv0 : Tendsto (fun n : ℕ => c / ((n + 1 : ℕ) : ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  have hlim2 : Tendsto (fun n : ℕ => V (n + 1) / ((n + 1 : ℕ) : ℝ)) atTop (nhds σ) := by
    rw [hfn]
    simpa only [add_zero] using tendsto_const_nhds.add hdiv0
  exact tendsto_nhds_unique hlim1 hlim2

/-- Explicit strictly confining (`0 < asymptoticStringTension V`) witness for any `σ > 0`, `c ≥ 0`. -/
theorem asymptoticStringTension_linearPlusPerimeter_pos {σ c : ℝ} (hσ : 0 < σ) (hc : 0 ≤ c) :
    0 < asymptoticStringTension (fun r : ℕ => if r = 0 then 0 else σ * (r : ℝ) + c) := by
  rw [asymptoticStringTension_linearPlusPerimeter_eq (le_of_lt hσ) hc]
  exact hσ

end TruthMines.YangMills4DMassGap
