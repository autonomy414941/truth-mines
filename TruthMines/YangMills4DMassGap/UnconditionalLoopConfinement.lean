module

public import Mathlib.Topology.Sequences
public import TruthMines.YangMills4DMassGap.PlaquetteThermodynamics
public import TruthMines.YangMills4DMassGap.StaticPotentialConfinement

/-!
# Unconditional All-Coupling 4D `SU(N)` Wilson-Loop Positivity, Bachas Concavity, and Two-Sided Log-Per-Area Enclosures

Combines 4D Osterwalder–Seiler staple Cauchy–Schwarz and two-axis log-convexity with hypercubic
plaquette equidistribution and `PlaquetteThermodynamics` (`avgPlaquette_pos`,
`exists_beta_plaquetteDefect_le`) to eliminate every positivity hypothesis on 4D isotropic even
periodic tori `isoTorus (2 * M)` (`N ≥ 2`, `M ≥ 1`):
- All-`β` two-axis OS infrared survival lower bounds on general doubly-even 4D tori:
  `‖⟨W_{1×1}⟩‖^4 ≤ Re ⟨W_{2×2}⟩`, `(Re ⟨W_{2×2}⟩)^{r t} ≤ Re ⟨W_{(2r)×(2t)}⟩`, and
  `‖⟨W_{1×1}⟩‖^{4 r t} ≤ Re ⟨W_{(2r)×(2t)}⟩`;
- Exact 4D hypercubic plaquette equidistribution
  `(⟨W_{1×1}(x₀)⟩_{N, isoTorus K, β}).re = avgPlaquette N (isoTorus K) β`;
- **Unconditional all-coupling strict positivity** `0 < (avgPlaquette N (isoTorus (2 * M)) β)^{4 r t} ≤ Re ⟨W_{(2r)×(2t)}(x₀)⟩`
  for every `N ≥ 2`, `M ≥ 1`, `β > 0`, `r ≤ M`, `t ≤ M` (`rectWilsonLoop_even_pos_all_couplings`);
- **Unconditional all-coupling 4D `SU(N)` Bachas spatial concavity**
  `finiteStaticPotential_concave_unconditional` and unconditional two-axis Simon–Yaffe potential floor
  `finiteStaticPotential_ge_max_centerRate_unconditional` with **zero positivity assumptions**;
- **Unconditional all-coupling two-sided finite-loop log-per-area enclosure**
  `rectWilsonLoop_logPerArea_twoSided_bounds` and **self-contained volume- and loop-size-uniform
  weak-coupling UV log-per-area vanishing** `exists_beta_logPerArea_le`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.YangMills4DMassGap

open MeasureTheory Set Finset Matrix Filter
open scoped BigOperators Matrix Topology

/-! ## Section 1: Two-Axis OS Log-Convexity Induction and Plaquette-to-Loop Domination -/

/-- Zero temporal height `T = 0` collapses any rectangular Wilson loop to `1`. -/
theorem rectWilsonLoop_zero_time {N : ℕ} (hN : 1 ≤ N) {L : Fin 4 → ℕ}
    (x₀ : Site4D L) (R : ℕ) (U : GaugeConfig N L) :
    rectWilsonLoop x₀ R 0 U = 1 := by
  have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hhol : rectLoopHolonomy x₀ R 0 U = 1 := by
    unfold rectLoopHolonomy
    simp [lineHolonomy, shiftSiteN]
  unfold rectWilsonLoop
  rw [hhol]
  change ((1 : Matrix (Fin N) (Fin N) ℂ).trace) / (N : ℂ) = 1
  simp [Matrix.trace_one, hNc]

theorem wilsonExpectationC_rectWilsonLoop_zero_time {N : ℕ} (hN : 1 ≤ N)
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] (β : ℝ) (x₀ : Site4D L) (R : ℕ) :
    wilsonExpectationC N L β (rectWilsonLoop x₀ R 0) = 1 := by
  have hZ : (partitionFunction N L β : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt (partitionFunction_pos N L β))
  unfold wilsonExpectationC
  simp_rw [rectWilsonLoop_zero_time hN x₀ R, mul_one]
  rw [integral_complex_ofReal]
  exact div_self hZ

private theorem logConvex_seq_pow_le {a : ℕ → ℝ} {K : ℕ}
    (ha0 : a 0 = 1)
    (ha_nn : ∀ k, k ≤ K → 0 ≤ a k)
    (hconv : ∀ k, 1 ≤ k → k + 1 ≤ K → (a k) ^ 2 ≤ a (k - 1) * a (k + 1)) :
    ∀ k, k ≤ K → (a 1) ^ k ≤ a k := by
  intro k hk
  by_cases hK0 : K = 0
  · have hk0 : k = 0 := by omega
    subst hk0; simp [ha0]
  · have h1K : 1 ≤ K := by omega
    have ha1_nn : 0 ≤ a 1 := ha_nn 1 h1K
    rcases eq_or_lt_of_le ha1_nn with ha1_zero | ha1_pos
    · cases k with
      | zero => simp [ha0]
      | succ n =>
        rw [← ha1_zero, zero_pow (Nat.succ_ne_zero n)]
        exact ha_nn (n + 1) hk
    · have hstep : ∀ m, m < K → 0 < a m ∧ a 1 * a m ≤ a (m + 1) := by
        intro m
        induction m with
        | zero =>
          intro _
          rw [ha0, mul_one]
          exact ⟨zero_lt_one, le_refl _⟩
        | succ n ih =>
          intro hnK
          obtain ⟨han_pos, hmul_n⟩ := ih (by omega)
          have han1_pos : 0 < a (n + 1) := lt_of_lt_of_le (mul_pos ha1_pos han_pos) hmul_n
          refine ⟨han1_pos, ?_⟩
          have hc := hconv (n + 1) (by omega) (by omega)
          simp only [Nat.add_sub_cancel] at hc
          have h1 : a 1 * a n * a (n + 1) ≤ (a (n + 1)) ^ 2 := by
            have := mul_le_mul_of_nonneg_right hmul_n (le_of_lt han1_pos)
            nlinarith
          have h2 : a n * (a 1 * a (n + 1)) ≤ a n * a (n + 2) := by
            calc
              a n * (a 1 * a (n + 1)) = a 1 * a n * a (n + 1) := by ring
              _ ≤ (a (n + 1)) ^ 2 := h1
              _ ≤ a n * a (n + 2) := hc
          exact le_of_mul_le_mul_left h2 han_pos
      induction k with
      | zero => simp [ha0]
      | succ n ih =>
        have hstep_n := (hstep n (by omega)).2
        have hprev := ih (by omega)
        rw [pow_succ']
        exact le_trans (mul_le_mul_of_nonneg_left hprev (le_of_lt ha1_pos)) hstep_n

/-- OS staple Cauchy–Schwarz from width `1` to width `2`:
`‖⟨W_{1×T}⟩_{N, L, β}‖² ≤ (⟨W_{2×T}⟩_{N, L, β}).re` whenever `L 0 = 2 * M` (`M ≥ 1`). -/
theorem norm_sq_rectWilsonLoop_one_le_two {N : ℕ} (hN : 1 ≤ N)
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {M : ℕ} (heven : L 0 = 2 * M) (hM : 1 ≤ M)
    (β : ℝ) (x₀ : Site4D L) (T : ℕ) :
    ‖wilsonExpectationC N L β (rectWilsonLoop x₀ 1 T)‖ ^ 2 ≤
      (wilsonExpectationC N L β (rectWilsonLoop x₀ 2 T)).re := by
  let xBase : Site4D L := Function.update x₀ 0 0
  have hxBase : xBase 0 = 0 := by simp [xBase]
  have hsp : ∀ (k : ℕ) (μ : Fin 4), μ ≠ 0 → (shiftSiteBack0 xBase k) μ = x₀ μ := by
    intro k μ hμ
    simp [shiftSiteBack0, xBase, Function.update_of_ne hμ]
  have hcs := rectWilsonLoop_expectation_cauchy_schwarz hN heven β hxBase
    (r₁ := 0) (r₂ := 1) (Nat.zero_le M) hM T
  simp only [Nat.zero_add, Nat.mul_zero, Nat.mul_one] at hcs
  rw [wilsonExpectationC_rectWilsonLoop_shift0_eq β _ x₀ (hsp 0) 1 T,
    wilsonExpectationC_rectWilsonLoop_zero_width hN, Complex.one_re, one_mul,
    wilsonExpectationC_rectWilsonLoop_shift0_eq β _ x₀ (hsp 1) 2 T] at hcs
  exact hcs

/-- Elementary `1 × 1` plaquette domination of the `2 × 2` Wilson loop across both reflections:
`‖⟨W_{1×1}⟩_{N, L, β}‖^4 ≤ (⟨W_{2×2}⟩_{N, L, β}).re` on any doubly-even 4D periodic torus. -/
theorem rectWilsonLoop_two_two_ge_plaquette_pow_four {N : ℕ} (hN : 1 ≤ N)
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {M₀ M₁ : ℕ}
    (heven0 : L 0 = 2 * M₀) (heven1 : L 1 = 2 * M₁) (hM₀ : 1 ≤ M₀) (hM₁ : 1 ≤ M₁)
    (β : ℝ) (x₀ : Site4D L) :
    ‖wilsonExpectationC N L β (rectWilsonLoop x₀ 1 1)‖ ^ 4 ≤
      (wilsonExpectationC N L β (rectWilsonLoop x₀ 2 2)).re := by
  have h12 := norm_sq_rectWilsonLoop_one_le_two hN heven0 hM₀ β x₀ 1
  have heven_swap : swapDim01 L 0 = 2 * M₁ := by
    change L 1 = 2 * M₁; exact heven1
  have h22_swap := norm_sq_rectWilsonLoop_one_le_two hN heven_swap hM₁ β
    (swapSite01Equiv L x₀) 2
  have hswap_21 := wilsonExpectationC_rectWilsonLoop_swap01 (N := N) β x₀ 2 1
  have hswap_22 := wilsonExpectationC_rectWilsonLoop_swap01 (N := N) β x₀ 2 2
  have hnorm_21 : ‖wilsonExpectationC N (swapDim01 L) β
      (rectWilsonLoop (swapSite01Equiv L x₀) 1 2)‖ =
      ‖wilsonExpectationC N L β (rectWilsonLoop x₀ 2 1)‖ := by
    rw [hswap_21, norm_star]
  have hre_22 : (wilsonExpectationC N (swapDim01 L) β
      (rectWilsonLoop (swapSite01Equiv L x₀) 2 2)).re =
      (wilsonExpectationC N L β (rectWilsonLoop x₀ 2 2)).re := by
    rw [hswap_22, Complex.star_def, Complex.conj_re]
  rw [hnorm_21, hre_22] at h22_swap
  have h21_nn : 0 ≤ (wilsonExpectationC N L β (rectWilsonLoop x₀ 2 1)).re :=
    le_trans (sq_nonneg _) h12
  have hre_le_norm : (wilsonExpectationC N L β (rectWilsonLoop x₀ 2 1)).re ≤
      ‖wilsonExpectationC N L β (rectWilsonLoop x₀ 2 1)‖ :=
    Complex.re_le_norm _
  have hsq1 : (‖wilsonExpectationC N L β (rectWilsonLoop x₀ 1 1)‖ ^ 2) ^ 2 ≤
      ((wilsonExpectationC N L β (rectWilsonLoop x₀ 2 1)).re) ^ 2 :=
    pow_le_pow_left₀ (sq_nonneg _) h12 2
  have hsq2 : ((wilsonExpectationC N L β (rectWilsonLoop x₀ 2 1)).re) ^ 2 ≤
      ‖wilsonExpectationC N L β (rectWilsonLoop x₀ 2 1)‖ ^ 2 :=
    pow_le_pow_left₀ h21_nn hre_le_norm 2
  calc
    ‖wilsonExpectationC N L β (rectWilsonLoop x₀ 1 1)‖ ^ 4
        = (‖wilsonExpectationC N L β (rectWilsonLoop x₀ 1 1)‖ ^ 2) ^ 2 := by ring
    _ ≤ ((wilsonExpectationC N L β (rectWilsonLoop x₀ 2 1)).re) ^ 2 := hsq1
    _ ≤ ‖wilsonExpectationC N L β (rectWilsonLoop x₀ 2 1)‖ ^ 2 := hsq2
    _ ≤ (wilsonExpectationC N L β (rectWilsonLoop x₀ 2 2)).re := h22_swap

/-- **All-`β` Two-Axis OS Wilson-Loop Survival Lower Bound**:
On any doubly-even 4D periodic torus (`L 0 = 2 * M₀`, `L 1 = 2 * M₁`, `M₀, M₁ ≥ 1`), for all
`N ≥ 1`, `β ∈ ℝ`, `r ≤ M₀`, and `t ≤ M₁`,
`((⟨W_{2×2}⟩_{N, L, β}).re)^{r * t} ≤ (⟨W_{(2r)×(2t)}⟩_{N, L, β}).re`. -/
theorem rectWilsonLoop_even_ge_pow_two_by_two {N : ℕ} (hN : 1 ≤ N)
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {M₀ M₁ : ℕ}
    (heven0 : L 0 = 2 * M₀) (heven1 : L 1 = 2 * M₁) (hM₁ : 1 ≤ M₁)
    (β : ℝ) (x₀ : Site4D L) {r t : ℕ} (hr : r ≤ M₀) (ht : t ≤ M₁) :
    ((wilsonExpectationC N L β (rectWilsonLoop x₀ 2 2)).re) ^ (r * t) ≤
      (wilsonExpectationC N L β (rectWilsonLoop x₀ (2 * r) (2 * t))).re := by
  let xBase : Site4D L := Function.update x₀ 0 0
  have hxBase : xBase 0 = 0 := by simp [xBase]
  have hsp : ∀ (k : ℕ) (μ : Fin 4), μ ≠ 0 → (shiftSiteBack0 xBase k) μ = x₀ μ := by
    intro k μ hμ
    simp [shiftSiteBack0, xBase, Function.update_of_ne hμ]
  have hspatial : ((wilsonExpectationC N L β (rectWilsonLoop x₀ 2 (2 * t))).re) ^ r ≤
      (wilsonExpectationC N L β (rectWilsonLoop x₀ (2 * r) (2 * t))).re := by
    refine logConvex_seq_pow_le (a := fun k =>
      (wilsonExpectationC N L β (rectWilsonLoop x₀ (2 * k) (2 * t))).re) (K := M₀) ?_ ?_ ?_ r hr
    · simp [wilsonExpectationC_rectWilsonLoop_zero_width hN]
    · intro k hk
      have hnn := (rectWilsonLoop_even_expectation_nonneg hN heven0 β hxBase hk (2 * t)).2
      rwa [wilsonExpectationC_rectWilsonLoop_shift0_eq β _ x₀ (hsp k) (2 * k) (2 * t)] at hnn
    · intro k hk1 hkM
      exact rectWilsonLoop_expectation_logConvex hN heven0 β x₀ hk1 hkM (2 * t)
  have htemporal : ((wilsonExpectationC N L β (rectWilsonLoop x₀ 2 2)).re) ^ t ≤
      (wilsonExpectationC N L β (rectWilsonLoop x₀ 2 (2 * t))).re := by
    refine logConvex_seq_pow_le (a := fun k =>
      (wilsonExpectationC N L β (rectWilsonLoop x₀ 2 (2 * k))).re) (K := M₁) ?_ ?_ ?_ t ht
    · simp [wilsonExpectationC_rectWilsonLoop_zero_time hN]
    · intro k hk
      exact (rectWilsonLoop_even_temporal_expectation_nonneg hN heven1 β x₀ 2 hk).2
    · intro k hk1 hkM
      exact rectWilsonLoop_temporal_expectation_logConvex hN heven1 β x₀ 2 hk1 hkM
  have h22_nn : 0 ≤ (wilsonExpectationC N L β (rectWilsonLoop x₀ 2 2)).re :=
    (rectWilsonLoop_even_temporal_expectation_nonneg hN heven1 β x₀ 2 hM₁).2
  calc
    ((wilsonExpectationC N L β (rectWilsonLoop x₀ 2 2)).re) ^ (r * t)
        = (((wilsonExpectationC N L β (rectWilsonLoop x₀ 2 2)).re) ^ t) ^ r := by
          rw [← pow_mul, mul_comm]
    _ ≤ ((wilsonExpectationC N L β (rectWilsonLoop x₀ 2 (2 * t))).re) ^ r :=
          pow_le_pow_left₀ (pow_nonneg h22_nn t) htemporal r
    _ ≤ (wilsonExpectationC N L β (rectWilsonLoop x₀ (2 * r) (2 * t))).re := hspatial

/-- **All-`β` Plaquette-to-Wilson-Loop Domination on Doubly-Even 4D Tori**:
`‖⟨W_{1×1}⟩_{N, L, β}‖^{4 * r * t} ≤ (⟨W_{(2r)×(2t)}⟩_{N, L, β}).re` for all `r ≤ M₀`, `t ≤ M₁`. -/
theorem rectWilsonLoop_even_ge_plaquette_pow {N : ℕ} (hN : 1 ≤ N)
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {M₀ M₁ : ℕ}
    (heven0 : L 0 = 2 * M₀) (heven1 : L 1 = 2 * M₁) (hM₀ : 1 ≤ M₀) (hM₁ : 1 ≤ M₁)
    (β : ℝ) (x₀ : Site4D L) {r t : ℕ} (hr : r ≤ M₀) (ht : t ≤ M₁) :
    ‖wilsonExpectationC N L β (rectWilsonLoop x₀ 1 1)‖ ^ (4 * r * t) ≤
      (wilsonExpectationC N L β (rectWilsonLoop x₀ (2 * r) (2 * t))).re := by
  calc
    ‖wilsonExpectationC N L β (rectWilsonLoop x₀ 1 1)‖ ^ (4 * r * t)
        = (‖wilsonExpectationC N L β (rectWilsonLoop x₀ 1 1)‖ ^ 4) ^ (r * t) := by
          rw [← pow_mul, mul_assoc]
    _ ≤ ((wilsonExpectationC N L β (rectWilsonLoop x₀ 2 2)).re) ^ (r * t) :=
          pow_le_pow_left₀ (pow_nonneg (norm_nonneg _) 4)
            (rectWilsonLoop_two_two_ge_plaquette_pow_four hN heven0 heven1 hM₀ hM₁ β x₀) (r * t)
    _ ≤ (wilsonExpectationC N L β (rectWilsonLoop x₀ (2 * r) (2 * t))).re :=
          rectWilsonLoop_even_ge_pow_two_by_two hN heven0 heven1 hM₁ β x₀ hr ht

/-! ## Section 2: Isotropic 4D Hypercubic Tori and Exact Plaquette Equidistribution -/

/-- Isotropic 4D periodic hypercubic torus `(ℤ / K ℤ)^4` of linear extent `K` in every direction. -/
abbrev isoTorus (K : ℕ) : Fin 4 → ℕ := fun _ => K

private def isoShiftSite {K : ℕ} (v x : Site4D (isoTorus K)) : Site4D (isoTorus K) :=
  fun μ => x μ + v μ

private theorem isoShiftSite_add {K : ℕ} (u v x : Site4D (isoTorus K)) :
    isoShiftSite u (isoShiftSite v x) = isoShiftSite (fun μ => v μ + u μ) x := by
  ext μ; simp only [isoShiftSite]; ring

private theorem isoShiftSite_zero {K : ℕ} (x : Site4D (isoTorus K)) :
    isoShiftSite (fun _ => 0) x = x := by
  ext μ; simp [isoShiftSite]

private theorem isoShiftSite_shiftSite {K : ℕ} (v x : Site4D (isoTorus K)) (μ : Fin 4) :
    isoShiftSite v (shiftSite x μ) = shiftSite (isoShiftSite v x) μ := by
  ext ν
  by_cases h : ν = μ
  · subst h; simp only [isoShiftSite, shiftSite, Function.update_self]; ring
  · simp [isoShiftSite, shiftSite, Function.update_of_ne h]

private def isoShiftLinkEquiv (K : ℕ) (v : Site4D (isoTorus K)) :
    Link4D (isoTorus K) ≃ Link4D (isoTorus K) where
  toFun e := (isoShiftSite v e.1, e.2)
  invFun e := (isoShiftSite (fun μ => -v μ) e.1, e.2)
  left_inv e := by rcases e with ⟨x, μ⟩; simp [isoShiftSite_add, isoShiftSite_zero]
  right_inv e := by rcases e with ⟨x, μ⟩; simp [isoShiftSite_add, isoShiftSite_zero]

private noncomputable def isoShiftConfig {N K : ℕ} (v : Site4D (isoTorus K)) :
    GaugeConfig N (isoTorus K) ≃ᵐ GaugeConfig N (isoTorus K) :=
  MeasurableEquiv.piCongrLeft (fun _ : Link4D (isoTorus K) => SUN N) (isoShiftLinkEquiv K v).symm

private theorem isoShiftConfig_apply {N K : ℕ} (v : Site4D (isoTorus K))
    (U : GaugeConfig N (isoTorus K)) (x : Site4D (isoTorus K)) (μ : Fin 4) :
    isoShiftConfig v U (x, μ) = U (isoShiftSite v x, μ) := by
  simp only [isoShiftConfig, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply,
    Equiv.symm_symm, isoShiftLinkEquiv, Equiv.coe_fn_mk, eqRec_eq_cast, cast_eq]

private theorem wilsonExpectation_plaquette_isoShift {N K : ℕ} [NeZero K]
    (β : ℝ) (v x : Site4D (isoTorus K)) {μ ν : Fin 4} (hlt : μ < ν) :
    wilsonExpectation N (isoTorus K) β
        (fun U => ((plaquetteHolonomy U ⟨(isoShiftSite v x, μ, ν), hlt⟩).1.trace.re) / (N : ℝ)) =
      wilsonExpectation N (isoTorus K) β
        (fun U => ((plaquetteHolonomy U ⟨(x, μ, ν), hlt⟩).1.trace.re) / (N : ℝ)) := by
  have hmp : MeasurePreserving (isoShiftConfig (N := N) v)
      (configHaar N (isoTorus K)) (configHaar N (isoTorus K)) :=
    measurePreserving_piCongrLeft (fun _ : Link4D (isoTorus K) => sunHaar N)
      (isoShiftLinkEquiv K v).symm
  have hact : ∀ U : GaugeConfig N (isoTorus K),
      wilsonAction β (isoShiftConfig v U) = wilsonAction β U := by
    intro U
    unfold wilsonAction
    apply congrArg (β * ·)
    let ePlaq : Plaquette4D (isoTorus K) ≃ Plaquette4D (isoTorus K) :=
      { toFun := fun p => ⟨(isoShiftSite v p.1.1, p.1.2.1, p.1.2.2), p.2⟩
        invFun := fun p => ⟨(isoShiftSite (fun τ => -v τ) p.1.1, p.1.2.1, p.1.2.2), p.2⟩
        left_inv := fun p => by ext1; simp [isoShiftSite_add, isoShiftSite_zero]
        right_inv := fun p => by ext1; simp [isoShiftSite_add, isoShiftSite_zero] }
    have hp : ∀ p : Plaquette4D (isoTorus K),
        plaquetteHolonomy (isoShiftConfig v U) p = plaquetteHolonomy U (ePlaq p) := by
      intro p; unfold plaquetteHolonomy; simp only [isoShiftConfig_apply, isoShiftSite_shiftSite]; rfl
    simp_rw [hp]
    exact Fintype.sum_equiv ePlaq _ _ (fun _ => rfl)
  unfold wilsonExpectation
  conv_rhs =>
    rw [← hmp.integral_comp'
      (fun U => (((plaquetteHolonomy U ⟨(x, μ, ν), hlt⟩).1.trace.re) / (N : ℝ)) *
        boltzmannWeight β U)]
  have hpt : ∀ U : GaugeConfig N (isoTorus K),
      (((plaquetteHolonomy U ⟨(isoShiftSite v x, μ, ν), hlt⟩).1.trace.re) / (N : ℝ)) *
          boltzmannWeight β U =
        (((plaquetteHolonomy (isoShiftConfig v U) ⟨(x, μ, ν), hlt⟩).1.trace.re) / (N : ℝ)) *
          boltzmannWeight β (isoShiftConfig v U) := by
    intro U
    have hhol : plaquetteHolonomy (isoShiftConfig v U) ⟨(x, μ, ν), hlt⟩ =
        plaquetteHolonomy U ⟨(isoShiftSite v x, μ, ν), hlt⟩ := by
      unfold plaquetteHolonomy; simp only [isoShiftConfig_apply, isoShiftSite_shiftSite]
    have hbw : boltzmannWeight β (isoShiftConfig v U) = boltzmannWeight β U := by
      unfold boltzmannWeight; rw [hact]
    rw [hhol, hbw]
  simp_rw [hpt]

private def isoSwapSite {K : ℕ} (α γ : Fin 4) (x : Site4D (isoTorus K)) : Site4D (isoTorus K) :=
  fun τ => x (Equiv.swap α γ τ)

private theorem fin4_swap_involutive (α γ τ : Fin 4) :
    Equiv.swap α γ (Equiv.swap α γ τ) = τ := by
  fin_cases α <;> fin_cases γ <;> fin_cases τ <;> decide

private theorem isoSwapSite_involutive {K : ℕ} (α γ : Fin 4) (x : Site4D (isoTorus K)) :
    isoSwapSite α γ (isoSwapSite α γ x) = x := by
  ext τ
  dsimp only [isoSwapSite]
  rw [fin4_swap_involutive]

private theorem isoSwapSite_shiftSite {K : ℕ} (α γ : Fin 4)
    (x : Site4D (isoTorus K)) (μ : Fin 4) :
    isoSwapSite α γ (shiftSite x μ) = shiftSite (isoSwapSite α γ x) (Equiv.swap α γ μ) := by
  ext τ
  unfold isoSwapSite shiftSite
  by_cases h : Equiv.swap α γ τ = μ
  · have hτ : τ = Equiv.swap α γ μ := by
      rw [← h, fin4_swap_involutive]
    rw [h, hτ, Function.update_self, Function.update_self]
    dsimp only
    rw [fin4_swap_involutive]
  · have hτ : τ ≠ Equiv.swap α γ μ := by
      intro hc; apply h; rw [hc, fin4_swap_involutive]
    rw [Function.update_of_ne h, Function.update_of_ne hτ]

private def isoSwapLinkEquiv (K : ℕ) (α γ : Fin 4) :
    Link4D (isoTorus K) ≃ Link4D (isoTorus K) where
  toFun e := (isoSwapSite α γ e.1, Equiv.swap α γ e.2)
  invFun e := (isoSwapSite α γ e.1, Equiv.swap α γ e.2)
  left_inv e := by rcases e with ⟨x, μ⟩; simp [isoSwapSite_involutive]
  right_inv e := by rcases e with ⟨x, μ⟩; simp [isoSwapSite_involutive]

private noncomputable def isoSwapConfig {N K : ℕ} (α γ : Fin 4) :
    GaugeConfig N (isoTorus K) ≃ᵐ GaugeConfig N (isoTorus K) :=
  MeasurableEquiv.piCongrLeft (fun _ : Link4D (isoTorus K) => SUN N) (isoSwapLinkEquiv K α γ).symm

private theorem isoSwapConfig_apply {N K : ℕ} (α γ : Fin 4)
    (U : GaugeConfig N (isoTorus K)) (x : Site4D (isoTorus K)) (μ : Fin 4) :
    isoSwapConfig α γ U (x, μ) = U (isoSwapSite α γ x, Equiv.swap α γ μ) := by
  simp only [isoSwapConfig, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply,
    Equiv.symm_symm, isoSwapLinkEquiv, Equiv.coe_fn_mk, eqRec_eq_cast, cast_eq]

private def isoSwapPlaquette {K : ℕ} (α γ : Fin 4)
    (p : Plaquette4D (isoTorus K)) : Plaquette4D (isoTorus K) :=
  if h : Equiv.swap α γ p.1.2.1 < Equiv.swap α γ p.1.2.2 then
    ⟨(isoSwapSite α γ p.1.1, Equiv.swap α γ p.1.2.1, Equiv.swap α γ p.1.2.2), h⟩
  else
    ⟨(isoSwapSite α γ p.1.1, Equiv.swap α γ p.1.2.2, Equiv.swap α γ p.1.2.1),
      lt_of_le_of_ne (not_lt.mp h) ((Equiv.swap α γ).injective.ne (ne_of_lt p.2)).symm⟩

private theorem isoSwapPlaquette_involutive {K : ℕ} (α γ : Fin 4)
    (p : Plaquette4D (isoTorus K)) :
    isoSwapPlaquette α γ (isoSwapPlaquette α γ p) = p := by
  rcases p with ⟨⟨x, μ, ν⟩, hlt⟩
  unfold isoSwapPlaquette
  dsimp only at hlt ⊢
  split_ifs with h1 h2 h3
  · ext1; simp [isoSwapSite_involutive]
  · exfalso; simp only [Equiv.swap_apply_self] at h2; exact h2 hlt
  · exfalso; simp only [Equiv.swap_apply_self] at h3; exact asymm hlt h3
  · ext1; simp [isoSwapSite_involutive]

private theorem plaquetteHolonomy_isoSwapConfig_re_trace {N K : ℕ}
    (α γ : Fin 4) (U : GaugeConfig N (isoTorus K)) (p : Plaquette4D (isoTorus K)) :
    (plaquetteHolonomy (isoSwapConfig α γ U) p).1.trace.re =
      (plaquetteHolonomy U (isoSwapPlaquette α γ p)).1.trace.re := by
  rcases p with ⟨⟨x, μ, ν⟩, hlt⟩
  unfold isoSwapPlaquette
  dsimp only
  split_ifs with h
  · have hhol : plaquetteHolonomy (isoSwapConfig α γ U) ⟨(x, μ, ν), hlt⟩ =
        plaquetteHolonomy U
          ⟨(isoSwapSite α γ x, Equiv.swap α γ μ, Equiv.swap α γ ν), h⟩ := by
      unfold plaquetteHolonomy
      simp only [isoSwapConfig_apply, isoSwapSite_shiftSite]
    rw [hhol]
  · have hlt' : Equiv.swap α γ ν < Equiv.swap α γ μ :=
      lt_of_le_of_ne (not_lt.mp h) ((Equiv.swap α γ).injective.ne (ne_of_lt hlt)).symm
    have hhol : plaquetteHolonomy (isoSwapConfig α γ U) ⟨(x, μ, ν), hlt⟩ =
        (plaquetteHolonomy U
          ⟨(isoSwapSite α γ x, Equiv.swap α γ ν, Equiv.swap α γ μ), hlt'⟩)⁻¹ := by
      unfold plaquetteHolonomy
      simp only [isoSwapConfig_apply, isoSwapSite_shiftSite]
      group
    rw [hhol, coe_inv_sun, Matrix.trace_conjTranspose, Complex.star_def, Complex.conj_re]

private theorem wilsonExpectation_plaquette_isoSwap {N K : ℕ} [NeZero K]
    (β : ℝ) (α γ : Fin 4) (p : Plaquette4D (isoTorus K)) :
    wilsonExpectation N (isoTorus K) β
        (fun U => ((plaquetteHolonomy U (isoSwapPlaquette α γ p)).1.trace.re) / (N : ℝ)) =
      wilsonExpectation N (isoTorus K) β
        (fun U => ((plaquetteHolonomy U p).1.trace.re) / (N : ℝ)) := by
  have hmp : MeasurePreserving (isoSwapConfig (N := N) α γ)
      (configHaar N (isoTorus K)) (configHaar N (isoTorus K)) :=
    measurePreserving_piCongrLeft (fun _ : Link4D (isoTorus K) => sunHaar N)
      (isoSwapLinkEquiv K α γ).symm
  let ePlaq : Plaquette4D (isoTorus K) ≃ Plaquette4D (isoTorus K) :=
    { toFun := isoSwapPlaquette α γ
      invFun := isoSwapPlaquette α γ
      left_inv := isoSwapPlaquette_involutive α γ
      right_inv := isoSwapPlaquette_involutive α γ }
  have hact : ∀ U : GaugeConfig N (isoTorus K),
      wilsonAction β (isoSwapConfig α γ U) = wilsonAction β U := by
    intro U
    unfold wilsonAction
    apply congrArg (β * ·)
    simp_rw [plaquetteHolonomy_isoSwapConfig_re_trace]
    exact Fintype.sum_equiv ePlaq _ _ (fun _ => rfl)
  unfold wilsonExpectation
  conv_rhs =>
    rw [← hmp.integral_comp'
      (fun U => (((plaquetteHolonomy U p).1.trace.re) / (N : ℝ)) * boltzmannWeight β U)]
  have hpt : ∀ U : GaugeConfig N (isoTorus K),
      (((plaquetteHolonomy U (isoSwapPlaquette α γ p)).1.trace.re) / (N : ℝ)) *
          boltzmannWeight β U =
        (((plaquetteHolonomy (isoSwapConfig α γ U) p).1.trace.re) / (N : ℝ)) *
          boltzmannWeight β (isoSwapConfig α γ U) := by
    intro U
    rw [plaquetteHolonomy_isoSwapConfig_re_trace]
    unfold boltzmannWeight
    rw [hact]
  simp_rw [hpt]

/-- Exact 4D hypercubic equidistribution: on `isoTorus K`, the real expectation of the `1 × 1`
Wilson loop at any base site `x₀` equals the global 4D average plaquette `avgPlaquette`. -/
theorem wilsonExpectationC_rectWilsonLoop_one_one_re_eq_avgPlaquette {N K : ℕ} [NeZero K]
    (β : ℝ) (x₀ : Site4D (isoTorus K)) :
    (wilsonExpectationC N (isoTorus K) β (rectWilsonLoop x₀ 1 1)).re =
      avgPlaquette N (isoTorus K) β := by
  have h01 : (0 : Fin 4) < 1 := by decide
  have hrect_eq : (wilsonExpectationC N (isoTorus K) β (rectWilsonLoop x₀ 1 1)).re =
      wilsonExpectation N (isoTorus K) β
        (fun U => ((plaquetteHolonomy U ⟨(x₀, 0, 1), h01⟩).1.trace.re) / (N : ℝ)) := by
    unfold wilsonExpectationC wilsonExpectation
    have hZ_pos : 0 < partitionFunction N (isoTorus K) β :=
      partitionFunction_pos N (isoTorus K) β
    rw [Complex.div_ofReal_re]
    congr 1
    have hcont : Continuous (fun U : GaugeConfig N (isoTorus K) =>
        (boltzmannWeight β U : ℂ) * rectWilsonLoop x₀ 1 1 U) :=
      (Complex.continuous_ofReal.comp (continuous_boltzmannWeight β)).mul
        (continuous_rectWilsonLoop x₀ 1 1)
    have hre_comm : (∫ U : GaugeConfig N (isoTorus K),
        (boltzmannWeight β U : ℂ) * rectWilsonLoop x₀ 1 1 U
          ∂(configHaar N (isoTorus K))).re =
        ∫ U : GaugeConfig N (isoTorus K),
          ((boltzmannWeight β U : ℂ) * rectWilsonLoop x₀ 1 1 U).re
          ∂(configHaar N (isoTorus K)) :=
      (Complex.reCLM.integral_comp_comm
        (hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).symm
    rw [hre_comm]
    refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
    dsimp only
    rw [Complex.re_ofReal_mul]
    have hhol : rectLoopHolonomy x₀ 1 1 U = plaquetteHolonomy U ⟨(x₀, 0, 1), h01⟩ := by
      unfold rectLoopHolonomy plaquetteHolonomy
      dsimp only [lineHolonomy, shiftSiteN]
      simp
    unfold rectWilsonLoop
    rw [hhol, show (N : ℂ) = ((N : ℝ) : ℂ) by push_cast; rfl, Complex.div_ofReal_re]
    ring
  rw [hrect_eq]
  have hp_eq : ∀ p : Plaquette4D (isoTorus K),
      wilsonExpectation N (isoTorus K) β
          (fun U => ((plaquetteHolonomy U p).1.trace.re) / (N : ℝ)) =
        wilsonExpectation N (isoTorus K) β
          (fun U => ((plaquetteHolonomy U ⟨(x₀, 0, 1), h01⟩).1.trace.re) / (N : ℝ)) := by
    intro ⟨⟨x, μ, ν⟩, hlt⟩
    have hν0 : ν ≠ 0 := ne_of_gt (lt_of_le_of_lt (Fin.zero_le μ) hlt)
    have hνμ : ν ≠ μ := (ne_of_lt hlt).symm
    have h1 := wilsonExpectation_plaquette_isoSwap (N := N) β 0 μ ⟨(x, μ, ν), hlt⟩
    have h2 := wilsonExpectation_plaquette_isoSwap (N := N) β 1 ν
      (isoSwapPlaquette 0 μ ⟨(x, μ, ν), hlt⟩)
    have hp2 : isoSwapPlaquette 1 ν (isoSwapPlaquette 0 μ ⟨(x, μ, ν), hlt⟩) =
        ⟨(isoSwapSite 1 ν (isoSwapSite 0 μ x), 0, 1), h01⟩ := by
      have hs1_μ : Equiv.swap (0 : Fin 4) μ μ = 0 := Equiv.swap_apply_right 0 μ
      have hs1_ν : Equiv.swap (0 : Fin 4) μ ν = ν :=
        Equiv.swap_apply_of_ne_of_ne hν0 hνμ
      have hlt1 : Equiv.swap (0 : Fin 4) μ μ < Equiv.swap (0 : Fin 4) μ ν := by
        rw [hs1_μ, hs1_ν]; exact Fin.pos_iff_ne_zero.mpr hν0
      have hp1 : isoSwapPlaquette 0 μ ⟨(x, μ, ν), hlt⟩ =
          ⟨(isoSwapSite 0 μ x, 0, ν), by rw [← hs1_μ, ← hs1_ν]; exact hlt1⟩ := by
        unfold isoSwapPlaquette
        dsimp only
        simp only [hlt1, ↓reduceDIte]
        ext1; simp [hs1_μ, hs1_ν]
      rw [hp1]
      have hs2_0 : Equiv.swap (1 : Fin 4) ν 0 = 0 :=
        Equiv.swap_apply_of_ne_of_ne (by decide) hν0.symm
      have hs2_ν : Equiv.swap (1 : Fin 4) ν ν = 1 := Equiv.swap_apply_right 1 ν
      have hlt2 : Equiv.swap (1 : Fin 4) ν 0 < Equiv.swap (1 : Fin 4) ν ν := by
        rw [hs2_0, hs2_ν]; exact h01
      unfold isoSwapPlaquette
      dsimp only
      simp only [hlt2, ↓reduceDIte]
      ext1; simp [hs2_0, hs2_ν]
    rw [hp2] at h2
    let y := isoSwapSite 1 ν (isoSwapSite 0 μ x)
    have hsh := wilsonExpectation_plaquette_isoShift (N := N) β (fun τ => x₀ τ - y τ) y h01
    have hy_eq : isoShiftSite (fun τ => x₀ τ - y τ) y = x₀ := by
      ext τ; simp [isoShiftSite]
    rw [hy_eq] at hsh
    exact h1.symm.trans (h2.symm.trans hsh.symm)
  unfold avgPlaquette
  have hlin : wilsonExpectation N (isoTorus K) β
      (fun U => (∑ p : Plaquette4D (isoTorus K),
        ((plaquetteHolonomy U p).1.trace.re) / (N : ℝ)) /
        (Fintype.card (Plaquette4D (isoTorus K)) : ℝ)) =
      (∑ p : Plaquette4D (isoTorus K),
        wilsonExpectation N (isoTorus K) β
          (fun U => ((plaquetteHolonomy U p).1.trace.re) / (N : ℝ))) /
        (Fintype.card (Plaquette4D (isoTorus K)) : ℝ) := by
    unfold wilsonExpectation
    have hP_ne : (Fintype.card (Plaquette4D (isoTorus K)) : ℝ) ≠ 0 :=
      ne_of_gt (Nat.cast_pos.mpr (card_plaquette4D_pos (isoTorus K)))
    have hZ_ne : partitionFunction N (isoTorus K) β ≠ 0 :=
      ne_of_gt (partitionFunction_pos N (isoTorus K) β)
    have hfn : (fun U : GaugeConfig N (isoTorus K) =>
        (∑ p : Plaquette4D (isoTorus K), ((plaquetteHolonomy U p).1.trace.re) / (N : ℝ)) /
          (Fintype.card (Plaquette4D (isoTorus K)) : ℝ) * boltzmannWeight β U) =
        fun U => (1 / (Fintype.card (Plaquette4D (isoTorus K)) : ℝ)) *
          ∑ p : Plaquette4D (isoTorus K),
            (((plaquetteHolonomy U p).1.trace.re) / (N : ℝ) * boltzmannWeight β U) := by
      funext U
      rw [← Finset.sum_mul]
      ring
    rw [hfn, integral_const_mul, integral_finsetSum _ fun p _ => by
      exact (((Complex.continuous_re.comp
        ((continuous_plaquetteHolonomy p).subtype_val.matrix_trace)).div_const _).mul
        (continuous_boltzmannWeight β)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)]
    rw [← Finset.sum_div]
    field_simp [hP_ne, hZ_ne]
  rw [hlin]
  simp_rw [hp_eq]
  have hP_ne : (Fintype.card (Plaquette4D (isoTorus K)) : ℝ) ≠ 0 :=
    ne_of_gt (Nat.cast_pos.mpr (card_plaquette4D_pos (isoTorus K)))
  simp [Finset.sum_const, mul_div_cancel_left₀ _ hP_ne]

/-! ## Section 3: Unconditional Positivity, Bachas Concavity, and Two-Sided Log-Per-Area Bounds -/

/-- **Unconditional All-Coupling Strict Positivity of Even-by-Even 4D `SU(N)` Wilson Loops**:
For every `N ≥ 2`, `M ≥ 1`, `β > 0`, `x₀ : Site4D (isoTorus (2 * M))`, `r ≤ M`, and `t ≤ M`,
`0 < (avgPlaquette N (isoTorus (2 * M)) β)^{4 * r * t} ≤ (⟨W_{(2r)×(2t)}(x₀)⟩).re`. -/
theorem rectWilsonLoop_even_pos_all_couplings {N : ℕ} (hN : 2 ≤ N)
    {M : ℕ} (hM : 1 ≤ M) {β : ℝ} (hβ : 0 < β)
    (x₀ : Site4D (isoTorus (2 * M))) {r t : ℕ} (hr : r ≤ M) (ht : t ≤ M) :
    haveI : NeZero (2 * M) := ⟨by omega⟩
    0 < (avgPlaquette N (isoTorus (2 * M)) β) ^ (4 * r * t) ∧
      (avgPlaquette N (isoTorus (2 * M)) β) ^ (4 * r * t) ≤
        (wilsonExpectationC N (isoTorus (2 * M)) β (rectWilsonLoop x₀ (2 * r) (2 * t))).re := by
  have : NeZero (2 * M) := ⟨by omega⟩
  have hL : ∀ μ : Fin 4, 2 ≤ isoTorus (2 * M) μ := fun _ => by change 2 ≤ 2 * M; omega
  have hup_pos : 0 < avgPlaquette N (isoTorus (2 * M)) β := avgPlaquette_pos hN hL hβ
  refine ⟨pow_pos hup_pos _, ?_⟩
  have hdom := rectWilsonLoop_even_ge_plaquette_pow (N := N) (L := isoTorus (2 * M))
    (by omega) rfl rfl hM hM β x₀ hr ht
  have heq := wilsonExpectationC_rectWilsonLoop_one_one_re_eq_avgPlaquette (N := N)
    (K := 2 * M) β x₀
  have hle_norm : avgPlaquette N (isoTorus (2 * M)) β ≤
      ‖wilsonExpectationC N (isoTorus (2 * M)) β (rectWilsonLoop x₀ 1 1)‖ := by
    rw [← heq]
    exact Complex.re_le_norm _
  exact le_trans (pow_le_pow_left₀ (le_of_lt hup_pos) hle_norm _) hdom

/-- **Unconditional All-Coupling 4D `SU(N)` Bachas Spatial Concavity** (zero positivity hypotheses):
For every `N ≥ 2`, `M ≥ 2`, `β > 0`, `x₀ : Site4D (isoTorus (2 * M))`, `1 ≤ r`, `r + 1 ≤ M`,
and `1 ≤ t ≤ M`,
`V(2(r - 1)) + V(2(r + 1)) ≤ 2 V(2r)` for `V(R) = finiteStaticPotential N (isoTorus (2 * M)) β x₀ R (2 * t)`. -/
theorem finiteStaticPotential_concave_unconditional {N : ℕ} (hN : 2 ≤ N)
    {M : ℕ} {β : ℝ} (hβ : 0 < β)
    (x₀ : Site4D (isoTorus (2 * M))) {r t : ℕ}
    (hr1 : 1 ≤ r) (hrM : r + 1 ≤ M) (ht1 : 1 ≤ t) (htM : t ≤ M) :
    haveI : NeZero (2 * M) := ⟨by omega⟩
    finiteStaticPotential N (isoTorus (2 * M)) β x₀ (2 * (r - 1)) (2 * t) +
        finiteStaticPotential N (isoTorus (2 * M)) β x₀ (2 * (r + 1)) (2 * t) ≤
      2 * finiteStaticPotential N (isoTorus (2 * M)) β x₀ (2 * r) (2 * t) := by
  have : NeZero (2 * M) := ⟨by omega⟩
  have hpos := rectWilsonLoop_even_pos_all_couplings hN (by omega : 1 ≤ M) hβ x₀
    (by omega : r ≤ M) htM
  exact (finiteStaticPotential_concave_even (N := N) (L := isoTorus (2 * M))
    (by omega) rfl β x₀ hr1 hrM (by omega : 1 ≤ 2 * t)
    (lt_of_lt_of_le hpos.1 hpos.2)).2.2

/-- **Unconditional Two-Axis Simon–Yaffe Perimeter-Type Static-Potential Lower Bound**
(zero positivity hypotheses): for every `N ≥ 2`, `β > 0`, `1 ≤ r < M`, `1 ≤ t < M`,
`max 1 ((2r) / (2t)) * (-ln(1 - e^{-12β})) ≤ finiteStaticPotential N (isoTorus (2 * M)) β x₀ (2r) (2t)`. -/
theorem finiteStaticPotential_ge_max_centerRate_unconditional {N : ℕ} (hN : 2 ≤ N)
    {M : ℕ} {β : ℝ} (hβ : 0 < β)
    (x₀ : Site4D (isoTorus (2 * M))) {r t : ℕ}
    (hr1 : 1 ≤ r) (hrM : r < M) (ht1 : 1 ≤ t) (htM : t < M) :
    haveI : NeZero (2 * M) := ⟨by omega⟩
    max 1 (((2 * r : ℕ) : ℝ) / ((2 * t : ℕ) : ℝ)) *
        (-Real.log (1 - Real.exp (-12 * β))) ≤
      finiteStaticPotential N (isoTorus (2 * M)) β x₀ (2 * r) (2 * t) := by
  have : NeZero (2 * M) := ⟨by omega⟩
  have hpos := rectWilsonLoop_even_pos_all_couplings hN (by omega : 1 ≤ M) hβ x₀
    (le_of_lt hrM) (le_of_lt htM)
  exact (finiteStaticPotential_ge_max_centerRate hN (L := isoTorus (2 * M)) x₀
    (by omega : 1 ≤ 2 * r) (show 2 * r < 2 * M by omega)
    (by omega : 1 ≤ 2 * t) (show 2 * t < 2 * M by omega)
    hβ (lt_of_lt_of_le hpos.1 hpos.2)).2

/-- **Unconditional All-Coupling Two-Sided 4D `SU(N)` Finite-Loop Log-Per-Area Enclosure**:
For every `N ≥ 2`, `M ≥ 2`, `β > 0`, `x₀ : Site4D (isoTorus (2 * M))`, `1 ≤ r < M`, and `1 ≤ t < M`,
`0 < -ln(1 - e^{-12β}) / min(2r, 2t) ≤ -ln(Re ⟨W_{(2r)×(2t)}(x₀)⟩) / ((2r)(2t)) ≤ -ln u_p(β)`. -/
theorem rectWilsonLoop_logPerArea_twoSided_bounds {N : ℕ} (hN : 2 ≤ N)
    {M : ℕ} {β : ℝ} (hβ : 0 < β)
    (x₀ : Site4D (isoTorus (2 * M))) {r t : ℕ}
    (hr1 : 1 ≤ r) (hrM : r < M) (ht1 : 1 ≤ t) (htM : t < M) :
    haveI : NeZero (2 * M) := ⟨by omega⟩
    0 < (-Real.log (1 - Real.exp (-12 * β))) / min (2 * r : ℝ) (2 * t : ℝ) ∧
      (-Real.log (1 - Real.exp (-12 * β))) / min (2 * r : ℝ) (2 * t : ℝ) ≤
        (-Real.log ((wilsonExpectationC N (isoTorus (2 * M)) β
          (rectWilsonLoop x₀ (2 * r) (2 * t))).re)) / ((2 * r : ℝ) * (2 * t : ℝ)) ∧
      (-Real.log ((wilsonExpectationC N (isoTorus (2 * M)) β
          (rectWilsonLoop x₀ (2 * r) (2 * t))).re)) / ((2 * r : ℝ) * (2 * t : ℝ)) ≤
        -Real.log (avgPlaquette N (isoTorus (2 * M)) β) := by
  have : NeZero (2 * M) := ⟨by omega⟩
  have h1M : 1 ≤ M := by omega
  have hpos := rectWilsonLoop_even_pos_all_couplings hN h1M hβ x₀
    (le_of_lt hrM) (le_of_lt htM)
  have hW_pos : 0 < (wilsonExpectationC N (isoTorus (2 * M)) β
      (rectWilsonLoop x₀ (2 * r) (2 * t))).re := lt_of_lt_of_le hpos.1 hpos.2
  have hL : ∀ μ : Fin 4, 2 ≤ isoTorus (2 * M) μ := fun _ => by change 2 ≤ 2 * M; omega
  have hup_pos : 0 < avgPlaquette N (isoTorus (2 * M)) β := avgPlaquette_pos hN hL hβ
  have he_lt1 : Real.exp (-12 * β) < 1 :=
    Real.exp_lt_one_iff.mpr (by linarith)
  have h1e_pos : 0 < 1 - Real.exp (-12 * β) := by linarith
  have h1e_lt1 : 1 - Real.exp (-12 * β) < 1 := by linarith [Real.exp_pos (-12 * β)]
  have hrate_pos : 0 < -Real.log (1 - Real.exp (-12 * β)) :=
    neg_pos.mpr (Real.log_neg h1e_pos h1e_lt1)
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr1
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht1
  have hmin_pos : (0 : ℝ) < min (2 * r : ℝ) (2 * t : ℝ) := lt_min (by positivity) (by positivity)
  have harea_pos : (0 : ℝ) < (2 * r : ℝ) * (2 * t : ℝ) := by positivity
  refine ⟨div_pos hrate_pos hmin_pos, ?_, ?_⟩
  · have hdecay := norm_wilsonExpectationC_rectWilsonLoop_le_min hN (L := isoTorus (2 * M))
      (le_of_lt hβ) x₀ (R := 2 * r) (T := 2 * t)
      (by omega) (show 2 * r < 2 * M by omega)
      (by omega) (show 2 * t < 2 * M by omega)
    have hre_le : (wilsonExpectationC N (isoTorus (2 * M)) β
        (rectWilsonLoop x₀ (2 * r) (2 * t))).re ≤
        min ((1 - Real.exp (-12 * β)) ^ (2 * r)) ((1 - Real.exp (-12 * β)) ^ (2 * t)) :=
      le_trans (Complex.re_le_norm _) hdecay
    by_cases hrt : (2 * r : ℝ) ≤ (2 * t : ℝ)
    · rw [min_eq_left hrt]
      have hW_le : (wilsonExpectationC N (isoTorus (2 * M)) β
          (rectWilsonLoop x₀ (2 * r) (2 * t))).re ≤ (1 - Real.exp (-12 * β)) ^ (2 * t) :=
        le_trans hre_le (min_le_right _ _)
      have hlog := Real.log_le_log hW_pos hW_le
      rw [Real.log_pow, Nat.cast_mul, Nat.cast_ofNat] at hlog
      rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < 2 * r) harea_pos]
      nlinarith
    · have htr : (2 * t : ℝ) ≤ (2 * r : ℝ) := le_of_not_ge hrt
      rw [min_eq_right htr]
      have hW_le : (wilsonExpectationC N (isoTorus (2 * M)) β
          (rectWilsonLoop x₀ (2 * r) (2 * t))).re ≤ (1 - Real.exp (-12 * β)) ^ (2 * r) :=
        le_trans hre_le (min_le_left _ _)
      have hlog := Real.log_le_log hW_pos hW_le
      rw [Real.log_pow, Nat.cast_mul, Nat.cast_ofNat] at hlog
      rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < 2 * t) harea_pos]
      nlinarith
  · have hlog := Real.log_le_log hpos.1 hpos.2
    rw [Real.log_pow] at hlog
    have h4 : ((4 * r * t : ℕ) : ℝ) = (2 * r : ℝ) * (2 * t : ℝ) := by push_cast; ring
    rw [h4] at hlog
    rw [div_le_iff₀ harea_pos]
    linarith

/-- **Self-Contained Volume- and Loop-Size-Uniform Weak-Coupling UV Vanishing of the 4D `SU(N)`
Finite-Loop Log-Per-Area Ratio**:
For every `N ≥ 2` and `ε > 0`, there exists `β₀ > 0` (independent of `M`, `r`, `t`, `x₀`) such that
for all `M ≥ 1`, `1 ≤ r ≤ M`, `1 ≤ t ≤ M`, `x₀ : Site4D (isoTorus (2 * M))`, and `β ≥ β₀`,
`0 ≤ -ln(Re ⟨W_{(2r)×(2t)}(x₀)⟩) / ((2r)(2t)) ≤ ε`. -/
theorem exists_beta_logPerArea_le {N : ℕ} (hN : 2 ≤ N) {ε : ℝ} (hε : 0 < ε) :
    ∃ β₀ : ℝ, 0 < β₀ ∧
      ∀ {M : ℕ} (hM : 1 ≤ M) {r t : ℕ}, 1 ≤ r → r ≤ M → 1 ≤ t → t ≤ M →
        ∀ (x₀ : Site4D (isoTorus (2 * M))) {β : ℝ}, β₀ ≤ β →
          haveI : NeZero (2 * M) := ⟨by omega⟩
          0 ≤ (-Real.log ((wilsonExpectationC N (isoTorus (2 * M)) β
              (rectWilsonLoop x₀ (2 * r) (2 * t))).re)) / ((2 * r : ℝ) * (2 * t : ℝ)) ∧
            (-Real.log ((wilsonExpectationC N (isoTorus (2 * M)) β
              (rectWilsonLoop x₀ (2 * r) (2 * t))).re)) / ((2 * r : ℝ) * (2 * t : ℝ)) ≤ ε := by
  set η : ℝ := 1 - Real.exp (-ε)
  have hη_pos : 0 < η := by
    dsimp only [η]
    linarith [Real.exp_lt_one_iff.mpr (neg_neg_of_pos hε)]
  obtain ⟨β₀, hβ₀_pos, hβ₀⟩ := exists_beta_plaquetteDefect_le (N := N) (by omega) hη_pos
  refine ⟨β₀, hβ₀_pos, ?_⟩
  intro M hM r t hr1 hrM ht1 htM x₀ β hβ
  have : NeZero (2 * M) := ⟨by omega⟩
  have hβ_pos : 0 < β := lt_of_lt_of_le hβ₀_pos hβ
  have hpos := rectWilsonLoop_even_pos_all_couplings hN hM hβ_pos x₀ hrM htM
  have hW_pos : 0 < (wilsonExpectationC N (isoTorus (2 * M)) β
      (rectWilsonLoop x₀ (2 * r) (2 * t))).re := lt_of_lt_of_le hpos.1 hpos.2
  have harea_pos : (0 : ℝ) < (2 * r : ℝ) * (2 * t : ℝ) := by
    have : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr1
    have : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht1
    positivity
  have hW_le1 : (wilsonExpectationC N (isoTorus (2 * M)) β
      (rectWilsonLoop x₀ (2 * r) (2 * t))).re ≤ 1 := by
    have hZ_pos : 0 < partitionFunction N (isoTorus (2 * M)) β :=
      partitionFunction_pos N (isoTorus (2 * M)) β
    have hnorm_le : ‖wilsonExpectationC N (isoTorus (2 * M)) β
        (rectWilsonLoop x₀ (2 * r) (2 * t))‖ ≤ 1 := by
      unfold wilsonExpectationC
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hZ_pos, div_le_one hZ_pos]
      calc
        ‖∫ U : GaugeConfig N (isoTorus (2 * M)),
            (boltzmannWeight β U : ℂ) * rectWilsonLoop x₀ (2 * r) (2 * t) U
            ∂(configHaar N (isoTorus (2 * M)))‖
            ≤ ∫ U : GaugeConfig N (isoTorus (2 * M)),
                ‖(boltzmannWeight β U : ℂ) * rectWilsonLoop x₀ (2 * r) (2 * t) U‖
                ∂(configHaar N (isoTorus (2 * M))) := norm_integral_le_integral_norm _
        _ ≤ ∫ U : GaugeConfig N (isoTorus (2 * M)),
                boltzmannWeight β U ∂(configHaar N (isoTorus (2 * M))) := by
              refine integral_mono
                (((Complex.continuous_ofReal.comp (continuous_boltzmannWeight β)).mul
                  (continuous_rectWilsonLoop x₀ (2 * r) (2 * t))).norm.integrable_of_hasCompactSupport
                  (HasCompactSupport.of_compactSpace _))
                ((continuous_boltzmannWeight β).integrable_of_hasCompactSupport
                  (HasCompactSupport.of_compactSpace _)) fun U => ?_
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
                abs_of_pos (boltzmannWeight_pos β U)]
              exact mul_le_of_le_one_right (le_of_lt (boltzmannWeight_pos β U))
                (norm_rectWilsonLoop_le_one (by omega) x₀ (2 * r) (2 * t) U)
        _ = partitionFunction N (isoTorus (2 * M)) β := rfl
    exact le_trans (Complex.re_le_norm _) hnorm_le
  refine ⟨div_nonneg (neg_nonneg.mpr (Real.log_nonpos (le_of_lt hW_pos) hW_le1))
    (le_of_lt harea_pos), ?_⟩
  have hlogW := Real.log_le_log hpos.1 hpos.2
  rw [Real.log_pow] at hlogW
  have h4 : ((4 * r * t : ℕ) : ℝ) = (2 * r : ℝ) * (2 * t : ℝ) := by push_cast; ring
  rw [h4] at hlogW
  have hdef := (hβ₀ (isoTorus (2 * M)) hβ).2
  have hexp_le : Real.exp (-ε) ≤ avgPlaquette N (isoTorus (2 * M)) β := by
    dsimp only [η] at hdef
    linarith
  have hlog_up := Real.log_le_log (Real.exp_pos (-ε)) hexp_le
  rw [Real.log_exp] at hlog_up
  rw [div_le_iff₀ harea_pos]
  nlinarith

/-- **Genuine 4D `SU(N)` Wilson-Measure Thermodynamic/Large-`T` Satisfiability Witness for
`IsStaticPotentialProfile`**:
For every `N ≥ 2`, there exists `β₀ > 0` such that at every coupling `β ≥ β₀`, the 4D `SU(N)`
Wilson `finiteStaticPotential` sequence on `isoTorus (2 * (k + 2))` at temporal height
`2 * (k + 1)` admits a strictly increasing subsequence `φ : ℕ → ℕ` converging pointwise for all
even spatial separations `2 * r` (`r : ℕ`) to a genuine Wilson-measure static potential profile
`V : ℕ → ℝ` satisfying `IsStaticPotentialProfile V` and
`0 < -log(1 - e^{-12β}) ≤ V r` for all `r ≥ 1`. -/
theorem exists_subseq_wilson_staticPotentialProfile {N : ℕ} (hN : 2 ≤ N) :
    ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ {β : ℝ}, β₀ ≤ β →
      ∃ (φ : ℕ → ℕ) (V : ℕ → ℝ),
        StrictMono φ ∧
        IsStaticPotentialProfile V ∧
        (∀ r : ℕ,
          Tendsto
            (fun j : ℕ =>
              have : NeZero (2 * (φ j + 2)) := ⟨by omega⟩
              finiteStaticPotential N (isoTorus (2 * (φ j + 2))) β 0 (2 * r) (2 * (φ j + 1)))
            atTop (nhds (V r))) ∧
        (∀ r : ℕ, 1 ≤ r → -Real.log (1 - Real.exp (-12 * β)) ≤ V r) := by
  obtain ⟨β₀, hβ₀_pos, hβ₀⟩ := exists_beta_logPerArea_le hN zero_lt_one
  refine ⟨β₀, hβ₀_pos, fun {β} hβ => ?_⟩
  have hβ_pos : 0 < β := lt_of_lt_of_le hβ₀_pos hβ
  let Mseq : ℕ → ℕ := fun k => k + 2
  let Lseq : ℕ → Fin 4 → ℕ := fun k => isoTorus (2 * Mseq k)
  have hNeZero : ∀ k μ, NeZero (Lseq k μ) := fun k _ => ⟨by dsimp [Lseq, isoTorus, Mseq]; omega⟩
  let Tseq : ℕ → ℕ := fun k => 2 * (k + 1)
  let raw : ℕ → ℕ → ℝ := fun k r =>
    finiteStaticPotential N (Lseq k) β 0 (2 * r) (Tseq k)
  let clampSeq : ℕ → (ℕ → ℝ) := fun k r => max 0 (min (2 * (r : ℝ)) (raw k r))
  let Kset : Set (ℕ → ℝ) := Set.univ.pi fun r : ℕ => Set.Icc (0 : ℝ) (2 * (r : ℝ))
  have hK_compact : IsCompact Kset := isCompact_univ_pi fun _ => isCompact_Icc
  have hclamp_mem : ∀ k : ℕ, clampSeq k ∈ Kset := by
    intro k r _
    dsimp only [clampSeq]
    exact ⟨le_max_left 0 _, max_le (by positivity) (min_le_left _ _)⟩
  obtain ⟨V, _, φ, hφ_mono, hφ_lim⟩ := hK_compact.tendsto_subseq hclamp_mem
  have hclamp_pt : ∀ r : ℕ, Tendsto (fun j => clampSeq (φ j) r) atTop (nhds (V r)) :=
    tendsto_pi_nhds.mp hφ_lim
  have hraw_bds : ∀ r : ℕ, ∀ᶠ k in atTop, 0 ≤ raw k r ∧ raw k r ≤ 2 * (r : ℝ) := by
    intro r
    by_cases hr0 : r = 0
    · subst hr0
      refine Filter.Eventually.of_forall fun k => ?_
      have h0 : raw k 0 = 0 := by
        simpa [raw] using finiteStaticPotential_zero_width (by omega : 1 ≤ N) β (0 : Site4D (Lseq k)) (Tseq k)
      simp [h0]
    · have hr1 : 1 ≤ r := by omega
      filter_upwards [eventually_ge_atTop r] with k hkr
      have hrM : r ≤ Mseq k := by dsimp [Mseq]; omega
      have ht1 : 1 ≤ k + 1 := by omega
      have htM : k + 1 ≤ Mseq k := by dsimp [Mseq]; omega
      have hb := hβ₀ (M := Mseq k) (by dsimp [Mseq]; omega) hr1 hrM ht1 htM (0 : Site4D (Lseq k)) hβ
      have hT_pos : (0 : ℝ) < (Tseq k : ℝ) := by dsimp [Tseq]; positivity
      have h2r_pos : (0 : ℝ) < (2 * r : ℝ) := by positivity
      have hrew :
          (-Real.log ((wilsonExpectationC N (Lseq k) β
              (rectWilsonLoop (0 : Site4D (Lseq k)) (2 * r) (Tseq k))).re)) /
            ((2 * r : ℝ) * (2 * (k + 1 : ℕ) : ℝ)) =
          raw k r / (2 * (r : ℝ)) := by
        dsimp only [raw, finiteStaticPotential, Tseq]
        rw [mul_comm (2 * (r : ℝ)), ← div_div]
        congr 2
        push_cast
        ring
      rw [hrew] at hb
      refine ⟨?_, ?_⟩
      · have := mul_nonneg hb.1 (le_of_lt h2r_pos)
        rwa [div_mul_cancel₀ _ (ne_of_gt h2r_pos)] at this
      · exact (div_le_one h2r_pos).mp hb.2 |> fun h => by linarith
  have hlim_φ : ∀ r : ℕ, Tendsto (fun j => raw (φ j) r) atTop (nhds (V r)) := by
    intro r
    refine (hclamp_pt r).congr' ?_
    filter_upwards [hφ_mono.tendsto_atTop.eventually (hraw_bds r)] with j ⟨h0, h2r⟩
    dsimp only [clampSeq]
    rw [min_eq_right h2r, max_eq_right h0]
  have hMφ_top : Tendsto (fun j => Mseq (φ j)) atTop atTop :=
    (tendsto_add_atTop_nat 2).comp hφ_mono.tendsto_atTop
  have hpos_φ : ∀ r : ℕ, 1 ≤ r → ∀ᶠ j in atTop,
      0 < (wilsonExpectationC N (Lseq (φ j)) β
        (rectWilsonLoop (0 : Site4D (Lseq (φ j))) (2 * r) (Tseq (φ j)))).re := by
    intro r _
    filter_upwards [hMφ_top.eventually_ge_atTop r] with j hjr
    have hM1 : 1 ≤ Mseq (φ j) := by dsimp [Mseq]; omega
    have htM : φ j + 1 ≤ Mseq (φ j) := by dsimp [Mseq]; omega
    have hp := rectWilsonLoop_even_pos_all_couplings hN hM1 hβ_pos
      (0 : Site4D (Lseq (φ j))) hjr htM
    exact lt_of_lt_of_le hp.1 hp.2
  have hprof : IsStaticPotentialProfile V :=
    isStaticPotentialProfile_of_tendsto_wilson hN
      (fun j => Lseq (φ j)) (fun j => Mseq (φ j)) (fun _ => rfl) hMφ_top β hβ_pos
      (fun j => (0 : Site4D (Lseq (φ j)))) (fun j => Tseq (φ j))
      (fun j => by dsimp [Tseq]; omega)
      (fun j => by dsimp [Tseq, Lseq, isoTorus, Mseq]; omega)
      hpos_φ hlim_φ
  refine ⟨φ, V, hφ_mono, hprof, hlim_φ, fun r hr1 => ?_⟩
  refine ge_of_tendsto (hlim_φ r) ?_
  filter_upwards [hMφ_top.eventually_ge_atTop (r + 1), hpos_φ r hr1] with j hjM hjpos
  have hRL : 2 * r < Lseq (φ j) 0 := by dsimp [Lseq, isoTorus]; omega
  exact (finiteStaticPotential_ge_centerRate hN (0 : Site4D (Lseq (φ j)))
    (by omega : 1 ≤ 2 * r) hRL (by dsimp [Tseq]; omega)
    (by dsimp [Tseq, Lseq, isoTorus, Mseq]; omega) hβ_pos hjpos).2

end TruthMines.YangMills4DMassGap
