module

public import TruthMines.YangMills4DMassGap.OSReflectionPositivity
public import TruthMines.YangMills4DMassGap.WilsonLoopDefs

/-!
# Positive-Half `SU(N)` Staples and All-`β` 4D Wilson-Loop Spectral Positivity & Log-Convexity

Splits planar rectangular Wilson loops straddling the `x_0 = 0` reflection hyperplane into
positive-half `SU(N)` staple matrix elements `staplePos r T x₀ U i j`, proving across **all
couplings `β ∈ ℝ`** and all `N ≥ 1` on any 4D periodic torus with `L 0 = 2 * M` (`1 ≤ M`):
- Even-extent spectral positivity `0 ≤ (⟨W_{(2r)×T}⟩_{N, L, β}).re` and vanishing imaginary part
  (`rectWilsonLoop_even_expectation_nonneg`);
- Staple Cauchy–Schwarz `‖⟨W_{(r₁+r₂)×T}⟩‖² ≤ (⟨W_{(2r₁)×T}⟩).re * (⟨W_{(2r₂)×T}⟩).re`
  (`rectWilsonLoop_expectation_cauchy_schwarz`);
- Shift invariance `wilsonExpectationC_rectWilsonLoop_shift0_eq` and three-point log-convexity
  `((⟨W_{(2r)×T}⟩).re)² ≤ (⟨W_{(2(r-1))×T}⟩).re * (⟨W_{(2(r+1))×T}⟩).re`
  (`rectWilsonLoop_expectation_logConvex`).
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.YangMills4DMassGap

open MeasureTheory Set Finset Matrix
open scoped BigOperators Matrix

/-! ## Section 4: Positive-Half `SU(N)` Staples and All-`β` Wilson-Loop Positivity & Log-Convexity -/

/-- Backward lattice shift `x - r e_0` by `r : ℕ` steps along the Euclidean time axis `0`. -/
def shiftSiteBack0 {L : Fin 4 → ℕ} (x : Site4D L) (r : ℕ) : Site4D L :=
  Function.update x 0 (x 0 - (r : ZMod (L 0)))

theorem shiftSiteN_add {L : Fin 4 → ℕ} (x : Site4D L) (μ : Fin 4) (a b : ℕ) :
    shiftSiteN x μ (a + b) = shiftSiteN (shiftSiteN x μ a) μ b := by
  induction b with
  | zero => rfl
  | succ n ih =>
    simp [shiftSiteN, ih]

theorem lineHolonomy_add {N : ℕ} {L : Fin 4 → ℕ}
    (x : Site4D L) (μ : Fin 4) (a b : ℕ) (U : GaugeConfig N L) :
    lineHolonomy x μ (a + b) U =
      lineHolonomy x μ a U * lineHolonomy (shiftSiteN x μ a) μ b U := by
  induction b with
  | zero => simp [lineHolonomy]
  | succ n ih =>
    rw [Nat.add_succ, lineHolonomy, lineHolonomy, ih, shiftSiteN_add, mul_assoc]

theorem shiftSiteN_shiftSiteBack0_cancel {L : Fin 4 → ℕ} (x : Site4D L) (r : ℕ) :
    shiftSiteN (shiftSiteBack0 x r) 0 r = x := by
  ext τ
  by_cases h : τ = 0
  · subst h
    rw [shiftSiteN_coord_self, shiftSiteBack0, Function.update_self, sub_add_cancel]
  · rw [shiftSiteN_coord_ne _ h, shiftSiteBack0, Function.update_of_ne h]

theorem lineHolonomy_dir0_siteReflectConfig {N : ℕ} {L : Fin 4 → ℕ}
    {y : Site4D L} (hy : y 0 = 0) (r : ℕ) (U : GaugeConfig N L) :
    lineHolonomy y 0 r (siteReflectConfig U) =
      (lineHolonomy (shiftSiteBack0 y r) 0 r U)⁻¹ := by
  induction r with
  | zero => simp [lineHolonomy]
  | succ n ih =>
    rw [lineHolonomy, ih]
    have href_site : siteReflectShift (shiftSiteN y 0 n) = shiftSiteBack0 y (n + 1) := by
      ext τ
      by_cases hτ : τ = 0
      · subst hτ
        simp only [siteReflectShift, shiftSiteBack0, Function.update_self,
          shiftSiteN_coord_self, hy, zero_add, Nat.cast_add, Nat.cast_one]
        ring
      · simp [siteReflectShift, shiftSiteBack0, Function.update_of_ne hτ,
          shiftSiteN_coord_ne _ hτ]
    have happ : siteReflectConfig U (shiftSiteN y 0 n, 0) =
        (U (shiftSiteBack0 y (n + 1), 0))⁻¹ := by
      unfold siteReflectConfig reflectPartnerLink
      simp only [↓reduceIte, href_site]
    have hsplit : lineHolonomy (shiftSiteBack0 y (n + 1)) 0 (1 + n) U =
        U (shiftSiteBack0 y (n + 1), 0) * lineHolonomy (shiftSiteBack0 y n) 0 n U := by
      rw [lineHolonomy_add]
      have h1 : lineHolonomy (shiftSiteBack0 y (n + 1)) 0 1 U =
          U (shiftSiteBack0 y (n + 1), 0) := by
        simp [lineHolonomy, shiftSiteN]
      have hsh : shiftSiteN (shiftSiteBack0 y (n + 1)) 0 1 = shiftSiteBack0 y n := by
        ext τ
        by_cases hτ : τ = 0
        · subst hτ
          simp only [shiftSiteN_coord_self, shiftSiteBack0, Function.update_self,
            Nat.cast_add, Nat.cast_one]
          ring
        · simp [shiftSiteN_coord_ne _ hτ, shiftSiteBack0, Function.update_of_ne hτ]
      rw [h1, hsh]
    rw [show 1 + n = n + 1 by omega] at hsplit
    rw [happ, hsplit, _root_.mul_inv_rev]

theorem lineHolonomy_dir1_siteReflectConfig {N : ℕ} {L : Fin 4 → ℕ}
    (z : Site4D L) (T : ℕ) (U : GaugeConfig N L) :
    lineHolonomy z 1 T (siteReflectConfig U) =
      lineHolonomy (siteReflect z) 1 T U := by
  induction T with
  | zero => rfl
  | succ n ih =>
    rw [lineHolonomy, lineHolonomy, ih]
    have hcomm : siteReflect (shiftSiteN z 1 n) = shiftSiteN (siteReflect z) 1 n := by
      ext τ
      by_cases hτ0 : τ = 0
      · subst hτ0
        simp [siteReflect, shiftSiteN_coord_ne _ (by decide : (0 : Fin 4) ≠ 1)]
      · by_cases hτ1 : τ = 1
        · subst hτ1
          simp [siteReflect, shiftSiteN_coord_self]
        · simp [siteReflect, Function.update_of_ne hτ0, shiftSiteN_coord_ne _ hτ1]
    have happ : siteReflectConfig U (shiftSiteN z 1 n, 1) =
        U (shiftSiteN (siteReflect z) 1 n, 1) := by
      unfold siteReflectConfig reflectPartnerLink
      have h10 : (1 : Fin 4) ≠ 0 := by decide
      simp only [h10, ↓reduceIte, hcomm]
    rw [happ]

/-- Positive-half `SU(N)` staple holonomy of temporal extent `r` and spatial width `T` based at
`x₀`. -/
def staplePos {N : ℕ} {L : Fin 4 → ℕ}
    (x₀ : Site4D L) (r T : ℕ) (U : GaugeConfig N L) : SUN N :=
  lineHolonomy x₀ 0 r U *
    lineHolonomy (shiftSiteN x₀ 0 r) 1 T U *
    (lineHolonomy (shiftSiteN x₀ 1 T) 0 r U)⁻¹

theorem continuous_staplePos_entry {N : ℕ} {L : Fin 4 → ℕ}
    (x₀ : Site4D L) (r T : ℕ) (p : Fin N × Fin N) :
    Continuous (fun U : GaugeConfig N L => (staplePos x₀ r T U).1 p.1 p.2) := by
  have hst : Continuous (fun U : GaugeConfig N L => (staplePos x₀ r T U).1) :=
    continuous_subtype_val.comp
      (((continuous_lineHolonomy x₀ 0 r).mul
        (continuous_lineHolonomy (shiftSiteN x₀ 0 r) 1 T)).mul
        (continuous_lineHolonomy (shiftSiteN x₀ 1 T) 0 r).inv)
  have hentry : Continuous (fun M : Matrix (Fin N) (Fin N) ℂ => M p.1 p.2) := by
    change Continuous (fun M : Fin N → Fin N → ℂ => M p.1 p.2)
    exact (continuous_apply p.2).comp (continuous_apply p.1)
  exact hentry.comp hst

theorem staplePos_congr_closedPosHalf {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {M : ℕ} (heven : L 0 = 2 * M) {x₀ : Site4D L} (hx₀ : x₀ 0 = 0)
    {r : ℕ} (hr : r ≤ M) (T : ℕ)
    {U V : GaugeConfig N L}
    (hUV : ∀ e : Link4D L, IsClosedPosHalfLink M e → U e = V e) :
    staplePos x₀ r T U = staplePos x₀ r T V := by
  have hM_pos : 1 ≤ M := by
    have := NeZero.pos (L 0)
    omega
  have hdir0 : ∀ (y : Site4D L), y 0 = 0 → ∀ m ≤ M,
      lineHolonomy y 0 m U = lineHolonomy y 0 m V := by
    intro y hy m hm
    induction m with
    | zero => rfl
    | succ k ih =>
      rw [lineHolonomy, lineHolonomy, ih (by omega)]
      have hc : IsClosedPosHalfLink M (shiftSiteN y 0 k, 0) := by
        unfold IsClosedPosHalfLink
        simp only [↓reduceIte, shiftSiteN_coord_self, hy, zero_add]
        rw [ZMod.val_natCast_of_lt (by omega)]
        omega
      rw [hUV _ hc]
  have hdir1 : ∀ m : ℕ,
      lineHolonomy (shiftSiteN x₀ 0 r) 1 m U = lineHolonomy (shiftSiteN x₀ 0 r) 1 m V := by
    intro m
    induction m with
    | zero => rfl
    | succ k ih =>
      rw [lineHolonomy, lineHolonomy, ih]
      have hc : IsClosedPosHalfLink M (shiftSiteN (shiftSiteN x₀ 0 r) 1 k, 1) := by
        unfold IsClosedPosHalfLink
        have h10 : (1 : Fin 4) ≠ 0 := by decide
        simp only [h10, ↓reduceIte, shiftSiteN_coord_ne _ (Ne.symm h10),
          shiftSiteN_coord_self, hx₀, zero_add]
        rw [ZMod.val_natCast_of_lt (by omega)]
        exact hr
      rw [hUV _ hc]
  have hxT : (shiftSiteN x₀ 1 T) 0 = 0 := by
    rw [shiftSiteN_coord_ne _ (by decide : (0 : Fin 4) ≠ 1), hx₀]
  unfold staplePos
  rw [hdir0 x₀ hx₀ r hr, hdir1 T, hdir0 (shiftSiteN x₀ 1 T) hxT r hr]

theorem sum_star_staplePos_mul_eq_rectWilsonLoop {N : ℕ}
    {L : Fin 4 → ℕ} {x₀ : Site4D L} (hx₀ : x₀ 0 = 0)
    (r₁ r₂ T : ℕ) (U : GaugeConfig N L) :
    (∑ p : Fin N × Fin N,
      star ((staplePos x₀ r₁ T (siteReflectConfig U)).1 p.1 p.2) *
        ((staplePos x₀ r₂ T U).1 p.1 p.2)) =
      (N : ℂ) * rectWilsonLoop (shiftSiteBack0 x₀ r₁) (r₁ + r₂) T U := by
  by_cases hN0 : N = 0
  · subst hN0
    simp
  · have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN0
    have hsum_tr : (∑ p : Fin N × Fin N,
        star ((staplePos x₀ r₁ T (siteReflectConfig U)).1 p.1 p.2) *
          ((staplePos x₀ r₂ T U).1 p.1 p.2)) =
        (((staplePos x₀ r₁ T (siteReflectConfig U))⁻¹ * staplePos x₀ r₂ T U).1).trace := by
      change (∑ p : Fin N × Fin N,
          star ((staplePos x₀ r₁ T (siteReflectConfig U)).1 p.1 p.2) *
            ((staplePos x₀ r₂ T U).1 p.1 p.2)) =
        (((staplePos x₀ r₁ T (siteReflectConfig U))⁻¹).1 * (staplePos x₀ r₂ T U).1).trace
      rw [coe_inv_sun, Fintype.sum_prod_type, Finset.sum_comm]
      rfl
    rw [hsum_tr]
    have hxT : (shiftSiteN x₀ 1 T) 0 = 0 := by
      rw [shiftSiteN_coord_ne _ (by decide : (0 : Fin 4) ≠ 1), hx₀]
    have href_x0 : siteReflect (shiftSiteN x₀ 0 r₁) = shiftSiteBack0 x₀ r₁ := by
      ext τ
      by_cases hτ : τ = 0
      · subst hτ
        simp [siteReflect, shiftSiteBack0, shiftSiteN_coord_self, hx₀]
      · simp [siteReflect, shiftSiteBack0, Function.update_of_ne hτ,
          shiftSiteN_coord_ne _ hτ]
    have hcomm_back : shiftSiteBack0 (shiftSiteN x₀ 1 T) r₁ =
        shiftSiteN (shiftSiteBack0 x₀ r₁) 1 T := by
      ext τ
      by_cases hτ0 : τ = 0
      · subst hτ0
        simp [shiftSiteBack0, shiftSiteN_coord_ne _ (by decide : (0 : Fin 4) ≠ 1)]
      · by_cases hτ1 : τ = 1
        · subst hτ1
          simp [shiftSiteBack0, shiftSiteN_coord_self]
        · simp [shiftSiteBack0, Function.update_of_ne hτ0, shiftSiteN_coord_ne _ hτ1]
    have hstaple_ref : staplePos x₀ r₁ T (siteReflectConfig U) =
        (lineHolonomy (shiftSiteBack0 x₀ r₁) 0 r₁ U)⁻¹ *
          lineHolonomy (shiftSiteBack0 x₀ r₁) 1 T U *
          lineHolonomy (shiftSiteN (shiftSiteBack0 x₀ r₁) 1 T) 0 r₁ U := by
      unfold staplePos
      rw [lineHolonomy_dir0_siteReflectConfig hx₀ r₁ U,
        lineHolonomy_dir1_siteReflectConfig (shiftSiteN x₀ 0 r₁) T U,
        lineHolonomy_dir0_siteReflectConfig hxT r₁ U,
        href_x0, hcomm_back, inv_inv]
    let g : SUN N :=
      lineHolonomy (shiftSiteBack0 x₀ r₁) 1 T U *
        lineHolonomy (shiftSiteN (shiftSiteBack0 x₀ r₁) 1 T) 0 r₁ U
    have hconj : g * ((staplePos x₀ r₁ T (siteReflectConfig U))⁻¹ * staplePos x₀ r₂ T U) * g⁻¹ =
        rectLoopHolonomy (shiftSiteBack0 x₀ r₁) (r₁ + r₂) T U := by
      rw [hstaple_ref]
      unfold rectLoopHolonomy staplePos
      rw [lineHolonomy_add (shiftSiteBack0 x₀ r₁) 0 r₁ r₂ U,
        lineHolonomy_add (shiftSiteN (shiftSiteBack0 x₀ r₁) 1 T) 0 r₁ r₂ U,
        shiftSiteN_add (shiftSiteBack0 x₀ r₁) 0 r₁ r₂,
        shiftSiteN_shiftSiteBack0_cancel x₀ r₁,
        ← hcomm_back,
        shiftSiteN_shiftSiteBack0_cancel (shiftSiteN x₀ 1 T) r₁,
        hcomm_back]
      dsimp only [g]
      group
    have htr_conj : (((staplePos x₀ r₁ T (siteReflectConfig U))⁻¹ *
        staplePos x₀ r₂ T U).1).trace =
        (rectLoopHolonomy (shiftSiteBack0 x₀ r₁) (r₁ + r₂) T U).1.trace := by
      rw [← hconj]
      change _ = (g.1 * ((staplePos x₀ r₁ T (siteReflectConfig U))⁻¹ *
        staplePos x₀ r₂ T U).1 * (g⁻¹).1).trace
      rw [Matrix.trace_mul_cycle]
      have h1 : (g⁻¹).1 * g.1 = 1 := by
        change (g⁻¹ * g).1 = 1
        rw [inv_mul_cancel]
        rfl
      rw [h1, Matrix.one_mul]
    rw [htr_conj]
    unfold rectWilsonLoop
    exact (mul_div_cancel₀ _ hNc).symm

/-- **Non-Perturbative All-`β` Positivity of Even-Extent 4D `SU(N)` Rectangular Wilson Loops**:
On any 4D periodic torus `L` with `L 0 = 2 * M`, `1 ≤ N`, `β : ℝ`, `x₀ 0 = 0`, `r ≤ M`, and
`T : ℕ`, the `2r × T` rectangular Wilson loop expectation is real and non-negative. -/
theorem rectWilsonLoop_even_expectation_nonneg {N : ℕ} (hN : 1 ≤ N)
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {M : ℕ} (heven : L 0 = 2 * M) (β : ℝ)
    {x₀ : Site4D L} (hx₀ : x₀ 0 = 0) {r : ℕ} (hr : r ≤ M) (T : ℕ) :
    (wilsonExpectationC N L β (rectWilsonLoop (shiftSiteBack0 x₀ r) (2 * r) T)).im = 0 ∧
      0 ≤ (wilsonExpectationC N L β (rectWilsonLoop (shiftSiteBack0 x₀ r) (2 * r) T)).re := by
  have hNr : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  let F : Fin N × Fin N → GaugeConfig N L → ℂ :=
    fun p U => (staplePos x₀ r T U).1 p.1 p.2
  have hid : (fun U => ∑ p : Fin N × Fin N, star (F p (siteReflectConfig U)) * F p U) =
      fun U => (N : ℂ) * rectWilsonLoop (shiftSiteBack0 x₀ r) (2 * r) T U := by
    funext U
    rw [show 2 * r = r + r by omega]
    exact sum_star_staplePos_mul_eq_rectWilsonLoop hx₀ r r T U
  have hexp : ∑ p : Fin N × Fin N,
      wilsonExpectationC N L β (fun U => star (F p (siteReflectConfig U)) * F p U) =
      (N : ℂ) * wilsonExpectationC N L β (rectWilsonLoop (shiftSiteBack0 x₀ r) (2 * r) T) := by
    rw [← wilsonExpectationC_finsetSum Finset.univ β
      (fun p U => star (F p (siteReflectConfig U)) * F p U)
      (fun p _ =>
        (continuous_star.comp ((continuous_staplePos_entry x₀ r T p).comp
          continuous_siteReflectConfig)).mul (continuous_staplePos_entry x₀ r T p)),
      hid, wilsonExpectationC_const_mul]
  have hterm : ∀ p : Fin N × Fin N,
      (wilsonExpectationC N L β (fun U => star (F p (siteReflectConfig U)) * F p U)).im = 0 ∧
      0 ≤ (wilsonExpectationC N L β (fun U => star (F p (siteReflectConfig U)) * F p U)).re := by
    intro p
    refine wilsonExpectationC_siteReflect_pos heven β (continuous_staplePos_entry x₀ r T p) ?_
    intro U V hUV
    dsimp only [F]
    rw [staplePos_congr_closedPosHalf heven hx₀ hr T hUV]
  have him_sum : (∑ p : Fin N × Fin N,
      wilsonExpectationC N L β (fun U => star (F p (siteReflectConfig U)) * F p U)).im = 0 := by
    change Complex.imAddGroupHom (∑ p : Fin N × Fin N, _) = 0
    rw [map_sum]
    exact Finset.sum_eq_zero fun p _ => (hterm p).1
  have hre_sum : 0 ≤ (∑ p : Fin N × Fin N,
      wilsonExpectationC N L β (fun U => star (F p (siteReflectConfig U)) * F p U)).re := by
    change 0 ≤ Complex.reAddGroupHom (∑ p : Fin N × Fin N, _)
    rw [map_sum]
    exact Finset.sum_nonneg fun p _ => (hterm p).2
  rw [hexp] at him_sum hre_sum
  have him_mul : ((N : ℂ) *
      wilsonExpectationC N L β (rectWilsonLoop (shiftSiteBack0 x₀ r) (2 * r) T)).im =
      (N : ℝ) *
        (wilsonExpectationC N L β (rectWilsonLoop (shiftSiteBack0 x₀ r) (2 * r) T)).im := by
    simp
  have hre_mul : ((N : ℂ) *
      wilsonExpectationC N L β (rectWilsonLoop (shiftSiteBack0 x₀ r) (2 * r) T)).re =
      (N : ℝ) *
        (wilsonExpectationC N L β (rectWilsonLoop (shiftSiteBack0 x₀ r) (2 * r) T)).re := by
    simp
  rw [him_mul] at him_sum
  rw [hre_mul] at hre_sum
  refine ⟨?_, ?_⟩
  · exact (mul_eq_zero.mp him_sum).resolve_left (ne_of_gt hNr)
  · exact nonneg_of_mul_nonneg_right hre_sum hNr

/-- **Non-Perturbative All-`β` Cauchy–Schwarz Inequality for 4D `SU(N)` Rectangular Wilson Loops**:
For all `1 ≤ N`, `L 0 = 2 * M`, `β : ℝ`, `x₀ 0 = 0`, `r₁ ≤ M`, `r₂ ≤ M`, and `T : ℕ`,
`‖⟨W_{(r₁+r₂)×T}⟩_{N, L, β}‖ ^ 2 ≤ (⟨W_{(2r₁)×T}⟩_{N, L, β}).re * (⟨W_{(2r₂)×T}⟩_{N, L, β}).re`. -/
theorem rectWilsonLoop_expectation_cauchy_schwarz {N : ℕ} (hN : 1 ≤ N)
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {M : ℕ} (heven : L 0 = 2 * M) (β : ℝ)
    {x₀ : Site4D L} (hx₀ : x₀ 0 = 0) {r₁ r₂ : ℕ} (hr₁ : r₁ ≤ M) (hr₂ : r₂ ≤ M) (T : ℕ) :
    ‖wilsonExpectationC N L β (rectWilsonLoop (shiftSiteBack0 x₀ r₁) (r₁ + r₂) T)‖ ^ 2 ≤
      (wilsonExpectationC N L β (rectWilsonLoop (shiftSiteBack0 x₀ r₁) (2 * r₁) T)).re *
      (wilsonExpectationC N L β (rectWilsonLoop (shiftSiteBack0 x₀ r₂) (2 * r₂) T)).re := by
  have hNr : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hNr_sq : (0 : ℝ) < (N : ℝ) ^ 2 := sq_pos_of_pos hNr
  let F : Fin N × Fin N → GaugeConfig N L → ℂ := fun p U => (staplePos x₀ r₁ T U).1 p.1 p.2
  let G : Fin N × Fin N → GaugeConfig N L → ℂ := fun p U => (staplePos x₀ r₂ T U).1 p.1 p.2
  have hcs := wilsonExpectationC_siteReflect_cauchy_schwarz heven β F G
    (fun p => continuous_staplePos_entry x₀ r₁ T p)
    (fun p => continuous_staplePos_entry x₀ r₂ T p)
    (fun p _ _ hUV => by dsimp only [F]; rw [staplePos_congr_closedPosHalf heven hx₀ hr₁ T hUV])
    (fun p _ _ hUV => by dsimp only [G]; rw [staplePos_congr_closedPosHalf heven hx₀ hr₂ T hUV])
  have hFG : ∑ p : Fin N × Fin N,
      wilsonExpectationC N L β (fun U => star (F p (siteReflectConfig U)) * G p U) =
      (N : ℂ) * wilsonExpectationC N L β (rectWilsonLoop (shiftSiteBack0 x₀ r₁) (r₁ + r₂) T) := by
    rw [← wilsonExpectationC_finsetSum Finset.univ β
      (fun p U => star (F p (siteReflectConfig U)) * G p U)
      (fun p _ =>
        (continuous_star.comp ((continuous_staplePos_entry x₀ r₁ T p).comp
          continuous_siteReflectConfig)).mul (continuous_staplePos_entry x₀ r₂ T p))]
    have hid : (fun U => ∑ p : Fin N × Fin N, star (F p (siteReflectConfig U)) * G p U) =
        fun U => (N : ℂ) * rectWilsonLoop (shiftSiteBack0 x₀ r₁) (r₁ + r₂) T U :=
      funext fun U => sum_star_staplePos_mul_eq_rectWilsonLoop hx₀ r₁ r₂ T U
    rw [hid, wilsonExpectationC_const_mul]
  have hFF : (∑ p : Fin N × Fin N,
      (wilsonExpectationC N L β (fun U => star (F p (siteReflectConfig U)) * F p U)).re) =
      (N : ℝ) *
        (wilsonExpectationC N L β (rectWilsonLoop (shiftSiteBack0 x₀ r₁) (2 * r₁) T)).re := by
    have hmap : (∑ p : Fin N × Fin N,
        (wilsonExpectationC N L β (fun U => star (F p (siteReflectConfig U)) * F p U)).re) =
        (∑ p : Fin N × Fin N,
          wilsonExpectationC N L β (fun U => star (F p (siteReflectConfig U)) * F p U)).re := by
      change ∑ p : Fin N × Fin N, Complex.reAddGroupHom _ =
        Complex.reAddGroupHom (∑ p : Fin N × Fin N, _)
      exact (map_sum Complex.reAddGroupHom _ _).symm
    rw [hmap, ← wilsonExpectationC_finsetSum Finset.univ β
      (fun p U => star (F p (siteReflectConfig U)) * F p U)
      (fun p _ =>
        (continuous_star.comp ((continuous_staplePos_entry x₀ r₁ T p).comp
          continuous_siteReflectConfig)).mul (continuous_staplePos_entry x₀ r₁ T p))]
    have hid : (fun U => ∑ p : Fin N × Fin N, star (F p (siteReflectConfig U)) * F p U) =
        fun U => (N : ℂ) * rectWilsonLoop (shiftSiteBack0 x₀ r₁) (2 * r₁) T U := by
      funext U
      rw [show 2 * r₁ = r₁ + r₁ by omega]
      exact sum_star_staplePos_mul_eq_rectWilsonLoop hx₀ r₁ r₁ T U
    rw [hid, wilsonExpectationC_const_mul]
    simp
  have hGG : (∑ p : Fin N × Fin N,
      (wilsonExpectationC N L β (fun U => star (G p (siteReflectConfig U)) * G p U)).re) =
      (N : ℝ) *
        (wilsonExpectationC N L β (rectWilsonLoop (shiftSiteBack0 x₀ r₂) (2 * r₂) T)).re := by
    have hmap : (∑ p : Fin N × Fin N,
        (wilsonExpectationC N L β (fun U => star (G p (siteReflectConfig U)) * G p U)).re) =
        (∑ p : Fin N × Fin N,
          wilsonExpectationC N L β (fun U => star (G p (siteReflectConfig U)) * G p U)).re := by
      change ∑ p : Fin N × Fin N, Complex.reAddGroupHom _ =
        Complex.reAddGroupHom (∑ p : Fin N × Fin N, _)
      exact (map_sum Complex.reAddGroupHom _ _).symm
    rw [hmap, ← wilsonExpectationC_finsetSum Finset.univ β
      (fun p U => star (G p (siteReflectConfig U)) * G p U)
      (fun p _ =>
        (continuous_star.comp ((continuous_staplePos_entry x₀ r₂ T p).comp
          continuous_siteReflectConfig)).mul (continuous_staplePos_entry x₀ r₂ T p))]
    have hid : (fun U => ∑ p : Fin N × Fin N, star (G p (siteReflectConfig U)) * G p U) =
        fun U => (N : ℂ) * rectWilsonLoop (shiftSiteBack0 x₀ r₂) (2 * r₂) T U := by
      funext U
      rw [show 2 * r₂ = r₂ + r₂ by omega]
      exact sum_star_staplePos_mul_eq_rectWilsonLoop hx₀ r₂ r₂ T U
    rw [hid, wilsonExpectationC_const_mul]
    simp
  rw [hFG, hFF, hGG, norm_mul, Complex.norm_natCast, mul_pow] at hcs
  have hreord : ((N : ℝ) *
      (wilsonExpectationC N L β (rectWilsonLoop (shiftSiteBack0 x₀ r₁) (2 * r₁) T)).re) *
      ((N : ℝ) *
        (wilsonExpectationC N L β (rectWilsonLoop (shiftSiteBack0 x₀ r₂) (2 * r₂) T)).re) =
      ((N : ℝ) ^ 2) *
        ((wilsonExpectationC N L β (rectWilsonLoop (shiftSiteBack0 x₀ r₁) (2 * r₁) T)).re *
          (wilsonExpectationC N L β (rectWilsonLoop (shiftSiteBack0 x₀ r₂) (2 * r₂) T)).re) := by
    ring
  rw [hreord] at hcs
  exact le_of_mul_le_mul_left hcs hNr_sq

/-- Lattice translation invariance of `wilsonExpectationC` along coordinate `0`, showing that
`⟨rectWilsonLoop y R T⟩_{N, L, β}` is independent of the base site `y` when only `y 0` shifts. -/
theorem wilsonExpectationC_rectWilsonLoop_shift0_eq {N : ℕ}
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] (β : ℝ)
    (x y : Site4D L) (hspatial : ∀ μ : Fin 4, μ ≠ 0 → x μ = y μ) (R T : ℕ) :
    wilsonExpectationC N L β (rectWilsonLoop x R T) =
      wilsonExpectationC N L β (rectWilsonLoop y R T) := by
  let δ : ZMod (L 0) := y 0 - x 0
  let trSite : Site4D L ≃ Site4D L :=
    { toFun := fun z => Function.update z 0 (z 0 + δ)
      invFun := fun z => Function.update z 0 (z 0 - δ)
      left_inv := fun z => by
        ext μ; by_cases h : μ = 0 <;> [ (subst h; simp); simp [Function.update_of_ne h] ]
      right_inv := fun z => by
        ext μ; by_cases h : μ = 0 <;> [ (subst h; simp); simp [Function.update_of_ne h] ] }
  let trLink : Link4D L ≃ Link4D L :=
    { toFun := fun e => (trSite e.1, e.2)
      invFun := fun e => (trSite.symm e.1, e.2)
      left_inv := fun e => by simp
      right_inv := fun e => by simp }
  let trCfg := MeasurableEquiv.piCongrLeft (fun _ : Link4D L => SUN N) trLink.symm
  have hmp : MeasurePreserving trCfg (configHaar N L) (configHaar N L) :=
    measurePreserving_piCongrLeft (fun _ : Link4D L => sunHaar N) trLink.symm
  have hshift_comm : ∀ (z : Site4D L) (μ : Fin 4),
      trSite (shiftSite z μ) = shiftSite (trSite z) μ := by
    intro z μ
    ext τ
    by_cases hτ0 : τ = 0
    · subst hτ0
      by_cases hμ0 : μ = 0
      · subst hμ0
        simp only [trSite, shiftSite, Equiv.coe_fn_mk, Function.update_self]
        ring
      · simp [trSite, shiftSite, Function.update_of_ne (Ne.symm hμ0)]
    · by_cases hτμ : τ = μ
      · subst hτμ
        simp [trSite, shiftSite, Function.update_of_ne hτ0]
      · simp [trSite, shiftSite, Function.update_of_ne hτ0, Function.update_of_ne hτμ]
  have hshiftN_comm : ∀ (z : Site4D L) (μ : Fin 4) (m : ℕ),
      trSite (shiftSiteN z μ m) = shiftSiteN (trSite z) μ m := by
    intro z μ m
    induction m with
    | zero => rfl
    | succ k ih => simp [shiftSiteN, ih, hshift_comm]
  have htrCfg : ∀ (z : Site4D L) (μ : Fin 4) (U : GaugeConfig N L),
      trCfg U (z, μ) = U (trSite z, μ) := by
    intro z μ U
    simp [trCfg, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply, trLink]
  have hline : ∀ (z : Site4D L) (μ : Fin 4) (m : ℕ) (U : GaugeConfig N L),
      lineHolonomy z μ m (trCfg U) = lineHolonomy (trSite z) μ m U := by
    intro z μ m U
    induction m with
    | zero => rfl
    | succ k ih =>
      rw [lineHolonomy, lineHolonomy, ih, ← hshiftN_comm, htrCfg]
  have hx_tr : trSite x = y := by
    ext μ
    by_cases h : μ = 0
    · subst h
      simp only [trSite, Equiv.coe_fn_mk, Function.update_self, δ, add_sub_cancel]
    · simp [trSite, Function.update_of_ne h, hspatial μ h]
  have hrect : ∀ U : GaugeConfig N L,
      rectWilsonLoop x R T (trCfg U) = rectWilsonLoop y R T U := by
    intro U
    unfold rectWilsonLoop rectLoopHolonomy
    rw [hline, hline, hline, hline, hshiftN_comm, hshiftN_comm, hx_tr]
  have hact : ∀ U : GaugeConfig N L, wilsonAction β (trCfg U) = wilsonAction β U := by
    intro U
    unfold wilsonAction
    apply congrArg (β * ·)
    let ePlaq : Plaquette4D L ≃ Plaquette4D L :=
      { toFun := fun p => ⟨(trSite p.1.1, p.1.2.1, p.1.2.2), p.2⟩
        invFun := fun p => ⟨(trSite.symm p.1.1, p.1.2.1, p.1.2.2), p.2⟩
        left_inv := fun p => by ext1; simp
        right_inv := fun p => by ext1; simp }
    have hp : ∀ p : Plaquette4D L,
        plaquetteHolonomy (trCfg U) p = plaquetteHolonomy U (ePlaq p) := by
      intro p
      unfold plaquetteHolonomy
      simp only [htrCfg, hshift_comm]
      rfl
    simp_rw [hp]
    exact Fintype.sum_equiv ePlaq _ _ (fun _ => rfl)
  unfold wilsonExpectationC
  rw [← hmp.integral_comp'
    (fun U => (boltzmannWeight β U : ℂ) * rectWilsonLoop x R T U)]
  have hpt2 : ∀ U : GaugeConfig N L,
      (boltzmannWeight β (trCfg U) : ℂ) * rectWilsonLoop x R T (trCfg U) =
        (boltzmannWeight β U : ℂ) * rectWilsonLoop y R T U := by
    intro U
    have hbw : boltzmannWeight β (trCfg U) = boltzmannWeight β U := by
      unfold boltzmannWeight; rw [hact]
    rw [hbw, hrect]
  simp_rw [hpt2]

/-- **Non-Perturbative All-`β` Log-Convexity of 4D `SU(N)` Rectangular Wilson Loops**:
For all `1 ≤ N`, `L 0 = 2 * M`, `β : ℝ`, `x₀ : Site4D L`, `1 ≤ r`, `r + 1 ≤ M`, and `T : ℕ`,
`((⟨W_{(2r)×T}⟩_{N, L, β}).re) ^ 2 ≤ (⟨W_{(2(r-1))×T}⟩_{N, L, β}).re * (⟨W_{(2(r+1))×T}⟩_{N, L, β}).re`. -/
theorem rectWilsonLoop_expectation_logConvex {N : ℕ} (hN : 1 ≤ N)
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {M : ℕ} (heven : L 0 = 2 * M) (β : ℝ)
    (x₀ : Site4D L) {r : ℕ} (hr1 : 1 ≤ r) (hrM : r + 1 ≤ M) (T : ℕ) :
    ((wilsonExpectationC N L β (rectWilsonLoop x₀ (2 * r) T)).re) ^ 2 ≤
      (wilsonExpectationC N L β (rectWilsonLoop x₀ (2 * (r - 1)) T)).re *
      (wilsonExpectationC N L β (rectWilsonLoop x₀ (2 * (r + 1)) T)).re := by
  let xBase : Site4D L := Function.update x₀ 0 0
  have hxBase : xBase 0 = 0 := by simp [xBase]
  have hsp : ∀ (k : ℕ) (μ : Fin 4), μ ≠ 0 → (shiftSiteBack0 xBase k) μ = x₀ μ := by
    intro k μ hμ
    simp [shiftSiteBack0, xBase, Function.update_of_ne hμ]
  have hcs := rectWilsonLoop_expectation_cauchy_schwarz hN heven β hxBase
    (r₁ := r - 1) (r₂ := r + 1) (by omega) hrM T
  rw [show (r - 1) + (r + 1) = 2 * r by omega] at hcs
  rw [wilsonExpectationC_rectWilsonLoop_shift0_eq β _ x₀ (hsp (r - 1)) (2 * r) T,
    wilsonExpectationC_rectWilsonLoop_shift0_eq β _ x₀ (hsp (r - 1)) (2 * (r - 1)) T,
    wilsonExpectationC_rectWilsonLoop_shift0_eq β _ x₀ (hsp (r + 1)) (2 * (r + 1)) T] at hcs
  have hre_le : ((wilsonExpectationC N L β (rectWilsonLoop x₀ (2 * r) T)).re) ^ 2 ≤
      ‖wilsonExpectationC N L β (rectWilsonLoop x₀ (2 * r) T)‖ ^ 2 := by
    have habs : |(wilsonExpectationC N L β (rectWilsonLoop x₀ (2 * r) T)).re| ≤
        ‖wilsonExpectationC N L β (rectWilsonLoop x₀ (2 * r) T)‖ :=
      Complex.abs_re_le_norm _
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) habs 2
  exact le_trans hre_le hcs

end TruthMines.YangMills4DMassGap
