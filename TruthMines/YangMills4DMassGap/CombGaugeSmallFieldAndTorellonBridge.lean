module

public import TruthMines.YangMills4DMassGap.ExactPeriodicChessboardAndPolymerPeierls

/-!
# Comb-Gauge Small-Field Concentration, Two-Sided `Θ_N(β⁻²)` Glueball Variance & `Θ_N(1)` Specific-Heat Scaling, Non-Abelian Cylinder Torellon–Collar Confinement Bridge, and Logarithmic-Schedule Continuum Mass-Gap Bridge

Advances the weak-coupling (`β → ∞`) and continuum-limit core of four-dimensional non-Abelian
`SU(N)` (`N ≥ 2`) Wilson lattice gauge theory in four directions:

1. **Exact Non-Abelian Comb-Gauge Reconstruction & Sub-Gaussian Small-Field Box Concentration on
   4D Periodic Tori (`axisLineHolonomy`, `combGaugeMap`, `combGaugeFix`, `combSheetPlaquettes`,
   `isInteriorBoxLink`, `combGaugeFix_properties`, `frobNormSq_combGaugeFix_sub_one_le_combSheet`,
   `combGaugeFix_weakCoupling_smallField_box_concentration`)**:
   - Constructs the explicit comb spanning-tree parallel-transport gauge transformation
     `combGaugeMap U : Site4D L → SUN N` and gauge-equivalent configuration
     `combGaugeFix U = gaugeTransform (combGaugeMap U) U`, proving that `combGaugeFix U e = 1` on
     all `|Site4D L| - 1` spanning-tree links while collapsing every local gauge transformation
     `γ : Site4D L → SUN N` to rigid conjugation `γ 0 * (·) * (γ 0)⁻¹` at the origin (`0`), so
     `‖combGaugeFix U e - I_N‖_F²` is strictly local-gauge-invariant.
   - Establishes the deterministic non-Abelian comb-sheet Stokes inequality bounding
     `‖combGaugeFix U e - I_N‖_F²` on every non-wrapping link `e = (x, μ)` (`(x μ).val + 1 < L μ`)
     by `|Γ_comb(e)| ∑_{p ∈ Γ_comb(e)} ‖U_p - I_N‖_F²` over at most
     `(x 1).val + (x 2).val + (x 3).val` spatial-descent plaquettes (independent of `x 0` and of
     `L 0, L 1, L 2, L 3`), and combines it with multi-plaquette polymer Peierls concentration to
     prove 4D-volume-independent `O_N(D_sp² / β)` link variance decay and simultaneous sub-Gaussian
     exponential small-field concentration across all interior links of any 4D spacetime box
     `Λ_R = ∏_μ [0, R_μ]` on periodic 4D tori.

2. **Constructive Two-Sided `Θ_N(β⁻²)` Glueball Variance Scaling & `Θ_N(1)` 4D Specific-Heat
   Bounds (`weakCoupling_glueball_variance_twoSided_inv_beta_sq`,
   `weakCoupling_plaquetteSusceptibility_integral_and_specificHeat_twoSided`)**:
   - Proves the volume-independent weak-coupling upper bound
     `Var_β(O) ≤ 𝔼_β[(1 - O)²] ≤ 2 exp(stage1CancelRate N) / β²` across arbitrary normalized
     plaquette averages via single-plaquette periodic-chessboard Peierls concentration, pinning
     down exact two-sided `Θ_N(β⁻²)` equal-time variance scaling for `zeroSliceSpatialPlaquette`,
     `zeroSliceCubicScalarPlaquette`, and `zeroSliceOctahedralScalarPlaquette`.
   - Proves uniform tail integrability `∫_{β}^{β₂} χ_plaq^{4D}(u) du ≤ stage1CancelRate N / β` and
     two-sided `Θ_N(1)` dyadic window-averaged and pointwise 4D specific-heat bounds
     `(N² - 1) / (5184 N²) ≤ C_v^{4D} ≤ 4 * stage1CancelRate N` across weak coupling.

3. **Non-Abelian Periodic Cylinder Holonomy Calculus, Torellon–Collar Confinement Bridge, and
   Exponential Suppression of `'t Hooft` Vortex Twist Sectors (`axisPolyakovLoopC`,
   `torus2DSheetPlaquettes`, `wilsonExpectationC_axisPolyakovLoopC_eq_zero`,
   `spatialPolyakovLoop_timeShift_and_collarVariance_bridge`,
   `torus2D_holonomy_commutator_and_vortex_suppression`)**:
   - Establishes unbroken `ℤ_N` center symmetry `⟨axisPolyakovLoopC μ x⟩_β = 0` along all four
     spacetime axes `μ : Fin 4` and proves the exact non-Abelian periodic cylinder trace-conjugation
     inequality (canceling vertical transport lines by matrix trace cyclicity across periodic wrap),
     yielding `𝔼_β[‖P_i(τ) - P_i(0)‖²] ≤ 2 stage1CancelRate N (τ L_{i+1})² / β`.
   - Deduces the exact **Torellon–Collar Confinement Bridge**: whenever
     `HasSpatialCollarConditionalVarianceFloor N L (M 0) 0 ℓ β q` (`0 ≤ q < 1`) holds, every
     zero-slice spatial Polyakov loop (torellon) is quantitatively suppressed by
     `𝔼_β[‖P_i(0)‖²] ≤ stage1CancelRate N · (ℓ L_{i+1})² / ((1 - q) β)`, proving contrapositively
     why macroscopic spatial scaling `ℓ L_{i+1} ≳ √β` is required for uniform slab contraction
     whenever torellon fluctuations survive.
   - Evaluates the same cylinder recursion around a full 2D coordinate torus `Σ_{μν}` (`μ < ν`) to
     bound the fundamental-group holonomy commutator `‖γ_μ γ_ν γ_μ⁻¹ γ_ν⁻¹ - I_N‖_F²`, proving
     `O_N((L_μ L_ν)² / β)` asymptotic Abelianization and single-plane Peierls exponential
     suppression `≤ exp(stage1CancelRate N · L_μ L_ν - β δ / (2 N L_μ L_ν))` of non-trivial
     `'t Hooft` center-vortex twist events.

4. **Logarithmic-Schedule (`(m_k² ln β_k) / M_k → 0`) `A_1^{++}`-Certified Continuous-Time
   Continuum Mass-Gap Bridge
   (`exists_subseq_spIso_A1ppCertified_continuousTime_massGap_of_singleStep_and_logSchedule`)**:
   - Replaces the linear-in-`β_k` temporal torus growth schedule `(m_k² β_k) / M_k → 0` in the
     half-interval-free `spIsoTorus` 96-element `O_h × ℤ_2^{(C)}` (`A_1^{++}`)-certified
     continuous-time mass-gap construction by the exponentially weaker logarithmic weak-coupling
     schedule `(m_k² ln β_k) / M_k → 0`.
-/

@[expose] public section

namespace TruthMines.YangMills4DMassGap

open MeasureTheory Matrix Filter Topology
open scoped BigOperators

/-! ## Section 1: Exact Non-Abelian Comb-Gauge Reconstruction & Sub-Gaussian Small-Field Box
Concentration on 4D Periodic `SU(N)` Tori -/

private theorem zmod_val_add_one_eq_of_lt {n : ℕ} [NeZero n] {z : ZMod n}
    (h : z.val + 1 < n) : (z + 1).val = z.val + 1 := by
  have heq : z + 1 = ((z.val + 1 : ℕ) : ZMod n) := by
    rw [Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val]
  rw [heq, ZMod.val_natCast, Nat.mod_eq_of_lt h]

/-- Ordered `SU(N)` parallel transport along `k` consecutive links in spacetime direction
`μ : Fin 4` starting from site `x : Site4D L`. -/
def axisLineHolonomy {N : ℕ} {L : Fin 4 → ℕ}
    (μ : Fin 4) (x : Site4D L) (U : GaugeConfig N L) : ℕ → SUN N
  | 0 => 1
  | k + 1 =>
      axisLineHolonomy μ x U k *
        U (Function.update x μ (x μ + (k : ZMod (L μ))), μ)

private theorem axisLineHolonomy_gaugeTransform {N : ℕ} {L : Fin 4 → ℕ}
    (μ : Fin 4) (x : Site4D L) (γ : Site4D L → SUN N) (U : GaugeConfig N L) :
    ∀ k : ℕ,
      axisLineHolonomy μ x (gaugeTransform γ U) k =
        γ x * axisLineHolonomy μ x U k *
          (γ (Function.update x μ (x μ + (k : ZMod (L μ)))))⁻¹ := by
  intro k
  induction k with
  | zero =>
      simp [axisLineHolonomy]
  | succ m ih =>
      let ym : Site4D L := Function.update x μ (x μ + (m : ZMod (L μ)))
      have hshift : shiftSite ym μ =
          Function.update x μ (x μ + ((m + 1 : ℕ) : ZMod (L μ))) := by
        dsimp only [ym, shiftSite]
        rw [Function.update_self, Function.update_idem]
        congr 1
        push_cast
        ring
      change axisLineHolonomy μ x (gaugeTransform γ U) m * gaugeTransform γ U (ym, μ) = _
      rw [ih]
      change (γ x * axisLineHolonomy μ x U m * (γ ym)⁻¹) *
          (γ ym * U (ym, μ) * (γ (shiftSite ym μ))⁻¹) = _
      rw [hshift]
      change _ = γ x * (axisLineHolonomy μ x U m * U (ym, μ)) *
        (γ (Function.update x μ (x μ + ((m + 1 : ℕ) : ZMod (L μ)))))⁻¹
      group

private theorem continuous_axisLineHolonomy {N : ℕ} {L : Fin 4 → ℕ}
    (μ : Fin 4) (x : Site4D L) :
    ∀ k : ℕ, Continuous (fun U : GaugeConfig N L => axisLineHolonomy μ x U k)
  | 0 => continuous_const
  | k + 1 => (continuous_axisLineHolonomy μ x k).mul (continuous_apply _)

/-- Canonical comb spanning-tree parallel-transport gauge function `g_comb(U) : Site4D L → SUN N`
from the origin `0 : Site4D L` to every site `x : Site4D L` along the unique comb-tree path
`0 → (x_0, 0, 0, 0) → (x_0, x_1, 0, 0) → (x_0, x_1, x_2, 0) → (x_0, x_1, x_2, x_3)`. -/
def combGaugeMap {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (U : GaugeConfig N L) (x : Site4D L) : SUN N :=
  let s1 : Site4D L := Function.update (0 : Site4D L) 0 (x 0)
  let s2 : Site4D L := Function.update s1 1 (x 1)
  let s3 : Site4D L := Function.update s2 2 (x 2)
  axisLineHolonomy 0 (0 : Site4D L) U (x 0).val *
    axisLineHolonomy 1 s1 U (x 1).val *
    axisLineHolonomy 2 s2 U (x 2).val *
    axisLineHolonomy 3 s3 U (x 3).val

/-- Exact gauge-equivalent comb-fixed configuration `U^comb = gaugeTransform (combGaugeMap U) U`,
trivializing all `|Site4D L| - 1` spanning-tree links to `1 : SUN N` while preserving every
gauge-invariant observable and plaquette Frobenius defect identically. -/
def combGaugeFix {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (U : GaugeConfig N L) : GaugeConfig N L :=
  gaugeTransform (combGaugeMap U) U

private theorem continuous_combGaugeMap {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (x : Site4D L) : Continuous (fun U : GaugeConfig N L => combGaugeMap U x) := by
  unfold combGaugeMap
  exact (((continuous_axisLineHolonomy 0 0 (x 0).val).mul
    (continuous_axisLineHolonomy 1 _ (x 1).val)).mul
    (continuous_axisLineHolonomy 2 _ (x 2).val)).mul
    (continuous_axisLineHolonomy 3 _ (x 3).val)

private theorem continuous_combGaugeFix {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] :
    Continuous (combGaugeFix (N := N) (L := L)) := by
  refine continuous_pi fun e => ?_
  unfold combGaugeFix gaugeTransform
  exact ((continuous_combGaugeMap e.1).mul (continuous_apply e)).mul
    (continuous_combGaugeMap (shiftSite e.1 e.2)).inv

private theorem combGaugeMap_gaugeTransform {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (γ : Site4D L → SUN N) (U : GaugeConfig N L) (x : Site4D L) :
    combGaugeMap (gaugeTransform γ U) x = γ 0 * combGaugeMap U x * (γ x)⁻¹ := by
  let s1 : Site4D L := Function.update (0 : Site4D L) 0 (x 0)
  let s2 : Site4D L := Function.update s1 1 (x 1)
  let s3 : Site4D L := Function.update s2 2 (x 2)
  have he0 : Function.update (0 : Site4D L) 0 ((0 : Site4D L) 0 + ((x 0).val : ZMod (L 0))) = s1 := by
    change Function.update (0 : Site4D L) 0 (0 + ((x 0).val : ZMod (L 0))) = s1
    rw [zero_add, ZMod.natCast_zmod_val]
  have he1 : Function.update s1 1 (s1 1 + ((x 1).val : ZMod (L 1))) = s2 := by
    have h0 : s1 1 = 0 := by dsimp [s1]; rw [Function.update_of_ne (by decide)]; rfl
    rw [h0, zero_add, ZMod.natCast_zmod_val]
  have he2 : Function.update s2 2 (s2 2 + ((x 2).val : ZMod (L 2))) = s3 := by
    have h0 : s2 2 = 0 := by
      dsimp [s2, s1]
      rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide)]; rfl
    rw [h0, zero_add, ZMod.natCast_zmod_val]
  have he3 : Function.update s3 3 (s3 3 + ((x 3).val : ZMod (L 3))) = x := by
    have h0 : s3 3 = 0 := by
      dsimp [s3, s2, s1]
      rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide),
        Function.update_of_ne (by decide)]; rfl
    rw [h0, zero_add, ZMod.natCast_zmod_val]
    funext ν
    fin_cases ν <;> simp [s3, s2, s1]
  change axisLineHolonomy 0 0 (gaugeTransform γ U) (x 0).val *
      axisLineHolonomy 1 s1 (gaugeTransform γ U) (x 1).val *
      axisLineHolonomy 2 s2 (gaugeTransform γ U) (x 2).val *
      axisLineHolonomy 3 s3 (gaugeTransform γ U) (x 3).val = _
  rw [axisLineHolonomy_gaugeTransform 0 0 γ U (x 0).val,
    axisLineHolonomy_gaugeTransform 1 s1 γ U (x 1).val,
    axisLineHolonomy_gaugeTransform 2 s2 γ U (x 2).val,
    axisLineHolonomy_gaugeTransform 3 s3 γ U (x 3).val,
    he0, he1, he2, he3]
  change _ = γ 0 *
      (axisLineHolonomy 0 0 U (x 0).val *
        axisLineHolonomy 1 s1 U (x 1).val *
        axisLineHolonomy 2 s2 U (x 2).val *
        axisLineHolonomy 3 s3 U (x 3).val) * (γ x)⁻¹
  group

private theorem combGaugeMap_shiftSite_of_isCombTreeLink {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (U : GaugeConfig N L) {e : Link4D L} (he : isCombTreeLink e = true) :
    combGaugeMap U (shiftSite e.1 e.2) = combGaugeMap U e.1 * U e := by
  rcases e with ⟨x, μ⟩
  have htree := (isCombTreeLink_iff (x, μ)).mp he
  dsimp only at htree ⊢
  rcases htree with ⟨hlt_μ, hzero_gt⟩
  have hval_succ : (shiftSite x μ μ).val = (x μ).val + 1 := by
    dsimp [shiftSite]; rw [Function.update_self]; exact zmod_val_add_one_eq_of_lt hlt_μ
  have hμ_cases : μ = 0 ∨ μ = 1 ∨ μ = 2 ∨ μ = 3 := by fin_cases μ <;> decide
  rcases hμ_cases with rfl | rfl | rfl | rfl
  · have hx1 : (x 1).val = 0 := hzero_gt 1 (by decide)
    have hx2 : (x 2).val = 0 := hzero_gt 2 (by decide)
    have hx3 : (x 3).val = 0 := hzero_gt 3 (by decide)
    have hs1 : (shiftSite x 0 1).val = 0 := by
      dsimp [shiftSite]; rw [Function.update_of_ne (by decide)]; exact hx1
    have hs2 : (shiftSite x 0 2).val = 0 := by
      dsimp [shiftSite]; rw [Function.update_of_ne (by decide)]; exact hx2
    have hs3 : (shiftSite x 0 3).val = 0 := by
      dsimp [shiftSite]; rw [Function.update_of_ne (by decide)]; exact hx3
    have hupd_eq : Function.update (0 : Site4D L) 0 ((0 : Site4D L) 0 + ((x 0).val : ZMod (L 0))) = x := by
      change Function.update (0 : Site4D L) 0 (0 + ((x 0).val : ZMod (L 0))) = x
      rw [zero_add, ZMod.natCast_zmod_val]
      funext ν
      fin_cases ν
      · simp
      · simp [(ZMod.val_eq_zero (x 1)).mp hx1]
      · simp [(ZMod.val_eq_zero (x 2)).mp hx2]
      · simp [(ZMod.val_eq_zero (x 3)).mp hx3]
    unfold combGaugeMap; dsimp only
    rw [hval_succ, hs1, hs2, hs3, hx1, hx2, hx3]
    simp only [axisLineHolonomy, mul_one]
    rw [hupd_eq]
  · have hx2 : (x 2).val = 0 := hzero_gt 2 (by decide)
    have hx3 : (x 3).val = 0 := hzero_gt 3 (by decide)
    have hs0 : shiftSite x 1 0 = x 0 := by
      dsimp [shiftSite]; exact Function.update_of_ne (by decide) _ _
    have hs2 : (shiftSite x 1 2).val = 0 := by
      dsimp [shiftSite]; rw [Function.update_of_ne (by decide)]; exact hx2
    have hs3 : (shiftSite x 1 3).val = 0 := by
      dsimp [shiftSite]; rw [Function.update_of_ne (by decide)]; exact hx3
    let s1 : Site4D L := Function.update (0 : Site4D L) 0 (x 0)
    have hupd_eq : Function.update s1 1 (s1 1 + ((x 1).val : ZMod (L 1))) = x := by
      have h0 : s1 1 = 0 := by dsimp [s1]; rw [Function.update_of_ne (by decide)]; rfl
      rw [h0, zero_add, ZMod.natCast_zmod_val]
      funext ν
      fin_cases ν
      · simp [s1]
      · simp
      · simp [s1, (ZMod.val_eq_zero (x 2)).mp hx2]
      · simp [s1, (ZMod.val_eq_zero (x 3)).mp hx3]
    unfold combGaugeMap; dsimp only
    rw [hs0, hval_succ, hs2, hs3, hx2, hx3]
    simp only [axisLineHolonomy, mul_one]
    change axisLineHolonomy 0 0 U (x 0).val *
        (axisLineHolonomy 1 s1 U (x 1).val *
          U (Function.update s1 1 (s1 1 + ((x 1).val : ZMod (L 1))), 1)) =
      axisLineHolonomy 0 0 U (x 0).val * axisLineHolonomy 1 s1 U (x 1).val * U (x, 1)
    rw [hupd_eq, mul_assoc]
  · have hx3 : (x 3).val = 0 := hzero_gt 3 (by decide)
    have hs0 : shiftSite x 2 0 = x 0 := by
      dsimp [shiftSite]; exact Function.update_of_ne (by decide) _ _
    have hs1 : shiftSite x 2 1 = x 1 := by
      dsimp [shiftSite]; exact Function.update_of_ne (by decide) _ _
    have hs3 : (shiftSite x 2 3).val = 0 := by
      dsimp [shiftSite]; rw [Function.update_of_ne (by decide)]; exact hx3
    let s1 : Site4D L := Function.update (0 : Site4D L) 0 (x 0)
    let s2 : Site4D L := Function.update s1 1 (x 1)
    have hupd_eq : Function.update s2 2 (s2 2 + ((x 2).val : ZMod (L 2))) = x := by
      have h0 : s2 2 = 0 := by
        dsimp [s2, s1]
        rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide)]; rfl
      rw [h0, zero_add, ZMod.natCast_zmod_val]
      funext ν
      fin_cases ν
      · simp [s2, s1]
      · simp [s2]
      · simp
      · simp [s2, s1, (ZMod.val_eq_zero (x 3)).mp hx3]
    unfold combGaugeMap; dsimp only
    rw [hs0, hs1, hval_succ, hs3, hx3]
    simp only [axisLineHolonomy, mul_one]
    change axisLineHolonomy 0 0 U (x 0).val * axisLineHolonomy 1 s1 U (x 1).val *
        (axisLineHolonomy 2 s2 U (x 2).val *
          U (Function.update s2 2 (s2 2 + ((x 2).val : ZMod (L 2))), 2)) =
      axisLineHolonomy 0 0 U (x 0).val * axisLineHolonomy 1 s1 U (x 1).val *
        axisLineHolonomy 2 s2 U (x 2).val * U (x, 2)
    rw [hupd_eq]; group
  · have hs0 : shiftSite x 3 0 = x 0 := by
      dsimp [shiftSite]; exact Function.update_of_ne (by decide) _ _
    have hs1 : shiftSite x 3 1 = x 1 := by
      dsimp [shiftSite]; exact Function.update_of_ne (by decide) _ _
    have hs2 : shiftSite x 3 2 = x 2 := by
      dsimp [shiftSite]; exact Function.update_of_ne (by decide) _ _
    let s1 : Site4D L := Function.update (0 : Site4D L) 0 (x 0)
    let s2 : Site4D L := Function.update s1 1 (x 1)
    let s3 : Site4D L := Function.update s2 2 (x 2)
    have hupd_eq : Function.update s3 3 (s3 3 + ((x 3).val : ZMod (L 3))) = x := by
      have h0 : s3 3 = 0 := by
        dsimp [s3, s2, s1]
        rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide),
          Function.update_of_ne (by decide)]; rfl
      rw [h0, zero_add, ZMod.natCast_zmod_val]
      funext ν
      fin_cases ν <;> simp [s3, s2, s1]
    unfold combGaugeMap; dsimp only
    rw [hs0, hs1, hs2, hval_succ]
    simp only [axisLineHolonomy]
    change axisLineHolonomy 0 0 U (x 0).val * axisLineHolonomy 1 s1 U (x 1).val *
        axisLineHolonomy 2 s2 U (x 2).val *
        (axisLineHolonomy 3 s3 U (x 3).val *
          U (Function.update s3 3 (s3 3 + ((x 3).val : ZMod (L 3))), 3)) =
      axisLineHolonomy 0 0 U (x 0).val * axisLineHolonomy 1 s1 U (x 1).val *
        axisLineHolonomy 2 s2 U (x 2).val * axisLineHolonomy 3 s3 U (x 3).val * U (x, 3)
    rw [hupd_eq]; group

/-- **Structural Properties of Exact Comb-Gauge Fixing (`combGaugeFix`)**:
1. Exact gauge equivalence `combGaugeFix U = gaugeTransform (combGaugeMap U) U`, preserving
   `wilsonAction` and every plaquette Frobenius curvature `‖U_p - I_N‖_F²` identically;
2. Exact tree trivialization `combGaugeFix U e = 1` on all `|Site4D L| - 1` spanning-tree links
   (`isCombTreeLink e = true`) and idempotence under `combTreeProject`;
3. **Local-to-Global Origin Gauge Collapse**: every local `SU(N)` gauge transformation
   `γ : Site4D L → SUN N` acts on `combGaugeFix U` purely by rigid global conjugation
   `γ 0 * (·) * (γ 0)⁻¹` at the origin `0`, leaving `frobNormSq ((combGaugeFix U e).1 - 1)`
   strictly invariant under all local gauge transformations. -/
theorem combGaugeFix_properties {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (U : GaugeConfig N L) :
    combGaugeFix U = gaugeTransform (combGaugeMap U) U ∧
      (∀ β : ℝ, wilsonAction β (combGaugeFix U) = wilsonAction β U) ∧
      (∀ p : Plaquette4D L,
        frobNormSq ((plaquetteHolonomy (combGaugeFix U) p).1 - 1) =
          frobNormSq ((plaquetteHolonomy U p).1 - 1)) ∧
      (∀ e : Link4D L, isCombTreeLink e = true → combGaugeFix U e = 1) ∧
      combTreeProject (combGaugeFix U) = combGaugeFix U ∧
      (∀ (γ : Site4D L → SUN N) (e : Link4D L),
        combGaugeFix (gaugeTransform γ U) e =
          γ 0 * combGaugeFix U e * (γ 0)⁻¹ ∧
        frobNormSq ((combGaugeFix (gaugeTransform γ U) e).1 - 1) =
          frobNormSq ((combGaugeFix U e).1 - 1)) := by
  have htree : ∀ e : Link4D L, isCombTreeLink e = true → combGaugeFix U e = 1 := by
    intro e he
    unfold combGaugeFix gaugeTransform
    rw [combGaugeMap_shiftSite_of_isCombTreeLink U he]
    group
  refine ⟨rfl, fun β => wilsonAction_gaugeTransform β (combGaugeMap U) U, ?_, htree, ?_, ?_⟩
  · intro p
    unfold combGaugeFix
    rw [plaquetteHolonomy_gaugeTransform]
    let g0 : SUN N := combGaugeMap U p.1.1
    have hgU : g0.1 ∈ Matrix.unitaryGroup (Fin N) ℂ :=
      (Matrix.mem_specialUnitaryGroup_iff.mp g0.2).1
    have hginvU : (g0⁻¹).1 ∈ Matrix.unitaryGroup (Fin N) ℂ :=
      (Matrix.mem_specialUnitaryGroup_iff.mp (g0⁻¹).2).1
    have hconj : (g0 * plaquetteHolonomy U p * g0⁻¹).1 - 1 =
        g0.1 * ((plaquetteHolonomy U p).1 - 1) * (g0⁻¹).1 := by
      have hmul : g0.1 * (g0⁻¹).1 = 1 := congrArg Subtype.val (mul_inv_cancel g0)
      change g0.1 * (plaquetteHolonomy U p).1 * (g0⁻¹).1 - 1 = _
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hmul]
    rw [hconj, frobNormSq_mul_unitary_right _ hginvU, frobNormSq_unitary_mul_left hgU]
  · funext e
    unfold combTreeProject
    by_cases he : isCombTreeLink e = true
    · simp [he, htree e he]
    · simp [he]
  · intro γ e
    have hcollapse : combGaugeFix (gaugeTransform γ U) e =
        γ 0 * combGaugeFix U e * (γ 0)⁻¹ := by
      change combGaugeMap (gaugeTransform γ U) e.1 *
          (γ e.1 * U e * (γ (shiftSite e.1 e.2))⁻¹) *
          (combGaugeMap (gaugeTransform γ U) (shiftSite e.1 e.2))⁻¹ =
        γ 0 * (combGaugeMap U e.1 * U e * (combGaugeMap U (shiftSite e.1 e.2))⁻¹) * (γ 0)⁻¹
      rw [combGaugeMap_gaugeTransform γ U e.1,
        combGaugeMap_gaugeTransform γ U (shiftSite e.1 e.2)]
      group
    refine ⟨hcollapse, ?_⟩
    rw [hcollapse]
    let g0 : SUN N := γ 0
    have hgU : g0.1 ∈ Matrix.unitaryGroup (Fin N) ℂ :=
      (Matrix.mem_specialUnitaryGroup_iff.mp g0.2).1
    have hginvU : (g0⁻¹).1 ∈ Matrix.unitaryGroup (Fin N) ℂ :=
      (Matrix.mem_specialUnitaryGroup_iff.mp (g0⁻¹).2).1
    have hconj : (g0 * combGaugeFix U e * g0⁻¹).1 - 1 =
        g0.1 * ((combGaugeFix U e).1 - 1) * (g0⁻¹).1 := by
      have hmul : g0.1 * (g0⁻¹).1 = 1 := congrArg Subtype.val (mul_inv_cancel g0)
      change g0.1 * (combGaugeFix U e).1 * (g0⁻¹).1 - 1 = _
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hmul]
    rw [hconj, frobNormSq_mul_unitary_right _ hginvU, frobNormSq_unitary_mul_left hgU]

/-- Canonical spatial-descent plaquette sheet `Γ_comb(e)` reconstructing `combGaugeFix U e` for any
non-wrapping link `e = (x, μ)` (`(x μ).val + 1 < L μ`) by descending along coordinate axes
`3 → 2 → 1` (`ν > μ`) down to the comb spanning tree. -/
def combSheetPlaquettes {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] (e : Link4D L) :
    Finset (Plaquette4D L) :=
  let x := e.1
  let μ := e.2
  let x2 : Site4D L := Function.update x 3 0
  let x1 : Site4D L := Function.update x2 2 0
  (if h3 : μ < 3 then
    (Finset.range (x 3).val).image
      (fun k : ℕ => (⟨(Function.update x 3 (k : ZMod (L 3)), μ, 3), h3⟩ : Plaquette4D L))
   else ∅) ∪
  (if h2 : μ < 2 then
    (Finset.range (x 2).val).image
      (fun k : ℕ => (⟨(Function.update x2 2 (k : ZMod (L 2)), μ, 2), h2⟩ : Plaquette4D L))
   else ∅) ∪
  (if h1 : μ < 1 then
    (Finset.range (x 1).val).image
      (fun k : ℕ => (⟨(Function.update x1 1 (k : ZMod (L 1)), μ, 1), h1⟩ : Plaquette4D L))
   else ∅)

/-- Predicate asserting that link `e = (x, μ)` has both endpoints `x` and `shiftSite x μ` inside
the 4D spacetime box `Λ_R = { y : Site4D L | ∀ ν, (y ν).val ≤ R ν }`. -/
def isInteriorBoxLink {L : Fin 4 → ℕ} (R : Fin 4 → ℕ) (e : Link4D L) : Prop :=
  (∀ ν : Fin 4, (e.1 ν).val ≤ R ν) ∧ (e.1 e.2).val < R e.2

private theorem sqrt_frobNormSq_mul_sub_one_le {N : ℕ} (A B : SUN N) :
    Real.sqrt (frobNormSq ((A * B).1 - 1)) ≤
      Real.sqrt (frobNormSq (A.1 - 1)) + Real.sqrt (frobNormSq (B.1 - 1)) := by
  have hB : B.1 ∈ Matrix.unitaryGroup (Fin N) ℂ :=
    (Matrix.mem_specialUnitaryGroup_iff.mp B.2).1
  have hsplit : (A * B).1 - 1 = (A.1 - 1) * B.1 + (B.1 - 1) := by
    change A.1 * B.1 - 1 = _
    rw [Matrix.sub_mul, Matrix.one_mul]
    abel
  rw [hsplit]
  calc Real.sqrt (frobNormSq ((A.1 - 1) * B.1 + (B.1 - 1)))
      ≤ Real.sqrt (frobNormSq ((A.1 - 1) * B.1)) + Real.sqrt (frobNormSq (B.1 - 1)) :=
        sqrt_frobNormSq_add_le _ _
    _ = Real.sqrt (frobNormSq (A.1 - 1)) + Real.sqrt (frobNormSq (B.1 - 1)) := by
        rw [frobNormSq_mul_unitary_right _ hB]

private theorem combSheet_stage_injOn {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (z : Site4D L) {μ ν : Fin 4} (hμν : μ < ν) {m : ℕ} (hm : m < L ν) :
    Set.InjOn
      (fun k : ℕ => (⟨(Function.update z ν (k : ZMod (L ν)), μ, ν), hμν⟩ : Plaquette4D L))
      ↑(Finset.range m) := by
  intro k₁ hk₁ k₂ hk₂ heq
  have hk₁_lt : k₁ < L ν := lt_trans (Finset.mem_range.mp hk₁) hm
  have hk₂_lt : k₂ < L ν := lt_trans (Finset.mem_range.mp hk₂) hm
  have hsite : Function.update z ν (k₁ : ZMod (L ν)) = Function.update z ν (k₂ : ZMod (L ν)) :=
    congrArg (fun p : Plaquette4D L => p.1.1) heq
  have hcoord : (k₁ : ZMod (L ν)) = (k₂ : ZMod (L ν)) := by
    have h := congrFun hsite ν
    simpa only [Function.update_self] using h
  have hval := congrArg ZMod.val hcoord
  rwa [ZMod.val_natCast_of_lt hk₁_lt, ZMod.val_natCast_of_lt hk₂_lt] at hval

private theorem mul_inv_eq_iff_inv_mul {G : Type*} [Group G] {w a b : G}
    (h : w = a * b⁻¹) : b = w⁻¹ * a := by
  rw [h]; group

private theorem combDescent_stage {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (U : GaugeConfig N L) (z : Site4D L) {μ ν : Fin 4} (hμν : μ < ν)
    (hzero_gt : ∀ ρ : Fin 4, ν < ρ → (z ρ).val = 0) :
    ∀ {m : ℕ}, m < L ν →
      Real.sqrt (frobNormSq ((combGaugeFix U (Function.update z ν (m : ZMod (L ν)), μ)).1 - 1)) ≤
        Real.sqrt (frobNormSq ((combGaugeFix U (Function.update z ν 0, μ)).1 - 1)) +
          ∑ k ∈ Finset.range m,
            Real.sqrt (frobNormSq
              ((plaquetteHolonomy U ⟨(Function.update z ν (k : ZMod (L ν)), μ, ν), hμν⟩).1 - 1)) := by
  intro m hm
  induction m with
  | zero =>
      simp
  | succ k ih =>
      have hk_lt : k < L ν := Nat.lt_of_succ_lt hm
      let yk : Site4D L := Function.update z ν (k : ZMod (L ν))
      let yk1 : Site4D L := Function.update z ν ((k + 1 : ℕ) : ZMod (L ν))
      let pk : Plaquette4D L := ⟨(yk, μ, ν), hμν⟩
      have hshift_yk : shiftSite yk ν = yk1 := by
        dsimp only [yk, yk1, shiftSite]
        rw [Function.update_self, Function.update_idem]
        congr 1; push_cast; rfl
      have hyk_val : (yk ν).val + 1 < L ν := by
        dsimp only [yk]
        rw [Function.update_self, ZMod.val_natCast_of_lt hk_lt]
        exact hm
      have htree_left : isCombTreeLink (yk, ν) = true := by
        rw [isCombTreeLink_iff]
        refine ⟨hyk_val, fun ρ hρ => ?_⟩
        dsimp only [yk]
        rw [Function.update_of_ne (ne_of_gt hρ)]
        exact hzero_gt ρ hρ
      have htree_right : isCombTreeLink (shiftSite yk μ, ν) = true := by
        rw [isCombTreeLink_iff]
        refine ⟨?_, fun ρ hρ => ?_⟩
        · dsimp only [shiftSite]
          rw [Function.update_of_ne (Ne.symm (ne_of_lt hμν))]
          exact hyk_val
        · dsimp only [shiftSite, yk]
          rw [Function.update_of_ne (ne_of_gt (lt_trans hμν hρ)),
            Function.update_of_ne (ne_of_gt hρ)]
          exact hzero_gt ρ hρ
      have hprops := combGaugeFix_properties U
      have hV_left : combGaugeFix U (yk, ν) = 1 := hprops.2.2.2.1 _ htree_left
      have hV_right : combGaugeFix U (shiftSite yk μ, ν) = 1 := hprops.2.2.2.1 _ htree_right
      have hplaq_eq :
          plaquetteHolonomy (combGaugeFix U) pk =
            combGaugeFix U (yk, μ) * (combGaugeFix U (yk1, μ))⁻¹ := by
        unfold plaquetteHolonomy
        dsimp only [pk]
        rw [hV_right, hV_left, hshift_yk, mul_one, inv_one, mul_one]
      have hV_step :
          combGaugeFix U (yk1, μ) =
            (plaquetteHolonomy (combGaugeFix U) pk)⁻¹ * combGaugeFix U (yk, μ) :=
        mul_inv_eq_iff_inv_mul hplaq_eq
      have hstep_tri :
          Real.sqrt (frobNormSq ((combGaugeFix U (yk1, μ)).1 - 1)) ≤
            Real.sqrt (frobNormSq ((combGaugeFix U (yk, μ)).1 - 1)) +
              Real.sqrt (frobNormSq ((plaquetteHolonomy U pk).1 - 1)) := by
        rw [hV_step]
        calc Real.sqrt (frobNormSq
              (((plaquetteHolonomy (combGaugeFix U) pk)⁻¹ * combGaugeFix U (yk, μ)).1 - 1))
            ≤ Real.sqrt (frobNormSq (((plaquetteHolonomy (combGaugeFix U) pk)⁻¹).1 - 1)) +
                Real.sqrt (frobNormSq ((combGaugeFix U (yk, μ)).1 - 1)) :=
              sqrt_frobNormSq_mul_sub_one_le _ _
          _ = Real.sqrt (frobNormSq ((combGaugeFix U (yk, μ)).1 - 1)) +
                Real.sqrt (frobNormSq ((plaquetteHolonomy U pk).1 - 1)) := by
              rw [frobNormSq_inv_sub_one (plaquetteHolonomy (combGaugeFix U) pk),
                hprops.2.2.1 pk, add_comm]
      rw [Finset.sum_range_succ]
      have hih := ih hk_lt
      dsimp only [yk, yk1, pk] at hstep_tri
      linarith [hstep_tri, hih]

private theorem fin4_cases (ν : Fin 4) : ν = 0 ∨ ν = 1 ∨ ν = 2 ∨ ν = 3 := by
  fin_cases ν <;> decide

/-- **Deterministic Non-Abelian Comb-Sheet Stokes Bound on `combGaugeFix`**:
For every non-wrapping link `e = (x, μ)` (`(x μ).val + 1 < L μ`), the spatial-descent plaquette
sheet `combSheetPlaquettes e` has exact cardinality `∑_{ν > μ} (x ν).val ≤ (x 1).val + (x 2).val +
(x 3).val` (independent of `x 0` and of the 4D torus dimensions `L`) and bounds the comb-gauge link
deviation deterministically by
`‖combGaugeFix U e - I_N‖_F² ≤ |Γ_comb(e)| ∑_{p ∈ Γ_comb(e)} ‖U_p - I_N‖_F²`. -/
theorem frobNormSq_combGaugeFix_sub_one_le_combSheet {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (U : GaugeConfig N L) {e : Link4D L} (he : (e.1 e.2).val + 1 < L e.2) :
    (combSheetPlaquettes e).card =
        (∑ ν ∈ Finset.univ.filter (fun ν : Fin 4 => e.2 < ν), (e.1 ν).val) ∧
      (combSheetPlaquettes e).card ≤ (e.1 1).val + (e.1 2).val + (e.1 3).val ∧
      frobNormSq ((combGaugeFix U e).1 - 1) ≤
        ((combSheetPlaquettes e).card : ℝ) *
          ∑ p ∈ combSheetPlaquettes e, frobNormSq ((plaquetteHolonomy U p).1 - 1) := by
  rcases e with ⟨x, μ⟩
  dsimp only at he ⊢
  let x2 : Site4D L := Function.update x 3 0
  let x1 : Site4D L := Function.update x2 2 0
  let x0 : Site4D L := Function.update x1 1 0
  let S3 : Finset (Plaquette4D L) :=
    if h3 : μ < 3 then
      (Finset.range (x 3).val).image
        (fun k : ℕ => (⟨(Function.update x 3 (k : ZMod (L 3)), μ, 3), h3⟩ : Plaquette4D L))
    else ∅
  let S2 : Finset (Plaquette4D L) :=
    if h2 : μ < 2 then
      (Finset.range (x 2).val).image
        (fun k : ℕ => (⟨(Function.update x2 2 (k : ZMod (L 2)), μ, 2), h2⟩ : Plaquette4D L))
    else ∅
  let S1 : Finset (Plaquette4D L) :=
    if h1 : μ < 1 then
      (Finset.range (x 1).val).image
        (fun k : ℕ => (⟨(Function.update x1 1 (k : ZMod (L 1)), μ, 1), h1⟩ : Plaquette4D L))
    else ∅
  have hS3_dir : ∀ p ∈ S3, p.1.2.2 = 3 := by
    intro p hp; dsimp only [S3] at hp
    split_ifs at hp with h3
    · rcases Finset.mem_image.mp hp with ⟨_, _, rfl⟩; rfl
    · exact (Finset.notMem_empty p hp).elim
  have hS2_dir : ∀ p ∈ S2, p.1.2.2 = 2 := by
    intro p hp; dsimp only [S2] at hp
    split_ifs at hp with h2
    · rcases Finset.mem_image.mp hp with ⟨_, _, rfl⟩; rfl
    · exact (Finset.notMem_empty p hp).elim
  have hS1_dir : ∀ p ∈ S1, p.1.2.2 = 1 := by
    intro p hp; dsimp only [S1] at hp
    split_ifs at hp with h1
    · rcases Finset.mem_image.mp hp with ⟨_, _, rfl⟩; rfl
    · exact (Finset.notMem_empty p hp).elim
  have hdisj32 : Disjoint S3 S2 := Finset.disjoint_left.mpr fun p hp3 hp2 => by
    have h := (hS3_dir p hp3).symm.trans (hS2_dir p hp2); exact absurd h (by decide)
  have hdisj32_1 : Disjoint (S3 ∪ S2) S1 := Finset.disjoint_left.mpr fun p hp32 hp1 => by
    rcases Finset.mem_union.mp hp32 with hp3 | hp2
    · have h := (hS3_dir p hp3).symm.trans (hS1_dir p hp1); exact absurd h (by decide)
    · have h := (hS2_dir p hp2).symm.trans (hS1_dir p hp1); exact absurd h (by decide)
  have hcard3 : S3.card = if μ < 3 then (x 3).val else 0 := by
    dsimp only [S3]
    split_ifs with h3
    · rw [Finset.card_image_of_injOn (combSheet_stage_injOn x h3 (x 3).val_lt), Finset.card_range]
    · rfl
  have hcard2 : S2.card = if μ < 2 then (x 2).val else 0 := by
    dsimp only [S2]
    split_ifs with h2
    · rw [Finset.card_image_of_injOn (combSheet_stage_injOn x2 h2 (x 2).val_lt), Finset.card_range]
    · rfl
  have hcard1 : S1.card = if μ < 1 then (x 1).val else 0 := by
    dsimp only [S1]
    split_ifs with h1
    · rw [Finset.card_image_of_injOn (combSheet_stage_injOn x1 h1 (x 1).val_lt), Finset.card_range]
    · rfl
  have hsheet_eq : combSheetPlaquettes (x, μ) = (S3 ∪ S2) ∪ S1 := rfl
  have hcard_tot : (combSheetPlaquettes (x, μ)).card =
      (if μ < 3 then (x 3).val else 0) +
        (if μ < 2 then (x 2).val else 0) +
        (if μ < 1 then (x 1).val else 0) := by
    rw [hsheet_eq, Finset.card_union_of_disjoint hdisj32_1,
      Finset.card_union_of_disjoint hdisj32, hcard3, hcard2, hcard1]
  have hcard_filt :
      (combSheetPlaquettes (x, μ)).card =
        ∑ ν ∈ Finset.univ.filter (fun ν : Fin 4 => μ < ν), (x ν).val := by
    rw [hcard_tot]
    fin_cases μ <;>
      simp [Fin.sum_univ_four, Finset.sum_filter] <;> omega
  have hcard_le : (combSheetPlaquettes (x, μ)).card ≤ (x 1).val + (x 2).val + (x 3).val := by
    rw [hcard_tot]
    split_ifs <;> omega
  refine ⟨hcard_filt, hcard_le, ?_⟩
  let g : Plaquette4D L → ℝ := fun p =>
    Real.sqrt (frobNormSq ((plaquetteHolonomy U p).1 - 1))
  have hsqrt_le_sum :
      Real.sqrt (frobNormSq ((combGaugeFix U (x, μ)).1 - 1)) ≤
        ∑ p ∈ combSheetPlaquettes (x, μ), g p := by
    rw [hsheet_eq, Finset.sum_union hdisj32_1, Finset.sum_union hdisj32]
    have hprops := combGaugeFix_properties U
    -- Stage 3 bound
    have hst3 :
        Real.sqrt (frobNormSq ((combGaugeFix U (x, μ)).1 - 1)) ≤
          (if μ < 3 then Real.sqrt (frobNormSq ((combGaugeFix U (x2, μ)).1 - 1)) else 0) +
            ∑ p ∈ S3, g p := by
      dsimp only [S3]
      split_ifs with h3
      · rw [Finset.sum_image (combSheet_stage_injOn x h3 (x 3).val_lt)]
        have hup : Function.update x 3 (((x 3).val : ℕ) : ZMod (L 3)) = x := by
          rw [ZMod.natCast_zmod_val]; exact Function.update_eq_self 3 x
        have hd := combDescent_stage U x h3
          (fun ρ hρ => by rcases fin4_cases ρ with rfl | rfl | rfl | rfl <;> exact absurd hρ (by decide))
          (x 3).val_lt
        rwa [hup] at hd
      · have hμ3 : μ = 3 := by
          rcases fin4_cases μ with rfl | rfl | rfl | rfl
          · exact (h3 (by decide)).elim
          · exact (h3 (by decide)).elim
          · exact (h3 (by decide)).elim
          · rfl
        subst hμ3
        have htree3 : isCombTreeLink (x, 3) = true := by
          rw [isCombTreeLink_iff]
          refine ⟨he, fun ρ hρ => ?_⟩
          dsimp only at hρ
          rcases fin4_cases ρ with rfl | rfl | rfl | rfl <;> exact absurd hρ (by decide)
        rw [hprops.2.2.2.1 (x, 3) htree3]; simp [frobNormSq]
    -- Stage 2 bound
    have hst2 :
        (if μ < 3 then Real.sqrt (frobNormSq ((combGaugeFix U (x2, μ)).1 - 1)) else 0) ≤
          (if μ < 2 then Real.sqrt (frobNormSq ((combGaugeFix U (x1, μ)).1 - 1)) else 0) +
            ∑ p ∈ S2, g p := by
      dsimp only [S2]
      split_ifs with h3 h2 h2
      · rw [Finset.sum_image (combSheet_stage_injOn x2 h2 (x 2).val_lt)]
        have hx2_2 : x2 2 = x 2 := by dsimp [x2]; exact Function.update_of_ne (by decide) _ _
        have hup : Function.update x2 2 (((x 2).val : ℕ) : ZMod (L 2)) = x2 := by
          rw [← hx2_2, ZMod.natCast_zmod_val]; exact Function.update_eq_self 2 x2
        have hz_gt : ∀ ρ : Fin 4, 2 < ρ → (x2 ρ).val = 0 := by
          intro ρ hρ
          rcases fin4_cases ρ with rfl | rfl | rfl | rfl
          · exact absurd hρ (by decide)
          · exact absurd hρ (by decide)
          · exact absurd hρ (by decide)
          · dsimp [x2]; simp
        have hd := combDescent_stage U x2 h2 hz_gt (x 2).val_lt
        rwa [hup] at hd
      · have hμ2 : μ = 2 := by
          rcases fin4_cases μ with rfl | rfl | rfl | rfl
          · exact (h2 (by decide)).elim
          · exact (h2 (by decide)).elim
          · rfl
          · exact absurd h3 (by decide)
        subst hμ2
        have htree2 : isCombTreeLink (x2, 2) = true := by
          rw [isCombTreeLink_iff]
          refine ⟨?_, fun ρ hρ => ?_⟩
          · dsimp [x2]; rw [Function.update_of_ne (by decide)]; exact he
          · dsimp only at hρ
            rcases fin4_cases ρ with rfl | rfl | rfl | rfl
            · exact absurd hρ (by decide)
            · exact absurd hρ (by decide)
            · exact absurd hρ (by decide)
            · dsimp [x2]; simp
        rw [hprops.2.2.2.1 (x2, 2) htree2]; simp [frobNormSq]
      · exact absurd (lt_trans h2 (by decide : (2 : Fin 4) < 3)) h3
      · simp
    -- Stage 1 bound
    have hst1 :
        (if μ < 2 then Real.sqrt (frobNormSq ((combGaugeFix U (x1, μ)).1 - 1)) else 0) ≤
          ∑ p ∈ S1, g p := by
      dsimp only [S1]
      split_ifs with h2 h1 h1
      · rw [Finset.sum_image (combSheet_stage_injOn x1 h1 (x 1).val_lt)]
        have hx1_1 : x1 1 = x 1 := by
          dsimp [x1, x2]
          rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide)]
        have hup : Function.update x1 1 (((x 1).val : ℕ) : ZMod (L 1)) = x1 := by
          rw [← hx1_1, ZMod.natCast_zmod_val]; exact Function.update_eq_self 1 x1
        have hz_gt : ∀ ρ : Fin 4, 1 < ρ → (x1 ρ).val = 0 := by
          intro ρ hρ
          rcases fin4_cases ρ with rfl | rfl | rfl | rfl
          · exact absurd hρ (by decide)
          · exact absurd hρ (by decide)
          · dsimp [x1]; simp
          · dsimp [x1, x2]; rw [Function.update_of_ne (by decide)]; simp
        have hμ0 : μ = 0 := by
          rcases fin4_cases μ with rfl | rfl | rfl | rfl
          · rfl
          · exact absurd h1 (by decide)
          · exact absurd h1 (by decide)
          · exact absurd h1 (by decide)
        have htree0 : isCombTreeLink (x0, μ) = true := by
          subst hμ0
          rw [isCombTreeLink_iff]
          refine ⟨?_, fun ρ hρ => ?_⟩
          · dsimp [x0, x1, x2]
            rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide),
              Function.update_of_ne (by decide)]
            exact he
          · dsimp only at hρ
            rcases fin4_cases ρ with rfl | rfl | rfl | rfl
            · exact absurd hρ (by decide)
            · dsimp [x0]; simp
            · dsimp [x0, x1]; rw [Function.update_of_ne (by decide)]; simp
            · dsimp [x0, x1, x2]
              rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide)]; simp
        have hd := combDescent_stage U x1 h1 hz_gt (x 1).val_lt
        rw [hup] at hd
        have hbot : Real.sqrt (frobNormSq ((combGaugeFix U (x0, μ)).1 - 1)) = 0 := by
          rw [hprops.2.2.2.1 (x0, μ) htree0]; simp [frobNormSq]
        change _ ≤ Real.sqrt (frobNormSq ((combGaugeFix U (x0, μ)).1 - 1)) + _ at hd
        rw [hbot, zero_add] at hd
        exact hd
      · have hμ1 : μ = 1 := by
          rcases fin4_cases μ with rfl | rfl | rfl | rfl
          · exact (h1 (by decide)).elim
          · rfl
          · exact absurd h2 (by decide)
          · exact absurd h2 (by decide)
        subst hμ1
        have htree1 : isCombTreeLink (x1, 1) = true := by
          rw [isCombTreeLink_iff]
          refine ⟨?_, fun ρ hρ => ?_⟩
          · dsimp [x1, x2]
            rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide)]
            exact he
          · dsimp only at hρ
            rcases fin4_cases ρ with rfl | rfl | rfl | rfl
            · exact absurd hρ (by decide)
            · exact absurd hρ (by decide)
            · dsimp [x1]; simp
            · dsimp [x1, x2]; rw [Function.update_of_ne (by decide)]; simp
        rw [hprops.2.2.2.1 (x1, 1) htree1]; simp [frobNormSq]
      · exact absurd (lt_trans h1 (by decide : (1 : Fin 4) < 2)) h2
      · simp
    linarith
  have hsq :
      frobNormSq ((combGaugeFix U (x, μ)).1 - 1) ≤
        (∑ p ∈ combSheetPlaquettes (x, μ), (1 : ℝ) * g p) ^ 2 := by
    have hnn := frobNormSq_nonneg ((combGaugeFix U (x, μ)).1 - 1)
    simpa only [one_mul, Real.sq_sqrt hnn] using
      pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le_sum 2
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (combSheetPlaquettes (x, μ))
    (fun _ => (1 : ℝ)) g
  have h1_sum : (∑ _p ∈ combSheetPlaquettes (x, μ), (1 : ℝ) ^ 2) =
      ((combSheetPlaquettes (x, μ)).card : ℝ) := by simp
  have hg_sum : (∑ p ∈ combSheetPlaquettes (x, μ), (g p) ^ 2) =
      ∑ p ∈ combSheetPlaquettes (x, μ), frobNormSq ((plaquetteHolonomy U p).1 - 1) :=
    Finset.sum_congr rfl fun p _ => Real.sq_sqrt (frobNormSq_nonneg _)
  rw [h1_sum, hg_sum] at hcs
  exact le_trans hsq hcs

/-- **Weak-Coupling (`β → ∞`) Comb-Gauge Small-Field Concentration on 4D Periodic `SU(N)` Tori**:
On every even 4D periodic torus `L μ = 2 * M μ` (`∀ μ, 2 ≤ M μ`), `N ≥ 2`, and `1 ≤ β` satisfying
the spatial logarithmic extent condition `∀ i : Fin 3, Real.log β ≤ (L i.succ : ℝ)` (with **zero**
temporal `Real.log β ≤ L 0` requirement):
1. **Pointwise `O_N(D_sp² / β)` Link Variance Decay**: every non-wrapping link `e = (x, μ)`
   (`(x μ).val + 1 < L μ`) satisfies
   `𝔼_β[‖combGaugeFix U e - I_N‖_F²] ≤ 2 N · stage1CancelRate N · ((x 1).val + (x 2).val + (x 3).val)² / β`;
2. **Simultaneous Sub-Gaussian Small-Field Concentration Across Arbitrary 4D Spacetime Boxes**:
   for every 4D box `R : Fin 4 → ℕ` (`∀ μ, R μ < L μ`) with `1 ≤ R_sp := R 1 + R 2 + R 3` and every
   threshold `0 < ε`,
   `wilsonProb N L β { U | ∃ e, isInteriorBoxLink R e ∧ ε ≤ frobNormSq ((combGaugeFix U e).1 - 1) } ≤
     4 * (∏ μ : Fin 4, ((R μ + 1 : ℕ) : ℝ)) *
       Real.exp ((stage1CancelRate N / 6) * (R_sp : ℝ) - (β * ε) / (12 * (N : ℝ) * (R_sp : ℝ)))`,
   uniformly in the ambient 4D torus dimensions `L 0, L 1, L 2, L 3`. -/
theorem combGaugeFix_weakCoupling_smallField_box_concentration {N : ℕ} (hN : 2 ≤ N)
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {M : Fin 4 → ℕ}
    (heven : ∀ μ : Fin 4, L μ = 2 * M μ) (hM2 : ∀ μ : Fin 4, 2 ≤ M μ)
    {β : ℝ} (hβ : 1 ≤ β) (hlogLs : ∀ i : Fin 3, Real.log β ≤ (L i.succ : ℝ)) :
    (∀ (e : Link4D L), (e.1 e.2).val + 1 < L e.2 →
      wilsonExpectation N L β (fun U => frobNormSq ((combGaugeFix U e).1 - 1)) ≤
        (2 * (N : ℝ) * stage1CancelRate N *
          (((e.1 1).val + (e.1 2).val + (e.1 3).val : ℕ) : ℝ) ^ 2) / β) ∧
      (∀ (R : Fin 4 → ℕ), (∀ μ : Fin 4, R μ < L μ) →
        1 ≤ R 1 + R 2 + R 3 →
        ∀ {ε : ℝ}, 0 < ε →
          wilsonProb N L β
              { U : GaugeConfig N L |
                ∃ e : Link4D L, isInteriorBoxLink R e ∧
                  ε ≤ frobNormSq ((combGaugeFix U e).1 - 1) } ≤
            4 * (∏ μ : Fin 4, ((R μ + 1 : ℕ) : ℝ)) *
              Real.exp ((stage1CancelRate N / 6) * ((R 1 + R 2 + R 3 : ℕ) : ℝ) -
                (β * ε) / (12 * (N : ℝ) * ((R 1 + R 2 + R 3 : ℕ) : ℝ)))) := by
  have hN1 : 1 ≤ N := by omega
  have hβ_pos : 0 < β := lt_of_lt_of_le zero_lt_one hβ
  have hNr_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hZ_pos : 0 < partitionFunction N L β := partitionFunction_pos N L β
  have hcont_frob : ∀ e : Link4D L,
      Continuous (fun U : GaugeConfig N L => frobNormSq ((combGaugeFix U e).1 - 1)) := by
    intro e
    unfold frobNormSq
    refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
    exact (((continuous_apply j).comp ((continuous_apply i).comp
      (((continuous_apply e).comp continuous_combGaugeFix).subtype_val.sub
        continuous_const))).norm).pow 2
  have hcont_plaqFrob : ∀ p : Plaquette4D L,
      Continuous (fun U : GaugeConfig N L => frobNormSq ((plaquetteHolonomy U p).1 - 1)) := by
    intro p
    have hpt : (fun U : GaugeConfig N L => frobNormSq ((plaquetteHolonomy U p).1 - 1)) =
        fun U => 2 * (N : ℝ) * (1 - (plaquetteHolonomy U p).1.trace.re / (N : ℝ)) := by
      funext U
      have h := plaquetteDefect_eq_frobNormSq_div hN1 (plaquetteHolonomy U p)
      have hne : (2 * (N : ℝ)) ≠ 0 := by positivity
      linarith [(div_eq_iff hne).mp h.symm]
    rw [hpt]
    exact continuous_const.mul (continuous_const.sub
      ((Complex.continuous_re.comp
        (((continuous_plaquetteHolonomy p).subtype_val).matrix_trace)).div_const _))
  refine ⟨?_, ?_⟩
  · intro e he
    rcases frobNormSq_combGaugeFix_sub_one_le_combSheet (N := N) (e := e) (U := fun _ => 1) he with
      ⟨_, hcard_le, _⟩
    let Γ := combSheetPlaquettes e
    have hcard_r : (Γ.card : ℝ) ≤ (((e.1 1).val + (e.1 2).val + (e.1 3).val : ℕ) : ℝ) := by
      exact_mod_cast hcard_le
    have hmono :
        wilsonExpectation N L β (fun U => frobNormSq ((combGaugeFix U e).1 - 1)) ≤
          wilsonExpectation N L β
            (fun U => (Γ.card : ℝ) * ∑ p ∈ Γ, frobNormSq ((plaquetteHolonomy U p).1 - 1)) := by
      unfold wilsonExpectation
      refine div_le_div_of_nonneg_right ?_ (le_of_lt hZ_pos)
      refine integral_mono
        (((hcont_frob e).mul (continuous_boltzmannWeight β)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))
        (((continuous_const.mul (continuous_finsetSum Γ fun p _ => hcont_plaqFrob p)).mul
          (continuous_boltzmannWeight β)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))
        fun U => mul_le_mul_of_nonneg_right
          (frobNormSq_combGaugeFix_sub_one_le_combSheet U he).2.2
          (le_of_lt (boltzmannWeight_pos β U))
    have hlin :
        wilsonExpectation N L β
            (fun U => (Γ.card : ℝ) * ∑ p ∈ Γ, frobNormSq ((plaquetteHolonomy U p).1 - 1)) =
          (Γ.card : ℝ) * ∑ p ∈ Γ,
            wilsonExpectation N L β (fun U => frobNormSq ((plaquetteHolonomy U p).1 - 1)) := by
      unfold wilsonExpectation
      have hpt :
          (fun U : GaugeConfig N L =>
            ((Γ.card : ℝ) * ∑ p ∈ Γ, frobNormSq ((plaquetteHolonomy U p).1 - 1)) *
              boltzmannWeight β U) =
          fun U => (Γ.card : ℝ) * ∑ p ∈ Γ,
            frobNormSq ((plaquetteHolonomy U p).1 - 1) * boltzmannWeight β U := by
        funext U; rw [mul_assoc, Finset.sum_mul]
      change (∫ U, ((Γ.card : ℝ) * ∑ p ∈ Γ, frobNormSq ((plaquetteHolonomy U p).1 - 1)) *
          boltzmannWeight β U ∂(configHaar N L)) / partitionFunction N L β =
        (Γ.card : ℝ) * ∑ p ∈ Γ,
          (∫ U, frobNormSq ((plaquetteHolonomy U p).1 - 1) * boltzmannWeight β U
            ∂(configHaar N L)) / partitionFunction N L β
      rw [hpt, integral_const_mul,
        MeasureTheory.integral_finsetSum Γ (fun p _ =>
          show Integrable
              (fun U => frobNormSq ((plaquetteHolonomy U p).1 - 1) * boltzmannWeight β U)
              (configHaar N L) from
            ((hcont_plaqFrob p).mul (continuous_boltzmannWeight β)).integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _)),
        mul_div_assoc, Finset.sum_div]
    have hp_each : ∀ p ∈ Γ,
        wilsonExpectation N L β (fun U => frobNormSq ((plaquetteHolonomy U p).1 - 1)) ≤
          (2 * (N : ℝ) * stage1CancelRate N) / β := by
      intro p _
      have hdef := individual_plaquetteDefect_le_inv_beta hN heven hM2 hβ hlogLs p
      have hrew :
          wilsonExpectation N L β (fun U => frobNormSq ((plaquetteHolonomy U p).1 - 1)) =
            2 * (N : ℝ) *
              (1 - wilsonExpectation N L β (fun U => (plaquetteHolonomy U p).1.trace.re / (N : ℝ))) := by
        have h1 :
            (fun U : GaugeConfig N L => frobNormSq ((plaquetteHolonomy U p).1 - 1)) =
            fun U => 2 * (N : ℝ) * (1 - (plaquetteHolonomy U p).1.trace.re / (N : ℝ)) := by
          funext U
          have h := plaquetteDefect_eq_frobNormSq_div hN1 (plaquetteHolonomy U p)
          have hne : (2 * (N : ℝ)) ≠ 0 := by positivity
          linarith [(div_eq_iff hne).mp h.symm]
        rw [h1]
        unfold wilsonExpectation
        have hcontP : Continuous (fun U : GaugeConfig N L =>
            (plaquetteHolonomy U p).1.trace.re / (N : ℝ)) :=
          (Complex.continuous_re.comp
            (((continuous_plaquetteHolonomy p).subtype_val).matrix_trace)).div_const _
        have hpt2 :
            (fun U : GaugeConfig N L =>
              (2 * (N : ℝ) * (1 - (plaquetteHolonomy U p).1.trace.re / (N : ℝ))) *
                boltzmannWeight β U) =
            fun U => 2 * (N : ℝ) *
              (boltzmannWeight β U -
                ((plaquetteHolonomy U p).1.trace.re / (N : ℝ)) * boltzmannWeight β U) := by
          funext U; ring
        rw [hpt2, integral_const_mul,
          integral_sub
            (show Integrable (fun U => boltzmannWeight β U) (configHaar N L) from
              (continuous_boltzmannWeight β).integrable_of_hasCompactSupport
                (HasCompactSupport.of_compactSpace _))
            (show Integrable
                (fun U => ((plaquetteHolonomy U p).1.trace.re / (N : ℝ)) * boltzmannWeight β U)
                (configHaar N L) from
              (hcontP.mul (continuous_boltzmannWeight β)).integrable_of_hasCompactSupport
                (HasCompactSupport.of_compactSpace _))]
        change (2 * (N : ℝ) * (partitionFunction N L β - _)) / partitionFunction N L β = _
        rw [mul_div_assoc, sub_div, div_self (ne_of_gt hZ_pos)]
      rw [hrew]
      calc 2 * (N : ℝ) *
            (1 - wilsonExpectation N L β (fun U => (plaquetteHolonomy U p).1.trace.re / (N : ℝ)))
          ≤ 2 * (N : ℝ) * (stage1CancelRate N / β) :=
            mul_le_mul_of_nonneg_left hdef (by positivity)
        _ = (2 * (N : ℝ) * stage1CancelRate N) / β := by ring
    have hc_nn : 0 ≤ (2 * (N : ℝ) * stage1CancelRate N) / β :=
      div_nonneg (mul_nonneg (by positivity) (le_of_lt (stage1CancelRate_pos hN))) (le_of_lt hβ_pos)
    calc wilsonExpectation N L β (fun U => frobNormSq ((combGaugeFix U e).1 - 1))
        ≤ (Γ.card : ℝ) * ∑ p ∈ Γ,
            wilsonExpectation N L β (fun U => frobNormSq ((plaquetteHolonomy U p).1 - 1)) := by
          rwa [hlin] at hmono
      _ ≤ (Γ.card : ℝ) * ∑ _p ∈ Γ, ((2 * (N : ℝ) * stage1CancelRate N) / β) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hp_each) (Nat.cast_nonneg _)
      _ = ((Γ.card : ℝ) ^ 2) * ((2 * (N : ℝ) * stage1CancelRate N) / β) := by
          simp [sq, mul_assoc]
      _ ≤ (((e.1 1).val + (e.1 2).val + (e.1 3).val : ℕ) : ℝ) ^ 2 *
            ((2 * (N : ℝ) * stage1CancelRate N) / β) :=
          mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (Nat.cast_nonneg _) hcard_r 2) hc_nn
      _ = (2 * (N : ℝ) * stage1CancelRate N *
            (((e.1 1).val + (e.1 2).val + (e.1 3).val : ℕ) : ℝ) ^ 2) / β := by ring
  · intro R hRL hRsp1 ε hε
    let Rsp : ℕ := R 1 + R 2 + R 3
    have hRsp_pos : (0 : ℝ) < (Rsp : ℝ) := Nat.cast_pos.mpr hRsp1
    let Blinks : Finset (Link4D L) :=
      @Finset.filter (Link4D L) (isInteriorBoxLink R)
        (fun e => by unfold isInteriorBoxLink; infer_instance) Finset.univ
    have hmem_B : ∀ e : Link4D L, e ∈ Blinks ↔ isInteriorBoxLink R e := fun e => by
      simp [Blinks]
    let Ev : Link4D L → Set (GaugeConfig N L) :=
      fun e => { U : GaugeConfig N L | ε ≤ frobNormSq ((combGaugeFix U e).1 - 1) }
    have hEv_meas : ∀ e : Link4D L, MeasurableSet (Ev e) := fun e =>
      isClosed_le continuous_const (hcont_frob e) |>.measurableSet
    -- Single-link exponential Markov + polymer Peierls bound
    have hsingle : ∀ e ∈ Blinks,
        wilsonProb N L β (Ev e) ≤
          Real.exp ((stage1CancelRate N / 6) * (Rsp : ℝ) -
            (β * ε) / (12 * (N : ℝ) * (Rsp : ℝ))) := by
      intro e heB
      have hbox := (hmem_B e).mp heB
      have hlt_e : (e.1 e.2).val + 1 < L e.2 := by
        have h1 := hbox.2
        have h2 := hRL e.2
        omega
      let Γ := combSheetPlaquettes e
      have hcard_e : Γ.card ≤ Rsp := by
        have h1 : Γ.card ≤ (e.1 1).val + (e.1 2).val + (e.1 3).val :=
          (frobNormSq_combGaugeFix_sub_one_le_combSheet (N := N) (U := fun _ => 1) hlt_e).2.1
        have h2 := hbox.1 1; have h3 := hbox.1 2; have h4 := hbox.1 3
        dsimp only [Rsp]; omega
      have hcard_er : (Γ.card : ℝ) ≤ (Rsp : ℝ) := by exact_mod_cast hcard_e
      let t : ℝ := (β * ε) / (12 * (N : ℝ) * (Rsp : ℝ))
      have hpt_ind : ∀ U : GaugeConfig N L,
          Set.indicator (Ev e) (boltzmannWeight β) U ≤
            Real.exp (-t) *
              (plaqWeightExp (fun p => if p ∈ Γ then β / 6 else 0) U *
                boltzmannWeight β U) := by
        intro U
        have hpw_eq :
            plaqWeightExp (fun p => if p ∈ Γ then β / 6 else 0) U =
              Real.exp (∑ p ∈ Γ, (β / 6) *
                (1 - (plaquetteHolonomy U p).1.trace.re / (N : ℝ))) := by
          unfold plaqWeightExp
          congr 1
          have hite : ∀ p : Plaquette4D L,
              (if p ∈ Γ then β / 6 else 0) *
                (1 - (plaquetteHolonomy U p).1.trace.re / (N : ℝ)) =
              if p ∈ Γ then (β / 6) * (1 - (plaquetteHolonomy U p).1.trace.re / (N : ℝ)) else 0 := by
            intro p; split_ifs <;> ring
          simp_rw [hite]
          rw [Finset.sum_ite_mem, Finset.univ_inter]
        rw [hpw_eq]
        by_cases hU : U ∈ Ev e
        · rw [Set.indicator_of_mem hU, ← mul_assoc, ← Real.exp_add]
          have hU_ge : ε ≤ frobNormSq ((combGaugeFix U e).1 - 1) := hU
          have hstokes := (frobNormSq_combGaugeFix_sub_one_le_combSheet U hlt_e).2.2
          have hsum_nn : 0 ≤ ∑ p ∈ Γ, frobNormSq ((plaquetteHolonomy U p).1 - 1) :=
            Finset.sum_nonneg fun p _ => frobNormSq_nonneg _
          have hε_le : ε ≤ (Rsp : ℝ) * ∑ p ∈ Γ, frobNormSq ((plaquetteHolonomy U p).1 - 1) :=
            le_trans hU_ge (le_trans hstokes (mul_le_mul_of_nonneg_right hcard_er hsum_nn))
          have hdef_sum :
              (∑ p ∈ Γ, frobNormSq ((plaquetteHolonomy U p).1 - 1)) =
                2 * (N : ℝ) * ∑ p ∈ Γ, (1 - (plaquetteHolonomy U p).1.trace.re / (N : ℝ)) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun p _ => ?_
            have h := plaquetteDefect_eq_frobNormSq_div hN1 (plaquetteHolonomy U p)
            have hne : (2 * (N : ℝ)) ≠ 0 := by positivity
            linarith [(div_eq_iff hne).mp h.symm]
          rw [hdef_sum] at hε_le
          have hexp_nn :
              0 ≤ -t + ∑ p ∈ Γ, (β / 6) * (1 - (plaquetteHolonomy U p).1.trace.re / (N : ℝ)) := by
            rw [← Finset.mul_sum]
            have hdiv : ε / (2 * (N : ℝ) * (Rsp : ℝ)) ≤
                ∑ p ∈ Γ, (1 - (plaquetteHolonomy U p).1.trace.re / (N : ℝ)) := by
              rw [div_le_iff₀ (by positivity)]
              linarith
            have hmul := mul_le_mul_of_nonneg_left hdiv (by positivity : 0 ≤ β / 6)
            have ht_eq : (β / 6) * (ε / (2 * (N : ℝ) * (Rsp : ℝ))) = t := by
              dsimp only [t]; ring
            linarith
          have h1 : 1 ≤ Real.exp (-t + ∑ p ∈ Γ,
              (β / 6) * (1 - (plaquetteHolonomy U p).1.trace.re / (N : ℝ))) := by
            simpa only [Real.exp_zero] using Real.exp_le_exp.mpr hexp_nn
          simpa only [one_mul] using
            mul_le_mul_of_nonneg_right h1 (le_of_lt (boltzmannWeight_pos β U))
        · rw [Set.indicator_of_notMem hU]
          exact mul_nonneg (le_of_lt (Real.exp_pos _))
            (mul_nonneg (le_of_lt (Real.exp_pos _)) (le_of_lt (boltzmannWeight_pos β U)))
      have hcont_pw : Continuous
          (plaqWeightExp (N := N) (L := L) (fun p => if p ∈ Γ then β / 6 else 0)) := by
        unfold plaqWeightExp
        refine Real.continuous_exp.comp (continuous_finsetSum _ fun p _ => ?_)
        exact continuous_const.mul (continuous_const.sub
          ((Complex.continuous_re.comp
            (((continuous_plaquetteHolonomy p).subtype_val).matrix_trace)).div_const _))
      have hprob_le :
          wilsonProb N L β (Ev e) ≤
            Real.exp (-t) *
              wilsonExpectation N L β
                (plaqWeightExp (fun p => if p ∈ Γ then β / 6 else 0)) := by
        unfold wilsonProb wilsonExpectation
        rw [← mul_div_assoc]
        refine div_le_div_of_nonneg_right ?_ (le_of_lt hZ_pos)
        rw [← MeasureTheory.integral_indicator (hEv_meas e), ← integral_const_mul]
        exact integral_mono
          (((continuous_boltzmannWeight β).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)).indicator (hEv_meas e))
          ((continuous_const.mul (hcont_pw.mul (continuous_boltzmannWeight β))).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _))
          hpt_ind
      have hpeierls := polymer_largeField_peierls_exp_le hN heven hM2 hβ
        (by positivity : 0 ≤ β / 6) le_rfl hlogLs Γ
      have hpeierls_Rsp :
          wilsonExpectation N L β
              (plaqWeightExp (fun p => if p ∈ Γ then β / 6 else 0)) ≤
            Real.exp ((stage1CancelRate N / 6) * (Rsp : ℝ)) :=
        le_trans hpeierls (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_left hcard_er
            (div_nonneg (le_of_lt (stage1CancelRate_pos hN)) (by norm_num))))
      calc wilsonProb N L β (Ev e)
          ≤ Real.exp (-t) * Real.exp ((stage1CancelRate N / 6) * (Rsp : ℝ)) :=
            le_trans hprob_le (mul_le_mul_of_nonneg_left hpeierls_Rsp (le_of_lt (Real.exp_pos _)))
        _ = Real.exp ((stage1CancelRate N / 6) * (Rsp : ℝ) - t) := by
            rw [← Real.exp_add]; congr 1; ring
    -- Finite union bound over `Blinks` by `Finset.induction_on`
    have hunion_set :
        { U : GaugeConfig N L |
          ∃ e : Link4D L, isInteriorBoxLink R e ∧
            ε ≤ frobNormSq ((combGaugeFix U e).1 - 1) } =
        ⋃ e ∈ Blinks, Ev e := by
      ext U; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, hmem_B, Ev, exists_prop]
    rw [hunion_set]
    have hsubadd : ∀ S : Finset (Link4D L),
        wilsonProb N L β (⋃ e ∈ S, Ev e) ≤ ∑ e ∈ S, wilsonProb N L β (Ev e) := by
      intro S
      induction S using Finset.induction_on with
      | empty =>
          unfold wilsonProb
          simp
      | @insert a s ha ih =>
          rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
          have hmeas_s : MeasurableSet (⋃ e ∈ s, Ev e) := by
            clear ih ha a
            induction s using Finset.induction_on with
            | empty => simp
            | @insert b t _ iht =>
                rw [Finset.set_biUnion_insert]
                exact (hEv_meas b).union iht
          have hu_le :
              wilsonProb N L β (Ev a ∪ ⋃ e ∈ s, Ev e) ≤
                wilsonProb N L β (Ev a) + wilsonProb N L β (⋃ e ∈ s, Ev e) := by
            unfold wilsonProb
            rw [← add_div]
            refine div_le_div_of_nonneg_right ?_ (le_of_lt hZ_pos)
            rw [← MeasureTheory.integral_indicator ((hEv_meas a).union hmeas_s),
              ← MeasureTheory.integral_indicator (hEv_meas a),
              ← MeasureTheory.integral_indicator hmeas_s]
            have hi_bw : Integrable (boltzmannWeight β) (configHaar N L) :=
              (continuous_boltzmannWeight (N := N) (L := L) β).integrable_of_hasCompactSupport
                (HasCompactSupport.of_compactSpace _)
            rw [← integral_add (hi_bw.indicator (hEv_meas a)) (hi_bw.indicator hmeas_s)]
            refine integral_mono
              (hi_bw.indicator ((hEv_meas a).union hmeas_s))
              ((hi_bw.indicator (hEv_meas a)).add (hi_bw.indicator hmeas_s))
              fun U => ?_
            dsimp only
            have hbw_nn := le_of_lt (boltzmannWeight_pos β U)
            by_cases h1 : U ∈ Ev a <;> by_cases h2 : U ∈ (⋃ e ∈ s, Ev e) <;>
              simp [h1, h2, hbw_nn]
          linarith
    -- Bound `Blinks.card ≤ 4 * ∏ μ, (R μ + 1)` via injection into `(∀ μ, Fin (R μ + 1)) × Fin 4`
    have hcard_B : Blinks.card ≤ 4 * ∏ μ : Fin 4, (R μ + 1) := by
      let BoxType := (∀ μ : Fin 4, Fin (R μ + 1)) × Fin 4
      let toBox : { e : Link4D L // e ∈ Blinks } → BoxType :=
        fun ⟨e, he⟩ =>
          (fun μ => ⟨(e.1 μ).val, Nat.lt_succ_of_le (((hmem_B e).mp he).1 μ)⟩, e.2)
      have hinj : Function.Injective toBox := by
        rintro ⟨⟨x₁, μ₁⟩, h₁⟩ ⟨⟨x₂, μ₂⟩, h₂⟩ heq
        have hdir : μ₁ = μ₂ := congrArg Prod.snd heq
        have hsite : x₁ = x₂ := by
          funext ν
          have hν := congrFun (congrArg Prod.fst heq) ν
          have hval : (x₁ ν).val = (x₂ ν).val := congrArg Fin.val hν
          exact ZMod.val_injective (L ν) hval
        exact Subtype.ext (Prod.ext hsite hdir)
      have hle := Fintype.card_le_of_injective toBox hinj
      rw [Fintype.card_coe] at hle
      have hcard_box : Fintype.card BoxType = (∏ μ : Fin 4, (R μ + 1)) * 4 := by
        dsimp only [BoxType]
        rw [Fintype.card_prod, Fintype.card_pi]
        simp only [Fintype.card_fin]
      rw [hcard_box, mul_comm] at hle
      exact hle
    have hcard_Br : (Blinks.card : ℝ) ≤ 4 * ∏ μ : Fin 4, ((R μ + 1 : ℕ) : ℝ) := by
      have h : (Blinks.card : ℝ) ≤ ((4 * ∏ μ : Fin 4, (R μ + 1) : ℕ) : ℝ) := by
        exact_mod_cast hcard_B
      simpa only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_prod, Nat.cast_add, Nat.cast_one] using h
    calc wilsonProb N L β (⋃ e ∈ Blinks, Ev e)
        ≤ ∑ e ∈ Blinks, wilsonProb N L β (Ev e) := hsubadd Blinks
      _ ≤ ∑ _e ∈ Blinks, Real.exp ((stage1CancelRate N / 6) * (Rsp : ℝ) -
            (β * ε) / (12 * (N : ℝ) * (Rsp : ℝ))) := Finset.sum_le_sum hsingle
      _ = (Blinks.card : ℝ) *
            Real.exp ((stage1CancelRate N / 6) * (Rsp : ℝ) -
              (β * ε) / (12 * (N : ℝ) * (Rsp : ℝ))) := by simp
      _ ≤ 4 * (∏ μ : Fin 4, ((R μ + 1 : ℕ) : ℝ)) *
            Real.exp ((stage1CancelRate N / 6) * (Rsp : ℝ) -
              (β * ε) / (12 * (N : ℝ) * (Rsp : ℝ))) :=
          mul_le_mul_of_nonneg_right hcard_Br (le_of_lt (Real.exp_pos _))

/-! ## Section 2: Constructive Two-Sided `Θ_N(β⁻²)` Glueball Variance Scaling & `Θ_N(1)` 4D
Specific-Heat Bounds -/

private theorem half_mul_sq_le_exp {t : ℝ} (ht : 0 ≤ t) :
    (1 / 2 : ℝ) * t ^ 2 ≤ Real.exp t := by
  have hsum := Real.sum_le_exp_of_nonneg ht 3
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at hsum
  simp only [pow_zero, Nat.factorial, Nat.cast_one, div_one, pow_one] at hsum
  norm_num at hsum
  linarith

private theorem single_plaquette_defect_sq_le_inv_beta_sq {N : ℕ} (hN : 2 ≤ N)
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {M : Fin 4 → ℕ}
    (heven : ∀ μ : Fin 4, L μ = 2 * M μ) (hM2 : ∀ μ : Fin 4, 2 ≤ M μ)
    {β : ℝ} (hβ : 1 ≤ β) (hlogLs : ∀ i : Fin 3, Real.log β ≤ (L i.succ : ℝ))
    (p : Plaquette4D L) :
    wilsonExpectation N L β
        (fun U => (1 - (plaquetteHolonomy U p).1.trace.re / (N : ℝ)) ^ 2) ≤
      (2 * Real.exp (stage1CancelRate N)) / β ^ 2 := by
  have hβ_pos : 0 < β := lt_of_lt_of_le zero_lt_one hβ
  have hNr_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hZ_pos : 0 < partitionFunction N L β := partitionFunction_pos N L β
  let d : GaugeConfig N L → ℝ := fun U => 1 - (plaquetteHolonomy U p).1.trace.re / (N : ℝ)
  have hd_cont : Continuous d :=
    continuous_const.sub
      ((Complex.continuous_re.comp
        (((continuous_plaquetteHolonomy p).subtype_val).matrix_trace)).div_const _)
  have hd_nn : ∀ U : GaugeConfig N L, 0 ≤ d U := by
    intro U
    dsimp only [d]
    have hU : (plaquetteHolonomy U p).1 ∈ Matrix.unitaryGroup (Fin N) ℂ :=
      (Matrix.mem_specialUnitaryGroup_iff.mp (plaquetteHolonomy U p).2).1
    have hle := re_trace_le_dim_of_mem_unitaryGroup hU
    have hdiv : (plaquetteHolonomy U p).1.trace.re / (N : ℝ) ≤ 1 :=
      (div_le_one hNr_pos).mpr hle
    linarith
  have hpt : ∀ U : GaugeConfig N L,
      ((1 / 2 : ℝ) * β ^ 2 * (d U) ^ 2) * boltzmannWeight β U ≤
        plaqWeightExp (fun q => if q ∈ ({p} : Finset (Plaquette4D L)) then β else 0) U *
          boltzmannWeight β U := by
    intro U
    refine mul_le_mul_of_nonneg_right ?_ (le_of_lt (boltzmannWeight_pos β U))
    have hpw :
        plaqWeightExp (fun q => if q ∈ ({p} : Finset (Plaquette4D L)) then β else 0) U =
          Real.exp (β * d U) := by
      unfold plaqWeightExp
      congr 1
      have hite : ∀ q : Plaquette4D L,
          (if q ∈ ({p} : Finset (Plaquette4D L)) then β else 0) *
            (1 - (plaquetteHolonomy U q).1.trace.re / (N : ℝ)) =
          if q = p then β * d U else 0 := by
        intro q
        by_cases hqp : q = p
        · subst hqp; simp [d]
        · simp [hqp]
      simp_rw [hite]
      simp
    rw [hpw]
    have h1 : (1 / 2 : ℝ) * β ^ 2 * (d U) ^ 2 = (1 / 2 : ℝ) * (β * d U) ^ 2 := by ring
    rw [h1]
    exact half_mul_sq_le_exp (mul_nonneg (le_of_lt hβ_pos) (hd_nn U))
  have hcont_pw : Continuous
      (plaqWeightExp (N := N) (L := L)
        (fun q => if q ∈ ({p} : Finset (Plaquette4D L)) then β else 0)) := by
    unfold plaqWeightExp
    refine Real.continuous_exp.comp (continuous_finsetSum _ fun q _ => ?_)
    exact continuous_const.mul (continuous_const.sub
      ((Complex.continuous_re.comp
        (((continuous_plaquetteHolonomy q).subtype_val).matrix_trace)).div_const _))
  have hint_le :
      ((1 / 2 : ℝ) * β ^ 2) * wilsonExpectation N L β (fun U => (d U) ^ 2) ≤
        wilsonExpectation N L β
          (plaqWeightExp (fun q => if q ∈ ({p} : Finset (Plaquette4D L)) then β else 0)) := by
    unfold wilsonExpectation
    rw [← mul_div_assoc, ← integral_const_mul]
    refine div_le_div_of_nonneg_right ?_ (le_of_lt hZ_pos)
    refine integral_mono
      ((continuous_const.mul ((hd_cont.pow 2).mul
        (continuous_boltzmannWeight β))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
      ((hcont_pw.mul (continuous_boltzmannWeight β)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
      fun U => ?_
    simpa only [mul_assoc] using hpt U
  have hpeierls := singlePlane_polymer_peierls_exp_le hN heven hM2 hβ (le_of_lt hβ_pos)
    (le_refl β) hlogLs ⟨p.1.2, p.2⟩ {p} (fun q hq => by rw [Finset.mem_singleton.mp hq])
  simp only [Finset.card_singleton, Nat.cast_one, mul_one] at hpeierls
  have hcomb := le_trans hint_le hpeierls
  rw [le_div_iff₀ (pow_pos hβ_pos 2)]
  linarith

private theorem wilsonVariance_le_expectation_one_sub_sq {N : ℕ}
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] (β : ℝ)
    {O : GaugeConfig N L → ℝ} (hO_cont : Continuous O) :
    wilsonVariance N L β O ≤ wilsonExpectation N L β (fun U => (1 - O U) ^ 2) := by
  have hZ_pos : 0 < partitionFunction N L β := partitionFunction_pos N L β
  set μ : ℝ := wilsonExpectation N L β O
  let f : GaugeConfig N L → ℝ := fun U => (O U - μ) ^ 2
  let g : GaugeConfig N L → ℝ := fun U => (1 - μ) ^ 2 - 2 * (1 - μ) * (O U - μ)
  have hf_cont : Continuous f := (hO_cont.sub continuous_const).pow 2
  have hg_cont : Continuous g :=
    continuous_const.sub (continuous_const.mul (hO_cont.sub continuous_const))
  have hsplit : (fun U : GaugeConfig N L => (1 - O U) ^ 2) = fun U => f U + g U := by
    funext U; dsimp only [f, g]; ring
  have hexp_g : wilsonExpectation N L β g = (1 - μ) ^ 2 := by
    unfold wilsonExpectation
    have hi_bw : Integrable (boltzmannWeight β) (configHaar N L) :=
      (continuous_boltzmannWeight β).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hi_O : Integrable (fun U => O U * boltzmannWeight β U) (configHaar N L) :=
      (hO_cont.mul (continuous_boltzmannWeight β)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hi_sub : Integrable (fun U => (O U - μ) * boltzmannWeight β U) (configHaar N L) :=
      ((hO_cont.sub continuous_const).mul (continuous_boltzmannWeight β)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hpt1 : (fun U : GaugeConfig N L => g U * boltzmannWeight β U) =
        fun U => (1 - μ) ^ 2 * boltzmannWeight β U -
          (2 * (1 - μ)) * ((O U - μ) * boltzmannWeight β U) := by
      funext U; dsimp only [g]; ring
    rw [hpt1,
      integral_sub (hi_bw.const_mul ((1 - μ) ^ 2)) (hi_sub.const_mul (2 * (1 - μ))),
      integral_const_mul, integral_const_mul]
    have hzero : (∫ U, (O U - μ) * boltzmannWeight β U ∂(configHaar N L)) = 0 := by
      have hpt2 : (fun U : GaugeConfig N L => (O U - μ) * boltzmannWeight β U) =
          fun U => O U * boltzmannWeight β U - μ * boltzmannWeight β U := by
        funext U; ring
      rw [hpt2, integral_sub hi_O (hi_bw.const_mul μ), integral_const_mul]
      change (∫ U, O U * boltzmannWeight β U ∂(configHaar N L)) -
        μ * partitionFunction N L β = 0
      dsimp only [μ, wilsonExpectation]
      rw [div_mul_cancel₀ _ (ne_of_gt hZ_pos), sub_self]
    rw [hzero, mul_zero, sub_zero]
    change ((1 - μ) ^ 2 * partitionFunction N L β) / partitionFunction N L β = (1 - μ) ^ 2
    exact mul_div_cancel_right₀ _ (ne_of_gt hZ_pos)
  have hexp_add :
      wilsonExpectation N L β (fun U => (1 - O U) ^ 2) =
        wilsonVariance N L β O + wilsonExpectation N L β g := by
    rw [hsplit]
    unfold wilsonVariance wilsonExpectation
    have hpt : (fun U : GaugeConfig N L => (f U + g U) * boltzmannWeight β U) =
        fun U => f U * boltzmannWeight β U + g U * boltzmannWeight β U := by
      funext U; ring
    rw [hpt,
      integral_add
        (show Integrable (fun U => f U * boltzmannWeight β U) (configHaar N L) from
          (hf_cont.mul (continuous_boltzmannWeight β)).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _))
        (show Integrable (fun U => g U * boltzmannWeight β U) (configHaar N L) from
          (hg_cont.mul (continuous_boltzmannWeight β)).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)),
      add_div]
    rfl
  rw [hexp_add, hexp_g]
  linarith [sq_nonneg (1 - μ)]

/-- **Constructive Two-Sided `Θ_N(β⁻²)` Weak-Coupling Scaling of Equal-Time Glueball Variances**:
On every even 4D periodic torus `L μ = 2 * M μ` (`N ≥ 2`), for every
`β ≥ constructiveWeakCouplingThreshold N` satisfying `∀ i : Fin 3, Real.log β ≤ (L i.succ : ℝ)`
(with **zero** `Real.log β ≤ L 0` requirement):
1. **Universal Plaquette-Average Variance Upper Bound**: every normalized plaquette average
   `O(U) = (∑_{r : ι} Re Tr(U_{p r})) / (|ι| N)` (`[Fintype ι] [Nonempty ι]`) satisfies
   `wilsonVariance N L β O ≤ 𝔼_β[(1 - O)²] ≤ (2 * exp(stage1CancelRate N)) / β²`;
2. **Exact Two-Sided `Θ_N(β⁻²)` Equal-Time Correlator Sandwiches (`C_O(0)`)**:
   - `c_var_sp / β² ≤ C_sp(0) ≤ (2 * exp(stage1CancelRate N)) / β²` for `zeroSliceSpatialPlaquette x`;
   - `c_var_cub / β² ≤ C_cub(0) ≤ (2 * exp(stage1CancelRate N)) / β²` for `zeroSliceCubicScalarPlaquette x`;
   - `c_var_oct / β² ≤ C_oct(0) ≤ (2 * exp(stage1CancelRate N)) / β²` for `zeroSliceOctahedralScalarPlaquette x`. -/
theorem weakCoupling_glueball_variance_twoSided_inv_beta_sq {N : ℕ} (hN : 2 ≤ N) :
    let c_var_sp : ℝ := ((N : ℝ) ^ 2 - 1) / (1152 * (N : ℝ) ^ 2)
    let c_var_cub : ℝ := ((N : ℝ) ^ 2 - 1) / (10368 * (N : ℝ) ^ 2)
    let c_var_oct : ℝ := ((N : ℝ) ^ 2 - 1) / (165888 * (N : ℝ) ^ 2)
    let C_ub : ℝ := 2 * Real.exp (stage1CancelRate N)
    (∀ (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] {M : Fin 4 → ℕ},
      (∀ μ : Fin 4, L μ = 2 * M μ) → (∀ μ : Fin 4, 2 ≤ M μ) →
      ∀ {β : ℝ}, 1 ≤ β → (∀ i : Fin 3, Real.log β ≤ (L i.succ : ℝ)) →
      ∀ {ι : Type} [Fintype ι] [Nonempty ι] (p : ι → Plaquette4D L),
        let O : GaugeConfig N L → ℝ := fun U =>
          (∑ r : ι, (plaquetteHolonomy U (p r)).1.trace.re) /
            ((Fintype.card ι : ℝ) * (N : ℝ))
        wilsonVariance N L β O ≤ wilsonExpectation N L β (fun U => (1 - O U) ^ 2) ∧
          wilsonExpectation N L β (fun U => (1 - O U) ^ 2) ≤ C_ub / β ^ 2) ∧
    (∀ (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] {M : Fin 4 → ℕ},
      (∀ μ : Fin 4, L μ = 2 * M μ) → (∀ μ : Fin 4, 2 ≤ M μ) →
      ∀ {β : ℝ}, constructiveWeakCouplingThreshold N ≤ β →
      (∀ i : Fin 3, Real.log β ≤ (L i.succ : ℝ)) →
      ∀ (x : Site4D L),
        c_var_sp / β ^ 2 ≤ sliceConnectedCorrelator N L β (zeroSliceSpatialPlaquette x) 0 ∧
          sliceConnectedCorrelator N L β (zeroSliceSpatialPlaquette x) 0 ≤ C_ub / β ^ 2 ∧
          c_var_cub / β ^ 2 ≤ sliceConnectedCorrelator N L β (zeroSliceCubicScalarPlaquette x) 0 ∧
          sliceConnectedCorrelator N L β (zeroSliceCubicScalarPlaquette x) 0 ≤ C_ub / β ^ 2) ∧
    (∀ (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] {M : Fin 4 → ℕ},
      (∀ μ : Fin 4, L μ = 2 * M μ) → 2 ≤ M 0 → (∀ i : Fin 3, 3 ≤ M i.succ) →
      ∀ {β : ℝ}, constructiveWeakCouplingThreshold N ≤ β →
      (∀ i : Fin 3, Real.log β ≤ (L i.succ : ℝ)) →
      ∀ (x : Site4D L),
        c_var_oct / β ^ 2 ≤
            sliceConnectedCorrelator N L β (zeroSliceOctahedralScalarPlaquette x) 0 ∧
          sliceConnectedCorrelator N L β (zeroSliceOctahedralScalarPlaquette x) 0 ≤
            C_ub / β ^ 2) := by
  intro c_var_sp c_var_cub c_var_oct C_ub
  have hNr_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have huniv :
      ∀ (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] {M : Fin 4 → ℕ},
        (∀ μ : Fin 4, L μ = 2 * M μ) → (∀ μ : Fin 4, 2 ≤ M μ) →
        ∀ {β : ℝ}, 1 ≤ β → (∀ i : Fin 3, Real.log β ≤ (L i.succ : ℝ)) →
        ∀ {ι : Type} [Fintype ι] [Nonempty ι] (p : ι → Plaquette4D L),
          let O : GaugeConfig N L → ℝ := fun U =>
            (∑ r : ι, (plaquetteHolonomy U (p r)).1.trace.re) /
              ((Fintype.card ι : ℝ) * (N : ℝ))
          wilsonVariance N L β O ≤ wilsonExpectation N L β (fun U => (1 - O U) ^ 2) ∧
            wilsonExpectation N L β (fun U => (1 - O U) ^ 2) ≤ C_ub / β ^ 2 := by
    intro L _ M heven hM2 β hβ1 hlogLs ι _ _ p O
    have hZ_pos : 0 < partitionFunction N L β := partitionFunction_pos N L β
    have hcard_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hcard_ne : (Fintype.card ι : ℝ) ≠ 0 := ne_of_gt hcard_pos
    have hO_cont : Continuous O :=
      (continuous_finsetSum _ fun r _ =>
        Complex.continuous_re.comp
          (((continuous_plaquetteHolonomy (p r)).subtype_val).matrix_trace)).div_const _
    refine ⟨wilsonVariance_le_expectation_one_sub_sq β hO_cont, ?_⟩
    let d : ι → GaugeConfig N L → ℝ := fun r U =>
      1 - (plaquetteHolonomy U (p r)).1.trace.re / (N : ℝ)
    have hd_cont : ∀ r : ι, Continuous (d r) := fun r =>
      continuous_const.sub
        ((Complex.continuous_re.comp
          (((continuous_plaquetteHolonomy (p r)).subtype_val).matrix_trace)).div_const _)
    have hcs_pt' : ∀ U : GaugeConfig N L,
        (1 - O U) ^ 2 ≤ (∑ r : ι, (d r U) ^ 2) / (Fintype.card ι : ℝ) := by
      intro U
      have havg : 1 - O U = (∑ r : ι, d r U) / (Fintype.card ι : ℝ) := by
        dsimp only [O, d]
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
          ← Finset.sum_div]
        field_simp [hcard_ne, hNr_ne]
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι)
        (fun _ => (1 : ℝ)) (fun r => d r U)
      simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        mul_one] at hcs
      rw [havg, div_pow, div_le_div_iff₀ (pow_pos hcard_pos 2) hcard_pos]
      calc (∑ r : ι, d r U) ^ 2 * (Fintype.card ι : ℝ)
          ≤ ((Fintype.card ι : ℝ) * ∑ r : ι, (d r U) ^ 2) * (Fintype.card ι : ℝ) :=
            mul_le_mul_of_nonneg_right hcs (le_of_lt hcard_pos)
        _ = (∑ r : ι, (d r U) ^ 2) * (Fintype.card ι : ℝ) ^ 2 := by ring
    have hmono :
        wilsonExpectation N L β (fun U => (1 - O U) ^ 2) ≤
          (∑ r : ι, wilsonExpectation N L β (fun U => (d r U) ^ 2)) / (Fintype.card ι : ℝ) := by
      unfold wilsonExpectation
      have h1 :
          (∫ U, (1 - O U) ^ 2 * boltzmannWeight β U ∂(configHaar N L)) /
              partitionFunction N L β ≤
            (∫ U, ((∑ r : ι, (d r U) ^ 2) / (Fintype.card ι : ℝ)) *
              boltzmannWeight β U ∂(configHaar N L)) / partitionFunction N L β := by
        refine div_le_div_of_nonneg_right ?_ (le_of_lt hZ_pos)
        exact integral_mono
          ((((continuous_const.sub hO_cont).pow 2).mul
            (continuous_boltzmannWeight β)).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _))
          ((((continuous_finsetSum _ fun r _ => (hd_cont r).pow 2).div_const _).mul
            (continuous_boltzmannWeight β)).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _))
          fun U => mul_le_mul_of_nonneg_right (hcs_pt' U) (le_of_lt (boltzmannWeight_pos β U))
      have h2 :
          (∫ U, ((∑ r : ι, (d r U) ^ 2) / (Fintype.card ι : ℝ)) *
              boltzmannWeight β U ∂(configHaar N L)) / partitionFunction N L β =
            (∑ r : ι, (∫ U, (d r U) ^ 2 * boltzmannWeight β U ∂(configHaar N L)) /
              partitionFunction N L β) / (Fintype.card ι : ℝ) := by
        have hpt :
            (fun U : GaugeConfig N L =>
              ((∑ r : ι, (d r U) ^ 2) / (Fintype.card ι : ℝ)) * boltzmannWeight β U) =
            fun U => ((Fintype.card ι : ℝ))⁻¹ * ∑ r : ι, ((d r U) ^ 2 * boltzmannWeight β U) := by
          funext U; rw [div_eq_inv_mul, mul_assoc, Finset.sum_mul]
        rw [hpt, integral_const_mul,
          MeasureTheory.integral_finsetSum Finset.univ (fun r _ =>
            show Integrable (fun U => (d r U) ^ 2 * boltzmannWeight β U) (configHaar N L) from
              (((hd_cont r).pow 2).mul (continuous_boltzmannWeight β)).integrable_of_hasCompactSupport
                (HasCompactSupport.of_compactSpace _)),
          ← Finset.sum_div]
        ring
      rwa [h2] at h1
    have heach : ∀ r ∈ (Finset.univ : Finset ι),
        wilsonExpectation N L β (fun U => (d r U) ^ 2) ≤ C_ub / β ^ 2 := fun r _ =>
      single_plaquette_defect_sq_le_inv_beta_sq hN heven hM2 hβ1 hlogLs (p r)
    calc wilsonExpectation N L β (fun U => (1 - O U) ^ 2)
        ≤ (∑ r : ι, wilsonExpectation N L β (fun U => (d r U) ^ 2)) / (Fintype.card ι : ℝ) := hmono
      _ ≤ (∑ _r : ι, (C_ub / β ^ 2)) / (Fintype.card ι : ℝ) :=
          div_le_div_of_nonneg_right (Finset.sum_le_sum heach) (le_of_lt hcard_pos)
      _ = C_ub / β ^ 2 := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          exact mul_div_cancel_left₀ _ hcard_ne
  have hsurv := constructive_weakCoupling_correlator_poly_survival_all_times hN
  refine ⟨huniv, ?_, ?_⟩
  · intro L _ M heven hM2 β hβ hlogLs x
    have hβ1 : 1 ≤ β := le_trans (by norm_num : (1 : ℝ) ≤ 2) (le_trans (le_max_left _ _) hβ)
    have hsp_lb : c_var_sp / β ^ 2 ≤
        sliceConnectedCorrelator N L β (zeroSliceSpatialPlaquette x) 0 := by
      have h0 := ((hsurv.1 L heven hM2 hβ hlogLs x).2.2 (Nat.zero_le (M 0))).1
      simpa only [pow_zero, mul_one] using h0
    have hcub_lb : c_var_cub / β ^ 2 ≤
        sliceConnectedCorrelator N L β (zeroSliceCubicScalarPlaquette x) 0 := by
      have h0 := ((hsurv.2.1 L heven hM2 hβ hlogLs x).2.2 (Nat.zero_le (M 0))).1
      simpa only [pow_zero, mul_one] using h0
    have hcorr0_eq : ∀ (O : GaugeConfig N L → ℝ),
        sliceConnectedCorrelator N L β O 0 = wilsonVariance N L β O := by
      intro O
      unfold sliceConnectedCorrelator wilsonVariance
      have h0 : ((0 : ℕ) : ZMod (L 0)) = 0 := Nat.cast_zero
      simp_rw [h0, timeShiftConfig_zero, sq]
    have hsp_ub : sliceConnectedCorrelator N L β (zeroSliceSpatialPlaquette x) 0 ≤ C_ub / β ^ 2 := by
      rw [hcorr0_eq]
      have hu := huniv L heven hM2 hβ1 hlogLs (fun _ : Unit => zeroSlicePlaquette12 x)
      have hO : (fun U : GaugeConfig N L =>
          (∑ _r : Unit, (plaquetteHolonomy U (zeroSlicePlaquette12 x)).1.trace.re) /
            ((Fintype.card Unit : ℝ) * (N : ℝ))) = zeroSliceSpatialPlaquette x := by
        funext U; unfold zeroSliceSpatialPlaquette; simp
      rw [← hO]; exact le_trans hu.1 hu.2
    have hcub_ub :
        sliceConnectedCorrelator N L β (zeroSliceCubicScalarPlaquette x) 0 ≤ C_ub / β ^ 2 := by
      rw [hcorr0_eq]
      let _ : Nonempty { q : Fin 3 × Fin 3 // q.1 < q.2 } := ⟨⟨(0, 1), by decide⟩⟩
      have hu := huniv L heven hM2 hβ1 hlogLs (zeroSliceSpatialPlanePlaquette x)
      have hcard3 : (Fintype.card { q : Fin 3 × Fin 3 // q.1 < q.2 } : ℝ) = 3 := by
        have hc : Fintype.card { q : Fin 3 × Fin 3 // q.1 < q.2 } = 3 := by decide
        exact_mod_cast hc
      have hO : (fun U : GaugeConfig N L =>
          (∑ r : { q : Fin 3 × Fin 3 // q.1 < q.2 },
            (plaquetteHolonomy U (zeroSliceSpatialPlanePlaquette x r)).1.trace.re) /
            ((Fintype.card { q : Fin 3 × Fin 3 // q.1 < q.2 } : ℝ) * (N : ℝ))) =
          zeroSliceCubicScalarPlaquette x := by
        funext U; unfold zeroSliceCubicScalarPlaquette; rw [hcard3]
      rw [← hO]; exact le_trans hu.1 hu.2
    exact ⟨hsp_lb, hsp_ub, hcub_lb, hcub_ub⟩
  · intro L _ M heven hM0 hMs3 β hβ hlogLs x
    have hβ1 : 1 ≤ β := le_trans (by norm_num : (1 : ℝ) ≤ 2) (le_trans (le_max_left _ _) hβ)
    have hM2 : ∀ μ : Fin 4, 2 ≤ M μ :=
      Fin.cases hM0 (fun i => le_trans (by decide : 2 ≤ 3) (hMs3 i))
    have hoct_lb : c_var_oct / β ^ 2 ≤
        sliceConnectedCorrelator N L β (zeroSliceOctahedralScalarPlaquette x) 0 := by
      have h0 := ((hsurv.2.2 L heven hM0 hMs3 hβ hlogLs x).2.2 (Nat.zero_le (M 0))).1
      simpa only [pow_zero, mul_one] using h0
    have hcorr0_eq :
        sliceConnectedCorrelator N L β (zeroSliceOctahedralScalarPlaquette x) 0 =
          wilsonVariance N L β (zeroSliceOctahedralScalarPlaquette x) := by
      unfold sliceConnectedCorrelator wilsonVariance
      have h0 : ((0 : ℕ) : ZMod (L 0)) = 0 := Nat.cast_zero
      simp_rw [h0, timeShiftConfig_zero, sq]
    have hoct_ub :
        sliceConnectedCorrelator N L β (zeroSliceOctahedralScalarPlaquette x) 0 ≤ C_ub / β ^ 2 := by
      rw [hcorr0_eq]
      let _ : Nonempty CloverIdx := ⟨(⟨(0, 1), by decide⟩, false, false)⟩
      have hu := huniv L heven hM2 hβ1 hlogLs (zeroSliceCloverPlaquette x)
      have hcard12 : (Fintype.card CloverIdx : ℝ) = 12 := by
        rw [card_cloverIdx]; norm_num
      have hO : (fun U : GaugeConfig N L =>
          (∑ c : CloverIdx, (plaquetteHolonomy U (zeroSliceCloverPlaquette x c)).1.trace.re) /
            ((Fintype.card CloverIdx : ℝ) * (N : ℝ))) =
          zeroSliceOctahedralScalarPlaquette x := by
        funext U; unfold zeroSliceOctahedralScalarPlaquette; rw [hcard12]
      rw [← hO]; exact le_trans hu.1 hu.2
    exact ⟨hoct_lb, hoct_ub⟩

/-- **Constructive Weak-Coupling 4D Plaquette-Susceptibility Tail Integrability & Two-Sided
`Θ_N(1)` Specific-Heat Bounds**:
On every even 4D periodic torus `L μ = 2 * M μ` (`∀ μ, 2 ≤ M μ`, `N ≥ 2`), for every
`β ≥ constructiveWeakCouplingThreshold N` satisfying `∀ i : Fin 3, Real.log β ≤ (L i.succ : ℝ)`:
1. **Constructive `O(N²)`-Threshold Half-Plaquette & Tail Susceptibility Bound**: for every `u ≥ β`
   (requiring **no** `Real.log u ≤ L` hypothesis on `u > β`), `1 / 2 ≤ avgPlaquette N L u`,
   `((N² - 1) / (5184 N²)) ≤ specificHeat4D N L u`, and
   `0 ≤ ∫ v in β..u, plaquetteSusceptibility4D N L v ≤ stage1CancelRate N / β`;
2. **Dyadic Window `[β, 2β]` Two-Sided `Θ_N(1)` Specific-Heat Sandwich**:
   `((N² - 1) / (5184 N²)) ≤ (∫ v in β..(2 * β), specificHeat4D N L v) / β ≤ 4 * stage1CancelRate N`,
   and there exists `βstar ∈ Set.Ioo β (2 * β)` satisfying the simultaneous pointwise sandwich
   `((N² - 1) / (5184 N²)) ≤ specificHeat4D N L βstar ≤ 4 * stage1CancelRate N`. -/
theorem weakCoupling_plaquetteSusceptibility_integral_and_specificHeat_twoSided
    {N : ℕ} (hN : 2 ≤ N)
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {M : Fin 4 → ℕ}
    (heven : ∀ μ : Fin 4, L μ = 2 * M μ) (hM2 : ∀ μ : Fin 4, 2 ≤ M μ)
    {β : ℝ} (hβ : constructiveWeakCouplingThreshold N ≤ β)
    (hlogLs : ∀ i : Fin 3, Real.log β ≤ (L i.succ : ℝ)) :
    let c_cv_lo : ℝ := ((N : ℝ) ^ 2 - 1) / (5184 * (N : ℝ) ^ 2)
    (∀ {u : ℝ}, β ≤ u →
      (1 / 2 : ℝ) ≤ avgPlaquette N L u ∧
        c_cv_lo ≤ specificHeat4D N L u ∧
        0 ≤ ∫ v in β..u, plaquetteSusceptibility4D N L v ∧
        (∫ v in β..u, plaquetteSusceptibility4D N L v) ≤ stage1CancelRate N / β) ∧
      c_cv_lo ≤ (∫ v in β..(2 * β), specificHeat4D N L v) / β ∧
      (∫ v in β..(2 * β), specificHeat4D N L v) / β ≤ 4 * stage1CancelRate N ∧
      (∃ βstar ∈ Set.Ioo β (2 * β),
        c_cv_lo ≤ specificHeat4D N L βstar ∧
          specificHeat4D N L βstar ≤ 4 * stage1CancelRate N) := by
  intro c_cv_lo
  have hβ2 : 2 ≤ β := le_trans (le_max_left _ _) hβ
  have hβ_rate : 2 * stage1CancelRate N ≤ β := le_trans (le_max_right _ _) hβ
  have hβ1 : 1 ≤ β := by linarith
  have hβ_pos : 0 < β := by linarith
  have hZ_pos : 0 < partitionFunction N L β := partitionFunction_pos N L β
  have hL2 : ∀ μ : Fin 4, 2 ≤ L μ := fun μ => by
    have h1 := heven μ; have h2 := hM2 μ; omega
  have hNr2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN21_pos : (0 : ℝ) < (N : ℝ) ^ 2 - 1 := by nlinarith
  -- Step 1: `1 - avgPlaquette N L β ≤ stage1CancelRate N / β` by averaging pointwise defect
  have hcardP_pos : (0 : ℝ) < (Fintype.card (Plaquette4D L) : ℝ) :=
    Nat.cast_pos.mpr (card_plaquette4D_pos L)
  have hcardP_ne : (Fintype.card (Plaquette4D L) : ℝ) ≠ 0 := ne_of_gt hcardP_pos
  have havg_eq :
      avgPlaquette N L β =
        (∑ p : Plaquette4D L,
          wilsonExpectation N L β (fun U => (plaquetteHolonomy U p).1.trace.re / (N : ℝ))) /
          (Fintype.card (Plaquette4D L) : ℝ) := by
    unfold avgPlaquette wilsonExpectation
    have hpt :
        (fun U : GaugeConfig N L =>
          ((∑ p : Plaquette4D L, (plaquetteHolonomy U p).1.trace.re / (N : ℝ)) /
            (Fintype.card (Plaquette4D L) : ℝ)) * boltzmannWeight β U) =
        fun U => ((Fintype.card (Plaquette4D L) : ℝ))⁻¹ *
          ∑ p : Plaquette4D L,
            (((plaquetteHolonomy U p).1.trace.re / (N : ℝ)) * boltzmannWeight β U) := by
      funext U; rw [div_eq_inv_mul, mul_assoc, Finset.sum_mul]
    rw [hpt, integral_const_mul,
      MeasureTheory.integral_finsetSum Finset.univ (fun p _ =>
        show Integrable
            (fun U => ((plaquetteHolonomy U p).1.trace.re / (N : ℝ)) * boltzmannWeight β U)
            (configHaar N L) from
          (((Complex.continuous_re.comp
            (((continuous_plaquetteHolonomy p).subtype_val).matrix_trace)).div_const _).mul
            (continuous_boltzmannWeight β)).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)),
      ← Finset.sum_div]
    ring
  have hdef_avg : 1 - avgPlaquette N L β ≤ stage1CancelRate N / β := by
    have h1 : 1 - avgPlaquette N L β =
        (∑ p : Plaquette4D L,
          (1 - wilsonExpectation N L β (fun U => (plaquetteHolonomy U p).1.trace.re / (N : ℝ)))) /
          (Fintype.card (Plaquette4D L) : ℝ) := by
      rw [havg_eq, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        mul_one, sub_div, div_self hcardP_ne]
    rw [h1]
    calc (∑ p : Plaquette4D L,
            (1 - wilsonExpectation N L β (fun U => (plaquetteHolonomy U p).1.trace.re / (N : ℝ)))) /
            (Fintype.card (Plaquette4D L) : ℝ)
        ≤ (∑ _p : Plaquette4D L, (stage1CancelRate N / β)) /
            (Fintype.card (Plaquette4D L) : ℝ) :=
          div_le_div_of_nonneg_right
            (Finset.sum_le_sum fun p _ =>
              individual_plaquetteDefect_le_inv_beta hN heven hM2 hβ1 hlogLs p)
            (le_of_lt hcardP_pos)
      _ = stage1CancelRate N / β := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          exact mul_div_cancel_left₀ _ hcardP_ne
  have havg_half_β : (1 / 2 : ℝ) ≤ avgPlaquette N L β := by
    have hdiv : stage1CancelRate N / β ≤ 1 / 2 := by
      rw [div_le_iff₀ hβ_pos]; linarith
    linarith
  have hmono_avg := (avgPlaquette_strictMonoOn_Ioi hN hL2).monotoneOn
  have htail : ∀ {u : ℝ}, β ≤ u →
      (1 / 2 : ℝ) ≤ avgPlaquette N L u ∧
        c_cv_lo ≤ specificHeat4D N L u ∧
        0 ≤ ∫ v in β..u, plaquetteSusceptibility4D N L v ∧
        (∫ v in β..u, plaquetteSusceptibility4D N L v) ≤ stage1CancelRate N / β := by
    intro u hu
    have hu_pos : 0 < u := lt_of_lt_of_le hβ_pos hu
    have havg_le_u : avgPlaquette N L β ≤ avgPlaquette N L u :=
      hmono_avg hβ_pos hu_pos hu
    have havg_half_u : (1 / 2 : ℝ) ≤ avgPlaquette N L u := le_trans havg_half_β havg_le_u
    have havg_lt1_u : avgPlaquette N L u < 1 := avgPlaquette_lt_one hN hL2 hu_pos
    have hchi_ge := plaquetteSusceptibility4D_ge_inv_beta_sq hN hL2 hu_pos
    have hcv_ge : c_cv_lo ≤ specificHeat4D N L u := by
      unfold specificHeat4D
      have hmul := mul_le_mul_of_nonneg_left hchi_ge (sq_nonneg u)
      have hsq_quarter : (1 / 4 : ℝ) ≤ (avgPlaquette N L u) ^ 2 := by
        nlinarith
      have hcancel :
          u ^ 2 * ((((N : ℝ) ^ 2 - 1) / (1296 * (N : ℝ) ^ 2 * u ^ 2)) * (avgPlaquette N L u) ^ 2) =
            (((N : ℝ) ^ 2 - 1) / (1296 * (N : ℝ) ^ 2)) * (avgPlaquette N L u) ^ 2 := by
        field_simp [ne_of_gt hu_pos, ne_of_gt (show (0 : ℝ) < (N : ℝ) by linarith)]
      rw [hcancel] at hmul
      have hlo : c_cv_lo ≤ (((N : ℝ) ^ 2 - 1) / (1296 * (N : ℝ) ^ 2)) * (avgPlaquette N L u) ^ 2 := by
        dsimp only [c_cv_lo]
        have h1 : ((N : ℝ) ^ 2 - 1) / (5184 * (N : ℝ) ^ 2) =
            (((N : ℝ) ^ 2 - 1) / (1296 * (N : ℝ) ^ 2)) * (1 / 4 : ℝ) := by ring
        rw [h1]
        exact mul_le_mul_of_nonneg_left hsq_quarter (by positivity)
      exact le_trans hlo hmul
    rw [intervalIntegral_plaquetteSusceptibility4D_eq N L β u]
    exact ⟨havg_half_u, hcv_ge, by linarith, le_trans (by linarith) hdef_avg⟩
  -- Dyadic window `[β, 2 * β]` integral and MVT bounds on `specificHeat4D`
  have hβ_le_2β : β ≤ 2 * β := by linarith
  have hcont_cv : Continuous (specificHeat4D N L) :=
    (continuous_id.pow 2).mul (continuous_plaquetteSusceptibility4D N L)
  have hdyadic_lo : c_cv_lo ≤ (∫ v in β..(2 * β), specificHeat4D N L v) / β := by
    have hint_lo :
        (∫ _v in β..(2 * β), c_cv_lo) ≤ ∫ v in β..(2 * β), specificHeat4D N L v :=
      intervalIntegral.integral_mono_on hβ_le_2β
        (continuous_const.intervalIntegrable β (2 * β))
        (hcont_cv.intervalIntegrable β (2 * β))
        fun v hv => (htail hv.1).2.1
    rw [intervalIntegral.integral_const, smul_eq_mul, show 2 * β - β = β by ring] at hint_lo
    rw [le_div_iff₀ hβ_pos, mul_comm]
    exact hint_lo
  have hdyadic_hi : (∫ v in β..(2 * β), specificHeat4D N L v) / β ≤ 4 * stage1CancelRate N := by
    have hint_hi :
        (∫ v in β..(2 * β), specificHeat4D N L v) ≤
          ∫ v in β..(2 * β), (4 * β ^ 2) * plaquetteSusceptibility4D N L v := by
      refine intervalIntegral.integral_mono_on hβ_le_2β
        (hcont_cv.intervalIntegrable β (2 * β))
        ((continuous_const.mul (continuous_plaquetteSusceptibility4D N L)).intervalIntegrable
          β (2 * β))
        fun v hv => ?_
      unfold specificHeat4D
      have hv_pos : 0 < v := lt_of_lt_of_le hβ_pos hv.1
      have hchi_pos : 0 ≤ plaquetteSusceptibility4D N L v :=
        le_of_lt (plaquetteSusceptibility4D_pos hN hL2 hv_pos)
      have hv_sq : v ^ 2 ≤ 4 * β ^ 2 := by nlinarith [hv.1, hv.2]
      exact mul_le_mul_of_nonneg_right hv_sq hchi_pos
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral_plaquetteSusceptibility4D_eq N L β (2 * β)] at hint_hi
    have hdiff_le : avgPlaquette N L (2 * β) - avgPlaquette N L β ≤ stage1CancelRate N / β := by
      rw [← intervalIntegral_plaquetteSusceptibility4D_eq N L β (2 * β)]
      exact (htail hβ_le_2β).2.2.2
    have hprod_le :
        (4 * β ^ 2) * (avgPlaquette N L (2 * β) - avgPlaquette N L β) ≤
          (4 * stage1CancelRate N) * β := by
      calc (4 * β ^ 2) * (avgPlaquette N L (2 * β) - avgPlaquette N L β)
          ≤ (4 * β ^ 2) * (stage1CancelRate N / β) :=
            mul_le_mul_of_nonneg_left hdiff_le (by positivity)
        _ = (4 * stage1CancelRate N) * β := by field_simp [ne_of_gt hβ_pos]
    rw [div_le_iff₀ hβ_pos]
    exact le_trans hint_hi hprod_le
  rcases exists_beta_plaquetteSusceptibility4D_le hN hL2 hβ_pos (by linarith : β < 2 * β) with
    ⟨βstar, hmem, _, hchi_star⟩
  have hcv_star_lo : c_cv_lo ≤ specificHeat4D N L βstar := (htail (le_of_lt hmem.1)).2.1
  have hcv_star_hi : specificHeat4D N L βstar ≤ 4 * stage1CancelRate N := by
    unfold specificHeat4D
    have hchi_nn : 0 ≤ plaquetteSusceptibility4D N L βstar :=
      le_of_lt (plaquetteSusceptibility4D_pos hN hL2 (lt_trans hβ_pos hmem.1))
    have hsq_le : βstar ^ 2 ≤ 4 * β ^ 2 := by nlinarith [hmem.1, hmem.2, hβ_pos]
    have hchi_le : plaquetteSusceptibility4D N L βstar ≤ stage1CancelRate N / β ^ 2 := by
      rw [show 2 * β - β = β by ring] at hchi_star
      calc plaquetteSusceptibility4D N L βstar
          ≤ (1 - avgPlaquette N L β) / β := hchi_star
        _ ≤ (stage1CancelRate N / β) / β := div_le_div_of_nonneg_right hdef_avg (le_of_lt hβ_pos)
        _ = stage1CancelRate N / β ^ 2 := by rw [div_div, sq]
    calc βstar ^ 2 * plaquetteSusceptibility4D N L βstar
        ≤ (4 * β ^ 2) * (stage1CancelRate N / β ^ 2) :=
          mul_le_mul hsq_le hchi_le hchi_nn (by positivity)
      _ = 4 * stage1CancelRate N := by field_simp [ne_of_gt hβ_pos]
  exact ⟨htail, hdyadic_lo, hdyadic_hi, ⟨βstar, hmem, hcv_star_lo, hcv_star_hi⟩⟩


/-! ## Section 3: Non-Abelian Periodic Cylinder Holonomy Calculus, Torellon–Collar Confinement
Bridge, and Exponential Suppression of `'t Hooft` Vortex Twist Sectors -/

/-- Normalized winding-`1` Polyakov / torellon loop `(1 / N) Tr(∏_{k=0}^{L_μ - 1} U(x + k e_μ, μ))`
along arbitrary spacetime coordinate axis `μ : Fin 4` starting from basepoint `x : Site4D L`. -/
noncomputable def axisPolyakovLoopC {N : ℕ} {L : Fin 4 → ℕ}
    (μ : Fin 4) (x : Site4D L) (U : GaugeConfig N L) : ℂ :=
  ((axisLineHolonomy μ x U (L μ)).1.trace) / (N : ℂ)

/-- The `L_μ * L_ν` plaquettes tiling the 2D coordinate torus `Σ_{μν}(x)` (`μ < ν`) through
basepoint `x : Site4D L`. -/
def torus2DSheetPlaquettes {L : Fin 4 → ℕ} [∀ α, NeZero (L α)]
    (μ ν : Fin 4) (hμν : μ < ν) (x : Site4D L) : Finset (Plaquette4D L) :=
  (Finset.range (L μ) ×ˢ Finset.range (L ν)).image fun sk : ℕ × ℕ =>
    (⟨(Function.update (Function.update x μ (x μ + (sk.1 : ZMod (L μ))))
        ν (x ν + (sk.2 : ZMod (L ν))), μ, ν), hμν⟩ : Plaquette4D L)

private theorem continuous_axisPolyakovLoopC {N : ℕ} {L : Fin 4 → ℕ}
    (μ : Fin 4) (x : Site4D L) :
    Continuous (axisPolyakovLoopC (N := N) (L := L) μ x) := by
  unfold axisPolyakovLoopC
  have htr : Continuous (fun U : GaugeConfig N L => (axisLineHolonomy μ x U (L μ)).1.trace) := by
    have hmat : Continuous (fun U : GaugeConfig N L => (axisLineHolonomy μ x U (L μ)).1) :=
      continuous_subtype_val.comp (continuous_axisLineHolonomy μ x (L μ))
    have hdiag : ∀ a : Fin N,
        Continuous (fun U : GaugeConfig N L => (axisLineHolonomy μ x U (L μ)).1 a a) :=
      fun a => (continuous_apply a).comp ((continuous_apply a).comp hmat)
    simpa only [Matrix.trace, Matrix.diag] using
      continuous_finsetSum Finset.univ fun a _ => hdiag a
  exact htr.div_const (N : ℂ)

private theorem axisLineHolonomy_full_gaugeTransform {N : ℕ} {L : Fin 4 → ℕ}
    (μ : Fin 4) (x : Site4D L) (γ : Site4D L → SUN N) (U : GaugeConfig N L) :
    axisLineHolonomy μ x (gaugeTransform γ U) (L μ) =
      γ x * axisLineHolonomy μ x U (L μ) * (γ x)⁻¹ := by
  rw [axisLineHolonomy_gaugeTransform μ x γ U (L μ)]
  have hwrap : Function.update x μ (x μ + ((L μ : ℕ) : ZMod (L μ))) = x := by
    rw [ZMod.natCast_self, add_zero, Function.update_eq_self]
  rw [hwrap]

private theorem axisPolyakovLoopC_gaugeTransform {N : ℕ} {L : Fin 4 → ℕ}
    (μ : Fin 4) (x : Site4D L) (γ : Site4D L → SUN N) (U : GaugeConfig N L) :
    axisPolyakovLoopC μ x (gaugeTransform γ U) = axisPolyakovLoopC μ x U := by
  unfold axisPolyakovLoopC
  rw [axisLineHolonomy_full_gaugeTransform]
  congr 1
  change ((γ x).1 * (axisLineHolonomy μ x U (L μ)).1 * ((γ x)⁻¹).1).trace = _
  rw [Matrix.trace_mul_cycle]
  have hinv : ((γ x)⁻¹ * γ x).1 = (1 : Matrix (Fin N) (Fin N) ℂ) := by
    rw [inv_mul_cancel]; rfl
  change (((γ x)⁻¹ * γ x).1 * (axisLineHolonomy μ x U (L μ)).1).trace = _
  rw [hinv, Matrix.one_mul]

private noncomputable def axisCenterMultiplier (N : ℕ) [NeZero N] {L : Fin 4 → ℕ}
    (μ : Fin 4) (s₀ : ZMod (L μ)) (k : ZMod N) : GaugeConfig N L :=
  fun e => if e.2 = μ ∧ e.1 μ = s₀ then centerPhase N k else 1

private theorem plaquetteHolonomy_axisCenterTwist {N : ℕ} [NeZero N] {L : Fin 4 → ℕ}
    (μ : Fin 4) (s₀ : ZMod (L μ)) (k : ZMod N) (U : GaugeConfig N L) (p : Plaquette4D L) :
    plaquetteHolonomy (axisCenterMultiplier N μ s₀ k * U) p = plaquetteHolonomy U p := by
  rcases p with ⟨⟨y, α, γ⟩, hlt⟩
  dsimp only at hlt
  have hne_αγ : α ≠ γ := ne_of_lt hlt
  unfold plaquetteHolonomy axisCenterMultiplier
  dsimp only [Pi.mul_apply]
  by_cases hα : α = μ
  · subst hα
    have hγ : γ ≠ α := hne_αγ.symm
    have hshiftγ : shiftSite y γ α = y α := by
      unfold shiftSite; exact Function.update_of_ne hγ.symm _ y
    simp only [true_and, hγ, false_and, ↓reduceIte, one_mul, hshiftγ]
    by_cases hs : y α = s₀
    · simp only [hs, ↓reduceIte]
      set M : SUN N := U (y, α) * U (shiftSite y α, γ) * (U (shiftSite y γ, α))⁻¹
      have h1 : (centerPhase N k * U (y, α)) * U (shiftSite y α, γ) *
          (centerPhase N k * U (shiftSite y γ, α))⁻¹ =
          (centerPhase N k * M) * (centerPhase N k)⁻¹ := by
        dsimp only [M]; group
      rw [h1, centerPhase_comm_matrix k M]
      dsimp only [M]; group
    · simp [hs]
  · by_cases hγ : γ = μ
    · subst hγ
      have hshiftα : shiftSite y α γ = y γ := by
        unfold shiftSite; exact Function.update_of_ne hne_αγ.symm _ y
      simp only [hα, false_and, true_and, ↓reduceIte, one_mul, hshiftα]
      by_cases hs : y γ = s₀
      · simp only [hs, ↓reduceIte]
        have h1 : U (y, α) * (centerPhase N k * U (shiftSite y α, γ)) *
            (U (shiftSite y γ, α))⁻¹ * (centerPhase N k * U (y, γ))⁻¹ =
            U (y, α) * (centerPhase N k *
              (U (shiftSite y α, γ) * (U (shiftSite y γ, α))⁻¹ * (U (y, γ))⁻¹)) *
              (centerPhase N k)⁻¹ := by
          group
        rw [h1, centerPhase_comm_matrix k
          (U (shiftSite y α, γ) * (U (shiftSite y γ, α))⁻¹ * (U (y, γ))⁻¹)]
        group
      · simp [hs]
    · simp [hα, hγ]

private theorem axisLineHolonomy_axisCenterTwist {N : ℕ} [NeZero N] {L : Fin 4 → ℕ}
    [∀ α, NeZero (L α)] (μ : Fin 4) (x : Site4D L) (k : ZMod N) (U : GaugeConfig N L) :
    ∀ m : ℕ, 1 ≤ m → m ≤ L μ →
      axisLineHolonomy μ x (axisCenterMultiplier N μ (x μ) k * U) m =
        centerPhase N k * axisLineHolonomy μ x U m := by
  intro m hm1 hmL
  induction m with
  | zero => omega
  | succ n ih =>
      by_cases hn0 : n = 0
      · subst hn0
        simp [axisLineHolonomy, axisCenterMultiplier]
      · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
        have hn_lt : n < L μ := by omega
        have hne0 : (n : ZMod (L μ)) ≠ 0 := by
          intro hcast
          have hval := congrArg ZMod.val hcast
          rw [ZMod.val_natCast_of_lt hn_lt, ZMod.val_zero] at hval
          exact hn0 hval
        have hne_x : x μ + (n : ZMod (L μ)) ≠ x μ := by
          intro hadd
          exact hne0 (add_left_cancel (hadd.trans (add_zero (x μ)).symm))
        have hupd : Function.update x μ (x μ + (n : ZMod (L μ))) μ =
            x μ + (n : ZMod (L μ)) := Function.update_self μ _ x
        rw [axisLineHolonomy, axisLineHolonomy, ih hn1 (by omega)]
        simp only [Pi.mul_apply, axisCenterMultiplier, true_and, hupd, hne_x, ↓reduceIte,
          one_mul, mul_assoc]

/-- **Exact Local Gauge Invariance and Unbroken `ℤ_N` Center Symmetry Along All 4 Spacetime Axes**:
For every `N ≥ 2`, `μ : Fin 4`, `x : Site4D L`, and `β ∈ ℝ`, `axisPolyakovLoopC μ x` is strictly
invariant under all local `SU(N)` gauge transformations and satisfies exact unbroken `ℤ_N` center
symmetry `⟨axisPolyakovLoopC μ x⟩_β = 0` (together with real/imaginary-part vanishing
`𝔼_β[Re(P_μ(x))] = 0` and `𝔼_β[Im(P_μ(x))] = 0`). -/
theorem wilsonExpectationC_axisPolyakovLoopC_eq_zero {N : ℕ} (hN : 2 ≤ N)
    {L : Fin 4 → ℕ} [∀ α, NeZero (L α)] (β : ℝ) (μ : Fin 4) (x : Site4D L) :
    (∀ (γ : Site4D L → SUN N) (U : GaugeConfig N L),
      axisPolyakovLoopC μ x (gaugeTransform γ U) = axisPolyakovLoopC μ x U) ∧
      wilsonExpectationC N L β (axisPolyakovLoopC μ x) = 0 ∧
      wilsonExpectation N L β (fun U => (axisPolyakovLoopC μ x U).re) = 0 ∧
      wilsonExpectation N L β (fun U => (axisPolyakovLoopC μ x U).im) = 0 := by
  have : NeZero N := ⟨by omega⟩
  have hLμ : 1 ≤ L μ := Nat.one_le_iff_ne_zero.mpr (NeZero.ne (L μ))
  have htwist_P : ∀ (k : ZMod N) (U : GaugeConfig N L),
      axisPolyakovLoopC μ x (axisCenterMultiplier N μ (x μ) k * U) =
        centerScalar N k * axisPolyakovLoopC μ x U := by
    intro k U
    unfold axisPolyakovLoopC
    rw [axisLineHolonomy_axisCenterTwist μ x k U (L μ) hLμ (le_refl _)]
    change (((centerScalar N k • (1 : Matrix (Fin N) (Fin N) ℂ)) *
      (axisLineHolonomy μ x U (L μ)).1).trace) / (N : ℂ) = _
    rw [Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, smul_eq_mul, mul_div_assoc]
  have htwist_act : ∀ (k : ZMod N) (U : GaugeConfig N L),
      wilsonAction β (axisCenterMultiplier N μ (x μ) k * U) = wilsonAction β U := by
    intro k U
    unfold wilsonAction
    congr 1
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [plaquetteHolonomy_axisCenterTwist]
  have hrot : ∀ k : ZMod N,
      wilsonExpectationC N L β (axisPolyakovLoopC μ x) =
        centerScalar N k * wilsonExpectationC N L β (axisPolyakovLoopC μ x) := by
    intro k
    unfold wilsonExpectationC
    have hint : ∫ U : GaugeConfig N L,
        (boltzmannWeight β U : ℂ) * axisPolyakovLoopC μ x U ∂(configHaar N L) =
        centerScalar N k * ∫ U : GaugeConfig N L,
          (boltzmannWeight β U : ℂ) * axisPolyakovLoopC μ x U ∂(configHaar N L) := by
      let Zk : GaugeConfig N L := axisCenterMultiplier N μ (x μ) k
      have hleft := integral_mul_left_eq_self (μ := configHaar N L)
        (fun U : GaugeConfig N L => (boltzmannWeight β U : ℂ) * axisPolyakovLoopC μ x U) Zk
      conv_lhs => rw [← hleft]
      have hfun : (fun U : GaugeConfig N L =>
          (boltzmannWeight β (Zk * U) : ℂ) * axisPolyakovLoopC μ x (Zk * U)) =
          fun U => centerScalar N k * ((boltzmannWeight β U : ℂ) * axisPolyakovLoopC μ x U) := by
        funext U
        rw [boltzmannWeight, htwist_act k U, htwist_P k U, ← boltzmannWeight]
        ring
      rw [hfun, integral_const_mul]
    conv_lhs => rw [hint]
    rw [mul_div_assoc]
  have hsum : (∑ _k : ZMod N, wilsonExpectationC N L β (axisPolyakovLoopC μ x)) =
      (∑ k : ZMod N, centerScalar N k) * wilsonExpectationC N L β (axisPolyakovLoopC μ x) := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => hrot k
  rw [sum_centerScalar_eq_zero hN, zero_mul, Finset.sum_const, Finset.card_univ,
    ZMod.card, nsmul_eq_mul] at hsum
  have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hC0 : wilsonExpectationC N L β (axisPolyakovLoopC μ x) = 0 :=
    (mul_eq_zero.mp hsum).resolve_left hNc
  have hcontP := continuous_axisPolyakovLoopC (N := N) μ x
  have hsplit : wilsonExpectationC N L β (axisPolyakovLoopC μ x) =
      (wilsonExpectation N L β (fun U => (axisPolyakovLoopC μ x U).re) : ℂ) +
        Complex.I * (wilsonExpectation N L β (fun U => (axisPolyakovLoopC μ x U).im) : ℂ) := by
    unfold wilsonExpectationC
    have hpt : (fun U : GaugeConfig N L =>
        (boltzmannWeight β U : ℂ) * axisPolyakovLoopC μ x U) =
        fun U =>
          (((axisPolyakovLoopC μ x U).re * boltzmannWeight β U : ℝ) : ℂ) +
            Complex.I * (((axisPolyakovLoopC μ x U).im * boltzmannWeight β U : ℝ) : ℂ) := by
      funext U
      apply Complex.ext <;> simp [mul_comm]
    have hint_re : Integrable
        (fun U : GaugeConfig N L =>
          (((axisPolyakovLoopC μ x U).re * boltzmannWeight β U : ℝ) : ℂ))
        (configHaar N L) :=
      (Complex.continuous_ofReal.comp
        ((Complex.continuous_re.comp hcontP).mul (continuous_boltzmannWeight β)))
        |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hint_im : Integrable
        (fun U : GaugeConfig N L =>
          Complex.I * (((axisPolyakovLoopC μ x U).im * boltzmannWeight β U : ℝ) : ℂ))
        (configHaar N L) :=
      (continuous_const.mul
        (Complex.continuous_ofReal.comp
          ((Complex.continuous_im.comp hcontP).mul (continuous_boltzmannWeight β))))
        |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [hpt, integral_add hint_re hint_im, integral_const_mul, integral_complex_ofReal,
      integral_complex_ofReal, add_div, mul_div_assoc, ← Complex.ofReal_div, ← Complex.ofReal_div]
    rfl
  rw [hC0] at hsplit
  have hre0 : wilsonExpectation N L β (fun U => (axisPolyakovLoopC μ x U).re) = 0 := by
    have h := congrArg Complex.re hsplit.symm
    simpa using h
  have him0 : wilsonExpectation N L β (fun U => (axisPolyakovLoopC μ x U).im) = 0 := by
    have h := congrArg Complex.im hsplit.symm
    simpa using h
  exact ⟨axisPolyakovLoopC_gaugeTransform μ x, hC0, hre0, him0⟩

private theorem frobNormSq_conj_SUN {N : ℕ} (W : SUN N) (M : Matrix (Fin N) (Fin N) ℂ) :
    frobNormSq (W.1 * M * (W⁻¹).1) = frobNormSq M := by
  have hW : W.1 ∈ Matrix.unitaryGroup (Fin N) ℂ :=
    (Matrix.mem_specialUnitaryGroup_iff.mp W.2).1
  have hWinv : (W⁻¹).1 ∈ Matrix.unitaryGroup (Fin N) ℂ :=
    (Matrix.mem_specialUnitaryGroup_iff.mp (W⁻¹).2).1
  rw [frobNormSq_mul_unitary_right _ hWinv, frobNormSq_unitary_mul_left hW]

private theorem cylinder_singleStep_holonomy_frob_le {N : ℕ} {L : Fin 4 → ℕ}
    {μ ν : Fin 4} (hμν : μ < ν) (y : Site4D L) (U : GaugeConfig N L) :
    let u0 := U (y, μ)
    let Γy := axisLineHolonomy ν y U (L ν)
    let Γy' := axisLineHolonomy ν (shiftSite y μ) U (L ν)
    Real.sqrt (frobNormSq ((u0 * Γy' * u0⁻¹).1 - Γy.1)) ≤
      ∑ k ∈ Finset.range (L ν),
        Real.sqrt (frobNormSq
          ((plaquetteHolonomy U
            ⟨(Function.update y ν (y ν + (k : ZMod (L ν))), μ, ν), hμν⟩).1 - 1)) := by
  intro u0 Γy Γy'
  have hne_μν : μ ≠ ν := ne_of_lt hμν
  let yk : ℕ → Site4D L := fun k => Function.update y ν (y ν + (k : ZMod (L ν)))
  let W : ℕ → SUN N := fun k =>
    u0 * axisLineHolonomy ν (shiftSite y μ) U k * (U (yk k, μ))⁻¹ *
      (axisLineHolonomy ν y U k)⁻¹
  have hrec : ∀ n : ℕ,
      Real.sqrt (frobNormSq ((W n).1 - 1)) ≤
        ∑ k ∈ Finset.range n,
          Real.sqrt (frobNormSq
            ((plaquetteHolonomy U ⟨(yk k, μ, ν), hμν⟩).1 - 1)) := by
    intro n
    induction n with
    | zero =>
        have hW0 : W 0 = 1 := by
          dsimp only [W, yk, u0, axisLineHolonomy]
          rw [Nat.cast_zero, add_zero, Function.update_eq_self]
          group
        rw [hW0]
        simp [frobNormSq]
    | succ k ih =>
        have hshift_comm :
            Function.update (shiftSite y μ) ν ((shiftSite y μ) ν + (k : ZMod (L ν))) =
              shiftSite (yk k) μ := by
          dsimp only [yk, shiftSite]
          rw [Function.update_of_ne hne_μν.symm, Function.update_comm hne_μν,
            Function.update_of_ne hne_μν]
        have hshift_ν : shiftSite (yk k) ν = yk (k + 1) := by
          dsimp only [yk, shiftSite]
          rw [Function.update_self, Function.update_idem]
          congr 1; push_cast; ring
        have hW_step :
            W (k + 1) = W k *
              (axisLineHolonomy ν y U k *
                plaquetteHolonomy U ⟨(yk k, μ, ν), hμν⟩ *
                (axisLineHolonomy ν y U k)⁻¹) := by
          dsimp only [W]
          change u0 *
              (axisLineHolonomy ν (shiftSite y μ) U k *
                U (Function.update (shiftSite y μ) ν ((shiftSite y μ) ν + (k : ZMod (L ν))), ν)) *
              (U (yk (k + 1), μ))⁻¹ *
              (axisLineHolonomy ν y U k * U (yk k, ν))⁻¹ = _
          rw [hshift_comm, ← hshift_ν]
          unfold plaquetteHolonomy
          dsimp only
          group
        have hconj_frob :
            frobNormSq
              ((axisLineHolonomy ν y U k *
                plaquetteHolonomy U ⟨(yk k, μ, ν), hμν⟩ *
                (axisLineHolonomy ν y U k)⁻¹).1 - 1) =
              frobNormSq ((plaquetteHolonomy U ⟨(yk k, μ, ν), hμν⟩).1 - 1) := by
          let g := axisLineHolonomy ν y U k
          let P := plaquetteHolonomy U ⟨(yk k, μ, ν), hμν⟩
          have hsub : (g * P * g⁻¹).1 - 1 = g.1 * (P.1 - 1) * (g⁻¹).1 := by
            change g.1 * P.1 * (g⁻¹).1 - 1 = _
            have hgg : g.1 * (g⁻¹).1 = 1 := by
              change (g * g⁻¹).1 = 1; rw [mul_inv_cancel]; rfl
            rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hgg]
          rw [hsub, frobNormSq_conj_SUN g (P.1 - 1)]
        rw [Finset.sum_range_succ, hW_step]
        calc Real.sqrt (frobNormSq
              ((W k * (axisLineHolonomy ν y U k *
                plaquetteHolonomy U ⟨(yk k, μ, ν), hμν⟩ *
                (axisLineHolonomy ν y U k)⁻¹)).1 - 1))
            ≤ Real.sqrt (frobNormSq ((W k).1 - 1)) +
                Real.sqrt (frobNormSq
                  ((axisLineHolonomy ν y U k *
                    plaquetteHolonomy U ⟨(yk k, μ, ν), hμν⟩ *
                    (axisLineHolonomy ν y U k)⁻¹).1 - 1)) :=
              sqrt_frobNormSq_mul_sub_one_le _ _
          _ ≤ (∑ j ∈ Finset.range k,
                Real.sqrt (frobNormSq ((plaquetteHolonomy U ⟨(yk j, μ, ν), hμν⟩).1 - 1))) +
                Real.sqrt (frobNormSq ((plaquetteHolonomy U ⟨(yk k, μ, ν), hμν⟩).1 - 1)) := by
              rw [hconj_frob]; linarith [ih]
  have hwrap : yk (L ν) = y := by
    dsimp only [yk]; rw [ZMod.natCast_self, add_zero, Function.update_eq_self]
  have hWL : frobNormSq ((u0 * Γy' * u0⁻¹).1 - Γy.1) = frobNormSq ((W (L ν)).1 - 1) := by
    have hΓinv : (Γy⁻¹).1 ∈ Matrix.unitaryGroup (Fin N) ℂ :=
      (Matrix.mem_specialUnitaryGroup_iff.mp (Γy⁻¹).2).1
    rw [← frobNormSq_mul_unitary_right ((u0 * Γy' * u0⁻¹).1 - Γy.1) hΓinv]
    congr 1
    dsimp only [W, Γy, Γy', u0]
    rw [hwrap]
    have hgg : Γy.1 * (Γy⁻¹).1 = 1 := by
      change (Γy * Γy⁻¹).1 = 1; rw [mul_inv_cancel]; rfl
    change ((u0 * Γy' * u0⁻¹).1 - Γy.1) * (Γy⁻¹).1 =
      (u0 * Γy' * u0⁻¹ * Γy⁻¹).1 - 1
    rw [Matrix.sub_mul, hgg]
    rfl
  rw [hWL]
  exact hrec (L ν)

private theorem cylinder_holonomy_transport_frob_le {N : ℕ} {L : Fin 4 → ℕ}
    {μ ν : Fin 4} (hμν : μ < ν) (x : Site4D L) (U : GaugeConfig N L) (τ : ℕ) :
    let xs : ℕ → Site4D L := fun s => Function.update x μ (x μ + (s : ZMod (L μ)))
    let Vτ := axisLineHolonomy μ x U τ
    let Γs : ℕ → SUN N := fun s => axisLineHolonomy ν (xs s) U (L ν)
    Real.sqrt (frobNormSq ((Vτ * Γs τ * Vτ⁻¹).1 - (Γs 0).1)) ≤
      ∑ s ∈ Finset.range τ, ∑ k ∈ Finset.range (L ν),
        Real.sqrt (frobNormSq
          ((plaquetteHolonomy U
            ⟨(Function.update (xs s) ν ((xs s) ν + (k : ZMod (L ν))), μ, ν), hμν⟩).1 - 1)) := by
  intro xs Vτ Γs
  dsimp only [Vτ]
  induction τ with
  | zero =>
      have hx0 : xs 0 = x := by
        dsimp only [xs]; rw [Nat.cast_zero, add_zero, Function.update_eq_self]
      change Real.sqrt (frobNormSq (((1 * Γs 0 * 1⁻¹ : SUN N)).1 - (Γs 0).1)) ≤ _
      simp [frobNormSq]
  | succ s ih =>
      let Vs := axisLineHolonomy μ x U s
      let us := U (xs s, μ)
      have hshift_xs : shiftSite (xs s) μ = xs (s + 1) := by
        dsimp only [xs, shiftSite]
        rw [Function.update_self, Function.update_idem]
        congr 1; push_cast; ring
      have hsplit :
          ((axisLineHolonomy μ x U (s + 1) * Γs (s + 1) *
            (axisLineHolonomy μ x U (s + 1))⁻¹).1 - (Γs 0).1) =
            (Vs.1 * ((us * Γs (s + 1) * us⁻¹).1 - (Γs s).1) * (Vs⁻¹).1) +
              ((Vs * Γs s * Vs⁻¹).1 - (Γs 0).1) := by
        have hV1 : axisLineHolonomy μ x U (s + 1) * Γs (s + 1) *
            (axisLineHolonomy μ x U (s + 1))⁻¹ =
            Vs * (us * Γs (s + 1) * us⁻¹) * Vs⁻¹ := by
          change (Vs * us) * Γs (s + 1) * (Vs * us)⁻¹ = _
          group
        rw [hV1]
        change (Vs.1 * (us * Γs (s + 1) * us⁻¹).1 * (Vs⁻¹).1) - (Γs 0).1 =
          (Vs.1 * ((us * Γs (s + 1) * us⁻¹).1 - (Γs s).1) * (Vs⁻¹).1) +
            (Vs.1 * (Γs s).1 * (Vs⁻¹).1 - (Γs 0).1)
        rw [Matrix.mul_sub, Matrix.sub_mul]
        abel
      have hstep :
          Real.sqrt (frobNormSq ((us * Γs (s + 1) * us⁻¹).1 - (Γs s).1)) ≤
            ∑ k ∈ Finset.range (L ν),
              Real.sqrt (frobNormSq
                ((plaquetteHolonomy U
                  ⟨(Function.update (xs s) ν ((xs s) ν + (k : ZMod (L ν))), μ, ν), hμν⟩).1 - 1)) := by
        have h1 := cylinder_singleStep_holonomy_frob_le hμν (xs s) U
        dsimp only [us, Γs]
        rw [← hshift_xs]
        exact h1
      rw [Finset.sum_range_succ, hsplit]
      calc Real.sqrt (frobNormSq
            ((Vs.1 * ((us * Γs (s + 1) * us⁻¹).1 - (Γs s).1) * (Vs⁻¹).1) +
              ((Vs * Γs s * Vs⁻¹).1 - (Γs 0).1)))
          ≤ Real.sqrt (frobNormSq
              (Vs.1 * ((us * Γs (s + 1) * us⁻¹).1 - (Γs s).1) * (Vs⁻¹).1)) +
              Real.sqrt (frobNormSq ((Vs * Γs s * Vs⁻¹).1 - (Γs 0).1)) :=
            sqrt_frobNormSq_add_le _ _
        _ = Real.sqrt (frobNormSq ((us * Γs (s + 1) * us⁻¹).1 - (Γs s).1)) +
              Real.sqrt (frobNormSq ((Vs * Γs s * Vs⁻¹).1 - (Γs 0).1)) := by
            rw [frobNormSq_conj_SUN Vs]
        _ ≤ _ := by linarith [hstep, ih]

private theorem norm_trace_sq_le_mul_frobNormSq {N : ℕ} (M : Matrix (Fin N) (Fin N) ℂ) :
    ‖M.trace‖ ^ 2 ≤ (N : ℝ) * frobNormSq M := by
  have h1 : ‖M.trace‖ ≤ ∑ i : Fin N, ‖M i i‖ :=
    norm_sum_le Finset.univ (fun i : Fin N => M i i)
  have h2 : ‖M.trace‖ ^ 2 ≤ (∑ i : Fin N, (1 : ℝ) * ‖M i i‖) ^ 2 := by
    simpa only [one_mul] using pow_le_pow_left₀ (norm_nonneg _) h1 2
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin N))
    (fun _ => (1 : ℝ)) (fun i => ‖M i i‖)
  have h1_sum : (∑ _i : Fin N, (1 : ℝ) ^ 2) = (N : ℝ) := by simp
  rw [h1_sum] at hcs
  have hdiag : (∑ i : Fin N, ‖M i i‖ ^ 2) ≤ frobNormSq M := by
    unfold frobNormSq
    exact Finset.sum_le_sum fun i _ =>
      Finset.single_le_sum (fun j _ => sq_nonneg ‖M i j‖) (Finset.mem_univ i)
  exact le_trans h2 (le_trans hcs (mul_le_mul_of_nonneg_left hdiag (Nat.cast_nonneg N)))

private theorem axisLineHolonomy_spatial_timeShiftConfig {N : ℕ} {L : Fin 4 → ℕ}
    (i : Fin 3) (x : Site4D L) (τ : ZMod (L 0)) (U : GaugeConfig N L) :
    ∀ k : ℕ,
      axisLineHolonomy i.succ x (timeShiftConfig τ U) k =
        axisLineHolonomy i.succ (timeShiftSite τ x) U k := by
  have hne : (0 : Fin 4) ≠ i.succ := ne_of_lt (Fin.succ_pos i)
  intro k
  induction k with
  | zero => rfl
  | succ m ih =>
      change axisLineHolonomy i.succ x (timeShiftConfig τ U) m *
          timeShiftConfig τ U
            (Function.update x i.succ (x i.succ + (m : ZMod (L i.succ))), i.succ) = _
      rw [ih, timeShiftConfig_apply]
      congr 2
      unfold timeShiftSite
      rw [Function.update_of_ne hne, Function.update_comm hne,
        Function.update_of_ne hne.symm]

private theorem isZeroSliceSpatialObservable_of_axisLineHolonomy {N : ℕ} {L : Fin 4 → ℕ}
    (i : Fin 3) {x : Site4D L} (hx0 : x 0 = 0) (f : SUN N → ℝ) :
    IsZeroSliceSpatialObservable
      (fun U : GaugeConfig N L => f (axisLineHolonomy i.succ x U (L i.succ))) := by
  intro U₁ U₂ heq
  have hne : i.succ ≠ (0 : Fin 4) := ne_of_gt (Fin.succ_pos i)
  have hall : ∀ k : ℕ, axisLineHolonomy i.succ x U₁ k = axisLineHolonomy i.succ x U₂ k := by
    intro k
    induction k with
    | zero => rfl
    | succ m ih =>
        change axisLineHolonomy i.succ x U₁ m *
            U₁ (Function.update x i.succ (x i.succ + (m : ZMod (L i.succ))), i.succ) =
          axisLineHolonomy i.succ x U₂ m *
            U₂ (Function.update x i.succ (x i.succ + (m : ZMod (L i.succ))), i.succ)
        have hx0_m : (Function.update x i.succ (x i.succ + (m : ZMod (L i.succ)))) 0 = 0 := by
          rw [Function.update_of_ne hne.symm, hx0]
        rw [ih, heq _ hne hx0_m]
  exact congrArg f (hall (L i.succ))

private theorem wilsonVariance_le_timeShift_sq_of_collarVarianceFloor {N : ℕ}
    {L : Fin 4 → ℕ} [∀ α, NeZero (L α)] {M ℓ : ℕ}
    (heven0 : L 0 = 2 * M) (hℓ1 : 1 ≤ ℓ) (hℓM : ℓ < M)
    {β q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hfloor : HasSpatialCollarConditionalVarianceFloor N L M 0 ℓ β q)
    {h : GaugeConfig N L → ℝ} (hh_cont : Continuous h)
    (hh_gauge : ∀ (γ : Site4D L → SUN N) (U : GaugeConfig N L), h (gaugeTransform γ U) = h U)
    (hh_zero : IsZeroSliceSpatialObservable h) :
    |sliceConnectedCorrelator N L β h ℓ| ≤ q * wilsonVariance N L β h ∧
      2 * (1 - q) * wilsonVariance N L β h ≤
        wilsonExpectation N L β
          (fun U => (h (timeShiftConfig (ℓ : ZMod (L 0)) U) - h U) ^ 2) := by
  let μh : ℝ := wilsonExpectation N L β h
  let hc : GaugeConfig N L → ℝ := fun U => h U - μh
  have hhc_cont : Continuous hc := hh_cont.sub continuous_const
  have hhc_gauge : ∀ (γ : Site4D L → SUN N) (U : GaugeConfig N L),
      hc (gaugeTransform γ U) = hc U := fun γ U => by
    dsimp only [hc]; rw [hh_gauge]
  have hhc_zero : IsZeroSliceSpatialObservable hc := hh_zero.sub_const μh
  have hhc_bd : ∀ U₁ U₂ : GaugeConfig N L,
      (∀ e : Link4D L, IsFoldedBoundarySpatialLink M 0 e → U₁ e = U₂ e) → hc U₁ = hc U₂ := by
    intro U₁ U₂ heq
    refine hhc_zero U₁ U₂ fun e hμ hx0 => heq e ⟨hμ, Or.inl ?_⟩
    rw [hx0, ZMod.val_zero]
  have hhc_past0 : ∀ U₁ U₂ : GaugeConfig N L,
      (∀ e : Link4D L, IsPastFoldedLink M 0 e → U₁ e = U₂ e) → hc U₁ = hc U₂ :=
    fun _ _ heq => hhc_bd _ _ fun e he => heq e he.isPastFoldedLink
  have hhc_pastm : ∀ U₁ U₂ : GaugeConfig N L,
      (∀ e : Link4D L, IsPastFoldedLink M (ℓ - 1) e → U₁ e = U₂ e) → hc U₁ = hc U₂ :=
    fun _ _ heq => hhc_past0 _ _ fun e he => heq e (IsPastFoldedLink.mono (Nat.zero_le _) he)
  have hhc_mean : wilsonExpectation N L β hc = 0 := by
    have h1 : hc = fun U => h U + (-μh) := by funext U; dsimp only [hc]; ring
    rw [h1, wilsonExpectation_add β hh_cont continuous_const, wilsonExpectation_const]
    dsimp only [μh]; ring
  have hvar_hc : wilsonVariance N L β hc = wilsonVariance N L β h := by
    unfold wilsonVariance
    rw [hhc_mean]
    congr 1; funext U; dsimp only [hc, μh]; ring
  have hvar_hc_sq : wilsonVariance N L β hc = wilsonExpectation N L β (fun U => (hc U) ^ 2) := by
    unfold wilsonVariance
    rw [hhc_mean]
    congr 1; funext U; ring
  have hcorr_hc : ∀ τ : ℕ, sliceConnectedCorrelator N L β hc τ = sliceConnectedCorrelator N L β h τ := by
    intro τ
    unfold sliceConnectedCorrelator
    rw [hhc_mean]
    congr 1; funext U; dsimp only [hc, μh]; ring
  let Tℓ := blockFoldedTransfer M 0 β ℓ hc
  have hT_eq : Tℓ = foldedTransfer M (ℓ - 1) β hc := by
    dsimp only [Tℓ]
    have h := blockFoldedTransfer_eq_foldedTransfer_last heven0 hℓ1 (by omega : 0 + ℓ ≤ M) β
      hhc_cont hhc_past0
    simpa only [zero_add] using h
  have hT_mean : wilsonExpectation N L β Tℓ = 0 := by
    rw [hT_eq, wilsonExpectation_foldedTransfer heven0 (by omega : ℓ - 1 < M) β hhc_cont hhc_pastm,
      hhc_mean]
  have hvar_T_sq : wilsonVariance N L β Tℓ = wilsonExpectation N L β (fun U => (Tℓ U) ^ 2) := by
    unfold wilsonVariance
    rw [hT_mean]
    congr 1; funext U; ring
  have hpyth :
      wilsonExpectation N L β (fun U => (hc U - Tℓ U) ^ 2) + wilsonVariance N L β Tℓ =
        wilsonVariance N L β hc := by
    rw [hvar_T_sq, hvar_hc_sq, hT_eq]
    exact wilsonExpectation_foldedTransfer_pythagoras heven0 (by omega : ℓ - 1 < M) β
      hhc_cont hhc_pastm
  have hfl := hfloor hc hhc_cont hhc_gauge hhc_bd
  have hvarT_le : wilsonVariance N L β Tℓ ≤ q ^ 2 * wilsonVariance N L β h := by
    change (1 - q ^ 2) * wilsonVariance N L β hc ≤
      wilsonExpectation N L β (fun U => (hc U - Tℓ U) ^ 2) at hfl
    nlinarith [hfl, hpyth, hvar_hc]
  have hrat := (wilsonVariance_blockFoldedTransfer_ge_correlator_ratio
    heven0 hℓ1 hℓM β hhc_zero hhc_cont).2.2.2.2.1
  rw [hcorr_hc ℓ, hcorr_hc 0] at hrat
  have hcorr0_eq : sliceConnectedCorrelator N L β h 0 = wilsonVariance N L β h := by
    unfold sliceConnectedCorrelator wilsonVariance
    have h0 : ((0 : ℕ) : ZMod (L 0)) = 0 := Nat.cast_zero
    simp_rw [h0, timeShiftConfig_zero, sq]
  rw [hcorr0_eq] at hrat
  have hvar_nn : 0 ≤ wilsonVariance N L β h := by
    unfold wilsonVariance
    exact div_nonneg
      (integral_nonneg fun U => mul_nonneg (sq_nonneg _) (le_of_lt (boltzmannWeight_pos β U)))
      (le_of_lt (partitionFunction_pos N L β))
  have hsq_le : (sliceConnectedCorrelator N L β h ℓ) ^ 2 ≤ (q * wilsonVariance N L β h) ^ 2 := by
    calc (sliceConnectedCorrelator N L β h ℓ) ^ 2
        ≤ wilsonVariance N L β h * wilsonVariance N L β Tℓ := hrat
      _ ≤ wilsonVariance N L β h * (q ^ 2 * wilsonVariance N L β h) :=
          mul_le_mul_of_nonneg_left hvarT_le hvar_nn
      _ = (q * wilsonVariance N L β h) ^ 2 := by ring
  have habs : |sliceConnectedCorrelator N L β h ℓ| ≤ q * wilsonVariance N L β h := by
    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (mul_nonneg hq0 hvar_nn)]
    exact Real.sqrt_le_sqrt hsq_le
  have hdiff_id :
      wilsonExpectation N L β (fun U => (h (timeShiftConfig (ℓ : ZMod (L 0)) U) - h U) ^ 2) =
        2 * (wilsonVariance N L β h - sliceConnectedCorrelator N L β h ℓ) := by
    let hcℓ : GaugeConfig N L → ℝ := fun U => hc (timeShiftConfig (ℓ : ZMod (L 0)) U)
    have hhcℓ_cont : Continuous hcℓ := hhc_cont.comp (continuous_timeShiftConfig _)
    have hexp : (fun U : GaugeConfig N L => (h (timeShiftConfig (ℓ : ZMod (L 0)) U) - h U) ^ 2) =
        fun U => ((hcℓ U) ^ 2 + (hc U) ^ 2) + (-2 : ℝ) * (hc U * hcℓ U) := by
      funext U; dsimp only [hcℓ, hc]; ring
    rw [hexp,
      wilsonExpectation_add β
        (f := fun U => (hcℓ U) ^ 2 + (hc U) ^ 2)
        (g := fun U => (-2 : ℝ) * (hc U * hcℓ U))
        ((hhcℓ_cont.pow 2).add (hhc_cont.pow 2))
        (continuous_const.mul (hhc_cont.mul hhcℓ_cont)),
      wilsonExpectation_add β
        (f := fun U => (hcℓ U) ^ 2) (g := fun U => (hc U) ^ 2)
        (hhcℓ_cont.pow 2) (hhc_cont.pow 2),
      wilsonExpectation_const_mul]
    have hshift_sq :
        wilsonExpectation N L β (fun U => (hcℓ U) ^ 2) =
          wilsonExpectation N L β (fun U => (hc U) ^ 2) :=
      wilsonExpectation_timeShiftConfig β (ℓ : ZMod (L 0)) (fun U => (hc U) ^ 2)
    have hcross :
        wilsonExpectation N L β (fun U => hc U * hcℓ U) = sliceConnectedCorrelator N L β h ℓ := by
      rw [← hcorr_hc ℓ]
      unfold sliceConnectedCorrelator
      rw [hhc_mean]
      congr 1; funext U; dsimp only [hcℓ]; ring
    rw [hshift_sq, ← hvar_hc_sq, hvar_hc, hcross]
    ring
  have hle_corr : sliceConnectedCorrelator N L β h ℓ ≤ q * wilsonVariance N L β h :=
    le_trans (le_abs_self _) habs
  refine ⟨habs, ?_⟩
  rw [hdiff_id]
  have hpos_1q : 0 < 1 - q := by linarith
  nlinarith

/-- **Non-Abelian Periodic Cylinder Trace-Difference Bound and Torellon–Collar Confinement Bridge**:
For every spatial direction `i : Fin 3`, basepoint `x : Site4D L`, and `N ≥ 2`:
1. **Deterministic Cylinder Trace-Difference Bound**: across Euclidean time lag `τ : ℕ`, matrix
   trace cyclicity cancels the temporal parallel-transport line `V_τ` across the periodic spatial
   wrap `((L i.succ : ℕ) : ZMod (L i.succ)) = 0`, yielding
   `‖P_i(θ_τ U) - P_i(U)‖² ≤ ((τ L_{i+1}) / N) ∑_{s < τ} ∑_{k < L_{i+1}} ‖U_{p_{s,k}} - I_N‖_F²`.
2. **Weak-Coupling Cylinder Drift Decay**: on even 4D periodic tori `L μ = 2 * M μ` (`2 ≤ M μ`,
   `1 ≤ β`, `∀ j : Fin 3, Real.log β ≤ L j.succ`),
   `𝔼_β[‖P_i(θ_τ U) - P_i(U)‖²] ≤ 2 · stage1CancelRate N · (τ L_{i+1})² / β`.
3. **Exact Torellon–Collar Confinement Bridge**: when `x 0 = 0`, `L 0 = 2 * M 0`, `1 ≤ ℓ < M 0`,
   `0 ≤ q < 1`, and `HasSpatialCollarConditionalVarianceFloor N L (M 0) 0 ℓ β q` holds:
   - `2 (1 - q) 𝔼_β[‖P_i(U)‖²] ≤ 𝔼_β[‖P_i(θ_ℓ U) - P_i(U)‖²]` at every coupling `β ∈ ℝ`; and
   - under the weak-coupling hypotheses of (2),
     `𝔼_β[‖P_i(U)‖²] ≤ stage1CancelRate N · (ℓ L_{i+1})² / ((1 - q) β)`. -/
theorem spatialPolyakovLoop_timeShift_and_collarVariance_bridge {N : ℕ} (hN : 2 ≤ N)
    {L : Fin 4 → ℕ} [∀ α, NeZero (L α)] (i : Fin 3) (x : Site4D L) :
    let h0i : (0 : Fin 4) < i.succ := Fin.succ_pos i
    (∀ (τ : ℕ) (U : GaugeConfig N L),
      ‖axisPolyakovLoopC i.succ x (timeShiftConfig (τ : ZMod (L 0)) U) -
          axisPolyakovLoopC i.succ x U‖ ^ 2 ≤
        (((τ * L i.succ : ℕ) : ℝ) / (N : ℝ)) *
          ∑ s ∈ Finset.range τ, ∑ k ∈ Finset.range (L i.succ),
            frobNormSq
              ((plaquetteHolonomy U
                ⟨(Function.update (Function.update x 0 (x 0 + (s : ZMod (L 0))))
                    i.succ (x i.succ + (k : ZMod (L i.succ))), 0, i.succ), h0i⟩).1 - 1)) ∧
    (∀ {M : Fin 4 → ℕ} (_heven : ∀ α : Fin 4, L α = 2 * M α) (_hM2 : ∀ α : Fin 4, 2 ≤ M α)
        {β : ℝ} (_hβ : 1 ≤ β) (_hlogLs : ∀ j : Fin 3, Real.log β ≤ (L j.succ : ℝ)) (τ : ℕ),
      wilsonExpectation N L β
          (fun U => ‖axisPolyakovLoopC i.succ x (timeShiftConfig (τ : ZMod (L 0)) U) -
            axisPolyakovLoopC i.succ x U‖ ^ 2) ≤
        (2 * stage1CancelRate N * ((τ * L i.succ : ℕ) : ℝ) ^ 2) / β) ∧
    (x 0 = 0 →
      ∀ {M0 ℓ : ℕ} (_heven0 : L 0 = 2 * M0) (_hℓ1 : 1 ≤ ℓ) (_hℓM : ℓ < M0)
        {β q : ℝ} (_hq0 : 0 ≤ q) (_hq1 : q < 1),
        HasSpatialCollarConditionalVarianceFloor N L M0 0 ℓ β q →
          2 * (1 - q) *
              wilsonExpectation N L β (fun U => ‖axisPolyakovLoopC i.succ x U‖ ^ 2) ≤
            wilsonExpectation N L β
              (fun U => ‖axisPolyakovLoopC i.succ x (timeShiftConfig (ℓ : ZMod (L 0)) U) -
                axisPolyakovLoopC i.succ x U‖ ^ 2) ∧
          (∀ {M : Fin 4 → ℕ}, (∀ α : Fin 4, L α = 2 * M α) → (∀ α : Fin 4, 2 ≤ M α) →
            1 ≤ β → (∀ j : Fin 3, Real.log β ≤ (L j.succ : ℝ)) →
              wilsonExpectation N L β (fun U => ‖axisPolyakovLoopC i.succ x U‖ ^ 2) ≤
                (stage1CancelRate N * ((ℓ * L i.succ : ℕ) : ℝ) ^ 2) / ((1 - q) * β))) := by
  intro h0i
  have hN1 : 1 ≤ N := by omega
  have hNr_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hNr_ne : (N : ℝ) ≠ 0 := ne_of_gt hNr_pos
  have hne_0i : (0 : Fin 4) ≠ i.succ := ne_of_lt h0i
  have hdet : ∀ (τ : ℕ) (U : GaugeConfig N L),
      ‖axisPolyakovLoopC i.succ x (timeShiftConfig (τ : ZMod (L 0)) U) -
          axisPolyakovLoopC i.succ x U‖ ^ 2 ≤
        (((τ * L i.succ : ℕ) : ℝ) / (N : ℝ)) *
          ∑ s ∈ Finset.range τ, ∑ k ∈ Finset.range (L i.succ),
            frobNormSq
              ((plaquetteHolonomy U
                ⟨(Function.update (Function.update x 0 (x 0 + (s : ZMod (L 0))))
                    i.succ (x i.succ + (k : ZMod (L i.succ))), 0, i.succ), h0i⟩).1 - 1) := by
    intro τ U
    let xs : ℕ → Site4D L := fun s => Function.update x 0 (x 0 + (s : ZMod (L 0)))
    let Vτ := axisLineHolonomy 0 x U τ
    let Γ0 := axisLineHolonomy i.succ (xs 0) U (L i.succ)
    let Γτ := axisLineHolonomy i.succ (xs τ) U (L i.succ)
    have hxs0 : xs 0 = x := by
      dsimp only [xs]; rw [Nat.cast_zero, add_zero, Function.update_eq_self]
    have hxsτ : xs τ = timeShiftSite (τ : ZMod (L 0)) x := rfl
    have hP_shift :
        axisPolyakovLoopC i.succ x (timeShiftConfig (τ : ZMod (L 0)) U) =
          ((Vτ * Γτ * Vτ⁻¹).1.trace) / (N : ℂ) := by
      unfold axisPolyakovLoopC
      rw [axisLineHolonomy_spatial_timeShiftConfig i x (τ : ZMod (L 0)) U (L i.succ), ← hxsτ]
      congr 1
      change Γτ.1.trace = (Vτ.1 * Γτ.1 * (Vτ⁻¹).1).trace
      rw [Matrix.trace_mul_cycle]
      have hinv : (Vτ⁻¹ * Vτ).1 = (1 : Matrix (Fin N) (Fin N) ℂ) := by
        rw [inv_mul_cancel]; rfl
      change Γτ.1.trace = ((Vτ⁻¹ * Vτ).1 * Γτ.1).trace
      rw [hinv, Matrix.one_mul]
    have hP0 : axisPolyakovLoopC i.succ x U = (Γ0.1.trace) / (N : ℂ) := by
      unfold axisPolyakovLoopC; rw [← hxs0]
    have hdiff_tr :
        axisPolyakovLoopC i.succ x (timeShiftConfig (τ : ZMod (L 0)) U) -
          axisPolyakovLoopC i.succ x U =
          (((Vτ * Γτ * Vτ⁻¹).1 - Γ0.1).trace) / (N : ℂ) := by
      rw [hP_shift, hP0, ← sub_div, Matrix.trace_sub]
    have hnorm_le :
        ‖axisPolyakovLoopC i.succ x (timeShiftConfig (τ : ZMod (L 0)) U) -
            axisPolyakovLoopC i.succ x U‖ ^ 2 ≤
          frobNormSq ((Vτ * Γτ * Vτ⁻¹).1 - Γ0.1) / (N : ℝ) := by
      rw [hdiff_tr, norm_div, Complex.norm_natCast, div_pow]
      calc ‖((Vτ * Γτ * Vτ⁻¹).1 - Γ0.1).trace‖ ^ 2 / (N : ℝ) ^ 2
          ≤ ((N : ℝ) * frobNormSq ((Vτ * Γτ * Vτ⁻¹).1 - Γ0.1)) / (N : ℝ) ^ 2 :=
            div_le_div_of_nonneg_right (norm_trace_sq_le_mul_frobNormSq _) (sq_nonneg _)
        _ = frobNormSq ((Vτ * Γτ * Vτ⁻¹).1 - Γ0.1) / (N : ℝ) := by
            field_simp [hNr_ne]
    have hcyl := cylinder_holonomy_transport_frob_le h0i x U τ
    dsimp only at hcyl
    have hcoord_upd : ∀ s : ℕ,
        (Function.update x 0 (x 0 + (s : ZMod (L 0)))) i.succ = x i.succ := fun _ =>
      Function.update_of_ne hne_0i.symm _ x
    simp_rw [hcoord_upd] at hcyl
    let S : Finset (ℕ × ℕ) := Finset.range τ ×ˢ Finset.range (L i.succ)
    let g : ℕ × ℕ → ℝ := fun sk =>
      Real.sqrt (frobNormSq
        ((plaquetteHolonomy U
          ⟨(Function.update (xs sk.1) i.succ (x i.succ + (sk.2 : ZMod (L i.succ))),
            0, i.succ), h0i⟩).1 - 1))
    have hsum_prod :
        (∑ s ∈ Finset.range τ, ∑ k ∈ Finset.range (L i.succ),
          Real.sqrt (frobNormSq
            ((plaquetteHolonomy U
              ⟨(Function.update (xs s) i.succ (x i.succ + (k : ZMod (L i.succ))),
                0, i.succ), h0i⟩).1 - 1))) = ∑ sk ∈ S, (1 : ℝ) * g sk := by
      dsimp only [S, g]
      rw [Finset.sum_product]
      simp only [one_mul]
    have hsq_cyl :
        frobNormSq ((Vτ * Γτ * Vτ⁻¹).1 - Γ0.1) ≤ (∑ sk ∈ S, (1 : ℝ) * g sk) ^ 2 := by
      rw [← hsum_prod]
      dsimp only [Vτ, Γτ, Γ0, xs]
      have hnn := frobNormSq_nonneg
        ((axisLineHolonomy 0 x U τ *
            axisLineHolonomy i.succ (Function.update x 0 (x 0 + (τ : ZMod (L 0)))) U (L i.succ) *
            (axisLineHolonomy 0 x U τ)⁻¹).1 -
          (axisLineHolonomy i.succ (Function.update x 0 (x 0 + ((0 : ℕ) : ZMod (L 0)))) U
            (L i.succ)).1)
      simpa only [Real.sq_sqrt hnn] using pow_le_pow_left₀ (Real.sqrt_nonneg _) hcyl 2
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ)) g
    have hcard_S : (∑ _sk ∈ S, (1 : ℝ) ^ 2) = ((τ * L i.succ : ℕ) : ℝ) := by
      dsimp only [S]
      rw [Finset.sum_const, Finset.card_product, Finset.card_range, Finset.card_range,
        one_pow, nsmul_eq_mul, mul_one]
    have hg_sq : (∑ sk ∈ S, (g sk) ^ 2) =
        ∑ s ∈ Finset.range τ, ∑ k ∈ Finset.range (L i.succ),
          frobNormSq
            ((plaquetteHolonomy U
              ⟨(Function.update (xs s) i.succ (x i.succ + (k : ZMod (L i.succ))),
                0, i.succ), h0i⟩).1 - 1) := by
      dsimp only [S, g]
      rw [Finset.sum_product]
      exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun k _ =>
        Real.sq_sqrt (frobNormSq_nonneg _)
    rw [hcard_S, hg_sq] at hcs
    have hfrob_le := le_trans hsq_cyl hcs
    calc ‖axisPolyakovLoopC i.succ x (timeShiftConfig (τ : ZMod (L 0)) U) -
            axisPolyakovLoopC i.succ x U‖ ^ 2
        ≤ frobNormSq ((Vτ * Γτ * Vτ⁻¹).1 - Γ0.1) / (N : ℝ) := hnorm_le
      _ ≤ (((τ * L i.succ : ℕ) : ℝ) *
            ∑ s ∈ Finset.range τ, ∑ k ∈ Finset.range (L i.succ),
              frobNormSq
                ((plaquetteHolonomy U
                  ⟨(Function.update (xs s) i.succ (x i.succ + (k : ZMod (L i.succ))),
                    0, i.succ), h0i⟩).1 - 1)) / (N : ℝ) :=
          div_le_div_of_nonneg_right hfrob_le (le_of_lt hNr_pos)
      _ = _ := by rw [mul_div_right_comm]
  have hwc : ∀ {M : Fin 4 → ℕ} (_heven : ∀ α : Fin 4, L α = 2 * M α) (_hM2 : ∀ α : Fin 4, 2 ≤ M α)
      {β : ℝ} (_hβ : 1 ≤ β) (_hlogLs : ∀ j : Fin 3, Real.log β ≤ (L j.succ : ℝ)) (τ : ℕ),
      wilsonExpectation N L β
          (fun U => ‖axisPolyakovLoopC i.succ x (timeShiftConfig (τ : ZMod (L 0)) U) -
            axisPolyakovLoopC i.succ x U‖ ^ 2) ≤
        (2 * stage1CancelRate N * ((τ * L i.succ : ℕ) : ℝ) ^ 2) / β := by
    intro M heven hM2 β hβ hlogLs τ
    have hβ_pos : 0 < β := lt_of_lt_of_le zero_lt_one hβ
    have hZ_pos : 0 < partitionFunction N L β := partitionFunction_pos N L β
    have hcontP := continuous_axisPolyakovLoopC (N := N) i.succ x
    have hcont_lhs : Continuous (fun U : GaugeConfig N L =>
        ‖axisPolyakovLoopC i.succ x (timeShiftConfig (τ : ZMod (L 0)) U) -
          axisPolyakovLoopC i.succ x U‖ ^ 2) :=
      (((hcontP.comp (continuous_timeShiftConfig _)).sub hcontP).norm).pow 2
    have hcont_frob_p : ∀ p : Plaquette4D L,
        Continuous (fun U : GaugeConfig N L => frobNormSq ((plaquetteHolonomy U p).1 - 1)) := by
      intro p
      unfold frobNormSq
      refine continuous_finsetSum Finset.univ fun a _ =>
        continuous_finsetSum Finset.univ fun b _ => ?_
      have hmat : Continuous (fun U : GaugeConfig N L => (plaquetteHolonomy U p).1 - 1) :=
        (continuous_subtype_val.comp (continuous_plaquetteHolonomy p)).sub continuous_const
      have hent : Continuous (fun U : GaugeConfig N L => ((plaquetteHolonomy U p).1 - 1) a b) :=
        (continuous_apply b).comp ((continuous_apply a).comp hmat)
      exact (hent.norm).pow 2
    let p_sk : ℕ → ℕ → Plaquette4D L := fun s k =>
      ⟨(Function.update (Function.update x 0 (x 0 + (s : ZMod (L 0))))
          i.succ (x i.succ + (k : ZMod (L i.succ))), 0, i.succ), h0i⟩
    have hcont_rhs : Continuous (fun U : GaugeConfig N L =>
        (((τ * L i.succ : ℕ) : ℝ) / (N : ℝ)) *
          ∑ s ∈ Finset.range τ, ∑ k ∈ Finset.range (L i.succ),
            frobNormSq ((plaquetteHolonomy U (p_sk s k)).1 - 1)) :=
      continuous_const.mul
        (continuous_finsetSum (Finset.range τ) fun s _ =>
          continuous_finsetSum (Finset.range (L i.succ)) fun k _ => hcont_frob_p (p_sk s k))
    have hmono :
        wilsonExpectation N L β
            (fun U => ‖axisPolyakovLoopC i.succ x (timeShiftConfig (τ : ZMod (L 0)) U) -
              axisPolyakovLoopC i.succ x U‖ ^ 2) ≤
          wilsonExpectation N L β
            (fun U => (((τ * L i.succ : ℕ) : ℝ) / (N : ℝ)) *
              ∑ s ∈ Finset.range τ, ∑ k ∈ Finset.range (L i.succ),
                frobNormSq ((plaquetteHolonomy U (p_sk s k)).1 - 1)) := by
      unfold wilsonExpectation
      exact div_le_div_of_nonneg_right
        (integral_mono
          ((hcont_lhs.mul (continuous_boltzmannWeight β)).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _))
          ((hcont_rhs.mul (continuous_boltzmannWeight β)).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _))
          fun U => mul_le_mul_of_nonneg_right (hdet τ U) (le_of_lt (boltzmannWeight_pos β U)))
        (le_of_lt hZ_pos)
    have hsum_exp : ∀ (A : Finset ℕ) (f : ℕ → GaugeConfig N L → ℝ),
        (∀ a ∈ A, Continuous (f a)) →
          wilsonExpectation N L β (fun U => ∑ a ∈ A, f a U) =
            ∑ a ∈ A, wilsonExpectation N L β (f a) := by
      intro A f hf
      classical
      induction A using Finset.induction_on with
      | empty =>
          have h0 : (fun _U : GaugeConfig N L => ∑ a ∈ (∅ : Finset ℕ), f a _U) = fun _ => 0 := by
            funext _; simp
          rw [h0, wilsonExpectation_const]; simp
      | @insert a B ha ih =>
          have hadd : (fun U : GaugeConfig N L => ∑ b ∈ insert a B, f b U) =
              fun U => f a U + ∑ b ∈ B, f b U := by
            funext U; exact Finset.sum_insert ha
          rw [hadd,
            wilsonExpectation_add β (hf a (Finset.mem_insert_self a B))
              (continuous_finsetSum B fun b hb => hf b (Finset.mem_insert_of_mem hb)),
            ih (fun b hb => hf b (Finset.mem_insert_of_mem hb)), Finset.sum_insert ha]
    have hp_each : ∀ p : Plaquette4D L,
        wilsonExpectation N L β (fun U => frobNormSq ((plaquetteHolonomy U p).1 - 1)) ≤
          (2 * (N : ℝ) * stage1CancelRate N) / β := by
      intro p
      have hdef := individual_plaquetteDefect_le_inv_beta hN heven hM2 hβ hlogLs p
      have hcont_tr : Continuous (fun U : GaugeConfig N L =>
          (plaquetteHolonomy U p).1.trace.re / (N : ℝ)) := by
        have htr : Continuous (fun U : GaugeConfig N L => (plaquetteHolonomy U p).1.trace) := by
          have hmat : Continuous (fun U : GaugeConfig N L => (plaquetteHolonomy U p).1) :=
            continuous_subtype_val.comp (continuous_plaquetteHolonomy p)
          have hdiag : ∀ a : Fin N,
              Continuous (fun U : GaugeConfig N L => (plaquetteHolonomy U p).1 a a) :=
            fun a => (continuous_apply a).comp ((continuous_apply a).comp hmat)
          simpa only [Matrix.trace, Matrix.diag] using
            continuous_finsetSum Finset.univ fun a _ => hdiag a
        exact (Complex.continuous_re.comp htr).div_const (N : ℝ)
      have hpt : (fun U : GaugeConfig N L => frobNormSq ((plaquetteHolonomy U p).1 - 1)) =
          fun U => (2 * (N : ℝ)) * (1 - (plaquetteHolonomy U p).1.trace.re / (N : ℝ)) := by
        funext U
        have h := plaquetteDefect_eq_frobNormSq_div hN1 (plaquetteHolonomy U p)
        rw [h]; field_simp [hNr_ne]
      rw [hpt, wilsonExpectation_const_mul]
      have h1 : (fun U : GaugeConfig N L => 1 - (plaquetteHolonomy U p).1.trace.re / (N : ℝ)) =
          fun U => (1 : ℝ) + (-1 : ℝ) * ((plaquetteHolonomy U p).1.trace.re / (N : ℝ)) := by
        funext U; ring
      rw [h1,
        wilsonExpectation_add β (f := fun _ => (1 : ℝ))
          (g := fun U => (-1 : ℝ) * ((plaquetteHolonomy U p).1.trace.re / (N : ℝ)))
          continuous_const (continuous_const.mul hcont_tr),
        wilsonExpectation_const, wilsonExpectation_const_mul]
      have hrew : (1 : ℝ) + (-1 : ℝ) *
          wilsonExpectation N L β (fun U => (plaquetteHolonomy U p).1.trace.re / (N : ℝ)) =
          1 - wilsonExpectation N L β (fun U => (plaquetteHolonomy U p).1.trace.re / (N : ℝ)) := by
        ring
      rw [hrew]
      calc 2 * (N : ℝ) *
            (1 - wilsonExpectation N L β (fun U => (plaquetteHolonomy U p).1.trace.re / (N : ℝ)))
          ≤ 2 * (N : ℝ) * (stage1CancelRate N / β) :=
            mul_le_mul_of_nonneg_left hdef (by positivity)
        _ = (2 * (N : ℝ) * stage1CancelRate N) / β := by ring
    rw [wilsonExpectation_const_mul,
      hsum_exp (Finset.range τ)
        (fun s U => ∑ k ∈ Finset.range (L i.succ),
          frobNormSq ((plaquetteHolonomy U (p_sk s k)).1 - 1))
        (fun s _ => continuous_finsetSum _ fun k _ => hcont_frob_p (p_sk s k))] at hmono
    have hinner_le :
        (∑ s ∈ Finset.range τ,
            wilsonExpectation N L β (fun U =>
              ∑ k ∈ Finset.range (L i.succ),
                frobNormSq ((plaquetteHolonomy U (p_sk s k)).1 - 1))) ≤
          ((τ * L i.succ : ℕ) : ℝ) * ((2 * (N : ℝ) * stage1CancelRate N) / β) := by
      calc (∑ s ∈ Finset.range τ,
              wilsonExpectation N L β (fun U =>
                ∑ k ∈ Finset.range (L i.succ),
                  frobNormSq ((plaquetteHolonomy U (p_sk s k)).1 - 1)))
          = ∑ s ∈ Finset.range τ, ∑ k ∈ Finset.range (L i.succ),
              wilsonExpectation N L β (fun U =>
                frobNormSq ((plaquetteHolonomy U (p_sk s k)).1 - 1)) := by
            refine Finset.sum_congr rfl fun s _ => ?_
            exact hsum_exp (Finset.range (L i.succ))
              (fun k U => frobNormSq ((plaquetteHolonomy U (p_sk s k)).1 - 1))
              (fun k _ => hcont_frob_p (p_sk s k))
        _ ≤ ∑ _s ∈ Finset.range τ, ∑ _k ∈ Finset.range (L i.succ),
              ((2 * (N : ℝ) * stage1CancelRate N) / β) :=
            Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun k _ => hp_each (p_sk s k)
        _ = ((τ * L i.succ : ℕ) : ℝ) * ((2 * (N : ℝ) * stage1CancelRate N) / β) := by
            simp [Nat.cast_mul, mul_assoc]
    calc wilsonExpectation N L β
          (fun U => ‖axisPolyakovLoopC i.succ x (timeShiftConfig (τ : ZMod (L 0)) U) -
            axisPolyakovLoopC i.succ x U‖ ^ 2)
        ≤ (((τ * L i.succ : ℕ) : ℝ) / (N : ℝ)) *
            (((τ * L i.succ : ℕ) : ℝ) * ((2 * (N : ℝ) * stage1CancelRate N) / β)) :=
          le_trans hmono (mul_le_mul_of_nonneg_left hinner_le (by positivity))
      _ = (2 * stage1CancelRate N * ((τ * L i.succ : ℕ) : ℝ) ^ 2) / β := by
          field_simp [hNr_ne, ne_of_gt hβ_pos]
  refine ⟨hdet, hwc, ?_⟩
  intro hx0 M0 ℓ heven0 hℓ1 hℓM β q hq0 hq1 hfloor
  let Pre : GaugeConfig N L → ℝ := fun U => (axisPolyakovLoopC i.succ x U).re
  let Pim : GaugeConfig N L → ℝ := fun U => (axisPolyakovLoopC i.succ x U).im
  have hcontP := continuous_axisPolyakovLoopC (N := N) i.succ x
  have hPre_cont : Continuous Pre := Complex.continuous_re.comp hcontP
  have hPim_cont : Continuous Pim := Complex.continuous_im.comp hcontP
  have hcenter := wilsonExpectationC_axisPolyakovLoopC_eq_zero hN β i.succ x
  have hPre_gauge : ∀ (γ : Site4D L → SUN N) (U : GaugeConfig N L),
      Pre (gaugeTransform γ U) = Pre U := fun γ U => by
    dsimp only [Pre]; rw [hcenter.1 γ U]
  have hPim_gauge : ∀ (γ : Site4D L → SUN N) (U : GaugeConfig N L),
      Pim (gaugeTransform γ U) = Pim U := fun γ U => by
    dsimp only [Pim]; rw [hcenter.1 γ U]
  have hPre_zero : IsZeroSliceSpatialObservable Pre :=
    isZeroSliceSpatialObservable_of_axisLineHolonomy i hx0
      (fun W => (W.1.trace / (N : ℂ)).re)
  have hPim_zero : IsZeroSliceSpatialObservable Pim :=
    isZeroSliceSpatialObservable_of_axisLineHolonomy i hx0
      (fun W => (W.1.trace / (N : ℂ)).im)
  have hre_br := (wilsonVariance_le_timeShift_sq_of_collarVarianceFloor
    heven0 hℓ1 hℓM hq0 hq1 hfloor hPre_cont hPre_gauge hPre_zero).2
  have him_br := (wilsonVariance_le_timeShift_sq_of_collarVarianceFloor
    heven0 hℓ1 hℓM hq0 hq1 hfloor hPim_cont hPim_gauge hPim_zero).2
  have hvar_sum :
      wilsonVariance N L β Pre + wilsonVariance N L β Pim =
        wilsonExpectation N L β (fun U => ‖axisPolyakovLoopC i.succ x U‖ ^ 2) := by
    unfold wilsonVariance
    have hmean_re : wilsonExpectation N L β Pre = 0 := hcenter.2.2.1
    have hmean_im : wilsonExpectation N L β Pim = 0 := hcenter.2.2.2
    rw [hmean_re, hmean_im,
      ← wilsonExpectation_add β
        (f := fun U => (Pre U - 0) ^ 2) (g := fun U => (Pim U - 0) ^ 2)
        ((hPre_cont.sub continuous_const).pow 2)
        ((hPim_cont.sub continuous_const).pow 2)]
    congr 1; funext U
    dsimp only [Pre, Pim]
    rw [sub_zero, sub_zero, Complex.sq_norm, Complex.normSq_apply]
    ring
  have hdiff_sum :
      wilsonExpectation N L β (fun U => (Pre (timeShiftConfig (ℓ : ZMod (L 0)) U) - Pre U) ^ 2) +
        wilsonExpectation N L β (fun U => (Pim (timeShiftConfig (ℓ : ZMod (L 0)) U) - Pim U) ^ 2) =
      wilsonExpectation N L β
        (fun U => ‖axisPolyakovLoopC i.succ x (timeShiftConfig (ℓ : ZMod (L 0)) U) -
          axisPolyakovLoopC i.succ x U‖ ^ 2) := by
    rw [← wilsonExpectation_add β
      (f := fun U => (Pre (timeShiftConfig (ℓ : ZMod (L 0)) U) - Pre U) ^ 2)
      (g := fun U => (Pim (timeShiftConfig (ℓ : ZMod (L 0)) U) - Pim U) ^ 2)
      (((hPre_cont.comp (continuous_timeShiftConfig _)).sub hPre_cont).pow 2)
      (((hPim_cont.comp (continuous_timeShiftConfig _)).sub hPim_cont).pow 2)]
    congr 1; funext U
    dsimp only [Pre, Pim]
    rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
    ring
  have hbridge_gen :
      2 * (1 - q) * wilsonExpectation N L β (fun U => ‖axisPolyakovLoopC i.succ x U‖ ^ 2) ≤
        wilsonExpectation N L β
          (fun U => ‖axisPolyakovLoopC i.succ x (timeShiftConfig (ℓ : ZMod (L 0)) U) -
            axisPolyakovLoopC i.succ x U‖ ^ 2) := by
    rw [← hvar_sum, mul_add, ← hdiff_sum]
    exact add_le_add hre_br him_br
  refine ⟨hbridge_gen, ?_⟩
  intro M heven hM2 hβ hlogLs
  have hdrift := hwc heven hM2 hβ hlogLs ℓ
  have h1q_pos : 0 < 1 - q := by linarith
  have hβ_pos : 0 < β := lt_of_lt_of_le zero_lt_one hβ
  have h2_1q_pos : 0 < 2 * (1 - q) := by positivity
  have hcomb := le_trans hbridge_gen hdrift
  rw [← le_div_iff₀' h2_1q_pos] at hcomb
  calc wilsonExpectation N L β (fun U => ‖axisPolyakovLoopC i.succ x U‖ ^ 2)
      ≤ ((2 * stage1CancelRate N * ((ℓ * L i.succ : ℕ) : ℝ) ^ 2) / β) / (2 * (1 - q)) := hcomb
    _ = (stage1CancelRate N * ((ℓ * L i.succ : ℕ) : ℝ) ^ 2) / ((1 - q) * β) := by
        field_simp [ne_of_gt h1q_pos, ne_of_gt hβ_pos]

private theorem torus2DSheetPlaquettes_injOn {L : Fin 4 → ℕ} [∀ α, NeZero (L α)]
    {μ ν : Fin 4} (hμν : μ < ν) (x : Site4D L) :
    Set.InjOn
      (fun sk : ℕ × ℕ =>
        (⟨(Function.update (Function.update x μ (x μ + (sk.1 : ZMod (L μ))))
            ν (x ν + (sk.2 : ZMod (L ν))), μ, ν), hμν⟩ : Plaquette4D L))
      ↑(Finset.range (L μ) ×ˢ Finset.range (L ν)) := by
  have hne : μ ≠ ν := ne_of_lt hμν
  intro sk₁ hsk₁ sk₂ hsk₂ heq
  rcases Finset.mem_product.mp hsk₁ with ⟨hs₁, hk₁⟩
  rcases Finset.mem_product.mp hsk₂ with ⟨hs₂, hk₂⟩
  have hs₁_lt : sk₁.1 < L μ := Finset.mem_range.mp hs₁
  have hk₁_lt : sk₁.2 < L ν := Finset.mem_range.mp hk₁
  have hs₂_lt : sk₂.1 < L μ := Finset.mem_range.mp hs₂
  have hk₂_lt : sk₂.2 < L ν := Finset.mem_range.mp hk₂
  have hsite := congrArg (fun p : Plaquette4D L => p.1.1) heq
  have hcoord_ν : (sk₁.2 : ZMod (L ν)) = (sk₂.2 : ZMod (L ν)) := by
    have h := congrFun hsite ν
    simp only [Function.update_self] at h
    exact add_left_cancel h
  have hcoord_μ : (sk₁.1 : ZMod (L μ)) = (sk₂.1 : ZMod (L μ)) := by
    have h := congrFun hsite μ
    simp only [Function.update_of_ne hne, Function.update_self] at h
    exact add_left_cancel h
  have h1 : sk₁.1 = sk₂.1 := by
    have hv := congrArg ZMod.val hcoord_μ
    rwa [ZMod.val_natCast_of_lt hs₁_lt, ZMod.val_natCast_of_lt hs₂_lt] at hv
  have h2 : sk₁.2 = sk₂.2 := by
    have hv := congrArg ZMod.val hcoord_ν
    rwa [ZMod.val_natCast_of_lt hk₁_lt, ZMod.val_natCast_of_lt hk₂_lt] at hv
  exact Prod.ext h1 h2

/-- **Non-Abelian 2-Torus Holonomy Commutator Bound, Asymptotic Abelianization, and Exponential
Suppression of `'t Hooft` Center-Vortex Twist Sectors**:
For every coordinate 2-torus `Σ_{μν}(x)` (`μ < ν`, basepoint `x : Site4D L`) with fundamental-group
holonomies `γ_μ(U) := axisLineHolonomy μ x U (L μ)` and `γ_ν(U) := axisLineHolonomy ν x U (L ν)`:
1. **Exact 2-Torus Tiling & Deterministic Non-Abelian Commutator Stokes Bound**:
   `torus2DSheetPlaquettes μ ν hμν x` has exact cardinality `L μ * L ν`, lies entirely in plane
   `(μ, ν)`, and satisfies
   `‖γ_μ(U) γ_ν(U) γ_μ(U)⁻¹ γ_ν(U)⁻¹ - I_N‖_F² ≤ (L_μ L_ν) ∑_{p ∈ Σ_{μν}(x)} ‖U_p - I_N‖_F²`.
2. **Weak-Coupling `O_N((L_μ L_ν)² / β)` Asymptotic Abelianization & Single-Plane Peierls
   Exponential `'t Hooft` Vortex Suppression**: on even 4D periodic tori `L α = 2 * M α`
   (`2 ≤ M α`, `1 ≤ β`, `∀ j : Fin 3, Real.log β ≤ L j.succ`, `N ≥ 2`),
   - `𝔼_β[‖γ_μ γ_ν γ_μ⁻¹ γ_ν⁻¹ - I_N‖_F²] ≤ 2 N · stage1CancelRate N · (L_μ L_ν)² / β`; and
   - for every deviation threshold `0 < δ` (for instance `δ = 8 N sin²(π / N)` for a non-trivial
     `'t Hooft` center-vortex twist `γ_μ γ_ν γ_μ⁻¹ γ_ν⁻¹ = exp(2πi k / N) I_N`, `k ≠ 0`),
     `wilsonProb N L β { U | δ ≤ frobNormSq ((γ_μ U * γ_ν U * (γ_μ U)⁻¹ * (γ_ν U)⁻¹).1 - 1) } ≤
       Real.exp (stage1CancelRate N * ((L μ * L ν : ℕ) : ℝ) -
         (β * δ) / (2 * (N : ℝ) * ((L μ * L ν : ℕ) : ℝ)))`. -/
theorem torus2D_holonomy_commutator_and_vortex_suppression {N : ℕ}
    {L : Fin 4 → ℕ} [∀ α, NeZero (L α)] {μ ν : Fin 4} (hμν : μ < ν) (x : Site4D L) :
    let Sμν := torus2DSheetPlaquettes μ ν hμν x
    let γμ : GaugeConfig N L → SUN N := fun U => axisLineHolonomy μ x U (L μ)
    let γν : GaugeConfig N L → SUN N := fun U => axisLineHolonomy ν x U (L ν)
    Sμν.card = L μ * L ν ∧
      (∀ p ∈ Sμν, p.1.2 = (μ, ν)) ∧
      (∀ U : GaugeConfig N L,
        frobNormSq ((γμ U * γν U * (γμ U)⁻¹ * (γν U)⁻¹).1 - 1) ≤
          ((L μ * L ν : ℕ) : ℝ) *
            ∑ p ∈ Sμν, frobNormSq ((plaquetteHolonomy U p).1 - 1)) ∧
      (2 ≤ N →
        ∀ {M : Fin 4 → ℕ} (_heven : ∀ α : Fin 4, L α = 2 * M α) (_hM2 : ∀ α : Fin 4, 2 ≤ M α)
          {β : ℝ} (_hβ : 1 ≤ β) (_hlogLs : ∀ j : Fin 3, Real.log β ≤ (L j.succ : ℝ)),
          wilsonExpectation N L β
              (fun U => frobNormSq ((γμ U * γν U * (γμ U)⁻¹ * (γν U)⁻¹).1 - 1)) ≤
            (2 * (N : ℝ) * stage1CancelRate N * ((L μ * L ν : ℕ) : ℝ) ^ 2) / β ∧
          ∀ {δ : ℝ}, 0 < δ →
            wilsonProb N L β
                { U : GaugeConfig N L |
                  δ ≤ frobNormSq ((γμ U * γν U * (γμ U)⁻¹ * (γν U)⁻¹).1 - 1) } ≤
              Real.exp (stage1CancelRate N * ((L μ * L ν : ℕ) : ℝ) -
                (β * δ) / (2 * (N : ℝ) * ((L μ * L ν : ℕ) : ℝ)))) := by
  intro Sμν γμ γν
  have hne : μ ≠ ν := ne_of_lt hμν
  have hinj := torus2DSheetPlaquettes_injOn hμν x
  have hcard : Sμν.card = L μ * L ν := by
    dsimp only [Sμν, torus2DSheetPlaquettes]
    rw [Finset.card_image_of_injOn hinj, Finset.card_product, Finset.card_range, Finset.card_range]
  have hplane : ∀ p ∈ Sμν, p.1.2 = (μ, ν) := by
    intro p hp
    dsimp only [Sμν, torus2DSheetPlaquettes] at hp
    rcases Finset.mem_image.mp hp with ⟨sk, _, rfl⟩
    rfl
  have hdet : ∀ U : GaugeConfig N L,
      frobNormSq ((γμ U * γν U * (γμ U)⁻¹ * (γν U)⁻¹).1 - 1) ≤
        ((L μ * L ν : ℕ) : ℝ) * ∑ p ∈ Sμν, frobNormSq ((plaquetteHolonomy U p).1 - 1) := by
    intro U
    have hcyl := cylinder_holonomy_transport_frob_le hμν x U (L μ)
    dsimp only at hcyl
    have hx0 : Function.update x μ (x μ + ((0 : ℕ) : ZMod (L μ))) = x := by
      rw [Nat.cast_zero, add_zero, Function.update_eq_self]
    have hxL : Function.update x μ (x μ + ((L μ : ℕ) : ZMod (L μ))) = x := by
      rw [ZMod.natCast_self, add_zero, Function.update_eq_self]
    rw [hx0, hxL] at hcyl
    have hcoord_ν : ∀ s : ℕ,
        (Function.update x μ (x μ + (s : ZMod (L μ)))) ν = x ν := fun _ =>
      Function.update_of_ne hne.symm _ x
    simp_rw [hcoord_ν] at hcyl
    have hcomm_frob :
        frobNormSq ((γμ U * γν U * (γμ U)⁻¹ * (γν U)⁻¹).1 - 1) =
          frobNormSq ((γμ U * γν U * (γμ U)⁻¹).1 - (γν U).1) := by
      have hγinv : ((γν U)⁻¹).1 ∈ Matrix.unitaryGroup (Fin N) ℂ :=
        (Matrix.mem_specialUnitaryGroup_iff.mp ((γν U)⁻¹).2).1
      rw [← frobNormSq_mul_unitary_right ((γμ U * γν U * (γμ U)⁻¹).1 - (γν U).1) hγinv]
      congr 1
      have hgg : (γν U).1 * ((γν U)⁻¹).1 = 1 := by
        change (γν U * (γν U)⁻¹).1 = 1; rw [mul_inv_cancel]; rfl
      change (γμ U * γν U * (γμ U)⁻¹ * (γν U)⁻¹).1 - 1 =
        ((γμ U * γν U * (γμ U)⁻¹).1 - (γν U).1) * ((γν U)⁻¹).1
      rw [Matrix.sub_mul, hgg]
      rfl
    have hsum_img :
        (∑ s ∈ Finset.range (L μ), ∑ k ∈ Finset.range (L ν),
          Real.sqrt (frobNormSq
            ((plaquetteHolonomy U
              ⟨(Function.update (Function.update x μ (x μ + (s : ZMod (L μ))))
                  ν (x ν + (k : ZMod (L ν))), μ, ν), hμν⟩).1 - 1))) =
          ∑ p ∈ Sμν, (1 : ℝ) * Real.sqrt (frobNormSq ((plaquetteHolonomy U p).1 - 1)) := by
      dsimp only [Sμν, torus2DSheetPlaquettes]
      rw [Finset.sum_image hinj, ← Finset.sum_product']
      simp only [one_mul]
    rw [hsum_img] at hcyl
    have hsq :
        frobNormSq ((γμ U * γν U * (γμ U)⁻¹ * (γν U)⁻¹).1 - 1) ≤
          (∑ p ∈ Sμν, (1 : ℝ) * Real.sqrt (frobNormSq ((plaquetteHolonomy U p).1 - 1))) ^ 2 := by
      rw [hcomm_frob]
      dsimp only [γμ, γν]
      have hnn := frobNormSq_nonneg
        ((axisLineHolonomy μ x U (L μ) * axisLineHolonomy ν x U (L ν) *
          (axisLineHolonomy μ x U (L μ))⁻¹).1 - (axisLineHolonomy ν x U (L ν)).1)
      simpa only [Real.sq_sqrt hnn] using pow_le_pow_left₀ (Real.sqrt_nonneg _) hcyl 2
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Sμν (fun _ => (1 : ℝ))
      (fun p => Real.sqrt (frobNormSq ((plaquetteHolonomy U p).1 - 1)))
    have h1_sum : (∑ _p ∈ Sμν, (1 : ℝ) ^ 2) = ((L μ * L ν : ℕ) : ℝ) := by
      rw [Finset.sum_const, hcard, one_pow, nsmul_eq_mul, mul_one]
    have hg_sum :
        (∑ p ∈ Sμν, (Real.sqrt (frobNormSq ((plaquetteHolonomy U p).1 - 1))) ^ 2) =
          ∑ p ∈ Sμν, frobNormSq ((plaquetteHolonomy U p).1 - 1) :=
      Finset.sum_congr rfl fun p _ => Real.sq_sqrt (frobNormSq_nonneg _)
    rw [h1_sum, hg_sum] at hcs
    exact le_trans hsq hcs
  refine ⟨hcard, hplane, hdet, ?_⟩
  intro hN M heven hM2 β hβ hlogLs
  have hN1 : 1 ≤ N := by omega
  have hNr_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hNr_ne : (N : ℝ) ≠ 0 := ne_of_gt hNr_pos
  have hβ_pos : 0 < β := lt_of_lt_of_le zero_lt_one hβ
  have hZ_pos : 0 < partitionFunction N L β := partitionFunction_pos N L β
  have harea_pos : (0 : ℝ) < ((L μ * L ν : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.mul_pos (Nat.pos_of_ne_zero (NeZero.ne (L μ)))
      (Nat.pos_of_ne_zero (NeZero.ne (L ν))))
  have hcont_comm : Continuous
      (fun U : GaugeConfig N L => frobNormSq ((γμ U * γν U * (γμ U)⁻¹ * (γν U)⁻¹).1 - 1)) := by
    unfold frobNormSq
    refine continuous_finsetSum Finset.univ fun a _ =>
      continuous_finsetSum Finset.univ fun b _ => ?_
    have hhol : Continuous (fun U : GaugeConfig N L => γμ U * γν U * (γμ U)⁻¹ * (γν U)⁻¹) :=
      (((continuous_axisLineHolonomy μ x (L μ)).mul
        (continuous_axisLineHolonomy ν x (L ν))).mul
        ((continuous_axisLineHolonomy μ x (L μ)).inv)).mul
        ((continuous_axisLineHolonomy ν x (L ν)).inv)
    have hmat : Continuous (fun U : GaugeConfig N L =>
        (γμ U * γν U * (γμ U)⁻¹ * (γν U)⁻¹).1 - 1) :=
      (continuous_subtype_val.comp hhol).sub continuous_const
    have hent : Continuous (fun U : GaugeConfig N L =>
        ((γμ U * γν U * (γμ U)⁻¹ * (γν U)⁻¹).1 - 1) a b) :=
      (continuous_apply b).comp ((continuous_apply a).comp hmat)
    exact (hent.norm).pow 2
  have hcont_frob_p : ∀ p : Plaquette4D L,
      Continuous (fun U : GaugeConfig N L => frobNormSq ((plaquetteHolonomy U p).1 - 1)) := by
    intro p
    unfold frobNormSq
    refine continuous_finsetSum Finset.univ fun a _ =>
      continuous_finsetSum Finset.univ fun b _ => ?_
    have hmat : Continuous (fun U : GaugeConfig N L => (plaquetteHolonomy U p).1 - 1) :=
      (continuous_subtype_val.comp (continuous_plaquetteHolonomy p)).sub continuous_const
    have hent : Continuous (fun U : GaugeConfig N L => ((plaquetteHolonomy U p).1 - 1) a b) :=
      (continuous_apply b).comp ((continuous_apply a).comp hmat)
    exact (hent.norm).pow 2
  have hexp_le :
      wilsonExpectation N L β
          (fun U => frobNormSq ((γμ U * γν U * (γμ U)⁻¹ * (γν U)⁻¹).1 - 1)) ≤
        (2 * (N : ℝ) * stage1CancelRate N * ((L μ * L ν : ℕ) : ℝ) ^ 2) / β := by
    have hcont_rhs : Continuous (fun U : GaugeConfig N L =>
        ((L μ * L ν : ℕ) : ℝ) * ∑ p ∈ Sμν, frobNormSq ((plaquetteHolonomy U p).1 - 1)) :=
      continuous_const.mul (continuous_finsetSum Sμν fun p _ => hcont_frob_p p)
    have hmono :
        wilsonExpectation N L β
            (fun U => frobNormSq ((γμ U * γν U * (γμ U)⁻¹ * (γν U)⁻¹).1 - 1)) ≤
          wilsonExpectation N L β
            (fun U => ((L μ * L ν : ℕ) : ℝ) *
              ∑ p ∈ Sμν, frobNormSq ((plaquetteHolonomy U p).1 - 1)) := by
      unfold wilsonExpectation
      exact div_le_div_of_nonneg_right
        (integral_mono
          ((hcont_comm.mul (continuous_boltzmannWeight β)).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _))
          ((hcont_rhs.mul (continuous_boltzmannWeight β)).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _))
          fun U => mul_le_mul_of_nonneg_right (hdet U) (le_of_lt (boltzmannWeight_pos β U)))
        (le_of_lt hZ_pos)
    have hlin :
        wilsonExpectation N L β
            (fun U => ((L μ * L ν : ℕ) : ℝ) *
              ∑ p ∈ Sμν, frobNormSq ((plaquetteHolonomy U p).1 - 1)) =
          ((L μ * L ν : ℕ) : ℝ) *
            ∑ p ∈ Sμν,
              wilsonExpectation N L β (fun U => frobNormSq ((plaquetteHolonomy U p).1 - 1)) := by
      rw [wilsonExpectation_const_mul]
      congr 1
      classical
      induction Sμν using Finset.induction_on with
      | empty =>
          have h0 : (fun _U : GaugeConfig N L =>
              ∑ p ∈ (∅ : Finset (Plaquette4D L)),
                frobNormSq ((plaquetteHolonomy _U p).1 - 1)) = fun _ => 0 := by
            funext _; simp
          rw [h0, wilsonExpectation_const]; simp
      | @insert a B ha ih =>
          have hadd : (fun U : GaugeConfig N L =>
              ∑ p ∈ insert a B, frobNormSq ((plaquetteHolonomy U p).1 - 1)) =
              fun U => frobNormSq ((plaquetteHolonomy U a).1 - 1) +
                ∑ p ∈ B, frobNormSq ((plaquetteHolonomy U p).1 - 1) := by
            funext U; exact Finset.sum_insert ha
          rw [hadd,
            wilsonExpectation_add β (hcont_frob_p a)
              (continuous_finsetSum B fun b _ => hcont_frob_p b),
            ih, Finset.sum_insert ha]
    have hp_each : ∀ p ∈ Sμν,
        wilsonExpectation N L β (fun U => frobNormSq ((plaquetteHolonomy U p).1 - 1)) ≤
          (2 * (N : ℝ) * stage1CancelRate N) / β := by
      intro p _
      have hdef := individual_plaquetteDefect_le_inv_beta hN heven hM2 hβ hlogLs p
      have hcont_tr : Continuous (fun U : GaugeConfig N L =>
          (plaquetteHolonomy U p).1.trace.re / (N : ℝ)) := by
        have htr : Continuous (fun U : GaugeConfig N L => (plaquetteHolonomy U p).1.trace) := by
          have hmat : Continuous (fun U : GaugeConfig N L => (plaquetteHolonomy U p).1) :=
            continuous_subtype_val.comp (continuous_plaquetteHolonomy p)
          have hdiag : ∀ a : Fin N,
              Continuous (fun U : GaugeConfig N L => (plaquetteHolonomy U p).1 a a) :=
            fun a => (continuous_apply a).comp ((continuous_apply a).comp hmat)
          simpa only [Matrix.trace, Matrix.diag] using
            continuous_finsetSum Finset.univ fun a _ => hdiag a
        exact (Complex.continuous_re.comp htr).div_const (N : ℝ)
      have hpt : (fun U : GaugeConfig N L => frobNormSq ((plaquetteHolonomy U p).1 - 1)) =
          fun U => (2 * (N : ℝ)) * (1 - (plaquetteHolonomy U p).1.trace.re / (N : ℝ)) := by
        funext U
        have h := plaquetteDefect_eq_frobNormSq_div hN1 (plaquetteHolonomy U p)
        rw [h]; field_simp [hNr_ne]
      rw [hpt, wilsonExpectation_const_mul]
      have h1 : (fun U : GaugeConfig N L => 1 - (plaquetteHolonomy U p).1.trace.re / (N : ℝ)) =
          fun U => (1 : ℝ) + (-1 : ℝ) * ((plaquetteHolonomy U p).1.trace.re / (N : ℝ)) := by
        funext U; ring
      rw [h1,
        wilsonExpectation_add β (f := fun _ => (1 : ℝ))
          (g := fun U => (-1 : ℝ) * ((plaquetteHolonomy U p).1.trace.re / (N : ℝ)))
          continuous_const (continuous_const.mul hcont_tr),
        wilsonExpectation_const, wilsonExpectation_const_mul]
      calc 2 * (N : ℝ) *
            ((1 : ℝ) + (-1 : ℝ) *
              wilsonExpectation N L β (fun U => (plaquetteHolonomy U p).1.trace.re / (N : ℝ)))
          = 2 * (N : ℝ) *
              (1 - wilsonExpectation N L β (fun U => (plaquetteHolonomy U p).1.trace.re / (N : ℝ))) := by
            ring
        _ ≤ 2 * (N : ℝ) * (stage1CancelRate N / β) :=
            mul_le_mul_of_nonneg_left hdef (by positivity)
        _ = (2 * (N : ℝ) * stage1CancelRate N) / β := by ring
    rw [hlin] at hmono
    calc wilsonExpectation N L β
          (fun U => frobNormSq ((γμ U * γν U * (γμ U)⁻¹ * (γν U)⁻¹).1 - 1))
        ≤ ((L μ * L ν : ℕ) : ℝ) *
            ∑ _p ∈ Sμν, ((2 * (N : ℝ) * stage1CancelRate N) / β) :=
          le_trans hmono (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hp_each) (by positivity))
      _ = (2 * (N : ℝ) * stage1CancelRate N * ((L μ * L ν : ℕ) : ℝ) ^ 2) / β := by
          simp only [Finset.sum_const, hcard, nsmul_eq_mul]
          ring
  refine ⟨hexp_le, ?_⟩
  intro δ hδ
  let Ev : Set (GaugeConfig N L) :=
    { U : GaugeConfig N L | δ ≤ frobNormSq ((γμ U * γν U * (γμ U)⁻¹ * (γν U)⁻¹).1 - 1) }
  have hEv_meas : MeasurableSet Ev :=
    isClosed_le continuous_const hcont_comm |>.measurableSet
  let t : ℝ := (β * δ) / (2 * (N : ℝ) * ((L μ * L ν : ℕ) : ℝ))
  have hpt_ind : ∀ U : GaugeConfig N L,
      Set.indicator Ev (boltzmannWeight β) U ≤
        Real.exp (-t) *
          (plaqWeightExp (fun p => if p ∈ Sμν then β else 0) U * boltzmannWeight β U) := by
    intro U
    have hpw_eq :
        plaqWeightExp (fun p => if p ∈ Sμν then β else 0) U =
          Real.exp (∑ p ∈ Sμν, β * (1 - (plaquetteHolonomy U p).1.trace.re / (N : ℝ))) := by
      unfold plaqWeightExp
      congr 1
      have hite : ∀ p : Plaquette4D L,
          (if p ∈ Sμν then β else 0) * (1 - (plaquetteHolonomy U p).1.trace.re / (N : ℝ)) =
          if p ∈ Sμν then β * (1 - (plaquetteHolonomy U p).1.trace.re / (N : ℝ)) else 0 := by
        intro p; split_ifs <;> ring
      simp_rw [hite]
      rw [Finset.sum_ite_mem, Finset.univ_inter]
    rw [hpw_eq]
    by_cases hU : U ∈ Ev
    · rw [Set.indicator_of_mem hU, ← mul_assoc, ← Real.exp_add]
      have hU_ge : δ ≤ frobNormSq ((γμ U * γν U * (γμ U)⁻¹ * (γν U)⁻¹).1 - 1) := hU
      have hδ_le : δ ≤ ((L μ * L ν : ℕ) : ℝ) *
          ∑ p ∈ Sμν, frobNormSq ((plaquetteHolonomy U p).1 - 1) :=
        le_trans hU_ge (hdet U)
      have hdef_sum :
          (∑ p ∈ Sμν, frobNormSq ((plaquetteHolonomy U p).1 - 1)) =
            2 * (N : ℝ) * ∑ p ∈ Sμν, (1 - (plaquetteHolonomy U p).1.trace.re / (N : ℝ)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => ?_
        have h := plaquetteDefect_eq_frobNormSq_div hN1 (plaquetteHolonomy U p)
        rw [h]; field_simp [hNr_ne]
      rw [hdef_sum] at hδ_le
      have hexp_ge1 : (1 : ℝ) ≤
          Real.exp (-t + ∑ p ∈ Sμν, β * (1 - (plaquetteHolonomy U p).1.trace.re / (N : ℝ))) := by
        rw [Real.one_le_exp_iff]
        rw [← Finset.mul_sum]
        have hdiv :
            t ≤ β * ∑ p ∈ Sμν, (1 - (plaquetteHolonomy U p).1.trace.re / (N : ℝ)) := by
          dsimp only [t]
          rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (N : ℝ) * ((L μ * L ν : ℕ) : ℝ))]
          have hmul := mul_le_mul_of_nonneg_left hδ_le (le_of_lt hβ_pos)
          linarith
        linarith
      exact le_mul_of_one_le_left (le_of_lt (boltzmannWeight_pos β U)) hexp_ge1
    · rw [Set.indicator_of_notMem hU]
      exact mul_nonneg (le_of_lt (Real.exp_pos _))
        (mul_nonneg (le_of_lt (Real.exp_pos _)) (le_of_lt (boltzmannWeight_pos β U)))
  have hcont_pw : Continuous (plaqWeightExp (N := N) (fun p => if p ∈ Sμν then β else 0)) := by
    unfold plaqWeightExp
    refine Real.continuous_exp.comp (continuous_finsetSum Finset.univ fun p _ => ?_)
    have htr : Continuous (fun U : GaugeConfig N L => (plaquetteHolonomy U p).1.trace) := by
      have hmat : Continuous (fun U : GaugeConfig N L => (plaquetteHolonomy U p).1) :=
        continuous_subtype_val.comp (continuous_plaquetteHolonomy p)
      have hdiag : ∀ a : Fin N,
          Continuous (fun U : GaugeConfig N L => (plaquetteHolonomy U p).1 a a) :=
        fun a => (continuous_apply a).comp ((continuous_apply a).comp hmat)
      simpa only [Matrix.trace, Matrix.diag] using
        continuous_finsetSum Finset.univ fun a _ => hdiag a
    exact continuous_const.mul
      (continuous_const.sub ((Complex.continuous_re.comp htr).div_const (N : ℝ)))
  have hprob_le :
      wilsonProb N L β Ev ≤
        Real.exp (-t) *
          wilsonExpectation N L β (plaqWeightExp (fun p => if p ∈ Sμν then β else 0)) := by
    unfold wilsonProb wilsonExpectation
    rw [← integral_indicator hEv_meas]
    have hint_le :
        (∫ U : GaugeConfig N L, Set.indicator Ev (boltzmannWeight β) U ∂(configHaar N L)) ≤
          ∫ U : GaugeConfig N L,
            Real.exp (-t) *
              (plaqWeightExp (fun p => if p ∈ Sμν then β else 0) U * boltzmannWeight β U)
            ∂(configHaar N L) :=
      integral_mono
        (((continuous_boltzmannWeight β).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)).indicator hEv_meas)
        ((continuous_const.mul (hcont_pw.mul (continuous_boltzmannWeight β)))
          |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        hpt_ind
    rw [integral_const_mul] at hint_le
    have hdiv := div_le_div_of_nonneg_right hint_le (le_of_lt hZ_pos)
    rwa [mul_div_assoc] at hdiv
  have hpeierls := singlePlane_polymer_peierls_exp_le hN heven hM2 hβ (le_of_lt hβ_pos)
    (le_refl β) hlogLs ⟨(μ, ν), hμν⟩ Sμν hplane
  rw [hcard] at hpeierls
  calc wilsonProb N L β Ev
      ≤ Real.exp (-t) * Real.exp (stage1CancelRate N * ((L μ * L ν : ℕ) : ℝ)) :=
        le_trans hprob_le (mul_le_mul_of_nonneg_left hpeierls (le_of_lt (Real.exp_pos _)))
    _ = Real.exp (stage1CancelRate N * ((L μ * L ν : ℕ) : ℝ) -
          (β * δ) / (2 * (N : ℝ) * ((L μ * L ν : ℕ) : ℝ))) := by
        rw [← Real.exp_add]; dsimp only [t]; congr 1; ring


/-! ## Section 4: Logarithmic-Schedule (`(m_k² ln β_k) / M_k → 0`) `A_1^{++}`-Certified
Continuous-Time Continuum Mass-Gap Bridge -/

/-- **Logarithmic-Schedule (`(m_k² ln β_k) / M_k → 0`) Even-`spIsoTorus` 96-Element
`O_h × ℤ_2^{(C)}` (`A_1^{++}`)-Certified Continuous-Time Continuum Mass-Gap Bridge Directly from
`HasSpatialCollarConditionalVarianceFloor` and a Single-Step Effective-Mass Ceiling at `m_k`**:
On even spatially isotropic 4D periodic tori `Lseq k = spIsoTorus (2 * Mseq k) (2 * Ms_seq k)`
(`∀ k, 2 ≤ Ms_seq k`, so `3 ≤ 2 * Ms_seq k`), replaces the linear-in-`β_k` temporal torus growth
schedule `((mseq k : ℝ) ^ 2 * βseq k) / (Mseq k : ℝ) → 0` by the exponentially weaker logarithmic
weak-coupling schedule `((mseq k : ℝ) ^ 2 * Real.log (βseq k)) / (Mseq k : ℝ) → 0` (discharging
`huv_log` unconditionally via constructive `Ω_N(β⁻²)` equal-time octahedral-clover variance
survival `tendsto_octahedralPlaquette_uvContactHorizon_zero_of_log_schedule`), while preserving
full 48-element cubic `O_h` / 96-element `O_h × ℤ_2^{(C)}` (`A_1^{++}`) symmetry certificates and
the factor-2-free continuous-time mass-gap sandwich `0 < (-ln q₀) / d_blk ≤ m_gap ≤ K`. -/
theorem exists_subseq_spIso_A1ppCertified_continuousTime_massGap_of_singleStep_and_logSchedule
    {N : ℕ} (hN : 2 ≤ N) {Λ_L δ d_blk q₀ K : ℝ}
    (hΛ : 0 < Λ_L) (hδ : 0 < δ) (hd : 0 < d_blk)
    (hq_pos : 0 < q₀) (hq_lt1 : q₀ < 1) (hK : 0 ≤ K)
    (Mseq Ms_seq : ℕ → ℕ) [∀ k, NeZero (2 * Mseq k)] [∀ k, NeZero (2 * Ms_seq k)]
    (hMs2 : ∀ k, 2 ≤ Ms_seq k)
    (βseq : ℕ → ℝ) (hβ_top : Tendsto βseq atTop atTop)
    (hphys_time : Tendsto
      (fun k => ((2 * Mseq k : ℕ) : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k)) atTop atTop)
    (hphys_space : Tendsto
      (fun k => ((2 * Ms_seq k : ℕ) : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k)) atTop atTop)
    (mseq : ℕ → ℕ)
    (hmesh : Tendsto (fun k => (mseq k : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k))
      atTop (nhds δ))
    (htemp_log_sched : Tendsto
      (fun k => ((mseq k : ℝ) ^ 2 * Real.log (βseq k)) / (Mseq k : ℝ))
      atTop (nhds 0))
    (hseq_collar_floor : ∀ᶠ k in atTop, ∀ s : ℕ,
      (s + 1) * Nat.ceil (d_blk / twoLoopLatticeSpacing N Λ_L (βseq k)) ≤ Mseq k →
      HasSpatialCollarConditionalVarianceFloor N
        (spIsoTorus (2 * Mseq k) (2 * Ms_seq k)) (Mseq k)
        (s * Nat.ceil (d_blk / twoLoopLatticeSpacing N Λ_L (βseq k)))
        (Nat.ceil (d_blk / twoLoopLatticeSpacing N Λ_L (βseq k)))
        (βseq k) q₀)
    (hsingle_step : ∀ᶠ k in atTop,
      Real.exp (-K * twoLoopLatticeSpacing N Λ_L (βseq k)) *
        sliceConnectedCorrelator N (spIsoTorus (2 * Mseq k) (2 * Ms_seq k)) (βseq k)
          (zeroSliceOctahedralScalarPlaquette 0) (mseq k) ≤
      sliceConnectedCorrelator N (spIsoTorus (2 * Mseq k) (2 * Ms_seq k)) (βseq k)
        (zeroSliceOctahedralScalarPlaquette 0) (mseq k + 1)) :
    let Lseq : ℕ → Fin 4 → ℕ := fun k => spIsoTorus (2 * Mseq k) (2 * Ms_seq k)
    Fintype.card OctahedralGroup48 = 48 ∧
      Fintype.card OctahedralChargeGroup96 = 96 ∧
      (∀ k : ℕ, Function.Injective
        (MulAction.toPermHom OctahedralGroup48 (Site4D (Lseq k)))) ∧
      (∀ (k : ℕ) (a b : OctahedralChargeGroup96) (U : GaugeConfig N (Lseq k)),
        octahedralChargeActConfig (a * b) U =
          octahedralChargeActConfig b (octahedralChargeActConfig a U) ∧
        zeroSliceOctahedralScalarPlaquette 0 (octahedralChargeActConfig a U) =
          zeroSliceOctahedralScalarPlaquette 0 U) ∧
      (∀ (k : ℕ) (G : GaugeConfig N (Lseq k) → ℝ) (τ : ℕ),
        (∀ U, G (chargeConjConfig U) = -G U) →
          osCrossCorrelator N (Lseq k) (βseq k)
            (zeroSliceOctahedralScalarPlaquette 0) G τ = 0) ∧
      ∃ (φ : ℕ → ℕ) (H_cont : ℝ → ℝ),
        StrictMono φ ∧
        Continuous H_cont ∧
        H_cont 0 = 1 ∧
        (∀ {s t : ℝ}, 0 ≤ s → s ≤ t →
          0 ≤ H_cont s - H_cont t ∧
            H_cont s - H_cont t ≤ K * (t - s)) ∧
        (∀ T : ℝ, 0 ≤ T → ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop,
          ∀ t ∈ Set.Icc (0 : ℝ) T,
            |posTimeStepCorrelator N (Lseq (φ j)) (βseq (φ j))
              (zeroSliceOctahedralScalarPlaquette 0) (mseq (φ j))
              (twoLoopLatticeSpacing N Λ_L (βseq (φ j))) t - H_cont t| < ε) ∧
        (∀ n : ℕ,
          Tendsto
            (fun j =>
              sliceConnectedCorrelator N (Lseq (φ j)) (βseq (φ j))
                  (zeroSliceOctahedralScalarPlaquette 0) ((n + 1) * mseq (φ j)) /
                sliceConnectedCorrelator N (Lseq (φ j)) (βseq (φ j))
                  (zeroSliceOctahedralScalarPlaquette 0) (mseq (φ j)))
            atTop (nhds (H_cont ((n : ℝ) * δ)))) ∧
        (∀ Δt : ℝ, 0 < Δt →
          IsStieltjesHankelPositiveCorrelator (fun n : ℕ => H_cont ((n : ℝ) * Δt)) ∧
            IsContinuumOSCorrelator (fun n : ℕ => H_cont ((n : ℝ) * Δt))) ∧
        (∀ t : ℝ, 0 ≤ t →
          0 < H_cont t ∧
            Real.exp (-K * t) ≤ H_cont t ∧
            H_cont t ≤ Real.exp (-((-Real.log q₀) / d_blk) * t)) ∧
        (∃ m_gap : ℝ,
          0 < (-Real.log q₀) / d_blk ∧
          (-Real.log q₀) / d_blk ≤ m_gap ∧
          m_gap ≤ K ∧
          Tendsto (fun t : ℝ => (-Real.log (H_cont t)) / t) atTop (nhds m_gap) ∧
          ∀ Δt : ℝ, 0 < Δt →
            Tendsto (continuumEffectiveMass Δt (fun n : ℕ => H_cont ((n : ℝ) * Δt)))
              atTop (nhds m_gap)) := by
  intro Lseq
  have hN1 : 1 ≤ N := by omega
  have hLs3 : ∀ k : ℕ, 3 ≤ 2 * Ms_seq k := fun k => by have := hMs2 k; omega
  let Mseq4 : ℕ → Fin 4 → ℕ := fun k => spIsoTorus (Mseq k) (Ms_seq k)
  have heven4 : ∀ (k : ℕ) (μ : Fin 4), Lseq k μ = 2 * Mseq4 k μ := by
    intro k μ
    rcases μ with ⟨m, _⟩
    cases m <;> rfl
  have hphys_vol : ∀ μ : Fin 4,
      Tendsto (fun k => (Lseq k μ : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k)) atTop atTop := by
    intro μ
    rcases μ with ⟨m, _⟩
    cases m with
    | zero => exact hphys_time
    | succ _ => exact hphys_space
  let aseq : ℕ → ℝ := fun k => twoLoopLatticeSpacing N Λ_L (βseq k)
  have ha0 : Tendsto aseq atTop (nhds 0) :=
    (tendsto_twoLoopLatticeSpacing_zero hN1 hΛ).comp hβ_top
  have ha_pos_ev : ∀ᶠ k in atTop, 0 < aseq k :=
    (hβ_top.eventually_gt_atTop 0).mono fun k hβk => twoLoopLatticeSpacing_pos hN1 hΛ hβk
  have hMa_top : Tendsto (fun k => (Mseq k : ℝ) * aseq k) atTop atTop := by
    rw [Filter.tendsto_atTop]
    intro B
    filter_upwards [hphys_time.eventually_ge_atTop (2 * B)] with k hk
    have hL0 : ((2 * Mseq k : ℕ) : ℝ) * aseq k = 2 * ((Mseq k : ℝ) * aseq k) := by
      push_cast; ring
    linarith
  have hM2_ev : ∀ᶠ k in atTop, 2 ≤ Mseq k := by
    filter_upwards [hMa_top.eventually_ge_atTop 2,
      ha0.eventually (gt_mem_nhds zero_lt_one)] with k hkM hka1
    have hle : (2 : ℝ) ≤ (Mseq k : ℝ) * 1 :=
      le_trans hkM (mul_le_mul_of_nonneg_left (le_of_lt hka1) (Nat.cast_nonneg _))
    exact_mod_cast (show (2 : ℝ) ≤ (Mseq k : ℝ) by linarith)
  have hCm_pos : ∀ᶠ k in atTop,
      0 < sliceConnectedCorrelator N (Lseq k) (βseq k)
        (zeroSliceOctahedralScalarPlaquette 0) (mseq k) := by
    filter_upwards [hM2_ev, hβ_top.eventually_gt_atTop 0] with k hM2k hβk
    exact (zeroSliceOctahedralScalarPlaquette_correlator_pos_and_ratio_ge
      (L := Lseq k) hN rfl hM2k (fun _ => hLs3 k) hβk 0).1 (mseq k)
  rcases exists_subseq_continuousTime_positiveTimeOrigin_compactness_of_singleStep
    hN hΛ hδ hK Lseq Mseq (fun _ => rfl) βseq hβ_top hphys_vol mseq hmesh
    (fun k => zeroSliceOctahedralScalarPlaquette (0 : Site4D (Lseq k)))
    (fun _ => isZeroSliceSpatialObservable_zeroSliceOctahedralScalarPlaquette 0)
    (fun _ => zeroSliceOctahedralScalarPlaquette_gaugeTransform 0)
    (fun _ => continuous_zeroSliceOctahedralScalarPlaquette 0)
    hCm_pos hsingle_step with
    ⟨φ, H_cont, hφ_mono, hH_nonpos, hH_lip, hunif, hdisc_lim, hH_stieltjes⟩
  have huv_log := tendsto_octahedralPlaquette_uvContactHorizon_zero_of_log_schedule
    hN hΛ hδ Lseq Mseq4 heven4 βseq hβ_top hphys_vol (fun _ => 0) mseq hmesh htemp_log_sched
  let m_phys : ℝ := (-Real.log q₀) / d_blk
  have hm_pos : 0 < m_phys := div_pos (neg_pos.mpr (Real.log_neg hq_pos hq_lt1)) hd
  rcases tendsto_ceil_div_twoLoopLatticeSpacing_mul hN1 hΛ hd βseq hβ_top with ⟨hℓ2_ev, hℓ_phys⟩
  have hseq_slab : ∀ᶠ k in atTop,
      HasCenteredGaugeInvariantSlabCovarianceDecay N (Lseq k) (Mseq k)
        (Nat.ceil (d_blk / twoLoopLatticeSpacing N Λ_L (βseq k))) (βseq k) q₀ := by
    filter_upwards [hseq_collar_floor, hℓ2_ev] with k hfl hkℓ2
    exact (hasCenteredGaugeInvariantSlabCovarianceDecay_iff_spatialCollarVarianceFloor
      (L := Lseq k) rfl hkℓ2 (βseq k) q₀).mpr hfl
  have hH_upper_δ : ∀ n : ℕ, H_cont ((n : ℝ) * δ) ≤ Real.exp (-m_phys * ((n : ℝ) * δ)) := by
    let ℓseq : ℕ → ℕ := fun k => Nat.ceil (d_blk / twoLoopLatticeSpacing N Λ_L (βseq k))
    let ℓseq1 : ℕ → ℕ := fun k => max 1 (ℓseq k)
    have hℓ1 : ∀ j, 1 ≤ ℓseq1 (φ j) := fun _ => le_max_left _ _
    have hblk_ev : ∀ᶠ j in atTop,
        HasBlockTransferContraction N (Lseq (φ j)) (Mseq (φ j))
          (ℓseq1 (φ j)) (βseq (φ j)) q₀ := by
      filter_upwards [hφ_mono.tendsto_atTop.eventually (hseq_slab.and hℓ2_ev)] with j ⟨hks, hkℓ2⟩
      have hmax : ℓseq1 (φ j) = ℓseq (φ j) :=
        max_eq_right (le_trans (by decide : 1 ≤ 2) hkℓ2)
      rw [hmax]
      exact (hasBlockTransferContraction_iff_centeredGaugeInvariantSlabCovariance
        (L := Lseq (φ j)) rfl hkℓ2 (βseq (φ j)) q₀).mpr hks
    have hhor_blk : ∀ B : ℕ, ∀ᶠ j in atTop,
        B * (mseq (φ j) + ℓseq1 (φ j)) ≤ Mseq (φ j) := by
      intro B
      filter_upwards [hφ_mono.tendsto_atTop.eventually
        (hℓ2_ev.and
          ((hmesh.eventually (gt_mem_nhds (by linarith : δ < δ + 1))).and
            ((hℓ_phys.eventually (gt_mem_nhds (by linarith : d_blk < d_blk + 1))).and
              ((hMa_top.eventually_ge_atTop ((B : ℝ) * (δ + d_blk + 2) + 1)).and
                ha_pos_ev))))]
        with j ⟨hkℓ2, hkm, hkℓ, hkMa, hkap⟩
      have hmax : ℓseq1 (φ j) = ℓseq (φ j) :=
        max_eq_right (le_trans (by decide : 1 ≤ 2) hkℓ2)
      rw [hmax]
      have hprod : ((B * (mseq (φ j) + ℓseq (φ j)) : ℕ) : ℝ) * aseq (φ j) ≤
          (Mseq (φ j) : ℝ) * aseq (φ j) := by
        push_cast
        have hB : (B : ℝ) * ((mseq (φ j) : ℝ) * aseq (φ j) + (ℓseq (φ j) : ℝ) * aseq (φ j)) ≤
            (B : ℝ) * (δ + d_blk + 2) :=
          mul_le_mul_of_nonneg_left (by dsimp only [aseq]; linarith) (Nat.cast_nonneg B)
        linarith
      exact_mod_cast le_of_mul_le_mul_right hprod hkap
    have hden_pos : ∀ᶠ j in atTop,
        0 < sliceConnectedCorrelator N (Lseq (φ j)) (βseq (φ j))
          (zeroSliceOctahedralScalarPlaquette 0) (mseq (φ j)) :=
      hφ_mono.tendsto_atTop.eventually hCm_pos
    have hrate_lim :
        Tendsto (fun j => (-Real.log q₀) / ((ℓseq1 (φ j) : ℝ) * aseq (φ j)))
          atTop (nhds m_phys) := by
      have h1 : Tendsto (fun j => (-Real.log q₀) / ((ℓseq (φ j) : ℝ) * aseq (φ j)))
          atTop (nhds m_phys) :=
        Filter.Tendsto.div tendsto_const_nhds (hℓ_phys.comp hφ_mono.tendsto_atTop) (ne_of_gt hd)
      refine h1.congr' ?_
      filter_upwards [hφ_mono.tendsto_atTop.eventually hℓ2_ev] with j hkℓ2
      have hmax : ℓseq1 (φ j) = ℓseq (φ j) :=
        max_eq_right (le_trans (by decide : 1 ≤ 2) hkℓ2)
      rw [hmax]
    intro n
    have hr_le : ∀ r : ℕ,
        H_cont ((n : ℝ) * δ) ≤
          Real.exp (-((((r : ℝ) + 1) / ((r : ℝ) + 2)) * m_phys) * ((n : ℝ) * δ)) := by
      intro r
      let mr : ℝ := (((r : ℝ) + 1) / ((r : ℝ) + 2)) * m_phys
      have hmr_pos : 0 < mr := by dsimp [mr]; positivity
      have hmr_lt : mr < m_phys := by
        dsimp [mr]
        have hlt1 : ((r : ℝ) + 1) / ((r : ℝ) + 2) < 1 :=
          (div_lt_one (by positivity)).mpr (by linarith)
        nlinarith
      have hrate_r : ∀ᶠ j in atTop,
          mr ≤ (-Real.log q₀) / ((ℓseq1 (φ j) : ℝ) * aseq (φ j)) :=
        (hrate_lim.eventually (lt_mem_nhds hmr_lt)).mono fun _ h => le_of_lt h
      have hbridge := continuum_positiveTimeOrigin_massGap_of_blockTransferContraction
        hN1 hΛ hδ hmr_pos
        (fun j => Lseq (φ j)) (fun j => Mseq (φ j)) (fun _ => rfl)
        (fun j => βseq (φ j)) (hβ_top.comp hφ_mono.tendsto_atTop)
        (fun μ => (hphys_vol μ).comp hφ_mono.tendsto_atTop)
        (fun j => mseq (φ j)) (fun j => ℓseq1 (φ j)) hℓ1
        (fun _ => q₀) (fun _ => hq_pos) hhor_blk
        (hmesh.comp hφ_mono.tendsto_atTop)
        (fun j => zeroSliceOctahedralScalarPlaquette (0 : Site4D (Lseq (φ j))))
        (fun _ => isZeroSliceSpatialObservable_zeroSliceOctahedralScalarPlaquette 0)
        (fun _ g U => zeroSliceOctahedralScalarPlaquette_gaugeTransform 0 g U)
        (fun _ => continuous_zeroSliceOctahedralScalarPlaquette 0)
        hden_pos (huv_log.comp hφ_mono.tendsto_atTop)
        hblk_ev hrate_r hdisc_lim
      exact (hbridge.2.2.2.2.1 n).2
    have hmr_tend :
        Tendsto (fun r : ℕ =>
          Real.exp (-((((r : ℝ) + 1) / ((r : ℝ) + 2)) * m_phys) * ((n : ℝ) * δ)))
          atTop (nhds (Real.exp (-m_phys * ((n : ℝ) * δ)))) := by
      have hrat1 : Tendsto (fun r : ℕ => ((r : ℝ) + 1) / ((r : ℝ) + 2)) atTop (nhds 1) := by
        have hfn : ∀ᶠ r : ℕ in atTop,
            ((r : ℝ) + 1) / ((r : ℝ) + 2) = 1 - 1 / ((r : ℝ) + 2) := by
          refine Filter.Eventually.of_forall fun r => ?_
          have hne : (r : ℝ) + 2 ≠ 0 := by positivity
          field_simp [hne]; ring
        refine Tendsto.congr' (hfn.mono fun _ h => h.symm) ?_
        have hinv : Tendsto (fun r : ℕ => 1 / ((r : ℝ) + 2)) atTop (nhds 0) := by
          have h2 : Tendsto (fun r : ℕ => ((r : ℝ) + 2)⁻¹) atTop (nhds 0) :=
            tendsto_inv_atTop_zero.comp
              (Filter.Tendsto.atTop_add tendsto_natCast_atTop_atTop tendsto_const_nhds)
          simpa only [one_div] using h2
        simpa using tendsto_const_nhds.sub hinv
      have harg : Tendsto
          (fun r : ℕ => -((((r : ℝ) + 1) / ((r : ℝ) + 2)) * m_phys) * ((n : ℝ) * δ))
          atTop (nhds (-m_phys * ((n : ℝ) * δ))) := by
        have h1 : Tendsto
            (fun r : ℕ => -(((r : ℝ) + 1) / ((r : ℝ) + 2) * m_phys) * ((n : ℝ) * δ))
            atTop (nhds (-(1 * m_phys) * ((n : ℝ) * δ))) :=
          ((hrat1.mul_const m_phys).neg).mul_const ((n : ℝ) * δ)
        rwa [one_mul] at h1
      exact Real.continuous_exp.continuousAt.tendsto.comp harg
    exact ge_of_tendsto hmr_tend (Filter.Eventually.of_forall hr_le)
  rcases continuousTimeOSCorrelator_twoSided_and_meshIndependent_massGap
    hδ hm_pos hK hH_nonpos hH_lip hH_stieltjes hH_upper_δ with
    ⟨hcont, htwo_sided, ⟨m_gap, hm_lb, hm_ub, hcont_rate, hall_mesh⟩⟩
  have hall_st_os : ∀ Δt : ℝ, 0 < Δt →
      IsStieltjesHankelPositiveCorrelator (fun n : ℕ => H_cont ((n : ℝ) * Δt)) ∧
        IsContinuumOSCorrelator (fun n : ℕ => H_cont ((n : ℝ) * Δt)) := by
    intro Δt hΔt
    have hst := hH_stieltjes Δt hΔt
    refine ⟨hst, (hst.isContinuumOSCorrelator fun n => ?_).1⟩
    simp only [Nat.cast_zero, zero_mul]
    linarith [(hH_lip le_rfl (by positivity : (0 : ℝ) ≤ (n : ℝ) * Δt)).1]
  exact ⟨card_octahedralGroup48,
    card_octahedralChargeGroup96,
    fun k => octahedralToPermHom_injective (hLs3 k),
    fun _ a b U => ⟨octahedralChargeActConfig_mul a b U,
      zeroSliceOctahedralScalarPlaquette_octahedralChargeActConfig a U⟩,
    fun k G τ hGC =>
      (osCrossCorrelator_eq_zero_of_chargeConj_even_odd (βseq k)
        (zeroSliceOctahedralScalarPlaquette_chargeConjConfig 0) hGC τ).2,
    φ, H_cont, hφ_mono, hcont, hH_nonpos 0 le_rfl, hH_lip, hunif, hdisc_lim,
    hall_st_os, htwo_sided, ⟨m_gap, hm_pos, hm_lb, hm_ub, hcont_rate, hall_mesh⟩⟩

end TruthMines.YangMills4DMassGap
