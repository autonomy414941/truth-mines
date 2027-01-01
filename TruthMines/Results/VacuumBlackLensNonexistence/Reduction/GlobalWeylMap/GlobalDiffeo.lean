module

public import TruthMines.Results.VacuumBlackLensNonexistence.Reduction.GlobalWeylMap.EndProperness
public import TruthMines.Results.VacuumBlackLensNonexistence.Reduction.GlobalWeylMap.CriticalJet
public import TruthMines.Results.VacuumBlackLensNonexistence.Bridges.HadamardCovering
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Maps.Proper.CompactlyGenerated

/-!
# Global Weyl Diffeomorphism, Absence of Interior Critical Points, and Vacuum Ricci Transfer

Proves unconditionally that the normalized harmonic Weyl map
`F_B = (yB, xB) : c1.B_reg → HalfPlane` has no interior critical points and is a global `C^∞`
diffeomorphism `c1.B_reg ≃ₘ^∞ ℍ₊`:

1. **Chart-independent critical set and elimination of locally constant points**:
   Using `CriticalJet.critical_point_const_or_isolated_mult_two`, the locally constant set is
   clopen in connected `c1.B_reg` and misses the far regular point `b_star`, so every critical
   point of `yB` is isolated with local multiplicity `≥ 2`.
2. **Covering map outside `S_crit` and absence of critical points**:
   By properness of `weylMapB`, `S_crit = weylMapB '' CritB` is closed and finite on every
   compact subset of `HalfPlane`. A 2-segment polygonal argument shows `HalfPlane \ S_crit` is
   path-connected. Restricting `weylMapB` over `HalfPlane \ S_crit` yields a covering map
   (`Bridges.isCoveringMap_of_isProperMap_isLocalHomeomorph`) whose fiber cardinality is locally
   constant and equals `1` at `weylMapB b_star`, contradicting multiplicity `≥ 2` at any critical
   point. Thus `CritB = ∅`.
3. **Global Hadamard diffeomorphism, conformal factor, and 5D vacuum Ricci transfer**:
   `Bridges.hadamardHomeomorph` yields a global `C^∞` diffeomorphism `c1.B_reg ≃ₘ^∞ ℍ₊` with
   smooth inverse `weylInv` and chart-independent conformal factor `A > 0`. For any affine/reflection
   Weyl transform `(y, x) ↦ (y, τ x + x₀)` (`τ = ±1`) and unimodular angular basis
   `B_ang ∈ {1, angularSwapMat}`, pulling back `localCircularChart_ricci_zero` via
   `Coordinate.ricci_pullback` and `WeylMap.ricci_lift` proves all 25 coordinate vacuum Ricci
   equations on `ℍ₊`, discharging `GlobalWeylMapData.pullback` with `F = id`.
-/

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace TruthMines.Results.VacuumBlackLensNonexistence.Reduction.GlobalWeylMap

open Filter Matrix Set Topology
open scoped ContDiff Manifold Matrix

open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumLens
open TruthMines.Results.WeylBlackLens
open TruthMines.Results.VacuumBlackLensNonexistence
open TruthMines.Results.VacuumBlackLensNonexistence.Reduction
open TruthMines.Results.VacuumBlackLensNonexistence.WeylMap (HalfPlane)

noncomputable section

/-! ## 1. Signed Conformality and Chart-Independent Critical Set -/

/-- Conformality of a signed harmonic conjugate pair `dx = σ *_q dy` (`σ = ±1`):
1. `det J(y, x) = σ * √(det q) * |dy|_q²`,
2. Wherever `|dy|_q² ≠ 0`, `Jᵀ (|dy|_q⁻² • 1) J = q`. -/
theorem signed_conjugate_conformality {q : Plane → WeylMap.BaseMat} {y x : Plane → ℝ} {z : Plane}
    {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (hQ : WeylMap.IsPosDef2 (q z))
    (hconj : ∀ a : Fin 2, WeylMap.partialP a x z = σ * WeylMap.hodgeStar q y z a)
    (hx_diff : DifferentiableAt ℝ x z) :
    (WeylMap.weylJacobian y x z).det = σ * Real.sqrt (q z).det * WeylMap.gradNormSq q y z ∧
    (WeylMap.gradNormSq q y z ≠ 0 →
      (WeylMap.weylJacobian y x z)ᵀ * ((WeylMap.gradNormSq q y z)⁻¹ • (1 : WeylMap.BaseMat)) *
        WeylMap.weylJacobian y x z = q z) := by
  have hσ_sq : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hconj_s : ∀ a : Fin 2, WeylMap.partialP a (fun u => σ * x u) z = WeylMap.hodgeStar q y z a := by
    intro a
    rw [WeylMap.partialP_const_mul a σ hx_diff, hconj a, ← mul_assoc, hσ_sq, one_mul]
  have hc := WeylMap.conjugate_conformality hQ hconj_s
  let D : WeylMap.BaseMat := Matrix.diagonal ![1, σ]
  have hJ_rel : WeylMap.weylJacobian y (fun u => σ * x u) z = D * WeylMap.weylJacobian y x z := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [D, WeylMap.weylJacobian, Matrix.mul_apply, Matrix.diagonal,
        WeylMap.partialP_const_mul _ σ hx_diff]
  refine ⟨?_, ?_⟩
  · have hdet := congrArg Matrix.det hJ_rel
    rw [Matrix.det_mul, Matrix.det_diagonal] at hdet
    simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul] at hdet
    have hmul := congrArg (σ * ·) hdet
    rw [← mul_assoc, hσ_sq, one_mul, hc.2.2.1] at hmul
    rw [← hmul]; ring
  · intro hg_ne
    have hpb := hc.2.2.2 hg_ne
    rw [hJ_rel, Matrix.transpose_mul] at hpb
    have hDD : Dᵀ * (1 : WeylMap.BaseMat) * D = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [D, Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal, hσ_sq]
    have hmid : (WeylMap.weylJacobian y x z)ᵀ * Dᵀ *
        ((WeylMap.gradNormSq q y z)⁻¹ • (1 : WeylMap.BaseMat)) * (D * WeylMap.weylJacobian y x z) =
        (WeylMap.weylJacobian y x z)ᵀ *
          ((WeylMap.gradNormSq q y z)⁻¹ • (1 : WeylMap.BaseMat)) *
          WeylMap.weylJacobian y x z := by
      calc (WeylMap.weylJacobian y x z)ᵀ * Dᵀ *
              ((WeylMap.gradNormSq q y z)⁻¹ • (1 : WeylMap.BaseMat)) *
              (D * WeylMap.weylJacobian y x z)
          = (WeylMap.weylJacobian y x z)ᵀ *
              ((WeylMap.gradNormSq q y z)⁻¹ • (Dᵀ * (1 : WeylMap.BaseMat) * D)) *
              WeylMap.weylJacobian y x z := by
            simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
        _ = (WeylMap.weylJacobian y x z)ᵀ *
              ((WeylMap.gradNormSq q y z)⁻¹ • (1 : WeylMap.BaseMat)) *
              WeylMap.weylJacobian y x z := by rw [hDD]
    rwa [hmid] at hpb

private theorem hasFDerivAt_plane_of_weylJacobian_local {F : Plane → Plane} {z : Plane}
    (hF : DifferentiableAt ℝ F z) :
    let J := WeylMap.weylJacobian (fun u => (F u).1) (fun u => (F u).2) z
    ∀ v : Plane, fderiv ℝ F z v = (J 0 0 * v.1 + J 0 1 * v.2, J 1 0 * v.1 + J 1 1 * v.2) := by
  intro J v
  have hv : v = v.1 • dir 0 + v.2 • dir 1 := by ext <;> simp [dir]
  have hcomp1 : (fderiv ℝ F z v).1 = fderiv ℝ (fun u => (F u).1) z v :=
    (congrArg (fun L => L v)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp z hF.hasFDerivAt).fderiv).symm
  have hcomp2 : (fderiv ℝ F z v).2 = fderiv ℝ (fun u => (F u).2) z v :=
    (congrArg (fun L => L v)
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp z hF.hasFDerivAt).fderiv).symm
  apply Prod.ext
  · rw [hcomp1]; conv_lhs => rw [hv]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    simp [J, WeylMap.weylJacobian, WeylMap.partialP, mul_comm]
  · rw [hcomp2]; conv_lhs => rw [hv]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    simp [J, WeylMap.weylJacobian, WeylMap.partialP, mul_comm]

private theorem fderiv_equiv_of_weylJacobian_det_ne_zero_local {F : Plane → Plane} {z : Plane}
    (hF : DifferentiableAt ℝ F z)
    (hdet : (WeylMap.weylJacobian (fun u => (F u).1) (fun u => (F u).2) z).det ≠ 0) :
    ∃ L : Plane ≃L[ℝ] Plane, (L : Plane →L[ℝ] Plane) = fderiv ℝ F z := by
  let J := WeylMap.weylJacobian (fun u => (F u).1) (fun u => (F u).2) z
  have hdet' : J 0 0 * J 1 1 - J 0 1 * J 1 0 ≠ 0 := by simpa [Matrix.det_fin_two] using hdet
  have hinj : Function.Injective (fderiv ℝ F z) := by
    have hker : ∀ v : Plane, fderiv ℝ F z v = 0 → v = 0 := by
      intro v hv
      have hev := hasFDerivAt_plane_of_weylJacobian_local hF v
      rw [hv] at hev
      have h0 : J 0 0 * v.1 + J 0 1 * v.2 = 0 := (congrArg Prod.fst hev).symm
      have h1 : J 1 0 * v.1 + J 1 1 * v.2 = 0 := (congrArg Prod.snd hev).symm
      have hv1 : (J 0 0 * J 1 1 - J 0 1 * J 1 0) * v.1 = 0 := by
        linear_combination J 1 1 * h0 - J 0 1 * h1
      have hv2 : (J 0 0 * J 1 1 - J 0 1 * J 1 0) * v.2 = 0 := by
        linear_combination J 0 0 * h1 - J 1 0 * h0
      exact Prod.ext ((mul_eq_zero.mp hv1).resolve_left hdet') ((mul_eq_zero.mp hv2).resolve_left hdet')
    intro u v huv
    exact sub_eq_zero.mp (hker (u - v) (by rw [map_sub, huv, sub_self]))
  have hsurj : Function.Surjective (fderiv ℝ F z).toLinearMap :=
    LinearMap.injective_iff_surjective.mp hinj
  exact ⟨(LinearEquiv.ofBijective (fderiv ℝ F z).toLinearMap ⟨hinj, hsurj⟩).toContinuousLinearEquiv,
    rfl⟩

/-- Smoothness of `nhc.xB ∘ lc.chart.symm` on `lc.chart.target`. -/
theorem xB_comp_chart_symm_smooth {S : SmoothVacuumBlackHoleExterior} {c1 : OrbitManifoldData S}
    (nhc : NormalizedHarmonicConjugate S c1) (lc : LocalCircularChart S c1.B_reg c1.proj) :
    ContDiffOn ℝ ∞ (fun u => nhc.xB (lc.chart.symm u)) lc.chart.target := by
  intro z hz
  have h1 : ContMDiffAt 𝓘(ℝ, Plane) 𝓘(ℝ, ℝ) ∞ (fun u => nhc.xB (lc.chart.symm u)) z :=
    (nhc.xB_smooth (lc.chart.symm z)).comp z (contMDiffAt_symm_of_mem_maximalAtlas lc.chart_mem hz)
  exact (contMDiffAt_iff_contDiffAt.mp h1).contDiffWithinAt

/-- Intrinsic critical point predicate on `c1.B_reg`: `dyB = 0` in a `LocalCircularChart`. -/
def isCritB (S : SmoothVacuumBlackHoleExterior) (c1 : OrbitManifoldData S) (b : c1.B_reg) : Prop :=
  ∃ lc : LocalCircularChart S c1.B_reg c1.proj, b ∈ lc.chart.source ∧
    fderiv ℝ (fun u => yB S c1 (lc.chart.symm u)) (lc.chart b) = 0

/-- Equivalence between vanishing Fréchet derivative and vanishing `q`-gradient norm squared. -/
theorem fderiv_eq_zero_iff_gradNormSq_zero {q : Plane → WeylMap.BaseMat} {y : Plane → ℝ}
    {z : Plane} (hQ : WeylMap.IsPosDef2 (q z)) :
    fderiv ℝ y z = 0 ↔ WeylMap.gradNormSq q y z = 0 := by
  constructor
  · intro h0
    unfold WeylMap.gradNormSq WeylMap.partialP
    simp [h0]
  · intro h0
    have hv0 : (fun a : Fin 2 => WeylMap.partialP a y z) = 0 := by
      by_contra hne
      have hpos := hQ.inv_posDef.quad_pos hne
      change 0 < WeylMap.gradNormSq q y z at hpos
      linarith only [h0, hpos]
    apply ContinuousLinearMap.ext
    rintro ⟨v₁, v₂⟩
    have hsp : (v₁, v₂) = v₁ • dir 0 + v₂ • dir 1 := by ext <;> simp [dir]
    rw [hsp, map_add, map_smul, map_smul]
    change v₁ * WeylMap.partialP 0 y z + v₂ * WeylMap.partialP 1 y z = 0
    rw [congrFun hv0 0, congrFun hv0 1]
    simp

/-- Chart independence of `isCritB`: `b` is critical iff `fderiv (yB ∘ lc.chart.symm) (lc.chart b) = 0`
in ANY `LocalCircularChart` containing `b`. -/
theorem isCritB_iff_in_chart (S : SmoothVacuumBlackHoleExterior) (c1 : OrbitManifoldData S)
    (lc : LocalCircularChart S c1.B_reg c1.proj) {b : c1.B_reg} (hb : b ∈ lc.chart.source) :
    isCritB S c1 b ↔ fderiv ℝ (fun u => yB S c1 (lc.chart.symm u)) (lc.chart b) = 0 := by
  constructor
  · rintro ⟨lc', hb', h0'⟩
    let φ : Plane → Plane := fun u => lc'.chart (lc.chart.symm u)
    have hφ_diff : DifferentiableAt ℝ φ (lc.chart b) := by
      have h1 : ContMDiffAt 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) ∞ φ (lc.chart b) :=
        (contMDiffAt_of_mem_maximalAtlas lc'.chart_mem (by simpa [lc.chart.left_inv hb] using hb')).comp
          (lc.chart b) (contMDiffAt_symm_of_mem_maximalAtlas lc.chart_mem (lc.chart.map_source hb))
      exact (contMDiffAt_iff_contDiffAt.mp h1).differentiableAt (by simp)
    have hy'_diff : DifferentiableAt ℝ (fun u => yB S c1 (lc'.chart.symm u)) (φ (lc.chart b)) := by
      have hφb : φ (lc.chart b) = lc'.chart b := by simp [φ, lc.chart.left_inv hb]
      rw [hφb]
      exact ((yB_comp_chart_symm_smooth S c1 lc').contDiffAt
        (lc'.chart.open_target.mem_nhds (lc'.chart.map_source hb'))).differentiableAt (by simp)
    have hev : (fun u => yB S c1 (lc.chart.symm u)) =ᶠ[𝓝 (lc.chart b)]
        (fun u => yB S c1 (lc'.chart.symm (φ u))) := by
      have hopen : IsOpen (lc.chart.target ∩ lc.chart.symm ⁻¹' lc'.chart.source) :=
        lc.chart.continuousOn_symm.isOpen_inter_preimage lc.chart.open_target lc'.chart.open_source
      filter_upwards [hopen.mem_nhds ⟨lc.chart.map_source hb, by simpa [lc.chart.left_inv hb] using hb'⟩]
        with u hu
      simp only [φ, lc'.chart.left_inv hu.2]
    have hcomp : HasFDerivAt (fun u => yB S c1 (lc'.chart.symm (φ u)))
        ((fderiv ℝ (fun u => yB S c1 (lc'.chart.symm u)) (φ (lc.chart b))).comp
          (fderiv ℝ φ (lc.chart b))) (lc.chart b) :=
      hy'_diff.hasFDerivAt.comp (lc.chart b) hφ_diff.hasFDerivAt
    have hφb : φ (lc.chart b) = lc'.chart b := by simp [φ, lc.chart.left_inv hb]
    rw [hφb, h0', ContinuousLinearMap.zero_comp] at hcomp
    exact (hcomp.congr_of_eventuallyEq hev).fderiv
  · intro h0; exact ⟨lc, hb, h0⟩

theorem not_isCritB_iff_gradNormSq_pos (S : SmoothVacuumBlackHoleExterior) (c1 : OrbitManifoldData S)
    (lc : LocalCircularChart S c1.B_reg c1.proj) {b : c1.B_reg} (hb : b ∈ lc.chart.source) :
    ¬ isCritB S c1 b ↔
      0 < WeylMap.gradNormSq lc.q (fun u => yB S c1 (lc.chart.symm u)) (lc.chart b) := by
  have hQ := lc.q_pos (lc.chart b) (lc.chart.map_source hb)
  have hnn : 0 ≤ WeylMap.gradNormSq lc.q (fun u => yB S c1 (lc.chart.symm u)) (lc.chart b) :=
    hQ.inv_posDef.quad_nonneg _
  rw [isCritB_iff_in_chart S c1 lc hb, fderiv_eq_zero_iff_gradNormSq_zero hQ]
  exact ⟨fun hne => lt_of_le_of_ne hnn (Ne.symm hne), fun hpos => hpos.ne'⟩

/-- The critical locus `{b : c1.B_reg | isCritB S c1 b}` is closed in `c1.B_reg`. -/
theorem isClosed_critB (S : SmoothVacuumBlackHoleExterior) (c1 : OrbitManifoldData S) :
    IsClosed {b : c1.B_reg | isCritB S c1 b} := by
  rw [← isOpen_compl_iff]
  rw [isOpen_iff_forall_mem_open]
  intro b hb
  obtain ⟨lc, hlc⟩ := c1.atlas b
  have hne : fderiv ℝ (fun u => yB S c1 (lc.chart.symm u)) (lc.chart b) ≠ 0 :=
    fun h0 => hb ((isCritB_iff_in_chart S c1 lc hlc).mpr h0)
  have hfd_cont : ContinuousOn (fderiv ℝ (fun u => yB S c1 (lc.chart.symm u))) lc.chart.target :=
    fun z hz =>
      (((yB_comp_chart_symm_smooth S c1 lc).contDiffAt
        (lc.chart.open_target.mem_nhds hz)).fderiv_right (m := 1) (by simp)).continuousAt.continuousWithinAt
  have hU_t : IsOpen (lc.chart.target ∩
      (fderiv ℝ (fun u => yB S c1 (lc.chart.symm u))) ⁻¹' ({0}ᶜ)) :=
    hfd_cont.isOpen_inter_preimage lc.chart.open_target isClosed_singleton.isOpen_compl
  let U : Set c1.B_reg := lc.chart.source ∩ lc.chart ⁻¹'
    (lc.chart.target ∩ (fderiv ℝ (fun u => yB S c1 (lc.chart.symm u))) ⁻¹' ({0}ᶜ))
  refine ⟨U, ?_, ?_, ?_⟩
  · intro b' hb'
    show ¬ isCritB S c1 b'
    rw [isCritB_iff_in_chart S c1 lc hb'.1]
    exact hb'.2.2
  · exact lc.chart.continuousOn_toFun.isOpen_inter_preimage lc.chart.open_source hU_t
  · exact ⟨hlc, lc.chart.map_source hlc, hne⟩

/-- The locally constant set of `weylMapB nhc` on `c1.B_reg`. -/
private def constSet {S : SmoothVacuumBlackHoleExterior} {c1 : OrbitManifoldData S}
    (nhc : NormalizedHarmonicConjugate S c1) : Set c1.B_reg :=
  {b : c1.B_reg | ∃ U : Set c1.B_reg, IsOpen U ∧ b ∈ U ∧
    ∀ b' ∈ U, weylMapB nhc b' = weylMapB nhc b}

private theorem constSet_subset_critB {S : SmoothVacuumBlackHoleExterior} {c1 : OrbitManifoldData S}
    (nhc : NormalizedHarmonicConjugate S c1) :
    constSet nhc ⊆ {b : c1.B_reg | isCritB S c1 b} := by
  rintro b ⟨U, hU_open, hbU, hU_const⟩
  obtain ⟨lc, hlc⟩ := c1.atlas b
  show isCritB S c1 b
  rw [isCritB_iff_in_chart S c1 lc hlc]
  have hopen : IsOpen (lc.chart.target ∩ lc.chart.symm ⁻¹' U) :=
    lc.chart.continuousOn_symm.isOpen_inter_preimage lc.chart.open_target hU_open
  have hev : (fun u => yB S c1 (lc.chart.symm u)) =ᶠ[𝓝 (lc.chart b)] fun _ => yB S c1 b := by
    filter_upwards [hopen.mem_nhds ⟨lc.chart.map_source hlc, by simpa [lc.chart.left_inv hlc] using hbU⟩]
      with u hu
    have heq := congrArg (fun w : HalfPlane => w.1.1) (hU_const (lc.chart.symm u) hu.2)
    exact heq
  rw [hev.fderiv_eq, fderiv_const_apply]

private theorem isClopen_constSet {S : SmoothVacuumBlackHoleExterior} {c1 : OrbitManifoldData S}
    (nhc : NormalizedHarmonicConjugate S c1) : IsClopen (constSet nhc) := by
  refine ⟨?_, ?_⟩
  · -- IsClosed: show `closure (constSet nhc) ⊆ constSet nhc`
    rw [← closure_subset_iff_isClosed]
    intro b₀ hb₀
    have hb₀_crit : isCritB S c1 b₀ :=
      (isClosed_critB S c1).closure_subset_iff.mpr (constSet_subset_critB nhc) hb₀
    obtain ⟨lc, hlc⟩ := c1.atlas b₀
    have hcrit : fderiv ℝ (fun u => yB S c1 (lc.chart.symm u)) (lc.chart b₀) = 0 :=
      (isCritB_iff_in_chart S c1 lc hlc).mp hb₀_crit
    rcases critical_point_const_or_isolated_mult_two lc.chart.open_target (lc.chart.map_source hlc)
        lc.q_smooth lc.q_pos (yB_comp_chart_symm_smooth S c1 lc)
        (xB_comp_chart_symm_smooth nhc lc) (nhc.chartSign_pm lc) (nhc.xB_hodge lc) hcrit with
        ⟨r, hr, hr_sub, hconst⟩ | ⟨r, hr, hr_sub, hisol, _⟩
    · let U : Set c1.B_reg := lc.chart.source ∩ lc.chart ⁻¹' Metric.ball (lc.chart b₀) r
      refine ⟨U, lc.chart.continuousOn_toFun.isOpen_inter_preimage lc.chart.open_source
        Metric.isOpen_ball, ⟨hlc, Metric.mem_ball_self hr⟩, fun b' hb' => ?_⟩
      have hval := hconst (lc.chart b') hb'.2
      apply Subtype.ext
      apply Prod.ext
      · simpa [weylMapB, lc.chart.left_inv hb'.1, lc.chart.left_inv hlc] using hval.1
      · simpa [weylMapB, lc.chart.left_inv hb'.1, lc.chart.left_inv hlc] using hval.2
    · let U : Set c1.B_reg := lc.chart.source ∩ lc.chart ⁻¹' Metric.ball (lc.chart b₀) r
      have hU_open : IsOpen U :=
        lc.chart.continuousOn_toFun.isOpen_inter_preimage lc.chart.open_source Metric.isOpen_ball
      obtain ⟨b₁, hb₁U, hb₁_const⟩ := mem_closure_iff.mp hb₀ U hU_open ⟨hlc, Metric.mem_ball_self hr⟩
      by_cases hEq : b₁ = b₀
      · rwa [← hEq]
      · exfalso
        have hz_ne : lc.chart b₁ ≠ lc.chart b₀ := fun heq => hEq (lc.chart.injOn hb₁U.1 hlc heq)
        have hcrit1 : fderiv ℝ (fun u => yB S c1 (lc.chart.symm u)) (lc.chart b₁) = 0 :=
          (isCritB_iff_in_chart S c1 lc hb₁U.1).mp (constSet_subset_critB nhc hb₁_const)
        exact hisol (lc.chart b₁) hb₁U.2 hz_ne hcrit1
  · -- IsOpen
    rw [isOpen_iff_forall_mem_open]
    rintro b ⟨U, hU_open, hbU, hU_const⟩
    exact ⟨U, fun b' hb' => ⟨U, hU_open, hb', fun b'' hb'' =>
      (hU_const b'' hb'').trans (hU_const b' hb').symm⟩, hU_open, hbU⟩

private theorem constSet_empty {S : SmoothVacuumBlackHoleExterior} {c1 : OrbitManifoldData S}
    (nhc : NormalizedHarmonicConjugate S c1) : constSet nhc = ∅ := by
  obtain ⟨b_star, _, lc, hlc, hgrad⟩ := exists_unique_far_regular_preimage nhc
  have hnot_crit : ¬ isCritB S c1 b_star := (not_isCritB_iff_gradNormSq_pos S c1 lc hlc).mpr hgrad
  have hnot_const : b_star ∉ constSet nhc := fun h => hnot_crit (constSet_subset_critB nhc h)
  rcases isClopen_iff.mp (isClopen_constSet nhc) with h | h
  · exact h
  · exfalso; exact hnot_const (by rw [h]; trivial)

/-- Every critical point of `yB` on `c1.B_reg` is isolated in the critical locus and has local
multiplicity `≥ 2` in the image of `weylMapB nhc`. -/
private theorem critB_isolated_and_mult_two {S : SmoothVacuumBlackHoleExterior}
    {c1 : OrbitManifoldData S} (nhc : NormalizedHarmonicConjugate S c1)
    {b₀ : c1.B_reg} (hb₀ : isCritB S c1 b₀) :
    (∃ V : Set c1.B_reg, IsOpen V ∧ b₀ ∈ V ∧
      ∀ b ∈ V, isCritB S c1 b → b = b₀) ∧
    (∃ δ > 0, ∀ w : HalfPlane, dist w.1 (weylMapB nhc b₀).1 < δ → w ≠ weylMapB nhc b₀ →
      ∃ b₁ b₂ : c1.B_reg, b₁ ≠ b₂ ∧ weylMapB nhc b₁ = w ∧ weylMapB nhc b₂ = w) := by
  obtain ⟨lc, hlc⟩ := c1.atlas b₀
  have hcrit : fderiv ℝ (fun u => yB S c1 (lc.chart.symm u)) (lc.chart b₀) = 0 :=
    (isCritB_iff_in_chart S c1 lc hlc).mp hb₀
  rcases critical_point_const_or_isolated_mult_two lc.chart.open_target (lc.chart.map_source hlc)
      lc.q_smooth lc.q_pos (yB_comp_chart_symm_smooth S c1 lc)
      (xB_comp_chart_symm_smooth nhc lc) (nhc.chartSign_pm lc) (nhc.xB_hodge lc) hcrit with
      ⟨r, hr, _, hconst⟩ | ⟨r, hr, hr_sub, hisol, δ, hδ, hmult⟩
  · exfalso
    have hb₀_const : b₀ ∈ constSet nhc := by
      let U : Set c1.B_reg := lc.chart.source ∩ lc.chart ⁻¹' Metric.ball (lc.chart b₀) r
      refine ⟨U, lc.chart.continuousOn_toFun.isOpen_inter_preimage lc.chart.open_source
        Metric.isOpen_ball, ⟨hlc, Metric.mem_ball_self hr⟩, fun b' hb' => ?_⟩
      have hval := hconst (lc.chart b') hb'.2
      apply Subtype.ext; apply Prod.ext
      · simpa [weylMapB, lc.chart.left_inv hb'.1, lc.chart.left_inv hlc] using hval.1
      · simpa [weylMapB, lc.chart.left_inv hb'.1, lc.chart.left_inv hlc] using hval.2
    rw [constSet_empty nhc] at hb₀_const
    exact hb₀_const
  · refine ⟨?_, ?_⟩
    · let V : Set c1.B_reg := lc.chart.source ∩ lc.chart ⁻¹' Metric.ball (lc.chart b₀) r
      refine ⟨V, lc.chart.continuousOn_toFun.isOpen_inter_preimage lc.chart.open_source
        Metric.isOpen_ball, ⟨hlc, Metric.mem_ball_self hr⟩, fun b hb hbcrit => ?_⟩
      by_contra hne
      have hz_ne : lc.chart b ≠ lc.chart b₀ := fun heq => hne (lc.chart.injOn hb.1 hlc heq)
      exact hisol (lc.chart b) hb.2 hz_ne ((isCritB_iff_in_chart S c1 lc hb.1).mp hbcrit)
    · refine ⟨δ, hδ, fun w hw hwne => ?_⟩
      have hw_ball : w.1 ∈ Metric.ball (yB S c1 (lc.chart.symm (lc.chart b₀)),
          nhc.xB (lc.chart.symm (lc.chart b₀))) δ := by
        simpa [weylMapB, lc.chart.left_inv hlc] using hw
      have hw_ne' : w.1 ≠ (yB S c1 (lc.chart.symm (lc.chart b₀)),
          nhc.xB (lc.chart.symm (lc.chart b₀))) := by
        intro heq; apply hwne; apply Subtype.ext
        simpa [weylMapB, lc.chart.left_inv hlc] using heq
      obtain ⟨z₁, hz₁, z₂, hz₂, hzne, hF₁, hF₂⟩ := hmult w.1 hw_ball hw_ne'
      refine ⟨lc.chart.symm z₁, lc.chart.symm z₂, ?_, Subtype.ext hF₁, Subtype.ext hF₂⟩
      intro heq
      exact hzne (lc.chart.symm.injOn (hr_sub hz₁) (hr_sub hz₂) heq)

/-! ## 2. Local Diffeomorphism Away from `CritB`, Punctured Half-Plane Path-Connectedness, and `CritB = ∅` -/

/-- Local `C^∞` open partial homeomorphism for `weylMapB nhc` at any non-critical point `b`. -/
private theorem weylMapB_local_smooth_inverse {S : SmoothVacuumBlackHoleExterior}
    {c1 : OrbitManifoldData S} (nhc : NormalizedHarmonicConjugate S c1)
    {b : c1.B_reg} (hb : ¬ isCritB S c1 b) :
    ∃ (lc : LocalCircularChart S c1.B_reg c1.proj) (φ : OpenPartialHomeomorph Plane Plane),
      b ∈ lc.chart.source ∧
      lc.chart b ∈ φ.source ∧
      φ.source ⊆ lc.chart.target ∧
      φ.target ⊆ {p : Plane | 0 < p.1} ∧
      (∀ z ∈ φ.source, φ z = (weylMapB nhc (lc.chart.symm z)).1) ∧
      ContDiffOn ℝ ∞ φ.symm φ.target := by
  obtain ⟨lc, hlc⟩ := c1.atlas b
  let y : Plane → ℝ := fun u => yB S c1 (lc.chart.symm u)
  let x : Plane → ℝ := fun u => nhc.xB (lc.chart.symm u)
  let F : Plane → Plane := fun u => (y u, x u)
  have hF_sm : ContDiffOn ℝ ∞ F lc.chart.target :=
    (yB_comp_chart_symm_smooth S c1 lc).prodMk (xB_comp_chart_symm_smooth nhc lc)
  have hz : lc.chart b ∈ lc.chart.target := lc.chart.map_source hlc
  have hF_diff : DifferentiableAt ℝ F (lc.chart b) :=
    (hF_sm.contDiffAt (lc.chart.open_target.mem_nhds hz)).differentiableAt (by simp)
  have hx_diff : DifferentiableAt ℝ x (lc.chart b) :=
    ((xB_comp_chart_symm_smooth nhc lc).contDiffAt (lc.chart.open_target.mem_nhds hz)).differentiableAt (by simp)
  have hgrad_pos : 0 < WeylMap.gradNormSq lc.q y (lc.chart b) :=
    (not_isCritB_iff_gradNormSq_pos S c1 lc hlc).mp hb
  have hQ := lc.q_pos (lc.chart b) hz
  have hconf := signed_conjugate_conformality (nhc.chartSign_pm lc) hQ
    (nhc.xB_hodge lc (lc.chart b) hz) hx_diff
  have hdet_ne : (WeylMap.weylJacobian (fun u => (F u).1) (fun u => (F u).2) (lc.chart b)).det ≠ 0 := by
    change (WeylMap.weylJacobian y x (lc.chart b)).det ≠ 0
    rw [hconf.1]
    have hσ_ne : nhc.chartSign lc ≠ 0 := by
      rcases nhc.chartSign_pm lc with h | h <;> rw [h] <;> norm_num
    exact mul_ne_zero (mul_ne_zero hσ_ne (Real.sqrt_pos.mpr hQ.det_pos).ne') hgrad_pos.ne'
  obtain ⟨L, hL⟩ := fderiv_equiv_of_weylJacobian_det_ne_zero_local hF_diff hdet_ne
  have hderiv : HasFDerivAt F (L : Plane →L[ℝ] Plane) (lc.chart b) := by
    rw [hL]; exact hF_diff.hasFDerivAt
  obtain ⟨φ, hφ_eq, hzφ, hsrc, _, hφ_symm_cd⟩ :=
    TruthMines.Core.Geometry.Lorentzian.SpacelikeCollar.smoothInverseOn
      lc.chart.open_target hF_sm hz L hderiv
  have htgt : φ.target ⊆ {p : Plane | 0 < p.1} := fun p hp => by
    have hsym := hsrc (φ.map_target hp)
    have h1 : F (φ.symm p) = p := by
      have h2 := φ.right_inv hp
      rwa [hφ_eq] at h2
    rw [← h1]
    exact yB_pos S c1 (lc.chart.symm (φ.symm p))
  refine ⟨lc, φ, hlc, hzφ, hsrc, htgt, fun z _ => congrFun hφ_eq z, hφ_symm_cd⟩

/-- Constructing an `OpenPartialHomeomorph c1.B_reg HalfPlane` around a non-critical point `b`. -/
private theorem weylMapB_openPartialHomeomorph_at {S : SmoothVacuumBlackHoleExterior}
    {c1 : OrbitManifoldData S} (nhc : NormalizedHarmonicConjugate S c1)
    {b : c1.B_reg} (hb : ¬ isCritB S c1 b) :
    ∃ e : OpenPartialHomeomorph c1.B_reg HalfPlane,
      b ∈ e.source ∧ Set.EqOn (weylMapB nhc) e e.source := by
  classical
  obtain ⟨lc, φ, hlc, hzφ, hsrc, htgt, hφ_eq, _⟩ := weylMapB_local_smooth_inverse nhc hb
  let src : Set c1.B_reg := lc.chart.source ∩ lc.chart ⁻¹' φ.source
  let tgt : Set HalfPlane := Subtype.val ⁻¹' φ.target
  have hsrc_open : IsOpen src :=
    lc.chart.continuousOn_toFun.isOpen_inter_preimage lc.chart.open_source φ.open_source
  have htgt_open : IsOpen tgt := φ.open_target.preimage continuous_subtype_val
  let e : OpenPartialHomeomorph c1.B_reg HalfPlane :=
    { toFun := weylMapB nhc
      invFun := fun w => lc.chart.symm (φ.symm w.1)
      source := src
      target := tgt
      map_source' := fun u hu => by
        show (weylMapB nhc u).1 ∈ φ.target
        have h1 : (weylMapB nhc u).1 = φ (lc.chart u) := by
          rw [hφ_eq (lc.chart u) hu.2, lc.chart.left_inv hu.1]
        rw [h1]
        exact φ.map_source hu.2
      map_target' := fun w hw => by
        have hw' : w.1 ∈ φ.target := hw
        have hsym_src : φ.symm w.1 ∈ φ.source := φ.map_target hw'
        refine ⟨lc.chart.map_target (hsrc hsym_src), ?_⟩
        simpa [lc.chart.right_inv (hsrc hsym_src)] using hsym_src
      left_inv' := fun u hu => by
        have h1 : (weylMapB nhc u).1 = φ (lc.chart u) := by
          rw [hφ_eq (lc.chart u) hu.2, lc.chart.left_inv hu.1]
        change lc.chart.symm (φ.symm (weylMapB nhc u).1) = u
        rw [h1, φ.left_inv hu.2, lc.chart.left_inv hu.1]
      right_inv' := fun w hw => by
        have hw' : w.1 ∈ φ.target := hw
        have hsym_src : φ.symm w.1 ∈ φ.source := φ.map_target hw'
        apply Subtype.ext
        change (weylMapB nhc (lc.chart.symm (φ.symm w.1))).1 = w.1
        rw [← hφ_eq (φ.symm w.1) hsym_src, φ.right_inv hw']
      open_source := hsrc_open
      open_target := htgt_open
      continuousOn_toFun := (weylMapB_continuous nhc).continuousOn
      continuousOn_invFun :=
        lc.chart.continuousOn_symm.comp
          (φ.continuousOn_invFun.comp continuous_subtype_val.continuousOn (fun _ hw => hw))
          (fun _ hw => hsrc (φ.map_target hw)) }
  exact ⟨e, ⟨hlc, hzφ⟩, fun _ _ => rfl⟩

/-- Compactness of a closed rectangle `[a₁, b₁] × [a₂, b₂]` inside `HalfPlane` when `0 < a₁`. -/
private theorem isCompact_halfPlane_box {a₁ b₁ a₂ b₂ : ℝ} (ha₁ : 0 < a₁) :
    IsCompact ({w : HalfPlane | w.1 ∈ Icc a₁ b₁ ×ˢ Icc a₂ b₂}) := by
  have himg : Subtype.val '' ({w : HalfPlane | w.1 ∈ Icc a₁ b₁ ×ˢ Icc a₂ b₂}) =
      Icc a₁ b₁ ×ˢ Icc a₂ b₂ := by
    ext u; constructor
    · rintro ⟨w, hw, rfl⟩; exact hw
    · intro hu; exact ⟨⟨u, lt_of_lt_of_le ha₁ hu.1.1⟩, hu, rfl⟩
  have hind : Topology.IsInducing (Subtype.val : HalfPlane → Plane) := ⟨rfl⟩
  rw [hind.isCompact_iff, himg]
  exact isCompact_Icc.prod isCompact_Icc

/-- Removing a closed locally-finite set `S` from `HalfPlane` leaves a path-connected open set
(2-segment polygonal avoidance). -/
private theorem isPathConnected_halfPlane_compl_of_locally_finite
    {S_crit : Set HalfPlane} (hne : (S_critᶜ).Nonempty)
    (hfin : ∀ K : Set HalfPlane, IsCompact K → (S_crit ∩ K).Finite) :
    IsPathConnected S_critᶜ := by
  refine ⟨hne.choose, hne.choose_spec, fun {q} hq => ?_⟩
  set p := hne.choose
  have hp : p ∈ S_critᶜ := hne.choose_spec
  by_cases hpq : p = q
  · subst hpq; exact JoinedIn.refl hp
  let d : Plane := q.1 - p.1
  have hd_ne : d ≠ 0 := fun h0 => hpq (Subtype.ext (sub_eq_zero.mp h0).symm)
  have hD_pos : 0 < d.1 ^ 2 + d.2 ^ 2 := by
    by_contra hle
    push Not at hle
    have h1 : d.1 = 0 := by nlinarith [sq_nonneg d.1, sq_nonneg d.2]
    have h2 : d.2 = 0 := by nlinarith [sq_nonneg d.1, sq_nonneg d.2]
    exact hd_ne (Prod.ext h1 h2)
  let m : Plane := ((p.1.1 + q.1.1) / 2, (p.1.2 + q.1.2) / 2)
  have hm_pos : 0 < m.1 := by
    change 0 < (p.1.1 + q.1.1) / 2
    linarith only [p.2, q.2]
  let v : Plane := (-d.2, d.1)
  let ε : ℝ := m.1 / (2 * (|v.1| + 1))
  have hε_pos : 0 < ε := by dsimp only [ε]; positivity
  have hm_v_ge : ∀ t ∈ Icc (0 : ℝ) ε, m.1 / 2 ≤ m.1 + t * v.1 := fun t ht => by
    have h1 : t * |v.1| ≤ ε * |v.1| := mul_le_mul_of_nonneg_right ht.2 (abs_nonneg _)
    have h2 : ε * |v.1| ≤ m.1 / 2 := by
      dsimp only [ε]
      have hden : 0 < 2 * (|v.1| + 1) := by positivity
      rw [div_mul_eq_mul_div, div_le_div_iff₀ hden (by norm_num : (0 : ℝ) < 2)]
      nlinarith only [hm_pos, abs_nonneg v.1]
    have h3 : -(t * |v.1|) ≤ t * v.1 := by
      have := neg_abs_le (t * v.1)
      rwa [abs_mul, abs_of_nonneg ht.1] at this
    linarith only [h1, h2, h3]
  -- Enclosing compact box `K_box ⊆ HalfPlane` containing `p, q`, and `m + t • v` for all `t ∈ [0, ε]`
  let a₁ : ℝ := min (min p.1.1 q.1.1) (m.1 / 2)
  let b₁ : ℝ := max (max p.1.1 q.1.1) (m.1 + ε * |v.1|)
  let a₂ : ℝ := min (min p.1.2 q.1.2) (m.2 - ε * |v.2|)
  let b₂ : ℝ := max (max p.1.2 q.1.2) (m.2 + ε * |v.2|)
  have ha₁_pos : 0 < a₁ := lt_min (lt_min p.2 q.2) (half_pos hm_pos)
  let K_plane : Set Plane := Icc a₁ b₁ ×ˢ Icc a₂ b₂
  have hK_conv : Convex ℝ K_plane := (convex_Icc a₁ b₁).prod (convex_Icc a₂ b₂)
  let K_box : Set HalfPlane := {w : HalfPlane | w.1 ∈ K_plane}
  have hK_comp : IsCompact K_box := isCompact_halfPlane_box ha₁_pos
  have hp_K : p.1 ∈ K_plane :=
    ⟨⟨le_trans (min_le_left _ _) (min_le_left _ _), le_trans (le_max_left _ _) (le_max_left _ _)⟩,
     ⟨le_trans (min_le_left _ _) (min_le_left _ _), le_trans (le_max_left _ _) (le_max_left _ _)⟩⟩
  have hq_K : q.1 ∈ K_plane :=
    ⟨⟨le_trans (min_le_left _ _) (min_le_right _ _), le_trans (le_max_right _ _) (le_max_left _ _)⟩,
     ⟨le_trans (min_le_left _ _) (min_le_right _ _), le_trans (le_max_right _ _) (le_max_left _ _)⟩⟩
  have hmv_K : ∀ t ∈ Icc (0 : ℝ) ε, m + t • v ∈ K_plane := fun t ht => by
    have h1 : m.1 + t * v.1 ≤ m.1 + ε * |v.1| := by
      have := le_abs_self (t * v.1)
      rw [abs_mul, abs_of_nonneg ht.1] at this
      linarith only [this, mul_le_mul_of_nonneg_right ht.2 (abs_nonneg v.1)]
    have h2 : m.2 - ε * |v.2| ≤ m.2 + t * v.2 := by
      have := neg_abs_le (t * v.2)
      rw [abs_mul, abs_of_nonneg ht.1] at this
      linarith only [this, mul_le_mul_of_nonneg_right ht.2 (abs_nonneg v.2)]
    have h3 : m.2 + t * v.2 ≤ m.2 + ε * |v.2| := by
      have := le_abs_self (t * v.2)
      rw [abs_mul, abs_of_nonneg ht.1] at this
      linarith only [this, mul_le_mul_of_nonneg_right ht.2 (abs_nonneg v.2)]
    exact ⟨⟨le_trans (min_le_right _ _) (hm_v_ge t ht), le_trans h1 (le_max_right _ _)⟩,
           ⟨le_trans (min_le_right _ _) h2, le_trans h3 (le_max_right _ _)⟩⟩
  -- Finite bad parameter set `B_t ⊂ ℝ`
  let F_bad : Set HalfPlane := S_crit ∩ K_box
  have hF_fin : F_bad.Finite := hfin K_box hK_comp
  let tL : HalfPlane → ℝ := fun w =>
    ((w.1.1 - p.1.1) * v.1 + (w.1.2 - p.1.2) * v.2) /
      (2 * ((w.1.1 - p.1.1) * d.1 + (w.1.2 - p.1.2) * d.2))
  let tR : HalfPlane → ℝ := fun w =>
    ((w.1.1 - q.1.1) * v.1 + (w.1.2 - q.1.2) * v.2) /
      (-2 * ((w.1.1 - q.1.1) * d.1 + (w.1.2 - q.1.2) * d.2))
  let Bad_t : Set ℝ := (tL '' F_bad) ∪ (tR '' F_bad)
  have hBad_fin : Bad_t.Finite := (hF_fin.image tL).union (hF_fin.image tR)
  have hgood_ne : (Ioo (0 : ℝ) ε \ Bad_t).Nonempty :=
    ((Set.Ioo_infinite hε_pos).sdiff hBad_fin).nonempty
  obtain ⟨t₀, ht₀_Ioo, ht₀_notBad⟩ := hgood_ne
  have ht₀_Icc : t₀ ∈ Icc (0 : ℝ) ε := ⟨ht₀_Ioo.1.le, ht₀_Ioo.2.le⟩
  let c_pt : Plane := m + t₀ • v
  have hc_pos : 0 < c_pt.1 := lt_of_lt_of_le (half_pos hm_pos) (hm_v_ge t₀ ht₀_Icc)
  let c : HalfPlane := ⟨c_pt, hc_pos⟩
  have hsegL : ∀ (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1),
      (⟨(1 - s) • p.1 + s • c.1, by
        have hmem := hK_conv hp_K (hmv_K t₀ ht₀_Icc) (sub_nonneg.mpr hs.2) hs.1 (by ring)
        exact lt_of_lt_of_le ha₁_pos hmem.1.1⟩ : HalfPlane) ∈ S_critᶜ := by
    intro s hs hcrit
    have hs_ne : s ≠ 0 := by
      intro hs0; subst hs0; apply hp
      convert hcrit using 1; apply Subtype.ext; simp
    have hs_pos : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm hs_ne)
    let w : HalfPlane := ⟨(1 - s) • p.1 + s • c.1,
      lt_of_lt_of_le ha₁_pos (hK_conv hp_K (hmv_K t₀ ht₀_Icc) (sub_nonneg.mpr hs.2) hs.1 (by ring)).1.1⟩
    have hw_F : w ∈ F_bad :=
      ⟨hcrit, hK_conv hp_K (hmv_K t₀ ht₀_Icc) (sub_nonneg.mpr hs.2) hs.1 (by ring)⟩
    have hnum : (w.1.1 - p.1.1) * v.1 + (w.1.2 - p.1.2) * v.2 =
        s * t₀ * (d.1 ^ 2 + d.2 ^ 2) := by
      simp only [w, c, c_pt, m, v, d, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
        smul_eq_mul, Prod.fst_sub, Prod.snd_sub]
      ring
    have hden : 2 * ((w.1.1 - p.1.1) * d.1 + (w.1.2 - p.1.2) * d.2) =
        s * (d.1 ^ 2 + d.2 ^ 2) := by
      simp only [w, c, c_pt, m, v, d, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
        smul_eq_mul, Prod.fst_sub, Prod.snd_sub]
      ring
    have htL_eq : tL w = t₀ := by
      dsimp only [tL]
      rw [hnum, hden]
      have hsD : s * (d.1 ^ 2 + d.2 ^ 2) ≠ 0 := mul_ne_zero hs_pos.ne' hD_pos.ne'
      field_simp [hsD]
    exact ht₀_notBad (Or.inl ⟨w, hw_F, htL_eq⟩)
  have hsegR : ∀ (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1),
      (⟨(1 - s) • q.1 + s • c.1, by
        have hmem := hK_conv hq_K (hmv_K t₀ ht₀_Icc) (sub_nonneg.mpr hs.2) hs.1 (by ring)
        exact lt_of_lt_of_le ha₁_pos hmem.1.1⟩ : HalfPlane) ∈ S_critᶜ := by
    intro s hs hcrit
    have hs_ne : s ≠ 0 := by
      intro hs0; subst hs0; apply hq
      convert hcrit using 1; apply Subtype.ext; simp
    have hs_pos : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm hs_ne)
    let w : HalfPlane := ⟨(1 - s) • q.1 + s • c.1,
      lt_of_lt_of_le ha₁_pos (hK_conv hq_K (hmv_K t₀ ht₀_Icc) (sub_nonneg.mpr hs.2) hs.1 (by ring)).1.1⟩
    have hw_F : w ∈ F_bad :=
      ⟨hcrit, hK_conv hq_K (hmv_K t₀ ht₀_Icc) (sub_nonneg.mpr hs.2) hs.1 (by ring)⟩
    have hnum : (w.1.1 - q.1.1) * v.1 + (w.1.2 - q.1.2) * v.2 =
        s * t₀ * (d.1 ^ 2 + d.2 ^ 2) := by
      simp only [w, c, c_pt, m, v, d, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
        smul_eq_mul, Prod.fst_sub, Prod.snd_sub]
      ring
    have hden : -2 * ((w.1.1 - q.1.1) * d.1 + (w.1.2 - q.1.2) * d.2) =
        s * (d.1 ^ 2 + d.2 ^ 2) := by
      simp only [w, c, c_pt, m, v, d, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
        smul_eq_mul, Prod.fst_sub, Prod.snd_sub]
      ring
    have htR_eq : tR w = t₀ := by
      dsimp only [tR]
      rw [hnum, hden]
      have hsD : s * (d.1 ^ 2 + d.2 ^ 2) ≠ 0 := mul_ne_zero hs_pos.ne' hD_pos.ne'
      field_simp [hsD]
    exact ht₀_notBad (Or.inr ⟨w, hw_F, htR_eq⟩)
  -- Build explicit paths `p → c` and `q → c` in `S_critᶜ`
  have hpc : JoinedIn S_critᶜ p c := by
    refine ⟨{
      toFun := fun t => ⟨(1 - (t : ℝ)) • p.1 + (t : ℝ) • c.1,
        lt_of_lt_of_le ha₁_pos (hK_conv hp_K (hmv_K t₀ ht₀_Icc) (sub_nonneg.mpr t.2.2) t.2.1 (by ring)).1.1⟩
      continuous_toFun := Continuous.subtype_mk
        (((continuous_const.sub continuous_subtype_val).smul continuous_const).add
          (continuous_subtype_val.smul continuous_const)) _
      source' := by apply Subtype.ext; simp
      target' := by apply Subtype.ext; simp }, fun t => hsegL t t.2⟩
  have hqc : JoinedIn S_critᶜ q c := by
    refine ⟨{
      toFun := fun t => ⟨(1 - (t : ℝ)) • q.1 + (t : ℝ) • c.1,
        lt_of_lt_of_le ha₁_pos (hK_conv hq_K (hmv_K t₀ ht₀_Icc) (sub_nonneg.mpr t.2.2) t.2.1 (by ring)).1.1⟩
      continuous_toFun := Continuous.subtype_mk
        (((continuous_const.sub continuous_subtype_val).smul continuous_const).add
          (continuous_subtype_val.smul continuous_const)) _
      source' := by apply Subtype.ext; simp
      target' := by apply Subtype.ext; simp }, fun t => hsegR t t.2⟩
  exact hpc.trans hqc.symm

/-- **Unconditional Absence of Interior Critical Points**:
the doubled area function `yB` has no critical points anywhere on `c1.B_reg`. -/
theorem no_interior_critical_points {S : SmoothVacuumBlackHoleExterior} {c1 : OrbitManifoldData S}
    (nhc : NormalizedHarmonicConjugate S c1) :
    ∀ b : c1.B_reg, ¬ isCritB S c1 b := by
  let CritB : Set c1.B_reg := {b : c1.B_reg | isCritB S c1 b}
  let S_crit : Set HalfPlane := weylMapB nhc '' CritB
  have hProp := weylMapB_isProperMap nhc
  have hScrit_closed : IsClosed S_crit := hProp.isClosedMap CritB (isClosed_critB S c1)
  have hScrit_fin : ∀ K : Set HalfPlane, IsCompact K → (S_crit ∩ K).Finite := by
    intro K hK
    let K' : Set c1.B_reg := (weylMapB nhc) ⁻¹' K ∩ CritB
    have hK'_comp : IsCompact K' :=
      (hProp.isCompact_preimage hK).inter_right (isClosed_critB S c1)
    have hisol : ∀ b : K', ∃ V : Set c1.B_reg, IsOpen V ∧ b.1 ∈ V ∧ ∀ b' ∈ V, isCritB S c1 b' → b' = b.1 :=
      fun b => (critB_isolated_and_mult_two nhc b.2.2).1
    obtain ⟨s, hs⟩ := hK'_comp.elim_finite_subcover (fun b : K' => (hisol b).choose)
      (fun b => (hisol b).choose_spec.1)
      (fun b hb => Set.mem_iUnion.mpr ⟨⟨b, hb⟩, (hisol ⟨b, hb⟩).choose_spec.2.1⟩)
    have hK'_fin : K'.Finite := by
      refine (s.finite_toSet.image Subtype.val).subset fun b hb => ?_
      obtain ⟨a, ha, hba⟩ := Set.mem_iUnion₂.mp (hs hb)
      exact ⟨a, ha, ((hisol a).choose_spec.2.2 b hba hb.2).symm⟩
    refine (hK'_fin.image (weylMapB nhc)).subset ?_
    rintro w ⟨⟨b, hb, rfl⟩, hwK⟩
    exact ⟨b, ⟨hwK, hb⟩, rfl⟩
  -- Pick the far regular singleton-fiber point `b_star`
  obtain ⟨b_star, huniq, lc_star, hlc_star, hgrad_star⟩ := exists_unique_far_regular_preimage nhc
  have hb_star_notCrit : ¬ isCritB S c1 b_star :=
    (not_isCritB_iff_gradNormSq_pos S c1 lc_star hlc_star).mpr hgrad_star
  have hw_star_reg : weylMapB nhc b_star ∈ S_critᶜ := by
    rintro ⟨b, hb, hEq⟩
    exact hb_star_notCrit ((huniq b hEq) ▸ hb)
  -- Punctured half-plane `Y_reg = S_critᶜ` is path-connected, hence connected
  let Y_reg : Set HalfPlane := S_critᶜ
  let X_reg : Set c1.B_reg := (weylMapB nhc) ⁻¹' Y_reg
  have hY_pc : IsPathConnected Y_reg :=
    isPathConnected_halfPlane_compl_of_locally_finite ⟨weylMapB nhc b_star, hw_star_reg⟩ hScrit_fin
  have : ConnectedSpace Y_reg := isConnected_iff_connectedSpace.mp hY_pc.isConnected
  let f_reg : X_reg → Y_reg := fun x => ⟨weylMapB nhc x.1, x.2⟩
  -- Properness of `f_reg`
  have hf_cont : Continuous f_reg :=
    ((weylMapB_continuous nhc).comp continuous_subtype_val).subtype_mk _
  have : LocallyCompactSpace HalfPlane := (isOpen_lt continuous_const continuous_fst).locallyCompactSpace
  have : LocallyCompactSpace Y_reg := hScrit_closed.isOpen_compl.locallyCompactSpace
  have hf_prop : IsProperMap f_reg := by
    rw [isProperMap_iff_isCompact_preimage]
    refine ⟨hf_cont, fun K hK => ?_⟩
    have hK_img : IsCompact (Subtype.val '' K) := hK.image continuous_subtype_val
    have hpre_comp : IsCompact ((weylMapB nhc) ⁻¹' (Subtype.val '' K)) :=
      hProp.isCompact_preimage hK_img
    have hval_img : Subtype.val '' (f_reg ⁻¹' K) = (weylMapB nhc) ⁻¹' (Subtype.val '' K) := by
      ext b; constructor
      · rintro ⟨x, hx, rfl⟩; exact ⟨f_reg x, hx, rfl⟩
      · rintro ⟨y, hyK, hEq⟩
        have hbX : b ∈ X_reg := by
          change weylMapB nhc b ∈ Y_reg
          rw [← hEq]; exact y.2
        refine ⟨⟨b, hbX⟩, ?_, rfl⟩
        show (⟨weylMapB nhc b, hbX⟩ : Y_reg) ∈ K
        convert hyK using 1; exact Subtype.ext hEq.symm
    rw [Topology.IsInducing.subtypeVal.isCompact_iff, hval_img]
    exact hpre_comp
  -- `IsLocalHomeomorph f_reg`
  have hf_loc : IsLocalHomeomorph f_reg := by
    classical
    refine IsLocalHomeomorph.mk f_reg fun x => ?_
    have hx_notCrit : ¬ isCritB S c1 x.1 := fun h => x.2 ⟨x.1, h, rfl⟩
    obtain ⟨e, hxe, he_eq⟩ := weylMapB_openPartialHomeomorph_at nhc hx_notCrit
    let e_r := e.restr (e.source ∩ (weylMapB nhc) ⁻¹' Y_reg)
    have hsrc_open : IsOpen (e.source ∩ (weylMapB nhc) ⁻¹' Y_reg) :=
      e.open_source.inter (hScrit_closed.isOpen_compl.preimage (weylMapB_continuous nhc))
    have htgt_sub : e_r.target ⊆ Y_reg := fun w hw => by
      have h1 := e_r.map_target hw
      simp only [e_r, OpenPartialHomeomorph.restr_source, hsrc_open.interior_eq] at h1
      have h2 := e_r.right_inv hw
      have h3 : weylMapB nhc (e_r.symm w) = w := (he_eq h1.1).trans h2
      rw [← h3]; exact h1.2.2
    have hsrc_sub : e_r.source ⊆ X_reg := fun b hb => by
      simp only [e_r, OpenPartialHomeomorph.restr_source, hsrc_open.interior_eq] at hb
      exact hb.2.2
    let e_sub : OpenPartialHomeomorph X_reg Y_reg :=
      { toFun := f_reg
        invFun := fun y => ⟨if hy : y.1 ∈ e_r.target then e_r.symm y.1 else x.1, by
          split_ifs with hy
          · exact hsrc_sub (e_r.map_target hy)
          · exact x.2⟩
        source := Subtype.val ⁻¹' e_r.source
        target := Subtype.val ⁻¹' e_r.target
        map_source' := fun u hu => by
          have hu' : u.1 ∈ e_r.source := hu
          show weylMapB nhc u.1 ∈ e_r.target
          have h1 : weylMapB nhc u.1 = e_r u.1 := he_eq hu'.1
          rw [h1]; exact e_r.map_source hu'
        map_target' := fun y hy => by
          have hy' : y.1 ∈ e_r.target := hy
          show (if h : y.1 ∈ e_r.target then e_r.symm y.1 else x.1) ∈ e_r.source
          simp only [hy', ↓reduceDIte]
          exact e_r.map_target hy'
        left_inv' := fun u hu => by
          have hu' : u.1 ∈ e_r.source := hu
          apply Subtype.ext
          have h1 : weylMapB nhc u.1 = e_r u.1 := he_eq hu'.1
          have ht : weylMapB nhc u.1 ∈ e_r.target := h1 ▸ e_r.map_source hu'
          show (if h : weylMapB nhc u.1 ∈ e_r.target then e_r.symm (weylMapB nhc u.1) else x.1) = u.1
          simp only [ht, ↓reduceDIte]
          rw [h1, e_r.left_inv hu']
        right_inv' := fun y hy => by
          have hy' : y.1 ∈ e_r.target := hy
          apply Subtype.ext
          show weylMapB nhc (if h : y.1 ∈ e_r.target then e_r.symm y.1 else x.1) = y.1
          simp only [hy', ↓reduceDIte]
          exact (he_eq (e_r.map_target hy').1).trans (e_r.right_inv hy')
        open_source := e_r.open_source.preimage continuous_subtype_val
        open_target := e_r.open_target.preimage continuous_subtype_val
        continuousOn_toFun := hf_cont.continuousOn
        continuousOn_invFun := by
          rw [continuousOn_iff_continuous_domRestrict]
          refine Continuous.subtype_mk ?_ _
          have hcongr : Set.EqOn
              (fun y : Y_reg => if h : y.1 ∈ e_r.target then e_r.symm y.1 else x.1)
              (fun y : Y_reg => e_r.symm y.1) (Subtype.val ⁻¹' e_r.target) := fun y hy => by
            have hy' : y.1 ∈ e_r.target := hy
            simp only [hy', ↓reduceDIte]
          exact continuousOn_iff_continuous_domRestrict.mp
            ((e_r.continuousOn_invFun.comp continuous_subtype_val.continuousOn
              (fun _ hy => hy)).congr hcongr) }
    refine ⟨e_sub, ?_, fun _ _ => rfl⟩
    show x.1 ∈ e_r.source
    simp only [e_r, OpenPartialHomeomorph.restr_source, hsrc_open.interior_eq]
    exact ⟨hxe, hxe, x.2⟩
  -- Covering map `f_reg : X_reg → Y_reg` has locally constant singleton-fiber set
  have hcov : IsCoveringMap f_reg :=
    Bridges.isCoveringMap_of_isProperMap_isLocalHomeomorph hf_prop hf_loc
  let U₁ : Set Y_reg := {y : Y_reg | ∃! x : X_reg, f_reg x = y}
  have hU₁_clopen : IsClopen U₁ := by
    have hloc_const : ∀ y : Y_reg, ∃ V : Set Y_reg, IsOpen V ∧ y ∈ V ∧
        ∀ y' ∈ V, y' ∈ U₁ ↔ y ∈ U₁ := by
      intro y
      obtain ⟨_, V, hyV, hV_open, _, H, hH⟩ := hcov y
      refine ⟨V, hV_open, hyV, fun y' hy'V => ?_⟩
      -- Both `f_reg ⁻¹' {y'}` and `f_reg ⁻¹' {y}` are in bijection via `H`
      have hfib : ∀ z : Y_reg, z ∈ V →
          ((∃! x : X_reg, f_reg x = z) ↔ Nonempty (Unique (f_reg ⁻¹' {y}))) := fun z hzV => by
        constructor
        · rintro ⟨x₀, hx₀, hux⟩
          have hx₀_pre : x₀ ∈ f_reg ⁻¹' V := by change f_reg x₀ ∈ V; rwa [hx₀]
          let a₀ : f_reg ⁻¹' {y} := (H ⟨x₀, hx₀_pre⟩).2
          refine ⟨⟨⟨a₀⟩, fun a => ?_⟩⟩
          let x₁ := (H.symm (⟨z, hzV⟩, a)).1
          have hx₁_eq : f_reg x₁ = z := by
            have h1 := hH (H.symm (⟨z, hzV⟩, a))
            simpa [x₁] using h1.symm
          have hx_eq : x₁ = x₀ := hux x₁ hx₁_eq
          have hH_eq : H ⟨x₁, (H.symm (⟨z, hzV⟩, a)).2⟩ = H ⟨x₀, hx₀_pre⟩ := by
            congr 1; exact Subtype.ext hx_eq
          have h2 := congrArg Prod.snd hH_eq
          simpa [x₁, a₀] using h2
        · rintro ⟨hU⟩
          let x₀ : X_reg := (H.symm (⟨z, hzV⟩, hU.default)).1
          have hx₀_eq : f_reg x₀ = z := by
            have h1 := hH (H.symm (⟨z, hzV⟩, hU.default))
            simpa [x₀] using h1.symm
          refine ⟨x₀, hx₀_eq, fun x₁ hx₁ => ?_⟩
          have hx₁_pre : x₁ ∈ f_reg ⁻¹' V := by change f_reg x₁ ∈ V; rwa [hx₁]
          have hpair : H ⟨x₁, hx₁_pre⟩ = (⟨z, hzV⟩, hU.default) := by
            apply Prod.ext
            · apply Subtype.ext; exact (hH ⟨x₁, hx₁_pre⟩).trans hx₁
            · exact hU.uniq _
          have hinv := congrArg (fun p => (H.symm p).1) hpair
          simpa [x₀] using hinv
      exact (hfib y' hy'V).trans (hfib y hyV).symm
    refine ⟨?_, ?_⟩
    · rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
      intro y hy
      obtain ⟨V, hV_open, hyV, hiff⟩ := hloc_const y
      exact ⟨V, fun y' hy' h => hy ((hiff y' hy').mp h), hV_open, hyV⟩
    · rw [isOpen_iff_forall_mem_open]
      intro y hy
      obtain ⟨V, hV_open, hyV, hiff⟩ := hloc_const y
      exact ⟨V, fun y' hy' => (hiff y' hy').mpr hy, hV_open, hyV⟩
  have hU₁_ne : U₁.Nonempty := by
    refine ⟨⟨weylMapB nhc b_star, hw_star_reg⟩, ⟨b_star, hw_star_reg⟩, rfl, fun x hx => ?_⟩
    exact Subtype.ext (huniq x.1 (congrArg Subtype.val hx))
  have hU₁_univ : U₁ = Set.univ := by
    rcases isClopen_iff.mp hU₁_clopen with h | h
    · exfalso; obtain ⟨y, hy⟩ := hU₁_ne; rw [h] at hy; exact hy
    · exact h
  have hf_inj : Function.Injective f_reg := by
    intro x₁ x₂ hEq
    have hu : f_reg x₂ ∈ U₁ := by rw [hU₁_univ]; trivial
    obtain ⟨x₀, _, hux⟩ := hu
    exact (hux x₁ hEq).trans (hux x₂ rfl).symm
  -- Now rule out any critical point `b₀ ∈ CritB`
  intro b₀ hb₀
  obtain ⟨δ, hδ_pos, hmult⟩ := (critB_isolated_and_mult_two nhc hb₀).2
  let r : ℝ := min (δ / 2) ((weylMapB nhc b₀).1.1 / 2)
  have hr_pos : 0 < r := lt_min (half_pos hδ_pos) (half_pos (weylMapB nhc b₀).2)
  let K_seg : Set HalfPlane :=
    {w : HalfPlane | w.1 ∈ Icc ((weylMapB nhc b₀).1.1) ((weylMapB nhc b₀).1.1 + r) ×ˢ
      Icc ((weylMapB nhc b₀).1.2) ((weylMapB nhc b₀).1.2)}
  have hK_comp : IsCompact K_seg := isCompact_halfPlane_box (weylMapB nhc b₀).2
  have hF_fin : (S_crit ∩ K_seg).Finite := hScrit_fin K_seg hK_comp
  let bad_t : Set ℝ := (fun w : HalfPlane => w.1.1 - (weylMapB nhc b₀).1.1) '' (S_crit ∩ K_seg)
  have hgood : (Ioo (0 : ℝ) r \ bad_t).Nonempty :=
    ((Set.Ioo_infinite hr_pos).sdiff (hF_fin.image _)).nonempty
  obtain ⟨t, ht_Ioo, ht_notBad⟩ := hgood
  let w : HalfPlane := ⟨((weylMapB nhc b₀).1.1 + t, (weylMapB nhc b₀).1.2),
    add_pos (weylMapB nhc b₀).2 ht_Ioo.1⟩
  have hw_reg : w ∈ Y_reg := fun hSc => by
    have hw_K : w ∈ K_seg := ⟨⟨by linarith only [ht_Ioo.1], by linarith only [ht_Ioo.2]⟩, ⟨le_rfl, le_rfl⟩⟩
    exact ht_notBad ⟨w, ⟨hSc, hw_K⟩, by simp [w]⟩
  have hw_dist : dist w.1 (weylMapB nhc b₀).1 < δ := by
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    simp only [w, add_sub_cancel_left, sub_self, abs_zero, abs_of_pos ht_Ioo.1,
      max_eq_left ht_Ioo.1.le]
    linarith only [ht_Ioo.2, min_le_left (δ / 2) ((weylMapB nhc b₀).1.1 / 2), hδ_pos]
  have hw_ne : w ≠ weylMapB nhc b₀ := fun h => by
    have h1 := congrArg (fun p : HalfPlane => p.1.1) h
    simp only [w] at h1
    linarith only [ht_Ioo.1, h1]
  obtain ⟨b₁, b₂, hbne, hfb₁, hfb₂⟩ := hmult w hw_dist hw_ne
  have hb₁X : b₁ ∈ X_reg := by change weylMapB nhc b₁ ∈ Y_reg; rwa [hfb₁]
  have hb₂X : b₂ ∈ X_reg := by change weylMapB nhc b₂ ∈ Y_reg; rwa [hfb₂]
  have hfeq : f_reg ⟨b₁, hb₁X⟩ = f_reg ⟨b₂, hb₂X⟩ := Subtype.ext (hfb₁.trans hfb₂.symm)
  exact hbne (congrArg Subtype.val (hf_inj hfeq))

/-! ## 3. Global Hadamard Diffeomorphism, Chart-Independent Conformal Factor, and Affine/Basis Covariance -/

/-- Global Weyl diffeomorphism and conformal factor package for a `NormalizedHarmonicConjugate`,
prior to boundary translation/reflection normalization. -/
structure RawGlobalWeylDiffeo (S : SmoothVacuumBlackHoleExterior) (c1 : OrbitManifoldData S) where
  nhc : NormalizedHarmonicConjugate S c1
  homeo : c1.B_reg ≃ₜ HalfPlane
  homeo_apply : ∀ b : c1.B_reg, homeo b = weylMapB nhc b
  weylInv : Plane → c1.B_reg
  weylInv_left : ∀ b : c1.B_reg, weylInv (weylMapB nhc b).1 = b
  weylInv_right : ∀ q : Plane, 0 < q.1 → (weylMapB nhc (weylInv q)).1 = q
  weylInv_smooth : ContMDiffOn 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) ∞ weylInv {q : Plane | 0 < q.1}
  A : Plane → ℝ
  A_smooth : ContDiffOn ℝ ∞ A {q : Plane | 0 < q.1}
  A_pos : ∀ q : Plane, 0 < q.1 → 0 < A q
  A_pullback : ∀ (lc : LocalCircularChart S c1.B_reg c1.proj) (z : Plane), z ∈ lc.chart.target →
    let y : Plane → ℝ := fun u => yB S c1 (lc.chart.symm u)
    let x : Plane → ℝ := fun u => nhc.xB (lc.chart.symm u)
    (WeylMap.weylJacobian y x z)ᵀ * (A (y z, x z) • (1 : WeylMap.BaseMat)) *
      WeylMap.weylJacobian y x z = lc.q z

/-- Unconditional existence of `RawGlobalWeylDiffeo S c1`. -/
theorem exists_rawGlobalWeylDiffeo (S : SmoothVacuumBlackHoleExterior) (c1 : OrbitManifoldData S) :
    Nonempty (RawGlobalWeylDiffeo S c1) := by
  obtain ⟨nhc⟩ := exists_normalizedHarmonicConjugate S c1
  obtain ⟨b_star, _, _, _, _⟩ := exists_unique_far_regular_preimage nhc
  have : Nonempty c1.B_reg := ⟨b_star⟩
  have hnoCrit := no_interior_critical_points nhc
  have hloc : IsLocalHomeomorph (weylMapB nhc) :=
    IsLocalHomeomorph.mk (weylMapB nhc) fun b => weylMapB_openPartialHomeomorph_at nhc (hnoCrit b)
  let e : c1.B_reg ≃ₜ HalfPlane := Bridges.hadamardHomeomorph (weylMapB_isProperMap nhc) hloc
  have he_apply : ∀ b : c1.B_reg, e b = weylMapB nhc b := fun _ => rfl
  let weylInv : Plane → c1.B_reg := fun q =>
    if hq : 0 < q.1 then e.symm ⟨q, hq⟩ else b_star
  have hleft : ∀ b : c1.B_reg, weylInv (weylMapB nhc b).1 = b := fun b => by
    have hpos : 0 < (weylMapB nhc b).1.1 := (weylMapB nhc b).2
    simp only [weylInv, hpos, ↓reduceDIte]
    have h1 : (⟨(weylMapB nhc b).1, hpos⟩ : HalfPlane) = e b := rfl
    rw [h1, e.symm_apply_apply]
  have hright : ∀ q : Plane, 0 < q.1 → (weylMapB nhc (weylInv q)).1 = q := fun q hq => by
    simp only [weylInv, hq, ↓reduceDIte]
    exact congrArg Subtype.val (e.apply_symm_apply ⟨q, hq⟩)
  have hinv_smooth : ContMDiffOn 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) ∞ weylInv {q : Plane | 0 < q.1} := by
    intro q hq
    obtain ⟨lc, φ, hlc, hzφ, hsrc, htgt, hφ_eq, hφ_symm_cd⟩ :=
      weylMapB_local_smooth_inverse nhc (hnoCrit (weylInv q))
    have hq_tgt : q ∈ φ.target := by
      have h1 := φ.map_source hzφ
      rwa [hφ_eq _ hzφ, lc.chart.left_inv hlc, hright q hq] at h1
    have hagree : weylInv =ᶠ[𝓝 q] (fun p => lc.chart.symm (φ.symm p)) := by
      filter_upwards [φ.open_target.mem_nhds hq_tgt] with p hp
      have hsym_src : φ.symm p ∈ φ.source := φ.map_target hp
      have hF : (weylMapB nhc (lc.chart.symm (φ.symm p))).1 = p := by
        rw [← hφ_eq _ hsym_src, φ.right_inv hp]
      conv_lhs => rw [← hF]
      exact hleft (lc.chart.symm (φ.symm p))
    have hsm : ContMDiffAt 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) ∞ (fun p => lc.chart.symm (φ.symm p)) q :=
      (contMDiffAt_symm_of_mem_maximalAtlas lc.chart_mem (hsrc (φ.map_target hq_tgt))).comp q
        (contMDiffAt_iff_contDiffAt.mpr (hφ_symm_cd.contDiffAt (φ.open_target.mem_nhds hq_tgt)))
    exact (hsm.congr_of_eventuallyEq hagree).contMDiffWithinAt
  -- Chart-independent `gradNormSqB` and conformal factor `A`
  let gradNormSqB : c1.B_reg → ℝ := fun b =>
    let lc := (c1.atlas b).choose
    WeylMap.gradNormSq lc.q (fun u => yB S c1 (lc.chart.symm u)) (lc.chart b)
  have hgrad_indep : ∀ (lc₁ lc₂ : LocalCircularChart S c1.B_reg c1.proj) (b : c1.B_reg),
      b ∈ lc₁.chart.source → b ∈ lc₂.chart.source →
      WeylMap.gradNormSq lc₁.q (fun u => yB S c1 (lc₁.chart.symm u)) (lc₁.chart b) =
      WeylMap.gradNormSq lc₂.q (fun u => yB S c1 (lc₂.chart.symm u)) (lc₂.chart b) := by
    intro lc₁ lc₂ b hb₁ hb₂
    let z₁ := lc₁.chart b
    let z₂ := lc₂.chart b
    have hz₁ : z₁ ∈ lc₁.chart.target := lc₁.chart.map_source hb₁
    have hz₂ : z₂ ∈ lc₂.chart.target := lc₂.chart.map_source hb₂
    let φ : Plane → Plane := fun u => lc₂.chart (lc₁.chart.symm u)
    have hφ_z₁ : φ z₁ = z₂ := by simp [φ, z₁, z₂, lc₁.chart.left_inv hb₁]
    have hφ_diff : DifferentiableAt ℝ φ z₁ := by
      have h1 : ContMDiffAt 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) ∞ φ z₁ :=
        (contMDiffAt_of_mem_maximalAtlas lc₂.chart_mem (by simpa [z₁, lc₁.chart.left_inv hb₁] using hb₂)).comp
          z₁ (contMDiffAt_symm_of_mem_maximalAtlas lc₁.chart_mem hz₁)
      exact (contMDiffAt_iff_contDiffAt.mp h1).differentiableAt (by simp)
    obtain ⟨hmet, hdetφ⟩ := localCircularChart_overlap_metric S c1 lc₂ lc₁ hz₁
      (by simpa [z₁, lc₁.chart.left_inv hb₁] using hb₂)
    change (planeJac φ z₁)ᵀ * lc₂.q (φ z₁) * planeJac φ z₁ = lc₁.q z₁ at hmet
    rw [hφ_z₁] at hmet
    have hF₂_diff : DifferentiableAt ℝ (fun u => (yB S c1 (lc₂.chart.symm u), nhc.xB (lc₂.chart.symm u))) z₂ :=
      (((yB_comp_chart_symm_smooth S c1 lc₂).prodMk (xB_comp_chart_symm_smooth nhc lc₂)).contDiffAt
        (lc₂.chart.open_target.mem_nhds hz₂)).differentiableAt (by simp)
    have hF₁_diff : DifferentiableAt ℝ (fun u => (yB S c1 (lc₁.chart.symm u), nhc.xB (lc₁.chart.symm u))) z₁ :=
      (((yB_comp_chart_symm_smooth S c1 lc₁).prodMk (xB_comp_chart_symm_smooth nhc lc₁)).contDiffAt
        (lc₁.chart.open_target.mem_nhds hz₁)).differentiableAt (by simp)
    have hF_ev : (fun u => (yB S c1 (lc₁.chart.symm u), nhc.xB (lc₁.chart.symm u))) =ᶠ[𝓝 z₁]
        (fun u => (yB S c1 (lc₂.chart.symm (φ u)), nhc.xB (lc₂.chart.symm (φ u)))) := by
      have hopen : IsOpen (lc₁.chart.target ∩ lc₁.chart.symm ⁻¹' lc₂.chart.source) :=
        lc₁.chart.continuousOn_symm.isOpen_inter_preimage lc₁.chart.open_target lc₂.chart.open_source
      filter_upwards [hopen.mem_nhds ⟨hz₁, by simpa [z₁, lc₁.chart.left_inv hb₁] using hb₂⟩] with u hu
      simp only [φ, lc₂.chart.left_inv hu.2]
    let J₁ := WeylMap.weylJacobian (fun u => yB S c1 (lc₁.chart.symm u))
      (fun u => nhc.xB (lc₁.chart.symm u)) z₁
    let J₂ := WeylMap.weylJacobian (fun u => yB S c1 (lc₂.chart.symm u))
      (fun u => nhc.xB (lc₂.chart.symm u)) z₂
    let Jφ := planeJac φ z₁
    have hJ_chain : J₁ = J₂ * Jφ := by
      have hF₂_at : HasFDerivAt
          (fun u => (yB S c1 (lc₂.chart.symm u), nhc.xB (lc₂.chart.symm u)))
          (fderiv ℝ (fun u => (yB S c1 (lc₂.chart.symm u), nhc.xB (lc₂.chart.symm u))) z₂)
          (φ z₁) := by
        rw [hφ_z₁]; exact hF₂_diff.hasFDerivAt
      have hcomp' : fderiv ℝ (fun u => (yB S c1 (lc₁.chart.symm u), nhc.xB (lc₁.chart.symm u))) z₁ =
          (fderiv ℝ (fun u => (yB S c1 (lc₂.chart.symm u), nhc.xB (lc₂.chart.symm u))) z₂).comp
            (fderiv ℝ φ z₁) :=
        ((hF₂_at.comp z₁ hφ_diff.hasFDerivAt).congr_of_eventuallyEq hF_ev).fderiv
      ext i j
      have hv := DFunLike.congr_fun hcomp' (planeBasis j)
      rw [ContinuousLinearMap.comp_apply, fderiv_plane_eq_planeJac hφ_diff j] at hv
      have hL := hasFDerivAt_plane_of_weylJacobian_local hF₁_diff (planeBasis j)
      have hR := hasFDerivAt_plane_of_weylJacobian_local hF₂_diff (Jφ 0 j, Jφ 1 j)
      rw [hL, hR] at hv
      fin_cases i <;> fin_cases j
      · simpa [J₁, J₂, Jφ, planeBasis, Matrix.mul_apply, Fin.sum_univ_two] using congrArg Prod.fst hv
      · simpa [J₁, J₂, Jφ, planeBasis, Matrix.mul_apply, Fin.sum_univ_two] using congrArg Prod.fst hv
      · simpa [J₁, J₂, Jφ, planeBasis, Matrix.mul_apply, Fin.sum_univ_two] using congrArg Prod.snd hv
      · simpa [J₁, J₂, Jφ, planeBasis, Matrix.mul_apply, Fin.sum_univ_two] using congrArg Prod.snd hv
    have hg₁_pos := (not_isCritB_iff_gradNormSq_pos S c1 lc₁ hb₁).mp (hnoCrit b)
    have hg₂_pos := (not_isCritB_iff_gradNormSq_pos S c1 lc₂ hb₂).mp (hnoCrit b)
    have hconf₁ := signed_conjugate_conformality (nhc.chartSign_pm lc₁) (lc₁.q_pos z₁ hz₁)
      (nhc.xB_hodge lc₁ z₁ hz₁)
      (((xB_comp_chart_symm_smooth nhc lc₁).contDiffAt (lc₁.chart.open_target.mem_nhds hz₁)).differentiableAt (by simp))
    have hconf₂ := signed_conjugate_conformality (nhc.chartSign_pm lc₂) (lc₂.q_pos z₂ hz₂)
      (nhc.xB_hodge lc₂ z₂ hz₂)
      (((xB_comp_chart_symm_smooth nhc lc₂).contDiffAt (lc₂.chart.open_target.mem_nhds hz₂)).differentiableAt (by simp))
    have hpb₁ : J₁ᵀ * ((WeylMap.gradNormSq lc₁.q (fun u => yB S c1 (lc₁.chart.symm u)) z₁)⁻¹ •
        (1 : WeylMap.BaseMat)) * J₁ = lc₁.q z₁ := hconf₁.2 hg₁_pos.ne'
    have hpb₂ : J₂ᵀ * ((WeylMap.gradNormSq lc₂.q (fun u => yB S c1 (lc₂.chart.symm u)) z₂)⁻¹ •
        (1 : WeylMap.BaseMat)) * J₂ = lc₂.q z₂ := hconf₂.2 hg₂_pos.ne'
    have hdetJ₁ : J₁.det ≠ 0 := by
      rw [hconf₁.1]
      have hσ_ne : nhc.chartSign lc₁ ≠ 0 := by
        rcases nhc.chartSign_pm lc₁ with h | h <;> rw [h] <;> norm_num
      exact mul_ne_zero (mul_ne_zero hσ_ne (Real.sqrt_pos.mpr (lc₁.q_pos z₁ hz₁).det_pos).ne')
        hg₁_pos.ne'
    have hmat_eq : J₁ᵀ * ((WeylMap.gradNormSq lc₁.q (fun u => yB S c1 (lc₁.chart.symm u)) z₁)⁻¹ •
        (1 : WeylMap.BaseMat)) * J₁ =
        J₁ᵀ * ((WeylMap.gradNormSq lc₂.q (fun u => yB S c1 (lc₂.chart.symm u)) z₂)⁻¹ •
        (1 : WeylMap.BaseMat)) * J₁ := by
      rw [hpb₁, ← hmet, ← hpb₂, hJ_chain, Matrix.transpose_mul]
      simp only [Matrix.mul_assoc]
      rfl
    have hJ₁u : IsUnit J₁.det := isUnit_iff_ne_zero.mpr hdetJ₁
    have hJ₁tu : IsUnit J₁ᵀ.det := isUnit_iff_ne_zero.mpr (by rwa [Matrix.det_transpose])
    have hscal : ((WeylMap.gradNormSq lc₁.q (fun u => yB S c1 (lc₁.chart.symm u)) z₁)⁻¹ •
        (1 : WeylMap.BaseMat)) =
        ((WeylMap.gradNormSq lc₂.q (fun u => yB S c1 (lc₂.chart.symm u)) z₂)⁻¹ •
        (1 : WeylMap.BaseMat)) := by
      have h := congrArg (fun M => (J₁ᵀ)⁻¹ * M * J₁⁻¹) hmat_eq
      simp only [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hJ₁u, Matrix.mul_one] at h
      simp only [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hJ₁tu, Matrix.one_mul] at h
      exact h
    have h00 := congrFun (congrFun hscal 0) 0
    simp only [Matrix.smul_apply, Matrix.one_apply, ↓reduceIte, smul_eq_mul, mul_one] at h00
    exact inv_injective h00
  have hgrad_eq : ∀ (lc : LocalCircularChart S c1.B_reg c1.proj) (b : c1.B_reg),
      b ∈ lc.chart.source →
      gradNormSqB b = WeylMap.gradNormSq lc.q (fun u => yB S c1 (lc.chart.symm u)) (lc.chart b) :=
    fun lc b hb => hgrad_indep (c1.atlas b).choose lc b (c1.atlas b).choose_spec hb
  have hgradB_pos : ∀ b : c1.B_reg, 0 < gradNormSqB b := fun b =>
    (not_isCritB_iff_gradNormSq_pos S c1 (c1.atlas b).choose (c1.atlas b).choose_spec).mp (hnoCrit b)
  let A : Plane → ℝ := fun q => (gradNormSqB (weylInv q))⁻¹
  have hA_pos : ∀ q : Plane, 0 < q.1 → 0 < A q := fun q _ => inv_pos.mpr (hgradB_pos (weylInv q))
  have hA_smooth : ContDiffOn ℝ ∞ A {q : Plane | 0 < q.1} := by
    intro q hq
    have hH_open : IsOpen {p : Plane | 0 < p.1} := isOpen_lt continuous_const continuous_fst
    obtain ⟨lc, hlc⟩ := c1.atlas (weylInv q)
    let ψ : Plane → Plane := fun p => lc.chart (weylInv p)
    have hψ_at : ContDiffAt ℝ ∞ ψ q := by
      have h1 : ContMDiffAt 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) ∞ ψ q :=
        (contMDiffAt_of_mem_maximalAtlas lc.chart_mem hlc).comp q
          (hinv_smooth.contMDiffAt (hH_open.mem_nhds hq))
      exact contMDiffAt_iff_contDiffAt.mp h1
    have hgrad_lc_sm : ContDiffAt ℝ ∞
        (WeylMap.gradNormSq lc.q (fun u => yB S c1 (lc.chart.symm u))) (ψ q) := by
      have hz : ψ q ∈ lc.chart.target := lc.chart.map_source hlc
      have hq_at : ∀ a b, ContDiffAt ℝ ∞ (fun w => lc.q w a b) (ψ q) := fun a b =>
        (lc.q_smooth a b).contDiffAt (lc.chart.open_target.mem_nhds hz)
      have hqdet_at : ContDiffAt ℝ ∞ (fun w => (lc.q w).det) (ψ q) :=
        TruthMines.Core.Analysis.MatrixSmoothness.contDiffAt_det hq_at
      have hdet_ne : (lc.q (ψ q)).det ≠ 0 := (lc.q_pos (ψ q) hz).det_ne_zero
      have hqinv_at : ∀ a b, ContDiffAt ℝ ∞ (fun w => (lc.q w)⁻¹ a b) (ψ q) := by
        intro a b
        fin_cases a <;> fin_cases b
        · exact ((hq_at 1 1).div hqdet_at hdet_ne).congr_of_eventuallyEq
            (by filter_upwards [lc.chart.open_target.mem_nhds hz] with w hw; exact (lc.q_pos w hw).inv_entry_00)
        · exact ((hq_at 0 1).neg.div hqdet_at hdet_ne).congr_of_eventuallyEq
            (by filter_upwards [lc.chart.open_target.mem_nhds hz] with w hw; exact (lc.q_pos w hw).inv_entry_01)
        · exact ((hq_at 0 1).neg.div hqdet_at hdet_ne).congr_of_eventuallyEq
            (by filter_upwards [lc.chart.open_target.mem_nhds hz] with w hw; exact (lc.q_pos w hw).inv_entry_10)
        · exact ((hq_at 0 0).div hqdet_at hdet_ne).congr_of_eventuallyEq
            (by filter_upwards [lc.chart.open_target.mem_nhds hz] with w hw; exact (lc.q_pos w hw).inv_entry_11)
      have hy_at : ContDiffAt ℝ ∞ (fun u => yB S c1 (lc.chart.symm u)) (ψ q) :=
        (yB_comp_chart_symm_smooth S c1 lc).contDiffAt (lc.chart.open_target.mem_nhds hz)
      have hdy_at : ∀ a : Fin 2,
          ContDiffAt ℝ ∞ (WeylMap.partialP a (fun u => yB S c1 (lc.chart.symm u))) (ψ q) := fun a =>
        (hy_at.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
      exact ContDiffAt.sum fun α _ => ContDiffAt.sum fun β _ =>
        ((hqinv_at α β).mul (hdy_at α)).mul (hdy_at β)
    have hcomp : ContDiffAt ℝ ∞
        (fun p => (WeylMap.gradNormSq lc.q (fun u => yB S c1 (lc.chart.symm u)) (ψ p))⁻¹) q :=
      (hgrad_lc_sm.comp q hψ_at).inv
        ((not_isCritB_iff_gradNormSq_pos S c1 lc hlc).mp (hnoCrit (weylInv q))).ne'
    have hopen : IsOpen ({p : Plane | 0 < p.1} ∩ weylInv ⁻¹' lc.chart.source) :=
      hinv_smooth.continuousOn.isOpen_inter_preimage hH_open lc.chart.open_source
    have hev : A =ᶠ[𝓝 q]
        (fun p => (WeylMap.gradNormSq lc.q (fun u => yB S c1 (lc.chart.symm u)) (ψ p))⁻¹) := by
      filter_upwards [hopen.mem_nhds ⟨hq, hlc⟩] with p hp
      simp only [A, ψ, hgrad_eq lc (weylInv p) hp.2]
    exact (hcomp.congr_of_eventuallyEq hev).contDiffWithinAt
  have hA_pb : ∀ (lc : LocalCircularChart S c1.B_reg c1.proj) (z : Plane), z ∈ lc.chart.target →
      let y : Plane → ℝ := fun u => yB S c1 (lc.chart.symm u)
      let x : Plane → ℝ := fun u => nhc.xB (lc.chart.symm u)
      (WeylMap.weylJacobian y x z)ᵀ * (A (y z, x z) • (1 : WeylMap.BaseMat)) *
        WeylMap.weylJacobian y x z = lc.q z := by
    intro lc z hz y x
    let b := lc.chart.symm z
    have hb : b ∈ lc.chart.source := lc.chart.map_target hz
    have hcb : lc.chart b = z := lc.chart.right_inv hz
    have hAz : A (y z, x z) = (WeylMap.gradNormSq lc.q y z)⁻¹ := by
      change (gradNormSqB (weylInv (weylMapB nhc b).1))⁻¹ = _
      rw [hleft b, hgrad_eq lc b hb, hcb]
    have hx_diff : DifferentiableAt ℝ x z :=
      ((xB_comp_chart_symm_smooth nhc lc).contDiffAt (lc.chart.open_target.mem_nhds hz)).differentiableAt (by simp)
    have hgrad_pos : 0 < WeylMap.gradNormSq lc.q y z := by
      rw [← hcb]; exact (not_isCritB_iff_gradNormSq_pos S c1 lc hb).mp (hnoCrit b)
    rw [hAz]
    exact (signed_conjugate_conformality (nhc.chartSign_pm lc) (lc.q_pos z hz)
      (nhc.xB_hodge lc z hz) hx_diff).2 hgrad_pos.ne'
  exact ⟨⟨nhc, e, he_apply, weylInv, hleft, hright, hinv_smooth, A, hA_smooth, hA_pos, hA_pb⟩⟩

/-! ## 4. Affine/Reflection + `GL(2, ℤ)` Covariance and 25-Component Vacuum Ricci Transfer on `ℍ₊` -/

/-- Determinant of `killingBasisMatrix 1 B_ang` equals `±1` for `B_ang ∈ {1, angularSwapMat}`. -/
theorem killingBasisMatrix_det_sq_one {B_ang : Matrix (Fin 2) (Fin 2) ℤ}
    (hB : B_ang = 1 ∨ B_ang = Bridges.angularSwapMat) :
    (killingBasisMatrix 1 B_ang).det ^ 2 = 1 := by
  rcases hB with rfl | rfl
  · have h1 : killingBasisMatrix 1 (1 : Matrix (Fin 2) (Fin 2) ℤ) = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [killingBasisMatrix]
    rw [h1, Matrix.det_one]; norm_num
  · have hd : (killingBasisMatrix 1 Bridges.angularSwapMat).det = -1 := by
      rw [Matrix.det_fin_three]
      simp [killingBasisMatrix, Bridges.angularSwapMat]
    rw [hd]; norm_num

/-- Positivity of the `(1, 1)` entry and angular `2 × 2` determinant is preserved under
conjugation by `killingBasisMatrix 1 B_ang` for `B_ang ∈ {1, angularSwapMat}`. -/
theorem killingBasisMatrix_angularPos {G : Mat} (hG_symm : Gᵀ = G)
    (h11 : 0 < G 1 1) (hdet : 0 < WeylMap.angularDet G)
    {B_ang : Matrix (Fin 2) (Fin 2) ℤ} (hB : B_ang = 1 ∨ B_ang = Bridges.angularSwapMat) :
    let G' := (killingBasisMatrix 1 B_ang)ᵀ * G * killingBasisMatrix 1 B_ang
    0 < G' 1 1 ∧ 0 < WeylMap.angularDet G' := by
  rcases hB with rfl | rfl
  · have h1 : killingBasisMatrix 1 (1 : Matrix (Fin 2) (Fin 2) ℤ) = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [killingBasisMatrix]
    simp [h1, h11, hdet]
  · intro G'
    have h21 : G 2 1 = G 1 2 := by
      have := congrFun (congrFun hG_symm 1) 2
      simpa [Matrix.transpose_apply] using this
    have h22 : 0 < G 2 2 := by
      unfold WeylMap.angularDet at hdet
      rw [h21] at hdet
      have hmul : 0 < G 1 1 * G 2 2 := by nlinarith [sq_nonneg (G 1 2), hdet]
      exact pos_of_mul_pos_right hmul h11.le
    have hG'11 : G' 1 1 = G 2 2 := by
      simp [G', killingBasisMatrix, Bridges.angularSwapMat, Matrix.mul_apply,
        Matrix.transpose_apply, Fin.sum_univ_three]
    have hG'22 : G' 2 2 = G 1 1 := by
      simp [G', killingBasisMatrix, Bridges.angularSwapMat, Matrix.mul_apply,
        Matrix.transpose_apply, Fin.sum_univ_three]
    have hG'12 : G' 1 2 = G 2 1 := by
      simp [G', killingBasisMatrix, Bridges.angularSwapMat, Matrix.mul_apply,
        Matrix.transpose_apply, Fin.sum_univ_three]
    have hG'21 : G' 2 1 = G 1 2 := by
      simp [G', killingBasisMatrix, Bridges.angularSwapMat, Matrix.mul_apply,
        Matrix.transpose_apply, Fin.sum_univ_three]
    refine ⟨by rwa [hG'11], ?_⟩
    unfold WeylMap.angularDet at hdet ⊢
    rw [hG'11, hG'22, hG'12, hG'21, h21]
    rw [h21] at hdet
    nlinarith only [hdet]

/-- Transformed global Weyl diffeomorphism under `(y, x) ↦ (y, τ * x + x₀)` (`τ = ±1`) and
angular Killing basis `B_ang ∈ {1, angularSwapMat}`: provides `weylOnB`, `weylInv`, `A`, `G_weyl`,
chart-consistent `hodge_on_chart`, interior smoothness/positivity, AND all 25 coordinate vacuum
Ricci equations on `{q : Plane | 0 < q.1}`. -/
theorem transformed_weyl_package {S : SmoothVacuumBlackHoleExterior} {c1 : OrbitManifoldData S}
    (raw : RawGlobalWeylDiffeo S c1) {τ x₀ : ℝ} (hτ : τ = 1 ∨ τ = -1)
    {B_ang : Matrix (Fin 2) (Fin 2) ℤ} (hB : B_ang = 1 ∨ B_ang = Bridges.angularSwapMat) :
    let weylOnB : c1.B_reg → Plane := fun b => (yB S c1 b, τ * raw.nhc.xB b + x₀)
    let weylInv : Plane → c1.B_reg := fun q => raw.weylInv (q.1, τ * (q.2 - x₀))
    let A : Plane → ℝ := fun q => raw.A (q.1, τ * (q.2 - x₀))
    let K : Mat := killingBasisMatrix 1 B_ang
    let G_weyl : Plane → Mat := fun q => Kᵀ * c1.gramOnB (weylInv q) * K
    (∀ b : c1.B_reg, weylInv (weylOnB b) = b) ∧
    (∀ q : Plane, 0 < q.1 → weylOnB (weylInv q) = q) ∧
    ContMDiffOn 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) ∞ weylInv {q : Plane | 0 < q.1} ∧
    ContDiffOn ℝ ∞ A {q : Plane | 0 < q.1} ∧
    (∀ q : Plane, 0 < q.1 → 0 < A q) ∧
    (∀ i j : Fin 3, ContDiffOn ℝ ∞ (fun q => G_weyl q i j) {q : Plane | 0 < q.1}) ∧
    (∀ q : Plane, 0 < q.1 → (G_weyl q)ᵀ = G_weyl q) ∧
    (∀ q : Plane, 0 < q.1 → (G_weyl q).det = -q.1 ^ 2 / 4) ∧
    (∀ q : Plane, 0 < q.1 → 0 < G_weyl q 1 1 ∧ 0 < WeylMap.angularDet (G_weyl q)) ∧
    (∀ c : LocalCircularChart S c1.B_reg c1.proj,
      ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ z ∈ c.chart.target,
        let y : Plane → ℝ := fun u => (weylOnB (c.chart.symm u)).1
        let x : Plane → ℝ := fun u => (weylOnB (c.chart.symm u)).2
        y z = WeylMap.doubledArea (fun u => S.killingGram (c.sec u)) z ∧
        (∀ a : Fin 2, WeylMap.partialP a x z = σ * WeylMap.hodgeStar c.q y z a) ∧
        (WeylMap.weylJacobian y x z)ᵀ * (A (y z, x z) • (1 : WeylMap.BaseMat)) *
          WeylMap.weylJacobian y x z = c.q z) ∧
    (∀ p : Plane, 0 < p.1 → ∀ i j : Slot,
      Coordinate.ricci
        (Coordinate.riemann rate
          (Coordinate.christoffel rate (WeylMap.blockMetric (fun q => A q • 1) G_weyl)))
        p i j = 0) := by
  intro weylOnB weylInv A K G_weyl
  have hτ_sq : τ * τ = 1 := by rcases hτ with rfl | rfl <;> norm_num
  have hH_open : IsOpen {q : Plane | 0 < q.1} := isOpen_lt continuous_const continuous_fst
  let Tinv : Plane → Plane := fun q => (q.1, τ * (q.2 - x₀))
  have hTinv_sm : ContDiff ℝ ∞ Tinv :=
    contDiff_fst.prodMk (contDiff_const.mul (contDiff_snd.sub contDiff_const))
  have hTinv_maps : MapsTo Tinv {q : Plane | 0 < q.1} {q : Plane | 0 < q.1} := fun _ hq => hq
  have hleft : ∀ b : c1.B_reg, weylInv (weylOnB b) = b := fun b => by
    have h2 : τ * (τ * raw.nhc.xB b + x₀ - x₀) = raw.nhc.xB b := by
      calc τ * (τ * raw.nhc.xB b + x₀ - x₀) = (τ * τ) * raw.nhc.xB b := by ring
        _ = raw.nhc.xB b := by rw [hτ_sq, one_mul]
    show raw.weylInv (yB S c1 b, τ * (τ * raw.nhc.xB b + x₀ - x₀)) = b
    rw [h2]; exact raw.weylInv_left b
  have hright : ∀ q : Plane, 0 < q.1 → weylOnB (weylInv q) = q := fun q hq => by
    have h1 := raw.weylInv_right (q.1, τ * (q.2 - x₀)) hq
    have hy := congrArg Prod.fst h1
    have hx := congrArg Prod.snd h1
    apply Prod.ext
    · exact hy
    · show τ * raw.nhc.xB (weylInv q) + x₀ = q.2
      rw [show raw.nhc.xB (weylInv q) = τ * (q.2 - x₀) from hx]
      calc τ * (τ * (q.2 - x₀)) + x₀ = (τ * τ) * (q.2 - x₀) + x₀ := by ring
        _ = q.2 := by rw [hτ_sq]; ring
  have hinv_sm : ContMDiffOn 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) ∞ weylInv {q : Plane | 0 < q.1} :=
    raw.weylInv_smooth.comp hTinv_sm.contMDiff.contMDiffOn hTinv_maps
  have hA_sm : ContDiffOn ℝ ∞ A {q : Plane | 0 < q.1} :=
    raw.A_smooth.comp hTinv_sm.contDiffOn hTinv_maps
  have hA_pos : ∀ q : Plane, 0 < q.1 → 0 < A q := fun q hq => raw.A_pos _ hq
  -- Smoothness of `G_weyl` on `{q | 0 < q.1}`
  have hG_sm : ∀ i j : Fin 3, ContDiffOn ℝ ∞ (fun q => G_weyl q i j) {q : Plane | 0 < q.1} := by
    intro i j q hq
    obtain ⟨lc, hlc⟩ := c1.atlas (weylInv q)
    let ψ : Plane → Plane := fun p => lc.chart (weylInv p)
    have hψ_at : ContDiffAt ℝ ∞ ψ q :=
      contMDiffAt_iff_contDiffAt.mp
        ((contMDiffAt_of_mem_maximalAtlas lc.chart_mem hlc).comp q
          (hinv_sm.contMDiffAt (hH_open.mem_nhds hq)))
    have hgram_lc_sm : ∀ a b : Fin 3,
        ContDiffOn ℝ ∞ (fun u => S.killingGram (lc.sec u) a b) lc.chart.target := fun a b =>
      killingGram_comp_smooth S lc.sec_smooth a b
    have hgram_at : ∀ a b : Fin 3,
        ContDiffAt ℝ ∞ (fun p => S.killingGram (lc.sec (ψ p)) a b) q := fun a b => by
      have hg : ContDiffAt ℝ ∞ (fun u : Plane => S.killingGram (lc.sec u) a b) (ψ q) :=
        (hgram_lc_sm a b).contDiffAt (lc.chart.open_target.mem_nhds (lc.chart.map_source hlc))
      exact hg.comp q hψ_at
    have hprod_at : ContDiffAt ℝ ∞
        (fun p => (Kᵀ * S.killingGram (lc.sec (ψ p)) * K) i j) q := by
      have heq : (fun p => (Kᵀ * S.killingGram (lc.sec (ψ p)) * K) i j) =
          fun p => ∑ b : Fin 3, (∑ a : Fin 3, K a i * S.killingGram (lc.sec (ψ p)) a b) * K b j := by
        funext p; simp [Matrix.mul_apply, Matrix.transpose_apply]
      rw [heq]
      exact ContDiffAt.sum fun b _ =>
        (ContDiffAt.sum fun a _ => contDiffAt_const.mul (hgram_at a b)).mul contDiffAt_const
    have hopen : IsOpen ({p : Plane | 0 < p.1} ∩ weylInv ⁻¹' lc.chart.source) :=
      hinv_sm.continuousOn.isOpen_inter_preimage hH_open lc.chart.open_source
    have hev : (fun p => G_weyl p i j) =ᶠ[𝓝 q]
        (fun p => (Kᵀ * S.killingGram (lc.sec (ψ p)) * K) i j) := by
      filter_upwards [hopen.mem_nhds ⟨hq, hlc⟩] with p hp
      have hsec_eq : c1.gramOnB (weylInv p) = S.killingGram (lc.sec (ψ p)) := by
        have h1 := c1.gramOnB_eq (lc.sec (ψ p)) (lc.sec_mem (ψ p) (lc.chart.map_source hp.2))
        rw [lc.proj_sec (ψ p) (lc.chart.map_source hp.2), lc.chart.left_inv hp.2] at h1
        exact h1
      simp only [G_weyl, hsec_eq]
    exact (hprod_at.congr_of_eventuallyEq hev).contDiffWithinAt
  have hG_symm : ∀ q : Plane, 0 < q.1 → (G_weyl q)ᵀ = G_weyl q := fun q _ => by
    obtain ⟨p, hp, hp_eq⟩ := c1.proj_surj (weylInv q)
    have hgs : (c1.gramOnB (weylInv q))ᵀ = c1.gramOnB (weylInv q) := by
      rw [← hp_eq, c1.gramOnB_eq p hp]; exact killingGram_symm S p
    simp only [G_weyl, Matrix.transpose_mul, Matrix.transpose_transpose, hgs, Matrix.mul_assoc]
  have hG_det : ∀ q : Plane, 0 < q.1 → (G_weyl q).det = -q.1 ^ 2 / 4 := fun q hq => by
    obtain ⟨p, hp, hp_eq⟩ := c1.proj_surj (weylInv q)
    have hdet_neg : (c1.gramOnB (weylInv q)).det < 0 := by
      rw [← hp_eq, c1.gramOnB_eq p hp]; exact killingGram_det_neg_of_regular S hp
    have hy_eq : yB S c1 (weylInv q) = q.1 := congrArg Prod.fst (hright q hq)
    have hsq : q.1 ^ 2 = -4 * (c1.gramOnB (weylInv q)).det := by
      rw [← hy_eq]; unfold yB
      rw [mul_pow, Real.sq_sqrt (neg_pos.mpr hdet_neg).le]; ring
    have hKdet := killingBasisMatrix_det_sq_one hB
    simp only [G_weyl, Matrix.det_mul, Matrix.det_transpose]
    have hmul : K.det * (c1.gramOnB (weylInv q)).det * K.det =
        K.det ^ 2 * (c1.gramOnB (weylInv q)).det := by ring
    rw [hmul, hKdet, one_mul]
    linarith only [hsq]
  have hG_ang : ∀ q : Plane, 0 < q.1 → 0 < G_weyl q 1 1 ∧ 0 < WeylMap.angularDet (G_weyl q) := fun q _ => by
    obtain ⟨p, hp, hp_eq⟩ := c1.proj_surj (weylInv q)
    have h1 := killingGram_angular_pos_of_regular S hp
    have heq : c1.gramOnB (weylInv q) = S.killingGram p := by rw [← hp_eq, c1.gramOnB_eq p hp]
    rw [show G_weyl q = Kᵀ * S.killingGram p * K by simp only [G_weyl, heq]]
    exact killingBasisMatrix_angularPos (killingGram_symm S p) h1.1 h1.2 hB
  -- Chart-consistent `hodge_on_chart`
  have hhodge_chart : ∀ c : LocalCircularChart S c1.B_reg c1.proj,
      ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ z ∈ c.chart.target,
        let y : Plane → ℝ := fun u => (weylOnB (c.chart.symm u)).1
        let x : Plane → ℝ := fun u => (weylOnB (c.chart.symm u)).2
        y z = WeylMap.doubledArea (fun u => S.killingGram (c.sec u)) z ∧
        (∀ a : Fin 2, WeylMap.partialP a x z = σ * WeylMap.hodgeStar c.q y z a) ∧
        (WeylMap.weylJacobian y x z)ᵀ * (A (y z, x z) • (1 : WeylMap.BaseMat)) *
          WeylMap.weylJacobian y x z = c.q z := by
    intro c
    refine ⟨τ * raw.nhc.chartSign c, ?_, fun z hz => ?_⟩
    · rcases hτ with rfl | rfl <;> rcases raw.nhc.chartSign_pm c with h | h <;>
        rw [h] <;> norm_num
    · dsimp only
      refine ⟨yB_comp_chart_symm_eq S c1 c hz, ?_, ?_⟩
      · intro a
        have hx_diff : DifferentiableAt ℝ (fun u => raw.nhc.xB (c.chart.symm u)) z :=
          ((xB_comp_chart_symm_smooth raw.nhc c).contDiffAt
            (c.chart.open_target.mem_nhds hz)).differentiableAt (by simp)
        have hpa : WeylMap.partialP a (fun u => τ * raw.nhc.xB (c.chart.symm u) + x₀) z =
            τ * WeylMap.partialP a (fun u => raw.nhc.xB (c.chart.symm u)) z := by
          rw [WeylMap.partialP_add a (hx_diff.const_mul τ) (differentiableAt_const x₀),
            WeylMap.partialP_const, add_zero, WeylMap.partialP_const_mul a τ hx_diff]
        rw [hpa, raw.nhc.xB_hodge c z hz a]; ring
      · have hraw_pb := raw.A_pullback c z hz
        have hAx : A (yB S c1 (c.chart.symm z), τ * raw.nhc.xB (c.chart.symm z) + x₀) =
            raw.A (yB S c1 (c.chart.symm z), raw.nhc.xB (c.chart.symm z)) := by
          show raw.A (yB S c1 (c.chart.symm z), τ * (τ * raw.nhc.xB (c.chart.symm z) + x₀ - x₀)) = _
          have h2 : τ * (τ * raw.nhc.xB (c.chart.symm z) + x₀ - x₀) = raw.nhc.xB (c.chart.symm z) := by
            calc τ * (τ * raw.nhc.xB (c.chart.symm z) + x₀ - x₀) =
                  (τ * τ) * raw.nhc.xB (c.chart.symm z) := by ring
              _ = raw.nhc.xB (c.chart.symm z) := by rw [hτ_sq, one_mul]
          rw [h2]
        have hx_diff : DifferentiableAt ℝ (fun u => raw.nhc.xB (c.chart.symm u)) z :=
          ((xB_comp_chart_symm_smooth raw.nhc c).contDiffAt
            (c.chart.open_target.mem_nhds hz)).differentiableAt (by simp)
        let D : WeylMap.BaseMat := Matrix.diagonal ![1, τ]
        have hJ_rel : WeylMap.weylJacobian (fun u => yB S c1 (c.chart.symm u))
            (fun u => τ * raw.nhc.xB (c.chart.symm u) + x₀) z =
            D * WeylMap.weylJacobian (fun u => yB S c1 (c.chart.symm u))
              (fun u => raw.nhc.xB (c.chart.symm u)) z := by
          ext i j
          have hpa : ∀ b : Fin 2, WeylMap.partialP b (fun u => τ * raw.nhc.xB (c.chart.symm u) + x₀) z =
              τ * WeylMap.partialP b (fun u => raw.nhc.xB (c.chart.symm u)) z := fun b => by
            rw [WeylMap.partialP_add b (hx_diff.const_mul τ) (differentiableAt_const x₀),
              WeylMap.partialP_const, add_zero, WeylMap.partialP_const_mul b τ hx_diff]
          fin_cases i <;> fin_cases j <;>
            simp [D, WeylMap.weylJacobian, Matrix.mul_apply, Matrix.diagonal, hpa]
        have hDD : Dᵀ * (1 : WeylMap.BaseMat) * D = 1 := by
          ext i j
          fin_cases i <;> fin_cases j <;>
            simp [D, Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal, hτ_sq]
        rw [hAx, hJ_rel, Matrix.transpose_mul]
        calc (WeylMap.weylJacobian (fun u => yB S c1 (c.chart.symm u))
                (fun u => raw.nhc.xB (c.chart.symm u)) z)ᵀ * Dᵀ *
                (raw.A (yB S c1 (c.chart.symm z), raw.nhc.xB (c.chart.symm z)) • (1 : WeylMap.BaseMat)) *
                (D * WeylMap.weylJacobian (fun u => yB S c1 (c.chart.symm u))
                  (fun u => raw.nhc.xB (c.chart.symm u)) z)
            = (WeylMap.weylJacobian (fun u => yB S c1 (c.chart.symm u))
                (fun u => raw.nhc.xB (c.chart.symm u)) z)ᵀ *
                (raw.A (yB S c1 (c.chart.symm z), raw.nhc.xB (c.chart.symm z)) •
                  (Dᵀ * (1 : WeylMap.BaseMat) * D)) *
                WeylMap.weylJacobian (fun u => yB S c1 (c.chart.symm u))
                  (fun u => raw.nhc.xB (c.chart.symm u)) z := by
              simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
          _ = c.q z := by rw [hDD]; exact hraw_pb
  -- 25-component vacuum Ricci flatness on `{p | 0 < p.1}`
  have hric_weyl : ∀ p : Plane, 0 < p.1 → ∀ i j : Slot,
      Coordinate.ricci
        (Coordinate.riemann rate
          (Coordinate.christoffel rate (WeylMap.blockMetric (fun q => A q • 1) G_weyl)))
        p i j = 0 := by
    intro p₀ hp₀
    obtain ⟨lc, hlc⟩ := c1.atlas (weylInv p₀)
    let U_loc : Set Plane := {q : Plane | 0 < q.1} ∩ weylInv ⁻¹' lc.chart.source
    have hU_open : IsOpen U_loc :=
      hinv_sm.continuousOn.isOpen_inter_preimage hH_open lc.chart.open_source
    have hp₀_U : p₀ ∈ U_loc := ⟨hp₀, hlc⟩
    let ψ : Plane → Plane := fun q => lc.chart (weylInv q)
    have hψ_sm : ContDiffOn ℝ ∞ ψ U_loc := fun q hq =>
      (contMDiffAt_iff_contDiffAt.mp
        ((contMDiffAt_of_mem_maximalAtlas lc.chart_mem hq.2).comp q
          (hinv_sm.contMDiffAt (hH_open.mem_nhds hq.1)))).contDiffWithinAt
    have hψ_maps : MapsTo ψ U_loc lc.chart.target := fun q hq => lc.chart.map_source hq.2
    -- 5D fiber-preserving map `Ψ(q, φ) = (ψ(q), K *ᵥ φ)`
    let Ψ : (Slot → ℝ) → (Slot → ℝ) := fun v s => match s with
      | .inl 0 => (ψ (WeylMap.liftPlane v)).1
      | .inl 1 => (ψ (WeylMap.liftPlane v)).2
      | .inr a => (K *ᵥ (fun b => v (.inr b))) a
    let U5 : Set (Slot → ℝ) := WeylMap.liftPlane ⁻¹' U_loc
    let V5 : Set (Slot → ℝ) := WeylMap.liftPlane ⁻¹' lc.chart.target
    have hU5_open : IsOpen U5 := hU_open.preimage WeylMap.liftPlane.continuous
    have hV5_open : IsOpen V5 := lc.chart.open_target.preimage WeylMap.liftPlane.continuous
    have hΨ_maps : MapsTo Ψ U5 V5 := fun v hv => hψ_maps hv
    have hΨ_sm : ContDiffOn ℝ ∞ Ψ U5 := by
      rw [contDiffOn_pi]
      intro s
      cases s with
      | inl a =>
        fin_cases a
        · exact ((ContinuousLinearMap.fst ℝ ℝ ℝ).contDiff.comp_contDiffOn hψ_sm).comp
            WeylMap.liftPlane.contDiff.contDiffOn (fun _ hv => hv)
        · exact ((ContinuousLinearMap.snd ℝ ℝ ℝ).contDiff.comp_contDiffOn hψ_sm).comp
            WeylMap.liftPlane.contDiff.contDiffOn (fun _ hv => hv)
      | inr a =>
        have hlin : ContDiff ℝ ∞ (fun v : Slot → ℝ => ∑ b : Fin 3, K a b * WeylMap.slotProj (.inr b) v) :=
          ContDiff.sum fun b _ => contDiff_const.mul (WeylMap.slotProj (.inr b)).contDiff
        exact hlin.contDiffOn
    have hΨ_jac : ∀ v ∈ U5,
        Coordinate.jacobian WeylMap.slotBasis WeylMap.slotProj Ψ v =
        Matrix.fromBlocks
          (WeylMap.weylJacobian (fun z => (ψ z).1) (fun z => (ψ z).2) (WeylMap.liftPlane v))
          0 0 K := by
      intro v hv
      have hψ_diff : DifferentiableAt ℝ ψ (WeylMap.liftPlane v) :=
        (hψ_sm.contDiffAt (hU_open.mem_nhds hv)).differentiableAt (by simp)
      have hψ1 : DifferentiableAt ℝ (fun z => (ψ z).1) (WeylMap.liftPlane v) :=
        (ContinuousLinearMap.fst ℝ ℝ ℝ).differentiableAt.comp _ hψ_diff
      have hψ2 : DifferentiableAt ℝ (fun z => (ψ z).2) (WeylMap.liftPlane v) :=
        (ContinuousLinearMap.snd ℝ ℝ ℝ).differentiableAt.comp _ hψ_diff
      ext r c
      unfold Coordinate.jacobian
      cases r with
      | inl a =>
        fin_cases a
        · change Coordinate.partialAlong WeylMap.slotBasis c (fun u => (ψ (WeylMap.liftPlane u)).1) v = _
          rw [WeylMap.partialAlong_lift (fun z => (ψ z).1) v c hψ1]
          cases c with
          | inl b => fin_cases b <;> simp [rate, WeylMap.partialP, WeylMap.weylJacobian, Matrix.fromBlocks_apply₁₁]
          | inr k => simp [rate, Matrix.fromBlocks_apply₁₂]
        · change Coordinate.partialAlong WeylMap.slotBasis c (fun u => (ψ (WeylMap.liftPlane u)).2) v = _
          rw [WeylMap.partialAlong_lift (fun z => (ψ z).2) v c hψ2]
          cases c with
          | inl b => fin_cases b <;> simp [rate, WeylMap.partialP, WeylMap.weylJacobian, Matrix.fromBlocks_apply₁₁]
          | inr k => simp [rate, Matrix.fromBlocks_apply₁₂]
      | inr m =>
        let L : (Slot → ℝ) →L[ℝ] ℝ := ∑ b : Fin 3, K m b • WeylMap.slotProj (.inr b)
        have hLeq : (fun u : Slot → ℝ => WeylMap.slotProj (.inr m) (Ψ u)) = fun u => L u := by
          funext u
          simp [L, Ψ, WeylMap.slotProj, Matrix.mulVec, dotProduct]
        change Coordinate.partialAlong WeylMap.slotBasis c (fun u => WeylMap.slotProj (.inr m) (Ψ u)) v = _
        rw [hLeq]
        unfold Coordinate.partialAlong
        rw [L.fderiv]
        cases c with
        | inl b => simp [L, WeylMap.slotProj, WeylMap.slotBasis, Matrix.fromBlocks_apply₂₁]
        | inr k =>
          simp [L, WeylMap.slotProj, WeylMap.slotBasis, Pi.single_apply, Matrix.fromBlocks_apply₂₂]
    -- Base Jacobian chain rule: `J_F (ψ q) * J_ψ q = 1` for `q ∈ U_loc`
    let F_lc : Plane → Plane := fun u => weylOnB (lc.chart.symm u)
    have hJF_Jψ : ∀ q ∈ U_loc,
        WeylMap.weylJacobian (fun u => (F_lc u).1) (fun u => (F_lc u).2) (ψ q) *
        WeylMap.weylJacobian (fun u => (ψ u).1) (fun u => (ψ u).2) q = 1 := by
      intro q hq
      have hψ_diff : DifferentiableAt ℝ ψ q :=
        (hψ_sm.contDiffAt (hU_open.mem_nhds hq)).differentiableAt (by simp)
      have hF_sm : ContDiffOn ℝ ∞ F_lc lc.chart.target :=
        (yB_comp_chart_symm_smooth S c1 lc).prodMk
          ((contDiffOn_const.mul (xB_comp_chart_symm_smooth raw.nhc lc)).add contDiffOn_const)
      have hF_diff : DifferentiableAt ℝ F_lc (ψ q) :=
        (hF_sm.contDiffAt (lc.chart.open_target.mem_nhds (hψ_maps hq))).differentiableAt (by simp)
      have hev_id : F_lc ∘ ψ =ᶠ[𝓝 q] id := by
        filter_upwards [hU_open.mem_nhds hq] with p hp
        show weylOnB (lc.chart.symm (lc.chart (weylInv p))) = p
        rw [lc.chart.left_inv hp.2, hright p hp.1]
      have hcomp := (hF_diff.hasFDerivAt.comp q hψ_diff.hasFDerivAt).congr_of_eventuallyEq hev_id.symm
      have hid := hcomp.unique (hasFDerivAt_id q)
      ext i j
      have hv := DFunLike.congr_fun hid (planeBasis j)
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hv
      rw [hasFDerivAt_plane_of_weylJacobian_local hψ_diff (planeBasis j),
        hasFDerivAt_plane_of_weylJacobian_local hF_diff] at hv
      fin_cases i <;> fin_cases j
      · simpa [planeBasis, Matrix.mul_apply, Fin.sum_univ_two] using congrArg Prod.fst hv
      · simpa [planeBasis, Matrix.mul_apply, Fin.sum_univ_two] using congrArg Prod.fst hv
      · simpa [planeBasis, Matrix.mul_apply, Fin.sum_univ_two] using congrArg Prod.snd hv
      · simpa [planeBasis, Matrix.mul_apply, Fin.sum_univ_two] using congrArg Prod.snd hv
    -- 5D metric pullback identity on `U5`
    let G_lc : Plane → Mat := fun u => S.killingGram (lc.sec u)
    let M_lc : Plane → Matrix Slot Slot ℝ := WeylMap.blockMetric lc.q G_lc
    let M_w : Plane → Matrix Slot Slot ℝ := WeylMap.blockMetric (fun q => A q • 1) G_weyl
    have hpb5 : ∀ v ∈ U5,
        M_w (WeylMap.liftPlane v) =
          (Coordinate.jacobian WeylMap.slotBasis WeylMap.slotProj Ψ v).transpose *
            M_lc (WeylMap.liftPlane (Ψ v)) *
            Coordinate.jacobian WeylMap.slotBasis WeylMap.slotProj Ψ v := by
      intro v hv
      have hliftΨ : WeylMap.liftPlane (Ψ v) = ψ (WeylMap.liftPlane v) := by ext <;> rfl
      rw [hΨ_jac v hv, hliftΨ]
      unfold M_w M_lc WeylMap.blockMetric
      rw [Matrix.fromBlocks_transpose, Matrix.transpose_zero, Matrix.transpose_zero,
        Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
      simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
      congr 1
      · -- Base 2×2 block: `A q • 1 = J_ψᵀ * lc.q (ψ q) * J_ψ`
        set q := WeylMap.liftPlane v
        obtain ⟨_, _, hchart⟩ := hhodge_chart lc
        have hq_pb := (hchart (ψ q) (hψ_maps hv)).2.2
        have hFψ : (F_lc (ψ q)) = q := by
          show weylOnB (lc.chart.symm (lc.chart (weylInv q))) = q
          rw [lc.chart.left_inv hv.2, hright q hv.1]
        have hFψ1 : (F_lc (ψ q)).1 = q.1 := congrArg Prod.fst hFψ
        have hFψ2 : (F_lc (ψ q)).2 = q.2 := congrArg Prod.snd hFψ
        rw [← hq_pb]
        change A q • (1 : WeylMap.BaseMat) =
          (WeylMap.weylJacobian (fun u => (ψ u).1) (fun u => (ψ u).2) q)ᵀ *
            ((WeylMap.weylJacobian (fun u => (F_lc u).1) (fun u => (F_lc u).2) (ψ q))ᵀ *
              (A ((F_lc (ψ q)).1, (F_lc (ψ q)).2) • (1 : WeylMap.BaseMat)) *
              WeylMap.weylJacobian (fun u => (F_lc u).1) (fun u => (F_lc u).2) (ψ q)) *
            WeylMap.weylJacobian (fun u => (ψ u).1) (fun u => (ψ u).2) q
        rw [hFψ1, hFψ2]
        have hchain := hJF_Jψ q hv
        calc A q • (1 : WeylMap.BaseMat)
            = (1 : WeylMap.BaseMat)ᵀ * (A q • (1 : WeylMap.BaseMat)) * (1 : WeylMap.BaseMat) := by
              simp
          _ = (WeylMap.weylJacobian (fun u => (F_lc u).1) (fun u => (F_lc u).2) (ψ q) *
                WeylMap.weylJacobian (fun u => (ψ u).1) (fun u => (ψ u).2) q)ᵀ *
              (A q • (1 : WeylMap.BaseMat)) *
              (WeylMap.weylJacobian (fun u => (F_lc u).1) (fun u => (F_lc u).2) (ψ q) *
                WeylMap.weylJacobian (fun u => (ψ u).1) (fun u => (ψ u).2) q) := by
              rw [hchain]
          _ = _ := by rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      · -- Killing 3×3 block: `G_weyl q = Kᵀ * G_lc (ψ q) * K`
        set q := WeylMap.liftPlane v
        have hsec_eq : c1.gramOnB (weylInv q) = G_lc (ψ q) := by
          have h1 := c1.gramOnB_eq (lc.sec (ψ q)) (lc.sec_mem (ψ q) (hψ_maps hv))
          rw [lc.proj_sec (ψ q) (hψ_maps hv), lc.chart.left_inv hv.2] at h1
          exact h1
        simp only [G_weyl, hsec_eq]
    -- Smoothness, symmetry, and nondegeneracy of `M_lc` and `M_w`
    have hM_lc_sm_plane : ∀ r c : Slot, ContDiffOn ℝ ∞ (fun u => M_lc u r c) lc.chart.target := by
      intro r c; cases r with
      | inl a => cases c with
        | inl b => exact lc.q_smooth a b
        | inr k => simpa [M_lc, WeylMap.blockMetric, Matrix.fromBlocks_apply₁₂] using contDiffOn_const
      | inr m => cases c with
        | inl b => simpa [M_lc, WeylMap.blockMetric, Matrix.fromBlocks_apply₂₁] using contDiffOn_const
        | inr k => exact killingGram_comp_smooth S lc.sec_smooth m k
    have hM_w_sm_plane : ∀ r c : Slot, ContDiffOn ℝ ∞ (fun q => M_w q r c) U_loc := by
      intro r c; cases r with
      | inl a => cases c with
        | inl b =>
          by_cases hab : a = b
          · subst hab
            simpa [M_w, WeylMap.blockMetric, Matrix.fromBlocks_apply₁₁, Matrix.one_apply] using
              hA_sm.mono inter_subset_left
          · simpa [M_w, WeylMap.blockMetric, Matrix.fromBlocks_apply₁₁, Matrix.one_apply, hab] using
              (contDiffOn_const (c := (0 : ℝ)))
        | inr k => simpa [M_w, WeylMap.blockMetric, Matrix.fromBlocks_apply₁₂] using contDiffOn_const
      | inr m => cases c with
        | inl b => simpa [M_w, WeylMap.blockMetric, Matrix.fromBlocks_apply₂₁] using contDiffOn_const
        | inr k => exact (hG_sm m k).mono inter_subset_left
    have hM_lc_sm : ∀ r c : Slot, ContDiffOn ℝ ∞ (fun u => M_lc (WeylMap.liftPlane u) r c) V5 :=
      fun r c => (hM_lc_sm_plane r c).comp WeylMap.liftPlane.contDiff.contDiffOn (fun _ hv => hv)
    have hM_w_sm : ∀ r c : Slot, ContDiffOn ℝ ∞ (fun u => M_w (WeylMap.liftPlane u) r c) U5 :=
      fun r c => (hM_w_sm_plane r c).comp WeylMap.liftPlane.contDiff.contDiffOn (fun _ hv => hv)
    have hM_lc_symm : ∀ u ∈ V5, (M_lc (WeylMap.liftPlane u)).IsSymm := fun u hu => by
      unfold Matrix.IsSymm M_lc WeylMap.blockMetric
      rw [Matrix.fromBlocks_transpose, Matrix.transpose_zero, Matrix.transpose_zero,
        (lc.q_pos _ hu).symm, killingGram_symm S (lc.sec (WeylMap.liftPlane u))]
    have hM_lc_det_plane : ∀ z ∈ lc.chart.target, (M_lc z).det ≠ 0 := fun z hz => by
      unfold M_lc WeylMap.blockMetric
      rw [Matrix.det_fromBlocks_zero₁₂]
      exact mul_ne_zero (lc.q_pos z hz).det_ne_zero
        (killingGram_det_neg_of_regular S (lc.sec_mem z hz)).ne
    have hM_w_det_plane : ∀ q ∈ U_loc, (M_w q).det ≠ 0 := fun q hq => by
      unfold M_w WeylMap.blockMetric
      rw [Matrix.det_fromBlocks_zero₁₂, Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one,
        hG_det q hq.1]
      have h1 : 0 < A q ^ 2 := sq_pos_of_pos (hA_pos q hq.1)
      have h2 : -q.1 ^ 2 / 4 < 0 := by have := sq_pos_of_pos (show 0 < q.1 from hq.1); linarith
      exact mul_ne_zero h1.ne' h2.ne
    -- Apply `Coordinate.ricci_pullback` + `WeylMap.ricci_lift` + `localCircularChart_ricci_zero`
    let v₀ : Slot → ℝ := fun s => match s with
      | .inl 0 => p₀.1 | .inl 1 => p₀.2 | .inr _ => 0
    have hv₀_plane : WeylMap.liftPlane v₀ = p₀ := by ext <;> rfl
    have hv₀_U5 : v₀ ∈ U5 := by change WeylMap.liftPlane v₀ ∈ U_loc; rwa [hv₀_plane]
    intro i j
    have hpb_ric := Coordinate.ricci_pullback WeylMap.slotBasis WeylMap.slotProj WeylMap.slotFrame
      hU5_open hV5_open hΨ_sm hΨ_maps hM_lc_sm hM_lc_symm hM_w_sm hpb5
      (fun u hu => hM_w_det_plane _ hu) (fun u hu => hM_lc_det_plane _ hu) hv₀_U5 i j
    have hL_lift := WeylMap.ricci_lift hU_open (by rwa [hv₀_plane])
      (fun r c => (hM_w_sm_plane r c).of_le (by simp)) hM_w_det_plane i j
    rw [hv₀_plane] at hL_lift
    have hR_zero : ∀ r c : Slot,
        Coordinate.ricci
          (Coordinate.riemann (Coordinate.partialAlong WeylMap.slotBasis)
            (Coordinate.christoffel (Coordinate.partialAlong WeylMap.slotBasis)
              (fun u => M_lc (WeylMap.liftPlane u)))) (Ψ v₀) r c = 0 := by
      intro r c
      have hliftΨ : WeylMap.liftPlane (Ψ v₀) = ψ p₀ := by ext <;> rfl
      have hR_lift := WeylMap.ricci_lift lc.chart.open_target (by rw [hliftΨ]; exact hψ_maps hp₀_U)
        (fun a b => (hM_lc_sm_plane a b).of_le (by simp)) hM_lc_det_plane r c
      rw [hR_lift, hliftΨ]
      exact localCircularChart_ricci_zero S c1 lc (hψ_maps hp₀_U) r c
    rw [← hL_lift, hpb_ric]
    simp [hR_zero]
  exact ⟨hleft, hright, hinv_sm, hA_sm, hA_pos, hG_sm, hG_symm, hG_det, hG_ang,
    hhodge_chart, hric_weyl⟩

end

end TruthMines.Results.VacuumBlackLensNonexistence.Reduction.GlobalWeylMap
