module

public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonSlabKernel
public import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative

/-!
# The fixed-spatial-volume Wilson vacuum

The true Gauss-fixed Wilson transfer on a finite spatial torus has a
one-dimensional vacuum eigenspace. Positivity of the actual kernel gives
a strictly positive continuous vacuum representative and maximum
principle; compactness gives norm convergence of the normalized powers.

Reference: M. Lüscher, *Selected Topics in Lattice Field Theory*,
p. 461, Eq. (2.16). Neither spatial volume nor lattice spacing varies.
-/

@[expose] public section

open MeasureTheory InnerProductSpace
open scoped ENNReal InnerProductSpace

namespace TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTransfer.FixedSpatialVacuum

noncomputable section
section CompactTop

open Module End
open scoped ComplexConjugate

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The positive spectral edge of a nonzero compact positive operator is
an eigenvalue, via the existing spectral-radius and Fredholm theorems. -/
private theorem exists_eigenvector_opNorm_of_positive_compact (T : H →L[ℂ] H)
    (hP : T.IsPositive) (hC : IsCompactOperator T) (hT : T ≠ 0) :
    ∃ v : H, v ≠ 0 ∧ T v = (‖T‖ : ℂ) • v := by
  have hr := T.spectralRadius_eq_nnnorm hP.isSelfAdjoint
  have hNE : (spectrum ℂ T).Nonempty := by
    by_contra he
    have he' := Set.not_nonempty_iff_eq_empty.mp he
    rw [spectralRadius_eq_of_unital, he'] at hr
    have hzero : (‖T‖₊ : ℝ≥0∞) = 0 := by simpa using hr.symm
    exact hT (nnnorm_eq_zero.mp (ENNReal.coe_eq_zero.mp hzero))
  obtain ⟨μ, hμ, hNorm⟩ := spectrum.exists_nnnorm_eq_spectralRadius_of_nonempty hNE
  have hn : ‖μ‖₊ = ‖T‖₊ := ENNReal.coe_injective (hNorm.trans hr)
  have h0 : μ ≠ 0 := by
    intro he
    exact hT (nnnorm_eq_zero.mp (by simpa [he] using hn.symm))
  have hm := (hC.hasEigenvalue_iff_mem_spectrum h0).2 hμ
  have hreal : ((μ.re : ℝ) : ℂ) = μ := by
    have hconj : starRingEnd ℂ μ = μ := hP.isSymmetric.conj_eigenvalue_eq_self hm
    have him : μ.im = 0 := by
      have h := congrArg Complex.im hconj
      rw [Complex.conj_im] at h
      linarith
    exact Complex.ext (by simp) (by simp [him])
  have hrEig : HasEigenvalue (T : End ℂ H) (μ.re : ℂ) := hreal.symm ▸ hm
  have hpos := eigenvalue_nonneg_of_nonneg hrEig hP.re_inner_nonneg_right
  have hre : μ.re = ‖T‖ := by
    calc
      _ = ‖((μ.re : ℝ) : ℂ)‖ := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hpos]
      _ = ‖μ‖ := congrArg norm hreal
      _ = ‖T‖ := congrArg NNReal.toReal hn
  obtain ⟨v, hv, hv0⟩ := hrEig.exists_hasEigenvector
  rw [mem_eigenspace_iff, hre] at hv
  exact ⟨v, hv0, hv⟩

end CompactTop

variable {S : Fin 3 → ℕ} [∀ j, NeZero (S j)] {N : ℕ}

local notation "Cfg" => SliceSpace S N
local notation "Gg" => SliceGaugeGroup (S := S) (N := N)
local notation "μs" => sunProductHaar N (SliceLink S)
local notation "ν" => vertexHaar S N
local notation "L²" => WilsonLinkL2 N (SliceLink S)
local notation "H" => (gaugeFixed (S := S) (N := N))
local notation "A" => spatialPhysicalWilsonTransfer (S := S) (N := N)

private theorem cfgContinuousIntegrable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Cfg → E} (hf : Continuous f) : Integrable f μs :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

/-- The uninserted physical kernel after averaging the existing temporal links. -/
def vacuumKernel (β : ℝ) : C(Cfg × Cfg, ℂ) :=
  projectedWilsonSlabKernel β 1

theorem vacuumKernel_eq_ofReal_slab (β : ℝ) (U V : Cfg) :
    vacuumKernel β (U,V) = ((∫ W : Gg, slabWilsonWeight β U V W ∂ν : ℝ) : ℂ) := by
  change projectedWilsonSlabKernel β (1 : C(Cfg × Cfg, ℂ)) (U,V) = _
  rw [projectedWilsonSlabKernel_eq_integral β 1 (fun _ _ _ => rfl)]
  simp only [ContinuousMap.one_apply, one_mul, integral_complex_ofReal]

theorem vacuumKernel_real (β : ℝ) (U V : Cfg) :
    ((vacuumKernel β (U,V)).re : ℂ) = vacuumKernel β (U,V) := by
  rw [vacuumKernel_eq_ofReal_slab, Complex.ofReal_re]

theorem vacuumKernel_pos (β : ℝ) (U V : Cfg) : 0 < (vacuumKernel β (U,V)).re := by
  rw [vacuumKernel_eq_ofReal_slab, Complex.ofReal_re]
  have hFun : Continuous (fun W : Gg => (U, sliceGauge W V)) :=
    continuous_const.prodMk ((continuous_sliceGauge_pair (S := S) (N := N)).comp
      (continuous_id.prodMk continuous_const))
  have hC : Continuous (fun W : Gg => slabWilsonWeight β U V W) := by
    have h := Complex.continuous_re.comp ((rawWilsonSlabKernel β).continuous.comp hFun)
    simpa only [Function.comp_def, rawWilsonSlabKernel_withLinks, Complex.ofReal_re] using h
  exact integral_pos_of_integrable_nonneg_nonzero hC
    (hC.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (fun W => (slabWilsonWeight_pos β U V W).le)
    (x := (1 : Gg)) (slabWilsonWeight_pos β U V 1).ne'

/-- The existing physical transfer has this continuous invariant representative. -/
def transferRepresentative (β : ℝ) (f : L²) : C(Cfg, ℂ) :=
  gaussContinuous (wilsonTransferContinuous β (sliceWeight β) f)

theorem transferRepresentative_invariant (β : ℝ) (f : L²) (g : Gg) (U : Cfg) :
    transferRepresentative β f (sliceGauge g U) = transferRepresentative β f U :=
  gaussContinuous_sliceGauge _ _ _

theorem transferRepresentative_toLp (β : ℝ) (f : H) :
    (A β f).1 = sliceToLp (transferRepresentative β f.1) :=
  coe_spatialPhysicalWilsonTransfer β f

theorem transferRepresentative_apply {β : ℝ} (hβ : 0 ≤ β) (q : C(Cfg, ℂ)) (U : Cfg) :
    transferRepresentative β (sliceToLp q) U =
      ∫ V, vacuumKernel β (U,V) * q V ∂μs := by
  unfold transferRepresentative
  rw [gaussContinuous_wilsonTransfer_integral hβ]
  apply integral_congr_ae
  filter_upwards [ContinuousMap.coeFn_toLp (p := (2 : ℝ≥0∞)) μs (𝕜 := ℂ) q] with V hV
  rw [hV, vacuumKernel_eq_ofReal_slab, integral_complex_ofReal]

private theorem sliceToLp_inj {f g : C(Cfg, ℂ)} (h : sliceToLp f = sliceToLp g) : f = g :=
  ContinuousMap.toLp_injective μs h

private theorem norm_sq_sliceToLp (q : C(Cfg, ℂ)) :
    ‖sliceToLp q‖ ^ 2 = ∫ U, ‖q U‖ ^ 2 ∂μs := by
  apply Complex.ofReal_injective
  have norm_cast_inner (v : L²) : ((‖v‖ ^ 2 : ℝ) : ℂ) = ⟪v,v⟫_ℂ :=
    (Complex.ofReal_pow _ _).trans (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) v).symm
  rw [norm_cast_inner, MeasureTheory.L2.inner_def, ← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards [ContinuousMap.coeFn_toLp (p := (2 : ℝ≥0∞)) μs (𝕜 := ℂ) q] with U hU
  change ⟪(sliceToLp q) U, (sliceToLp q) U⟫_ℂ = ((‖q U‖ ^ 2 : ℝ) : ℂ)
  rw [hU]
  exact (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (q U)).trans (Complex.ofReal_pow _ _).symm

/-- Include a real-valued continuous function into the same complex Haar space. -/
def realSlice (q : C(Cfg, ℝ)) : C(Cfg, ℂ) :=
  ⟨fun U => (q U : ℂ), Complex.continuous_ofReal.comp q.continuous⟩

omit [∀ j, NeZero (S j)] in
theorem realSlice_apply (q : C(Cfg, ℝ)) (U : Cfg) : realSlice q U = (q U : ℂ) := rfl

private theorem continuous_vacuumKernel_re (β : ℝ) (U : Cfg) :
    Continuous (fun V : Cfg => (vacuumKernel β (U,V)).re) :=
  Complex.continuous_re.comp ((vacuumKernel β).continuous.comp (continuous_const.prodMk continuous_id))

theorem transferRepresentative_apply_real {β : ℝ} (hβ : 0 ≤ β) (q : C(Cfg, ℝ)) (U : Cfg) :
    transferRepresentative β (sliceToLp (realSlice q)) U =
      ((∫ V, (vacuumKernel β (U,V)).re * q V ∂μs : ℝ) : ℂ) := by
  rw [transferRepresentative_apply hβ, ← integral_complex_ofReal]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun V => by
    change vacuumKernel β (U,V) * realSlice q V =
      (((vacuumKernel β (U,V)).re * q V : ℝ) : ℂ)
    rw [Complex.ofReal_mul, vacuumKernel_real, realSlice_apply]

/-- A nonzero nonnegative continuous function is sent to a strictly
positive function by the physical Wilson kernel. -/
theorem transferRepresentative_re_pos {β : ℝ} (hβ : 0 ≤ β) (q : C(Cfg, ℝ))
    (hq : ∀ U, 0 ≤ q U) (hNe : q ≠ 0) (U : Cfg) :
    0 < (transferRepresentative β (sliceToLp (realSlice q)) U).re := by
  rw [transferRepresentative_apply_real hβ, Complex.ofReal_re]
  obtain ⟨V, hV⟩ : ∃ V, q V ≠ 0 := by
    by_contra hn
    push Not at hn
    exact hNe (ContinuousMap.ext fun V => by simpa using hn V)
  have hC := (continuous_vacuumKernel_re β U).mul q.continuous
  exact integral_pos_of_integrable_nonneg_nonzero hC (cfgContinuousIntegrable hC)
    (fun x => mul_nonneg (vacuumKernel_pos β U x).le (hq x))
    (x := V) (mul_ne_zero (vacuumKernel_pos β U V).ne' hV)

theorem spatialPhysicalWilsonTransfer_ne_zero {β : ℝ} (hβ : 0 ≤ β) : A β ≠ 0 := by
  let q : C(Cfg, ℝ) := 1
  let v : H := ⟨sliceToLp (realSlice q),
    sliceToLp_mem_gaugeFixed_of_invariant _ (fun _ _ => rfl)⟩
  have hq : q ≠ 0 := by
    intro he
    have h := congrArg (fun f : C(Cfg, ℝ) => f (1 : Cfg)) he
    norm_num [q] at h
  have hp := transferRepresentative_re_pos hβ q (fun U => by simp [q]) hq (1 : Cfg)
  intro hz
  have hv : (A β v).1 = 0 := by rw [hz]; rfl
  have hL : sliceToLp (transferRepresentative β v.1) = sliceToLp (0 : C(Cfg, ℂ)) :=
    (transferRepresentative_toLp β v).symm.trans (by simpa using hv)
  have h := congrArg (fun f : C(Cfg, ℂ) => (f (1 : Cfg)).re) (sliceToLp_inj hL)
  change (transferRepresentative β (sliceToLp (realSlice q)) (1 : Cfg)).re = 0 at h
  exact hp.ne' h

private theorem transferRep_norm_le_integral {β : ℝ} (hβ : 0 ≤ β) (q : C(Cfg, ℂ)) (U : Cfg) :
    ‖transferRepresentative β (sliceToLp q) U‖ ≤
      ∫ V, (vacuumKernel β (U,V)).re * ‖q V‖ ∂μs := by
  rw [transferRepresentative_apply hβ]
  have hK (V : Cfg) : ‖vacuumKernel β (U,V)‖ = (vacuumKernel β (U,V)).re := by
    conv_lhs => rw [← vacuumKernel_real β U V]
    exact (Complex.norm_real _).trans (Real.norm_of_nonneg (vacuumKernel_pos β U V).le)
  simpa only [norm_mul, hK] using
    (norm_integral_le_integral_norm (μ := μs) (fun V => vacuumKernel β (U,V) * q V))

private theorem representative_of_physical_eigenvalue (β : ℝ) {z : ℂ} (hz : z ≠ 0)
    (v : H) (hv : A β v = z • v) :
    ∃ f : C(Cfg, ℂ), (∀ g U, f (sliceGauge g U) = f U) ∧
      sliceToLp f = v.1 ∧ transferRepresentative β (sliceToLp f) = z • f := by
  let f : C(Cfg, ℂ) := z⁻¹ • transferRepresentative β v.1
  have hEv : (A β v).1 = z • v.1 := congrArg Subtype.val hv
  have hL : sliceToLp f = v.1 := by
    rw [show f = z⁻¹ • transferRepresentative β v.1 from rfl, map_smul,
      ← transferRepresentative_toLp, hEv, smul_smul, inv_mul_cancel₀ hz, one_smul]
  refine ⟨f, fun g U => ?_, hL, sliceToLp_inj ?_⟩
  · simp only [f, ContinuousMap.smul_apply, transferRepresentative_invariant]
  · rw [hL, ← transferRepresentative_toLp, map_smul, hL, hEv]

/-- A modulus maximizer is a strictly positive eigenfunction of the
same continuous physical Wilson kernel. The proof uses the sharp Hilbert
operator norm, not a presumed pointwise normalization. -/
private theorem positive_modulus_ground {β top : ℝ} (hβ : 0 ≤ β) (htop : 0 < top)
    (hNorm : top = ‖A β‖) (f : C(Cfg, ℂ)) (hf0 : f ≠ 0)
    (hfInv : ∀ g U, f (sliceGauge g U) = f U)
    (hfEig : transferRepresentative β (sliceToLp f) = (top : ℂ) • f) :
    ∃ r : C(Cfg, ℝ), (∀ U, 0 < r U) ∧ (∀ g U, r (sliceGauge g U) = r U) ∧
      transferRepresentative β (sliceToLp (realSlice r)) = (top : ℂ) • realSlice r := by
  let r : C(Cfg, ℝ) := ⟨fun U => ‖f U‖, f.continuous.norm⟩
  let q : C(Cfg, ℂ) := realSlice r
  let g : C(Cfg, ℂ) := transferRepresentative β (sliceToLp q)
  let s : C(Cfg, ℂ) := (top : ℂ) • q
  have hR0 : r ≠ 0 := by
    intro he
    apply hf0
    apply ContinuousMap.ext
    intro x
    apply norm_eq_zero.mp
    exact congrArg (fun F : C(Cfg, ℝ) => F x) he
  have hRinv (k : Gg) (U : Cfg) : r (sliceGauge k U) = r U :=
    congrArg norm (hfInv k U)
  have hGRpos (U : Cfg) : 0 < (g U).re :=
    transferRepresentative_re_pos hβ r (fun U => norm_nonneg (f U)) hR0 U
  have hGR (U : Cfg) : ((g U).re : ℂ) = g U := by
    have hg : g U = ((∫ V, (vacuumKernel β (U,V)).re * r V ∂μs : ℝ) : ℂ) :=
      transferRepresentative_apply_real hβ r U
    rw [hg, Complex.ofReal_re]
  have hGnorm (U : Cfg) : ‖g U‖ = (g U).re := by
    conv_lhs => rw [← hGR U]
    exact (Complex.norm_real _).trans (Real.norm_of_nonneg (hGRpos U).le)
  have hQnorm (U : Cfg) : ‖q U‖ = ‖f U‖ := by
    change ‖(‖f U‖ : ℂ)‖ = _
    rw [Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
  have hSnorm (U : Cfg) : ‖s U‖ = top * ‖f U‖ := by
    change ‖((top : ℂ) • q) U‖ = _
    rw [ContinuousMap.smul_apply, norm_smul, Complex.norm_real, Real.norm_of_nonneg htop.le, hQnorm]
  have hTriangle (U : Cfg) : ‖s U‖ ≤ ‖g U‖ := by
    rw [hSnorm, hGnorm]
    have h := transferRep_norm_le_integral hβ f U
    rw [hfEig, ContinuousMap.smul_apply, norm_smul, Complex.norm_real, Real.norm_of_nonneg htop.le] at h
    have hg : (g U).re = ∫ V, (vacuumKernel β (U,V)).re * ‖f V‖ ∂μs := by
      have hi := transferRepresentative_apply_real hβ r U
      exact (congrArg Complex.re hi).trans (Complex.ofReal_re _)
    exact hg.symm ▸ h
  let w : H := ⟨sliceToLp q, sliceToLp_mem_gaugeFixed_of_invariant q fun k U =>
    congrArg Complex.ofReal (hRinv k U)⟩
  have hLpG : sliceToLp g = (A β w).1 := (transferRepresentative_toLp β w).symm
  have hBound : ‖sliceToLp g‖ ≤ ‖sliceToLp s‖ := by
    rw [hLpG, show s = (top : ℂ) • q from rfl, map_smul, norm_smul,
      Complex.norm_real, Real.norm_of_nonneg htop.le]
    change ‖A β w‖ ≤ top * ‖w‖
    rw [hNorm]
    exact (A β).le_opNorm w
  let d : Cfg → ℝ := fun U => ‖g U‖ ^ 2 - ‖s U‖ ^ 2
  have hDcont : Continuous d := (g.continuous.norm.pow 2).sub (s.continuous.norm.pow 2)
  have hDnn (U : Cfg) : 0 ≤ d U :=
    sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) (hTriangle U) _)
  have hDInt : ∫ U, d U ∂μs ≤ 0 := by
    change (∫ U, (‖g U‖ ^ 2 - ‖s U‖ ^ 2) ∂μs) ≤ 0
    have hIg : Integrable (fun U => ‖g U‖ ^ 2) μs := cfgContinuousIntegrable (g.continuous.norm.pow 2)
    have hIs : Integrable (fun U => ‖s U‖ ^ 2) μs := cfgContinuousIntegrable (s.continuous.norm.pow 2)
    rw [integral_sub hIg hIs, ← norm_sq_sliceToLp, ← norm_sq_sliceToLp]
    exact sub_nonpos.mpr (pow_le_pow_left₀ (norm_nonneg _) hBound _)
  have hDae : d =ᵐ[μs] 0 :=
    (integral_eq_zero_iff_of_nonneg hDnn (cfgContinuousIntegrable hDcont)).mp
      (le_antisymm hDInt (integral_nonneg hDnn))
  have hDz : d = 0 := (Continuous.ae_eq_iff_eq μs hDcont continuous_const).mp hDae
  have hNormPt (U : Cfg) : (g U).re = top * ‖f U‖ := by
    have he : ‖g U‖ ^ 2 = ‖s U‖ ^ 2 := sub_eq_zero.mp (congrFun hDz U)
    have hq := (mul_self_inj_of_nonneg (norm_nonneg (g U)) (norm_nonneg (s U))).mp
      (by simpa only [pow_two] using he)
    rwa [hGnorm, hSnorm] at hq
  refine ⟨r, fun U => ?_, hRinv, ?_⟩
  · rw [show r U = ‖f U‖ from rfl]
    exact pos_of_mul_pos_right ((hNormPt U) ▸ hGRpos U) htop.le
  · apply ContinuousMap.ext
    intro U
    change g U = s U
    rw [← hGR U, hNormPt, Complex.ofReal_mul]
    rfl

private theorem realGroundRatio_constant (β top : ℝ) (f g : C(Cfg, ℝ))
    (hgPos : ∀ U, 0 < g U)
    (hf : ∀ U, (∫ V, (vacuumKernel β (U,V)).re * f V ∂μs) = top * f U)
    (hg : ∀ U, (∫ V, (vacuumKernel β (U,V)).re * g V ∂μs) = top * g U) :
    ∃ c : ℝ, ∀ U, f U = c * g U := by
  let r : C(Cfg, ℝ) := ⟨fun U => f U / g U,
    f.continuous.div g.continuous (fun U => (hgPos U).ne')⟩
  have hr (U : Cfg) : r U * g U = f U := div_mul_cancel₀ (f U) (hgPos U).ne'
  obtain ⟨U, _, hmax⟩ := isCompact_univ.exists_isMaxOn
    (Set.univ_nonempty : (Set.univ : Set Cfg).Nonempty) r.continuous.continuousOn
  let w : Cfg → ℝ := fun V => (vacuumKernel β (U,V)).re * g V
  have hWcont : Continuous w := (continuous_vacuumKernel_re β U).mul g.continuous
  have hWpos (V : Cfg) : 0 < w V := mul_pos (vacuumKernel_pos β U V) (hgPos V)
  have hWint : ∫ V, w V ∂μs = top * g U := hg U
  have hWrInt : ∫ V, w V * r V ∂μs = top * f U := by
    calc
      _ = ∫ V, (vacuumKernel β (U,V)).re * f V ∂μs := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun V => by
          change (vacuumKernel β (U,V)).re * g V * r V = (vacuumKernel β (U,V)).re * f V
          rw [mul_assoc, mul_comm (g V), hr V]
      _ = _ := hf U
  let d : Cfg → ℝ := fun V => w V * (r U - r V)
  have hDcont : Continuous d := hWcont.mul (continuous_const.sub r.continuous)
  have hDnn (V : Cfg) : 0 ≤ d V :=
    mul_nonneg (hWpos V).le (sub_nonneg.mpr (hmax (Set.mem_univ V)))
  have hDint : ∫ V, d V ∂μs = 0 := by
    calc
      _ = ∫ V, (r U * w V - w V * r V) ∂μs := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun V => by show w V * (r U - r V) = _; ring
      _ = r U * (top * g U) - top * f U := by
        have hi₁ : Integrable (fun V => r U * w V) μs :=
          cfgContinuousIntegrable (continuous_const.mul hWcont)
        have hi₂ : Integrable (fun V => w V * r V) μs :=
          cfgContinuousIntegrable (hWcont.mul r.continuous)
        rw [integral_sub hi₁ hi₂, integral_const_mul, hWint, hWrInt]
      _ = 0 := by rw [← hr U]; ring
  have hDae := (integral_eq_zero_iff_of_nonneg hDnn (cfgContinuousIntegrable hDcont)).mp hDint
  have hd : d = 0 := (Continuous.ae_eq_iff_eq μs hDcont continuous_const).mp hDae
  refine ⟨r U, fun V => ?_⟩
  have hV : w V * (r U - r V) = 0 := congrFun hd V
  have he := sub_eq_zero.mp ((mul_eq_zero.mp hV).resolve_left (hWpos V).ne')
  rw [he, hr V]

private theorem realKernel_eigen_of_continuous_eigen {β top : ℝ} (hβ : 0 ≤ β)
    (L : ℂ →L[ℝ] ℝ) (f : C(Cfg, ℂ))
    (hf : transferRepresentative β (sliceToLp f) = (top : ℂ) • f) (U : Cfg) :
    (∫ V, (vacuumKernel β (U,V)).re * L (f V) ∂μs) = top * L (f U) := by
  have hKcont := (vacuumKernel β).continuous.comp (continuous_const.prodMk continuous_id :
    Continuous (fun V : Cfg => (U,V)))
  have hInt : Integrable (fun V => vacuumKernel β (U,V) * f V) μs :=
    cfgContinuousIntegrable (hKcont.mul f.continuous)
  calc
    _ = ∫ V, L (vacuumKernel β (U,V) * f V) ∂μs := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun V => by
        calc
          _ = L ((vacuumKernel β (U,V)).re • f V) := (L.map_smul _ _).symm
          _ = _ := congrArg L (congrArg (fun z : ℂ => z * f V) (vacuumKernel_real β U V))
    _ = L (transferRepresentative β (sliceToLp f) U) := by
      rw [L.integral_comp_comm hInt, transferRepresentative_apply hβ]
    _ = _ := by
      rw [hf, ContinuousMap.smul_apply]
      change L (top • f U) = _
      exact L.map_smul top (f U)

private theorem groundLine_of_continuous_eigen {β top : ℝ} (hβ : 0 ≤ β)
    (g : C(Cfg, ℝ)) (hgPos : ∀ U, 0 < g U)
    (hg : transferRepresentative β (sliceToLp (realSlice g)) = (top : ℂ) • realSlice g)
    (f : C(Cfg, ℂ)) (hf : transferRepresentative β (sliceToLp f) = (top : ℂ) • f) :
    ∃ z : ℂ, f = z • realSlice g := by
  let fr : C(Cfg, ℝ) := ⟨fun U => (f U).re, Complex.continuous_re.comp f.continuous⟩
  let fi : C(Cfg, ℝ) := ⟨fun U => (f U).im, Complex.continuous_im.comp f.continuous⟩
  have hg' (U : Cfg) : (∫ V, (vacuumKernel β (U,V)).re * g V ∂μs) = top * g U := by
    simpa only [Complex.reCLM_apply, realSlice_apply, Complex.ofReal_re] using
      realKernel_eigen_of_continuous_eigen hβ Complex.reCLM (realSlice g) hg U
  obtain ⟨a, ha⟩ := realGroundRatio_constant β top fr g hgPos
    (realKernel_eigen_of_continuous_eigen hβ Complex.reCLM f hf) hg'
  obtain ⟨b, hb⟩ := realGroundRatio_constant β top fi g hgPos
    (realKernel_eigen_of_continuous_eigen hβ Complex.imCLM f hf) hg'
  refine ⟨⟨a,b⟩, ?_⟩
  apply ContinuousMap.ext
  intro U
  simp only [ContinuousMap.smul_apply, smul_eq_mul, realSlice_apply]
  apply Complex.ext
  · simpa only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero] using (show (f U).re = a * g U from ha U)
  · simpa only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add] using (show (f U).im = b * g U from hb U)

/-- At fixed finite spatial volume the physical Wilson transfer has a
simple strictly positive top eigenstate. The phase is chosen by its real,
strictly positive continuous representative. -/
theorem exists_unique_positive_Wilson_ground {β : ℝ} (hβ : 0 ≤ β) :
    ∃ (ω : H) (r : C(Cfg, ℝ)),
      ‖ω‖ = 1 ∧ ω.1 = sliceToLp (realSlice r) ∧ (∀ U, 0 < r U) ∧
      A β ω = (‖A β‖ : ℂ) • ω ∧
      ∀ w : H, A β w = (‖A β‖ : ℂ) • w → ∃ z : ℂ, w = z • ω := by
  let top := ‖A β‖
  have hNZ := spatialPhysicalWilsonTransfer_ne_zero (S := S) (N := N) hβ
  have htop : 0 < top := by
    change 0 < ‖A β‖
    exact (norm_pos_iff (a := (A β : H →L[ℂ] H))).mpr hNZ
  have htopC : (top : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr htop.ne'
  obtain ⟨v, hv0, hv⟩ := exists_eigenvector_opNorm_of_positive_compact (A β)
    (spatialPhysicalWilsonTransfer_positive hβ) (spatialPhysicalWilsonTransfer_compact hβ) hNZ
  obtain ⟨f, hfInv, hfLp, hfEig⟩ := representative_of_physical_eigenvalue β htopC v hv
  have hf0 : f ≠ 0 := by
    intro hz
    apply hv0
    apply Subtype.ext
    simpa [hz] using hfLp.symm
  obtain ⟨r, hrpos, hrInv, hrEig⟩ :=
    positive_modulus_ground hβ htop rfl f hf0 hfInv hfEig
  let v₀ : H := ⟨sliceToLp (realSlice r),
    sliceToLp_mem_gaugeFixed_of_invariant _ fun g U => congrArg Complex.ofReal (hrInv g U)⟩
  have hv₀ : A β v₀ = (top : ℂ) • v₀ := by
    apply Subtype.ext
    change (A β v₀).1 = (top : ℂ) • sliceToLp (realSlice r)
    rw [transferRepresentative_toLp]
    change sliceToLp (transferRepresentative β (sliceToLp (realSlice r))) = _
    rw [hrEig, map_smul]
  have hv₀ne : v₀ ≠ 0 := by
    intro hz
    have hL : sliceToLp (realSlice r) = sliceToLp (0 : C(Cfg, ℂ)) := by
      have h : v₀.1 = (0 : L²) := congrArg (fun v : H => v.1) hz
      change sliceToLp (realSlice r) = 0 at h
      rw [map_zero]
      exact h
    have h : (r (1 : Cfg) : ℂ) = 0 :=
      congrArg (fun f : C(Cfg, ℂ) => f (1 : Cfg)) (sliceToLp_inj hL)
    exact (Complex.ofReal_ne_zero.mpr (hrpos (1 : Cfg)).ne') h
  let c := ‖v₀‖
  have hc : 0 < c := by
    change 0 < ‖v₀‖
    exact norm_pos_iff.mpr hv₀ne
  have hcC : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
  let ω : H := (c : ℂ)⁻¹ • v₀
  let p : C(Cfg, ℝ) := c⁻¹ • r
  refine ⟨ω,p,?_,?_,?_,?_,?_⟩
  · dsimp only [ω]
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hc.le, inv_mul_cancel₀ hc.ne']
  · have he : realSlice p = (c : ℂ)⁻¹ • realSlice r := by
      apply ContinuousMap.ext
      intro U
      change ((c⁻¹ * r U : ℝ) : ℂ) = (c : ℂ)⁻¹ * (r U : ℂ)
      rw [Complex.ofReal_mul, Complex.ofReal_inv]
    rw [he, map_smul]
    rfl
  · intro U
    change 0 < c⁻¹ * r U
    exact mul_pos (inv_pos.mpr hc) (hrpos U)
  · change A β ((c : ℂ)⁻¹ • v₀) = (top : ℂ) • ((c : ℂ)⁻¹ • v₀)
    rw [map_smul, hv₀, smul_smul, smul_smul, mul_comm]
  · intro w hw
    obtain ⟨g, _, hgLp, hgEig⟩ := representative_of_physical_eigenvalue β htopC w hw
    obtain ⟨z, hz⟩ := groundLine_of_continuous_eigen hβ r hrpos hrEig g hgEig
    have hwz : w = z • v₀ := by
      apply Subtype.ext
      change w.1 = z • sliceToLp (realSlice r)
      rw [← hgLp, hz, map_smul]
    refine ⟨z * (c : ℂ), ?_⟩
    change w = (z * (c : ℂ)) • ((c : ℂ)⁻¹ • v₀)
    rw [hwz, smul_smul, mul_assoc, mul_inv_cancel₀ hcC, mul_one]

private theorem compactPositive_gap_on_orthogonal {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (T : E →L[ℂ] E) (hP : T.IsPositive) (hC : IsCompactOperator T)
    (htop : 0 < ‖T‖) (ω : E) (hUnit : ‖ω‖ = 1) (hω : T ω = (‖T‖ : ℂ) • ω)
    (hLine : ∀ v, T v = (‖T‖ : ℂ) • v → ∃ z : ℂ, v = z • ω) :
    ∃ c : ℝ, 0 ≤ c ∧ c < ‖T‖ ∧ ∀ v, ⟪ω,v⟫_ℂ = 0 → ‖T v‖ ≤ c * ‖v‖ := by
  let W : Submodule ℂ E := (ℂ ∙ ω)ᗮ
  let R : W →L[ℂ] W := W.orthogonalProjectionOnto.comp (T.comp W.subtypeL)
  have hMem (v : W) : T v.1 ∈ W := by
    have hv := Submodule.mem_orthogonal_singleton_iff_inner_right.mp v.2
    apply Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
    calc
      _ = ⟪T ω,v.1⟫_ℂ := (hP.isSymmetric ω v.1).symm
      _ = 0 := by rw [hω, inner_smul_left, hv, mul_zero]
  have hR (v : W) : (R v).1 = T v.1 :=
    W.starProjection_eq_self_iff.mpr (hMem v)
  have hPos : R.IsPositive := hP.orthogonalProjectionOnto_comp W
  have hComp : IsCompactOperator R :=
    (hC.comp_clm W.subtypeL).clm_comp W.orthogonalProjectionOnto
  have hLe : ‖R‖ ≤ ‖T‖ := by
    apply R.opNorm_le_bound (norm_nonneg T)
    intro v
    change ‖(R v).1‖ ≤ ‖T‖ * ‖v.1‖
    rw [hR v]
    exact T.le_opNorm v.1
  have hLt : ‖R‖ < ‖T‖ := by
    refine lt_of_le_of_ne hLe fun he => ?_
    have hRn : R ≠ 0 := (norm_pos_iff (a := R)).mp (he ▸ htop)
    obtain ⟨u, hu0, hu⟩ := exists_eigenvector_opNorm_of_positive_compact R hPos hComp hRn
    rw [he] at hu
    have hw : T u.1 = (‖T‖ : ℂ) • u.1 :=
      (hR u).symm.trans (congrArg (fun x : W => x.1) hu)
    obtain ⟨z, hz⟩ := hLine u.1 hw
    have hOrth := Submodule.mem_orthogonal_singleton_iff_inner_right.mp u.2
    have hSelf : ⟪ω,ω⟫_ℂ = 1 := (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) ω).trans (by
      rw [hUnit]; norm_num)
    rw [hz, inner_smul_right, hSelf, mul_one] at hOrth
    apply hu0
    apply Subtype.ext
    change u.1 = 0
    rw [hz,hOrth,zero_smul]
  refine ⟨‖R‖, norm_nonneg R, hLt, fun v hv => ?_⟩
  let u : W := ⟨v, Submodule.mem_orthogonal_singleton_iff_inner_right.mpr hv⟩
  have h := R.le_opNorm u
  change ‖(R u).1‖ ≤ ‖R‖ * ‖v‖ at h
  rwa [hR u] at h

open Filter
open scoped Topology

private theorem normalizedPowers_tendsto_groundProjection {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (T : E →L[ℂ] E) (hP : T.IsPositive) (hC : IsCompactOperator T)
    (htop : 0 < ‖T‖) (ω : E) (hUnit : ‖ω‖ = 1) (hω : T ω = (‖T‖ : ℂ) • ω)
    (hLine : ∀ v, T v = (‖T‖ : ℂ) • v → ∃ z : ℂ, v = z • ω) :
    Tendsto (fun n : ℕ => (((‖T‖ : ℂ)⁻¹) • T) ^ n) atTop
      (𝓝 (ℂ ∙ ω).starProjection) := by
  let M : E →L[ℂ] E := ((‖T‖ : ℂ)⁻¹) • T
  let P : E →L[ℂ] E := (ℂ ∙ ω).starProjection
  let Z := M - P
  have ht : (‖T‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr htop.ne'
  have hMp (x : E) : M (P x) = P x := by
    change (‖T‖ : ℂ)⁻¹ • T ((ℂ ∙ ω).starProjection x) = (ℂ ∙ ω).starProjection x
    rw [Submodule.starProjection_unit_singleton ℂ hUnit, map_smul, hω]
    simp only [smul_smul]
    have h : (‖T‖ : ℂ)⁻¹ * (⟪ω, x⟫_ℂ * (‖T‖ : ℂ)) = ⟪ω,x⟫_ℂ := by
      field_simp
    rw [h]
  have hPm (x : E) : P (M x) = P x := by
    have hTx : ⟪ω,T x⟫_ℂ = (‖T‖ : ℂ) * ⟪ω,x⟫_ℂ := by
      calc
        _ = ⟪T ω,x⟫_ℂ := (hP.isSymmetric ω x).symm
        _ = _ := by
          have he : starRingEnd ℂ (‖T‖ : ℂ) = (‖T‖ : ℂ) := Complex.conj_ofReal ‖T‖
          rw [hω, inner_smul_left, he]
    change (ℂ ∙ ω).starProjection ((‖T‖ : ℂ)⁻¹ • T x) = (ℂ ∙ ω).starProjection x
    rw [Submodule.starProjection_unit_singleton ℂ hUnit, Submodule.starProjection_unit_singleton ℂ hUnit,
      inner_smul_right, hTx, ← mul_assoc, inv_mul_cancel₀ ht, one_mul]
  have hMP : M * P = P := ContinuousLinearMap.ext hMp
  have hPM : P * M = P := ContinuousLinearMap.ext hPm
  have hPP : P * P = P := (ℂ ∙ ω).isIdempotentElem_starProjection
  have hPZ : P * Z = 0 := by dsimp [Z]; rw [mul_sub,hPM,hPP,sub_self]
  have hZP : Z * P = 0 := by dsimp [Z]; rw [sub_mul,hMP,hPP,sub_self]
  have hDec : M = P + Z := by dsimp [Z]; abel
  obtain ⟨c, hc, hcLt, hCnorm⟩ := compactPositive_gap_on_orthogonal T hP hC htop ω hUnit hω hLine
  have hNormZ : ‖Z‖ ≤ c / ‖T‖ := by
    apply Z.opNorm_le_bound (div_nonneg hc htop.le)
    intro x
    let y := (ℂ ∙ ω)ᗮ.starProjection x
    have hym : y ∈ (ℂ ∙ ω)ᗮ := ((ℂ ∙ ω)ᗮ.orthogonalProjectionOnto x).2
    have hyn : ‖y‖ ≤ ‖x‖ := (ℂ ∙ ω)ᗮ.norm_starProjection_apply_le x
    have hQx : Z x = M y := by
      dsimp only [y]
      rw [Submodule.starProjection_orthogonal_val, map_sub, hMp]
      rfl
    have ha : ‖T y‖ ≤ c * ‖x‖ :=
      (hCnorm y (Submodule.mem_orthogonal_singleton_iff_inner_right.mp hym)).trans
        (mul_le_mul_of_nonneg_left hyn hc)
    calc
      _ = ‖T‖⁻¹ * ‖T y‖ := by
        rw [hQx]
        change ‖(‖T‖ : ℂ)⁻¹ • T y‖ = _
        rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg htop.le]
      _ ≤ ‖T‖⁻¹ * (c * ‖x‖) := mul_le_mul_of_nonneg_left ha (inv_nonneg.mpr htop.le)
      _ = (c / ‖T‖) * ‖x‖ := by rw [div_eq_mul_inv]; ring
  have hNormLt : ‖Z‖ < 1 := hNormZ.trans_lt ((div_lt_iff₀ htop).mpr (by simpa using hcLt))
  have hPow (n : ℕ) : M ^ (n + 1) = P + Z ^ (n + 1) := by
    induction n with
    | zero => simpa only [Nat.zero_add, pow_one] using hDec
    | succ n ih =>
      have hcross : Z ^ (n + 1) * P = 0 := by rw [pow_succ, mul_assoc, hZP, mul_zero]
      calc
        _ = (P + Z ^ (n + 1)) * (P + Z) := by nth_rewrite 1 [pow_succ]; rw [ih, hDec]
        _ = _ := by rw [add_mul, mul_add P, mul_add (Z ^ (n + 1)), hPP, hPZ, hcross,
            add_zero, zero_add, ← pow_succ]
  have hev : (fun n : ℕ => M ^ n) =ᶠ[atTop] fun n => P + Z ^ n :=
    eventually_atTop.mpr ⟨1, fun n hn => by
      obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      exact hPow k⟩
  have hz' := tendsto_pow_atTop_nhds_zero_of_norm_lt_one hNormLt
  have hp' : Tendsto (fun n : ℕ => P + Z ^ n) atTop (𝓝 P) := by
    simpa only [add_zero] using tendsto_const_nhds.add hz'
  exact hp'.congr' hev.symm

/-- The strictly positive continuous Wilson vacuum and the operator-norm
limit use the same unit physical eigenvector and the same normalization. -/
theorem exists_Wilson_positive_ground_operatorNorm_limit {β : ℝ} (hβ : 0 ≤ β) :
    ∃ (ω : H) (r : C(Cfg, ℝ)),
      ‖ω‖ = 1 ∧ ω.1 = sliceToLp (realSlice r) ∧ (∀ U, 0 < r U) ∧
      A β ω = (‖A β‖ : ℂ) • ω ∧
      Tendsto (fun n : ℕ => (((‖A β‖ : ℂ)⁻¹) • A β) ^ n) atTop
        (𝓝 (ℂ ∙ ω).starProjection) := by
  obtain ⟨ω,r,hNorm,hRep,hr,hEv,hLine⟩ :=
    exists_unique_positive_Wilson_ground (S := S) (N := N) hβ
  have htop : 0 < ‖A β‖ :=
    (norm_pos_iff (a := (A β : H →L[ℂ] H))).mpr (spatialPhysicalWilsonTransfer_ne_zero hβ)
  exact ⟨ω, r, hNorm, hRep, hr, hEv, normalizedPowers_tendsto_groundProjection (A β)
    (spatialPhysicalWilsonTransfer_positive hβ) (spatialPhysicalWilsonTransfer_compact hβ)
    htop ω hNorm hEv hLine⟩

/-- Normalized powers approach the true finite-volume one-dimensional
vacuum projection in operator norm. The spatial torus and coupling are
fixed throughout this limit. -/
theorem exists_Wilson_ground_operatorNorm_limit {β : ℝ} (hβ : 0 ≤ β) :
    ∃ ω : H, ‖ω‖ = 1 ∧ A β ω = (‖A β‖ : ℂ) • ω ∧
      Tendsto (fun n : ℕ => (((‖A β‖ : ℂ)⁻¹) • A β) ^ n) atTop
        (𝓝 (ℂ ∙ ω).starProjection) := by
  obtain ⟨ω,_,hNorm,_,_,hEv,hLine⟩ := exists_unique_positive_Wilson_ground (S := S) (N := N) hβ
  have htop : 0 < ‖A β‖ :=
    (norm_pos_iff (a := (A β : H →L[ℂ] H))).mpr (spatialPhysicalWilsonTransfer_ne_zero hβ)
  exact ⟨ω, hNorm, hEv, normalizedPowers_tendsto_groundProjection (A β)
    (spatialPhysicalWilsonTransfer_positive hβ) (spatialPhysicalWilsonTransfer_compact hβ)
    htop ω hNorm hEv hLine⟩

end
end TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTransfer.FixedSpatialVacuum
