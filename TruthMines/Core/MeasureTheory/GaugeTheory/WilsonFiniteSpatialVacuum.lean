module

public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonSlabKernel
public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonThermal.FixedBox
public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.DenseSpectrum
public import Mathlib.Analysis.InnerProductSpace.Positive

/-!
# The fixed-spatial-volume Wilson vacuum

Combines the simple top mode and Hopf spectral interval of
`WilsonThermal.FixedBox` with the strict pointwise positivity of the
continuous Wilson slab kernel to construct the unique normalized vacuum
together with its strictly positive continuous representative `r > 0`,
and derives geometric operator-norm convergence of normalized transfer
powers to the rank-one vacuum projection.

Reference: M. Lüscher, *Selected Topics in Lattice Field Theory*,
Les Houches 1988, p. 461, Eq. (2.16); E. Seiler, *Gauge Theories as a
Problem of Constructive Quantum Field Theory and Statistical Mechanics*,
Lecture Notes in Physics 159 (1982), Ch. 3. Neither spatial volume nor
lattice spacing varies.
-/

@[expose] public section

open MeasureTheory InnerProductSpace Filter Topology
open TruthMines.Core.OperatorTheory.OsterwalderSchrader
open scoped ENNReal InnerProductSpace

namespace TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTransfer.FixedSpatialVacuum

noncomputable section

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

/-- The jointly continuous complex vacuum kernel agrees pointwise with the
real projected Wilson kernel of `WilsonThermal`. -/
theorem vacuumKernel_eq_thermalKernel (β : ℝ) (U V : Cfg) :
    vacuumKernel β (U, V) = (WilsonThermal.kernel β U V : ℂ) := by
  rw [vacuumKernel_eq_ofReal_slab, WilsonThermal.kernel_complex]
  exact integral_complex_ofReal.symm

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


private theorem thermalTransfer_opNorm_eq_top
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (T : ThermalTransfer E) (i : T.Index)
    (hi : 0 < T.value i) (htop : ∀ j, T.value j ≤ T.value i) :
    ‖T.op‖ = T.value i := by
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ hi.le fun x => ?_
    exact T.norm_op_le x hi.le (fun j _ => htop j)
  · have h1 := T.op.le_opNorm (T.basis i)
    rw [T.eigen, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg hi.le, T.basis.orthonormal.1 i, mul_one, mul_one] at h1
    exact h1

private theorem thermalTransfer_eq_smul_of_eigen
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (T : ThermalTransfer E) (i : T.Index) {b : ℝ}
    (hi : 0 < T.value i) (hb : b ∈ Set.Ico 0 1)
    (hrest : ∀ j, j ≠ i → T.value j ≤ b * T.value i)
    (w : E) (hw : T.op w = (T.value i : ℂ) • w) :
    w = ⟪T.basis i, w⟫_ℂ • T.basis i := by
  classical
  have hZero (j : T.Index) (hne : j ≠ i) : ⟪T.basis j, w⟫_ℂ = 0 := by
    have hlt : T.value j < T.value i :=
      (hrest j hne).trans_lt (mul_lt_of_lt_one_left hi hb.2)
    have h1 : ⟪T.basis j, T.op w⟫_ℂ = (T.value i : ℂ) * ⟪T.basis j, w⟫_ℂ := by
      rw [hw, inner_smul_right]
    have h2 : ⟪T.basis j, T.op w⟫_ℂ = (T.value j : ℂ) * ⟪T.basis j, w⟫_ℂ := by
      have hsym : ⟪T.basis j, T.op w⟫_ℂ = ⟪T.op (T.basis j), w⟫_ℂ := by
        simpa only [pow_one] using (T.self_pow 1 (T.basis j) w).symm
      rw [hsym, T.eigen, inner_smul_left, Complex.conj_ofReal]
    have hsub : ((T.value i - T.value j : ℝ) : ℂ) * ⟪T.basis j, w⟫_ℂ = 0 := by
      push_cast
      linear_combination h1.symm.trans h2
    exact (mul_eq_zero.mp hsub).resolve_left
      (Complex.ofReal_ne_zero.mpr (sub_pos.mpr hlt).ne')
  have hRepr : HasSum (fun j => ⟪T.basis j, w⟫_ℂ • T.basis j) w := by
    simpa only [T.basis.repr_apply_apply] using T.basis.hasSum_repr w
  have hSingle : HasSum (fun j => ⟪T.basis j, w⟫_ℂ • T.basis j)
      (⟪T.basis i, w⟫_ℂ • T.basis i) := by
    refine (hasSum_ite_eq i (⟪T.basis i, w⟫_ℂ • T.basis i)).congr_fun fun j => ?_
    by_cases hji : j = i
    · subst hji; simp
    · simp [hji, hZero j hji]
  exact hRepr.unique hSingle

private theorem thermalTransfer_eigen_collinear
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (T : ThermalTransfer E) (i : T.Index) {b : ℝ}
    (hi : 0 < T.value i) (hb : b ∈ Set.Ico 0 1)
    (hrest : ∀ j, j ≠ i → T.value j ≤ b * T.value i)
    {ω w : E} (hω0 : ω ≠ 0) (hω : T.op ω = (T.value i : ℂ) • ω)
    (hw : T.op w = (T.value i : ℂ) • w) :
    ∃ z : ℂ, w = z • ω := by
  set α : ℂ := ⟪T.basis i, ω⟫_ℂ
  set γ : ℂ := ⟪T.basis i, w⟫_ℂ
  have hωLine : ω = α • T.basis i := thermalTransfer_eq_smul_of_eigen T i hi hb hrest ω hω
  have hwLine : w = γ • T.basis i := thermalTransfer_eq_smul_of_eigen T i hi hb hrest w hw
  have hα : α ≠ 0 := by
    intro h0
    rw [h0, zero_smul] at hωLine
    exact hω0 hωLine
  refine ⟨γ / α, ?_⟩
  rw [hwLine, hωLine, smul_smul, div_mul_cancel₀ _ hα]

private theorem thermalTransfer_opNorm_sub_groundProjection_le
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (T : ThermalTransfer E) (i : T.Index) {b : ℝ}
    (hi : 0 < T.value i) (hb : b ∈ Set.Ico 0 1)
    (hrest : ∀ j, j ≠ i → T.value j ≤ b * T.value i)
    (ω : E) (hNorm : ‖ω‖ = 1) (hω : T.op ω = (T.value i : ℂ) • ω) (n : ℕ) :
    ‖(((T.value i : ℂ)⁻¹) • T.op) ^ n - (ℂ ∙ ω).starProjection‖ ≤ b ^ n := by
  have htopC : (T.value i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hi.ne'
  let M : E →L[ℂ] E := ((T.value i : ℂ)⁻¹) • T.op
  let P : E →L[ℂ] E := (ℂ ∙ ω).starProjection
  set α : ℂ := ⟪T.basis i, ω⟫_ℂ
  have hωLine : ω = α • T.basis i :=
    thermalTransfer_eq_smul_of_eigen T i hi hb hrest ω hω
  have hα : α ≠ 0 := by
    intro h0
    rw [h0, zero_smul] at hωLine
    rw [hωLine, norm_zero] at hNorm
    norm_num at hNorm
  have hSpan : (ℂ ∙ ω) = (ℂ ∙ T.basis i) := by
    apply le_antisymm
    · rw [Submodule.span_singleton_le_iff_mem, hωLine]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
    · rw [Submodule.span_singleton_le_iff_mem]
      have hti : T.basis i = α⁻¹ • ω := by
        rw [hωLine, smul_smul, inv_mul_cancel₀ hα, one_smul]
      rw [hti]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
  have hSpec := T.vacuum_interval i (mul_nonneg hb.1 hi.le) hrest
  have hRestrNorm : ‖vacuumRestriction T.op (T.basis i)‖ ≤ b * T.value i :=
    (real_spectrum_subset_iff_norm_le _ (T.positive.orthogonalProjectionOnto_comp _)
      (mul_nonneg hb.1 hi.le)).mp hSpec
  have hOrthInv : ∀ y ∈ (ℂ ∙ ω)ᗮ, M y ∈ (ℂ ∙ ω)ᗮ := by
    intro y hy
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right] at hy ⊢
    dsimp only [M]
    have hsym : ⟪ω, T.op y⟫_ℂ = ⟪T.op ω, y⟫_ℂ := by
      simpa only [pow_one] using (T.self_pow 1 ω y).symm
    rw [smul_apply, inner_smul_right, hsym, hω, inner_smul_left, hy, mul_zero, mul_zero]
  have hOrthNorm : ∀ y ∈ (ℂ ∙ ω)ᗮ, ‖M y‖ ≤ b * ‖y‖ := by
    intro y hy
    have hy' : y ∈ vacuumOrthogonal (T.basis i) := by
      change y ∈ (ℂ ∙ T.basis i)ᗮ
      rwa [← hSpan]
    have hAy' : T.op y ∈ vacuumOrthogonal (T.basis i) := by
      have hMy := hOrthInv y hy
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right] at hMy
      change T.op y ∈ (ℂ ∙ T.basis i)ᗮ
      rw [← hSpan, Submodule.mem_orthogonal_singleton_iff_inner_right]
      dsimp only [M] at hMy
      rw [smul_apply, inner_smul_right] at hMy
      exact (mul_eq_zero.mp hMy).resolve_left (inv_ne_zero htopC)
    have hEqRestr : (vacuumRestriction T.op (T.basis i) ⟨y, hy'⟩ : E) = T.op y := by
      change ((vacuumOrthogonal (T.basis i)).starProjection (T.op y)) = T.op y
      exact Submodule.starProjection_eq_self_iff.mpr hAy'
    have hAyNorm : ‖T.op y‖ ≤ b * T.value i * ‖y‖ := by
      rw [← hEqRestr]
      exact ((vacuumRestriction T.op (T.basis i)).le_opNorm ⟨y, hy'⟩).trans
        (mul_le_mul_of_nonneg_right hRestrNorm (norm_nonneg _))
    dsimp only [M]
    rw [smul_apply, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hi.le]
    calc
      (T.value i)⁻¹ * ‖T.op y‖ ≤ (T.value i)⁻¹ * (b * T.value i * ‖y‖) :=
        mul_le_mul_of_nonneg_left hAyNorm (inv_nonneg.mpr hi.le)
      _ = b * ‖y‖ := by
        field_simp [hi.ne']
  have hOrthPow : ∀ (m : ℕ) (y : E), y ∈ (ℂ ∙ ω)ᗮ → ‖(M ^ m) y‖ ≤ b ^ m * ‖y‖ := by
    intro m
    induction m with
    | zero =>
      intro y _
      simp
    | succ m ih =>
      intro y hy
      rw [pow_succ', mul_apply_eq_comp, pow_succ']
      have hMy : (M ^ m) y ∈ (ℂ ∙ ω)ᗮ := by
        clear ih
        induction m with
        | zero => simpa using hy
        | succ m ihm =>
          rw [pow_succ', mul_apply_eq_comp]
          exact hOrthInv _ ihm
      calc
        ‖M ((M ^ m) y)‖ ≤ b * ‖(M ^ m) y‖ := hOrthNorm _ hMy
        _ ≤ b * (b ^ m * ‖y‖) := mul_le_mul_of_nonneg_left (ih y hy) hb.1
        _ = b * b ^ m * ‖y‖ := by rw [mul_assoc]
  have hMP : ∀ m : ℕ, (M ^ m) ω = ω := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', mul_apply_eq_comp, ih]
      dsimp only [M]
      rw [smul_apply, hω, smul_smul, inv_mul_cancel₀ htopC, one_smul]
  refine ContinuousLinearMap.opNorm_le_bound _ (pow_nonneg hb.1 n) fun x => ?_
  have hPxMem : P x ∈ (ℂ ∙ ω) := (ℂ ∙ ω).starProjection_apply_mem x
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hPxMem
  have hMPx : (M ^ n) (P x) = P x := by
    rw [← hc, map_smul, hMP n]
  have hSubOrth : x - P x ∈ (ℂ ∙ ω)ᗮ := Submodule.sub_starProjection_mem_orthogonal x
  have hDiff : ((M ^ n) - P) x = (M ^ n) (x - P x) := by
    simp only [sub_apply, map_sub, hMPx]
  have hNormSub : ‖x - P x‖ ≤ ‖x‖ := by
    have hEq : x - P x = (ℂ ∙ ω)ᗮ.starProjection x := by
      have hSum := Submodule.starProjection_add_starProjection_orthogonal (K := (ℂ ∙ ω)) x
      exact (eq_sub_of_add_eq' hSum).symm
    rw [hEq]
    exact Submodule.norm_starProjection_apply_le _ x
  rw [hDiff]
  exact (hOrthPow n (x - P x) hSubOrth).trans
    (mul_le_mul_of_nonneg_left hNormSub (pow_nonneg hb.1 n))

/-- The operator norm of the physical Wilson transfer equals the top
eigenvalue selected by `WilsonThermal.exists_wilson_vacuum`. -/
theorem opNorm_spatialPhysicalWilsonTransfer_eq_top {β : ℝ} (hβ : 0 ≤ β) :
    ‖A β‖ = (WilsonThermal.transfer N S hβ).value
      (WilsonThermal.exists_wilson_vacuum N S hβ).choose := by
  obtain ⟨hi, htop, _⟩ := (WilsonThermal.exists_wilson_vacuum N S hβ).choose_spec
  rw [← WilsonThermal.op_eq N S hβ]
  exact thermalTransfer_opNorm_eq_top (WilsonThermal.transfer N S hβ)
    (WilsonThermal.exists_wilson_vacuum N S hβ).choose hi htop

/-- At fixed finite spatial volume the physical Wilson transfer has a
simple strictly positive top eigenstate. The phase is chosen by its real,
strictly positive continuous representative. -/
theorem exists_unique_positive_Wilson_ground {β : ℝ} (hβ : 0 ≤ β) :
    ∃ (ω : H) (r : C(Cfg, ℝ)),
      ‖ω‖ = 1 ∧ ω.1 = sliceToLp (realSlice r) ∧ (∀ U, 0 < r U) ∧
      A β ω = (‖A β‖ : ℂ) • ω ∧
      ∀ w : H, A β w = (‖A β‖ : ℂ) • w → ∃ z : ℂ, w = z • ω := by
  obtain ⟨i, hi, htop, hrest⟩ := WilsonThermal.exists_wilson_vacuum N S hβ
  have hop : (WilsonThermal.transfer N S hβ).op = A β := WilsonThermal.op_eq N S hβ
  have hNormEq : ‖A β‖ = (WilsonThermal.transfer N S hβ).value i := by
    rw [← hop]
    exact thermalTransfer_opNorm_eq_top (WilsonThermal.transfer N S hβ) i hi htop
  have htopPos : 0 < ‖A β‖ := hNormEq.symm ▸ hi
  have htopC : (‖A β‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr htopPos.ne'
  have hb := WilsonThermal.hopfRatio_mem S hβ
  have hvEig : A β ((WilsonThermal.transfer N S hβ).basis i) =
      (‖A β‖ : ℂ) • (WilsonThermal.transfer N S hβ).basis i := by
    rw [hNormEq, ← hop]
    exact (WilsonThermal.transfer N S hβ).eigen i
  have hv0 : (WilsonThermal.transfer N S hβ).basis i ≠ 0 := by
    intro h0
    have h1 := (WilsonThermal.transfer N S hβ).basis.orthonormal.1 i
    rw [h0, norm_zero] at h1
    norm_num at h1
  obtain ⟨f, hfInv, hfLp, hfEig⟩ :=
    representative_of_physical_eigenvalue β htopC ((WilsonThermal.transfer N S hβ).basis i) hvEig
  have hf0 : f ≠ 0 := by
    intro hz
    apply hv0
    apply Subtype.ext
    simpa [hz] using hfLp.symm
  obtain ⟨r, hrpos, hrInv, hrEig⟩ :=
    positive_modulus_ground hβ htopPos rfl f hf0 hfInv hfEig
  let v₀ : H := ⟨sliceToLp (realSlice r),
    sliceToLp_mem_gaugeFixed_of_invariant _ fun g U => congrArg Complex.ofReal (hrInv g U)⟩
  have hv₀ : A β v₀ = (‖A β‖ : ℂ) • v₀ := by
    apply Subtype.ext
    change (A β v₀).1 = (‖A β‖ : ℂ) • sliceToLp (realSlice r)
    rw [transferRepresentative_toLp]
    change sliceToLp (transferRepresentative β (sliceToLp (realSlice r))) = _
    rw [hrEig, map_smul]
  have hv₀ne : v₀ ≠ 0 := by
    intro hz
    have h0 : realSlice r = 0 := sliceToLp_inj (congrArg Subtype.val hz)
    have hU : r (fun _ => 1) = 0 := by
      have hc := congrFun (congrArg DFunLike.coe h0) (fun _ => 1)
      exact Complex.ofReal_eq_zero.mp hc
    exact (hrpos (fun _ => 1)).ne' hU
  let c : ℝ := ‖v₀‖⁻¹
  have hc : 0 < c := inv_pos.mpr (norm_pos_iff.mpr hv₀ne)
  let ω : H := (c : ℂ) • v₀
  let r' : C(Cfg, ℝ) := c • r
  have hωNorm : ‖ω‖ = 1 := by
    dsimp only [ω, c]
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg v₀)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv₀ne)]
  have hωRep : ω.1 = sliceToLp (realSlice r') := by
    have hreal : realSlice r' = (c : ℂ) • realSlice r := by
      ext U
      change ((c * r U : ℝ) : ℂ) = (c : ℂ) * (r U : ℂ)
      exact Complex.ofReal_mul c (r U)
    rw [hreal, map_smul]
    rfl
  have hr'pos (U : Cfg) : 0 < r' U := mul_pos hc (hrpos U)
  have hωEig : A β ω = (‖A β‖ : ℂ) • ω := by
    dsimp only [ω]
    rw [map_smul, hv₀, smul_comm]
  have hω0 : ω ≠ 0 := fun h0 => by rw [h0, norm_zero] at hωNorm; norm_num at hωNorm
  refine ⟨ω, r', hωNorm, hωRep, hr'pos, hωEig, fun w hw => ?_⟩
  clear_value ω
  have hωT : (WilsonThermal.transfer N S hβ).op ω =
      ((WilsonThermal.transfer N S hβ).value i : ℂ) • ω := by
    rw [hop, ← hNormEq]; exact hωEig
  have hwT : (WilsonThermal.transfer N S hβ).op w =
      ((WilsonThermal.transfer N S hβ).value i : ℂ) • w := by
    rw [hop, ← hNormEq]; exact hw
  exact thermalTransfer_eigen_collinear (WilsonThermal.transfer N S hβ) i hi hb hrest hω0 hωT hwT

/-- Quantitative geometric operator-norm convergence of normalized
physical Wilson transfer powers to the rank-one vacuum projection,
with the explicit `WilsonThermal.hopfRatio` rate `tanh(β * |E_spatial|)`. -/
theorem opNorm_normalizedTransfer_sub_groundProjection_le {β : ℝ} (hβ : 0 ≤ β)
    (ω : H) (hNorm : ‖ω‖ = 1) (hω : A β ω = (‖A β‖ : ℂ) • ω) (n : ℕ) :
    ‖(((‖A β‖ : ℂ)⁻¹) • A β) ^ n - (ℂ ∙ ω).starProjection‖ ≤
      WilsonThermal.hopfRatio S β ^ n := by
  obtain ⟨i, hi, htop, hrest⟩ := WilsonThermal.exists_wilson_vacuum N S hβ
  have hop : (WilsonThermal.transfer N S hβ).op = A β := WilsonThermal.op_eq N S hβ
  have hNormEq : ‖A β‖ = (WilsonThermal.transfer N S hβ).value i := by
    rw [← hop]
    exact thermalTransfer_opNorm_eq_top (WilsonThermal.transfer N S hβ) i hi htop
  have hωT : (WilsonThermal.transfer N S hβ).op ω =
      ((WilsonThermal.transfer N S hβ).value i : ℂ) • ω := by
    rw [hop, ← hNormEq]
    exact hω
  have hRes := thermalTransfer_opNorm_sub_groundProjection_le
    (WilsonThermal.transfer N S hβ) i hi (WilsonThermal.hopfRatio_mem S hβ) hrest ω hNorm hωT n
  simpa only [hop, ← hNormEq] using hRes

/-- The strictly positive continuous Wilson vacuum and the operator-norm
limit use the same unit physical eigenvector and the same normalization. -/
theorem exists_Wilson_positive_ground_operatorNorm_limit {β : ℝ} (hβ : 0 ≤ β) :
    ∃ (ω : H) (r : C(Cfg, ℝ)),
      ‖ω‖ = 1 ∧ ω.1 = sliceToLp (realSlice r) ∧ (∀ U, 0 < r U) ∧
      A β ω = (‖A β‖ : ℂ) • ω ∧
      Tendsto (fun n : ℕ => (((‖A β‖ : ℂ)⁻¹) • A β) ^ n) atTop
        (𝓝 (ℂ ∙ ω).starProjection) := by
  obtain ⟨ω, r, hNorm, hRep, hrpos, hω, _⟩ := exists_unique_positive_Wilson_ground (S := S) (N := N) hβ
  refine ⟨ω, r, hNorm, hRep, hrpos, hω, ?_⟩
  have hb := WilsonThermal.hopfRatio_mem S hβ
  exact (@tendsto_iff_norm_sub_tendsto_zero ℕ (H →L[ℂ] H) _ _ _ _).mpr <|
    squeeze_zero (fun _ => @norm_nonneg (H →L[ℂ] H) _ _)
      (opNorm_normalizedTransfer_sub_groundProjection_le hβ ω hNorm hω)
      (tendsto_pow_atTop_nhds_zero_of_lt_one hb.1 hb.2)

end
end TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTransfer.FixedSpatialVacuum
