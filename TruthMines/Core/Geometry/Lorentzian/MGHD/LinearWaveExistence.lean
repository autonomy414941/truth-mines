module

public import TruthMines.Core.Analysis.HyperbolicPDE.Quasilinear.WaveCauchy
public import TruthMines.Core.Geometry.Lorentzian.MGHD.HyperboloidCorollaries

/-!
# Dummy-shift reduction and jet-convergence helpers for harmonic coordinates

Provides the shared coordinate shifts, dummy-shift quasilinear wave system,
two-sided constancy lemmas, and parameter-continuity helpers used by
`HarmonicMatching.lean` to construct perturbed harmonic coordinates via
`WaveEvolution.construction_exists`:
* `timeShift` and `timeReflect` (with `chartJet_timeReflect`).
* `shiftedPrincipal` and `shiftedSource` for the dummy-shift system
  `g^{αβ}(t - z, x) ∂_α ∂_β v = B^γ(t - z, x) ∂_γ v`, `g^{αβ}(t - z, x) ∂_α ∂_β z = 0`.
* `dummy_shift_constant` and `dummy_shift_constant_neg`.
* `jetClose_pad_small` and `tendsto_iteratedFDeriv_of_contDiffOn_prod`.
* `timeShift_initialSlice_zero` and `linear_wave_of_shifted_eq`.
-/

@[expose] public section
set_option autoImplicit false

open Set Filter
open scoped Matrix Matrix.Norms.Operator ContDiff Topology BigOperators

namespace TruthMines.Core.Geometry.Lorentzian.MGHD

open TruthMines.Core.Analysis.HyperbolicPDE.Quasilinear (chartJet chartJet_comm)

noncomputable section

open Analysis.HyperbolicPDE.Quasilinear
open Analysis.HyperbolicPDE.Quasilinear.WaveEvolution (StateIndex splitChart)

/-- Shift a spacetime point in its time coordinate: `(t, x̄) ↦ (t - s, x̄)`. -/
def timeShift (y : Vec4) (s : ℝ) : Vec4 := y - s • EuclideanSpace.single 0 1

theorem timeShift_contDiff : ContDiff ℝ ∞ (fun p : Vec4 × ℝ => timeShift p.1 p.2) :=
  contDiff_fst.sub (contDiff_snd.smul contDiff_const)

theorem timeShift_zero (y : Vec4) : timeShift y 0 = y := by
  simp [timeShift]

theorem timeShift_timeShift (y : Vec4) (s t : ℝ) :
    timeShift (timeShift y s) t = timeShift y (s + t) := by
  simp [timeShift, sub_sub, add_smul]

/-- Time reflection `(t, x̄) ↦ (-t, x̄)` on `Vec4`. -/
def timeReflect (y : Vec4) : Vec4 := splitChart.symm ((-y 0), (splitChart y).2)

private theorem spacePart_contDiff' : ContDiff ℝ ∞ (fun _y => (splitChart _y).2) :=
  (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toContinuousLinearMap.contDiff.comp
    (contDiff_pi.2 fun i => (EuclideanSpace.proj i.succ : Vec4 →L[ℝ] ℝ).contDiff)

theorem timeReflect_contDiff : ContDiff ℝ ∞ timeReflect :=
  splitChart.symm.contDiff.comp (((EuclideanSpace.proj (0 : Fin 4) : Vec4 →L[ℝ] ℝ).contDiff.neg).prodMk
    spacePart_contDiff')

theorem timeReflect_splitChart_symm (t : ℝ) (x : Vec3) : timeReflect (splitChart.symm (t, x)) = splitChart.symm ((-t), x) := by
  unfold timeReflect
  have ht : (splitChart.symm (t, x)) 0 = t := by
    have := congrArg Prod.fst (splitChart.apply_symm_apply (t, x))
    rwa [WaveEvolution.split_time] at this
  have hx : (splitChart (splitChart.symm (t, x))).2 = x :=
    congrArg Prod.snd (splitChart.apply_symm_apply (t, x))
  rw [ht, hx]

theorem chartJet_timeReflect {f : Vec4 → ℝ} {y : Vec4} (hf : DifferentiableAt ℝ f (timeReflect y))
    (a : Fin 4) :
    chartJet (f ∘ timeReflect) y a =
      (if a = 0 then (-1 : ℝ) else 1) * chartJet f (timeReflect y) a := by
  let L : Vec4 →L[ℝ] Vec4 :=
    { toFun := timeReflect
      map_add' := fun u v => by
        apply splitChart.injective
        simp only [timeReflect, map_add, splitChart.apply_symm_apply]
        apply Prod.ext
        · simp ; ring
        · simp
      map_smul' := fun c u => by
        apply splitChart.injective
        simp only [timeReflect, map_smul, splitChart.apply_symm_apply, RingHom.id_apply]
        apply Prod.ext
        · simp 
        · simp
      cont := timeReflect_contDiff.continuous }
  have hcomp := (hf.hasFDerivAt.comp y L.hasFDerivAt).fderiv
  have hsingle : L (EuclideanSpace.single a 1) =
      (if a = 0 then (-1 : ℝ) else 1) • EuclideanSpace.single a 1 := by
    apply splitChart.injective
    cases a using Fin.cases with
    | zero =>
      simp only [L, timeReflect, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
        splitChart.apply_symm_apply, ↓reduceIte, neg_one_smul, map_neg, EuclideanSpace.single]
      apply Prod.ext
      · simp 
      · ext i; simp 
    | succ i =>
      simp only [L, timeReflect, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
        splitChart.apply_symm_apply, Fin.succ_ne_zero, ↓reduceIte, one_smul]
      apply Prod.ext
      · simp [EuclideanSpace.single]
      · simp
  have := congrArg (fun T => T (EuclideanSpace.single a 1)) hcomp
  unfold chartJet
  by_cases ha : a = 0
  · subst ha
    have hs0 : L (EuclideanSpace.single 0 1) = -EuclideanSpace.single 0 1 := by simpa using hsingle
    simp only [↓reduceIte, neg_one_mul]
    rw [show fderiv ℝ (f ∘ timeReflect) y (EuclideanSpace.single 0 1) = fderiv ℝ f (timeReflect y) (L (EuclideanSpace.single 0 1)) from by simpa [ContinuousLinearMap.comp_apply] using this, hs0, map_neg]
  · have hsi : L (EuclideanSpace.single a 1) = EuclideanSpace.single a 1 := by simpa [ha] using hsingle
    simp only [ha, ↓reduceIte, one_mul]
    rw [show fderiv ℝ (f ∘ timeReflect) y (EuclideanSpace.single a 1) = fderiv ℝ f (timeReflect y) (L (EuclideanSpace.single a 1)) from by simpa [ContinuousLinearMap.comp_apply] using this, hsi]

/-- Conjugation of a `4 × 4` matrix by `diag(-1, 1, 1, 1)`. -/
def timeReflectMat (A : Matrix (Fin 4) (Fin 4) ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  fun a b => (if a = 0 then (-1 : ℝ) else 1) * (if b = 0 then (-1 : ℝ) else 1) * A a b

/-- The shifted inverse-metric principal matrix for the `m + 1`-component
dummy-shift wave system (last component is the dummy shift `z`). -/
def shiftedPrincipal (m : ℕ) (gInv : Vec4 → Matrix (Fin 4) (Fin 4) ℝ) :
    Principal (m + 1) :=
  fun q => gInv (timeShift q.1 (q.2 (Fin.last m)))

/-- The shifted first-order forcing for the `m + 1`-component dummy-shift wave
system (zero forcing on the dummy shift component `z`). -/
def shiftedSource (m : ℕ) (B : Vec4 → Fin 4 → ℝ) : Source (m + 1) :=
  fun q => WithLp.toLp 2 fun k =>
    if k = Fin.last m then 0
    else ∑ a : Fin 4, B (timeShift q.1 (q.2.1 (Fin.last m))) a * q.2.2 a k

/-- If `z₀ = ε, z₁ = 0` on `{t = 0}`, then the dummy component `z` equals `ε`
identically on the forward cone `{t ∈ [0, T], ‖x̄‖² < (r₀ - 2 t)²}`. -/
theorem dummy_shift_constant
    {m : ℕ} {gInv : Vec4 → Matrix (Fin 4) (Fin 4) ℝ}
    {B : Vec4 → Fin 4 → ℝ}
    {U : Set Vec4}
    {r₀ T R ε : ℝ} (hT0 : 0 ≤ T) (hTr : T < r₀ / 2) (hRr : r₀ < R)
    {D : Set Vec4} (oD : IsOpen D)
    {w : Vec4 → EuclideanSpace ℝ (Fin (m + 1))}
    (hbig : ∀ t ∈ Icc 0 T, ∀ x : Vec3, (∀ j : Fin 3, x j ∈ Icc (-R) R) → splitChart.symm (t, x) ∈ D)
    (hw_sm : ContDiffOn ℝ ∞ w D)
    (hshift_U : ∀ y ∈ D, timeShift y (w y (Fin.last m)) ∈ U)
    (hg_sm : ∀ a b, ContDiffOn ℝ ∞ (fun y => gInv y a b) U)
    (hg_sym : ∀ y ∈ U, (gInv y).IsSymm)
    (hg_close : ∀ y ∈ U, ∀ a b : Fin 4, |gInv y a b - minkowskiMat a b| ≤ 1 / 64)
    (heq : ∀ y ∈ D, WaveEquation (shiftedPrincipal m gInv) (shiftedSource m B) w y)
    (hinit : ∀ x : Vec3, (∑ i : Fin 3, (x i) ^ 2) ≤ r₀ ^ 2 →
      w (splitChart.symm (0, x)) (Fin.last m) = ε ∧
      chartJet (fun y => w y (Fin.last m)) (splitChart.symm (0, x)) 0 = 0) :
    ∀ t ∈ Icc 0 T, ∀ x : Vec3, (∑ i : Fin 3, (x i) ^ 2) < (r₀ - 2 * t) ^ 2 →
      w (splitChart.symm (t, x)) (Fin.last m) = ε := by
  let z (y : Vec4) : ℝ := w y (Fin.last m) - ε
  let A (y : Vec4) : Matrix (Fin 4) (Fin 4) ℝ := gInv (timeShift y (w y (Fin.last m)))
  have hshift_sm : ContDiffOn ℝ 1 (fun y => timeShift y (w y (Fin.last m))) D :=
    (timeShift_contDiff.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).comp_contDiffOn
      (contDiffOn_id.prodMk
        (((EuclideanSpace.proj (Fin.last m) : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ).contDiff.comp_contDiffOn hw_sm).of_le
          (by simp : (1 : WithTop ℕ∞) ≤ ∞)))
  have hA_sm (a b : Fin 4) : ContDiffOn ℝ 1 (fun y => A y a b) D :=
    ((hg_sm a b).of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).comp hshift_sm hshift_U
  have hz_sm : ContDiffOn ℝ 2 z D :=
    (((EuclideanSpace.proj (Fin.last m) : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ).contDiff.comp_contDiffOn hw_sm).of_le
      (by simp : (2 : WithTop ℕ∞) ≤ ∞)).sub contDiffOn_const
  have hz_wave : ∀ y ∈ D, ∑ a : Fin 4, ∑ b : Fin 4,
      A y a b * chartJet ((fun _pd_y => chartJet z _pd_y b)) y a = 0 := by
    intro y hy
    have he := heq y hy (Fin.last m)
    simp only [principalValue, shiftedSource, WithLp.ofLp_toLp, ↓reduceIte,
      shiftedPrincipal] at he
    have hd_eq (b : Fin 4) : (fun _pd_y => chartJet z _pd_y b) =ᶠ[𝓝 y]
        fun s => chartJet (fun r => w r (Fin.last m)) s b := by
      filter_upwards [oD.mem_nhds hy] with s hs
      have hd : DifferentiableAt ℝ (fun r => w r (Fin.last m)) s :=
        (((EuclideanSpace.proj (Fin.last m) : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ).contDiff.comp_contDiffOn
          hw_sm).contDiffAt (oD.mem_nhds hs)).differentiableAt (by simp)
      have hfd : fderiv ℝ (fun r => (w r).ofLp (Fin.last m) - ε) s =
          fderiv ℝ (fun r => (w r).ofLp (Fin.last m)) s :=
        (hd.hasFDerivAt.sub_const ε).fderiv
      change fderiv ℝ (fun r => w r (Fin.last m) - ε) s (EuclideanSpace.single b 1) =
        fderiv ℝ (fun r => w r (Fin.last m)) s (EuclideanSpace.single b 1)
      exact congrArg (fun L => L (EuclideanSpace.single b 1)) hfd
    have h2 (a b : Fin 4) : chartJet ((fun _pd_y => chartJet z _pd_y b)) y a =
        chartJet (fun s => chartJet (fun r => w r (Fin.last m)) s b) y a := by
      change fderiv ℝ ((fun _pd_y => chartJet z _pd_y b)) y (EuclideanSpace.single a 1) = _
      rw [(hd_eq b).fderiv_eq]; rfl
    simpa [A, h2] using he
  have hres := linear_wave_zero_on_cone oD hT0 hTr hRr hbig hA_sm
    (fun y hy => hg_sym _ (hshift_U y hy)) (fun y hy => hg_close _ (hshift_U y hy))
    hz_sm hz_wave (fun x hx => by
      obtain ⟨h0, hd0⟩ := hinit x hx
      refine ⟨sub_eq_zero.2 h0, ?_⟩
      have hmem : splitChart.symm (0, x) ∈ D := by
        refine hbig 0 ⟨le_rfl, hT0⟩ x fun j => ?_
        have h1 : (x j) ^ 2 ≤ ∑ i : Fin 3, (x i) ^ 2 :=
          Finset.single_le_sum (fun i _ => sq_nonneg (x i)) (Finset.mem_univ j)
        have h2 : (x j) ^ 2 < R ^ 2 := by nlinarith
        exact abs_le.1 (by nlinarith [sq_abs (x j), abs_nonneg (x j)])
      have hd : DifferentiableAt ℝ (fun r => w r (Fin.last m)) (splitChart.symm (0, x)) :=
        (((EuclideanSpace.proj (Fin.last m) : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ).contDiff.comp_contDiffOn
          hw_sm).contDiffAt (oD.mem_nhds hmem)).differentiableAt (by simp)
      have hfd : fderiv ℝ (fun r => (w r).ofLp (Fin.last m) - ε) (splitChart.symm (0, x)) =
          fderiv ℝ (fun r => (w r).ofLp (Fin.last m)) (splitChart.symm (0, x)) :=
        (hd.hasFDerivAt.sub_const ε).fderiv
      change fderiv ℝ (fun r => w r (Fin.last m) - ε) (splitChart.symm (0, x)) (EuclideanSpace.single 0 1) = 0
      rw [hfd]; exact hd0)
  intro t ht x hlt
  exact sub_eq_zero.1 (hres t ht x hlt)

/-- Backward-in-time dual of `dummy_shift_constant`, obtained by time reflection. -/
theorem dummy_shift_constant_neg
    {m : ℕ} {gInv : Vec4 → Matrix (Fin 4) (Fin 4) ℝ}
    {B : Vec4 → Fin 4 → ℝ}
    {U : Set Vec4}
    {r₀ T R ε : ℝ} (hT0 : 0 ≤ T) (hTr : T < r₀ / 2) (hRr : r₀ < R)
    {D : Set Vec4} (oD : IsOpen D)
    {w : Vec4 → EuclideanSpace ℝ (Fin (m + 1))}
    (hbig : ∀ t ∈ Icc (-T) 0, ∀ x : Vec3, (∀ j : Fin 3, x j ∈ Icc (-R) R) → splitChart.symm (t, x) ∈ D)
    (hw_sm : ContDiffOn ℝ ∞ w D)
    (hshift_U : ∀ y ∈ D, timeShift y (w y (Fin.last m)) ∈ U)
    (hg_sm : ∀ a b, ContDiffOn ℝ ∞ (fun y => gInv y a b) U)
    (hg_sym : ∀ y ∈ U, (gInv y).IsSymm)
    (hg_close : ∀ y ∈ U, ∀ a b : Fin 4, |gInv y a b - minkowskiMat a b| ≤ 1 / 64)
    (heq : ∀ y ∈ D, WaveEquation (shiftedPrincipal m gInv) (shiftedSource m B) w y)
    (hinit : ∀ x : Vec3, (∑ i : Fin 3, (x i) ^ 2) ≤ r₀ ^ 2 →
      w (splitChart.symm (0, x)) (Fin.last m) = ε ∧
      chartJet (fun y => w y (Fin.last m)) (splitChart.symm (0, x)) 0 = 0) :
    ∀ t ∈ Icc (-T) 0, ∀ x : Vec3, (∑ i : Fin 3, (x i) ^ 2) < (r₀ + 2 * t) ^ 2 →
      w (splitChart.symm (t, x)) (Fin.last m) = ε := by
  let D' : Set Vec4 := timeReflect ⁻¹' D
  let z (y : Vec4) : ℝ := w y (Fin.last m) - ε
  let z' : Vec4 → ℝ := z ∘ timeReflect
  let A (y : Vec4) : Matrix (Fin 4) (Fin 4) ℝ := gInv (timeShift y (w y (Fin.last m)))
  let A' (y : Vec4) : Matrix (Fin 4) (Fin 4) ℝ := timeReflectMat (A (timeReflect y))
  have oD' : IsOpen D' := oD.preimage timeReflect_contDiff.continuous
  have hshift_sm : ContDiffOn ℝ 1 (fun y => timeShift y (w y (Fin.last m))) D :=
    (timeShift_contDiff.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).comp_contDiffOn
      (contDiffOn_id.prodMk
        (((EuclideanSpace.proj (Fin.last m) : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ).contDiff.comp_contDiffOn hw_sm).of_le
          (by simp : (1 : WithTop ℕ∞) ≤ ∞)))
  have hA_sm (a b : Fin 4) : ContDiffOn ℝ 1 (fun y => A y a b) D :=
    ((hg_sm a b).of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).comp hshift_sm hshift_U
  have hA'_sm (a b : Fin 4) : ContDiffOn ℝ 1 (fun y => A' y a b) D' := by
    have hcomp : ContDiffOn ℝ 1 (fun y => A (timeReflect y) a b) D' :=
      (hA_sm a b).comp (timeReflect_contDiff.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).contDiffOn fun _ hy => hy
    have hmul : ContDiffOn ℝ 1 (fun y => (if a = 0 then (-1 : ℝ) else 1) * (if b = 0 then (-1 : ℝ) else 1) * A (timeReflect y) a b) D' :=
      (contDiffOn_const (c := (if a = 0 then (-1 : ℝ) else 1) * (if b = 0 then (-1 : ℝ) else 1))).mul hcomp
    exact hmul
  have hz_sm : ContDiffOn ℝ 2 z D :=
    (((EuclideanSpace.proj (Fin.last m) : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ).contDiff.comp_contDiffOn hw_sm).of_le
      (by simp : (2 : WithTop ℕ∞) ≤ ∞)).sub contDiffOn_const
  have hz'_sm : ContDiffOn ℝ 2 z' D' :=
    hz_sm.comp (timeReflect_contDiff.of_le (by simp : (2 : WithTop ℕ∞) ≤ ∞)).contDiffOn fun _ hy => hy
  have hz'_wave : ∀ y ∈ D', ∑ a : Fin 4, ∑ b : Fin 4,
      A' y a b * chartJet ((fun _pd_y => chartJet z' _pd_y b)) y a = 0 := by
    intro y hy
    have hd_ev (b : Fin 4) : (fun _pd_y => chartJet z' _pd_y b) =ᶠ[𝓝 y]
        fun s => (if b = 0 then (-1 : ℝ) else 1) * chartJet z (timeReflect s) b := by
      filter_upwards [oD'.mem_nhds hy] with s hs
      have hd := (hz_sm.contDiffAt (oD.mem_nhds hs)).differentiableAt (by simp)
      exact chartJet_timeReflect hd b
    have h2 (a b : Fin 4) : chartJet ((fun _pd_y => chartJet z' _pd_y b)) y a =
        (if a = 0 then (-1 : ℝ) else 1) * (if b = 0 then (-1 : ℝ) else 1) *
          chartJet ((fun _pd_y => chartJet z _pd_y b)) (timeReflect y) a := by
      have hd_pb := ((chartJet_contDiffOn oD (show ContDiffOn ℝ (1 + 1) z D by norm_num; exact hz_sm) b).contDiffAt
        (oD.mem_nhds hy)).differentiableAt one_ne_zero
      change fderiv ℝ ((fun _pd_y => chartJet z' _pd_y b)) y (EuclideanSpace.single a 1) = _
      have hcomp_d : DifferentiableAt ℝ (fun s => chartJet z (timeReflect s) b) y :=
        hd_pb.comp y (timeReflect_contDiff.contDiffAt.differentiableAt (by simp))
      rw [(hd_ev b).fderiv_eq, fderiv_const_mul hcomp_d (if b = 0 then (-1 : ℝ) else 1)]
      simp only [smul_apply, smul_eq_mul]
      have hrefl := chartJet_timeReflect hd_pb a
      change _ * chartJet ((fun _pd_y => chartJet z _pd_y b) ∘ timeReflect) y a = _
      rw [hrefl]; ring
    have he := heq (timeReflect y) hy (Fin.last m)
    simp only [principalValue, shiftedSource, WithLp.ofLp_toLp, ↓reduceIte,
      shiftedPrincipal] at he
    have hd_z (b : Fin 4) : (fun _pd_y => chartJet z _pd_y b) =ᶠ[𝓝 (timeReflect y)]
        fun s => chartJet (fun r => w r (Fin.last m)) s b := by
      filter_upwards [oD.mem_nhds hy] with s hs
      have hd := (((EuclideanSpace.proj (Fin.last m) : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ).contDiff.comp_contDiffOn
        hw_sm).contDiffAt (oD.mem_nhds hs)).differentiableAt (by simp)
      change fderiv ℝ (fun r => (w r).ofLp (Fin.last m) - ε) s (EuclideanSpace.single b 1) =
        fderiv ℝ (fun r => (w r).ofLp (Fin.last m)) s (EuclideanSpace.single b 1)
      have hfd' : fderiv ℝ (fun r => (w r).ofLp (Fin.last m) - ε) s =
          fderiv ℝ (fun r => (w r).ofLp (Fin.last m)) s :=
        (hd.hasFDerivAt.sub_const ε).fderiv
      exact congrArg (fun L => L (EuclideanSpace.single b 1)) hfd'
    have hz2 (a b : Fin 4) : chartJet ((fun _pd_y => chartJet z _pd_y b)) (timeReflect y) a =
        chartJet (fun s => chartJet (fun r => w r (Fin.last m)) s b) (timeReflect y) a := by
      change fderiv ℝ ((fun _pd_y => chartJet z _pd_y b)) (timeReflect y) (EuclideanSpace.single a 1) = _
      rw [(hd_z b).fderiv_eq]; rfl
    have hsign (a b : Fin 4) :
        A' y a b * chartJet ((fun _pd_y => chartJet z' _pd_y b)) y a =
          A (timeReflect y) a b * chartJet ((fun _pd_y => chartJet z _pd_y b)) (timeReflect y) a := by
      rw [h2 a b]
      change ((if a = 0 then (-1 : ℝ) else 1) * (if b = 0 then (-1 : ℝ) else 1) *
        A (timeReflect y) a b) * _ = _
      by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> simp [ha, hb]
    simp_rw [hsign, hz2]
    simpa [A] using he
  have hres := linear_wave_zero_on_cone oD' hT0 hTr hRr
    (fun t ht x hx => by
      change timeReflect (splitChart.symm (t, x)) ∈ D
      rw [timeReflect_splitChart_symm]; exact hbig (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩ x hx)
    hA'_sm
    (fun y hy => by
      ext a b
      have hs : A (timeReflect y) b a = A (timeReflect y) a b := (hg_sym _ (hshift_U _ hy)).apply a b
      change (if b = 0 then (-1 : ℝ) else 1) * (if a = 0 then (-1 : ℝ) else 1) * A (timeReflect y) b a =
        (if a = 0 then (-1 : ℝ) else 1) * (if b = 0 then (-1 : ℝ) else 1) * A (timeReflect y) a b
      rw [hs]; ring)
    (fun y hy a b => by
      have hc := hg_close _ (hshift_U _ hy) a b
      cases a using Fin.cases <;> cases b using Fin.cases <;>
        simp only [A', A, timeReflectMat, minkowskiMat, Matrix.diagonal_apply,
          Fin.succ_ne_zero, (Fin.succ_ne_zero _).symm, Fin.succ_inj, ↓reduceIte,
          mul_one, mul_neg, neg_mul, neg_neg, one_mul, sub_zero, abs_neg] at hc ⊢ <;> exact hc)
    hz'_sm hz'_wave
    (fun x hx => by
      obtain ⟨h0, hd0⟩ := hinit x hx
      refine ⟨by simpa [z', z, timeReflect_splitChart_symm] using sub_eq_zero.2 h0, ?_⟩
      have hmem : splitChart.symm (0, x) ∈ D := hbig 0 ⟨by linarith, le_rfl⟩ x fun j => by
        have h1 : (x j) ^ 2 ≤ ∑ i : Fin 3, (x i) ^ 2 :=
          Finset.single_le_sum (fun i _ => sq_nonneg (x i)) (Finset.mem_univ j)
        have h2 : (x j) ^ 2 < R ^ 2 := by nlinarith
        exact abs_le.1 (by nlinarith [sq_abs (x j), abs_nonneg (x j)])
      have hdz := (hz_sm.contDiffAt (oD.mem_nhds hmem)).differentiableAt (by simp)
      have hdw := (((EuclideanSpace.proj (Fin.last m) : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ).contDiff.comp_contDiffOn
        hw_sm).contDiffAt (oD.mem_nhds hmem)).differentiableAt (by simp)
      have hrefl := chartJet_timeReflect (f := z) (y := splitChart.symm (0, x))
        (by simpa [timeReflect_splitChart_symm] using hdz) 0
      have hfd : fderiv ℝ (fun r => (w r).ofLp (Fin.last m) - ε) (splitChart.symm (0, x)) =
          fderiv ℝ (fun r => (w r).ofLp (Fin.last m)) (splitChart.symm (0, x)) :=
        (hdw.hasFDerivAt.sub_const ε).fderiv
      have hdz0 : chartJet z (splitChart.symm (0, x)) 0 = 0 := by
        change fderiv ℝ (fun r => w r (Fin.last m) - ε) (splitChart.symm (0, x)) (EuclideanSpace.single 0 1) = 0
        rw [hfd]; exact hd0
      have hr : chartJet z' (splitChart.symm (0, x)) 0 = -chartJet z (timeReflect (splitChart.symm (0, x))) 0 := by
        simpa using hrefl
      rw [hr, timeReflect_splitChart_symm, neg_zero, hdz0, neg_zero])
  intro t ht x hlt
  have h := hres (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩ x (by linarith)
  exact sub_eq_zero.1 (by simpa [z', z, timeReflect_splitChart_symm] using h)

/-- Smoothness on `univ ×ˢ Ω` implies locally uniform convergence of all spatial
iterated Fréchet derivatives as the parameter converges. -/
theorem tendsto_iteratedFDeriv_of_contDiffOn_prod
    {P X F : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [ProperSpace X]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Ω : Set X} (oΩ : IsOpen Ω) {f : P → X → F}
    (hsm : ContDiffOn ℝ ∞ (fun q : P × X => f q.1 q.2) (univ ×ˢ Ω))
    {p₀ : P} {p : ℕ → P} (hp : Tendsto p atTop (𝓝 p₀)) :
    ConvergesSmoothlyOn Ω (fun n => f (p n)) (f p₀) := by
  let g : P × X → F := fun q => f q.1 q.2
  let inrL : X →L[ℝ] P × X := ContinuousLinearMap.inr ℝ P X
  have hinr_norm : ‖inrL‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
    simp [inrL, Prod.norm_def]
  have hiter (q : P) (r : ℕ) : ∀ x ∈ Ω,
      iteratedFDeriv ℝ r (f q) x =
        (iteratedFDeriv ℝ r g (q, x)).compContinuousLinearMap (fun _ => inrL) := by
    induction r with
    | zero =>
      intro x _
      ext m
      simp [iteratedFDeriv_zero_apply, g]
    | succ r ih =>
      intro x hx
      let compL : ContinuousMultilinearMap ℝ (fun _ : Fin r => P × X) F →L[ℝ]
          ContinuousMultilinearMap ℝ (fun _ : Fin r => X) F :=
        ContinuousMultilinearMap.compContinuousLinearMapL (fun _ : Fin r => inrL)
      have hev : (fun y => iteratedFDeriv ℝ r (f q) y) =ᶠ[𝓝 x]
          fun y => compL (iteratedFDeriv ℝ r g (q, y)) :=
        Filter.mem_of_superset (oΩ.mem_nhds hx) fun y hy => by
          simpa [compL, ContinuousMultilinearMap.compContinuousLinearMapL_apply] using ih y hy
      have hg_diff : DifferentiableAt ℝ (iteratedFDeriv ℝ r g) (q, x) := by
        have hg_cd := hsm.contDiffAt ((isOpen_univ.prod oΩ).mem_nhds (show (q, x) ∈ univ ×ˢ Ω from ⟨mem_univ q, hx⟩))
        exact (hg_cd.iteratedFDeriv_right (m := 1) (by simp)).differentiableAt (by simp)
      have hinr_hd : HasFDerivAt (fun y : X => (q, y)) inrL x :=
        (hasFDerivAt_const q x).prodMk (hasFDerivAt_id x)
      have hfd : fderiv ℝ (fun y => iteratedFDeriv ℝ r (f q) y) x =
          compL.comp ((fderiv ℝ (iteratedFDeriv ℝ r g) (q, x)).comp inrL) := by
        rw [hev.fderiv_eq]
        exact (compL.hasFDerivAt.comp x (hg_diff.hasFDerivAt.comp x hinr_hd)).fderiv
      ext m
      rw [iteratedFDeriv_succ_apply_left, hfd,
          ContinuousMultilinearMap.compContinuousLinearMap_apply,
          iteratedFDeriv_succ_apply_left]
      rfl
  intro r
  rw [Metric.tendstoLocallyUniformlyOn_iff]
  intro ε hε x hx
  have hcont : ContinuousOn (iteratedFDeriv ℝ r g) (univ ×ˢ Ω) :=
    ContinuousOn.continuousOn_iteratedFDeriv hsm (isOpen_univ.prod oΩ) (by simp)
  obtain ⟨ρ, hρ, hρ_sub⟩ := Metric.mem_nhds_iff.1 (oΩ.mem_nhds hx)
  let K : Set X := Metric.closedBall x (ρ / 2)
  have hKcpt : IsCompact K := isCompact_closedBall x (ρ / 2)
  have hKsub : K ⊆ Ω := (Metric.closedBall_subset_ball (half_lt_self hρ)).trans hρ_sub
  have hKnhds : K ∈ 𝓝 x := Metric.closedBall_mem_nhds x (half_pos hρ)
  have hopen_pair : IsOpen {q : P × X | q ∈ univ ×ˢ Ω ∧
      ‖iteratedFDeriv ℝ r g q - iteratedFDeriv ℝ r g (p₀, q.2)‖ < ε} := by
    have hdiff_cont : ContinuousOn (fun q : P × X =>
        ‖iteratedFDeriv ℝ r g q - iteratedFDeriv ℝ r g (p₀, q.2)‖) (univ ×ˢ Ω) :=
      (hcont.sub (hcont.comp (continuousOn_const.prodMk continuousOn_snd)
        fun q hq => ⟨mem_univ p₀, hq.2⟩)).norm
    exact hdiff_cont.isOpen_inter_preimage (isOpen_univ.prod oΩ) isOpen_Iio
  have hcover : ({p₀} : Set P) ×ˢ K ⊆ {q : P × X | q ∈ univ ×ˢ Ω ∧
      ‖iteratedFDeriv ℝ r g q - iteratedFDeriv ℝ r g (p₀, q.2)‖ < ε} := by
    rintro ⟨p', y⟩ ⟨hp', hy⟩
    dsimp only at hp'
    rw [mem_singleton_iff.1 hp']
    exact ⟨⟨mem_univ p₀, hKsub hy⟩, by simpa using hε⟩
  obtain ⟨U, V, oU, _, hp₀U, hKV, hUV⟩ := generalized_tube_lemma isCompact_singleton hKcpt hopen_pair hcover
  refine ⟨K ∩ Ω, nhdsWithin_le_nhds (Filter.inter_mem hKnhds (oΩ.mem_nhds hx)), ?_⟩
  filter_upwards [hp.eventually (oU.mem_nhds (hp₀U rfl))] with n hn y hy
  have hlt : ‖iteratedFDeriv ℝ r g (p n, y) - iteratedFDeriv ℝ r g (p₀, y)‖ < ε :=
    (hUV (show (p n, y) ∈ U ×ˢ V from ⟨hn, hKV hy.1⟩)).2
  rw [dist_eq_norm, hiter p₀ r y hy.2, hiter (p n) r y hy.2]
  have hsub_eq : (iteratedFDeriv ℝ r g (p₀, y)).compContinuousLinearMap (fun _ => inrL) -
      (iteratedFDeriv ℝ r g (p n, y)).compContinuousLinearMap (fun _ => inrL) =
      (iteratedFDeriv ℝ r g (p₀, y) - iteratedFDeriv ℝ r g (p n, y)).compContinuousLinearMap (fun _ => inrL) := by
    ext m; simp [ContinuousMultilinearMap.compContinuousLinearMap_apply]
  rw [hsub_eq]
  have hbound : ‖(iteratedFDeriv ℝ r g (p₀, y) - iteratedFDeriv ℝ r g (p n, y)).compContinuousLinearMap
      (fun _ => inrL)‖ ≤ ‖iteratedFDeriv ℝ r g (p₀, y) - iteratedFDeriv ℝ r g (p n, y)‖ *
        ∏ _ : Fin r, ‖inrL‖ :=
    ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
  have hprod : ∏ _ : Fin r, ‖inrL‖ ≤ 1 := by
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact pow_le_one₀ (norm_nonneg _) hinr_norm
  calc ‖(iteratedFDeriv ℝ r g (p₀, y) - iteratedFDeriv ℝ r g (p n, y)).compContinuousLinearMap (fun _ => inrL)‖
      ≤ ‖iteratedFDeriv ℝ r g (p₀, y) - iteratedFDeriv ℝ r g (p n, y)‖ * 1 :=
        hbound.trans (mul_le_mul_of_nonneg_left hprod (norm_nonneg _))
    _ = ‖iteratedFDeriv ℝ r g (p n, y) - iteratedFDeriv ℝ r g (p₀, y)‖ := by rw [mul_one, norm_sub_rev]
    _ < ε := hlt

theorem jetClose_pad_small {K : Set Vec3} (hK : IsCompact K)
    {Ω : Set Vec3} (oΩ : IsOpen Ω) (hKΩ : K ⊆ Ω)
    {k : ℕ} {δ : ℝ} (hδ : 0 < δ) {m : ℕ}
    {coframe : Vec4 × EuclideanSpace ℝ (Fin (m + 1)) → SpatialFrame.Mat 3}
    (hcf : ContDiff ℝ ∞ coframe)
    {b₀ b₁ : Vec3 → EuclideanSpace ℝ (Fin m)}
    {u₀ u₁ : Vec3 → EuclideanSpace ℝ (Fin m)}
    (hb₀ : ContDiffOn ℝ ∞ b₀ Ω) (hb₁ : ContDiffOn ℝ ∞ b₁ Ω)
    (hu₀ : ContDiffOn ℝ ∞ u₀ Ω) (hu₁ : ContDiffOn ℝ ∞ u₁ Ω)
    (c₀ : ℝ) :
    let pad (α c : ℝ) (g f : Vec3 → EuclideanSpace ℝ (Fin m)) (x : Vec3) :
        EuclideanSpace ℝ (Fin (m + 1)) :=
      WithLp.toLp 2 (Fin.snoc (fun i => g x i + α * f x i) c)
    ∃ α₀ ε₀ : ℝ, 0 < α₀ ∧ 0 < ε₀ ∧
      ∀ α ε : ℝ, |α| ≤ α₀ → |ε - c₀| ≤ ε₀ →
        JetClose K k δ
          (WaveEvolution.datum coframe (pad 0 c₀ b₀ u₀) (pad 0 0 b₁ u₁))
          (WaveEvolution.datum coframe (pad α ε b₀ u₀) (pad α 0 b₁ u₁)) := by
  intro pad
  have hconv_seq (seq : ℕ → ℝ × ℝ) (hseq : Tendsto seq atTop (𝓝 (0, c₀))) :
      ConvergesSmoothlyOn Ω
        (fun n => WaveEvolution.datum coframe (pad (seq n).1 (seq n).2 b₀ u₀) (pad (seq n).1 0 b₁ u₁))
        (WaveEvolution.datum coframe (pad 0 c₀ b₀ u₀) (pad 0 0 b₁ u₁)) := by
    let p_fn (q : ℝ × ℝ) (x : Vec3) : EuclideanSpace ℝ (StateIndex (m + 1)) :=
      WithLp.toLp 2 fun (idx : StateIndex (m + 1)) => match idx.1 with
        | none => pad q.1 q.2 b₀ u₀ x idx.2
        | some none => pad q.1 0 b₁ u₁ x idx.2
        | some (some j) => ∑ l : Fin 3,
            coframe (initialSlice x, pad q.1 q.2 b₀ u₀ x) j l *
              Fin.snoc (α := fun _ => ℝ) (fun i : Fin m =>
                fderiv ℝ (fun y => b₀ y i) x (EuclideanSpace.single l 1) +
                  q.1 * fderiv ℝ (fun y => u₀ y i) x (EuclideanSpace.single l 1))
                (0 : ℝ) idx.2
    have heq_p (q : ℝ × ℝ) : EqOn (p_fn q)
        (WaveEvolution.datum coframe (pad q.1 q.2 b₀ u₀) (pad q.1 0 b₁ u₁)) Ω := by
      intro x hx
      ext idx
      rcases idx with ⟨a, c⟩
      cases a with
      | none => rfl
      | some a =>
        cases a with
        | none => rfl
        | some j =>
          dsimp only [p_fn, WaveEvolution.datum]
          refine Finset.sum_congr rfl fun l _ => ?_
          congr 1
          cases c using Fin.lastCases with
          | last =>
            have hconst : (fun y => pad q.1 q.2 b₀ u₀ y (Fin.last m)) = fun _ => q.2 := by
              ext y; simp [pad]
            rw [hconst]; simp
          | cast i =>
            have hfn : (fun y => pad q.1 q.2 b₀ u₀ y i.castSucc) =
                fun y => b₀ y i + q.1 * u₀ y i := by
              ext y; simp [pad]
            have hdb : DifferentiableAt ℝ (fun y => b₀ y i) x :=
              (((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ).contDiff.comp_contDiffOn hb₀).contDiffAt
                (oΩ.mem_nhds hx)).differentiableAt (by simp)
            have hdu : DifferentiableAt ℝ (fun y => u₀ y i) x :=
              (((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ).contDiff.comp_contDiffOn hu₀).contDiffAt
                (oΩ.mem_nhds hx)).differentiableAt (by simp)
            rw [hfn, Fin.snoc_castSucc, fderiv_fun_add hdb (hdu.const_mul q.1),
              fderiv_const_mul hdu q.1, add_apply, smul_apply, smul_eq_mul]
    have hsm : ContDiffOn ℝ ∞ (fun r : (ℝ × ℝ) × Vec3 => p_fn r.1 r.2) (univ ×ˢ Ω) := by
      have hpad0 : ContDiffOn ℝ ∞ (fun r : (ℝ × ℝ) × Vec3 => pad r.1.1 r.1.2 b₀ u₀ r.2) (univ ×ˢ Ω) := by
        refine (WithLp.linearEquiv 2 ℝ (Fin (m + 1) → ℝ)).symm.toContinuousLinearMap.contDiff.comp_contDiffOn ?_
        rw [contDiffOn_pi]
        intro j; cases j using Fin.lastCases with
        | last =>
          change ContDiffOn ℝ ∞ (fun r : (ℝ × ℝ) × Vec3 => Fin.snoc (α := fun _ => ℝ) (fun i : Fin m => b₀ r.2 i + r.1.1 * u₀ r.2 i) r.1.2 (Fin.last m)) (univ ×ˢ Ω)
          simpa only [Fin.snoc_last] using (show ContDiff ℝ ∞ (fun r : (ℝ × ℝ) × Vec3 => r.1.2) from contDiff_snd.comp contDiff_fst).contDiffOn
        | cast i =>
          simpa [pad] using
            ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ).contDiff.comp_contDiffOn
              (hb₀.comp contDiff_snd.contDiffOn fun _ hr => hr.2)).add
            ((contDiff_fst.comp contDiff_fst).contDiffOn.mul
              ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ).contDiff.comp_contDiffOn
                (hu₀.comp contDiff_snd.contDiffOn fun _ hr => hr.2)))
      have hpad1 : ContDiffOn ℝ ∞ (fun r : (ℝ × ℝ) × Vec3 => pad r.1.1 0 b₁ u₁ r.2) (univ ×ˢ Ω) := by
        refine (WithLp.linearEquiv 2 ℝ (Fin (m + 1) → ℝ)).symm.toContinuousLinearMap.contDiff.comp_contDiffOn ?_
        rw [contDiffOn_pi]
        intro j; cases j using Fin.lastCases with
        | last => simpa [pad] using contDiffOn_const
        | cast i =>
          simpa [pad] using
            ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ).contDiff.comp_contDiffOn
              (hb₁.comp contDiff_snd.contDiffOn fun _ hr => hr.2)).add
            ((contDiff_fst.comp contDiff_fst).contDiffOn.mul
              ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ).contDiff.comp_contDiffOn
                (hu₁.comp contDiff_snd.contDiffOn fun _ hr => hr.2)))
      have hcf_p : ContDiffOn ℝ ∞ (fun r : (ℝ × ℝ) × Vec3 =>
          coframe (initialSlice r.2, pad r.1.1 r.1.2 b₀ u₀ r.2)) (univ ×ˢ Ω) :=
        hcf.comp_contDiffOn ((WaveEvolution.initialSlice_smooth.comp contDiff_snd).contDiffOn.prodMk hpad0)
      apply (contDiffOn_piLp 2).2
      rintro ⟨a, c⟩
      cases a with
      | none => exact (EuclideanSpace.proj c : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ).contDiff.comp_contDiffOn hpad0
      | some a =>
        cases a with
        | none => exact (EuclideanSpace.proj c : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ).contDiff.comp_contDiffOn hpad1
        | some j =>
          dsimp only [p_fn]
          refine ContDiffOn.sum fun l _ => ?_
          have hm : ContDiffOn ℝ ∞ (fun r : (ℝ × ℝ) × Vec3 =>
              coframe (initialSlice r.2, pad r.1.1 r.1.2 b₀ u₀ r.2) j l) (univ ×ˢ Ω) :=
            (LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℝ j l)).contDiff.comp_contDiffOn hcf_p
          refine hm.mul ?_
          cases c using Fin.lastCases with
          | last => simpa using contDiffOn_const
          | cast i =>
            have hg1 : ContDiffOn ℝ ∞ (fun x => fderiv ℝ (fun y => b₀ y i) x (EuclideanSpace.single l 1)) Ω :=
              fun x hx =>
                ((((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ).contDiff.comp_contDiffOn hb₀).contDiffAt
                  (oΩ.mem_nhds hx)).fderiv_right (by simp) |>.clm_apply contDiffAt_const).contDiffWithinAt
            have hg2 : ContDiffOn ℝ ∞ (fun x => fderiv ℝ (fun y => u₀ y i) x (EuclideanSpace.single l 1)) Ω :=
              fun x hx =>
                ((((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ).contDiff.comp_contDiffOn hu₀).contDiffAt
                  (oΩ.mem_nhds hx)).fderiv_right (by simp) |>.clm_apply contDiffAt_const).contDiffWithinAt
            simpa using (hg1.comp contDiff_snd.contDiffOn fun _ hr => hr.2).add
              ((contDiff_fst.comp contDiff_fst).contDiffOn.mul
                (hg2.comp contDiff_snd.contDiffOn fun _ hr => hr.2))
    have hconv_p : ConvergesSmoothlyOn Ω (fun n => p_fn (seq n)) (p_fn (0, c₀)) :=
      tendsto_iteratedFDeriv_of_contDiffOn_prod oΩ hsm hseq
    intro r
    have hpt (q : ℝ × ℝ) {x : Vec3} (hx : x ∈ Ω) : iteratedFDeriv ℝ r (p_fn q) x =
        iteratedFDeriv ℝ r (WaveEvolution.datum coframe (pad q.1 q.2 b₀ u₀) (pad q.1 0 b₁ u₁)) x :=
      (Filter.EventuallyEq.iteratedFDeriv ℝ (Filter.mem_of_superset (oΩ.mem_nhds hx) (heq_p q)) r).self_of_nhds
    exact ((hconv_p r).congr fun n x hx => hpt (seq n) hx).congr_right fun x hx => hpt (0, c₀) hx
  by_contra! hbad
  have hseq_ex (n : ℕ) : ∃ p : ℝ × ℝ, |p.1| ≤ 1 / (n + 1 : ℝ) ∧ |p.2 - c₀| ≤ 1 / (n + 1 : ℝ) ∧
      ¬ JetClose K k δ
          (WaveEvolution.datum coframe (pad 0 c₀ b₀ u₀) (pad 0 0 b₁ u₁))
          (WaveEvolution.datum coframe (pad p.1 p.2 b₀ u₀) (pad p.1 0 b₁ u₁)) := by
    obtain ⟨α, ε, hα, hε, hn⟩ := hbad (1 / (n + 1 : ℝ)) (1 / (n + 1 : ℝ)) (by positivity) (by positivity)
    exact ⟨(α, ε), hα, hε, hn⟩
  choose seq hα hε hnot using hseq_ex
  have hlim : Tendsto seq atTop (𝓝 (0, c₀)) := by
    have hz : Tendsto (fun n : ℕ => (1 : ℝ) / (n + 1 : ℝ)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have h1 : Tendsto (fun n => (seq n).1) atTop (𝓝 0) :=
      squeeze_zero_norm (fun n => by rw [Real.norm_eq_abs]; exact hα n) hz
    have h2 : Tendsto (fun n => (seq n).2) atTop (𝓝 c₀) := by
      have : Tendsto (fun n => (seq n).2 - c₀) atTop (𝓝 0) :=
        squeeze_zero_norm (fun n => by rw [Real.norm_eq_abs]; exact hε n) hz
      simpa using this.add_const c₀
    exact h1.prodMk_nhds h2
  obtain ⟨n, hn⟩ := ((hconv_seq seq hlim).eventually_jetClose hK hKΩ k hδ).exists
  exact hnot n hn


/-- Helper: `timeShift (initialSlice 0) 0 = 0`. -/
theorem timeShift_initialSlice_zero : timeShift (initialSlice 0) 0 = 0 := by
  ext a; cases a using Fin.cases <;> simp [timeShift, initialSlice]

/-- Helper: `timeShift` inside `(fun _x => splitChart.symm (`, _x)) with `w = ε` gives the unshifted linear wave equation. -/
theorem linear_wave_of_shifted_eq {m : ℕ}
    {gInv : Vec4 → Matrix (Fin 4) (Fin 4) ℝ} {B : Vec4 → Fin 4 → ℝ}
    {D box : Set Vec4} (oD : IsOpen D) (oBox : IsOpen box) {ε : ℝ}
    {w : Vec4 → EuclideanSpace ℝ (Fin (m + 1))}
    (hmap : ∀ y ∈ box, timeShift y (-ε) ∈ D)
    (hz : ∀ y ∈ box, w (timeShift y (-ε)) (Fin.last m) = ε)
    (heq : ∀ q ∈ D, WaveEquation (shiftedPrincipal m gInv) (shiftedSource m B) w q)
    (hw_sm : ContDiffOn ℝ ∞ w D) (k : Fin m) {y : Vec4} (hy : y ∈ box) :
    let v (z : Vec4) : ℝ := w (timeShift z (-ε)) k.castSucc
    ∑ a : Fin 4, ∑ b : Fin 4, gInv y a b * chartJet ((fun _pd_y => chartJet v _pd_y b)) y a =
      ∑ a : Fin 4, B y a * chartJet v y a := by
  intro v
  let q := timeShift y (-ε)
  have hqD : q ∈ D := hmap y hy
  have hq_shift : timeShift q (w q (Fin.last m)) = y := by
    dsimp [q]; rw [hz y hy, timeShift_timeShift]; simp [timeShift]
  have hd_shift (f : Vec4 → ℝ) (z : Vec4) (hf : DifferentiableAt ℝ f (timeShift z (-ε))) (b : Fin 4) :
      chartJet (fun r => f (timeShift r (-ε))) z b = chartJet f (timeShift z (-ε)) b := by
    have htr : HasFDerivAt (fun r : Vec4 => timeShift r (-ε)) (ContinuousLinearMap.id ℝ Vec4) z := by
      have : (fun r : Vec4 => timeShift r (-ε)) = fun r => r + ε • EuclideanSpace.single 0 1 := by
        ext r a; simp [timeShift]
      rw [this]; exact (hasFDerivAt_id z).add_const _
    have hcomp := (hf.hasFDerivAt.comp z htr).fderiv
    change fderiv ℝ (f ∘ fun r => timeShift r (-ε)) z (EuclideanSpace.single b 1) = _
    rw [hcomp]; rfl
  have hd1_ev (b : Fin 4) : (fun _pd_y => chartJet v _pd_y b) =ᶠ[𝓝 y]
      fun r => chartJet (fun s => w s k.castSucc) (timeShift r (-ε)) b := by
    filter_upwards [oBox.mem_nhds hy] with r hr
    have hdw := (((EuclideanSpace.proj k.castSucc : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ).contDiff.comp_contDiffOn
      hw_sm).contDiffAt (oD.mem_nhds (hmap r hr))).differentiableAt (by simp)
    exact hd_shift (fun s => w s k.castSucc) r hdw b
  have hd1 (a : Fin 4) : chartJet v y a = chartJet (fun s => w s k.castSucc) q a :=
    (hd1_ev a).self_of_nhds
  have hd2 (a b : Fin 4) : chartJet ((fun _pd_y => chartJet v _pd_y b)) y a =
      chartJet (fun s => chartJet (fun r => w r k.castSucc) s b) q a := by
    have hsm_b : ContDiffAt ℝ ∞ (fun s => chartJet (fun r => w r k.castSucc) s b) q :=
      (((EuclideanSpace.proj k.castSucc : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ).contDiff.comp_contDiffOn
        hw_sm).contDiffAt (oD.mem_nhds hqD)).fderiv_right (by simp) |>.clm_apply contDiffAt_const
    change fderiv ℝ ((fun _pd_y => chartJet v _pd_y b)) y (EuclideanSpace.single a 1) = _
    rw [(hd1_ev b).fderiv_eq]
    exact hd_shift (fun s => chartJet (fun r => w r k.castSucc) s b) y
      (hsm_b.differentiableAt (by simp)) a
  have he := heq q hqD k.castSucc
  have hne : k.castSucc ≠ Fin.last m := Fin.castSucc_ne_last k
  simp only [principalValue, shiftedSource, shiftedPrincipal, WithLp.ofLp_toLp, hne, ↓reduceIte] at he
  rw [hq_shift] at he
  have hjet_coord (a : Fin 4) : (chartJet w q a).ofLp k.castSucc =
      chartJet (fun r => (w r).ofLp k.castSucc) q a := by
    have hd := (hw_sm.contDiffAt (oD.mem_nhds hqD)).differentiableAt (by simp)
    have hproj := (EuclideanSpace.proj k.castSucc : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ).hasFDerivAt (x := w q)
    have hfd := (hproj.comp q hd.hasFDerivAt).fderiv
    change (fderiv ℝ w q (EuclideanSpace.single a 1)).ofLp k.castSucc =
      fderiv ℝ ((EuclideanSpace.proj k.castSucc : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ) ∘ w) q (EuclideanSpace.single a 1)
    rw [hfd]; rfl
  simp_rw [hd2, hd1]
  simp_rw [hjet_coord] at he
  simpa [q] using he


end

end TruthMines.Core.Geometry.Lorentzian.MGHD
