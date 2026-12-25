module

public import TruthMines.Core.Analysis.HyperbolicPDE.Quasilinear.WaveCauchy
public import TruthMines.Core.Geometry.Lorentzian.MGHD.HyperboloidCorollaries

/-!
# Linear wave existence and harmonic coordinates on a fixed neighborhood

Given a smooth inverse Lorentzian metric `gInv` and smooth first-order forcing
`B` near `0 ∈ ℝ⁴` with `gInv(0) = diag(-1, 1, 1, 1)`, we apply
`WaveEvolution.construction_exists` **once** at `(0, 0)` to the dummy-shift system
```
g^{αβ}(t - z, x) ∂_α ∂_β v = B^γ(t - z, x) ∂_γ v,
g^{αβ}(t - z, x) ∂_α ∂_β z = 0.
```
Using `dummy_shift_constant` (forward in time) and its time-reflected dual
`dummy_shift_constant_neg` (backward in time), any solution with `z(0, x) = ε`
and `∂₀ z(0, x) = 0` satisfies `z ≡ ε` on a uniform double cone around `0`.

* `exists_linear_wave_on_fixed_neighborhood`: fixed `ε₀, δ₀ > 0` such that for
  every `ε ∈ (0, ε₀)` and **arbitrary** smooth initial data `(u₀, u₁)` on
  `Metric.ball 0 (2 * δ₀)`, there is a smooth solution of
  `g^{ab} ∂_a ∂_b v = B^a ∂_a v` on `{y 0 ∈ (-ε - δ₀, δ₀), ‖(splitChart y).2‖ < δ₀}`
  matching `(u₀, u₁)` at `y 0 = -ε`.
* `exists_harmonic_coords_near_zero`: fixed `ε₀, δ₀ > 0` such that for every
  `ε ∈ (0, ε₀)`, there exist smooth harmonic coordinates `u : Vec4 → Vec4` on
  the same fixed box with `u(-ε, x) = (-ε, x)`, `∂₀ u(-ε, x) = e₀`, and
  `‖fderiv ℝ u y - id‖ ≤ 1/2` everywhere on the box.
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

theorem timeShift_pack4 (t : ℝ) (x : Vec3) (s : ℝ) :
    timeShift (splitChart.symm (t, x)) s = splitChart.symm ((t - s), x) := by
  apply splitChart.injective
  rw [splitChart.apply_symm_apply]
  apply Prod.ext
  · change (timeShift (splitChart.symm (t, x)) s) 0 = t - s
    simp [timeShift, EuclideanSpace.single]
    have := congrArg Prod.fst (splitChart.apply_symm_apply (t, x))
    rw [WaveEvolution.split_time] at this; exact this
  · ext i
    change (timeShift (splitChart.symm (t, x)) s) i.succ = x i
    simp [timeShift, EuclideanSpace.single]
    have := congrFun (congrArg WithLp.ofLp (congrArg Prod.snd (splitChart.apply_symm_apply (t, x)))) i
    rw [WaveEvolution.split_space] at this; exact this

/-- Time reflection `(t, x̄) ↦ (-t, x̄)` on `Vec4`. -/
def timeReflect (y : Vec4) : Vec4 := splitChart.symm ((-y 0), (splitChart y).2)

private theorem spacePart_contDiff' : ContDiff ℝ ∞ (fun _y => (splitChart _y).2) :=
  (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toContinuousLinearMap.contDiff.comp
    (contDiff_pi.2 fun i => (EuclideanSpace.proj i.succ : Vec4 →L[ℝ] ℝ).contDiff)

theorem timeReflect_contDiff : ContDiff ℝ ∞ timeReflect :=
  splitChart.symm.contDiff.comp (((EuclideanSpace.proj (0 : Fin 4) : Vec4 →L[ℝ] ℝ).contDiff.neg).prodMk
    spacePart_contDiff')

theorem timeReflect_pack4 (t : ℝ) (x : Vec3) : timeReflect (splitChart.symm (t, x)) = splitChart.symm ((-t), x) := by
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
      rw [timeReflect_pack4]; exact hbig (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩ x hx)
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
      refine ⟨by simpa [z', z, timeReflect_pack4] using sub_eq_zero.2 h0, ?_⟩
      have hmem : splitChart.symm (0, x) ∈ D := hbig 0 ⟨by linarith, le_rfl⟩ x fun j => by
        have h1 : (x j) ^ 2 ≤ ∑ i : Fin 3, (x i) ^ 2 :=
          Finset.single_le_sum (fun i _ => sq_nonneg (x i)) (Finset.mem_univ j)
        have h2 : (x j) ^ 2 < R ^ 2 := by nlinarith
        exact abs_le.1 (by nlinarith [sq_abs (x j), abs_nonneg (x j)])
      have hdz := (hz_sm.contDiffAt (oD.mem_nhds hmem)).differentiableAt (by simp)
      have hdw := (((EuclideanSpace.proj (Fin.last m) : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ).contDiff.comp_contDiffOn
        hw_sm).contDiffAt (oD.mem_nhds hmem)).differentiableAt (by simp)
      have hrefl := chartJet_timeReflect (f := z) (y := splitChart.symm (0, x))
        (by simpa [timeReflect_pack4] using hdz) 0
      have hfd : fderiv ℝ (fun r => (w r).ofLp (Fin.last m) - ε) (splitChart.symm (0, x)) =
          fderiv ℝ (fun r => (w r).ofLp (Fin.last m)) (splitChart.symm (0, x)) :=
        (hdw.hasFDerivAt.sub_const ε).fderiv
      have hdz0 : chartJet z (splitChart.symm (0, x)) 0 = 0 := by
        change fderiv ℝ (fun r => w r (Fin.last m) - ε) (splitChart.symm (0, x)) (EuclideanSpace.single 0 1) = 0
        rw [hfd]; exact hd0
      have hr : chartJet z' (splitChart.symm (0, x)) 0 = -chartJet z (timeReflect (splitChart.symm (0, x))) 0 := by
        simpa using hrefl
      rw [hr, timeReflect_pack4, neg_zero, hdz0, neg_zero])
  intro t ht x hlt
  have h := hres (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩ x (by linarith)
  exact sub_eq_zero.1 (by simpa [z', z, timeReflect_pack4] using h)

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


/-- Smooth extension of a function on `Metric.ball 0 (2 * δ₀)` to all of `Vec3`,
agreeing with `u` on `Metric.ball 0 δ₀` and vanishing outside `Metric.ball 0 (3/2 * δ₀)`. -/
def radialExtend (δ₀ : ℝ) (u : Vec3 → ℝ) (x : Vec3) : ℝ :=
  if ‖x‖ < 2 * δ₀ then
    Real.smoothTransition ((((3 / 2 : ℝ) * δ₀) ^ 2 - ∑ i : Fin 3, (x i) ^ 2) /
      (((3 / 2 : ℝ) * δ₀) ^ 2 - δ₀ ^ 2)) * u x
  else 0

theorem norm_sq_vec3 (x : Vec3) : ‖x‖ ^ 2 = ∑ i : Fin 3, (x i) ^ 2 := by
  rw [EuclideanSpace.norm_eq]
  rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  simp [Real.norm_eq_abs, sq_abs]

theorem radialExtend_eqOn (δ₀ : ℝ) (hδ₀ : 0 < δ₀) (u : Vec3 → ℝ) :
    EqOn (radialExtend δ₀ u) u (Metric.ball 0 δ₀) := by
  intro x hx
  have hlt : ‖x‖ < δ₀ := by simpa [Metric.mem_ball, dist_zero_right] using hx
  have h2 : ‖x‖ < 2 * δ₀ := by linarith
  have hsq : ∑ i : Fin 3, (x i) ^ 2 < δ₀ ^ 2 := by
    rw [← norm_sq_vec3]; nlinarith [norm_nonneg x]
  have hden : 0 < ((3 / 2 : ℝ) * δ₀) ^ 2 - δ₀ ^ 2 := by nlinarith
  have h1 : 1 ≤ (((3 / 2 : ℝ) * δ₀) ^ 2 - ∑ i : Fin 3, (x i) ^ 2) /
      (((3 / 2 : ℝ) * δ₀) ^ 2 - δ₀ ^ 2) := (one_le_div hden).2 (by linarith)
  simp [radialExtend, h2, Real.smoothTransition.one_of_one_le h1]

theorem radialExtend_contDiff (δ₀ : ℝ) (hδ₀ : 0 < δ₀) {u : Vec3 → ℝ}
    (hu : ContDiffOn ℝ ∞ u (Metric.ball 0 (2 * δ₀))) :
    ContDiff ℝ ∞ (radialExtend δ₀ u) := by
  have hden : 0 < ((3 / 2 : ℝ) * δ₀) ^ 2 - δ₀ ^ 2 := by nlinarith
  have hbump : ContDiff ℝ ∞ (fun x : Vec3 =>
      Real.smoothTransition ((((3 / 2 : ℝ) * δ₀) ^ 2 - ∑ i : Fin 3, (x i) ^ 2) /
        (((3 / 2 : ℝ) * δ₀) ^ 2 - δ₀ ^ 2))) :=
    Real.smoothTransition.contDiff.comp
      ((contDiff_const.sub (ContDiff.sum fun i _ =>
        ((EuclideanSpace.proj i : Vec3 →L[ℝ] ℝ).contDiff).pow 2)).div_const _)
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hlt : ‖x‖ < 2 * δ₀
  · have hmem : x ∈ Metric.ball (0 : Vec3) (2 * δ₀) := by simpa [Metric.mem_ball, dist_zero_right] using hlt
    have hev : radialExtend δ₀ u =ᶠ[𝓝 x] fun y =>
        Real.smoothTransition ((((3 / 2 : ℝ) * δ₀) ^ 2 - ∑ i : Fin 3, (y i) ^ 2) /
          (((3 / 2 : ℝ) * δ₀) ^ 2 - δ₀ ^ 2)) * u y :=
      Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hmem) fun y hy => by
        have h' : ‖y‖ < 2 * δ₀ := by simpa [Metric.mem_ball, dist_zero_right] using hy
        simp [radialExtend, h']
    exact (hbump.contDiffAt.mul (hu.contDiffAt (Metric.isOpen_ball.mem_nhds hmem))).congr_of_eventuallyEq hev
  · have hgt : ((3 / 2 : ℝ) * δ₀) ^ 2 < ∑ i : Fin 3, (x i) ^ 2 := by
      rw [← norm_sq_vec3]; nlinarith [norm_nonneg x]
    have oOut : IsOpen {y : Vec3 | ((3 / 2 : ℝ) * δ₀) ^ 2 < ∑ i : Fin 3, (y i) ^ 2} :=
      isOpen_lt continuous_const (continuous_finsetSum _ fun i _ => (EuclideanSpace.proj i).continuous.pow 2)
    have hev : radialExtend δ₀ u =ᶠ[𝓝 x] 0 :=
      Filter.mem_of_superset (oOut.mem_nhds hgt) fun y hy => by
        change (if ‖y‖ < 2 * δ₀ then
          Real.smoothTransition ((((3 / 2 : ℝ) * δ₀) ^ 2 - ∑ i : Fin 3, (y i) ^ 2) /
            (((3 / 2 : ℝ) * δ₀) ^ 2 - δ₀ ^ 2)) * u y else 0) = 0
        by_cases h' : ‖y‖ < 2 * δ₀
        · have hz : Real.smoothTransition ((((3 / 2 : ℝ) * δ₀) ^ 2 - ∑ i : Fin 3, (y i) ^ 2) /
              (((3 / 2 : ℝ) * δ₀) ^ 2 - δ₀ ^ 2)) = 0 :=
            Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by change ((3 / 2 : ℝ) * δ₀) ^ 2 < ∑ i, (y i) ^ 2 at hy; linarith) hden.le)
          rw [ite_eq_left_iff.2 fun h => (h h').elim, hz, zero_mul]
        · rw [ite_eq_right_iff.2 fun h => (h' h).elim]
    exact contDiffAt_const.congr_of_eventuallyEq hev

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

/-- **Fixed-domain smooth linear wave existence.**
Given a smooth inverse Lorentzian metric `gInv` and smooth first-order forcing
`B` on an open neighborhood `U` of `0 ∈ Vec4` with `gInv 0 = minkowskiMat`,
there exist fixed constants `ε₀, δ₀ > 0` (independent of the initial data) such
that for every `ε ∈ (0, ε₀)` and every pair of smooth functions `u₀, u₁ : Vec3 → ℝ`
on `Metric.ball 0 (2 * δ₀)`, there exists a smooth solution `v : Vec4 → ℝ` on
`{y | y 0 ∈ Ioo (-ε - δ₀) δ₀ ∧ (splitChart y).2 ∈ Metric.ball 0 δ₀}` satisfying
`gInv^{ab} ∂_a ∂_b v = B^a ∂_a v` and matching `(u₀, u₁)` on `{y 0 = -ε}`. -/
theorem exists_linear_wave_on_fixed_neighborhood
    {gInv : Vec4 → Matrix (Fin 4) (Fin 4) ℝ}
    {B : Vec4 → Fin 4 → ℝ}
    {U : Set Vec4} (oU : IsOpen U) (h0U : (0 : Vec4) ∈ U)
    (hg_sm : ∀ a b, ContDiffOn ℝ ∞ (fun y => gInv y a b) U)
    (hg_sym : ∀ y ∈ U, (gInv y).IsSymm)
    (hg_0 : gInv 0 = minkowskiMat)
    (hB_sm : ∀ a, ContDiffOn ℝ ∞ (fun y => B y a) U) :
    ∃ ε₀ δ₀ : ℝ, 0 < ε₀ ∧ 0 < δ₀ ∧
      ∀ (ε : ℝ), ε ∈ Ioo 0 ε₀ →
      ∀ (u₀ u₁ : Vec3 → ℝ),
        ContDiffOn ℝ ∞ u₀ (Metric.ball 0 (2 * δ₀)) →
        ContDiffOn ℝ ∞ u₁ (Metric.ball 0 (2 * δ₀)) →
      ∃ v : Vec4 → ℝ,
        let box := {y : Vec4 | y 0 ∈ Ioo (-ε - δ₀) δ₀ ∧ (splitChart y).2 ∈ Metric.ball 0 δ₀}
        ContDiffOn ℝ ∞ v box ∧
        (∀ y ∈ box, ∑ a : Fin 4, ∑ b : Fin 4, gInv y a b * chartJet ((fun _pd_y => chartJet v _pd_y b)) y a =
          ∑ a : Fin 4, B y a * chartJet v y a) ∧
        (∀ x ∈ Metric.ball 0 δ₀,
          v (splitChart.symm ((-ε), x)) = u₀ x ∧ chartJet v (splitChart.symm ((-ε), x)) 0 = u₁ x) := by
  have hclose_ev : ∀ᶠ y in 𝓝 (0 : Vec4), y ∈ U ∧ ∀ a b : Fin 4, |gInv y a b - minkowskiMat a b| ≤ 1 / 64 := by
    refine Filter.inter_mem (oU.mem_nhds h0U) ?_
    change ∀ᶠ x in 𝓝 (0 : Vec4), ∀ a b : Fin 4, |gInv x a b - minkowskiMat a b| ≤ 1 / 64
    rw [Filter.eventually_all]; intro a; rw [Filter.eventually_all]; intro b
    have hc := ((hg_sm a b).continuousOn.continuousAt (oU.mem_nhds h0U)).tendsto
    have hmem : ∀ᶠ r in 𝓝 (gInv 0 a b), |r - minkowskiMat a b| ≤ 1 / 64 := by
      rw [hg_0]
      exact Filter.mem_of_superset (Metric.ball_mem_nhds _ (by norm_num : (0 : ℝ) < 1 / 64))
        fun r hr => by have h := hr; rw [Metric.mem_ball, Real.dist_eq] at h; exact h.le
    exact hc hmem
  obtain ⟨rU, hrU_pos, hrU_sub⟩ := Metric.mem_nhds_iff.1 hclose_ev
  let U₀ : Set Vec4 := Metric.ball 0 rU
  let W : Set (Vec4 × EuclideanSpace ℝ (Fin 2)) := {q | timeShift q.1 (q.2 (Fin.last 1)) ∈ U₀}
  have oW : IsOpen W := Metric.isOpen_ball.preimage (timeShift_contDiff.continuous.comp
    (continuous_fst.prodMk ((EuclideanSpace.proj (Fin.last 1)).continuous.comp continuous_snd)))
  let Ω : Set Vec3 := Metric.ball 0 rU
  have h0W : (initialSlice 0, (0 : EuclideanSpace ℝ (Fin 2))) ∈ W := by
    change timeShift (initialSlice 0) 0 ∈ U₀
    rw [timeShift_initialSlice_zero]; exact Metric.mem_ball_self hrU_pos
  have hsA : ∀ i j, ContDiffOn ℝ ∞ (fun q => shiftedPrincipal 1 gInv q i j) W := fun i j =>
    ((hg_sm i j).mono fun y hy => (hrU_sub hy).1).comp
      (timeShift_contDiff.comp (contDiff_fst.prodMk
        ((EuclideanSpace.proj (Fin.last 1) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff.comp contDiff_snd))).contDiffOn
      (fun _ hq => hq)
  have hsF : ContDiffOn ℝ ∞ (shiftedSource 1 B) {q | (q.1, q.2.1) ∈ W} := by
    refine (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toContinuousLinearMap.contDiff.comp_contDiffOn ?_
    rw [contDiffOn_pi]; intro k; cases k using Fin.lastCases with
    | last => simpa [shiftedSource] using contDiffOn_const
    | cast i =>
      simp only [Fin.castSucc_ne_last, ↓reduceIte]
      refine ContDiffOn.sum fun a _ => ?_
      have hq21 : ContDiff ℝ ∞ (fun q : Vec4 × EuclideanSpace ℝ (Fin 2) ×
          (Fin 4 → EuclideanSpace ℝ (Fin 2)) => q.2.1 (Fin.last 1)) :=
        (EuclideanSpace.proj (Fin.last 1) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff.comp
          (contDiff_fst.comp contDiff_snd)
      have hB' : ContDiffOn ℝ ∞ (fun q : Vec4 × EuclideanSpace ℝ (Fin 2) ×
          (Fin 4 → EuclideanSpace ℝ (Fin 2)) => B (timeShift q.1 (q.2.1 (Fin.last 1))) a)
          {q | (q.1, q.2.1) ∈ W} :=
        ((hB_sm a).mono fun y hy => (hrU_sub hy).1).comp
          (timeShift_contDiff.comp (contDiff_fst.prodMk hq21)).contDiffOn (fun _ hq => hq)
      have hJ' : ContDiffOn ℝ ∞ (fun q : Vec4 × EuclideanSpace ℝ (Fin 2) ×
          (Fin 4 → EuclideanSpace ℝ (Fin 2)) => q.2.2 a i.castSucc) {q | (q.1, q.2.1) ∈ W} :=
        (((EuclideanSpace.proj i.castSucc : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).comp
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => EuclideanSpace ℝ (Fin 2)) a)).contDiff.comp
            (contDiff_snd.comp contDiff_snd)).contDiffOn
      simpa [shiftedSource] using hB'.mul hJ'
  have hsymW : ∀ q ∈ W, (shiftedPrincipal 1 gInv q).IsSymm := fun q hq => hg_sym _ (hrU_sub hq).1
  have h0eq : shiftedPrincipal 1 gInv (initialSlice 0, 0) = minkowskiMat := by
    change gInv (timeShift (initialSlice 0) 0) = minkowskiMat
    rw [timeShift_initialSlice_zero, hg_0]
  obtain ⟨c⟩ := WaveEvolution.construction_exists (shiftedPrincipal 1 gInv) (shiftedSource 1 B)
    Ω W 0 (fun _ => 0) (fun _ => 0) Metric.isOpen_ball (Metric.mem_ball_self hrU_pos) oW h0W
    contDiffOn_const contDiffOn_const hsA hsF hsymW
    (by rw [h0eq]; exact minkowskiMat_time) (by rw [h0eq]; exact minkowskiMat_space)
  let R : ℝ := min (c.τ / 2) (rU * 3 / 4)
  let r₀ : ℝ := min (c.τ / 3) (rU / 2)
  let T : ℝ := min (c.τ / 8) (rU / 8)
  let δ₀ : ℝ := min (c.τ / 16) (rU / 16)
  have hT_pos : 0 < T := lt_min (by linarith [c.positive]) (by linarith)
  have hδ₀_pos : 0 < δ₀ := lt_min (by linarith [c.positive]) (by linarith)
  have hδ₀_le_T2 : δ₀ ≤ T / 2 := by
    dsimp only [δ₀, T]
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
    exact le_min (by linarith [min_le_left (c.τ / 16) (rU / 16)]) (by linarith [min_le_right (c.τ / 16) (rU / 16)])
  have hε_small : ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ T / 2 ∧
      ∀ ε : ℝ, |ε| ≤ ε₀ →
        JetClose c.raw.K 5 (c.raw.ε / 2)
          (WaveEvolution.datum c.chart.coframe (fun _ => 0) (fun _ => 0))
          (WaveEvolution.datum c.chart.coframe
            (fun _ => WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) (fun _ : Fin 1 => (0 : ℝ)) ε))
            (fun _ => 0)) := by
    obtain ⟨wα, ε₀, hwα, hε₀, hjet⟩ := jetClose_pad_small (k := 5) c.raw.compact Metric.isOpen_ball c.raw.subset_domain
      (half_pos c.raw.positive) c.chart.smooth_coframe
      (b₀ := fun _ => (0 : EuclideanSpace ℝ (Fin 1))) (b₁ := fun _ => (0 : EuclideanSpace ℝ (Fin 1)))
      (u₀ := fun _ => (0 : EuclideanSpace ℝ (Fin 1))) (u₁ := fun _ => (0 : EuclideanSpace ℝ (Fin 1)))
      contDiffOn_const contDiffOn_const contDiffOn_const contDiffOn_const 0
    refine ⟨min ε₀ (T / 2), lt_min hε₀ (half_pos hT_pos), min_le_right _ _, ?_⟩
    intro ε hε
    have hj := hjet 0 ε (by rw [abs_zero]; exact hwα.le) (by simpa using hε.trans (min_le_left _ _))
    have hz1 : (fun _ : Vec3 => WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) (fun i : Fin 1 => WithLp.ofLp (0 : EuclideanSpace ℝ (Fin 1)) i + 0 * WithLp.ofLp (0 : EuclideanSpace ℝ (Fin 1)) i) (0 : ℝ))) = fun _ => (0 : EuclideanSpace ℝ (Fin 2)) := by
      ext x j; cases j using Fin.lastCases with
      | last => simp only [Fin.snoc_last, WithLp.ofLp_zero, Pi.zero_apply]
      | cast i => simp only [Fin.snoc_castSucc, WithLp.ofLp_zero, Pi.zero_apply, mul_zero, add_zero]
    have hz2 : (fun _ : Vec3 => WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) (fun i : Fin 1 => WithLp.ofLp (0 : EuclideanSpace ℝ (Fin 1)) i + 0 * WithLp.ofLp (0 : EuclideanSpace ℝ (Fin 1)) i) ε)) =
        fun _ => WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) (fun _ : Fin 1 => (0 : ℝ)) ε) := by
      ext x j; cases j using Fin.lastCases with
      | last => simp only [Fin.snoc_last]
      | cast i => simp only [Fin.snoc_castSucc, WithLp.ofLp_zero, Pi.zero_apply, mul_zero, add_zero]
    dsimp only at hj
    rwa [hz1, hz2] at hj
  obtain ⟨ε₀, hε₀_pos, hε₀_le, hε_jet⟩ := hε_small
  refine ⟨ε₀, δ₀, hε₀_pos, hδ₀_pos, ?_⟩
  intro ε hε u₀ u₁ hu₀ hu₁
  let eu₀ := radialExtend δ₀ u₀
  let eu₁ := radialExtend δ₀ u₁
  have heu₀ : ContDiff ℝ ∞ eu₀ := radialExtend_contDiff δ₀ hδ₀_pos hu₀
  have heu₁ : ContDiff ℝ ∞ eu₁ := radialExtend_contDiff δ₀ hδ₀_pos hu₁
  let f₀ : Vec3 → EuclideanSpace ℝ (Fin 1) := fun x => WithLp.toLp 2 fun _ => eu₀ x
  let f₁ : Vec3 → EuclideanSpace ℝ (Fin 1) := fun x => WithLp.toLp 2 fun _ => eu₁ x
  have hf₀ : ContDiffOn ℝ ∞ f₀ Ω :=
    ((WithLp.linearEquiv 2 ℝ (Fin 1 → ℝ)).symm.toContinuousLinearMap.contDiff.comp
      (contDiff_pi.2 fun _ => heu₀)).contDiffOn
  have hf₁ : ContDiffOn ℝ ∞ f₁ Ω :=
    ((WithLp.linearEquiv 2 ℝ (Fin 1 → ℝ)).symm.toContinuousLinearMap.contDiff.comp
      (contDiff_pi.2 fun _ => heu₁)).contDiffOn
  obtain ⟨α, wε, hα_pos, hwε_pos, hα_jet⟩ := jetClose_pad_small c.raw.compact Metric.isOpen_ball c.raw.subset_domain
    (half_pos c.raw.positive) c.chart.smooth_coframe
    (b₀ := fun _ => (0 : EuclideanSpace ℝ (Fin 1))) (b₁ := fun _ => (0 : EuclideanSpace ℝ (Fin 1)))
    contDiffOn_const contDiffOn_const hf₀ hf₁ ε
  let v₀ (x : Vec3) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) (fun i : Fin 1 => α * f₀ x i) ε)
  let v₁ (x : Vec3) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) (fun i : Fin 1 => α * f₁ x i) 0)
  have hnear : JetClose c.raw.K 5 c.raw.ε
      (WaveEvolution.datum c.chart.coframe (fun _ => 0) (fun _ => 0))
      (WaveEvolution.datum c.chart.coframe v₀ v₁) := by
    have hj1 := hε_jet ε (by rw [abs_of_pos hε.1]; exact hε.2.le)
    have hj2 := hα_jet α ε (by rw [abs_of_pos hα_pos]) (by rw [sub_self, abs_zero]; exact hwε_pos.le)
    intro r hr x hx
    have d1 := hj1 r hr x hx
    have d2 := hj2 r hr x hx
    have hmid1 : (fun x : Vec3 => WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) (fun i : Fin 1 => WithLp.ofLp (0 : EuclideanSpace ℝ (Fin 1)) i + 0 * f₀ x i) ε)) =
        fun _ => WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) (fun _ : Fin 1 => (0 : ℝ)) ε) := by
      ext y j; cases j using Fin.lastCases with
      | last => simp only [Fin.snoc_last]
      | cast i => simp only [Fin.snoc_castSucc, WithLp.ofLp_zero, Pi.zero_apply, zero_mul, add_zero]
    have hmid2 : (fun x : Vec3 => WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) (fun i : Fin 1 => WithLp.ofLp (0 : EuclideanSpace ℝ (Fin 1)) i + 0 * f₁ x i) (0 : ℝ))) =
        fun _ => (0 : EuclideanSpace ℝ (Fin 2)) := by
      ext y j; cases j using Fin.lastCases with
      | last => simp only [Fin.snoc_last, WithLp.ofLp_zero, Pi.zero_apply]
      | cast i => simp only [Fin.snoc_castSucc, WithLp.ofLp_zero, Pi.zero_apply, zero_mul, add_zero]
    have hv0_eq : (fun x : Vec3 => WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) (fun i : Fin 1 => WithLp.ofLp (0 : EuclideanSpace ℝ (Fin 1)) i + α * f₀ x i) ε)) = v₀ := by
      ext y j; cases j using Fin.lastCases with
      | last => simp only [v₀, Fin.snoc_last]
      | cast i => simp only [v₀, Fin.snoc_castSucc, WithLp.ofLp_zero, Pi.zero_apply, zero_add]
    have hv1_eq : (fun x : Vec3 => WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) (fun i : Fin 1 => WithLp.ofLp (0 : EuclideanSpace ℝ (Fin 1)) i + α * f₁ x i) (0 : ℝ))) = v₁ := by
      ext y j; cases j using Fin.lastCases with
      | last => simp only [v₁, Fin.snoc_last]
      | cast i => simp only [v₁, Fin.snoc_castSucc, WithLp.ofLp_zero, Pi.zero_apply, zero_add]
    dsimp only at d2
    rw [hmid1, hmid2, hv0_eq, hv1_eq] at d2
    linarith [dist_triangle
      (iteratedFDeriv ℝ r (WaveEvolution.datum c.chart.coframe (fun _ => 0) (fun _ => 0)) x)
      (iteratedFDeriv ℝ r (WaveEvolution.datum c.chart.coframe
        (fun _ => WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) (fun _ : Fin 1 => (0 : ℝ)) ε)) (fun _ => 0)) x)
      (iteratedFDeriv ℝ r (WaveEvolution.datum c.chart.coframe v₀ v₁) x)]
  have hv₀_sm : ContDiffOn ℝ ∞ v₀ Ω :=
    (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toContinuousLinearMap.contDiff.comp_contDiffOn
      (contDiffOn_pi.2 fun j => by
        cases j using Fin.lastCases with
        | last =>
          have heq : (fun x => v₀ x (Fin.last 1)) = fun _ => ε :=
            funext fun x => by dsimp only [v₀, WithLp.ofLp_toLp]; exact Fin.snoc_last (α := fun _ => ℝ) _ _
          change ContDiffOn ℝ ∞ (fun x => v₀ x (Fin.last 1)) Ω
          rw [heq]; exact contDiffOn_const
        | cast i =>
          have heq : (fun x => v₀ x i.castSucc) = fun x => α * f₀ x i :=
            funext fun x => by dsimp only [v₀, WithLp.ofLp_toLp]; exact Fin.snoc_castSucc (α := fun _ => ℝ) _ _ _
          change ContDiffOn ℝ ∞ (fun x => v₀ x i.castSucc) Ω
          rw [heq]
          exact contDiffOn_const.mul
            ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).contDiff.comp_contDiffOn hf₀))
  have hv₁_sm : ContDiffOn ℝ ∞ v₁ Ω :=
    (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toContinuousLinearMap.contDiff.comp_contDiffOn
      (contDiffOn_pi.2 fun j => by
        cases j using Fin.lastCases with
        | last =>
          have heq : (fun x => v₁ x (Fin.last 1)) = fun _ => (0 : ℝ) :=
            funext fun x => by dsimp only [v₁, WithLp.ofLp_toLp]; exact Fin.snoc_last (α := fun _ => ℝ) _ _
          change ContDiffOn ℝ ∞ (fun x => v₁ x (Fin.last 1)) Ω
          rw [heq]; exact contDiffOn_const
        | cast i =>
          have heq : (fun x => v₁ x i.castSucc) = fun x => α * f₁ x i :=
            funext fun x => by dsimp only [v₁, WithLp.ofLp_toLp]; exact Fin.snoc_castSucc (α := fun _ => ℝ) _ _ _
          change ContDiffOn ℝ ∞ (fun x => v₁ x i.castSucc) Ω
          rw [heq]
          exact contDiffOn_const.mul
            ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).contDiff.comp_contDiffOn hf₁))
  have hsol := c.solution hsymW Metric.isOpen_ball hv₀_sm hv₁_sm hnear
  let w := c.field v₀ v₁
  have hbig (t : ℝ) (ht : t ∈ Icc (-T) T) (x : Vec3) (hx : ∀ j : Fin 3, x j ∈ Icc (-R) R) :
      splitChart.symm (t, x) ∈ c.domain := by
    change splitChart (splitChart.symm (t, x)) ∈ Ioo (-c.τ) c.τ ×ˢ Metric.ball 0 c.τ
    have hsp : splitChart (splitChart.symm (t, x)) = (t, x) :=
      splitChart.apply_symm_apply (t, x)
    rw [hsp]
    have hTle : T ≤ c.τ / 8 := min_le_left _ _
    refine ⟨⟨by linarith [ht.1, c.positive], by linarith [ht.2, c.positive]⟩, ?_⟩
    rw [Metric.mem_ball, dist_zero_right]
    have hRle : R ≤ c.τ / 2 := min_le_left _ _
    have hsq : ‖x‖ ^ 2 < c.τ ^ 2 := by
      rw [norm_sq_vec3]
      have hb (j : Fin 3) : (x j) ^ 2 ≤ R ^ 2 := by
        have := abs_le.2 (hx j); nlinarith [sq_abs (x j), abs_nonneg (x j)]
      calc ∑ i : Fin 3, (x i) ^ 2 ≤ ∑ _ : Fin 3, R ^ 2 := Finset.sum_le_sum fun j _ => hb j
        _ = 3 * R ^ 2 := by simp
        _ < c.τ ^ 2 := by
          have hRpos : 0 < R := lt_min (by linarith [c.positive]) (by linarith)
          nlinarith [c.positive, hRpos, hRle]
    nlinarith [norm_nonneg x, c.positive]
  have oDom : IsOpen c.domain :=
    (isOpen_Ioo.prod Metric.isOpen_ball).preimage splitChart.continuous
  have hr₀_pos : 0 < r₀ := lt_min (by linarith [c.positive]) (by linarith)
  have hinit_z (x : Vec3) (hx : ∑ i : Fin 3, (x i) ^ 2 ≤ r₀ ^ 2) :
      w (splitChart.symm (0, x)) (Fin.last 1) = ε ∧ chartJet (fun y => w y (Fin.last 1)) (splitChart.symm (0, x)) 0 = 0 := by
    have hnorm_le : ‖x‖ ≤ r₀ := by
      have : ‖x‖ ^ 2 ≤ r₀ ^ 2 := by rwa [norm_sq_vec3]
      nlinarith [norm_nonneg x, hr₀_pos]
    have hxΩ : x ∈ Ω := by
      rw [Metric.mem_ball, dist_zero_right]
      exact lt_of_le_of_lt hnorm_le (lt_of_le_of_lt (min_le_right _ _) (by linarith))
    have hpack0 : splitChart.symm (0, x) = initialSlice x := by
      apply splitChart.injective
      rw [splitChart.apply_symm_apply, WaveEvolution.split_initial]
    have hmem_d : initialSlice x ∈ c.domain := by
      rw [← hpack0]
      refine hbig 0 ⟨neg_nonpos.2 hT_pos.le, hT_pos.le⟩ x fun j => ?_
      have h1 : (x j) ^ 2 ≤ r₀ ^ 2 :=
        (Finset.single_le_sum (fun i _ => sq_nonneg (x i)) (Finset.mem_univ j)).trans hx
      have hr₀R : r₀ ≤ R := le_min (by linarith [min_le_left (c.τ / 3) (rU / 2)]) (by linarith [min_le_right (c.τ / 3) (rU / 2)])
      have hR_pos : 0 < R := lt_of_lt_of_le hr₀_pos hr₀R
      exact abs_le.1 (by nlinarith [sq_abs (x j), abs_nonneg (x j)])
    obtain ⟨h0, h1⟩ := hsol.2.2.2 x hxΩ hmem_d
    rw [hpack0]
    refine ⟨?_, ?_⟩
    · have h0k := congrFun (congrArg WithLp.ofLp h0) (Fin.last 1)
      dsimp only [w]
      rw [h0k]
      dsimp only [v₀, WithLp.ofLp_toLp]
      exact Fin.snoc_last (α := fun _ => ℝ) _ _
    · have hdw_i := (hsol.2.1.contDiffAt (oDom.mem_nhds hmem_d)).differentiableAt (by simp)
      have hproj : (EuclideanSpace.proj (Fin.last 1) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).comp
          (fderiv ℝ (c.field v₀ v₁) (initialSlice x)) =
          fderiv ℝ (fun z => c.field v₀ v₁ z (Fin.last 1)) (initialSlice x) :=
        ((EuclideanSpace.proj (Fin.last 1) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt.comp
          (initialSlice x) hdw_i.hasFDerivAt).fderiv.symm
      have h1k := congrFun (congrArg WithLp.ofLp h1) (Fin.last 1)
      have happ := congrArg (fun L : Vec4 →L[ℝ] ℝ => L (EuclideanSpace.single 0 1)) hproj
      exact happ.symm.trans (h1k.trans (by dsimp only [v₁, WithLp.ofLp_toLp]; exact Fin.snoc_last (α := fun _ => ℝ) _ _))
  have hTr₀ : T < r₀ / 2 := by
    dsimp only [T, r₀]
    rw [← min_div_div_right (by norm_num : (0 : ℝ) ≤ 2)]
    exact lt_min (lt_of_le_of_lt (min_le_left _ _) (by linarith [c.positive]))
      (lt_of_le_of_lt (min_le_right _ _) (by linarith))
  have hr₀R : r₀ < R := by
    have h1 : min (c.τ / 3) (rU / 2) < c.τ / 2 := lt_of_le_of_lt (min_le_left _ _) (by linarith [c.positive])
    have h2 : min (c.τ / 3) (rU / 2) < rU * 3 / 4 := lt_of_le_of_lt (min_le_right _ _) (by linarith)
    exact lt_min h1 h2
  have hpos_z := dummy_shift_constant (m := 1) (gInv := gInv) (B := B) (U := U₀) (ε := ε)
    hT_pos.le hTr₀ hr₀R
    oDom (fun t ht x hx => hbig t ⟨by linarith [ht.1, hT_pos], ht.2⟩ x hx)
    hsol.2.1 (fun y hy => (hsol.2.2.1 y hy).1)
    (fun a b => (hg_sm a b).mono fun y hy => (hrU_sub hy).1)
    (fun y hy => hg_sym _ (hrU_sub hy).1)
    (fun y hy => (hrU_sub hy).2)
    (fun y hy => (hsol.2.2.1 y hy).2) hinit_z
  have hneg_z := dummy_shift_constant_neg (m := 1) (gInv := gInv) (B := B) (U := U₀) (ε := ε)
    hT_pos.le hTr₀ hr₀R
    oDom (fun t ht x hx => hbig t ⟨ht.1, by linarith [ht.2, hT_pos]⟩ x hx)
    hsol.2.1 (fun y hy => (hsol.2.2.1 y hy).1)
    (fun a b => (hg_sm a b).mono fun y hy => (hrU_sub hy).1)
    (fun y hy => hg_sym _ (hrU_sub hy).1)
    (fun y hy => (hrU_sub hy).2)
    (fun y hy => (hsol.2.2.1 y hy).2) hinit_z
  let box := {y : Vec4 | y 0 ∈ Ioo (-ε - δ₀) δ₀ ∧ (splitChart y).2 ∈ Metric.ball 0 δ₀}
  have oBox : IsOpen box :=
    (isOpen_Ioo.preimage (EuclideanSpace.proj (0 : Fin 4)).continuous).inter
      (Metric.isOpen_ball.preimage spacePart_contDiff'.continuous)
  have hmap_box (y : Vec4) (hy : y ∈ box) : timeShift y (-ε) ∈ c.domain := by
    change splitChart (timeShift y (-ε)) ∈ Ioo (-c.τ) c.τ ×ˢ Metric.ball 0 c.τ
    have hsp : splitChart (timeShift y (-ε)) = (y 0 + ε, (splitChart y).2) :=
      Prod.ext (by simp [WaveEvolution.split_time, timeShift, EuclideanSpace.single])
        (by ext i; simp [WaveEvolution.split_space, timeShift, EuclideanSpace.single])
    rw [hsp]
    have hδle : δ₀ ≤ c.τ / 16 := min_le_left _ _
    have hTle : T ≤ c.τ / 8 := min_le_left _ _
    have ht1 : -c.τ < y 0 + ε := by linarith [hy.1.1, c.positive, hδle]
    have ht2 : y 0 + ε < c.τ := by linarith [hy.1.2, hε.2, hε₀_le, hTle, hδle, c.positive]
    refine ⟨⟨ht1, ht2⟩, Metric.ball_subset_ball (by linarith [c.positive]) hy.2⟩
  have hz_box (y : Vec4) (hy : y ∈ box) : w (timeShift y (-ε)) (Fin.last 1) = ε := by
    have heq_p : timeShift y (-ε) = splitChart.symm ((y 0 + ε), (splitChart y).2) := by
      apply splitChart.injective
      rw [splitChart.apply_symm_apply]
      exact Prod.ext (by simp [WaveEvolution.split_time, timeShift, EuclideanSpace.single])
        (by ext i; simp [WaveEvolution.split_space, timeShift, EuclideanSpace.single])
    rw [heq_p]
    have ht_lo : -T ≤ y 0 + ε := by linarith [hy.1.1, hδ₀_le_T2, hT_pos]
    have ht_hi : y 0 + ε ≤ T := by linarith [hy.1.2, hε.2, hε₀_le, hδ₀_le_T2]
    have hxlt : ∑ i : Fin 3, ((splitChart y).2 i) ^ 2 < (r₀ - 2 * |y 0 + ε|) ^ 2 := by
      rw [← norm_sq_vec3]
      have hn : ‖(splitChart y).2‖ < δ₀ := by simpa [Metric.mem_ball, dist_zero_right] using hy.2
      have hbound : δ₀ ≤ r₀ - 2 * |y 0 + ε| := by
        have hab : |y 0 + ε| ≤ T := abs_le.2 ⟨ht_lo, ht_hi⟩
        have h1 : δ₀ ≤ r₀ - 2 * T := by
          have ha : min (c.τ / 16) (rU / 16) ≤ c.τ / 3 - 2 * T := by
            have := min_le_left (c.τ / 16) (rU / 16); have := min_le_left (c.τ / 8) (rU / 8); linarith [c.positive]
          have hb : min (c.τ / 16) (rU / 16) ≤ rU / 2 - 2 * T := by
            have := min_le_right (c.τ / 16) (rU / 16); have := min_le_right (c.τ / 8) (rU / 8); linarith
          exact le_sub_iff_add_le.2 (by exact le_min (by linarith) (by linarith))
        linarith
      nlinarith [norm_nonneg ((splitChart y).2)]
    by_cases hs : 0 ≤ y 0 + ε
    · rw [abs_of_nonneg hs] at hxlt
      exact hpos_z (y 0 + ε) ⟨hs, ht_hi⟩ ((splitChart y).2) hxlt
    · rw [abs_of_neg (lt_of_not_ge hs)] at hxlt
      exact hneg_z (y 0 + ε) ⟨ht_lo, le_of_not_ge hs⟩ ((splitChart y).2) (by linarith)
  let v (y : Vec4) : ℝ := α⁻¹ * w (timeShift y (-ε)) (0 : Fin 1).castSucc
  refine ⟨v, ?_, ?_, ?_⟩
  · exact contDiffOn_const.mul
      (((EuclideanSpace.proj (0 : Fin 1).castSucc : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff.comp_contDiffOn
        hsol.2.1).comp
        (timeShift_contDiff.comp (contDiff_id.prodMk contDiff_const)).contDiffOn hmap_box)
  · intro y hy
    have hraw := linear_wave_of_shifted_eq oDom oBox hmap_box hz_box (fun z hz => (hsol.2.2.1 z hz).2) hsol.2.1 (0 : Fin 1) hy
    have hd1 (a : Fin 4) : chartJet v y a = α⁻¹ * chartJet (fun z => w (timeShift z (-ε)) (0 : Fin 1).castSucc) y a := by
      have hd : DifferentiableAt ℝ (fun z => w (timeShift z (-ε)) (0 : Fin 1).castSucc) y :=
        ((((EuclideanSpace.proj (0 : Fin 1).castSucc : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff.comp_contDiffOn
          hsol.2.1).comp (timeShift_contDiff.comp (contDiff_id.prodMk contDiff_const)).contDiffOn hmap_box).contDiffAt
          (oBox.mem_nhds hy)).differentiableAt (by simp)
      change fderiv ℝ (fun z => α⁻¹ * w (timeShift z (-ε)) (0 : Fin 1).castSucc) y _ = _
      rw [fderiv_const_mul hd α⁻¹]; simp [chartJet]
    have hd2 (a b : Fin 4) : chartJet ((fun _pd_y => chartJet v _pd_y b)) y a =
        α⁻¹ * chartJet ((fun _pd_y => chartJet (fun z => w (timeShift z (-ε)) (0 : Fin 1).castSucc) _pd_y b)) y a := by
      have hev : (fun _pd_y => chartJet v _pd_y b) =ᶠ[𝓝 y]
          fun r => α⁻¹ * chartJet (fun z => w (timeShift z (-ε)) (0 : Fin 1).castSucc) r b :=
        Filter.mem_of_superset (oBox.mem_nhds hy) fun r hr => by
          have hd : DifferentiableAt ℝ (fun z => w (timeShift z (-ε)) (0 : Fin 1).castSucc) r :=
            ((((EuclideanSpace.proj (0 : Fin 1).castSucc : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff.comp_contDiffOn
              hsol.2.1).comp (timeShift_contDiff.comp (contDiff_id.prodMk contDiff_const)).contDiffOn hmap_box).contDiffAt
              (oBox.mem_nhds hr)).differentiableAt (by simp)
          change fderiv ℝ (fun z => α⁻¹ * w (timeShift z (-ε)) (0 : Fin 1).castSucc) r _ = _
          rw [fderiv_const_mul hd α⁻¹]; simp [chartJet]
      have hdb : DifferentiableAt ℝ ((fun _pd_y => chartJet (fun z => w (timeShift z (-ε)) (0 : Fin 1).castSucc) _pd_y b)) y :=
        ((((EuclideanSpace.proj (0 : Fin 1).castSucc : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff.comp_contDiffOn
          hsol.2.1).comp (timeShift_contDiff.comp (contDiff_id.prodMk contDiff_const)).contDiffOn hmap_box).contDiffAt
          (oBox.mem_nhds hy)).fderiv_right (m := 1) (by simp) |>.clm_apply contDiffAt_const |>.differentiableAt (by simp)
      change fderiv ℝ ((fun _pd_y => chartJet v _pd_y b)) y _ = _
      rw [hev.fderiv_eq, fderiv_const_mul hdb α⁻¹]; simp [chartJet]
    simp_rw [hd2, hd1]
    have hL : ∑ a : Fin 4, ∑ b : Fin 4, gInv y a b * (α⁻¹ * chartJet ((fun _pd_y => chartJet (fun z => w (timeShift z (-ε)) (0 : Fin 1).castSucc) _pd_y b)) y a) =
        α⁻¹ * ∑ a : Fin 4, ∑ b : Fin 4, gInv y a b * chartJet ((fun _pd_y => chartJet (fun z => w (timeShift z (-ε)) (0 : Fin 1).castSucc) _pd_y b)) y a := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ => by ring
    have hR : ∑ a : Fin 4, B y a * (α⁻¹ * chartJet (fun z => w (timeShift z (-ε)) (0 : Fin 1).castSucc) y a) =
        α⁻¹ * ∑ a : Fin 4, B y a * chartJet (fun z => w (timeShift z (-ε)) (0 : Fin 1).castSucc) y a := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by ring
    rw [hL, hR, hraw]
  · intro x hx
    have hxΩ : x ∈ Ω := Metric.ball_subset_ball (by have := min_le_right (c.τ / 16) (rU / 16); linarith) hx
    have hsh : timeShift (splitChart.symm ((-ε), x)) (-ε) = initialSlice x := by
      rw [timeShift_pack4, show -ε - -ε = 0 by ring]
      apply splitChart.injective
      rw [splitChart.apply_symm_apply, WaveEvolution.split_initial]
    have hmem : splitChart.symm ((-ε), x) ∈ box :=
      ⟨⟨by rw [← WaveEvolution.split_time, splitChart.apply_symm_apply]; linarith,
        by rw [← WaveEvolution.split_time, splitChart.apply_symm_apply]; linarith [hε.1]⟩,
       by rw [splitChart.apply_symm_apply]; exact hx⟩
    have hinit_mem : initialSlice x ∈ c.domain := by rw [← hsh]; exact hmap_box _ hmem
    obtain ⟨h0, h1⟩ := hsol.2.2.2 x hxΩ hinit_mem
    have heu0 := radialExtend_eqOn δ₀ hδ₀_pos u₀ hx
    have heu1 := radialExtend_eqOn δ₀ hδ₀_pos u₁ hx
    refine ⟨?_, ?_⟩
    · change α⁻¹ * c.field v₀ v₁ (timeShift (splitChart.symm ((-ε), x)) (-ε)) (0 : Fin 1).castSucc = u₀ x
      rw [hsh, h0]
      simp [v₀, f₀, eu₀, heu0, hα_pos.ne']
    · have hdw : DifferentiableAt ℝ (fun z => w z (0 : Fin 1).castSucc) (timeShift (splitChart.symm ((-ε), x)) (-ε)) :=
        (((EuclideanSpace.proj (0 : Fin 1).castSucc : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff.comp_contDiffOn
          hsol.2.1).contDiffAt (oDom.mem_nhds (hmap_box _ hmem))).differentiableAt (by simp)
      have htr : HasFDerivAt (fun r : Vec4 => timeShift r (-ε)) (ContinuousLinearMap.id ℝ Vec4) (splitChart.symm ((-ε), x)) := by
        have : (fun r : Vec4 => timeShift r (-ε)) = fun r => r + ε • EuclideanSpace.single 0 1 := by
          ext r a; simp [timeShift]
        rw [this]; exact (hasFDerivAt_id _).add_const _
      have hcomp := (hdw.hasFDerivAt.comp (splitChart.symm ((-ε), x)) htr).fderiv
      have hd_v : chartJet v (splitChart.symm ((-ε), x)) 0 =
          α⁻¹ * chartJet (fun z => w z (0 : Fin 1).castSucc) (initialSlice x) 0 := by
        have hcomp_d : DifferentiableAt ℝ (fun r => w (timeShift r (-ε)) (0 : Fin 1).castSucc) (splitChart.symm ((-ε), x)) :=
          (HasFDerivAt.comp (g := fun z => w z (0 : Fin 1).castSucc) (splitChart.symm ((-ε), x)) hdw.hasFDerivAt htr).differentiableAt
        change fderiv ℝ (fun z => α⁻¹ * w (timeShift z (-ε)) (0 : Fin 1).castSucc) (splitChart.symm ((-ε), x)) _ = _
        rw [fderiv_const_mul hcomp_d α⁻¹]
        simp only [smul_apply, smul_eq_mul]
        change α⁻¹ * (fderiv ℝ ((fun z => w z (0 : Fin 1).castSucc) ∘ fun r => timeShift r (-ε)) _ _) = _
        rw [hcomp, hsh]; rfl
      rw [hd_v]
      have hdw_vec := (hsol.2.1.contDiffAt (oDom.mem_nhds hinit_mem)).differentiableAt (by simp)
      have hproj : (EuclideanSpace.proj (0 : Fin 1).castSucc : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).comp
          (fderiv ℝ (c.field v₀ v₁) (initialSlice x)) =
          fderiv ℝ (fun z => c.field v₀ v₁ z (0 : Fin 1).castSucc) (initialSlice x) :=
        ((EuclideanSpace.proj (0 : Fin 1).castSucc : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt.comp
          (initialSlice x) hdw_vec.hasFDerivAt).fderiv.symm
      have h1k : chartJet (fun z => w z (0 : Fin 1).castSucc) (initialSlice x) 0 = v₁ x (0 : Fin 1).castSucc := by
        have h := congrFun (congrArg WithLp.ofLp h1) (0 : Fin 1).castSucc
        have happ := congrArg (fun L : Vec4 →L[ℝ] ℝ => L (EuclideanSpace.single 0 1)) hproj
        exact happ.symm.trans h
      rw [h1k]; simp [v₁, f₁, eu₁, heu1, hα_pos.ne']


/-- **Harmonic coordinates on a fixed neighborhood with uniform Jacobian bound.**
Given a smooth inverse Lorentzian metric `gInv` and smooth first-order forcing
`B` on an open neighborhood `U` of `0 ∈ Vec4` with `gInv 0 = minkowskiMat`,
there exist fixed `ε₀, δ₀ > 0` such that for every `ε ∈ (0, ε₀)`, there is a
smooth map `u : Vec4 → Vec4` on `box := {y 0 ∈ (-ε - δ₀, δ₀), ‖(splitChart y).2‖ < δ₀}`
whose four components solve `gInv^{ab} ∂_a ∂_b u^k = B^a ∂_a u^k`, with
`u(-ε, x) = (-ε, x)`, `∂₀ u(-ε, x) = e₀`, and `‖fderiv ℝ u y - id‖ ≤ η`. -/
theorem exists_harmonic_coords_near_zero
    {gInv : Vec4 → Matrix (Fin 4) (Fin 4) ℝ}
    {B : Vec4 → Fin 4 → ℝ}
    {U : Set Vec4} (oU : IsOpen U) (h0U : (0 : Vec4) ∈ U)
    (hg_sm : ∀ a b, ContDiffOn ℝ ∞ (fun y => gInv y a b) U)
    (hg_sym : ∀ y ∈ U, (gInv y).IsSymm)
    (hg_0 : gInv 0 = minkowskiMat)
    (hB_sm : ∀ a, ContDiffOn ℝ ∞ (fun y => B y a) U)
    {η : ℝ} (hη : 0 < η) :
    ∃ ε₀ δ₀ : ℝ, 0 < ε₀ ∧ 0 < δ₀ ∧
      ∀ (ε : ℝ), ε ∈ Ioo 0 ε₀ →
      ∃ u : Vec4 → Vec4,
        let box := {y : Vec4 | y 0 ∈ Ioo (-ε - δ₀) δ₀ ∧ (splitChart y).2 ∈ Metric.ball 0 δ₀}
        ContDiffOn ℝ ∞ u box ∧
        (∀ y ∈ box, ∀ k : Fin 4,
          ∑ a : Fin 4, ∑ b : Fin 4, gInv y a b * chartJet ((fun _pd_y => chartJet (fun z => u z k) _pd_y b)) y a =
            ∑ a : Fin 4, B y a * chartJet (fun z => u z k) y a) ∧
        (∀ x ∈ Metric.ball 0 δ₀,
          u (splitChart.symm ((-ε), x)) = splitChart.symm ((-ε), x) ∧
          ∀ k : Fin 4, chartJet (fun z => u z k) (splitChart.symm ((-ε), x)) 0 = if k = 0 then 1 else 0) ∧
        (∀ y ∈ box, ‖fderiv ℝ u y - ContinuousLinearMap.id ℝ Vec4‖ ≤ η) := by
  have hclose_ev : ∀ᶠ y in 𝓝 (0 : Vec4), y ∈ U ∧ ∀ a b : Fin 4, |gInv y a b - minkowskiMat a b| ≤ 1 / 64 := by
    refine Filter.inter_mem (oU.mem_nhds h0U) ?_
    change ∀ᶠ x in 𝓝 (0 : Vec4), ∀ a b : Fin 4, |gInv x a b - minkowskiMat a b| ≤ 1 / 64
    rw [Filter.eventually_all]; intro a; rw [Filter.eventually_all]; intro b
    have hc := ((hg_sm a b).continuousOn.continuousAt (oU.mem_nhds h0U)).tendsto
    have hmem : ∀ᶠ r in 𝓝 (gInv 0 a b), |r - minkowskiMat a b| ≤ 1 / 64 := by
      rw [hg_0]
      exact Filter.mem_of_superset (Metric.ball_mem_nhds _ (by norm_num : (0 : ℝ) < 1 / 64))
        fun r hr => by have h := hr; rw [Metric.mem_ball, Real.dist_eq] at h; exact h.le
    exact hc hmem
  obtain ⟨rU, hrU_pos, hrU_sub⟩ := Metric.mem_nhds_iff.1 hclose_ev
  let U₀ : Set Vec4 := Metric.ball 0 rU
  let W : Set (Vec4 × EuclideanSpace ℝ (Fin 5)) := {q | timeShift q.1 (q.2 (Fin.last 4)) ∈ U₀}
  have oW : IsOpen W := Metric.isOpen_ball.preimage (timeShift_contDiff.continuous.comp
    (continuous_fst.prodMk ((EuclideanSpace.proj (Fin.last 4)).continuous.comp continuous_snd)))
  let Ω : Set Vec3 := Metric.ball 0 rU
  let b₀ : Vec3 → Vec4 := fun x => splitChart.symm (0, x)
  let b₁ : Vec3 → Vec4 := fun _ => EuclideanSpace.single (0 : Fin 4) (1 : ℝ)
  let pad0 (c : ℝ) (x : Vec3) : EuclideanSpace ℝ (Fin 5) :=
    WithLp.toLp 2 (Fin.snoc (b₀ x).ofLp c)
  let pad1 : Vec3 → EuclideanSpace ℝ (Fin 5) := fun x =>
    WithLp.toLp 2 (Fin.snoc (b₁ x).ofLp 0)
  have hb₀_sm : ContDiff ℝ ∞ b₀ := splitChart.symm.contDiff.comp (contDiff_const.prodMk contDiff_id)
  have hpad0_sm (c : ℝ) : ContDiff ℝ ∞ (pad0 c) :=
    (WithLp.linearEquiv 2 ℝ (Fin 5 → ℝ)).symm.toContinuousLinearMap.contDiff.comp
      (contDiff_pi.2 fun j => by
        cases j using Fin.lastCases with
        | last =>
          change ContDiff ℝ ∞ (fun x => Fin.snoc (α := fun _ => ℝ) (b₀ x).ofLp c (Fin.last 4))
          simpa only [Fin.snoc_last] using (contDiff_const (c := c))
        | cast k =>
          have heq : (fun x => Fin.snoc (α := fun _ => ℝ) (b₀ x).ofLp c k.castSucc) = fun x => (b₀ x).ofLp k :=
            funext fun x => Fin.snoc_castSucc _ _ _
          change ContDiff ℝ ∞ (fun x => Fin.snoc (α := fun _ => ℝ) (b₀ x).ofLp c k.castSucc)
          rw [heq]
          exact (EuclideanSpace.proj k : Vec4 →L[ℝ] ℝ).contDiff.comp hb₀_sm)
  have hpad1_sm : ContDiff ℝ ∞ pad1 := by
    change ContDiff ℝ ∞ (fun _ : Vec3 => WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) (EuclideanSpace.single (0 : Fin 4) (1 : ℝ)).ofLp 0))
    exact contDiff_const
  have h0W : (initialSlice 0, pad0 0 0) ∈ W := by
    have hz : pad0 0 0 (Fin.last 4) = 0 := by change Fin.snoc (α := fun _ => ℝ) (b₀ 0).ofLp 0 (Fin.last 4) = 0; exact Fin.snoc_last _ _
    change timeShift (initialSlice 0) (pad0 0 0 (Fin.last 4)) ∈ U₀
    rw [hz, timeShift_initialSlice_zero]; exact Metric.mem_ball_self hrU_pos
  have hsA : ∀ i j, ContDiffOn ℝ ∞ (fun q => shiftedPrincipal 4 gInv q i j) W := fun i j =>
    ((hg_sm i j).mono fun y hy => (hrU_sub hy).1).comp
      (timeShift_contDiff.comp (contDiff_fst.prodMk
        ((EuclideanSpace.proj (Fin.last 4) : EuclideanSpace ℝ (Fin 5) →L[ℝ] ℝ).contDiff.comp contDiff_snd))).contDiffOn
      (fun _ hq => hq)
  have hsF : ContDiffOn ℝ ∞ (shiftedSource 4 B) {q | (q.1, q.2.1) ∈ W} := by
    refine (WithLp.linearEquiv 2 ℝ (Fin 5 → ℝ)).symm.toContinuousLinearMap.contDiff.comp_contDiffOn ?_
    rw [contDiffOn_pi]; intro k; cases k using Fin.lastCases with
    | last => simpa [shiftedSource] using contDiffOn_const
    | cast i =>
      simp only [Fin.castSucc_ne_last, ↓reduceIte]
      refine ContDiffOn.sum fun a _ => ?_
      have hq21 : ContDiff ℝ ∞ (fun q : Vec4 × EuclideanSpace ℝ (Fin 5) ×
          (Fin 4 → EuclideanSpace ℝ (Fin 5)) => q.2.1 (Fin.last 4)) :=
        (EuclideanSpace.proj (Fin.last 4) : EuclideanSpace ℝ (Fin 5) →L[ℝ] ℝ).contDiff.comp
          (contDiff_fst.comp contDiff_snd)
      have hB' : ContDiffOn ℝ ∞ (fun q : Vec4 × EuclideanSpace ℝ (Fin 5) ×
          (Fin 4 → EuclideanSpace ℝ (Fin 5)) => B (timeShift q.1 (q.2.1 (Fin.last 4))) a)
          {q | (q.1, q.2.1) ∈ W} :=
        ((hB_sm a).mono fun y hy => (hrU_sub hy).1).comp
          (timeShift_contDiff.comp (contDiff_fst.prodMk hq21)).contDiffOn (fun _ hq => hq)
      have hJ' : ContDiffOn ℝ ∞ (fun q : Vec4 × EuclideanSpace ℝ (Fin 5) ×
          (Fin 4 → EuclideanSpace ℝ (Fin 5)) => q.2.2 a i.castSucc) {q | (q.1, q.2.1) ∈ W} :=
        (((EuclideanSpace.proj i.castSucc : EuclideanSpace ℝ (Fin 5) →L[ℝ] ℝ).comp
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => EuclideanSpace ℝ (Fin 5)) a)).contDiff.comp
            (contDiff_snd.comp contDiff_snd)).contDiffOn
      simpa [shiftedSource] using hB'.mul hJ'
  have hsymW : ∀ q ∈ W, (shiftedPrincipal 4 gInv q).IsSymm := fun q hq => hg_sym _ (hrU_sub hq).1
  have h0eq : shiftedPrincipal 4 gInv (initialSlice 0, pad0 0 0) = minkowskiMat := by
    have hz : pad0 0 0 (Fin.last 4) = 0 := by change Fin.snoc (α := fun _ => ℝ) (b₀ 0).ofLp 0 (Fin.last 4) = 0; exact Fin.snoc_last _ _
    change gInv (timeShift (initialSlice 0) (pad0 0 0 (Fin.last 4))) = minkowskiMat
    rw [hz, timeShift_initialSlice_zero, hg_0]
  obtain ⟨c⟩ := WaveEvolution.construction_exists (shiftedPrincipal 4 gInv) (shiftedSource 4 B)
    Ω W 0 (pad0 0) pad1 Metric.isOpen_ball (Metric.mem_ball_self hrU_pos) oW h0W
    (hpad0_sm 0).contDiffOn hpad1_sm.contDiffOn hsA hsF hsymW
    (by rw [h0eq]; exact minkowskiMat_time) (by rw [h0eq]; exact minkowskiMat_space)
  let R : ℝ := min (c.τ / 2) (rU * 3 / 4)
  let r₀ : ℝ := min (c.τ / 3) (rU / 2)
  let T : ℝ := min (c.τ / 8) (rU / 8)
  let δ₀ : ℝ := min (c.τ / 16) (rU / 16)
  have hδ₀_pos : 0 < δ₀ := lt_min (by linarith [c.positive]) (by linarith)
  let d_of (ε : ℝ) : Vec3 → EuclideanSpace ℝ (StateIndex 5) :=
    WaveEvolution.datum c.chart.coframe (pad0 ε) pad1
  have hd_sm (ε : ℝ) : ContDiffOn ℝ ∞ (d_of ε) Ω :=
    WaveEvolution.datum_smooth c.chart.coframe (pad0 ε) pad1 Metric.isOpen_ball
      (hpad0_sm ε).contDiffOn hpad1_sm.contDiffOn (U := univ) c.chart.smooth_coframe.contDiffOn
      (fun _ _ => mem_univ _)
  have hnear_0 : JetClose c.raw.K 5 c.raw.ε (d_of 0) (d_of 0) :=
    fun r _ x _ => by simpa using c.raw.positive
  have hsol_0 := c.solution hsymW Metric.isOpen_ball (hpad0_sm 0).contDiffOn hpad1_sm.contDiffOn hnear_0
  let proj4 : EuclideanSpace ℝ (StateIndex 5) →L[ℝ] Vec4 :=
    (WithLp.linearEquiv 2 ℝ (Fin 4 → ℝ)).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun k : Fin 4 =>
        EuclideanSpace.proj ((none, k.castSucc) : StateIndex 5))
  let u_of (ε : ℝ) (y : Vec4) : Vec4 := proj4 (c.raw.S (d_of ε) (splitChart y))
  have oDom : IsOpen c.domain := (isOpen_Ioo.prod Metric.isOpen_ball).preimage splitChart.continuous
  have hdom_N (y : Vec4) (hy : y ∈ c.domain) : splitChart y ∈ c.raw.N :=
    c.tube _ ⟨hy.1.1.le, hy.1.2.le⟩ _ hy.2
  have hu_sm (ε : ℝ) : ContDiffOn ℝ ∞ (u_of ε) c.domain :=
    proj4.contDiff.comp_contDiffOn
      ((c.raw.regular (d_of ε)).comp splitChart.toContinuousLinearMap.contDiff.contDiffOn hdom_N)
  have hu_eq_field (ε : ℝ) (y : Vec4) (k : Fin 4) : u_of ε y k = c.field (pad0 ε) pad1 y k.castSucc := rfl
  -- Verify `fderiv ℝ (u_of 0) 0 = id`.
  have hfderiv_0 : fderiv ℝ (u_of 0) 0 = ContinuousLinearMap.id ℝ Vec4 := by
    have h0_mem : (0 : Vec4) ∈ c.domain := by
      have : (0 : Vec4) = initialSlice 0 := by ext a; cases a using Fin.cases <;> simp [initialSlice]
      rw [this]; exact c.mem_domain
    have hdiff := ((hu_sm 0).contDiffAt (oDom.mem_nhds h0_mem)).differentiableAt (by simp)
    apply ContinuousLinearMap.ext
    intro v
    have hv_eq : v = ∑ a : Fin 4, v a • EuclideanSpace.single a (1 : ℝ) := by
      ext b; simp [EuclideanSpace.single, Pi.single_apply]
    rw [hv_eq, map_sum, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_smul, map_smul]; congr 1
    cases a using Fin.cases with
    | zero =>
      have hinit_eq : initialSlice 0 = (0 : Vec4) := by ext b; cases b using Fin.cases <;> simp [initialSlice]
      have h1 := (hsol_0.2.2.2 0 (Metric.mem_ball_self hrU_pos) (by rwa [hinit_eq])).2
      rw [hinit_eq] at h1
      ext k
      have hk := congrFun (congrArg WithLp.ofLp h1) k.castSucc
      have hfd_k : fderiv ℝ (u_of 0) 0 (EuclideanSpace.single 0 1) k =
          chartJet (fun z => c.field (pad0 0) pad1 z k.castSucc) 0 0 := by
        have := (EuclideanSpace.proj k : Vec4 →L[ℝ] ℝ).hasFDerivAt.comp (0 : Vec4) hdiff.hasFDerivAt
        have hcomp := congrArg (fun L => L (EuclideanSpace.single 0 1)) this.fderiv
        change (fderiv ℝ (u_of 0) 0 (EuclideanSpace.single 0 1)) k =
          fderiv ℝ ((fun x : Vec4 => x k) ∘ u_of 0) 0 (EuclideanSpace.single 0 1)
        simpa [ContinuousLinearMap.comp_apply] using hcomp.symm
      rw [hfd_k]
      have hk' : chartJet (fun z => c.field (pad0 0) pad1 z k.castSucc) 0 0 = pad1 0 k.castSucc := by
        have hd := ((EuclideanSpace.proj k.castSucc : EuclideanSpace ℝ (Fin 5) →L[ℝ] ℝ).hasFDerivAt.comp (0 : Vec4)
          (((hsol_0.2.1.contDiffAt (oDom.mem_nhds h0_mem)).differentiableAt (by simp)).hasFDerivAt)).fderiv
        exact (congrArg (fun L => L (EuclideanSpace.single 0 1)) hd).trans hk
      simpa [pad1, b₁, EuclideanSpace.single, Pi.single_apply] using hk'
    | succ i =>
      have hev : (fun x : Vec3 => u_of 0 (splitChart.symm (0, x))) =ᶠ[𝓝 (0 : Vec3)] fun x => splitChart.symm (0, x) :=
        Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (lt_min c.positive hrU_pos))) fun x hx => by
          have hpk : splitChart.symm (0, x) = initialSlice x := by
            apply splitChart.injective
            rw [splitChart.apply_symm_apply, WaveEvolution.split_initial]
          have hmem_x : initialSlice x ∈ c.domain := by
            change splitChart (initialSlice x) ∈ Ioo (-c.τ) c.τ ×ˢ Metric.ball 0 c.τ
            rw [WaveEvolution.split_initial]
            exact ⟨⟨by linarith [c.positive], c.positive⟩, Metric.ball_subset_ball (min_le_left _ _) hx⟩
          have h0 := (hsol_0.2.2.2 x (Metric.ball_subset_ball (min_le_right _ _) hx) hmem_x).1
          ext k
          have hk := congrFun (congrArg WithLp.ofLp h0) k.castSucc
          rw [hu_eq_field, hpk]; simpa [pad0, b₀] using hk
      let Lin : Vec3 →L[ℝ] Vec4 :=
        { toFun := fun x => splitChart.symm (0, x)
          map_add' := fun x y => by
            apply splitChart.injective
            simp only [map_add, splitChart.apply_symm_apply, Prod.mk_add_mk, add_zero]
          map_smul' := fun r x => by
            apply splitChart.injective
            simp only [map_smul, splitChart.apply_symm_apply, RingHom.id_apply, Prod.smul_mk, smul_zero]
          cont := splitChart.symm.continuous.comp (continuous_const.prodMk continuous_id) }
      have hL0 : Lin 0 = 0 := by
        apply splitChart.injective
        simp [Lin]
      have hcomp := ((hL0.symm ▸ hdiff.hasFDerivAt).comp (0 : Vec3) Lin.hasFDerivAt).fderiv
      have hLin_s : Lin (EuclideanSpace.single i 1) = EuclideanSpace.single i.succ (1 : ℝ) := by
        apply splitChart.injective
        simp only [Lin, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
          splitChart.apply_symm_apply]
        exact Prod.ext (by simp [EuclideanSpace.single])
          (by ext j; simp [EuclideanSpace.single])
      have hsingle : fderiv ℝ (fun x : Vec3 => splitChart.symm (0, x)) 0 (EuclideanSpace.single i 1) =
          EuclideanSpace.single i.succ (1 : ℝ) := by
        have hfd := (Lin.hasFDerivAt (x := (0 : Vec3))).fderiv
        change fderiv ℝ Lin 0 (EuclideanSpace.single i 1) = _
        rw [hfd]; exact hLin_s
      have hlhs : fderiv ℝ (fun x : Vec3 => u_of 0 (splitChart.symm (0, x))) 0 (EuclideanSpace.single i 1) =
          EuclideanSpace.single i.succ (1 : ℝ) := by
        rw [hev.fderiv_eq]; exact hsingle
      have hrhs := congrArg (fun L => L (EuclideanSpace.single i 1)) hcomp
      rw [ContinuousLinearMap.comp_apply, hL0, hLin_s] at hrhs
      exact hrhs.symm.trans hlhs
  -- Pick compact neighborhood `K'` where `‖fderiv (u_of 0) y - id‖ ≤ η/2`.
  have h0_mem : (0 : Vec4) ∈ c.domain := by
    have : (0 : Vec4) = initialSlice 0 := by ext a; cases a using Fin.cases <;> simp [initialSlice]
    rw [this]; exact c.mem_domain
  have hfd0_cont : ContinuousAt (fun y : Vec4 => ‖fderiv ℝ (u_of 0) y - ContinuousLinearMap.id ℝ Vec4‖) 0 :=
    ((((hu_sm 0).contDiffAt (oDom.mem_nhds h0_mem)).fderiv_right (m := 1) (by simp)).continuousAt.sub continuousAt_const).norm
  have hfd0_small : ∀ᶠ y in 𝓝 (0 : Vec4), ‖fderiv ℝ (u_of 0) y - ContinuousLinearMap.id ℝ Vec4‖ ≤ η / 2 := by
    have hlt : ‖fderiv ℝ (u_of 0) 0 - ContinuousLinearMap.id ℝ Vec4‖ < η / 2 := by
      rw [hfderiv_0, sub_self, norm_zero]; exact half_pos hη
    exact (hfd0_cont.eventually (Iio_mem_nhds hlt)).mono fun _ h => h.le
  obtain ⟨rK, hrK_pos, hrK_sub⟩ := Metric.mem_nhds_iff.1 hfd0_small
  let T' : ℝ := min T (rK / 4)
  let δ₁ : ℝ := min δ₀ (rK / 4)
  have hT'_pos : 0 < T' := lt_min (lt_min (by linarith [c.positive]) (by linarith [hrU_pos])) (by positivity)
  have hδ₁_pos : 0 < δ₁ := lt_min hδ₀_pos (by positivity)
  let K' : Set Vec4 := {y : Vec4 | y 0 ∈ Icc (-T') T' ∧ (splitChart y).2 ∈ Metric.closedBall 0 δ₁}
  have hK'_cpt : IsCompact K' := by
    have heq : K' = (fun p : ℝ × Vec3 => splitChart.symm (p.1, p.2)) '' (Icc (-T') T' ×ˢ Metric.closedBall 0 δ₁) := by
      ext y; constructor
      · intro hy
        refine ⟨(y 0, (splitChart y).2), hy, ?_⟩
        apply splitChart.injective
        rw [splitChart.apply_symm_apply]
        exact Prod.ext (WaveEvolution.split_time y).symm rfl
      · rintro ⟨⟨t, x⟩, ⟨ht, hx⟩, rfl⟩
        exact ⟨by rw [← WaveEvolution.split_time, splitChart.apply_symm_apply]; exact ht,
               by rw [splitChart.apply_symm_apply]; exact hx⟩
    rw [heq]; exact (isCompact_Icc.prod (isCompact_closedBall 0 δ₁)).image splitChart.symm.continuous
  have hK'_dom : K' ⊆ c.domain := fun y hy => by
    change splitChart y ∈ Ioo (-c.τ) c.τ ×ˢ Metric.ball 0 c.τ
    have hsp : splitChart y = (y 0, (splitChart y).2) := by
      apply Prod.ext
      · exact WaveEvolution.split_time y
      · ext i; exact WaveEvolution.split_space y i
    rw [hsp]
    have h1 : T' ≤ T := min_le_left _ _
    have h2 : δ₁ ≤ δ₀ := min_le_left _ _
    have h3 : δ₀ ≤ c.τ / 16 := min_le_left _ _
    have hTτ : T ≤ c.τ / 8 := min_le_left _ _
    refine ⟨⟨by linarith [hy.1.1, c.positive, h1, hTτ],
             by linarith [hy.1.2, c.positive, h1, hTτ]⟩,
      Metric.closedBall_subset_ball (by linarith [c.positive]) hy.2⟩
  have hK'_fd0 (y : Vec4) (hy : y ∈ K') : ‖fderiv ℝ (u_of 0) y - ContinuousLinearMap.id ℝ Vec4‖ ≤ η / 2 := by
    refine hrK_sub ?_
    rw [Metric.mem_ball, dist_zero_right]
    have hsq : ‖y‖ ^ 2 < rK ^ 2 := by
      have hy0 : |y 0| ≤ T' := abs_le.2 hy.1
      have hs : ‖(splitChart y).2‖ ≤ δ₁ := by simpa [Metric.mem_closedBall, dist_zero_right] using hy.2
      have hTle : T' ≤ rK / 4 := min_le_right _ _
      have hδle : δ₁ ≤ rK / 4 := min_le_right _ _
      have hnorm : ‖y‖ ^ 2 = (y 0) ^ 2 + ‖(splitChart y).2‖ ^ 2 := by
        rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
            Fin.sum_univ_succ, norm_sq_vec3]
        simp [Real.norm_eq_abs, sq_abs, WaveEvolution.split_space]
      rw [hnorm]; nlinarith [sq_abs (y 0), abs_nonneg (y 0), norm_nonneg ((splitChart y).2)]
    nlinarith [norm_nonneg y]
  -- Smooth convergence gives `ε₁ > 0` with `JetClose` and `‖fderiv (u_of ε) y - fderiv (u_of 0) y‖ ≤ η/2` on `K'`.
  have hε_jet : ∃ ε_j : ℝ, 0 < ε_j ∧
      ∀ ε : ℝ, |ε| ≤ ε_j → JetClose c.raw.K 5 c.raw.ε (d_of 0) (d_of ε) := by
    obtain ⟨_, ε_j, _, hεj, hjet⟩ := jetClose_pad_small c.raw.compact Metric.isOpen_ball c.raw.subset_domain
      c.raw.positive c.chart.smooth_coframe
      (b₀ := b₀) (b₁ := b₁)
      (u₀ := fun _ => (0 : Vec4)) (u₁ := fun _ => (0 : Vec4))
      hb₀_sm.contDiffOn contDiffOn_const contDiffOn_const contDiffOn_const 0
    refine ⟨ε_j, hεj, fun ε hε => ?_⟩
    have hj := hjet 0 ε (by simp; linarith) (by simpa using hε)
    have hp0 : (fun x : Vec3 => WithLp.toLp 2 (Fin.snoc (fun i : Fin 4 => b₀ x i + 0 * (0 : ℝ)) (0 : ℝ))) = pad0 0 := by
      ext x j; cases j using Fin.lastCases <;> simp [pad0]
    have hpe : (fun x : Vec3 => WithLp.toLp 2 (Fin.snoc (fun i : Fin 4 => b₀ x i + 0 * (0 : ℝ)) ε)) = pad0 ε := by
      ext x j; cases j using Fin.lastCases <;> simp [pad0]
    have hp1 : (fun x : Vec3 => WithLp.toLp 2 (Fin.snoc (fun i : Fin 4 => b₁ x i + 0 * (0 : ℝ)) (0 : ℝ))) = pad1 := by
      ext x j; cases j using Fin.lastCases <;> simp [pad1]
    simpa [d_of, hp0, hpe, hp1] using hj
  obtain ⟨ε_j, hεj_pos, hεj⟩ := hε_jet
  have hε_fd : ∃ ε_f : ℝ, 0 < ε_f ∧ ε_f ≤ min ε_j (T' / 2) ∧
      ∀ ε : ℝ, |ε| ≤ ε_f → ∀ y ∈ K', ‖fderiv ℝ (u_of ε) y - fderiv ℝ (u_of 0) y‖ ≤ η / 2 := by
    by_contra! hbad
    have hseq_ex (n : ℕ) : ∃ p : ℝ × Vec4, |p.1| ≤ min (1 / (n + 1 : ℝ)) (min ε_j (T' / 2)) ∧
        p.2 ∈ K' ∧ η / 2 < ‖fderiv ℝ (u_of p.1) p.2 - fderiv ℝ (u_of 0) p.2‖ := by
      obtain ⟨ε, hε, y, hy, hgt⟩ := hbad (min (1 / (n + 1 : ℝ)) (min ε_j (T' / 2)))
        (lt_min (by positivity) (lt_min hεj_pos (half_pos hT'_pos))) (min_le_right _ _)
      exact ⟨(ε, y), hε, hy, hgt⟩
    choose seq hε_seq hy_seq hgt_seq using hseq_ex
    have hε_lim : Tendsto (fun n => (seq n).1) atTop (𝓝 0) :=
      squeeze_zero_norm (fun n => by rw [Real.norm_eq_abs]; exact (hε_seq n).trans (min_le_left _ _))
        tendsto_one_div_add_atTop_nhds_zero_nat
    have hconv_d : ConvergesSmoothlyOn Ω (fun n => d_of (seq n).1) (d_of 0) := by
      have hsm : ContDiffOn ℝ ∞ (fun r : ℝ × Vec3 =>
          WithLp.toLp 2 fun idx : StateIndex 5 => match idx.1 with
            | none => pad0 r.1 r.2 idx.2
            | some none => pad1 r.2 idx.2
            | some (some j) => ∑ l : Fin 3,
                c.chart.coframe (initialSlice r.2, pad0 r.1 r.2) j l *
                  Fin.snoc (α := fun _ => ℝ) (fun i : Fin 4 =>
                    fderiv ℝ (fun z => b₀ z i) r.2 (EuclideanSpace.single l 1)) (0 : ℝ) idx.2) (univ ×ˢ Ω) := by
        have hp0_s : ContDiffOn ℝ ∞ (fun r : ℝ × Vec3 => pad0 r.1 r.2) (univ ×ˢ Ω) :=
          (WithLp.linearEquiv 2 ℝ (Fin 5 → ℝ)).symm.toContinuousLinearMap.contDiff.comp_contDiffOn
            (contDiffOn_pi.2 fun j => by
              cases j using Fin.lastCases with
              | last =>
                change ContDiffOn ℝ ∞ (fun r : ℝ × Vec3 => Fin.snoc (α := fun _ => ℝ) (b₀ r.2).ofLp r.1 (Fin.last 4)) (univ ×ˢ Ω)
                simpa only [Fin.snoc_last] using (contDiff_fst : ContDiff ℝ ∞ (Prod.fst : ℝ × Vec3 → ℝ)).contDiffOn
              | cast i =>
                have hci : ContDiffOn ℝ ∞ (fun r : ℝ × Vec3 => b₀ r.2 i) (univ ×ˢ Ω) :=
                  ((EuclideanSpace.proj i : Vec4 →L[ℝ] ℝ).contDiff.comp (hb₀_sm.comp contDiff_snd)).contDiffOn
                change ContDiffOn ℝ ∞ (fun r : ℝ × Vec3 => Fin.snoc (α := fun _ => ℝ) (b₀ r.2).ofLp r.1 i.castSucc) (univ ×ˢ Ω)
                simpa only [Fin.snoc_castSucc] using hci)
        have hcf_s := c.chart.smooth_coframe.comp_contDiffOn
          ((WaveEvolution.initialSlice_smooth.comp contDiff_snd).contDiffOn.prodMk hp0_s)
        apply (contDiffOn_piLp 2).2; rintro ⟨a, idx⟩
        cases a with
        | none => exact (EuclideanSpace.proj idx : EuclideanSpace ℝ (Fin 5) →L[ℝ] ℝ).contDiff.comp_contDiffOn hp0_s
        | some a => cases a with
          | none =>
            exact ((EuclideanSpace.proj idx : EuclideanSpace ℝ (Fin 5) →L[ℝ] ℝ).contDiff.comp
              (hpad1_sm.comp contDiff_snd)).contDiffOn
          | some j =>
            have hterm (l : Fin 3) : ContDiffOn ℝ ∞ (fun r : ℝ × Vec3 =>
                c.chart.coframe (initialSlice r.2, pad0 r.1 r.2) j l *
                  Fin.snoc (α := fun _ => ℝ) (fun i : Fin 4 =>
                    fderiv ℝ (fun z => b₀ z i) r.2 (EuclideanSpace.single l 1)) (0 : ℝ) idx) (univ ×ˢ Ω) := by
              refine ((Matrix.entryLinearMap ℝ ℝ j l).toContinuousLinearMap.contDiff.comp_contDiffOn hcf_s).mul ?_
              cases idx using Fin.lastCases with
              | last =>
                simpa only [Fin.snoc_last] using (contDiffOn_const : ContDiffOn ℝ ∞ (fun _ : ℝ × Vec3 => (0 : ℝ)) (univ ×ˢ Ω))
              | cast i =>
                have hfn_sm : ContDiff ℝ ∞ (fun z : Vec3 => fderiv ℝ (fun w => b₀ w i) z (EuclideanSpace.single l (1 : ℝ))) :=
                  (((EuclideanSpace.proj i : Vec4 →L[ℝ] ℝ).contDiff.comp hb₀_sm).fderiv_right (m := ∞) (by simp)).clm_apply
                    contDiff_const
                have hi : ContDiffOn ℝ ∞ (fun r : ℝ × Vec3 => fderiv ℝ (fun w => b₀ w i) r.2 (EuclideanSpace.single l (1 : ℝ))) (univ ×ˢ Ω) :=
                  (hfn_sm.comp contDiff_snd).contDiffOn
                simpa only [Fin.snoc_castSucc] using hi
            change ContDiffOn ℝ ∞ (fun r : ℝ × Vec3 => ∑ l : Fin 3,
              c.chart.coframe (initialSlice r.2, pad0 r.1 r.2) j l *
                Fin.snoc (α := fun _ => ℝ) (fun i : Fin 4 =>
                  fderiv ℝ (fun z => b₀ z i) r.2 (EuclideanSpace.single l 1)) (0 : ℝ) idx) (univ ×ˢ Ω)
            exact ContDiffOn.sum fun l _ => hterm l
      let g_d (ε : ℝ) (x : Vec3) : EuclideanSpace ℝ (StateIndex 5) :=
        WithLp.toLp 2 fun idx : StateIndex 5 => match idx.1 with
          | none => pad0 ε x idx.2
          | some none => pad1 x idx.2
          | some (some j) => ∑ l : Fin 3,
              c.chart.coframe (initialSlice x, pad0 ε x) j l *
                Fin.snoc (α := fun _ => ℝ) (fun i : Fin 4 =>
                  fderiv ℝ (fun z => b₀ z i) x (EuclideanSpace.single l 1)) (0 : ℝ) idx.2
      have heq_d (ε : ℝ) : EqOn (g_d ε) (d_of ε) Ω := by
        intro x _; ext ⟨a, idx⟩; cases a with
        | none => rfl
        | some a => cases a with
          | none => rfl
          | some j =>
            dsimp only [g_d, d_of, WaveEvolution.datum, WithLp.ofLp_toLp]
            refine Finset.sum_congr rfl fun l _ => ?_; congr 1
            cases idx using Fin.lastCases with
            | last =>
              have hc : (fun z => pad0 ε z (Fin.last 4)) = fun _ => ε := by
                ext z; dsimp only [pad0, WithLp.ofLp_toLp]; exact Fin.snoc_last (α := fun _ => ℝ) _ _
              rw [hc]; simp only [fderiv_const_apply, zero_apply, Fin.snoc_last]
            | cast i =>
              have hf : (fun z => pad0 ε z i.castSucc) = fun z => b₀ z i := by
                ext z; dsimp only [pad0, WithLp.ofLp_toLp]; exact Fin.snoc_castSucc (α := fun _ => ℝ) _ _ _
              rw [hf]; simp only [Fin.snoc_castSucc]
      intro r
      have hpt (ε : ℝ) {x : Vec3} (hx : x ∈ Ω) : iteratedFDeriv ℝ r (d_of ε) x =
          iteratedFDeriv ℝ r (g_d ε) x :=
        ((Filter.EventuallyEq.iteratedFDeriv ℝ
          (show g_d ε =ᶠ[𝓝 x] d_of ε from Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hx) (heq_d ε))
          r).self_of_nhds).symm
      have hconv_base := tendsto_iteratedFDeriv_of_contDiffOn_prod (f := g_d) Metric.isOpen_ball hsm hε_lim r
      exact (hconv_base.congr fun n y hy => (hpt (seq n).1 hy).symm).congr_right fun y hy => (hpt 0 hy).symm
    have hconv_S : ConvergesSmoothlyOn c.raw.N (fun n => c.raw.S (d_of (seq n).1)) (c.raw.S (d_of 0)) :=
      (c.raw.solve (d_of 0) (hd_sm 0) hnear_0).2.2.2 _ (fun n => hd_sm (seq n).1) hconv_d
    obtain ⟨y₀, hy₀, φ, hφ, hy_lim⟩ := hK'_cpt.tendsto_subseq (fun n => hy_seq n)
    have hS_lim : Tendsto (fun n => fderiv ℝ (c.raw.S (d_of (seq (φ n)).1)) (splitChart (seq (φ n)).2))
        atTop (𝓝 (fderiv ℝ (c.raw.S (d_of 0)) (splitChart y₀))) := by
      have hpt_lim : Tendsto (fun n => splitChart (seq (φ n)).2) atTop (𝓝 (splitChart y₀)) :=
        splitChart.continuous.continuousAt.tendsto.comp hy_lim
      rw [Metric.tendsto_nhds]; intro δ_η hδ_η
      have hcont_fd : ContinuousAt (fderiv ℝ (c.raw.S (d_of 0))) (splitChart y₀) :=
        ((c.raw.regular (d_of 0)).contDiffAt (c.raw.open_domain.mem_nhds (hdom_N y₀ (hK'_dom hy₀)))).fderiv_right
          (m := 1) (by simp) |>.continuousAt
      obtain ⟨rB, hrB_pos, hrB_sub⟩ := Metric.mem_nhds_iff.1
        (Filter.inter_mem (c.raw.open_domain.mem_nhds (hdom_N y₀ (hK'_dom hy₀)))
          (hcont_fd.eventually (Metric.ball_mem_nhds _ (half_pos hδ_η))))
      have hcb_cpt : IsCompact (Metric.closedBall (splitChart y₀) (rB / 2)) :=
        isCompact_closedBall _ _
      have hcb_sub : Metric.closedBall (splitChart y₀) (rB / 2) ⊆ c.raw.N :=
        fun q hq => (hrB_sub (Metric.closedBall_subset_ball (half_lt_self hrB_pos) hq)).1
      have hj_ev := hφ.tendsto_atTop.eventually (hconv_S.eventually_jetClose hcb_cpt hcb_sub 1 (half_pos hδ_η))
      have hball_ev := hpt_lim.eventually (Metric.ball_mem_nhds _ (half_pos hrB_pos))
      filter_upwards [hj_ev, hball_ev] with n hn hb
      have hq_cb : splitChart (seq (φ n)).2 ∈ Metric.closedBall (splitChart y₀) (rB / 2) :=
        Metric.ball_subset_closedBall hb
      have hdist_iter := hn 1 (by simp) (splitChart (seq (φ n)).2) hq_cb
      have hdist_fd : dist (fderiv ℝ (c.raw.S (d_of (seq (φ n)).1)) (splitChart (seq (φ n)).2))
          (fderiv ℝ (c.raw.S (d_of 0)) (splitChart (seq (φ n)).2)) < δ_η / 2 := by
        rw [dist_eq_norm, norm_sub_rev]
        have hc0 : ContDiffAt ℝ 1 (c.raw.S (d_of 0)) (splitChart (seq (φ n)).2) :=
          ((c.raw.regular (d_of 0)).contDiffAt (c.raw.open_domain.mem_nhds (hcb_sub hq_cb))).of_le (by simp)
        have hcn : ContDiffAt ℝ 1 (c.raw.S (d_of (seq (φ n)).1)) (splitChart (seq (φ n)).2) :=
          ((c.raw.regular (d_of (seq (φ n)).1)).contDiffAt (c.raw.open_domain.mem_nhds (hcb_sub hq_cb))).of_le (by simp)
        have hfn : ‖fderiv ℝ (c.raw.S (d_of 0)) (splitChart (seq (φ n)).2) -
            fderiv ℝ (c.raw.S (d_of (seq (φ n)).1)) (splitChart (seq (φ n)).2)‖ =
            dist (iteratedFDeriv ℝ 1 (c.raw.S (d_of 0)) (splitChart (seq (φ n)).2))
              (iteratedFDeriv ℝ 1 (c.raw.S (d_of (seq (φ n)).1)) (splitChart (seq (φ n)).2)) := by
          rw [dist_eq_norm, ← fderiv_sub (hc0.differentiableAt one_ne_zero) (hcn.differentiableAt one_ne_zero),
            ← norm_iteratedFDeriv_one, iteratedFDeriv_sub_apply hc0 hcn]
        rw [hfn]
        exact hdist_iter
      have hdist_0 : dist (fderiv ℝ (c.raw.S (d_of 0)) (splitChart (seq (φ n)).2))
          (fderiv ℝ (c.raw.S (d_of 0)) (splitChart y₀)) < δ_η / 2 :=
        (hrB_sub (Metric.ball_subset_ball (half_lt_self hrB_pos).le hb)).2
      linarith [dist_triangle
        (fderiv ℝ (c.raw.S (d_of (seq (φ n)).1)) (splitChart (seq (φ n)).2))
        (fderiv ℝ (c.raw.S (d_of 0)) (splitChart (seq (φ n)).2))
        (fderiv ℝ (c.raw.S (d_of 0)) (splitChart y₀))]
    have hu_chain (ε : ℝ) (y : Vec4) (hy : y ∈ c.domain) :
        fderiv ℝ (u_of ε) y = proj4.comp ((fderiv ℝ (c.raw.S (d_of ε)) (splitChart y)).comp
          splitChart.toContinuousLinearMap) := by
      have hdS := ((c.raw.regular (d_of ε)).contDiffAt (c.raw.open_domain.mem_nhds (hdom_N y hy))).differentiableAt (by simp)
      exact (proj4.hasFDerivAt.comp y (hdS.hasFDerivAt.comp y splitChart.toContinuousLinearMap.hasFDerivAt)).fderiv
    have hdiff_lim : Tendsto (fun n => ‖fderiv ℝ (u_of (seq (φ n)).1) (seq (φ n)).2 -
        fderiv ℝ (u_of 0) (seq (φ n)).2‖) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n => fderiv ℝ (u_of (seq (φ n)).1) (seq (φ n)).2) atTop
          (𝓝 (proj4.comp ((fderiv ℝ (c.raw.S (d_of 0)) (splitChart y₀)).comp splitChart.toContinuousLinearMap))) := by
        have hcomp_cont : Continuous (fun L : (ℝ × Vec3) →L[ℝ] EuclideanSpace ℝ (StateIndex 5) =>
            proj4.comp (L.comp splitChart.toContinuousLinearMap)) :=
          ((ContinuousLinearMap.compL ℝ Vec4 (EuclideanSpace ℝ (StateIndex 5)) Vec4 proj4).comp
            ((ContinuousLinearMap.compL ℝ Vec4 (ℝ × Vec3) (EuclideanSpace ℝ (StateIndex 5))).flip
              splitChart.toContinuousLinearMap)).continuous
        exact (hcomp_cont.continuousAt.tendsto.comp hS_lim).congr fun n =>
          (hu_chain (seq (φ n)).1 (seq (φ n)).2 (hK'_dom (hy_seq (φ n)))).symm
      have h2 : Tendsto (fun n => fderiv ℝ (u_of 0) (seq (φ n)).2) atTop
          (𝓝 (proj4.comp ((fderiv ℝ (c.raw.S (d_of 0)) (splitChart y₀)).comp splitChart.toContinuousLinearMap))) := by
        have hc := ((hu_sm 0).contDiffAt (oDom.mem_nhds (hK'_dom hy₀))).fderiv_right (m := 1) (by simp) |>.continuousAt
        rw [← hu_chain 0 y₀ (hK'_dom hy₀)]
        exact hc.tendsto.comp hy_lim
      simpa using (h1.sub h2).norm
    obtain ⟨n, hn⟩ := (hdiff_lim.eventually (Iio_mem_nhds (half_pos hη))).exists
    linarith [hgt_seq (φ n)]
  obtain ⟨ε₁, hε₁_pos, hε₁_le, hε₁_fd⟩ := hε_fd
  let δ₀' : ℝ := min δ₁ (T' / 2)
  refine ⟨ε₁, δ₀', hε₁_pos, lt_min hδ₁_pos (half_pos hT'_pos), ?_⟩
  intro ε hε
  have hnear : JetClose c.raw.K 5 c.raw.ε (d_of 0) (d_of ε) :=
    hεj ε (by rw [abs_of_pos hε.1]; exact hε.2.le.trans (hε₁_le.trans (min_le_left _ _)))
  have hsol := c.solution hsymW Metric.isOpen_ball (hpad0_sm ε).contDiffOn hpad1_sm.contDiffOn hnear
  let w := c.field (pad0 ε) pad1
  have hbig (t : ℝ) (ht : t ∈ Icc (-T) T) (x : Vec3) (hx : ∀ j : Fin 3, x j ∈ Icc (-R) R) :
      splitChart.symm (t, x) ∈ c.domain := by
    change splitChart (splitChart.symm (t, x)) ∈ Ioo (-c.τ) c.τ ×ˢ Metric.ball 0 c.τ
    have hsp : splitChart (splitChart.symm (t, x)) = (t, x) :=
      splitChart.apply_symm_apply (t, x)
    rw [hsp]
    have hTτ : T ≤ c.τ / 8 := min_le_left _ _
    refine ⟨⟨by linarith [ht.1, c.positive, hTτ],
             by linarith [ht.2, c.positive, hTτ]⟩, ?_⟩
    rw [Metric.mem_ball, dist_zero_right]
    have hsq : ‖x‖ ^ 2 < c.τ ^ 2 := by
      rw [norm_sq_vec3]
      have hb (j : Fin 3) : (x j) ^ 2 ≤ R ^ 2 := by
        have := abs_le.2 (hx j); nlinarith [sq_abs (x j), abs_nonneg (x j)]
      calc ∑ i : Fin 3, (x i) ^ 2 ≤ ∑ _ : Fin 3, R ^ 2 := Finset.sum_le_sum fun j _ => hb j
        _ = 3 * R ^ 2 := by simp
        _ < c.τ ^ 2 := by have : R ≤ c.τ / 2 := min_le_left _ _; have : 0 < R := lt_min (by linarith [c.positive]) (by linarith); nlinarith [c.positive]
    nlinarith [norm_nonneg x, c.positive]
  have hinit_z (x : Vec3) (hx : ∑ i : Fin 3, (x i) ^ 2 ≤ r₀ ^ 2) :
      w (splitChart.symm (0, x)) (Fin.last 4) = ε ∧ chartJet (fun y => w y (Fin.last 4)) (splitChart.symm (0, x)) 0 = 0 := by
    have hxB : x ∈ Metric.ball (0 : Vec3) c.τ := by
      rw [Metric.mem_ball, dist_zero_right]
      have hsq : ‖x‖ ^ 2 < c.τ ^ 2 := by
        rw [norm_sq_vec3]; have : r₀ ≤ c.τ / 3 := min_le_left _ _; have : 0 < r₀ := lt_min (by linarith [c.positive]) (by linarith); nlinarith [c.positive]
      nlinarith [norm_nonneg x, c.positive]
    have hxU : x ∈ Ω := by
      rw [Metric.mem_ball, dist_zero_right]
      have hsq : ‖x‖ ^ 2 < rU ^ 2 := by
        rw [norm_sq_vec3]; have : r₀ ≤ rU / 2 := min_le_right _ _; have : 0 < r₀ := lt_min (by linarith [c.positive]) (by linarith); nlinarith [hrU_pos]
      nlinarith [norm_nonneg x, hrU_pos]
    have hmem0 : initialSlice x ∈ c.domain := by
      change splitChart (initialSlice x) ∈ Ioo (-c.τ) c.τ ×ˢ Metric.ball 0 c.τ
      rw [WaveEvolution.split_initial]
      exact ⟨⟨by linarith [c.positive], c.positive⟩, hxB⟩
    obtain ⟨h0, h1⟩ := hsol.2.2.2 x hxU hmem0
    have hpk : splitChart.symm (0, x) = initialSlice x := by
      apply splitChart.injective
      rw [splitChart.apply_symm_apply, WaveEvolution.split_initial]
    rw [hpk]
    refine ⟨?_, ?_⟩
    · have h0k := congrFun (congrArg WithLp.ofLp h0) (Fin.last 4)
      exact h0k.trans (by dsimp only [pad0, WithLp.ofLp_toLp]; exact Fin.snoc_last (α := fun _ => ℝ) _ _)
    · have h1k := congrFun (congrArg WithLp.ofLp h1) (Fin.last 4)
      have hd_last : chartJet (fun y => w y (Fin.last 4)) (initialSlice x) 0 =
          chartJet w (initialSlice x) 0 (Fin.last 4) := by
        have hd := ((EuclideanSpace.proj (Fin.last 4) : EuclideanSpace ℝ (Fin 5) →L[ℝ] ℝ).hasFDerivAt.comp (initialSlice x)
          (((hsol.2.1.contDiffAt (oDom.mem_nhds hmem0)).differentiableAt (by simp)).hasFDerivAt)).fderiv
        exact congrArg (fun L => L (EuclideanSpace.single 0 1)) hd
      rw [hd_last]
      exact h1k.trans (by dsimp only [pad1, WithLp.ofLp_toLp]; exact Fin.snoc_last (α := fun _ => ℝ) _ _)
  have hT_nn : 0 ≤ T := (lt_min (by linarith [c.positive]) (by linarith)).le
  have hTr0 : T < r₀ / 2 := by
    dsimp only [T, r₀]
    rw [← min_div_div_right (by norm_num : (0 : ℝ) ≤ 2)]
    exact lt_min (lt_of_le_of_lt (min_le_left _ _) (by linarith [c.positive]))
      (lt_of_le_of_lt (min_le_right _ _) (by linarith [hrU_pos]))
  have hr0R : r₀ < R := by
    dsimp only [r₀, R]
    by_cases h : c.τ ≤ rU
    · calc min (c.τ / 3) (rU / 2) ≤ c.τ / 3 := min_le_left _ _
        _ < min (c.τ / 2) (rU * 3 / 4) := lt_min (by linarith [c.positive]) (by linarith [c.positive])
    · push Not at h
      calc min (c.τ / 3) (rU / 2) ≤ rU / 2 := min_le_right _ _
        _ < min (c.τ / 2) (rU * 3 / 4) := lt_min (by linarith [hrU_pos]) (by linarith [hrU_pos])
  have hpos_z := dummy_shift_constant (m := 4) (gInv := gInv) (B := B) (U := U₀) (ε := ε)
    hT_nn hTr0 hr0R
    oDom (fun t ht x hx => hbig t ⟨by linarith [ht.1, hT_nn], ht.2⟩ x hx)
    hsol.2.1 (fun y hy => (hsol.2.2.1 y hy).1)
    (fun a b => (hg_sm a b).mono fun y hy => (hrU_sub hy).1)
    (fun y hy => hg_sym _ (hrU_sub hy).1) (fun y hy => (hrU_sub hy).2)
    (fun y hy => (hsol.2.2.1 y hy).2) hinit_z
  have hneg_z := dummy_shift_constant_neg (m := 4) (gInv := gInv) (B := B) (U := U₀) (ε := ε)
    hT_nn hTr0 hr0R
    oDom (fun t ht x hx => hbig t ⟨ht.1, by linarith [ht.2, hT_nn]⟩ x hx)
    hsol.2.1 (fun y hy => (hsol.2.2.1 y hy).1)
    (fun a b => (hg_sm a b).mono fun y hy => (hrU_sub hy).1)
    (fun y hy => hg_sym _ (hrU_sub hy).1) (fun y hy => (hrU_sub hy).2)
    (fun y hy => (hsol.2.2.1 y hy).2) hinit_z
  let box := {y : Vec4 | y 0 ∈ Ioo (-ε - δ₀') δ₀' ∧ (splitChart y).2 ∈ Metric.ball 0 δ₀'}
  have oBox : IsOpen box :=
    (isOpen_Ioo.preimage (EuclideanSpace.proj (0 : Fin 4)).continuous).inter
      (Metric.isOpen_ball.preimage spacePart_contDiff'.continuous)
  have hmap_K' (y : Vec4) (hy : y ∈ box) : timeShift y (-ε) ∈ K' := by
    have h1 : δ₀' ≤ T' / 2 := min_le_right _ _
    have h2 : δ₀' ≤ δ₁ := min_le_left _ _
    have h3 : ε < T' / 2 := hε.2.trans_le (hε₁_le.trans (min_le_right _ _))
    refine ⟨⟨by simp [timeShift, EuclideanSpace.single]; linarith [hy.1.1],
             by simp [timeShift, EuclideanSpace.single]; linarith [hy.1.2]⟩, ?_⟩
    have hsp : (splitChart (timeShift y (-ε))).2 = (splitChart y).2 := by
      ext i; simp [WaveEvolution.split_space, timeShift, EuclideanSpace.single]
    rw [hsp]; exact Metric.ball_subset_closedBall (Metric.ball_subset_ball h2 hy.2)
  have hmap_dom (y : Vec4) (hy : y ∈ box) : timeShift y (-ε) ∈ c.domain := hK'_dom (hmap_K' y hy)
  have hz_box (y : Vec4) (hy : y ∈ box) : w (timeShift y (-ε)) (Fin.last 4) = ε := by
    have heq_p : timeShift y (-ε) = splitChart.symm ((y 0 + ε), (splitChart y).2) := by
      apply splitChart.injective
      rw [splitChart.apply_symm_apply]
      exact Prod.ext (by simp [WaveEvolution.split_time, timeShift, EuclideanSpace.single])
        (by ext i; simp [WaveEvolution.split_space, timeShift, EuclideanSpace.single])
    rw [heq_p]
    have hK' := hmap_K' y hy
    have hT_le : T' ≤ T := min_le_left _ _
    have hδ_le_rU : δ₁ ≤ rU / 16 := (min_le_left _ _).trans (min_le_right _ _)
    have hδ_le_τ : δ₁ ≤ c.τ / 16 := (min_le_left _ _).trans (min_le_left _ _)
    have ht_lo : -T ≤ y 0 + ε := by have := hK'.1.1; simp [timeShift, EuclideanSpace.single] at this; linarith
    have ht_hi : y 0 + ε ≤ T := by have := hK'.1.2; simp [timeShift, EuclideanSpace.single] at this; linarith
    have hxlt : ∑ i : Fin 3, ((splitChart y).2 i) ^ 2 < (r₀ - 2 * |y 0 + ε|) ^ 2 := by
      rw [← norm_sq_vec3]
      have hn : ‖(splitChart y).2‖ < δ₁ := (by simpa [Metric.mem_ball, dist_zero_right] using hy.2 : ‖(splitChart y).2‖ < δ₀').trans_le (min_le_left _ _)
      have hbound : δ₁ ≤ r₀ - 2 * |y 0 + ε| := by
        have hab : |y 0 + ε| ≤ T := abs_le.2 ⟨ht_lo, ht_hi⟩
        have hT1 : T ≤ c.τ / 8 := min_le_left _ _
        have hT2 : T ≤ rU / 8 := min_le_right _ _
        exact le_sub_iff_add_le.2 (le_min (by linarith [hδ_le_τ, hT1, hab]) (by linarith [hδ_le_rU, hT2, hab]))
      nlinarith [norm_nonneg ((splitChart y).2)]
    by_cases hs : 0 ≤ y 0 + ε
    · rw [abs_of_nonneg hs] at hxlt
      exact hpos_z (y 0 + ε) ⟨hs, ht_hi⟩ ((splitChart y).2) hxlt
    · rw [abs_of_neg (lt_of_not_ge hs)] at hxlt
      exact hneg_z (y 0 + ε) ⟨ht_lo, le_of_not_ge hs⟩ ((splitChart y).2) (by linarith)
  let v (y : Vec4) : Vec4 := u_of ε (timeShift y (-ε)) - ε • EuclideanSpace.single 0 1
  refine ⟨v, ?_, ?_, ?_, ?_⟩
  · exact ((hu_sm ε).comp (timeShift_contDiff.comp (contDiff_id.prodMk contDiff_const)).contDiffOn
      hmap_dom).sub contDiffOn_const
  · intro y hy k
    have hraw := linear_wave_of_shifted_eq oDom oBox hmap_dom hz_box (fun q hq => (hsol.2.2.1 q hq).2) hsol.2.1 k hy
    let ck : ℝ := (ε • EuclideanSpace.single (0 : Fin 4) (1 : ℝ)) k
    have hd1_ev (b : Fin 4) : (fun _pd_y => chartJet (fun z => v z k) _pd_y b) =ᶠ[𝓝 y]
        (fun _pd_y => chartJet (fun z => w (timeShift z (-ε)) k.castSucc) _pd_y b) :=
      Filter.mem_of_superset (oBox.mem_nhds hy) fun r hr => by
        have hd : DifferentiableAt ℝ (fun z => w (timeShift z (-ε)) k.castSucc) r :=
          ((((EuclideanSpace.proj k.castSucc : EuclideanSpace ℝ (Fin 5) →L[ℝ] ℝ).contDiff.comp_contDiffOn
            hsol.2.1).comp (timeShift_contDiff.comp (contDiff_id.prodMk contDiff_const)).contDiffOn hmap_dom).contDiffAt
            (oBox.mem_nhds hr)).differentiableAt (by simp)
        change fderiv ℝ (fun z => w (timeShift z (-ε)) k.castSucc - ck) r _ = _
        rw [(hd.hasFDerivAt.sub_const ck).fderiv]; rfl
    have hd1 (a : Fin 4) : chartJet (fun z => v z k) y a =
        chartJet (fun z => w (timeShift z (-ε)) k.castSucc) y a := (hd1_ev a).self_of_nhds
    have hd2 (a b : Fin 4) : chartJet ((fun _pd_y => chartJet (fun z => v z k) _pd_y b)) y a =
        chartJet ((fun _pd_y => chartJet (fun z => w (timeShift z (-ε)) k.castSucc) _pd_y b)) y a := by
      change fderiv ℝ ((fun _pd_y => chartJet (fun z => v z k) _pd_y b)) y _ = _
      rw [(hd1_ev b).fderiv_eq]; rfl
    simp_rw [hd2, hd1]; exact hraw
  · intro x hx
    have hδ_le_τ : δ₀' ≤ c.τ / 16 := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
    have hδ_le_rU : δ₀' ≤ rU / 16 := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
    have hxB : x ∈ Metric.ball (0 : Vec3) c.τ := Metric.ball_subset_ball (by linarith [c.positive]) hx
    have hxΩ : x ∈ Ω := Metric.ball_subset_ball (by linarith [hrU_pos]) hx
    have hsh : timeShift (splitChart.symm ((-ε), x)) (-ε) = initialSlice x := by
      rw [timeShift_pack4, show -ε - -ε = 0 by ring]
      apply splitChart.injective
      rw [splitChart.apply_symm_apply, WaveEvolution.split_initial]
    have hmem_x : initialSlice x ∈ c.domain := by
      change splitChart (initialSlice x) ∈ Ioo (-c.τ) c.τ ×ˢ Metric.ball 0 c.τ
      rw [WaveEvolution.split_initial]
      exact ⟨⟨by linarith [c.positive], c.positive⟩, hxB⟩
    obtain ⟨h0, h1⟩ := hsol.2.2.2 x hxΩ hmem_x
    refine ⟨?_, ?_⟩
    · ext k
      have hk := congrFun (congrArg WithLp.ofLp h0) k.castSucc
      change w (timeShift (splitChart.symm ((-ε), x)) (-ε)) k.castSucc - (ε • EuclideanSpace.single 0 1) k = splitChart.symm ((-ε), x) k
      rw [hsh]
      have hpk : pad0 ε x k.castSucc = b₀ x k := by
        dsimp only [pad0, WithLp.ofLp_toLp]; exact Fin.snoc_castSucc (α := fun _ => ℝ) _ _ _
      rw [hpk] at hk
      have hval : w (initialSlice x) k.castSucc = splitChart.symm (0, x) k := hk
      rw [hval]
      cases k using Fin.cases with
      | zero =>
        have ht0 : (splitChart.symm (0, x)) 0 = 0 := by
          have := congrArg Prod.fst (splitChart.apply_symm_apply (0, x))
          rwa [WaveEvolution.split_time] at this
        have htε : (splitChart.symm ((-ε), x)) 0 = -ε := by
          have := congrArg Prod.fst (splitChart.apply_symm_apply ((-ε), x))
          rwa [WaveEvolution.split_time] at this
        simp [ht0, htε, EuclideanSpace.single]
      | succ i =>
        have hs0 : (splitChart.symm (0, x)) i.succ = x i := by
          have := congrFun (congrArg WithLp.ofLp (congrArg Prod.snd (splitChart.apply_symm_apply (0, x)))) i
          rwa [WaveEvolution.split_space] at this
        have hsε : (splitChart.symm ((-ε), x)) i.succ = x i := by
          have := congrFun (congrArg WithLp.ofLp (congrArg Prod.snd (splitChart.apply_symm_apply ((-ε), x)))) i
          rwa [WaveEvolution.split_space] at this
        simp [hs0, hsε, EuclideanSpace.single]
    · intro k
      have hδ₀'_pos : 0 < δ₀' := lt_min hδ₁_pos (half_pos hT'_pos)
      have hmem : splitChart.symm ((-ε), x) ∈ box :=
        ⟨⟨by rw [← WaveEvolution.split_time, splitChart.apply_symm_apply]; linarith [hδ₀'_pos],
          by rw [← WaveEvolution.split_time, splitChart.apply_symm_apply]; linarith [hε.1, hδ₀'_pos]⟩,
         by rw [splitChart.apply_symm_apply]; exact hx⟩
      have hdw : DifferentiableAt ℝ (fun z => w z k.castSucc) (timeShift (splitChart.symm ((-ε), x)) (-ε)) :=
        (((EuclideanSpace.proj k.castSucc : EuclideanSpace ℝ (Fin 5) →L[ℝ] ℝ).contDiff.comp_contDiffOn
          hsol.2.1).contDiffAt (oDom.mem_nhds (hmap_dom _ hmem))).differentiableAt (by simp)
      have htr : HasFDerivAt (fun r : Vec4 => timeShift r (-ε)) (ContinuousLinearMap.id ℝ Vec4) (splitChart.symm ((-ε), x)) := by
        have : (fun r : Vec4 => timeShift r (-ε)) = fun r => r + ε • EuclideanSpace.single 0 1 := by
          ext r a; simp [timeShift]
        rw [this]; exact (hasFDerivAt_id _).add_const _
      let ck : ℝ := (ε • EuclideanSpace.single (0 : Fin 4) (1 : ℝ)) k
      have hcomp_fd : HasFDerivAt (fun r => w (timeShift r (-ε)) k.castSucc)
          ((fderiv ℝ (fun z => w z k.castSucc) (timeShift (splitChart.symm ((-ε), x)) (-ε))).comp
            (ContinuousLinearMap.id ℝ Vec4)) (splitChart.symm ((-ε), x)) :=
        HasFDerivAt.comp (g := fun z => w z k.castSucc) (splitChart.symm ((-ε), x)) hdw.hasFDerivAt htr
      change fderiv ℝ (fun z => w (timeShift z (-ε)) k.castSucc - ck) (splitChart.symm ((-ε), x)) _ = _
      rw [(hcomp_fd.sub_const ck).fderiv, hsh]
      have h1k := congrFun (congrArg WithLp.ofLp h1) k.castSucc
      have hcj : fderiv ℝ (fun z => w z k.castSucc) (initialSlice x) (EuclideanSpace.single 0 1) =
          chartJet w (initialSlice x) 0 k.castSucc := by
        have hdw_v := (hsol.2.1.contDiffAt (oDom.mem_nhds (by simpa [hsh] using hmap_dom _ hmem))).differentiableAt (by simp)
        have hd := ((EuclideanSpace.proj k.castSucc : EuclideanSpace ℝ (Fin 5) →L[ℝ] ℝ).hasFDerivAt.comp (initialSlice x)
          hdw_v.hasFDerivAt).fderiv
        exact congrArg (fun L => L (EuclideanSpace.single 0 1)) hd
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, hcj]
      have hpk1 : pad1 x k.castSucc = b₁ x k := by
        dsimp only [pad1, WithLp.ofLp_toLp]; exact Fin.snoc_castSucc (α := fun _ => ℝ) _ _ _
      rw [hpk1] at h1k
      exact h1k.trans (by simp [b₁, EuclideanSpace.single])
  · intro y hy
    have hK' := hmap_K' y hy
    have htr : HasFDerivAt (fun r : Vec4 => timeShift r (-ε)) (ContinuousLinearMap.id ℝ Vec4) y := by
      have : (fun r : Vec4 => timeShift r (-ε)) = fun r => r + ε • EuclideanSpace.single 0 1 := by
        ext r a; simp [timeShift]
      rw [this]; exact (hasFDerivAt_id _).add_const _
    have hdu := ((hu_sm ε).contDiffAt (oDom.mem_nhds (hK'_dom hK'))).differentiableAt (by simp)
    have hfd_v : fderiv ℝ v y = fderiv ℝ (u_of ε) (timeShift y (-ε)) := by
      have hcomp_fd : HasFDerivAt (fun z => u_of ε (timeShift z (-ε)))
          ((fderiv ℝ (u_of ε) (timeShift y (-ε))).comp (ContinuousLinearMap.id ℝ Vec4)) y :=
        HasFDerivAt.comp (g := u_of ε) y hdu.hasFDerivAt htr
      change fderiv ℝ (fun z => u_of ε (timeShift z (-ε)) - ε • EuclideanSpace.single 0 1) y = _
      rw [(hcomp_fd.sub_const _).fderiv]
      simp
    rw [hfd_v]
    have h1 := hε₁_fd ε (by rw [abs_of_pos hε.1]; exact hε.2.le) _ hK'
    have h2 := hK'_fd0 _ hK'
    calc ‖fderiv ℝ (u_of ε) (timeShift y (-ε)) - ContinuousLinearMap.id ℝ Vec4‖
        = ‖(fderiv ℝ (u_of ε) (timeShift y (-ε)) - fderiv ℝ (u_of 0) (timeShift y (-ε))) +
            (fderiv ℝ (u_of 0) (timeShift y (-ε)) - ContinuousLinearMap.id ℝ Vec4)‖ := by congr 1; abel
      _ ≤ ‖fderiv ℝ (u_of ε) (timeShift y (-ε)) - fderiv ℝ (u_of 0) (timeShift y (-ε))‖ +
            ‖fderiv ℝ (u_of 0) (timeShift y (-ε)) - ContinuousLinearMap.id ℝ Vec4‖ := norm_add_le _ _
      _ ≤ η / 2 + η / 2 := add_le_add h1 h2
      _ = η := add_halves η

end

end TruthMines.Core.Geometry.Lorentzian.MGHD
