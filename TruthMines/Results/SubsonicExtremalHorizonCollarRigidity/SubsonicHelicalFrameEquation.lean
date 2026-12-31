/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicHelicalFrameGenerator
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The genuine helical differential equation for curvature components

The actual infinitesimal curve has velocity `∂_v + Ω Z`. Since its
coordinate Jacobian is angular-only, ordinary generator derivatives
of the true mixed-frame Riemann tensor satisfy the same intertwining
law. Differentiating that law yields the full upper/lower slot action.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open Filter Set Matrix Finset
open scoped ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.CoordinateTensor
open TruthMines.Results.FiveDimDegenerateHawkingRigidity

namespace TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
namespace NormalChart4

variable {S : HorizonShell4} (c : NormalChart4 S)

lemma helicalChartMap_zero_self (Ω : ℝ) {z : E} (hz : z ∈ c.spacetimeDomain) :
    c.helicalChartMap c Ω 0 z = z := by
  simp [helicalChartMap, S.rot_zero _ (c.inverse_mem_shell hz), c.coord.right_inv hz,
    embed4_proj4]

lemma helicalJacobian_zero_self (Ω : ℝ) {z : E} (hz : z ∈ c.spacetimeDomain) :
    c.helicalJacobian c Ω 0 z = 1 := by
  have hov : z ∈ c.helicalOverlap c Ω 0 := by
    refine ⟨hz, ?_⟩
    simpa [helicalSpatial, S.rot_zero _ (c.inverse_mem_shell hz)] using c.coord.map_target hz
  have he : c.helicalChartMap c Ω 0 =ᶠ[𝓝 z] id := by
    filter_upwards [c.spacetimeDomain_open.mem_nhds hz] with z' hz'
    exact c.helicalChartMap_zero_self Ω hz'
  ext a b
  rw [c.helicalJacobian_entry c Ω 0 hov, he.fderiv_eq, fderiv_id]
  simp [e, Matrix.one_apply, Pi.single_apply]

/-- The angular rotation vector in the actual inverse section chart. -/
def chartRotGenerator (z : E) : E3 :=
  fun a => S.rotGen (c.coord.symm (angularBaseCLM (angularProjectionCLM z)))
    (c.index.succAbove a)

/-- The infinitesimal stationary action in the true local strip. -/
def helicalVelocity (Ω : ℝ) (z : E) : E :=
  e 0 + Ω • angularLift (c.chartRotGenerator z)

theorem helicalChartMap_hasDerivAt_zero {Ω : ℝ} {g : MetricField}
    (hg : GaussianNullVacuumData4 S Ω g) {z : E} (hz : c.helicalStripPoint z) :
    HasDerivAt (fun s => c.helicalChartMap c Ω s z) (c.helicalVelocity Ω z) 0 := by
  let q := c.coord.symm (angularBaseCLM (angularProjectionCLM z))
  have hq : q ∈ S.crossSection := c.helicalStripPoint_base hz
  have hR : ContDiff ℝ ∞ (fun θ : ℝ => S.rotFlow θ q) := by
    rw [← contDiffOn_univ]
    exact S.smooth_rot.comp (contDiff_id.prodMk contDiff_const).contDiffOn
      (fun _ _ => ⟨mem_univ _, hq.1⟩)
  have hd (a : Fin 3) :
      HasDerivAt (fun s : ℝ => S.rotFlow (s * Ω) q (c.index.succAbove a))
        (Ω * c.chartRotGenerator z a) 0 := by
    have hscalar := ((ContinuousLinearMap.proj (c.index.succAbove a) : E4 →L[ℝ] ℝ).contDiff.comp
      hR).differentiable (by simp) (0 : ℝ)
    change DifferentiableAt ℝ (fun θ : ℝ => S.rotFlow θ q (c.index.succAbove a)) 0 at hscalar
    have h0 : HasDerivAt (fun θ : ℝ => S.rotFlow θ q (c.index.succAbove a))
        (c.chartRotGenerator z a) ((0 : ℝ) * Ω) := by
      rw [zero_mul]
      exact hscalar.hasDerivAt
    have hh := h0.comp 0 ((hasDerivAt_id (0 : ℝ)).mul_const Ω)
    simp only [one_mul, id_eq] at hh
    change HasDerivAt (fun s : ℝ => S.rotFlow (s * Ω) q (c.index.succAbove a))
      (c.chartRotGenerator z a * Ω) 0 at hh
    rwa [mul_comm] at hh
  have hfun : (fun s => c.helicalChartMap c Ω s z) =
      (fun s => c.helicalBlockMap c Ω s z) := funext fun s =>
    c.helicalChartMap_eq_block c hg s hz
  rw [hfun, hasDerivAt_pi]
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · change HasDerivAt (fun s : ℝ => z 0 + s) (c.helicalVelocity Ω z 0) 0
    simpa [helicalVelocity, e] using (hasDerivAt_id (0 : ℝ)).const_add (z 0)
  · refine Fin.cases ?_ (fun a => ?_) j
    · change HasDerivAt (fun _ : ℝ => z 1) (c.helicalVelocity Ω z 1) 0
      simpa [helicalVelocity, e] using hasDerivAt_const (0 : ℝ) (z 1)
    · change HasDerivAt (fun s : ℝ => S.rotFlow (s * Ω) q (c.index.succAbove a))
        (c.helicalVelocity Ω z (angularIndex a)) 0
      have hv : c.helicalVelocity Ω z (angularIndex a) = Ω * c.chartRotGenerator z a := by
        change e 0 (angularIndex a) + Ω * angularLift (c.chartRotGenerator z) (angularIndex a) = _
        rw [angularLift_angular]
        simp [angularIndex, e]
      rw [hv]
      exact hd a

lemma helicalChartMap_time_translate (Ω s t : ℝ) (z : E) :
    c.helicalChartMap c Ω s (HorizonShell4.vTranslationFlow t z) =
      HorizonShell4.vTranslationFlow t (c.helicalChartMap c Ω s z) := by
  simp only [helicalChartMap, HorizonShell4.vTranslationFlow, proj4_embed4, embed4_zero_coord]
  congr 1
  ring

/-- Ordinary derivative in the generator coordinate, for any actual
mixed-component field. -/
def ordinaryGeneratorDerivative {n : ℕ} (T : E → I → (Fin n → I) → ℝ)
    (z : E) (k : I) (i : Fin n → I) : ℝ :=
  D 0 (fun y => T y k i) z

lemma ordinaryGeneratorDerivative_hasDerivAt {n : ℕ}
    {T : E → I → (Fin n → I) → ℝ} {z : E} {k : I} {i : Fin n → I}
    (hT : DifferentiableAt ℝ (fun x => T x k i) z) :
    HasDerivAt (fun t => T (HorizonShell4.vTranslationFlow t z) k i)
      (ordinaryGeneratorDerivative T z k i) 0 := by
  let γ : ℝ → E := fun t => HorizonShell4.vTranslationFlow t z
  have hγ : HasDerivAt γ (e 0) 0 := by
    simp only [γ, HorizonShell4.vTranslationFlow_eq_add]
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (e 0)).const_add z
  have hzero : γ 0 = z := by simp [γ, HorizonShell4.vTranslationFlow_eq_add]
  have hT' : DifferentiableAt ℝ (fun x => T x k i) (γ 0) := by
    rwa [hzero]
  have hh := hT'.hasFDerivAt.comp_hasDerivAt 0 hγ
  change HasDerivAt (fun t => T (γ t) k i)
    (fderiv ℝ (fun y => T y k i) (γ 0) (e 0)) 0 at hh
  rw [hzero] at hh
  exact hh

/-- The ordinary generator derivative retains the full actual
helical tensor transport law. The angular-only Jacobian makes all
its coefficients constant for the generator translations. -/
theorem helical_ordinaryDerivative_intertwine {n : ℕ} {Ω : ℝ} {g : MetricField}
    (hg : GaussianNullVacuumData4 S Ω g) (s : ℝ)
    {U : Set E} (hU : IsOpen U) (hov : U ⊆ c.helicalOverlap c Ω s)
    (hstrip : ∀ z ∈ U, c.helicalStripPoint z)
    {T : E → I → (Fin n → I) → ℝ}
    (hT : ∀ z ∈ U, ∀ k i, DifferentiableAt ℝ (fun y => T y k i) z)
    (hT' : ∀ z ∈ U, ∀ k i,
      DifferentiableAt ℝ (fun y => T y k i) (c.helicalChartMap c Ω s z))
    (hrel : ∀ z ∈ U, vectorPush (fun a b => c.helicalJacobian c Ω s z a b) (T z) =
      lowerPull (fun a b => c.helicalJacobian c Ω s z a b)
        (T (c.helicalChartMap c Ω s z))) {z : E} (hz : z ∈ U) :
    vectorPush (fun a b => c.helicalJacobian c Ω s z a b) (ordinaryGeneratorDerivative T z) =
      lowerPull (fun a b => c.helicalJacobian c Ω s z a b)
        (ordinaryGeneratorDerivative T (c.helicalChartMap c Ω s z)) := by
  let J := c.helicalJacobian c Ω s z
  let w := c.helicalChartMap c Ω s z
  let γ := fun t : ℝ => HorizonShell4.vTranslationFlow t z
  have hγ0 : γ 0 = z := by simp [γ, HorizonShell4.vTranslationFlow_eq_add]
  have hγ : Continuous γ := by
    simp only [γ, HorizonShell4.vTranslationFlow_eq_add]
    exact continuous_const.add (continuous_id.smul continuous_const)
  have hmem : ∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ U :=
    hγ.continuousAt (hU.mem_nhds (by rwa [hγ0]))
  have ha : angularProjectionCLM (e 0) = 0 := by
    funext i
    fin_cases i <;> simp [angularIndex, e]
  have hJA (t : ℝ) (ht : γ t ∈ U) : c.helicalJacobian c Ω s (γ t) = J := by
    apply c.helicalJacobian_angular_invariant c hg s hU hov hstrip ht hz
    simp [γ, HorizonShell4.vTranslationFlow_eq_add, ha]
  funext k i
  have hL := HasDerivAt.sum (u := (univ : Finset I)) (fun j _ =>
    (ordinaryGeneratorDerivative_hasDerivAt (hT z hz j i)).const_mul (J k j))
  change HasDerivAt (fun t => vectorPush (fun a b => J a b) (T (γ t)) k i)
    (vectorPush (fun a b => J a b) (ordinaryGeneratorDerivative T z) k i) 0 at hL
  have hR := HasDerivAt.sum (u := (univ : Finset (Fin n → I))) (fun j _ =>
    (ordinaryGeneratorDerivative_hasDerivAt (hT' z hz k j)).const_mul
      (lowerWeight (fun a b => J a b) i j))
  have hR' : HasDerivAt
      (fun t => lowerPull (fun a b => J a b) (T (HorizonShell4.vTranslationFlow t w)) k i)
      (lowerPull (fun a b => J a b) (ordinaryGeneratorDerivative T w) k i) 0 := by
    convert hR using 1
    · funext t
      simp [lowerPull, Finset.sum_apply, w]
    · rfl
  have he : (fun t => vectorPush (fun a b => J a b) (T (γ t)) k i) =ᶠ[𝓝 (0 : ℝ)]
      (fun t => lowerPull (fun a b => J a b) (T (HorizonShell4.vTranslationFlow t w)) k i) := by
    filter_upwards [hmem] with t ht
    have hh := hrel (γ t) ht
    rw [hJA t ht, c.helicalChartMap_time_translate Ω s t z] at hh
    exact congrFun (congrFun hh k) i
  exact hL.unique (hR'.congr_of_eventuallyEq he)

lemma helicalVelocity_fderiv {Ω : ℝ} {z : E} {f : E → ℝ} :
    fderiv ℝ f z (c.helicalVelocity Ω z) =
      D 0 f z + Ω * ∑ a : Fin 3, c.chartRotGenerator z a * D (angularIndex a) f z := by
  have hsum : angularLift (c.chartRotGenerator z) =
      ∑ a : Fin 3, c.chartRotGenerator z a • e (angularIndex a) := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [angularLift_zero]
      simp [angularIndex, e]
    · refine Fin.cases ?_ (fun a => ?_) j
      · change angularLift (c.chartRotGenerator z) 1 = _
        rw [angularLift_one]
        simp [Fin.sum_univ_three, angularIndex, e]
      · change angularLift (c.chartRotGenerator z) (angularIndex a) = _
        rw [angularLift_angular]
        fin_cases a <;> simp [Fin.sum_univ_three, angularIndex, e]
  rw [helicalVelocity, map_add, map_smul, hsum, map_sum]
  simp only [map_smul, smul_eq_mul, D, Coordinate.partialAlong]

/-- The actual differential equation for ordinary generator derivatives
of transported mixed components. All coefficients are the actual
infinitesimal helical chart Jacobian. -/
theorem helical_ordinaryDerivative_equation {n : ℕ} {Ω : ℝ} {g : MetricField}
    (hg : GaussianNullVacuumData4 S Ω g)
    {η : ℝ} (hη : 0 < η) {U : Set E} (hU : IsOpen U)
    (hstrip : ∀ z ∈ U, c.helicalStripPoint z)
    (hov : ∀ s ∈ Ioo (-η) η, U ⊆ c.helicalOverlap c Ω s)
    {T : E → I → (Fin n → I) → ℝ}
    (hT : ∀ z ∈ U, ∀ k i, DifferentiableAt ℝ (fun y => T y k i) z)
    (hT' : ∀ s ∈ Ioo (-η) η, ∀ z ∈ U, ∀ k i,
      DifferentiableAt ℝ (fun y => T y k i) (c.helicalChartMap c Ω s z))
    (hrel : ∀ s ∈ Ioo (-η) η, ∀ z ∈ U,
      vectorPush (fun a b => c.helicalJacobian c Ω s z a b) (T z) =
      lowerPull (fun a b => c.helicalJacobian c Ω s z a b)
        (T (c.helicalChartMap c Ω s z)))
    {z : E} (hz : z ∈ U)
    (hD : ∀ k i, DifferentiableAt ℝ (fun y => ordinaryGeneratorDerivative T y k i) z)
    (k : I) (i : Fin n → I) :
    D 0 (fun y => ordinaryGeneratorDerivative T y k i) z +
      Ω * ∑ a : Fin 3, c.chartRotGenerator z a *
        D (angularIndex a) (fun y => ordinaryGeneratorDerivative T y k i) z =
    frameSlotAction5 (c.helicalGenerator Ω z) (ordinaryGeneratorDerivative T z) k i := by
  let A := ordinaryGeneratorDerivative T
  let J : ℝ → Matrix I I ℝ := fun s => c.helicalJacobian c Ω s z
  let V : I → (Fin n → I) → ℝ := fun k i =>
    fderiv ℝ (fun y => A y k i) z (c.helicalVelocity Ω z)
  let B : ℝ → I → (Fin n → I) → ℝ := fun s => A (c.helicalChartMap c Ω s z)
  have hη0 : (0 : ℝ) ∈ Ioo (-η) η := ⟨by linarith, hη⟩
  have hzdom : z ∈ c.spacetimeDomain := (hov 0 hη0 hz).1
  have hJ0 : J 0 = 1 := c.helicalJacobian_zero_self Ω hzdom
  have hΦ0 := c.helicalChartMap_zero_self Ω hzdom
  have hB0 : B 0 = A z := by simp [B, hΦ0]
  have hB (k : I) (i : Fin n → I) : HasDerivAt (fun s => B s k i) (V k i) 0 := by
    have hA : DifferentiableAt ℝ (fun y => A y k i) (c.helicalChartMap c Ω 0 z) := by
      rw [hΦ0]
      exact hD k i
    have hh := hA.hasFDerivAt.comp_hasDerivAt 0
      (c.helicalChartMap_hasDerivAt_zero hg (hstrip z hz))
    change HasDerivAt (fun s => A (c.helicalChartMap c Ω s z) k i)
      (fderiv ℝ (fun y => A y k i) (c.helicalChartMap c Ω 0 z)
        (c.helicalVelocity Ω z)) 0 at hh
    rw [hΦ0] at hh
    exact hh
  have he : ∀ᶠ s in 𝓝 (0 : ℝ),
      vectorPush (fun a b => J s a b) (A z) = lowerPull (fun a b => J s a b) (B s) := by
    filter_upwards [isOpen_Ioo.mem_nhds hη0] with s hs
    exact c.helical_ordinaryDerivative_intertwine hg s hU (hov s hs) hstrip
      hT (hT' s hs) (hrel s hs) hz
  have hh := helical_intertwiner_derivative hJ0 hB0
    (c.helicalJacobian_parameter_hasDeriv hg hU hstrip hz) hB he k i
  simpa only [V, A, c.helicalVelocity_fderiv] using hh

/-- Specialization to the genuine, possibly signed-boosted, mixed
frame Riemann tensor. The only transport premise is the actual
frame-matrix equality proved by radial ODE naturality and the boost
commutation; tensor transport itself is derived, not assumed. -/
theorem helical_frameCurvature_ordinaryDerivative_equation {Ω : ℝ} {g : MetricField}
    (hg : GaussianNullVacuumData4 S Ω g)
    {η : ℝ} (hη : 0 < η) {U : Set E} (hU : IsOpen U)
    (hstrip : ∀ z ∈ U, c.helicalStripPoint z)
    (hov : ∀ s ∈ Ioo (-η) η, U ⊆ c.helicalOverlap c Ω s)
    (B : E → Matrix I I ℝ)
    (hB : ∀ z ∈ U, (B z).det ≠ 0)
    (hB' : ∀ s ∈ Ioo (-η) η, ∀ z ∈ U, (B (c.helicalChartMap c Ω s z)).det ≠ 0)
    (hframe : ∀ s ∈ Ioo (-η) η, ∀ z ∈ U,
      c.helicalJacobian c Ω s z * B z =
        B (c.helicalChartMap c Ω s z) * c.helicalJacobian c Ω s z)
    (hT : ∀ z ∈ U, ∀ k i,
      DifferentiableAt ℝ (fun y => c.affineFrameRiemann g (B y) y k i) z)
    (hT' : ∀ s ∈ Ioo (-η) η, ∀ z ∈ U, ∀ k i,
      DifferentiableAt ℝ (fun y => c.affineFrameRiemann g (B y) y k i)
        (c.helicalChartMap c Ω s z))
    {z : E} (hz : z ∈ U)
    (hD : ∀ k i, DifferentiableAt ℝ
      (fun y => ordinaryGeneratorDerivative (fun x => c.affineFrameRiemann g (B x) x) y k i) z)
    (k : I) (i : Fin 3 → I) :
    let A := ordinaryGeneratorDerivative (fun x => c.affineFrameRiemann g (B x) x)
    D 0 (fun y => A y k i) z +
      Ω * ∑ a : Fin 3, c.chartRotGenerator z a * D (angularIndex a) (fun y => A y k i) z =
      frameSlotAction5 (c.helicalGenerator Ω z) (A z) k i := by
  apply c.helical_ordinaryDerivative_equation hg hη hU hstrip hov hT hT' ?_ hz hD k i
  intro s hs x hx
  exact c.helical_affineFrameRiemann_intertwine c hg s (hov s hs hx)
    (hB x hx) (hB' s hs x hx) (c.helicalJacobian_det_ne_zero c hg s (hov s hs hx))
    (hframe s hs x hx)

end NormalChart4
end TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
