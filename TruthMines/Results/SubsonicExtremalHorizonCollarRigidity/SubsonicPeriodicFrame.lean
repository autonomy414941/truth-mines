/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.HorizonRaychaudhuri
public import TruthMines.Core.Analysis.ODE.LocalFlow
public import Mathlib.Algebra.Order.ToIntervalMod
public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Periodicity of actual radially parallel frames

The native Gaussian-null Christoffel coefficients are periodic in the
generator coordinate. A given local, jointly smooth parallel solution
therefore agrees with its period translate on their overlap, by classical
ODE uniqueness. Reduction modulo the period glues the same local
solutions, including at the seams; no global ODE existence assumption is
introduced here.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open Filter Set Finset
open scoped ContDiff Topology

namespace TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
namespace NormalChart4

variable {S : HorizonShell4} (c : NormalChart4 S)

/-- The actual parallel transport vector field in the affine radius. -/
def radialParallelRhs (g : MetricField) (z : E) (p : ℝ × E) : E :=
  fun a => -∑ b : I, c.Γc g (z + p.1 • e 1) a 1 b * p.2 b

lemma radialParallelRhs_smooth {Ω : ℝ} {g : MetricField}
    (hg : GaussianNullVacuumData4 S Ω g) {ε : ℝ} {z : E}
    (hz : ∀ r ∈ Ioo (-ε) ε, z + r • e 1 ∈ c.spacetimeDomain) :
    ContDiffOn ℝ ∞ (c.radialParallelRhs g z) (Ioo (-ε) ε ×ˢ (univ : Set E)) := by
  have hpt : ContDiff ℝ ∞ (fun p : ℝ × E => z + p.1 • e 1) :=
    contDiff_const.add (contDiff_fst.smul contDiff_const)
  have hmaps : MapsTo (fun p : ℝ × E => z + p.1 • e 1)
      (Ioo (-ε) ε ×ˢ (univ : Set E)) c.spacetimeDomain := fun p hp => hz p.1 hp.1
  rw [contDiffOn_pi]
  intro a
  apply ContDiffOn.neg
  apply ContDiffOn.sum
  intro b _
  exact ((c.connection_smooth hg a 1 b).comp hpt.contDiffOn hmaps).mul
    (((ContinuousLinearMap.proj b : E →L[ℝ] ℝ).contDiff.comp contDiff_snd).contDiffOn)

/-- Uniqueness for two actual affine radial parallel solutions with the
same initial column. -/
theorem radialParallel_unique {Ω : ℝ} {g : MetricField}
    (hg : GaussianNullVacuumData4 S Ω g) {ε : ℝ} (hε : 0 < ε)
    {z : E} (hz : ∀ r ∈ Ioo (-ε) ε, z + r • e 1 ∈ c.spacetimeDomain)
    {f k : ℝ → E}
    (hf : ∀ r ∈ Ioo (-ε) ε, ∀ a : I,
      HasDerivAt (fun t => f t a) (c.radialParallelRhs g z (r, f r) a) r)
    (hk : ∀ r ∈ Ioo (-ε) ε, ∀ a : I,
      HasDerivAt (fun t => k t a) (c.radialParallelRhs g z (r, k r) a) r)
    (h0 : f 0 = k 0) : EqOn f k (Ioo (-ε) ε) := by
  have hzero : (0 : ℝ) ∈ Ioo (-ε) ε := ⟨by linarith, hε⟩
  exact TruthMines.Core.Analysis.ODE.eqOn_of_hasDerivAt_Ioo
    (isOpen_Ioo.prod isOpen_univ)
    ((c.radialParallelRhs_smooth hg hz).of_le (by simp)) hzero
    (fun r hr => ⟨hasDerivAt_pi.mpr (hf r hr), hr, mem_univ _⟩)
    (fun r hr => ⟨hasDerivAt_pi.mpr (hk r hr), hr, mem_univ _⟩) h0

lemma vTranslation_radial_add (P r : ℝ) (z : E) :
    HorizonShell4.vTranslationFlow P (z + r • e 1) =
      HorizonShell4.vTranslationFlow P z + r • e 1 := by
  simp only [HorizonShell4.vTranslationFlow_eq_add]
  abel

lemma connection_periodic_zsmul {Ω : ℝ} {g : MetricField}
    (hg : GaussianNullVacuumData4 S Ω g) (hΩ : Ω ≠ 0) (n : ℤ)
    {z : E} (hz : z ∈ c.spacetimeDomain) (a i j : I) :
    c.Γc g (HorizonShell4.vTranslationFlow (n • HorizonShell4.period Ω) z) a i j =
      c.Γc g z a i j := by
  let f : ℝ → ℝ := fun t => c.Γc g (embed4 t (proj4 z)) a i j
  have hper : Function.Periodic f (HorizonShell4.period Ω) := by
    intro t
    have ht : embed4 t (proj4 z) ∈ c.spacetimeDomain := by
      simpa [spacetimeDomain] using hz
    simpa [f, HorizonShell4.vTranslationFlow] using
      c.connection_periodic_translation hg hΩ ht a i j
  simpa [f, HorizonShell4.vTranslationFlow, embed4_proj4] using
    hper.zsmul n (z 0)

/-- A local solution with the coordinate-basis initial frame agrees with
its actual generator-period translate wherever both initial parameters
are in the local existence domain. -/
theorem radialFrame_periodic_overlap {Ω : ℝ} {g : MetricField}
    (hg : GaussianNullVacuumData4 S Ω g) (hΩ : Ω ≠ 0)
    {ε : ℝ} (hε : 0 < ε) {W : Set E} {F : ℝ → E → I → E}
    (hinit : ∀ z ∈ W, F 0 z = e)
    (hdom : ∀ r ∈ Ioo (-ε) ε, ∀ z ∈ W, z + r • e 1 ∈ c.spacetimeDomain)
    (hode : ∀ r ∈ Ioo (-ε) ε, ∀ z ∈ W, ∀ i a : I,
      HasDerivAt (fun t => F t z i a)
        (c.radialParallelRhs g z (r, F r z i) a) r)
    {z : E} (hz : z ∈ W)
    (hz' : HorizonShell4.vTranslationFlow (HorizonShell4.period Ω) z ∈ W)
    {r : ℝ} (hr : r ∈ Ioo (-ε) ε) :
    F r (HorizonShell4.vTranslationFlow (HorizonShell4.period Ω) z) = F r z := by
  let T := HorizonShell4.vTranslationFlow (HorizonShell4.period Ω)
  funext i
  refine c.radialParallel_unique hg hε (fun t ht => hdom t ht z hz)
    (f := fun t => F t (T z) i) (k := fun t => F t z i) ?_ ?_ ?_ hr
  · intro t ht a
    have he (b : I) : c.Γc g (T z + t • e 1) a 1 b =
        c.Γc g (z + t • e 1) a 1 b := by
      change c.Γc g (HorizonShell4.vTranslationFlow (HorizonShell4.period Ω) z +
        t • e 1) a 1 b = _
      rw [← vTranslation_radial_add]
      exact c.connection_periodic_translation hg hΩ (hdom t ht z hz) a 1 b
    simpa only [radialParallelRhs, he] using hode t ht (T z) hz' i a
  · exact fun t ht a => hode t ht z hz i a
  · rw [hinit _ hz', hinit _ hz]

end NormalChart4

/-- Replace the generator coordinate by its representative in `[0,P)`.
The remaining four actual coordinate entries are unchanged. -/
def periodRepresentative {P : ℝ} (hP : 0 < P) (z : E) : E :=
  embed4 (toIcoMod hP 0 (z 0)) (proj4 z)

def periodicRadialFrame {P : ℝ} (hP : 0 < P)
    (F : ℝ → E → I → E) (r : ℝ) (z : E) : I → E :=
  F r (periodRepresentative hP z)

@[simp] lemma periodRepresentative_proj {P : ℝ} (hP : 0 < P) (z : E) :
    proj4 (periodRepresentative hP z) = proj4 z := by simp [periodRepresentative]

lemma periodRepresentative_time {P : ℝ} (hP : 0 < P) (z : E) :
    periodRepresentative hP z 0 ∈ Ico (0 : ℝ) P := by
  simpa [periodRepresentative] using toIcoMod_mem_Ico' hP (z 0)

lemma periodRepresentative_translate {P : ℝ} (hP : 0 < P) (n : ℤ) (z : E) :
    periodRepresentative hP (HorizonShell4.vTranslationFlow (n • P) z) =
      periodRepresentative hP z := by
  simp [periodRepresentative, HorizonShell4.vTranslationFlow]

lemma periodRepresentative_eq_translate {P : ℝ} (hP : 0 < P) (z : E) :
    periodRepresentative hP z =
      HorizonShell4.vTranslationFlow (-(toIcoDiv hP 0 (z 0) • P)) z := by
  unfold periodRepresentative HorizonShell4.vTranslationFlow
  congr 1

theorem periodicRadialFrame_translate {P : ℝ} (hP : 0 < P)
    (F : ℝ → E → I → E) (r : ℝ) (n : ℤ) (z : E) :
    periodicRadialFrame hP F r (HorizonShell4.vTranslationFlow (n • P) z) =
      periodicRadialFrame hP F r z := by
  simp only [periodicRadialFrame, periodRepresentative_translate]

/-- The modular expression glues the local solution exactly on the
whole overlap strip, including both sides of the seam. -/
theorem periodicRadialFrame_agrees {P : ℝ} (hP : 0 < P) {ε : ℝ}
    {A : Set E4} {F : ℝ → E → I → E}
    (hper : ∀ r ∈ Ioo (-ε) ε, ∀ z : E, proj4 z ∈ A →
      z 0 ∈ Ioo (-P) P →
      F r (HorizonShell4.vTranslationFlow P z) = F r z)
    {r : ℝ} (hr : r ∈ Ioo (-ε) ε) {z : E} (hz : proj4 z ∈ A)
    (ht : z 0 ∈ Ioo (-P) (2 * P)) :
    periodicRadialFrame hP F r z = F r z := by
  by_cases hneg : z 0 < 0
  · have hm : toIcoMod hP 0 (z 0) = z 0 + P := by
      apply (toIcoMod_eq_iff hP).mpr
      refine ⟨⟨by linarith [ht.1], by linarith⟩, -1, ?_⟩
      simp
    simpa [periodicRadialFrame, periodRepresentative, hm, HorizonShell4.vTranslationFlow]
      using hper r hr z hz ⟨ht.1, by linarith⟩
  · by_cases hhigh : P ≤ z 0
    · let y := HorizonShell4.vTranslationFlow (-P) z
      have hy : proj4 y ∈ A := by simpa [y, HorizonShell4.vTranslationFlow] using hz
      have hyt : y 0 ∈ Ioo (-P) P := by
        simp [y, HorizonShell4.vTranslationFlow]
        exact ⟨by linarith, by linarith [ht.2]⟩
      have hm : toIcoMod hP 0 (z 0) = z 0 - P := by
        apply (toIcoMod_eq_iff hP).mpr
        refine ⟨⟨by linarith, by linarith [ht.2]⟩, 1, ?_⟩
        simp
      have he : HorizonShell4.vTranslationFlow P y = z := by
        simp [y, HorizonShell4.vTranslationFlow_eq_add]
      have hrep : periodRepresentative hP z = y := by
        simp [periodRepresentative, hm, y, HorizonShell4.vTranslationFlow, sub_eq_add_neg]
      unfold periodicRadialFrame
      rw [hrep]
      exact ((hper r hr y hy hyt).symm.trans (congrArg (F r) he))
    · have hm : toIcoMod hP 0 (z 0) = z 0 := by
        apply (toIcoMod_eq_iff hP).mpr
        exact ⟨⟨le_of_not_gt hneg, by simpa using lt_of_not_ge hhigh⟩, 0, by simp⟩
      simp [periodicRadialFrame, periodRepresentative, hm, embed4_proj4]


/-- The modulo extension is jointly smooth, not merely piecewise
smooth: around each point a fixed integer translate of the original
open strip gives its actual germ. -/
theorem periodicRadialFrame_smooth {P : ℝ} (hP : 0 < P) {ε : ℝ}
    {W : Set E} (hW : IsOpen W) {A : Set E4} (hA : IsOpen A)
    {F : ℝ → E → I → E}
    (hcover : ∀ z : E, proj4 z ∈ A →
      z 0 ∈ Ioo (-P) (2 * P) → z ∈ W)
    (hF : ContDiffOn ℝ ∞ (fun p : ℝ × E => F p.1 p.2) (Ioo (-ε) ε ×ˢ W))
    (hper : ∀ r ∈ Ioo (-ε) ε, ∀ z : E, proj4 z ∈ A →
      z 0 ∈ Ioo (-P) P →
      F r (HorizonShell4.vTranslationFlow P z) = F r z) :
    ContDiffOn ℝ ∞ (fun p : ℝ × E => periodicRadialFrame hP F p.1 p.2)
      (Ioo (-ε) ε ×ˢ (proj4 ⁻¹' A)) := by
  intro p hp
  let n : ℤ := -toIcoDiv hP 0 (p.2 0)
  let T := HorizonShell4.vTranslationFlow (n • P)
  have hrep : T p.2 = periodRepresentative hP p.2 := by
    rw [periodRepresentative_eq_translate]
    simp [T, n, neg_smul]
  have hTspace (z : E) : proj4 (T z) = proj4 z := by
    simp [T, HorizonShell4.vTranslationFlow]
  have hTtime : T p.2 0 ∈ Ioo (-P) (2 * P) := by
    rw [hrep]
    have ht := periodRepresentative_time hP p.2
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hTmem : T p.2 ∈ W := hcover _ (by simpa [hTspace] using hp.2) hTtime
  have hT : ContDiff ℝ ∞ T := by
    dsimp [T]
    rw [HorizonShell4.vTranslationFlow_eq_add]
    exact contDiff_id.add contDiff_const
  let Φ : ℝ × E → ℝ × E := fun q => (q.1, T q.2)
  have hΦ : ContDiff ℝ ∞ Φ := contDiff_fst.prodMk (hT.comp contDiff_snd)
  have hG : ContDiffAt ℝ ∞ (fun q : ℝ × E => F q.1 (T q.2)) p := by
    have hΦp : Φ p ∈ Ioo (-ε) ε ×ˢ W := ⟨hp.1, hTmem⟩
    exact (hF.contDiffAt ((isOpen_Ioo.prod hW).mem_nhds hΦp)).comp p hΦ.contDiffAt
  have htcont : Continuous (fun q : ℝ × E => T q.2 0) :=
    ((ContinuousLinearMap.proj (0 : I) : E →L[ℝ] ℝ).continuous.comp
      (hT.continuous.comp continuous_snd))
  have hspcont : Continuous (fun q : ℝ × E => proj4 q.2) :=
    continuous_proj4.comp continuous_snd
  have hev : (fun q : ℝ × E => periodicRadialFrame hP F q.1 q.2) =ᶠ[𝓝 p]
      (fun q : ℝ × E => F q.1 (T q.2)) := by
    filter_upwards
      [(isOpen_Ioo.preimage continuous_fst).mem_nhds hp.1,
       (hA.preimage hspcont).mem_nhds hp.2,
       (isOpen_Ioo.preimage htcont).mem_nhds hTtime] with q hqr hqa hqt
    have hqA : proj4 (T q.2) ∈ A := by simpa [hTspace] using hqa
    exact (periodicRadialFrame_translate hP F q.1 n q.2).symm.trans
      (periodicRadialFrame_agrees hP hper hqr hqA hqt)
  exact (hG.congr_of_eventuallyEq hev).contDiffWithinAt

namespace NormalChart4

variable {S : HorizonShell4} (c : NormalChart4 S)

/-- On a spatial open neighborhood whose complete generator overlap
strip is in a local existence domain, the actual radial parallel frame
extends periodically to every generator time. The initial frame and
the native Christoffel ODE are retained. -/
theorem periodicRadialFrame_spec {Ω : ℝ} {g : MetricField}
    (hg : GaussianNullVacuumData4 S Ω g) (hΩ : Ω ≠ 0)
    {ε : ℝ} (hε : 0 < ε) {W : Set E} (hW : IsOpen W)
    {A : Set E4} (hA : IsOpen A) {F : ℝ → E → I → E}
    (hcover : ∀ z : E, proj4 z ∈ A →
      z 0 ∈ Ioo (-HorizonShell4.period Ω) (2 * HorizonShell4.period Ω) → z ∈ W)
    (hF : ContDiffOn ℝ ∞ (fun p : ℝ × E => F p.1 p.2) (Ioo (-ε) ε ×ˢ W))
    (hinit : ∀ z ∈ W, F 0 z = e)
    (hdom : ∀ r ∈ Ioo (-ε) ε, ∀ z ∈ W, z + r • e 1 ∈ c.spacetimeDomain)
    (hode : ∀ r ∈ Ioo (-ε) ε, ∀ z ∈ W, ∀ i a : I,
      HasDerivAt (fun t => F t z i a) (c.radialParallelRhs g z (r, F r z i) a) r) :
    let G := periodicRadialFrame (HorizonShell4.period_pos hΩ) F
    ContDiffOn ℝ ∞ (fun p : ℝ × E => G p.1 p.2)
      (Ioo (-ε) ε ×ˢ (proj4 ⁻¹' A)) ∧
    (∀ z : E, proj4 z ∈ A → G 0 z = e) ∧
    (∀ r ∈ Ioo (-ε) ε, ∀ z : E, proj4 z ∈ A →
      z + r • e 1 ∈ c.spacetimeDomain ∧ ∀ i a : I,
      HasDerivAt (fun t => G t z i a) (c.radialParallelRhs g z (r, G r z i) a) r) := by
  let P := HorizonShell4.period Ω
  have hP : 0 < P := HorizonShell4.period_pos hΩ
  let G := periodicRadialFrame hP F
  have hper : ∀ r ∈ Ioo (-ε) ε, ∀ z : E, proj4 z ∈ A →
      z 0 ∈ Ioo (-P) P →
      F r (HorizonShell4.vTranslationFlow P z) = F r z := by
    intro r hr z hz ht
    have hzW := hcover z hz ⟨ht.1, by linarith [ht.2]⟩
    have hz'W := hcover (HorizonShell4.vTranslationFlow P z)
      (by simpa [HorizonShell4.vTranslationFlow] using hz) (by
        simp only [HorizonShell4.vTranslationFlow, embed4_zero_coord]
        exact ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    exact c.radialFrame_periodic_overlap hg hΩ hε hinit hdom hode hzW hz'W hr
  have hrepW (z : E) (hz : proj4 z ∈ A) : periodRepresentative hP z ∈ W := by
    have ht := periodRepresentative_time hP z
    exact hcover _ (by simpa using hz) ⟨by linarith [ht.1], by linarith [ht.2]⟩
  refine ⟨periodicRadialFrame_smooth hP hW hA hcover hF hper, ?_, ?_⟩
  · intro z hz
    exact hinit _ (hrepW z hz)
  · intro r hr z hz
    let n : ℤ := -toIcoDiv hP 0 (z 0)
    let T := HorizonShell4.vTranslationFlow (n • P)
    have hrep : periodRepresentative hP z = T z := by
      rw [periodRepresentative_eq_translate]
      simp [T, n, neg_smul]
    have hlocal := hdom r hr (periodRepresentative hP z) (hrepW z hz)
    have hshift : periodRepresentative hP z + r • e 1 = T (z + r • e 1) := by
      rw [hrep]
      exact (vTranslation_radial_add (n • P) r z).symm
    have hglobal : z + r • e 1 ∈ c.spacetimeDomain := by
      rw [hshift] at hlocal
      simpa [spacetimeDomain, T, HorizonShell4.vTranslationFlow] using hlocal
    refine ⟨hglobal, ?_⟩
    intro i a
    have he (b : I) : c.Γc g (periodRepresentative hP z + r • e 1) a 1 b =
        c.Γc g (z + r • e 1) a 1 b := by
      rw [hshift]
      exact c.connection_periodic_zsmul hg hΩ n hglobal a 1 b
    simpa only [G, periodicRadialFrame, radialParallelRhs, he] using
      hode r hr (periodRepresentative hP z) (hrepW z hz) i a

end NormalChart4
end TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
