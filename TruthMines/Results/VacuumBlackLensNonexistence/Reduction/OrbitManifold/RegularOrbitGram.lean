module

public import TruthMines.Results.VacuumBlackLensNonexistence.Reduction.OrbitManifold.SimplyConnectedSurface
public import TruthMines.Results.VacuumBlackLensNonexistence.Reduction.OrbitManifold.VacuumCircularityBase
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Manifold-Level Derivation of `SmoothVacuumBlackHoleExterior.regular_orbit_gram` (Theorem B)

Derives both regular-orbit Killing Gram conditions unconditionally from `(A1)`–`(A4)` and
`Ric(g) = 0`:
1. Strict positive definiteness of the `2×2` axial Killing Gram block on `regularExterior S`,
   obtained by stationary isometry pullback to the spacelike slice `S.SliceInt`.
2. Strict negativity `(S.killingGram p).det < 0` on `regularExterior S`, proved via:
   - Pointwise 5D vacuum circularity contraction (`exterior_circularity_fiveForm_zero`) yielding
     the linear homogeneous ODE `d(det G)_p(w) = c(p, w) · (det G)(p)` along `w ∈ V_p^⊥`.
   - Future-directedness of the `-d(sliceTime)` gradient on `S.exterior` and future-nullness of
     the canonical stationary-axial combination `ℓ = T - ω₁ Φ₁ - ω₂ Φ₂` on `{det G = 0}`.
   - Smooth quotient vector fields `Y = areaDualVec ν_B` and `Y' = dπ(((π^* μ_B)^♯))` on the
     simply connected 2-manifold `BReg S`, with `Z_B = {det gramOnB = 0}` flow-invariant under `Y'`
     by local Grönwall uniqueness and `Y' = f · Y` (`f > 0`) on `Z_B`.
   - Axis-avoiding corner-rounded smooth future-timelike crossing curves from `endQuadBRegR`
     through any point of `Z_B` back to `endQuadBRegR`, contradicting
     `no_invariant_zero_set_crossed_from_end`.
-/

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace TruthMines.Results.VacuumBlackLensNonexistence.Reduction.OrbitManifold

open Bundle Filter Matrix Set Topology
open scoped Classical ContDiff Manifold BigOperators Matrix

open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.ManifoldFlow
open TruthMines.Results.VacuumBlackLensNonexistence
open TruthMines.Results.VacuumBlackLensNonexistence.OrbitSpace
open TruthMines.Results.WeylBlackLens
open TruthMines.Results.VacuumBlackLensNonexistence.Reduction

noncomputable section

/-! ## Smoothness Helpers for Real-Valued Functions & Tangent Sections -/

section SmoothRealHelpers

private theorem contMDiffAt_real_add {E M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    {f g : M → ℝ} {x : M}
    (hf : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f x) (hg : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ g x) :
    ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (fun y => f y + g y) x :=
  (contDiff_add.contMDiff.contMDiffAt (x := (f x, g x))).comp x (hf.prodMk_space hg)

private theorem contMDiffAt_real_neg {E M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    {f : M → ℝ} {x : M}
    (hf : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f x) :
    ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (fun y => -f y) x :=
  (contDiff_neg.contMDiff.contMDiffAt (x := f x)).comp x hf

private theorem contMDiffAt_real_sub {E M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    {f g : M → ℝ} {x : M}
    (hf : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f x) (hg : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ g x) :
    ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (fun y => f y - g y) x := by
  simpa only [sub_eq_add_neg] using contMDiffAt_real_add hf (contMDiffAt_real_neg hg)

private theorem contMDiffAt_real_mul {E M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    {f g : M → ℝ} {x : M}
    (hf : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f x) (hg : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ g x) :
    ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (fun y => f y * g y) x :=
  (contDiff_mul.contMDiff.contMDiffAt (x := (f x, g x))).comp x (hf.prodMk_space hg)

private theorem contMDiffAt_real_div {E M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    {f g : M → ℝ} {x : M}
    (hf : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f x) (hg : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ g x)
    (hg0 : g x ≠ 0) :
    ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (fun y => f y / g y) x := by
  have hinv : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (fun y => (g y)⁻¹) x :=
    ((contDiffAt_inv ℝ hg0).contMDiffAt).comp x hg
  simpa only [div_eq_mul_inv] using contMDiffAt_real_mul hf hinv

private theorem contMDiffAt_real_sum {ι E M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    (s : Finset ι) {f : ι → M → ℝ} {x : M}
    (hf : ∀ i ∈ s, ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (f i) x) :
    ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (fun y => ∑ i ∈ s, f i y) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (contMDiffAt_const : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (fun _ => (0 : ℝ)) x)
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact contMDiffAt_real_add (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private theorem contMDiffAt_real_prod {ι E M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    (s : Finset ι) {f : ι → M → ℝ} {x : M}
    (hf : ∀ i ∈ s, ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (f i) x) :
    ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (fun y => ∏ i ∈ s, f i y) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (contMDiffAt_const : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (fun _ => (1 : ℝ)) x)
  | insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact contMDiffAt_real_mul (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private theorem contMDiffAt_tangent_sum {ι E M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ, E) ∞ M]
    (s : Finset ι) {c : ι → M → ℝ} {V : ι → (p : M) → TangentSpace 𝓘(ℝ, E) p} {p₀ : M}
    (hc : ∀ i ∈ s, ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (c i) p₀)
    (hV : ∀ i ∈ s, ContMDiffAt 𝓘(ℝ, E) (𝓘(ℝ, E)).tangent ∞
      (fun p => TotalSpace.mk' E p (V i p)) p₀) :
    ContMDiffAt 𝓘(ℝ, E) (𝓘(ℝ, E)).tangent ∞
      (fun p => TotalSpace.mk' E p (∑ i ∈ s, c i p • V i p)) p₀ := by
  classical
  rw [Bundle.contMDiffAt_section]
  let tr := trivializationAt E (TangentSpace 𝓘(ℝ, E)) p₀
  have hbase : tr.baseSet ∈ 𝓝 p₀ :=
    tr.open_baseSet.mem_nhds (mem_baseSet_trivializationAt E (TangentSpace 𝓘(ℝ, E)) p₀)
  have hterm : ∀ i ∈ s, ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞
      (fun p => c i p • (tr (TotalSpace.mk' E p (V i p))).2) p₀ := fun i hi => by
    have hVi : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞
        (fun p => (tr (TotalSpace.mk' E p (V i p))).2) p₀ :=
      (Bundle.contMDiffAt_section p₀).mp (hV i hi)
    have hsm : ContDiff ℝ ∞ (fun z : ℝ × E => z.1 • z.2) := contDiff_fst.smul contDiff_snd
    exact (hsm.contMDiff.contMDiffAt (x := (c i p₀, (tr (TotalSpace.mk' E p₀ (V i p₀))).2))).comp p₀
      ((hc i hi).prodMk_space hVi)
  have hfin_sum : ∀ t : Finset ι, (∀ i ∈ t, i ∈ s) →
      ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞
        (fun p => ∑ i ∈ t, c i p • (tr (TotalSpace.mk' E p (V i p))).2) p₀ := by
    intro t ht
    induction t using Finset.induction_on with
    | empty => simpa using (contMDiffAt_const : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (fun _ => (0 : E)) p₀)
    | insert a t ha ih =>
      simp_rw [Finset.sum_insert ha]
      have h1 := hterm a (ht a (Finset.mem_insert_self a t))
      have h2 := ih fun i hi => ht i (Finset.mem_insert_of_mem hi)
      exact (contDiff_add.contMDiff.contMDiffAt).comp p₀ (h1.prodMk_space h2)
  refine (hfin_sum s (fun _ hi => hi)).congr_of_eventuallyEq ?_
  filter_upwards [hbase] with p hp
  let L := (tr.linear ℝ hp).mk'
  change L (∑ i ∈ s, c i p • V i p) = ∑ i ∈ s, c i p • L (V i p)
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => L.map_smul (c i p) (V i p)

end SmoothRealHelpers

/-! ## Section 1: Axial Gram Positivity, `sliceTime` Derivatives & Asymptotic `det G < 0` -/

section AxialAndAsymptotic

/-- First conjunct of Theorem B: at every regular orbit `p ∈ regularExterior S`, every nonzero
axial Killing combination `c 0 • S.Φ₁ p + c 1 • S.Φ₂ p` is strictly spacelike. -/
theorem regular_axial_pos (S : SmoothVacuumBlackHoleExterior) {p : S.M}
    (hp : p ∈ regularExterior S) {c : Fin 2 → ℝ} (hc : c ≠ 0) :
    0 < S.g.form p (c 0 • S.Φ₁ p + c 1 • S.Φ₂ p) (c 0 • S.Φ₁ p + c 1 • S.Φ₂ p) := by
  let s : ℝ := sliceTime S p
  let q : S.SliceInt := sliceProj S p
  let qM : S.M := S.sliceMarking.map q
  have hflow : S.stationFlow s qM = p := sliceFlow_sliceFlowInv S hp.1
  have hpush1 : mfderiv IC₅ IC₅ (S.stationFlow s) qM (S.Φ₁ qM) =
      S.Φ₁ (S.stationFlow s qM) :=
    killingFieldM_pushforward_station S s 1 qM
  have hpush2 : mfderiv IC₅ IC₅ (S.stationFlow s) qM (S.Φ₂ qM) =
      S.Φ₂ (S.stationFlow s qM) :=
    killingFieldM_pushforward_station S s 2 qM
  let vq : TangentSpace 𝓘(ℝ, Coord4) q := c 0 • ΦSlice₁ S q + c 1 • ΦSlice₂ S q
  have hmap_vq : mfderiv 𝓘(ℝ, Coord4) IC₅ S.sliceMarking.map q vq =
      c 0 • S.Φ₁ qM + c 1 • S.Φ₂ qM := by
    dsimp [vq, qM]
    rw [map_add, map_smul, map_smul, mfderiv_sliceMarking_ΦSlice₁, mfderiv_sliceMarking_ΦSlice₂]
  have hvq_ne : vq ≠ 0 := by
    intro h0
    apply hc
    apply hp.2 c
    have h1 : c 0 • S.Φ₁ qM + c 1 • S.Φ₂ qM = 0 := by
      rw [← hmap_vq, h0, map_zero]
    have h2 : mfderiv IC₅ IC₅ (S.stationFlow s) qM (c 0 • S.Φ₁ qM + c 1 • S.Φ₂ qM) = 0 := by
      rw [h1, map_zero]
    rw [map_add, map_smul, map_smul, hpush1, hpush2] at h2
    exact hflow ▸ h2
  have hpos_q : 0 < (gSlice S).form q vq vq := gSlice_pos S q hvq_ne
  have hgSlice_eq : (gSlice S).form q vq vq =
      S.g.form qM (c 0 • S.Φ₁ qM + c 1 • S.Φ₂ qM) (c 0 • S.Φ₁ qM + c 1 • S.Φ₂ qM) := by
    change S.g.form qM (mfderiv 𝓘(ℝ, Coord4) IC₅ S.sliceMarking.map q vq)
        (mfderiv 𝓘(ℝ, Coord4) IC₅ S.sliceMarking.map q vq) = _
    rw [hmap_vq]
  have hisom : S.g.form (S.stationFlow s qM)
      (c 0 • S.Φ₁ (S.stationFlow s qM) + c 1 • S.Φ₂ (S.stationFlow s qM))
      (c 0 • S.Φ₁ (S.stationFlow s qM) + c 1 • S.Φ₂ (S.stationFlow s qM)) =
      S.g.form qM (c 0 • S.Φ₁ qM + c 1 • S.Φ₂ qM) (c 0 • S.Φ₁ qM + c 1 • S.Φ₂ qM) := by
    rw [← hpush1, ← hpush2, ← map_smul, ← map_smul, ← map_add, S.station_isom]
  have haux : ∀ {p₁ p₂ : S.M} (heq : p₁ = p₂),
      0 < S.g.form p₁ (c 0 • S.Φ₁ p₁ + c 1 • S.Φ₂ p₁) (c 0 • S.Φ₁ p₁ + c 1 • S.Φ₂ p₁) →
      0 < S.g.form p₂ (c 0 • S.Φ₁ p₂ + c 1 • S.Φ₂ p₂) (c 0 • S.Φ₁ p₂ + c 1 • S.Φ₂ p₂) := by
    rintro _ _ rfl h; exact h
  refine haux hflow ?_
  rw [hisom, ← hgSlice_eq]
  exact hpos_q

/-- On `regularExterior S`, the `2×2` axial Gram block `OrbitSpace.axialBlock (S.killingGram p)`
has strictly positive determinant. -/
theorem regular_axialBlock_det_pos (S : SmoothVacuumBlackHoleExterior) {p : S.M}
    (hp : p ∈ regularExterior S) :
    0 < (OrbitSpace.axialBlock (S.killingGram p)).det := by
  let G := S.killingGram p
  have hGsym : G.IsSymm := by
    ext i j; simp only [G, Matrix.transpose_apply, SmoothVacuumBlackHoleExterior.killingGram,
      Matrix.of_apply]; exact S.g.symmetric p _ _
  have h1 : 0 < G 1 1 := by
    have := regular_axial_pos S hp (c := ![1, 0]) (fun h => one_ne_zero (congrFun h 0))
    simpa [G, SmoothVacuumBlackHoleExterior.killingGram] using this
  have hdet : (OrbitSpace.axialBlock G).det = G 1 1 * G 2 2 - G 1 2 * G 2 1 :=
    Matrix.det_fin_two _
  have h21 : G 2 1 = G 1 2 := congrFun (congrFun hGsym 1) 2
  by_contra hle; push Not at hle
  have hquad := regular_axial_pos S hp (c := ![-G 1 2, G 1 1]) (fun h => h1.ne' (congrFun h 1))
  have hexp : S.g.form p ((-G 1 2) • S.Φ₁ p + G 1 1 • S.Φ₂ p)
      ((-G 1 2) • S.Φ₁ p + G 1 1 • S.Φ₂ p) =
      G 1 1 * (OrbitSpace.axialBlock G).det := by
    simp only [map_add, map_smul, _root_.add_apply, _root_.smul_apply, smul_eq_mul, hdet, h21]
    have hg11 : S.g.form p (S.Φ₁ p) (S.Φ₁ p) = G 1 1 := rfl
    have hg12 : S.g.form p (S.Φ₁ p) (S.Φ₂ p) = G 1 2 := rfl
    have hg21 : S.g.form p (S.Φ₂ p) (S.Φ₁ p) = G 1 2 := by rw [S.g.symmetric]; rfl
    have hg22 : S.g.form p (S.Φ₂ p) (S.Φ₂ p) = G 2 2 := rfl
    rw [hg11, hg12, hg21, hg22]; ring
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hquad
  rw [hexp] at hquad
  nlinarith

/-- Behavior of `sliceTime S` under `S.stationFlow` on `S.exterior`. -/
theorem sliceTime_stationFlow (S : SmoothVacuumBlackHoleExterior) (s : ℝ) {p : S.M}
    (hp : p ∈ S.exterior) :
    sliceTime S (S.stationFlow s p) = sliceTime S p + s := by
  have hp_eq : p = sliceFlow S (sliceTime S p, sliceProj S p) :=
    (sliceFlow_sliceFlowInv S hp).symm
  have hflow : S.stationFlow s p = sliceFlow S (sliceTime S p + s, sliceProj S p) := by
    conv_lhs => rw [hp_eq]
    simp [sliceFlow, ← S.station_add, add_comm]
  rw [hflow]
  exact congrArg Prod.fst (sliceFlowInv_sliceFlow S (sliceTime S p + s, sliceProj S p))

/-- Behavior of `sliceTime S` under `S.axialFlow` on `S.exterior`. -/
theorem sliceTime_axialFlow (S : SmoothVacuumBlackHoleExterior) (θ₁ θ₂ : ℝ) {p : S.M}
    (hp : p ∈ S.exterior) :
    sliceTime S (S.axialFlow θ₁ θ₂ p) = sliceTime S p := by
  have hp_eq : p = sliceFlow S (sliceTime S p, sliceProj S p) :=
    (sliceFlow_sliceFlowInv S hp).symm
  have hflow : S.axialFlow θ₁ θ₂ p =
      sliceFlow S (sliceTime S p, axialSlice S θ₁ θ₂ (sliceProj S p)) := by
    conv_lhs => rw [hp_eq]
    dsimp [sliceFlow]
    rw [← S.flow_comm, ← sliceMarking_axialSlice]
  rw [hflow]
  change (sliceFlowInv S (sliceFlow S (sliceTime S p, axialSlice S θ₁ θ₂ (sliceProj S p)))).1 =
    sliceTime S p
  rw [sliceFlowInv_sliceFlow]

/-- Directional derivatives of `sliceTime S` (as `mvfderiv : T_p M →L[ℝ] ℝ`) along `(T, Φ₁, Φ₂)`
at `p ∈ S.exterior`: `d(sliceTime)(T) = 1`, `d(sliceTime)(Φ₁) = 0`, `d(sliceTime)(Φ₂) = 0`. -/
theorem mvfderiv_sliceTime_killing (S : SmoothVacuumBlackHoleExterior) {p : S.M}
    (hp : p ∈ S.exterior) (r : Fin 3) :
    mvfderiv IC₅ (sliceTime S) p (killingFieldM S r p) =
      if r = 0 then 1 else 0 := by
  have hst_md : MDifferentiableAt IC₅ 𝓘(ℝ, ℝ) (sliceTime S) p :=
    ((sliceTime_smoothOn S).contMDiffAt ((isOpen_exterior S).mem_nhds hp)).mdifferentiableAt (by simp)
  fin_cases r
  · change fromTS (sliceTime S p) (mfderiv IC₅ 𝓘(ℝ, ℝ) (sliceTime S) p (S.T p)) = 1
    rw [S.T_gen p]
    have horb_md : MDifferentiableAt 𝓘(ℝ, ℝ) IC₅ (fun s => S.stationFlow s p) (0 : ℝ) :=
      (S.station_smooth.comp (contMDiff_id.prodMk contMDiff_const)).mdifferentiable (by simp) (0 : ℝ)
    have hcomp := mfderiv_comp_apply (I := 𝓘(ℝ, ℝ)) (I' := IC₅) (I'' := 𝓘(ℝ, ℝ))
      (g := sliceTime S) (f := fun s => S.stationFlow s p) (0 : ℝ)
      (by simpa [S.station_zero] using hst_md) horb_md (1 : ℝ)
    have h0 : S.stationFlow 0 p = p := S.station_zero p
    have haux : ∀ {q : S.M} (hq : q = p),
        fromTS (sliceTime S q)
          (mfderiv IC₅ 𝓘(ℝ, ℝ) (sliceTime S) q
            (mfderiv 𝓘(ℝ, ℝ) IC₅ (fun s => S.stationFlow s p) 0 (1 : ℝ))) =
        fromTS (sliceTime S p)
          (mfderiv IC₅ 𝓘(ℝ, ℝ) (sliceTime S) p
            (mfderiv 𝓘(ℝ, ℝ) IC₅ (fun s => S.stationFlow s p) 0 (1 : ℝ))) := by
      rintro _ rfl; rfl
    rw [← haux h0, ← hcomp]
    have heq : (sliceTime S ∘ fun s => S.stationFlow s p) = fun s => sliceTime S p + s := by
      funext s; exact sliceTime_stationFlow S s hp
    have hfd : HasFDerivAt (sliceTime S ∘ fun s => S.stationFlow s p)
        (ContinuousLinearMap.id ℝ ℝ) 0 := by
      rw [heq]
      exact (hasFDerivAt_id (0 : ℝ)).const_add (sliceTime S p)
    rw [mfderiv_eq_fderiv, hfd.fderiv]
    rfl
  · change fromTS (sliceTime S p) (mfderiv IC₅ 𝓘(ℝ, ℝ) (sliceTime S) p (S.Φ₁ p)) = 0
    rw [S.Φ₁_gen p]
    have horb_md : MDifferentiableAt 𝓘(ℝ, ℝ) IC₅ (fun θ => S.axialFlow θ 0 p) (0 : ℝ) :=
      (S.axial_smooth.comp ((contMDiff_id.prodMk contMDiff_const).prodMk contMDiff_const)).mdifferentiable
        (by simp) (0 : ℝ)
    have hcomp := mfderiv_comp_apply (I := 𝓘(ℝ, ℝ)) (I' := IC₅) (I'' := 𝓘(ℝ, ℝ))
      (g := sliceTime S) (f := fun θ => S.axialFlow θ 0 p) (0 : ℝ)
      (by simpa [S.axial_zero] using hst_md) horb_md (1 : ℝ)
    have h0 : S.axialFlow 0 0 p = p := S.axial_zero p
    have haux : ∀ {q : S.M} (hq : q = p),
        fromTS (sliceTime S q)
          (mfderiv IC₅ 𝓘(ℝ, ℝ) (sliceTime S) q
            (mfderiv 𝓘(ℝ, ℝ) IC₅ (fun θ => S.axialFlow θ 0 p) 0 (1 : ℝ))) =
        fromTS (sliceTime S p)
          (mfderiv IC₅ 𝓘(ℝ, ℝ) (sliceTime S) p
            (mfderiv 𝓘(ℝ, ℝ) IC₅ (fun θ => S.axialFlow θ 0 p) 0 (1 : ℝ))) := by
      rintro _ rfl; rfl
    rw [← haux h0, ← hcomp]
    have heq : (sliceTime S ∘ fun θ => S.axialFlow θ 0 p) = fun _ => sliceTime S p := by
      funext θ; exact sliceTime_axialFlow S θ 0 hp
    have hfd : HasFDerivAt (sliceTime S ∘ fun θ => S.axialFlow θ 0 p)
        (0 : ℝ →L[ℝ] ℝ) 0 := by
      rw [heq]; exact hasFDerivAt_const (𝕜 := ℝ) (sliceTime S p) (0 : ℝ)
    rw [mfderiv_eq_fderiv, hfd.fderiv]
    rfl
  · change fromTS (sliceTime S p) (mfderiv IC₅ 𝓘(ℝ, ℝ) (sliceTime S) p (S.Φ₂ p)) = 0
    rw [S.Φ₂_gen p]
    have horb_md : MDifferentiableAt 𝓘(ℝ, ℝ) IC₅ (fun θ => S.axialFlow 0 θ p) (0 : ℝ) :=
      (S.axial_smooth.comp ((contMDiff_const.prodMk contMDiff_id).prodMk contMDiff_const)).mdifferentiable
        (by simp) (0 : ℝ)
    have hcomp := mfderiv_comp_apply (I := 𝓘(ℝ, ℝ)) (I' := IC₅) (I'' := 𝓘(ℝ, ℝ))
      (g := sliceTime S) (f := fun θ => S.axialFlow 0 θ p) (0 : ℝ)
      (by simpa [S.axial_zero] using hst_md) horb_md (1 : ℝ)
    have h0 : S.axialFlow 0 0 p = p := S.axial_zero p
    have haux : ∀ {q : S.M} (hq : q = p),
        fromTS (sliceTime S q)
          (mfderiv IC₅ 𝓘(ℝ, ℝ) (sliceTime S) q
            (mfderiv 𝓘(ℝ, ℝ) IC₅ (fun θ => S.axialFlow 0 θ p) 0 (1 : ℝ))) =
        fromTS (sliceTime S p)
          (mfderiv IC₅ 𝓘(ℝ, ℝ) (sliceTime S) p
            (mfderiv 𝓘(ℝ, ℝ) IC₅ (fun θ => S.axialFlow 0 θ p) 0 (1 : ℝ))) := by
      rintro _ rfl; rfl
    rw [← haux h0, ← hcomp]
    have heq : (sliceTime S ∘ fun θ => S.axialFlow 0 θ p) = fun _ => sliceTime S p := by
      funext θ; exact sliceTime_axialFlow S 0 θ hp
    have hfd : HasFDerivAt (sliceTime S ∘ fun θ => S.axialFlow 0 θ p)
        (0 : ℝ →L[ℝ] ℝ) 0 := by
      rw [heq]; exact hasFDerivAt_const (𝕜 := ℝ) (sliceTime S p) (0 : ℝ)
    rw [mfderiv_eq_fderiv, hfd.fderiv]
    rfl

/-- The three Killing fields `(T, Φ₁, Φ₂)` are linearly independent at every `p ∈ regularExterior S`. -/
theorem killingFieldM_linearIndependent (S : SmoothVacuumBlackHoleExterior) {p : S.M}
    (hp : p ∈ regularExterior S) :
    LinearIndependent ℝ (fun r : Fin 3 => killingFieldM S r p) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  rw [Fin.sum_univ_three] at hc
  have hc0 : c 0 = 0 := by
    have hd := congrArg (mvfderiv IC₅ (sliceTime S) p) hc
    rw [map_add, map_add, map_smul, map_smul, map_smul, map_zero,
        mvfderiv_sliceTime_killing S hp.1 0,
        mvfderiv_sliceTime_killing S hp.1 1,
        mvfderiv_sliceTime_killing S hp.1 2] at hd
    have h10 : (1 : Fin 3) ≠ 0 := by decide
    have h20 : (2 : Fin 3) ≠ 0 := by decide
    simp only [↓reduceIte, h10, h20, smul_eq_mul] at hd
    linarith
  have h12 : c 1 • S.Φ₁ p + c 2 • S.Φ₂ p = 0 := by
    rw [hc0, zero_smul, zero_add] at hc
    exact hc
  have hc12 := hp.2 ![c 1, c 2] h12
  intro i; fin_cases i
  · exact hc0
  · exact congrFun hc12 0
  · exact congrFun hc12 1

/-- Around any `p₀ ∈ regularExterior S`, there exist an open neighborhood `U₀ ⊆ regularExterior S`
of `p₀` and smooth local tangent vector fields `e : Fin 3 → TangentField IC₅ S.M` such that
`S.g.form p (killingFieldM S r p) (e s p) = δ_{rs}` for all `p ∈ U₀`. -/
theorem exists_local_dual_killing_fields (S : SmoothVacuumBlackHoleExterior) {p₀ : S.M}
    (hp₀ : p₀ ∈ regularExterior S) :
    ∃ (U₀ : Set S.M) (e : Fin 3 → PseudoRiemannianMetric.TangentField IC₅ S.M),
      IsOpen U₀ ∧ p₀ ∈ U₀ ∧ U₀ ⊆ regularExterior S ∧
      (∀ s : Fin 3, ContMDiffOn IC₅ IC₅.tangent ∞ (T% (e s)) U₀) ∧
      (∀ p ∈ U₀, ∀ r s : Fin 3,
        S.g.form p (killingFieldM S r p) (e s p) = if r = s then 1 else 0) := by
  let Euc3 := EuclideanSpace ℝ (Fin 3)
  let evalK : TangentSpace IC₅ p₀ →ₗ[ℝ] Euc3 :=
    { toFun := fun u => (EuclideanSpace.equiv (Fin 3) ℝ).symm
        (fun r => S.g.form p₀ (killingFieldM S r p₀) u)
      map_add' := fun u v => by
        rw [← map_add (EuclideanSpace.equiv (Fin 3) ℝ).symm]; congr 1; ext r; simp
      map_smul' := fun c u => by
        rw [← map_smul (EuclideanSpace.equiv (Fin 3) ℝ).symm]; congr 1; ext r; simp }
  have hsurj : Function.Surjective evalK := by
    rw [← LinearMap.range_eq_top]
    let W : Submodule ℝ Euc3 := LinearMap.range evalK
    have hW_orth : Wᗮ = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro y hy
      have hcomb_orth : ∀ u : TangentSpace IC₅ p₀,
          S.g.form p₀ (∑ r : Fin 3, (EuclideanSpace.equiv (Fin 3) ℝ y r) • killingFieldM S r p₀) u = 0 := fun u => by
        have h0 : inner ℝ y (evalK u) = 0 := (Submodule.mem_orthogonal' W y).mp hy _ ⟨u, rfl⟩
        rw [PiLp.inner_apply] at h0
        rw [map_sum, FunLike.coe_sum, Finset.sum_apply]
        simp only [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
        simpa [evalK, EuclideanSpace.equiv, mul_comm] using h0
      have hcomb0 : ∑ r : Fin 3, (EuclideanSpace.equiv (Fin 3) ℝ y r) • killingFieldM S r p₀ = 0 :=
        S.g.eq_of_form_eq fun u => by rw [hcomb_orth u, map_zero, _root_.zero_apply]
      have hLI := Fintype.linearIndependent_iff.mp (killingFieldM_linearIndependent S hp₀)
        (fun r => EuclideanSpace.equiv (Fin 3) ℝ y r) hcomb0
      apply (EuclideanSpace.equiv (Fin 3) ℝ).injective
      ext r; simpa using hLI r
    have hcl : IsClosed (W : Set Euc3) := Submodule.closed_of_finiteDimensional W
    have := Submodule.sup_orthogonal_of_hasOrthogonalProjection (K := W)
    rw [hW_orth, sup_bot_eq] at this
    exact this
  have hex_v0 : ∀ s : Fin 3, ∃ v : TangentSpace IC₅ p₀,
      ∀ r : Fin 3, S.g.form p₀ (killingFieldM S r p₀) v = if r = s then 1 else 0 := fun s => by
    obtain ⟨v, hv⟩ := hsurj ((EuclideanSpace.equiv (Fin 3) ℝ).symm (Pi.single s (1 : ℝ)))
    refine ⟨v, fun r => ?_⟩
    have hr := congrFun (congrArg (EuclideanSpace.equiv (Fin 3) ℝ) hv) r
    simpa [evalK, Pi.single_apply, eq_comm] using hr
  choose v₀ hv₀ using hex_v0
  let cM := chartAt Coord5 p₀
  have hcM_mem : cM ∈ IsManifold.maximalAtlas IC₅ ∞ S.M := IsManifold.chart_mem_maximalAtlas p₀
  have hp₀_src : p₀ ∈ cM.source := mem_chart_source Coord5 p₀
  let u₀ : Fin 3 → Coord5 := fun s => fromTS (cM p₀) (mfderiv IC₅ IC₅ cM p₀ (v₀ s))
  let E : Fin 3 → PseudoRiemannianMetric.TangentField IC₅ S.M :=
    fun s p => AtlasChart.field cM (u₀ s) p
  have hE_p0 : ∀ s : Fin 3, E s p₀ = v₀ s := fun s => by
    apply (AtlasChart.deriv_invertible cM hcM_mem hp₀_src).injective
    have hp := AtlasChart.push_field cM hcM_mem (u₀ s) hp₀_src
    change mfderiv IC₅ IC₅ cM p₀ (AtlasChart.field cM (u₀ s) p₀) = mfderiv IC₅ IC₅ cM p₀ (v₀ s)
    exact hp
  let P : S.M → Matrix (Fin 3) (Fin 3) ℝ :=
    fun p => Matrix.of fun r s => S.g.form p (killingFieldM S r p) (E s p)
  have hP_p0 : P p₀ = 1 := by
    ext r s
    simp only [P, Matrix.of_apply, hE_p0, hv₀, Matrix.one_apply]
  have hP_entry_at : ∀ q ∈ cM.source, ∀ r s : Fin 3,
      ContMDiffAt IC₅ 𝓘(ℝ, ℝ) ∞ (fun p => P p r s) q := by
    intro q hq r s
    have htot := (S.g.smooth_form q).clm_bundle_apply₂
      (killingFieldM_smooth S r q) (AtlasChart.field_smooth cM hcM_mem (u₀ s) hq)
    exact (Bundle.contMDiffAt_section q).mp htot
  have hP_det_at : ∀ q ∈ cM.source, ContMDiffAt IC₅ 𝓘(ℝ, ℝ) ∞ (fun p => (P p).det) q := by
    intro q hq
    have heq : (fun p => (P p).det) =
        fun p => ∑ τ : Equiv.Perm (Fin 3), (Equiv.Perm.sign τ : ℝ) * ∏ k : Fin 3, P p (τ k) k := by
      funext p; rw [Matrix.det_apply]
      refine Finset.sum_congr rfl fun τ _ => by rw [Units.smul_def, zsmul_eq_mul]
    rw [heq]
    exact contMDiffAt_real_sum Finset.univ fun τ _ =>
      contMDiffAt_real_mul contMDiffAt_const
        (contMDiffAt_real_prod Finset.univ fun k _ => hP_entry_at q hq (τ k) k)
  let U₀ : Set S.M :=
    {p ∈ cM.source ∩ regularExterior S | (1 / 2 : ℝ) < (P p).det}
  have hU₀_open : IsOpen U₀ := by
    have h1 : IsOpen (cM.source ∩ regularExterior S) :=
      cM.open_source.inter (isOpen_regularExterior S)
    have hcont : ContinuousOn (fun p => (P p).det) (cM.source ∩ regularExterior S) :=
      fun q hq => (hP_det_at q hq.1).continuousAt.continuousWithinAt
    exact hcont.isOpen_inter_preimage h1 isOpen_Ioi
  have hp₀_U₀ : p₀ ∈ U₀ := by
    refine ⟨⟨hp₀_src, hp₀⟩, ?_⟩
    rw [hP_p0, Matrix.det_one]; norm_num
  have hP_inv_at : ∀ q ∈ U₀, ∀ k s : Fin 3,
      ContMDiffAt IC₅ 𝓘(ℝ, ℝ) ∞ (fun p => (P p)⁻¹ k s) q := by
    intro q hq k s
    have hadj_at : ContMDiffAt IC₅ 𝓘(ℝ, ℝ) ∞ (fun p => (P p).adjugate k s) q := by
      have heq : (fun p => (P p).adjugate k s) =
          fun p => ∑ τ : Equiv.Perm (Fin 3), (Equiv.Perm.sign τ : ℝ) *
            ∏ j : Fin 3, (Matrix.updateRow (P p) s (Pi.single k (1 : ℝ))) (τ j) j := by
        funext p; rw [Matrix.adjugate_apply, Matrix.det_apply]
        refine Finset.sum_congr rfl fun τ _ => by rw [Units.smul_def, zsmul_eq_mul]
      rw [heq]
      refine contMDiffAt_real_sum Finset.univ fun τ _ =>
        contMDiffAt_real_mul contMDiffAt_const
          (contMDiffAt_real_prod Finset.univ fun j _ => ?_)
      by_cases hjs : τ j = s
      · simp only [hjs, Matrix.updateRow_self]; exact contMDiffAt_const
      · simp only [Matrix.updateRow_ne hjs]; exact hP_entry_at q hq.1.1 (τ j) j
    have heq_inv : (fun p => (P p)⁻¹ k s) = fun p => (P p).adjugate k s / (P p).det := by
      funext p
      rw [Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv', smul_eq_mul, div_eq_inv_mul]
    rw [heq_inv]
    have hdet_ne : (P q).det ≠ 0 := by have hgt : (1 / 2 : ℝ) < (P q).det := hq.2; linarith
    exact contMDiffAt_real_div hadj_at (hP_det_at q hq.1.1) hdet_ne
  let e : Fin 3 → PseudoRiemannianMetric.TangentField IC₅ S.M :=
    fun s p => ∑ k : Fin 3, ((P p)⁻¹ k s) • E k p
  have he_sm : ∀ s : Fin 3, ContMDiffOn IC₅ IC₅.tangent ∞ (T% (e s)) U₀ := fun s q hq =>
    (contMDiffAt_tangent_sum Finset.univ (fun k _ => hP_inv_at q hq k s)
      (fun k _ => AtlasChart.field_smooth cM hcM_mem (u₀ k) hq.1.1)).contMDiffWithinAt
  refine ⟨U₀, e, hU₀_open, hp₀_U₀, fun _ hx => hx.1.2, he_sm, ?_⟩
  intro p hp r s
  dsimp [e]
  rw [map_sum]
  simp only [map_smul, smul_eq_mul]
  have hdet_ne : (P p).det ≠ 0 := by have hgt : (1 / 2 : ℝ) < (P p).det := hp.2; linarith
  have hmul : P p * (P p)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv (P p) (isUnit_iff_ne_zero.mpr hdet_ne)
  have hentry := congrFun (congrFun hmul r) s
  simpa [P, Matrix.mul_apply, Matrix.one_apply, mul_comm] using hentry

/-- Pure arithmetic lemma: if `g00 ≤ -499/500`, `499/500 ≤ g22 ≤ 501/500`,
`499/500 ≤ g44 ≤ 501/500`, and `|g02|, |g04|, |g24| ≤ 1/500`, then the scaled `3×3`
determinant factor is strictly negative. -/
private theorem endQuad_det_factor_neg (g00 g02 g04 g22 g24 g44 : ℝ)
    (hb00 : g00 ≤ -(499 / 500 : ℝ))
    (hb22_lo : (499 / 500 : ℝ) ≤ g22)
    (hb44_lo : (499 / 500 : ℝ) ≤ g44)
    (hb02 : |g02| ≤ 1 / 500) (hb04 : |g04| ≤ 1 / 500) (hb24 : |g24| ≤ 1 / 500) :
    g00 * (g22 * g44 - g24 ^ 2) - g44 * g02 ^ 2 - g22 * g04 ^ 2 + 2 * g02 * g04 * g24 < 0 := by
  have hsq24 : g24 ^ 2 ≤ (1 / 500 : ℝ) ^ 2 := by nlinarith [abs_le.mp hb24]
  have hsub_pos : (9 / 10 : ℝ) ≤ g22 * g44 - g24 ^ 2 := by nlinarith
  have h1 : g00 * (g22 * g44 - g24 ^ 2) ≤ -(499 / 500 : ℝ) * (9 / 10) := by nlinarith
  have h2 : 0 ≤ g44 * g02 ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
  have h3 : 0 ≤ g22 * g04 ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
  have hprod : 2 * g02 * g04 * g24 ≤ 2 * (1 / 500 : ℝ) ^ 3 := by
    have hp1 : |g02 * g04| ≤ (1 / 500 : ℝ) * (1 / 500) := by
      rw [abs_mul]; exact mul_le_mul hb02 hb04 (abs_nonneg _) (by norm_num)
    have hp2 : |g02 * g04 * g24| ≤ ((1 / 500 : ℝ) * (1 / 500)) * (1 / 500) := by
      rw [abs_mul]; exact mul_le_mul hp1 hb24 (abs_nonneg _) (by norm_num)
    linarith [(abs_le.mp hp2).2]
  linarith

/-- There exists an asymptotic threshold `R_end₀ > S.R_end` such that `(gramOnB S b).det < 0`
at every point `b ∈ endQuadBRegR S R_end₀`. -/
theorem exists_endQuad_gramOnB_det_neg (S : SmoothVacuumBlackHoleExterior) :
    ∃ R_end₀ : ℝ, S.R_end < R_end₀ ∧
      ∀ b ∈ endQuadBRegR S R_end₀, (gramOnB S b).det < 0 := by
  obtain ⟨R_good, hR_gt, happrox, _⟩ := exists_asymptotic_good_radius S
  have hRg_pos : 0 < R_good := by linarith [S.R_end_pos]
  refine ⟨R_good, by linarith [S.R_end_pos], ?_⟩
  rintro b ⟨r₁, r₂, hr₁, hr₂, rfl⟩
  have hr₁_pos : 0 < r₁ := lt_trans hRg_pos hr₁
  have hr₂_pos : 0 < r₂ := lt_trans hRg_pos hr₂
  let x : Coord5 := ![0, r₁, 0, r₂, 0]
  have hrad_sq : spatialRadius x = Real.sqrt (r₁ ^ 2 + r₂ ^ 2) := by
    unfold spatialRadius; dsimp [x]; ring_nf
  have hrad_gt_good : R_good < spatialRadius x := by
    rw [hrad_sq, Real.lt_sqrt hRg_pos.le]
    nlinarith
  have hrad_gt_end : S.R_end < Real.sqrt (r₁ ^ 2 + r₂ ^ 2) := by
    have : S.R_end < R_good := by linarith [S.R_end_pos]
    rw [← hrad_sq]; exact lt_trans this hrad_gt_good
  have hx_dom : x ∈ endDomain S.R_end := by
    change S.R_end < spatialRadius x; rw [hrad_sq]; exact hrad_gt_end
  have hp_reg : S.endChart x ∈ regularExterior S :=
    (endChart_quadrant_regular_and_free S hr₁_pos hr₂_pos hrad_gt_end).2.1
  rw [gramOnB_eq S hp_reg]
  have hhalf_le : R_good / 2 ≤ spatialRadius x := by linarith
  have hcomp : ∀ i j : Fin 5, |endMetricComp S x i j - minkowski5 i j| ≤ 1 / 500 :=
    happrox x hhalf_le
  have hT : S.T (S.endChart x) = mfderiv IC₅ IC₅ S.endChart x (Pi.single 0 1) :=
    endChart_T_eq S hx_dom
  have hΦ₁ : S.Φ₁ (S.endChart x) = r₁ • mfderiv IC₅ IC₅ S.endChart x (Pi.single 2 1) :=
    endChart_Φ₁_eq S hrad_gt_end
  have hΦ₂ : S.Φ₂ (S.endChart x) = r₂ • mfderiv IC₅ IC₅ S.endChart x (Pi.single 4 1) :=
    endChart_Φ₂_eq S hrad_gt_end
  let G := S.killingGram (S.endChart x)
  let g00 := endMetricComp S x 0 0
  let g02 := endMetricComp S x 0 2
  let g04 := endMetricComp S x 0 4
  let g22 := endMetricComp S x 2 2
  let g24 := endMetricComp S x 2 4
  let g44 := endMetricComp S x 4 4
  have hbilin_smul : ∀ (a b : ℝ) (u v : TangentSpace IC₅ (S.endChart x)),
      S.g.form (S.endChart x) (a • u) (b • v) = a * (b * S.g.form (S.endChart x) u v) := by
    intro a b u v
    rw [map_smul, map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, smul_eq_mul]; ring
  have hG00 : G 0 0 = g00 := by
    change S.g.form (S.endChart x) (S.T (S.endChart x)) (S.T (S.endChart x)) = g00
    rw [hT]; rfl
  have hG01 : G 0 1 = r₁ * g02 := by
    change S.g.form (S.endChart x) (S.T (S.endChart x)) (S.Φ₁ (S.endChart x)) = r₁ * g02
    rw [hT, hΦ₁, map_smul, smul_eq_mul]; rfl
  have hG10 : G 1 0 = r₁ * g02 := by
    change S.g.form (S.endChart x) (S.Φ₁ (S.endChart x)) (S.T (S.endChart x)) = r₁ * g02
    rw [S.g.symmetric]; exact hG01
  have hG02 : G 0 2 = r₂ * g04 := by
    change S.g.form (S.endChart x) (S.T (S.endChart x)) (S.Φ₂ (S.endChart x)) = r₂ * g04
    rw [hT, hΦ₂, map_smul, smul_eq_mul]; rfl
  have hG20 : G 2 0 = r₂ * g04 := by
    change S.g.form (S.endChart x) (S.Φ₂ (S.endChart x)) (S.T (S.endChart x)) = r₂ * g04
    rw [S.g.symmetric]; exact hG02
  have hG11 : G 1 1 = r₁ ^ 2 * g22 := by
    change S.g.form (S.endChart x) (S.Φ₁ (S.endChart x)) (S.Φ₁ (S.endChart x)) = r₁ ^ 2 * g22
    rw [hΦ₁, hbilin_smul]; change r₁ * (r₁ * g22) = r₁ ^ 2 * g22; ring
  have hG22 : G 2 2 = r₂ ^ 2 * g44 := by
    change S.g.form (S.endChart x) (S.Φ₂ (S.endChart x)) (S.Φ₂ (S.endChart x)) = r₂ ^ 2 * g44
    rw [hΦ₂, hbilin_smul]; change r₂ * (r₂ * g44) = r₂ ^ 2 * g44; ring
  have hG12 : G 1 2 = r₁ * r₂ * g24 := by
    change S.g.form (S.endChart x) (S.Φ₁ (S.endChart x)) (S.Φ₂ (S.endChart x)) = r₁ * r₂ * g24
    rw [hΦ₁, hΦ₂, hbilin_smul]; change r₁ * (r₂ * g24) = r₁ * r₂ * g24; ring
  have hG21 : G 2 1 = r₁ * r₂ * g24 := by
    change S.g.form (S.endChart x) (S.Φ₂ (S.endChart x)) (S.Φ₁ (S.endChart x)) = r₁ * r₂ * g24
    rw [S.g.symmetric]; exact hG12
  have hdet_fac : G.det = r₁ ^ 2 * r₂ ^ 2 *
      (g00 * (g22 * g44 - g24 ^ 2) - g44 * g02 ^ 2 - g22 * g04 ^ 2 + 2 * g02 * g04 * g24) := by
    rw [Matrix.det_fin_three, hG00, hG01, hG02, hG10, hG11, hG12, hG20, hG21, hG22]
    ring
  have hb00 : g00 ≤ -(499 / 500 : ℝ) := by
    have h := (abs_le.mp (hcomp 0 0)).2
    have hm : minkowski5 0 0 = -1 := rfl
    rw [hm] at h; linarith
  have hb22 : (499 / 500 : ℝ) ≤ g22 ∧ g22 ≤ 501 / 500 := by
    have h := abs_le.mp (hcomp 2 2)
    have hm : minkowski5 2 2 = 1 := rfl
    rw [hm] at h; exact ⟨by linarith, by linarith⟩
  have hb44 : (499 / 500 : ℝ) ≤ g44 ∧ g44 ≤ 501 / 500 := by
    have h := abs_le.mp (hcomp 4 4)
    have hm : minkowski5 4 4 = 1 := rfl
    rw [hm] at h; exact ⟨by linarith, by linarith⟩
  have hb02 : |g02| ≤ 1 / 500 := by
    have h := hcomp 0 2; have hm : minkowski5 0 2 = 0 := rfl; simpa [hm] using h
  have hb04 : |g04| ≤ 1 / 500 := by
    have h := hcomp 0 4; have hm : minkowski5 0 4 = 0 := rfl; simpa [hm] using h
  have hb24 : |g24| ≤ 1 / 500 := by
    have h := hcomp 2 4; have hm : minkowski5 2 4 = 0 := rfl; simpa [hm] using h
  have hcore := endQuad_det_factor_neg g00 g02 g04 g22 g24 g44
    hb00 hb22.1 hb44.1 hb02 hb04 hb24
  have hr_pos : 0 < r₁ ^ 2 * r₂ ^ 2 := by positivity
  change G.det < 0
  rw [hdet_fac]
  exact mul_neg_of_pos_of_neg hr_pos hcore

end AxialAndAsymptotic

/-! ## Section 2: 5D Circularity Contraction & Linear ODE for `det G` on `V_p^⊥` -/

section CircularityLinearODE

private def permGood8 : Finset (Equiv.Perm (Fin 5)) :=
  { 1,
    Equiv.swap 3 4,
    Equiv.swap 0 3,
    Equiv.swap 0 3 * Equiv.swap 3 4,
    Equiv.swap 1 3,
    Equiv.swap 1 3 * Equiv.swap 3 4,
    Equiv.swap 2 3,
    Equiv.swap 2 3 * Equiv.swap 3 4 }

private theorem perm_fin5_mem_good8_of_slots (σ : Equiv.Perm (Fin 5))
    (h0 : σ 0 = 0 ∨ σ 0 = 3) (h1 : σ 1 = 1 ∨ σ 1 = 3) (h2 : σ 2 = 2 ∨ σ 2 = 3) :
    σ ∈ permGood8 := by
  have hrest : ∀ {a b : Fin 5}, a ≠ b →
      (∀ k : Fin 5, k = σ 0 ∨ k = σ 1 ∨ k = σ 2 ∨ k = a ∨ k = b) →
      a ≠ σ 0 → a ≠ σ 1 → a ≠ σ 2 → b ≠ σ 0 → b ≠ σ 1 → b ≠ σ 2 →
      (σ 3 = a ∧ σ 4 = b) ∨ (σ 3 = b ∧ σ 4 = a) := by
    intro a b hab hcov ha0 ha1 ha2 hb0 hb1 hb2
    have h3 : σ 3 = a ∨ σ 3 = b := by
      rcases hcov (σ 3) with h | h | h | h | h
      · exact absurd (σ.injective h) (by decide)
      · exact absurd (σ.injective h) (by decide)
      · exact absurd (σ.injective h) (by decide)
      · exact Or.inl h
      · exact Or.inr h
    have h4 : σ 4 = a ∨ σ 4 = b := by
      rcases hcov (σ 4) with h | h | h | h | h
      · exact absurd (σ.injective h) (by decide)
      · exact absurd (σ.injective h) (by decide)
      · exact absurd (σ.injective h) (by decide)
      · exact Or.inl h
      · exact Or.inr h
    rcases h3 with h3a | h3b <;> rcases h4 with h4a | h4b
    · exact absurd (σ.injective (h3a.trans h4a.symm)) (by decide)
    · exact Or.inl ⟨h3a, h4b⟩
    · exact Or.inr ⟨h3b, h4a⟩
    · exact absurd (σ.injective (h3b.trans h4b.symm)) (by decide)
  have heq_perm : ∀ τ : Equiv.Perm (Fin 5),
      σ 0 = τ 0 → σ 1 = τ 1 → σ 2 = τ 2 → σ 3 = τ 3 → σ 4 = τ 4 → σ = τ := by
    intro τ e0 e1 e2 e3 e4; ext x; fin_cases x <;> simp [e0, e1, e2, e3, e4]
  rcases h0 with h00 | h03 <;> rcases h1 with h11 | h13 <;> rcases h2 with h22 | h23
  · rcases hrest (a := 3) (b := 4) (by decide)
      (fun k => by rw [h00, h11, h22]; fin_cases k <;> decide)
      (by rw [h00]; decide) (by rw [h11]; decide) (by rw [h22]; decide)
      (by rw [h00]; decide) (by rw [h11]; decide) (by rw [h22]; decide) with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · rw [heq_perm 1 h00 h11 h22 h3 h4]; decide
    · rw [heq_perm (Equiv.swap 3 4) h00 h11 h22 h3 h4]; decide
  · rcases hrest (a := 2) (b := 4) (by decide)
      (fun k => by rw [h00, h11, h23]; fin_cases k <;> decide)
      (by rw [h00]; decide) (by rw [h11]; decide) (by rw [h23]; decide)
      (by rw [h00]; decide) (by rw [h11]; decide) (by rw [h23]; decide) with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · rw [heq_perm (Equiv.swap 2 3) h00 h11 h23 h3 h4]; decide
    · rw [heq_perm (Equiv.swap 2 3 * Equiv.swap 3 4) h00 h11 h23 h3 h4]; decide
  · rcases hrest (a := 1) (b := 4) (by decide)
      (fun k => by rw [h00, h13, h22]; fin_cases k <;> decide)
      (by rw [h00]; decide) (by rw [h13]; decide) (by rw [h22]; decide)
      (by rw [h00]; decide) (by rw [h13]; decide) (by rw [h22]; decide) with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · rw [heq_perm (Equiv.swap 1 3) h00 h13 h22 h3 h4]; decide
    · rw [heq_perm (Equiv.swap 1 3 * Equiv.swap 3 4) h00 h13 h22 h3 h4]; decide
  · exact absurd (σ.injective (h13.trans h23.symm)) (by decide)
  · rcases hrest (a := 0) (b := 4) (by decide)
      (fun k => by rw [h03, h11, h22]; fin_cases k <;> decide)
      (by rw [h03]; decide) (by rw [h11]; decide) (by rw [h22]; decide)
      (by rw [h03]; decide) (by rw [h11]; decide) (by rw [h22]; decide) with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · rw [heq_perm (Equiv.swap 0 3) h03 h11 h22 h3 h4]; decide
    · rw [heq_perm (Equiv.swap 0 3 * Equiv.swap 3 4) h03 h11 h22 h3 h4]; decide
  · exact absurd (σ.injective (h03.trans h23.symm)) (by decide)
  · exact absurd (σ.injective (h03.trans h13.symm)) (by decide)
  · exact absurd (σ.injective (h03.trans h13.symm)) (by decide)

/-- Pure algebraic contraction of `OrbitSpace.wedge5 (κ 0) (κ 1) (κ 2) F` on
`![e 0, e 1, e 2, K_l, w]` when `κ r (e s) = δ_{rs}`, `κ r K_l = G r l`, `κ r w = 0`, and `F`
is skew-symmetric. -/
theorem wedge5_dual_orth_contraction {V : Type*}
    (κ : Fin 3 → V → ℝ) (F : V → V → ℝ)
    (hskew : ∀ u v : V, F v u = - F u v)
    (e : Fin 3 → V) (K_l w : V) (G_col : Fin 3 → ℝ)
    (hdual : ∀ r s : Fin 3, κ r (e s) = if r = s then 1 else 0)
    (hK : ∀ r : Fin 3, κ r K_l = G_col r)
    (hw : ∀ r : Fin 3, κ r w = 0) :
    OrbitSpace.wedge5 (κ 0) (κ 1) (κ 2) F ![e 0, e 1, e 2, K_l, w] =
      2 * (F K_l w - ∑ j : Fin 3, G_col j * F (e j) w) := by
  let vec : Fin 5 → V := ![e 0, e 1, e 2, K_l, w]
  have hk0_zero : ∀ m : Fin 5, m ≠ 0 → m ≠ 3 → κ 0 (vec m) = 0 := by
    intro m hm0 hm3
    fin_cases m
    · exact absurd rfl hm0
    · simpa [vec] using hdual 0 1
    · simpa [vec] using hdual 0 2
    · exact absurd rfl hm3
    · simpa [vec] using hw 0
  have hk1_zero : ∀ m : Fin 5, m ≠ 1 → m ≠ 3 → κ 1 (vec m) = 0 := by
    intro m hm1 hm3
    fin_cases m
    · simpa [vec] using hdual 1 0
    · exact absurd rfl hm1
    · simpa [vec] using hdual 1 2
    · exact absurd rfl hm3
    · simpa [vec] using hw 1
  have hk2_zero : ∀ m : Fin 5, m ≠ 2 → m ≠ 3 → κ 2 (vec m) = 0 := by
    intro m hm2 hm3
    fin_cases m
    · simpa [vec] using hdual 2 0
    · simpa [vec] using hdual 2 1
    · exact absurd rfl hm2
    · exact absurd rfl hm3
    · simpa [vec] using hw 2
  unfold OrbitSpace.wedge5
  change (∑ σ : Equiv.Perm (Fin 5),
      (Equiv.Perm.sign σ : ℝ) * κ 0 (vec (σ 0)) * κ 1 (vec (σ 1)) * κ 2 (vec (σ 2)) *
        F (vec (σ 3)) (vec (σ 4))) = _
  rw [← Finset.sum_subset (Finset.subset_univ permGood8)]
  · unfold permGood8
    let σ0 : Equiv.Perm (Fin 5) := 1
    let σ1 : Equiv.Perm (Fin 5) := Equiv.swap 3 4
    let σ2 : Equiv.Perm (Fin 5) := Equiv.swap 0 3
    let σ3 : Equiv.Perm (Fin 5) := Equiv.swap 0 3 * Equiv.swap 3 4
    let σ4 : Equiv.Perm (Fin 5) := Equiv.swap 1 3
    let σ5 : Equiv.Perm (Fin 5) := Equiv.swap 1 3 * Equiv.swap 3 4
    let σ6 : Equiv.Perm (Fin 5) := Equiv.swap 2 3
    let σ7 : Equiv.Perm (Fin 5) := Equiv.swap 2 3 * Equiv.swap 3 4
    change (∑ σ ∈ ({σ0, σ1, σ2, σ3, σ4, σ5, σ6, σ7} : Finset (Equiv.Perm (Fin 5))),
        (Equiv.Perm.sign σ : ℝ) * κ 0 (vec (σ 0)) * κ 1 (vec (σ 1)) * κ 2 (vec (σ 2)) *
          F (vec (σ 3)) (vec (σ 4))) = _
    simp only [
      Finset.sum_insert (by decide : σ0 ∉ ({σ1, σ2, σ3, σ4, σ5, σ6, σ7} : Finset _)),
      Finset.sum_insert (by decide : σ1 ∉ ({σ2, σ3, σ4, σ5, σ6, σ7} : Finset _)),
      Finset.sum_insert (by decide : σ2 ∉ ({σ3, σ4, σ5, σ6, σ7} : Finset _)),
      Finset.sum_insert (by decide : σ3 ∉ ({σ4, σ5, σ6, σ7} : Finset _)),
      Finset.sum_insert (by decide : σ4 ∉ ({σ5, σ6, σ7} : Finset _)),
      Finset.sum_insert (by decide : σ5 ∉ ({σ6, σ7} : Finset _)),
      Finset.sum_insert (by decide : σ6 ∉ ({σ7} : Finset _)),
      Finset.sum_singleton]
    have hs0 : Equiv.Perm.sign σ0 = 1 := by decide
    have hs1 : Equiv.Perm.sign σ1 = -1 := by decide
    have hs2 : Equiv.Perm.sign σ2 = -1 := by decide
    have hs3 : Equiv.Perm.sign σ3 = 1 := by decide
    have hs4 : Equiv.Perm.sign σ4 = -1 := by decide
    have hs5 : Equiv.Perm.sign σ5 = 1 := by decide
    have hs6 : Equiv.Perm.sign σ6 = -1 := by decide
    have hs7 : Equiv.Perm.sign σ7 = 1 := by decide
    rw [hs0, hs1, hs2, hs3, hs4, hs5, hs6, hs7]
    have hev :
        (σ0 0 = 0 ∧ σ0 1 = 1 ∧ σ0 2 = 2 ∧ σ0 3 = 3 ∧ σ0 4 = 4) ∧
        (σ1 0 = 0 ∧ σ1 1 = 1 ∧ σ1 2 = 2 ∧ σ1 3 = 4 ∧ σ1 4 = 3) ∧
        (σ2 0 = 3 ∧ σ2 1 = 1 ∧ σ2 2 = 2 ∧ σ2 3 = 0 ∧ σ2 4 = 4) ∧
        (σ3 0 = 3 ∧ σ3 1 = 1 ∧ σ3 2 = 2 ∧ σ3 3 = 4 ∧ σ3 4 = 0) ∧
        (σ4 0 = 0 ∧ σ4 1 = 3 ∧ σ4 2 = 2 ∧ σ4 3 = 1 ∧ σ4 4 = 4) ∧
        (σ5 0 = 0 ∧ σ5 1 = 3 ∧ σ5 2 = 2 ∧ σ5 3 = 4 ∧ σ5 4 = 1) ∧
        (σ6 0 = 0 ∧ σ6 1 = 1 ∧ σ6 2 = 3 ∧ σ6 3 = 2 ∧ σ6 4 = 4) ∧
        (σ7 0 = 0 ∧ σ7 1 = 1 ∧ σ7 2 = 3 ∧ σ7 3 = 4 ∧ σ7 4 = 2) := by
      decide
    rcases hev with ⟨⟨h00, h01, h02, h03, h04⟩, ⟨h10, h11, h12, h13, h14⟩,
      ⟨h20, h21, h22, h23, h24⟩, ⟨h30, h31, h32, h33, h34⟩,
      ⟨h40, h41, h42, h43, h44⟩, ⟨h50, h51, h52, h53, h54⟩,
      ⟨h60, h61, h62, h63, h64⟩, ⟨h70, h71, h72, h73, h74⟩⟩
    rw [h00, h01, h02, h03, h04, h10, h11, h12, h13, h14,
        h20, h21, h22, h23, h24, h30, h31, h32, h33, h34,
        h40, h41, h42, h43, h44, h50, h51, h52, h53, h54,
        h60, h61, h62, h63, h64, h70, h71, h72, h73, h74]
    have hv0 : vec 0 = e 0 := rfl
    have hv1 : vec 1 = e 1 := rfl
    have hv2 : vec 2 = e 2 := rfl
    have hv3 : vec 3 = K_l := rfl
    have hv4 : vec 4 = w := rfl
    rw [hv0, hv1, hv2, hv3, hv4]
    simp only [hdual, ↓reduceIte, hK, Fin.sum_univ_three, Units.val_one, Units.val_neg,
      Int.cast_one, Int.cast_neg]
    rw [hskew K_l w, hskew (e 0) w, hskew (e 1) w, hskew (e 2) w]
    ring
  · intro σ _ hσ
    by_cases h0 : σ 0 = 0 ∨ σ 0 = 3
    · by_cases h1 : σ 1 = 1 ∨ σ 1 = 3
      · by_cases h2 : σ 2 = 2 ∨ σ 2 = 3
        · exact absurd (perm_fin5_mem_good8_of_slots σ h0 h1 h2) hσ
        · push Not at h2; rw [hk2_zero (σ 2) h2.1 h2.2]; ring
      · push Not at h1; rw [hk1_zero (σ 1) h1.1 h1.2]; ring
    · push Not at h0; rw [hk0_zero (σ 0) h0.1 h0.2]; ring

/-- Differential of the `3×3` determinant along a curve `t ↦ M t` on `ℝ`, combined with Jacobi's
algebraic identity when `M' = -(A * M + M * Aᵀ)`. -/
theorem hasDerivAt_det_fin3_of_symm_mul
    (M : ℝ → Matrix (Fin 3) (Fin 3) ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ) {t₀ : ℝ}
    (hderiv : ∀ i l : Fin 3, HasDerivAt (fun t => M t i l) (-(A * M t₀ + M t₀ * Aᵀ) i l) t₀) :
    HasDerivAt (fun t => (M t).det) ((-2 * (A 0 0 + A 1 1 + A 2 2)) * (M t₀).det) t₀ := by
  have hfn : (fun t => (M t).det) = fun t =>
      M t 0 0 * M t 1 1 * M t 2 2 - M t 0 0 * M t 1 2 * M t 2 1 -
      M t 0 1 * M t 1 0 * M t 2 2 + M t 0 1 * M t 1 2 * M t 2 0 +
      M t 0 2 * M t 1 0 * M t 2 1 - M t 0 2 * M t 1 1 * M t 2 0 := by
    funext t; exact Matrix.det_fin_three (M t)
  rw [hfn]
  have ht1 := ((hderiv 0 0).mul (hderiv 1 1)).mul (hderiv 2 2)
  have ht2 := ((hderiv 0 0).mul (hderiv 1 2)).mul (hderiv 2 1)
  have ht3 := ((hderiv 0 1).mul (hderiv 1 0)).mul (hderiv 2 2)
  have ht4 := ((hderiv 0 1).mul (hderiv 1 2)).mul (hderiv 2 0)
  have ht5 := ((hderiv 0 2).mul (hderiv 1 0)).mul (hderiv 2 1)
  have ht6 := ((hderiv 0 2).mul (hderiv 1 1)).mul (hderiv 2 0)
  have hd := ((((ht1.sub ht2).sub ht3).add ht4).add ht5).sub ht6
  refine hd.congr_deriv ?_
  dsimp only [Pi.mul_apply]
  rw [Matrix.det_fin_three (M t₀)]
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three]
  ring

/-- Pointwise directional derivative of `S.killingGram · i l` along `w ∈ V_p^⊥` at
`p ∈ regularExterior S`:
given `e : Fin 3 → TangentSpace IC₅ p` dual to `(K_0 p, K_1 p, K_2 p)`,
`mvfderiv IC₅ (fun q => S.killingGram q i l) p w = -(A * G + G * Aᵀ) i l` where
`A a b = S.g.form p (D_M (killingFieldM S a) p (e b)) w`. -/
theorem mvfderiv_killingGram_orth (S : SmoothVacuumBlackHoleExterior)
    (D_M : CovariantDerivative IC₅ Coord5 (TangentSpace IC₅ : S.M → Type _))
    (hcM : S.g.toPseudoRiemannianMetric.Compatible D_M) (htM : D_M.torsion = 0)
    {p : S.M} (hp : p ∈ regularExterior S)
    (e : Fin 3 → TangentSpace IC₅ p)
    (hdual : ∀ r s : Fin 3, S.g.form p (killingFieldM S r p) (e s) = if r = s then 1 else 0)
    {w : TangentSpace IC₅ p}
    (hw : ∀ r : Fin 3, S.g.form p (killingFieldM S r p) w = 0)
    (i l : Fin 3) :
    let A : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.of fun a b => S.g.form p (D_M (killingFieldM S a) p (e b)) w
    let G : Matrix (Fin 3) (Fin 3) ℝ := S.killingGram p
    mvfderiv IC₅ (fun q => S.killingGram q i l) p w = -(A * G + G * Aᵀ) i l := by
  intro A G
  have hK_md : ∀ r : Fin 3, MDifferentiableAt IC₅ IC₅.tangent (T% (killingFieldM S r)) p :=
    fun r => (killingFieldM_smooth S r p).mdifferentiableAt (by simp)
  have hkill_skew : ∀ (r : Fin 3) (u v : TangentSpace IC₅ p),
      S.g.form p (D_M (killingFieldM S r) p v) u =
        - S.g.form p (D_M (killingFieldM S r) p u) v := by
    intro r u v
    have hdef := (S.g.toPseudoRiemannianMetric.isIntrinsicKillingOn_iff_deformation
      D_M hcM htM (killingFieldM S r) Set.univ
      (fun q _ => (killingFieldM_smooth S r q).mdifferentiableAt (by simp))).mp
      (killingFieldM_killing S r) p (Set.mem_univ p)
    have happ : S.g.toPseudoRiemannianMetric.deformation D_M (killingFieldM S r) p u v = 0 := by
      rw [hdef]; rfl
    change S.g.form p (D_M (killingFieldM S r) p u) v +
        S.g.form p (D_M (killingFieldM S r) p v) u = 0 at happ
    linarith
  have hF_eval : ∀ a b : Fin 3,
      S.g.form p (D_M (killingFieldM S a) p (killingFieldM S b p)) w =
        ∑ j : Fin 3, G j b * A a j := by
    intro a b
    have h0 := exterior_circularity_fiveForm_zero S D_M hcM htM a hp.1
      ![e 0, e 1, e 2, killingFieldM S b p, w]
    have hK_eq : (fun u => S.g.form p (S.T p) u) =
        (fun u => S.g.form p (killingFieldM S 0 p) u) ∧
        (fun u => S.g.form p (S.Φ₁ p) u) =
        (fun u => S.g.form p (killingFieldM S 1 p) u) ∧
        (fun u => S.g.form p (S.Φ₂ p) u) =
        (fun u => S.g.form p (killingFieldM S 2 p) u) := ⟨rfl, rfl, rfl⟩
    rw [hK_eq.1, hK_eq.2.1, hK_eq.2.2] at h0
    have hw5 := wedge5_dual_orth_contraction
      (fun r u => S.g.form p (killingFieldM S r p) u)
      (fun u v => S.g.form p (D_M (killingFieldM S a) p u) v)
      (hkill_skew a) e (killingFieldM S b p) w (fun r => G r b)
      hdual
      (fun r => by fin_cases r <;> fin_cases b <;> rfl)
      hw
    rw [hw5] at h0
    have hsub : S.g.form p (D_M (killingFieldM S a) p (killingFieldM S b p)) w -
        ∑ j : Fin 3, G j b * A a j = 0 := by
      dsimp [A]; linarith
    linarith
  have hpair_eq : (fun q => S.killingGram q i l) =
      S.g.toPseudoRiemannianMetric.pairField (killingFieldM S i) (killingFieldM S l) := by
    funext q; fin_cases i <;> fin_cases l <;> rfl
  rw [hpair_eq]
  have hcomp_rate := hcM p (killingFieldM S i) (killingFieldM S l) (hK_md i) (hK_md l) w
  have hmv_eq : mvfderiv IC₅
      (S.g.toPseudoRiemannianMetric.pairField (killingFieldM S i) (killingFieldM S l)) p w =
      S.g.form p (D_M (killingFieldM S i) p w) (killingFieldM S l p) +
        S.g.form p (D_M (killingFieldM S l) p w) (killingFieldM S i p) := hcomp_rate
  rw [hmv_eq, hkill_skew i (killingFieldM S l p) w, hkill_skew l (killingFieldM S i p) w,
      hF_eval i l, hF_eval l i]
  have hG_sym : ∀ a b : Fin 3, G b a = G a b := fun a b => by
    fin_cases a <;> fin_cases b <;> exact S.g.symmetric p _ _
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Fin.sum_univ_three, hG_sym 0 i, hG_sym 1 i, hG_sym 2 i]
  ring

end CircularityLinearODE

/-! ## Section 3: `sliceTime` Gradient, Null Field `ellVec`, Quotient Fields `Y, Y'` & `Z_B`-Invariance -/

section QuotientNullFlow

/-- Continuous linear musical equivalence `T_p M ≃L[ℝ] (T_p M →L[ℝ] ℝ)` of `S.g` at `p`. -/
def gMusicalEquiv (S : SmoothVacuumBlackHoleExterior) (p : S.M) :
    TangentSpace IC₅ p ≃L[ℝ] (TangentSpace IC₅ p →L[ℝ] ℝ) :=
  ((S.g.toPseudoRiemannianMetric.musical p).trans
    (LinearMap.toContinuousLinearMap : Module.Dual ℝ (TangentSpace IC₅ p) ≃ₗ[ℝ]
      (TangentSpace IC₅ p →L[ℝ] ℝ))).toContinuousLinearEquiv

theorem gMusicalEquiv_apply (S : SmoothVacuumBlackHoleExterior) (p : S.M)
    (u v : TangentSpace IC₅ p) :
    gMusicalEquiv S p u v = S.g.form p u v := rfl

theorem form_gMusicalEquiv_symm (S : SmoothVacuumBlackHoleExterior) (p : S.M)
    (α : TangentSpace IC₅ p →L[ℝ] ℝ) (v : TangentSpace IC₅ p) :
    S.g.form p ((gMusicalEquiv S p).symm α) v = α v := by
  change gMusicalEquiv S p ((gMusicalEquiv S p).symm α) v = α v
  rw [ContinuousLinearEquiv.apply_symm_apply]

/-- Smoothness of `(gMusicalEquiv S p).symm (α p)` whenever `p ↦ α p` is a smooth 1-form on an
open subset `U ⊆ S.M`: proved in any chart `cM` by inverting the `5×5` coordinate metric matrix. -/
theorem contMDiffOn_gMusicalEquiv_symm (S : SmoothVacuumBlackHoleExterior) {U : Set S.M}
    (_hU : IsOpen U) (α : (p : S.M) → TangentSpace IC₅ p →L[ℝ] ℝ)
    (hα : ∀ p₀ ∈ U, ∀ V : PseudoRiemannianMetric.TangentField IC₅ S.M,
      ContMDiffAt IC₅ IC₅.tangent ∞ (T% V) p₀ →
      ContMDiffAt IC₅ 𝓘(ℝ, ℝ) ∞ (fun p => α p (V p)) p₀) :
    ContMDiffOn IC₅ IC₅.tangent ∞
      (fun p => TotalSpace.mk' Coord5 p ((gMusicalEquiv S p).symm (α p))) U := by
  intro p₀ hp₀
  refine ContMDiffAt.contMDiffWithinAt ?_
  let cM := chartAt Coord5 p₀
  have hcM_mem : cM ∈ IsManifold.maximalAtlas IC₅ ∞ S.M := IsManifold.chart_mem_maximalAtlas p₀
  have hp₀_src : p₀ ∈ cM.source := mem_chart_source Coord5 p₀
  let E : Fin 5 → PseudoRiemannianMetric.TangentField IC₅ S.M :=
    fun i p => AtlasChart.field cM (Pi.single i (1 : ℝ)) p
  have hE_basis : ∀ {p : S.M} (hp : p ∈ cM.source) (v : TangentSpace IC₅ p),
      v = ∑ k : Fin 5, (fromTS (cM p) (mfderiv IC₅ IC₅ cM p v) k) • E k p := by
    intro p hp v
    apply (AtlasChart.deriv_invertible cM hcM_mem hp).injective
    rw [map_sum]
    have h1 : ∀ k : Fin 5,
        mfderiv IC₅ IC₅ cM p ((fromTS (cM p) (mfderiv IC₅ IC₅ cM p v) k) • E k p) =
          (fromTS (cM p) (mfderiv IC₅ IC₅ cM p v) k) • toTS (cM p) (Pi.single k (1 : ℝ)) := by
      intro k
      rw [map_smul]
      congr 1
      exact AtlasChart.push_field cM hcM_mem (Pi.single k (1 : ℝ)) hp
    simp_rw [h1]
    apply (NormedSpace.fromTangentSpace (𝕜 := ℝ) (cM p)).injective
    change fromTS (cM p) (mfderiv IC₅ IC₅ cM p v) =
      fromTS (cM p) (∑ k : Fin 5, (fromTS (cM p) (mfderiv IC₅ IC₅ cM p v) k) • toTS (cM p) (Pi.single k 1))
    rw [map_sum]
    have hft : ∀ k : Fin 5,
        fromTS (cM p) ((fromTS (cM p) (mfderiv IC₅ IC₅ cM p v) k) • toTS (cM p) (Pi.single k 1)) =
          (fromTS (cM p) (mfderiv IC₅ IC₅ cM p v) k) • Pi.single k (1 : ℝ) := fun k => by
      rw [map_smul, fromTS_toTS]
    simp_rw [hft]
    ext m
    rw [Finset.sum_apply]
    simp only [Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite,
      mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  let G5 : S.M → Matrix (Fin 5) (Fin 5) ℝ :=
    fun p => Matrix.of fun i j => S.g.form p (E i p) (E j p)
  have hG5_at : ∀ i j : Fin 5, ContMDiffAt IC₅ 𝓘(ℝ, ℝ) ∞ (fun p => G5 p i j) p₀ := by
    intro i j
    have htot := (S.g.smooth_form p₀).clm_bundle_apply₂
      (AtlasChart.field_smooth cM hcM_mem (Pi.single i 1) hp₀_src)
      (AtlasChart.field_smooth cM hcM_mem (Pi.single j 1) hp₀_src)
    exact (Bundle.contMDiffAt_section p₀).mp htot
  have hG5_inj : ∀ c : Coord5, G5 p₀ *ᵥ c = 0 → c = 0 := by
    intro c hc
    let vc : TangentSpace IC₅ p₀ := ∑ j : Fin 5, c j • E j p₀
    have hvc_orth : ∀ w : TangentSpace IC₅ p₀, S.g.form p₀ vc w = 0 := by
      intro w
      rw [hE_basis hp₀_src w, map_sum]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [map_smul, smul_eq_mul]
      have hrow : S.g.form p₀ vc (E i p₀) = (G5 p₀ *ᵥ c) i := by
        dsimp [vc, G5, Matrix.mulVec, dotProduct]
        rw [map_sum, FunLike.coe_sum, Finset.sum_apply]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, S.g.symmetric]
        ring
      rw [hrow, hc]; simp
    have hvc0 : vc = 0 := S.g.eq_of_form_eq fun w => by rw [hvc_orth w, map_zero, _root_.zero_apply]
    have hpush0 : mvfderiv IC₅ cM p₀ vc = 0 := by rw [hvc0, map_zero]
    have hEk : mvfderiv IC₅ cM p₀ vc = ∑ j : Fin 5, c j • Pi.single j (1 : ℝ) := by
      dsimp [vc]
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul]
      congr 1
      exact mvfderiv_atlasField cM hcM_mem hp₀_src (Pi.single j (1 : ℝ))
    rw [hEk] at hpush0
    ext k
    have hk := congrFun hpush0 k
    rw [Finset.sum_apply] at hk
    simp only [Pi.zero_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite,
      mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at hk
    exact hk
  have hG5_det_ne : (G5 p₀).det ≠ 0 := by
    intro hdet0
    obtain ⟨c, hc_ne, hc0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
    exact hc_ne (hG5_inj c hc0)
  have hdet_at : ContMDiffAt IC₅ 𝓘(ℝ, ℝ) ∞ (fun p => (G5 p).det) p₀ := by
    have heq : (fun p => (G5 p).det) =
        fun p => ∑ τ : Equiv.Perm (Fin 5), (Equiv.Perm.sign τ : ℝ) * ∏ k : Fin 5, G5 p (τ k) k := by
      funext p; rw [Matrix.det_apply]
      refine Finset.sum_congr rfl fun τ _ => by rw [Units.smul_def, zsmul_eq_mul]
    rw [heq]
    exact contMDiffAt_real_sum Finset.univ fun τ _ =>
      contMDiffAt_real_mul contMDiffAt_const
        (contMDiffAt_real_prod Finset.univ fun k _ => hG5_at (τ k) k)
  have hG5_inv_at : ∀ i j : Fin 5, ContMDiffAt IC₅ 𝓘(ℝ, ℝ) ∞ (fun p => (G5 p)⁻¹ i j) p₀ := by
    intro i j
    have hadj_at : ContMDiffAt IC₅ 𝓘(ℝ, ℝ) ∞ (fun p => (G5 p).adjugate i j) p₀ := by
      have heq : (fun p => (G5 p).adjugate i j) =
          fun p => ∑ τ : Equiv.Perm (Fin 5), (Equiv.Perm.sign τ : ℝ) *
            ∏ k : Fin 5, (Matrix.updateRow (G5 p) j (Pi.single i (1 : ℝ))) (τ k) k := by
        funext p; rw [Matrix.adjugate_apply, Matrix.det_apply]
        refine Finset.sum_congr rfl fun τ _ => by rw [Units.smul_def, zsmul_eq_mul]
      rw [heq]
      refine contMDiffAt_real_sum Finset.univ fun τ _ =>
        contMDiffAt_real_mul contMDiffAt_const
          (contMDiffAt_real_prod Finset.univ fun k _ => ?_)
      by_cases hkj : τ k = j
      · simp only [hkj, Matrix.updateRow_self]; exact contMDiffAt_const
      · simp only [Matrix.updateRow_ne hkj]; exact hG5_at (τ k) k
    have heq_inv : (fun p => (G5 p)⁻¹ i j) = fun p => (G5 p).adjugate i j / (G5 p).det := by
      funext p
      rw [Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv', smul_eq_mul, div_eq_inv_mul]
    rw [heq_inv]
    exact contMDiffAt_real_div hadj_at hdet_at hG5_det_ne
  have hαE_at : ∀ j : Fin 5, ContMDiffAt IC₅ 𝓘(ℝ, ℝ) ∞ (fun p => α p (E j p)) p₀ :=
    fun j => hα p₀ hp₀ (E j) (AtlasChart.field_smooth cM hcM_mem (Pi.single j 1) hp₀_src)
  let W_loc : PseudoRiemannianMetric.TangentField IC₅ S.M :=
    fun p => ∑ i : Fin 5, (∑ j : Fin 5, (G5 p)⁻¹ i j * α p (E j p)) • E i p
  have hW_at : ContMDiffAt IC₅ IC₅.tangent ∞ (T% W_loc) p₀ :=
    contMDiffAt_tangent_sum Finset.univ
      (fun i _ => contMDiffAt_real_sum Finset.univ fun j _ =>
        contMDiffAt_real_mul (hG5_inv_at i j) (hαE_at j))
      (fun i _ => AtlasChart.field_smooth cM hcM_mem (Pi.single i 1) hp₀_src)
  have hnhds : {p : S.M | p ∈ cM.source ∧ (G5 p).det ≠ 0} ∈ 𝓝 p₀ :=
    Filter.inter_mem (cM.open_source.mem_nhds hp₀_src)
      (hdet_at.continuousAt.eventually_ne hG5_det_ne)
  refine hW_at.congr_of_eventuallyEq ?_
  filter_upwards [hnhds] with p ⟨hp_src, hp_det⟩
  congr 1
  apply S.g.eq_of_form_eq
  intro v
  rw [form_gMusicalEquiv_symm, hE_basis hp_src v, map_sum, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  congr 1
  dsimp [W_loc]
  rw [map_sum, FunLike.coe_sum, Finset.sum_apply]
  simp only [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  have hGsym : ∀ i : Fin 5, S.g.form p (E i p) (E k p) = G5 p k i := fun i => S.g.symmetric p _ _
  simp_rw [hGsym]
  have hmul : G5 p * (G5 p)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv (G5 p) (isUnit_iff_ne_zero.mpr hp_det)
  symm
  calc ∑ i : Fin 5, (∑ j : Fin 5, (G5 p)⁻¹ i j * α p (E j p)) * G5 p k i
      = ∑ j : Fin 5, (∑ i : Fin 5, G5 p k i * (G5 p)⁻¹ i j) * α p (E j p) := by
          have hstep1 : ∑ i : Fin 5, (∑ j : Fin 5, (G5 p)⁻¹ i j * α p (E j p)) * G5 p k i =
              ∑ i : Fin 5, ∑ j : Fin 5, ((G5 p)⁻¹ i j * α p (E j p)) * G5 p k i :=
            Finset.sum_congr rfl fun i _ => Finset.sum_mul _ _ _
          rw [hstep1, Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => by ring
    _ = ∑ j : Fin 5, ((G5 p * (G5 p)⁻¹) k j) * α p (E j p) := rfl
    _ = α p (E k p) := by rw [hmul]; simp [Matrix.one_apply]


/-- Every nonzero tangent vector `u ∈ ker(d(sliceTime S)_p)` at `p ∈ S.exterior` is strictly
spacelike (`0 < S.g.form p u u`). -/
theorem ker_sliceTime_spacelike (S : SmoothVacuumBlackHoleExterior) {p : S.M}
    (hp : p ∈ S.exterior) {u : TangentSpace IC₅ p} (hu : u ≠ 0)
    (hker : mvfderiv IC₅ (sliceTime S) p u = 0) :
    0 < S.g.form p u u := by
  have hmf_st0 : mfderiv IC₅ 𝓘(ℝ, ℝ) (sliceTime S) p u = 0 :=
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) (sliceTime S p)).injective
      (hker.trans (map_zero _).symm)
  let s : ℝ := sliceTime S p
  let q : S.SliceInt := sliceProj S p
  let qM : S.M := S.sliceMarking.map q
  have hflow : S.stationFlow s qM = p := sliceFlow_sliceFlowInv S hp
  let Ψ : S.M → ℝ × S.SliceInt := fun x => (sliceTime S x, sliceProj S x)
  have hst_at : ContMDiffAt IC₅ 𝓘(ℝ, ℝ) ∞ (sliceTime S) p :=
    (sliceTime_smoothOn S).contMDiffAt ((isOpen_exterior S).mem_nhds hp)
  have hsp_at : ContMDiffAt IC₅ 𝓘(ℝ, Coord4) ∞ (sliceProj S) p :=
    (sliceProj_smoothOn S).contMDiffAt ((isOpen_exterior S).mem_nhds hp)
  have hΨ_md : MDifferentiableAt IC₅ (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord4)) Ψ p :=
    (hst_at.prodMk hsp_at).mdifferentiableAt (by simp)
  have hΦ_md : MDifferentiableAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord4)) IC₅ (sliceFlow S) (Ψ p) :=
    (sliceFlow_smooth S).mdifferentiable (by simp) (Ψ p)
  have hev : (sliceFlow S ∘ Ψ) =ᶠ[𝓝 p] id := by
    filter_upwards [(isOpen_exterior S).mem_nhds hp] with x hx
    exact sliceFlow_sliceFlowInv S hx
  let v : TangentSpace 𝓘(ℝ, Coord4) q := mfderiv IC₅ 𝓘(ℝ, Coord4) (sliceProj S) p u
  have hdΨ : mfderiv IC₅ (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord4)) Ψ p u =
      ((0 : TangentSpace 𝓘(ℝ, ℝ) s), v) := by
    have hp_mk := mfderiv_prodMk (I := IC₅) (I' := 𝓘(ℝ, ℝ)) (I'' := 𝓘(ℝ, Coord4))
      (x := p) (f := sliceTime S) (g := sliceProj S)
      (hst_at.mdifferentiableAt (by simp)) (hsp_at.mdifferentiableAt (by simp))
    change mfderiv IC₅ (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord4)) (fun x => (sliceTime S x, sliceProj S x)) p u = _
    rw [hp_mk]
    change (mfderiv IC₅ 𝓘(ℝ, ℝ) (sliceTime S) p u, mfderiv IC₅ 𝓘(ℝ, Coord4) (sliceProj S) p u) = (0, v)
    rw [hmf_st0]
  let ins : S.SliceInt → ℝ × S.SliceInt := fun r => (s, r)
  have hins_md : MDifferentiableAt 𝓘(ℝ, Coord4) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord4)) ins q :=
    ((contMDiffAt_const (n := ∞)).prodMk (contMDiffAt_id (n := ∞))).mdifferentiableAt (by simp)
  have hd_ins : mfderiv 𝓘(ℝ, Coord4) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord4)) ins q v =
      ((0 : TangentSpace 𝓘(ℝ, ℝ) s), v) := by
    have hp_mk := mfderiv_prodMk (I := 𝓘(ℝ, Coord4)) (I' := 𝓘(ℝ, ℝ)) (I'' := 𝓘(ℝ, Coord4))
      (x := q) (f := fun _ : S.SliceInt => s) (g := fun r : S.SliceInt => r)
      ((contMDiffAt_const (n := ∞)).mdifferentiableAt (by simp))
      ((contMDiffAt_id (n := ∞)).mdifferentiableAt (by simp))
    change mfderiv 𝓘(ℝ, Coord4) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord4)) (fun r => (s, r)) q v = _
    rw [hp_mk]
    change (mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, ℝ) (fun _ : S.SliceInt => s) q v,
      mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) (fun r : S.SliceInt => r) q v) = (0, v)
    have h1 : mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, ℝ) (fun _ : S.SliceInt => s) q v = 0 := by simp
    have h2 : mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) (fun r : S.SliceInt => r) q v = v := by
      change mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) id q v = v; rw [mfderiv_id]; rfl
    rw [h1, h2]
  have h1 : mfderiv IC₅ IC₅ (sliceFlow S ∘ Ψ) p u =
      mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord4)) IC₅ (sliceFlow S) (s, q)
        ((0 : TangentSpace 𝓘(ℝ, ℝ) s), v) := by
    have hc := mfderiv_comp_apply p hΦ_md hΨ_md u
    rw [hdΨ] at hc
    exact hc
  have h2 : mfderiv 𝓘(ℝ, Coord4) IC₅ (sliceFlow S ∘ ins) q v =
      mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord4)) IC₅ (sliceFlow S) (s, q)
        ((0 : TangentSpace 𝓘(ℝ, ℝ) s), v) := by
    have hc := mfderiv_comp_apply q ((sliceFlow_smooth S).mdifferentiable (by simp) (ins q)) hins_md v
    rw [hd_ins] at hc
    exact hc
  have h3 : mfderiv 𝓘(ℝ, Coord4) IC₅ (sliceFlow S ∘ ins) q v =
      mfderiv IC₅ IC₅ (S.stationFlow s) qM (mfderiv 𝓘(ℝ, Coord4) IC₅ S.sliceMarking.map q v) := by
    have hfn : sliceFlow S ∘ ins = S.stationFlow s ∘ S.sliceMarking.map := rfl
    rw [hfn]
    exact mfderiv_comp_apply q ((stationFlow_contMDiff S s).mdifferentiable (by simp) qM)
      (S.sliceMarking.embedded.contMDiff.mdifferentiable (by simp) q) v
  have h4 : mfderiv IC₅ IC₅ (sliceFlow S ∘ Ψ) p u =
      (tangentSpaceCast IC₅ p (sliceFlow S (Ψ p))) u := by
    rw [hev.mfderiv_eq]
    simp
  have hu_eq : (tangentSpaceCast IC₅ p (S.stationFlow s qM)) u =
      mfderiv IC₅ IC₅ (S.stationFlow s) qM (mfderiv 𝓘(ℝ, Coord4) IC₅ S.sliceMarking.map q v) :=
    h4.symm.trans (h1.trans (h2.symm.trans h3))
  have hv_ne : v ≠ 0 := by
    intro hv0
    have h0 : (tangentSpaceCast IC₅ p (S.stationFlow s qM)) u = 0 := by
      rw [hu_eq, hv0, map_zero, map_zero]
    exact hu ((tangentSpaceCast IC₅ p (S.stationFlow s qM)).injective (h0.trans (map_zero _).symm))
  have hpos_q : 0 < (gSlice S).form q v v := gSlice_pos S q hv_ne
  have hisom : S.g.form (S.stationFlow s qM)
      (mfderiv IC₅ IC₅ (S.stationFlow s) qM (mfderiv 𝓘(ℝ, Coord4) IC₅ S.sliceMarking.map q v))
      (mfderiv IC₅ IC₅ (S.stationFlow s) qM (mfderiv 𝓘(ℝ, Coord4) IC₅ S.sliceMarking.map q v)) =
      (gSlice S).form q v v :=
    S.station_isom s qM _ _
  rw [← hu_eq] at hisom
  have htr : ∀ {p₁ : S.M} (hp₁ : p₁ = p),
      S.g.form p₁ ((tangentSpaceCast IC₅ p p₁) u) ((tangentSpaceCast IC₅ p p₁) u) =
        S.g.form p u u := by
    rintro _ rfl; rfl
  rw [htr hflow] at hisom
  linarith

/-- Metric gradient `(−d(sliceTime S))^♯` on `S.M`. -/
def sliceTimeGrad (S : SmoothVacuumBlackHoleExterior) (p : S.M) : TangentSpace IC₅ p :=
  (gMusicalEquiv S p).symm (- mvfderiv IC₅ (sliceTime S) p)

theorem form_sliceTimeGrad (S : SmoothVacuumBlackHoleExterior) (p : S.M)
    (v : TangentSpace IC₅ p) :
    S.g.form p (sliceTimeGrad S p) v = - mvfderiv IC₅ (sliceTime S) p v := by
  unfold sliceTimeGrad
  rw [form_gMusicalEquiv_symm]
  rfl

/-- At every `p ∈ S.exterior`, `sliceTimeGrad S p` is timelike and pairs nonvanishingly with
`S.timeOrient.field p`. -/
theorem sliceTimeGrad_timelike (S : SmoothVacuumBlackHoleExterior) {p : S.M}
    (hp : p ∈ S.exterior) :
    S.g.form p (sliceTimeGrad S p) (sliceTimeGrad S p) < 0 ∧
      S.g.form p (S.timeOrient.field p) (sliceTimeGrad S p) ≠ 0 := by
  let N := sliceTimeGrad S p
  let τ := S.timeOrient.field p
  have hτ_tl : S.g.form p τ τ < 0 := S.timeOrient.timelike p
  have hτ_ne : τ ≠ 0 := fun h0 => by simp [h0] at hτ_tl
  have hN_T : S.g.form p N (S.T p) = -1 := by
    rw [form_sliceTimeGrad]
    have h1 := mvfderiv_sliceTime_killing S hp 0
    simpa [killingFieldM] using congrArg Neg.neg h1
  have hN_ne : N ≠ 0 := fun h0 => by simp [h0] at hN_T
  have hβ_ne : S.g.form p N τ ≠ 0 := by
    intro h0
    have hker : mvfderiv IC₅ (sliceTime S) p τ = 0 := by
      have := form_sliceTimeGrad S p τ
      change S.g.form p N τ = - mvfderiv IC₅ (sliceTime S) p τ at this
      linarith
    have hsp := ker_sliceTime_spacelike S hp hτ_ne hker
    linarith
  have hβ_symm : S.g.form p τ N ≠ 0 := by rwa [S.g.symmetric p τ N]
  refine ⟨?_, hβ_symm⟩
  by_contra hge; push Not at hge
  let α : ℝ := S.g.form p N N
  let β : ℝ := S.g.form p N τ
  let u : TangentSpace IC₅ p := β • N - α • τ
  have hu_ker : mvfderiv IC₅ (sliceTime S) p u = 0 := by
    have hNu : S.g.form p N u = 0 := by
      dsimp [u, α, β]
      rw [map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      ring
    have := form_sliceTimeGrad S p u
    change S.g.form p N u = - mvfderiv IC₅ (sliceTime S) p u at this
    linarith
  have hu_ne : u ≠ 0 := by
    intro hu0
    have hN_col : N = (α / β) • τ := by
      have h1 : β • N = α • τ := sub_eq_zero.mp hu0
      calc N = β⁻¹ • (β • N) := by rw [inv_smul_smul₀ hβ_ne]
        _ = β⁻¹ • (α • τ) := by rw [h1]
        _ = (α / β) • τ := by rw [smul_smul, inv_mul_eq_div]
    have hα_le : α ≤ 0 := by
      change S.g.form p N N ≤ 0
      rw [hN_col, map_smul, map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
      have hsq : 0 ≤ (α / β) ^ 2 := sq_nonneg _
      nlinarith [hτ_tl]
    have hα0 : α = 0 := le_antisymm hα_le hge
    rw [hα0, zero_div, zero_smul] at hN_col
    exact hN_ne hN_col
  have hu_pos : 0 < S.g.form p u u := ker_sliceTime_spacelike S hp hu_ne hu_ker
  have hu_val : S.g.form p u u = - α * β ^ 2 + α ^ 2 * S.g.form p τ τ := by
    dsimp [u]
    simp only [map_sub, _root_.sub_apply, map_smul, _root_.smul_apply, smul_eq_mul]
    have hsym : S.g.form p τ N = β := S.g.symmetric p τ N
    rw [hsym]; dsimp [α, β]; ring
  rw [hu_val] at hu_pos
  have h1 : 0 ≤ α * β ^ 2 := mul_nonneg hge (sq_nonneg β)
  have h2 : α ^ 2 * S.g.form p τ τ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg α) hτ_tl.le
  linarith

/-- At every `p ∈ regularExterior S`, `sliceTimeGrad S p` is future-directed:
`S.g.form p (S.timeOrient.field p) (sliceTimeGrad S p) < 0`. -/
theorem sliceTimeGrad_future_regular (S : SmoothVacuumBlackHoleExterior) {p : S.M}
    (hp : p ∈ regularExterior S) :
    S.g.form p (S.timeOrient.field p) (sliceTimeGrad S p) < 0 := by
  let φ : S.M → ℝ := fun x => S.g.form x (S.timeOrient.field x) (sliceTimeGrad S x)
  have hφ_eq : ∀ x : S.M, φ x = - mvfderiv IC₅ (sliceTime S) x (S.timeOrient.field x) := fun x => by
    dsimp [φ]; rw [S.g.symmetric, form_sliceTimeGrad]
  have hφ_cont : ContinuousOn φ S.exterior := by
    intro x hx
    rw [funext hφ_eq]
    have htm_sm : ContMDiffAt IC₅.tangent (𝓘(ℝ, ℝ)).tangent ∞
        (tangentMap IC₅ 𝓘(ℝ, ℝ) (sliceTime S))
        (TotalSpace.mk' Coord5 x (S.timeOrient.field x)) :=
      ((sliceTime_smoothOn S).contMDiffAt ((isOpen_exterior S).mem_nhds hx)).contMDiffAt_tangentMap
        (by simp)
    have htm_c : ContinuousAt (tangentMap IC₅ 𝓘(ℝ, ℝ) (sliceTime S))
        (TotalSpace.mk' Coord5 x (S.timeOrient.field x)) := htm_sm.continuousAt
    have hsnd_c : Continuous (fun z : TangentBundle 𝓘(ℝ, ℝ) ℝ => z.2) :=
      (contMDiff_snd_tangentBundle_modelSpace (n := ∞) ℝ 𝓘(ℝ, ℝ)).continuous
    have hsec_c : ContinuousAt (fun y => TotalSpace.mk' Coord5 y (S.timeOrient.field y)) x :=
      S.timeOrient.continuous.continuousAt
    exact ((ContinuousAt.comp (g := fun z : TangentBundle 𝓘(ℝ, ℝ) ℝ => z.2) hsnd_c.continuousAt
      (ContinuousAt.comp (f := fun y => TotalSpace.mk' Coord5 y (S.timeOrient.field y)) htm_c hsec_c)).neg).continuousWithinAt
  have hφ_ne : ∀ x ∈ S.exterior, φ x ≠ 0 := fun x hx => (sliceTimeGrad_timelike S hx).2
  have hfiber_sign : ∀ {x y : S.M}, x ∈ regularExterior S → y ∈ regularExterior S →
      projReg S x = projReg S y → (φ x < 0 ↔ φ y < 0) := by
    intro x y hx hy hxy
    suffices hdir : ∀ {a b : S.M}, a ∈ regularExterior S → b ∈ regularExterior S →
        projReg S a = projReg S b → φ a < 0 → φ b < 0 from
      ⟨hdir hx hy hxy, hdir hy hx hxy.symm⟩
    intro a b ha hb hab hφa
    obtain ⟨s, θ₁, θ₂, rfl⟩ := (projReg_fiber_eq S ha hb).mp hab
    let γ : ℝ → S.M := fun τ => S.stationFlow (τ * s) (S.axialFlow (τ * θ₁) (τ * θ₂) a)
    have hγ_ext : ∀ τ : ℝ, γ τ ∈ S.exterior := fun τ =>
      (stationFlow_mem_regularExterior S (τ * s)
        (axialFlow_mem_regularExterior S (τ * θ₁) (τ * θ₂) ha)).1
    have hγ_cont : Continuous (φ ∘ γ) := by
      have hγ_c : Continuous γ :=
        S.station_smooth.continuous.comp
          ((continuous_id.mul continuous_const).prodMk
            (S.axial_smooth.continuous.comp
              (((continuous_id.mul continuous_const).prodMk
                (continuous_id.mul continuous_const)).prodMk continuous_const)))
      exact hφ_cont.comp_continuous hγ_c hγ_ext
    have hγ0 : (φ ∘ γ) 0 < 0 := by
      simpa [γ, zero_mul, S.axial_zero, S.station_zero] using hφa
    have hγ1_eq : (φ ∘ γ) 1 = φ (S.stationFlow s (S.axialFlow θ₁ θ₂ a)) := by
      simp [γ, one_mul]
    by_contra hge; push Not at hge
    rw [← hγ1_eq] at hge
    obtain ⟨τ₀, _, h0⟩ := intermediate_value_Icc zero_le_one hγ_cont.continuousOn ⟨hγ0.le, hge⟩
    exact hφ_ne (γ τ₀) (hγ_ext τ₀) h0
  let U_neg : Set (BReg S) := {b | ∃ x ∈ regularExterior S, projReg S x = b ∧ φ x < 0}
  let U_pos : Set (BReg S) := {b | ∃ x ∈ regularExterior S, projReg S x = b ∧ 0 < φ x}
  have hsec_open : ∀ (P : ℝ → Prop), IsOpen {r : ℝ | P r} →
      (∀ {x y : S.M}, x ∈ regularExterior S → y ∈ regularExterior S →
        projReg S x = projReg S y → (P (φ x) ↔ P (φ y))) →
      IsOpen {b : BReg S | ∃ x ∈ regularExterior S, projReg S x = b ∧ P (φ x)} := by
    intro P hPo hP_fib
    rw [isOpen_iff_forall_mem_open]
    rintro b₀ ⟨x₀, hx₀, hpx₀, hPx₀⟩
    obtain ⟨q₀, hq₀, hqb₀⟩ := breg_witness b₀
    obtain ⟨C⟩ := regularSliceChart_exists S hq₀
    have hb₀_src : b₀ ∈ C.regChart.source := by
      change b₀.1 ∈ C.quotTube; rw [← hqb₀]; exact C.center_mem_quotTube
    let σ : BReg S → S.M := fun b => S.sliceMarking.map (C.sliceMap (C.regChart b))
    have hσ_reg : ∀ b ∈ C.regChart.source, σ b ∈ regularExterior S ∧ projReg S (σ b) = b := by
      intro b hb
      have hw : (C.regChart b).1 ^ 2 + (C.regChart b).2 ^ 2 < C.δ ^ 2 := C.regChart.map_source hb
      refine ⟨C.sliceMap_regular (C.regChart b) hw, ?_⟩
      change projSliceReg S (C.sliceMap (C.regChart b)) = b
      rw [projSliceReg_sliceMap C hw, C.regChart.left_inv hb]
    have hσ_cont : ContinuousOn (φ ∘ σ) C.regChart.source := by
      have h1 : ContinuousOn C.regChart C.regChart.source := C.regChart.continuousOn
      have h2 : ContinuousOn C.sliceMap {w : Plane | w.1 ^ 2 + w.2 ^ 2 < C.δ ^ 2} :=
        C.sliceMap_smooth.continuousOn
      have h3 : ContinuousOn σ C.regChart.source :=
        S.sliceMarking.embedded.contMDiff.continuous.comp_continuousOn
          (h2.comp h1 fun b hb => C.regChart.map_source hb)
      exact hφ_cont.comp h3 fun b hb => (hσ_reg b hb).1.1
    have hPb₀ : P ((φ ∘ σ) b₀) :=
      (hP_fib hx₀ (hσ_reg b₀ hb₀_src).1 (hpx₀.trans (hσ_reg b₀ hb₀_src).2.symm)).mp hPx₀
    refine ⟨C.regChart.source ∩ (φ ∘ σ) ⁻¹' {r : ℝ | P r}, ?_,
      hσ_cont.isOpen_inter_preimage C.regChart.open_source hPo, ⟨hb₀_src, hPb₀⟩⟩
    rintro b ⟨hb_src, hPb⟩
    exact ⟨σ b, (hσ_reg b hb_src).1, (hσ_reg b hb_src).2, hPb⟩
  have hU_neg_open : IsOpen U_neg :=
    hsec_open (· < 0) isOpen_Iio (fun hx hy hxy => hfiber_sign hx hy hxy)
  have hU_pos_open : IsOpen U_pos :=
    hsec_open (0 < ·) isOpen_Ioi (fun hx hy hxy => by
      have hn1 := hφ_ne _ hx.1
      have hn2 := hφ_ne _ hy.1
      have hf := hfiber_sign hx hy hxy
      constructor <;> intro hpos
      · rcases lt_or_gt_of_ne hn2 with hn | hp2
        · exfalso; have := hf.mpr hn; linarith
        · exact hp2
      · rcases lt_or_gt_of_ne hn1 with hn | hp1
        · exfalso; have := hf.mp hn; linarith
        · exact hp1)
  have hU_neg_closed : IsClosed U_neg := by
    rw [← isOpen_compl_iff]
    have hcompl : U_negᶜ = U_pos := by
      ext b; constructor
      · intro hnot
        obtain ⟨x, hx, rfl⟩ := projReg_surj S b
        rcases lt_or_gt_of_ne (hφ_ne x hx.1) with hn | hpos
        · exact (hnot ⟨x, hx, rfl, hn⟩).elim
        · exact ⟨x, hx, rfl, hpos⟩
      · rintro ⟨x, hx, rfl, hpos⟩ ⟨y, hy, hyx, hneg⟩
        have := (hfiber_sign hy hx hyx).mp hneg
        linarith
    rw [hcompl]; exact hU_pos_open
  -- Check `U_neg` is nonempty at an asymptotic regular quadrant point `p_end`
  let r₀ : ℝ := S.R_end + 1
  have hr₀_pos : 0 < r₀ := by dsimp [r₀]; linarith [S.R_end_pos]
  have hrad_end : S.R_end < Real.sqrt (r₀ ^ 2 + r₀ ^ 2) := by
    rw [Real.lt_sqrt S.R_end_pos.le]; dsimp [r₀]; nlinarith [S.R_end_pos]
  let x_end : Coord5 := ![0, r₀, 0, r₀, 0]
  have hx_dom : x_end ∈ endDomain S.R_end := by
    change S.R_end < Real.sqrt (r₀ ^ 2 + 0 ^ 2 + r₀ ^ 2 + 0 ^ 2)
    simpa [add_zero] using hrad_end
  let p_end : S.M := S.endChart x_end
  have hp_end_reg : p_end ∈ regularExterior S :=
    (endChart_quadrant_regular_and_free S hr₀_pos hr₀_pos hrad_end).2.1
  have hφ_end_neg : φ p_end < 0 := by
    have hT_tl := S.end_T_futureTimelike p_end ⟨x_end, hx_dom, rfl⟩
    have hNT : S.g.form p_end (sliceTimeGrad S p_end) (S.T p_end) = -1 := by
      rw [form_sliceTimeGrad]
      have h1 := mvfderiv_sliceTime_killing S hp_end_reg.1 0
      simpa [killingFieldM] using congrArg Neg.neg h1
    rcases lt_or_gt_of_ne (hφ_ne p_end hp_end_reg.1) with hn | hpos
    · exact hn
    · exfalso
      have hN_tl := (sliceTimeGrad_timelike S hp_end_reg.1).1
      have hnegN_fc : S.g.FutureCausalAt (S.timeOrient.field p_end) (- sliceTimeGrad S p_end) := by
        refine ⟨?_, ?_⟩
        · simp [hN_tl.le]
        · rw [map_neg]
          have : 0 < S.g.form p_end (S.timeOrient.field p_end) (sliceTimeGrad S p_end) := hpos
          linarith
      have hT_fc : S.g.FutureCausalAt (S.timeOrient.field p_end) (S.T p_end) :=
        ⟨hT_tl.1.le, hT_tl.2.le⟩
      have hpair := S.g.future_pair_nonpos (S.timeOrient.timelike p_end) hnegN_fc hT_fc
      rw [map_neg, FunLike.coe_neg, Pi.neg_apply, hNT] at hpair
      linarith
  have hU_ne : U_neg.Nonempty := ⟨projReg S p_end, p_end, hp_end_reg, rfl, hφ_end_neg⟩
  have hU_univ : U_neg = Set.univ := IsClopen.eq_univ ⟨hU_neg_closed, hU_neg_open⟩ hU_ne
  have hb_mem : projReg S p ∈ U_neg := hU_univ ▸ Set.mem_univ _
  rcases hb_mem with ⟨y, hy, hyp, hφy⟩
  exact (hfiber_sign hy hp hyp).mp hφy

/-- Axially orthogonal stationary combination `ellVec S p = T - ω₁ Φ₁ - ω₂ Φ₂`. -/
def ellVec (S : SmoothVacuumBlackHoleExterior) (p : S.M) : TangentSpace IC₅ p :=
  ∑ r : Fin 3, OrbitSpace.orthVec (S.killingGram p) r • killingFieldM S r p

theorem killingGram_entry_contMDiffAt (S : SmoothVacuumBlackHoleExterior) (p₀ : S.M)
    (i j : Fin 3) :
    ContMDiffAt IC₅ 𝓘(ℝ, ℝ) ∞ (fun p => S.killingGram p i j) p₀ := by
  have heq : (fun p => S.killingGram p i j) =
      fun p => S.g.form p (killingFieldM S i p) (killingFieldM S j p) := by
    funext p; fin_cases i <;> fin_cases j <;> rfl
  rw [heq]
  exact (Bundle.contMDiffAt_section p₀).mp
    ((S.g.smooth_form p₀).clm_bundle_apply₂ (killingFieldM_smooth S i p₀) (killingFieldM_smooth S j p₀))

theorem orthVec_contMDiffAt (S : SmoothVacuumBlackHoleExterior) {p₀ : S.M}
    (hp₀ : p₀ ∈ regularExterior S) (r : Fin 3) :
    ContMDiffAt IC₅ 𝓘(ℝ, ℝ) ∞ (fun p => OrbitSpace.orthVec (S.killingGram p) r) p₀ := by
  have hdet_pos : 0 < (OrbitSpace.axialBlock (S.killingGram p₀)).det :=
    regular_axialBlock_det_pos S hp₀
  have hdet_eq : (fun p => (OrbitSpace.axialBlock (S.killingGram p)).det) =
      fun p => S.killingGram p 1 1 * S.killingGram p 2 2 - S.killingGram p 1 2 * S.killingGram p 2 1 := by
    funext p; exact Matrix.det_fin_two _
  have hdet_sm : ContMDiffAt IC₅ 𝓘(ℝ, ℝ) ∞
      (fun p => (OrbitSpace.axialBlock (S.killingGram p)).det) p₀ := by
    rw [hdet_eq]
    exact contMDiffAt_real_sub
      (contMDiffAt_real_mul (killingGram_entry_contMDiffAt S p₀ 1 1) (killingGram_entry_contMDiffAt S p₀ 2 2))
      (contMDiffAt_real_mul (killingGram_entry_contMDiffAt S p₀ 1 2) (killingGram_entry_contMDiffAt S p₀ 2 1))
  have hshift_eq : ∀ p : S.M, (OrbitSpace.axialBlock (S.killingGram p)).det ≠ 0 →
      OrbitSpace.shiftVec (S.killingGram p) 0 =
        (S.killingGram p 2 2 * S.killingGram p 0 1 - S.killingGram p 1 2 * S.killingGram p 0 2) /
          (OrbitSpace.axialBlock (S.killingGram p)).det ∧
      OrbitSpace.shiftVec (S.killingGram p) 1 =
        (-S.killingGram p 2 1 * S.killingGram p 0 1 + S.killingGram p 1 1 * S.killingGram p 0 2) /
          (OrbitSpace.axialBlock (S.killingGram p)).det := by
    intro p hne
    let G := S.killingGram p
    have hneG : (OrbitSpace.axialBlock G).det ≠ 0 := hne
    have hinv : (OrbitSpace.axialBlock G)⁻¹ =
        ((OrbitSpace.axialBlock G).det)⁻¹ • !![G 2 2, -G 1 2; -G 2 1, G 1 1] := by
      rw [Matrix.inv_def, Matrix.adjugate_fin_two, Ring.inverse_eq_inv']
      ext i j; fin_cases i <;> fin_cases j <;> simp [OrbitSpace.axialBlock]
    constructor
    · change ((OrbitSpace.axialBlock G)⁻¹ *ᵥ OrbitSpace.mixedVec G) 0 =
        (G 2 2 * G 0 1 - G 1 2 * G 0 2) / (OrbitSpace.axialBlock G).det
      rw [hinv, Matrix.smul_mulVec]
      simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        OrbitSpace.mixedVec, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
      field_simp [hneG]; ring
    · change ((OrbitSpace.axialBlock G)⁻¹ *ᵥ OrbitSpace.mixedVec G) 1 =
        (-G 2 1 * G 0 1 + G 1 1 * G 0 2) / (OrbitSpace.axialBlock G).det
      rw [hinv, Matrix.smul_mulVec]
      simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        OrbitSpace.mixedVec, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
      field_simp [hneG]
  have hev_ne : ∀ᶠ p in 𝓝 p₀, (OrbitSpace.axialBlock (S.killingGram p)).det ≠ 0 :=
    hdet_sm.continuousAt.eventually_ne hdet_pos.ne'
  fin_cases r
  · exact contMDiffAt_const
  · have hnum : ContMDiffAt IC₅ 𝓘(ℝ, ℝ) ∞
        (fun p => S.killingGram p 2 2 * S.killingGram p 0 1 -
          S.killingGram p 1 2 * S.killingGram p 0 2) p₀ :=
      contMDiffAt_real_sub
        (contMDiffAt_real_mul (killingGram_entry_contMDiffAt S p₀ 2 2) (killingGram_entry_contMDiffAt S p₀ 0 1))
        (contMDiffAt_real_mul (killingGram_entry_contMDiffAt S p₀ 1 2) (killingGram_entry_contMDiffAt S p₀ 0 2))
    refine (contMDiffAt_real_neg (contMDiffAt_real_div hnum hdet_sm hdet_pos.ne')).congr_of_eventuallyEq ?_
    filter_upwards [hev_ne] with p hp_ne
    change - OrbitSpace.shiftVec (S.killingGram p) 0 = _
    rw [(hshift_eq p hp_ne).1]
  · have hnum : ContMDiffAt IC₅ 𝓘(ℝ, ℝ) ∞
        (fun p => -S.killingGram p 2 1 * S.killingGram p 0 1 +
          S.killingGram p 1 1 * S.killingGram p 0 2) p₀ :=
      contMDiffAt_real_add
        (contMDiffAt_real_mul (contMDiffAt_real_neg (killingGram_entry_contMDiffAt S p₀ 2 1))
          (killingGram_entry_contMDiffAt S p₀ 0 1))
        (contMDiffAt_real_mul (killingGram_entry_contMDiffAt S p₀ 1 1) (killingGram_entry_contMDiffAt S p₀ 0 2))
    refine (contMDiffAt_real_neg (contMDiffAt_real_div hnum hdet_sm hdet_pos.ne')).congr_of_eventuallyEq ?_
    filter_upwards [hev_ne] with p hp_ne
    change - OrbitSpace.shiftVec (S.killingGram p) 1 = _
    rw [(hshift_eq p hp_ne).2]

theorem orthNormSq_contMDiffAt (S : SmoothVacuumBlackHoleExterior) {p₀ : S.M}
    (hp₀ : p₀ ∈ regularExterior S) :
    ContMDiffAt IC₅ 𝓘(ℝ, ℝ) ∞ (fun p => OrbitSpace.orthNormSq (S.killingGram p)) p₀ := by
  have heq : (fun p => OrbitSpace.orthNormSq (S.killingGram p)) =
      fun p => S.killingGram p 0 0 + S.killingGram p 0 1 * OrbitSpace.orthVec (S.killingGram p) 1 +
        S.killingGram p 0 2 * OrbitSpace.orthVec (S.killingGram p) 2 := by
    funext p
    simp [OrbitSpace.orthNormSq, OrbitSpace.mixedVec, OrbitSpace.orthVec, dotProduct,
      Fin.sum_univ_two]
    ring
  rw [heq]
  exact contMDiffAt_real_add
    (contMDiffAt_real_add (killingGram_entry_contMDiffAt S p₀ 0 0)
      (contMDiffAt_real_mul (killingGram_entry_contMDiffAt S p₀ 0 1) (orthVec_contMDiffAt S hp₀ 1)))
    (contMDiffAt_real_mul (killingGram_entry_contMDiffAt S p₀ 0 2) (orthVec_contMDiffAt S hp₀ 2))

theorem ellVec_smoothOn (S : SmoothVacuumBlackHoleExterior) :
    ContMDiffOn IC₅ IC₅.tangent ∞
      (fun p => TotalSpace.mk' Coord5 p (ellVec S p)) (regularExterior S) := fun p₀ hp₀ =>
  (contMDiffAt_tangent_sum Finset.univ (fun r _ => orthVec_contMDiffAt S hp₀ r)
    (fun r _ => killingFieldM_smooth S r p₀)).contMDiffWithinAt

theorem ellVec_properties (S : SmoothVacuumBlackHoleExterior) {p : S.M}
    (hp : p ∈ regularExterior S) :
    mvfderiv IC₅ (sliceTime S) p (ellVec S p) = 1 ∧
      ellVec S p ≠ 0 ∧
      S.g.form p (ellVec S p) (killingFieldM S 0 p) = OrbitSpace.orthNormSq (S.killingGram p) ∧
      S.g.form p (ellVec S p) (killingFieldM S 1 p) = 0 ∧
      S.g.form p (ellVec S p) (killingFieldM S 2 p) = 0 ∧
      S.g.form p (ellVec S p) (ellVec S p) = OrbitSpace.orthNormSq (S.killingGram p) := by
  let G := S.killingGram p
  have hGsym : G.IsSymm := by
    ext i j; simp only [G, Matrix.transpose_apply, SmoothVacuumBlackHoleExterior.killingGram,
      Matrix.of_apply]; exact S.g.symmetric p _ _
  have hax_pos : (OrbitSpace.axialBlock G).det ≠ 0 := (regular_axialBlock_det_pos S hp).ne'
  obtain ⟨hm1, hm2, hdot⟩ := OrbitSpace.orthVec_properties G hGsym hax_pos
  have hpair_K : ∀ s : Fin 3,
      S.g.form p (ellVec S p) (killingFieldM S s p) = (G *ᵥ OrbitSpace.orthVec G) s := by
    intro s
    unfold ellVec
    rw [map_sum, FunLike.coe_sum, Finset.sum_apply]
    simp only [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hg : S.g.form p (killingFieldM S r p) (killingFieldM S s p) = G s r := by
      rw [S.g.symmetric]; fin_cases s <;> fin_cases r <;> rfl
    rw [hg, mul_comm]
  have hst : mvfderiv IC₅ (sliceTime S) p (ellVec S p) = 1 := by
    unfold ellVec
    rw [map_sum, Fin.sum_univ_three]
    simp only [map_smul, mvfderiv_sliceTime_killing S hp.1, smul_eq_mul, OrbitSpace.orthVec,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    norm_num
  have hne : ellVec S p ≠ 0 := fun h0 => by rw [h0, map_zero] at hst; exact zero_ne_one hst
  have hK1 : S.g.form p (ellVec S p) (killingFieldM S 1 p) = 0 := (hpair_K 1).trans hm1
  have hK2 : S.g.form p (ellVec S p) (killingFieldM S 2 p) = 0 := (hpair_K 2).trans hm2
  have hK0 : S.g.form p (ellVec S p) (killingFieldM S 0 p) = OrbitSpace.orthNormSq G := by
    rw [hpair_K 0]
    rw [dotProduct, Fin.sum_univ_three, hm1, hm2] at hdot
    simpa [OrbitSpace.orthVec] using hdot
  have hself : S.g.form p (ellVec S p) (ellVec S p) = OrbitSpace.orthNormSq G := by
    conv_lhs => arg 2; unfold ellVec
    rw [map_sum, Fin.sum_univ_three, map_smul, map_smul, map_smul, hK0, hK1, hK2]
    simp [OrbitSpace.orthVec]
  exact ⟨hst, hne, hK0, hK1, hK2, hself⟩

/-- At any `p ∈ regularExterior S` with `(S.killingGram p).det = 0`, `ellVec S p` is a nonzero
future-null vector (`g(ℓ, ℓ) = 0` and `g(timeOrient, ℓ) < 0`). -/
theorem ellVec_futureNull_of_det_zero (S : SmoothVacuumBlackHoleExterior) {p : S.M}
    (hp : p ∈ regularExterior S) (hdet0 : (S.killingGram p).det = 0) :
    OrbitSpace.orthNormSq (S.killingGram p) = 0 ∧
      S.g.form p (ellVec S p) (ellVec S p) = 0 ∧
      S.g.form p (S.timeOrient.field p) (ellVec S p) < 0 := by
  let G := S.killingGram p
  have hGsym : G.IsSymm := by
    ext i j; simp only [G, Matrix.transpose_apply, SmoothVacuumBlackHoleExterior.killingGram,
      Matrix.of_apply]; exact S.g.symmetric p _ _
  have hax_ne : (OrbitSpace.axialBlock G).det ≠ 0 := (regular_axialBlock_det_pos S hp).ne'
  have hmul := OrbitSpace.det_gram_eq_mul G hGsym hax_ne
  rw [hdet0] at hmul
  have horth0 : OrbitSpace.orthNormSq G = 0 := (mul_eq_zero.mp hmul.symm).resolve_right hax_ne
  obtain ⟨hst, hne, _, _, _, hself⟩ := ellVec_properties S hp
  rw [horth0] at hself
  have hN_tl : S.g.form p (sliceTimeGrad S p) (sliceTimeGrad S p) < 0 :=
    (sliceTimeGrad_timelike S hp.1).1
  have hτ_tl : S.g.form p (S.timeOrient.field p) (S.timeOrient.field p) < 0 :=
    S.timeOrient.timelike p
  have hNτ : S.g.form p (sliceTimeGrad S p) (S.timeOrient.field p) < 0 := by
    rw [S.g.symmetric]; exact sliceTimeGrad_future_regular S hp
  have hNℓ : S.g.form p (sliceTimeGrad S p) (ellVec S p) = -1 := by
    rw [form_sliceTimeGrad, hst]
  have hℓ_fc : S.g.FutureCausalAt (sliceTimeGrad S p) (ellVec S p) :=
    ⟨hself.le, by linarith⟩
  have hpair := S.g.pair_neg_of_future hN_tl hτ_tl hNτ hℓ_fc hne
  exact ⟨horth0, hself, hpair⟩

theorem ellVec_pushforward_station (S : SmoothVacuumBlackHoleExterior) (s : ℝ) (p : S.M) :
    mfderiv IC₅ IC₅ (S.stationFlow s) p (ellVec S p) = ellVec S (S.stationFlow s p) := by
  unfold ellVec
  rw [map_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [map_smul, killingFieldM_pushforward_station]
  have hG : S.killingGram (S.stationFlow s p) = S.killingGram p := by
    simpa [S.axial_zero] using killingGram_station_axial S s 0 0 p
  rw [hG]

theorem ellVec_pushforward_axial (S : SmoothVacuumBlackHoleExterior) (θ₁ θ₂ : ℝ) (p : S.M) :
    mfderiv IC₅ IC₅ (S.axialFlow θ₁ θ₂) p (ellVec S p) = ellVec S (S.axialFlow θ₁ θ₂ p) := by
  unfold ellVec
  rw [map_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [map_smul, killingFieldM_pushforward_axial]
  have hG : S.killingGram (S.axialFlow θ₁ θ₂ p) = S.killingGram p := by
    simpa [S.station_zero] using killingGram_station_axial S 0 θ₁ θ₂ p
  rw [hG]

/-- Horizontal 1-form `nuForm S p = g(ℓ_p, ·) - orthNormSq(G_p) · d(sliceTime)_p` on `S.M`. -/
def nuForm (S : SmoothVacuumBlackHoleExterior) (p : S.M) : TangentSpace IC₅ p →L[ℝ] ℝ :=
  S.g.form p (ellVec S p) -
    (OrbitSpace.orthNormSq (S.killingGram p)) • mvfderiv IC₅ (sliceTime S) p

theorem nuForm_killing (S : SmoothVacuumBlackHoleExterior) {p : S.M}
    (hp : p ∈ regularExterior S) (r : Fin 3) :
    nuForm S p (killingFieldM S r p) = 0 := by
  obtain ⟨_, _, hK0, hK1, hK2, _⟩ := ellVec_properties S hp
  unfold nuForm
  simp only [_root_.sub_apply, _root_.smul_apply, smul_eq_mul,
    mvfderiv_sliceTime_killing S hp.1 r]
  fin_cases r
  · simp [hK0]
  · have h10 : (1 : Fin 3) ≠ 0 := by decide
    simp [h10, hK1]
  · have h20 : (2 : Fin 3) ≠ 0 := by decide
    simp [h20, hK2]

theorem nuForm_station_axial (S : SmoothVacuumBlackHoleExterior) (s θ₁ θ₂ : ℝ) {p : S.M}
    (hp : p ∈ regularExterior S) (u : TangentSpace IC₅ p) :
    let F : S.M → S.M := fun x => S.stationFlow s (S.axialFlow θ₁ θ₂ x)
    nuForm S (F p) (mfderiv IC₅ IC₅ F p u) = nuForm S p u := by
  intro F
  let p₁ := S.axialFlow θ₁ θ₂ p
  have hp₁ : p₁ ∈ regularExterior S := axialFlow_mem_regularExterior S θ₁ θ₂ hp
  have hF_md_ax : MDifferentiableAt IC₅ IC₅ (S.axialFlow θ₁ θ₂) p :=
    (S.axial_smooth.comp ((contMDiff_const.prodMk contMDiff_const).prodMk contMDiff_id)).mdifferentiable
      (by simp) p
  have hF_md_st : MDifferentiableAt IC₅ IC₅ (S.stationFlow s) p₁ :=
    (stationFlow_contMDiff S s).mdifferentiable (by simp) p₁
  have hF_md : MDifferentiableAt IC₅ IC₅ F p := hF_md_st.comp p hF_md_ax
  have hdF : mfderiv IC₅ IC₅ F p u =
      mfderiv IC₅ IC₅ (S.stationFlow s) p₁ (mfderiv IC₅ IC₅ (S.axialFlow θ₁ θ₂) p u) :=
    mfderiv_comp_apply p hF_md_st hF_md_ax u
  have hg_inv : S.g.form (F p) (ellVec S (F p)) (mfderiv IC₅ IC₅ F p u) =
      S.g.form p (ellVec S p) u := by
    rw [hdF, ← ellVec_pushforward_station S s p₁, S.station_isom]
    dsimp [p₁]
    rw [← ellVec_pushforward_axial S θ₁ θ₂ p, S.axial_isom]
  have hG_inv : OrbitSpace.orthNormSq (S.killingGram (F p)) =
      OrbitSpace.orthNormSq (S.killingGram p) := by
    dsimp [F]; rw [killingGram_station_axial]
  have hst_inv : mvfderiv IC₅ (sliceTime S) (F p) (mfderiv IC₅ IC₅ F p u) =
      mvfderiv IC₅ (sliceTime S) p u := by
    have hFp_ext : F p ∈ S.exterior :=
      (stationFlow_mem_regularExterior S s hp₁).1
    have hst_md_Fp : MDifferentiableAt IC₅ 𝓘(ℝ, ℝ) (sliceTime S) (F p) :=
      ((sliceTime_smoothOn S).contMDiffAt ((isOpen_exterior S).mem_nhds hFp_ext)).mdifferentiableAt
        (by simp)
    have hev : (sliceTime S ∘ F) =ᶠ[𝓝 p] fun x => sliceTime S x + s := by
      filter_upwards [(isOpen_exterior S).mem_nhds hp.1] with x hx
      dsimp [F]
      rw [sliceTime_stationFlow S s (axialFlow_mem_exterior S θ₁ θ₂ hx),
          sliceTime_axialFlow S θ₁ θ₂ hx]
    have h1 : mvfderiv IC₅ (sliceTime S ∘ F) p u =
        mvfderiv IC₅ (sliceTime S) (F p) (mfderiv IC₅ IC₅ F p u) := by
      unfold mvfderiv
      exact congrArg (fromTS _) (mfderiv_comp_apply p hst_md_Fp hF_md u)
    have h2 : mvfderiv IC₅ (sliceTime S ∘ F) p u = mvfderiv IC₅ (sliceTime S) p u := by
      unfold mvfderiv
      rw [hev.mfderiv_eq]
      have hcast : ∀ {a b : ℝ} (w : TangentSpace 𝓘(ℝ, ℝ) a),
          fromTS b ((tangentSpaceCast 𝓘(ℝ, ℝ) a b) w) = fromTS a w := fun _ => rfl
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, hcast]
      have hst_md_p : MDifferentiableAt IC₅ 𝓘(ℝ, ℝ) (sliceTime S) p :=
        ((sliceTime_smoothOn S).contMDiffAt ((isOpen_exterior S).mem_nhds hp.1)).mdifferentiableAt
          (by simp)
      have hsh_fd : HasFDerivAt (fun r : ℝ => r + s) (ContinuousLinearMap.id ℝ ℝ) (sliceTime S p) :=
        (hasFDerivAt_id (sliceTime S p)).add_const s
      have hmc := mfderiv_comp_apply (g := fun r : ℝ => r + s) (f := sliceTime S) p
        hsh_fd.differentiableAt.mdifferentiableAt hst_md_p u
      change fromTS _ (mfderiv IC₅ 𝓘(ℝ, ℝ) ((fun r : ℝ => r + s) ∘ sliceTime S) p u) = _
      rw [hmc, mfderiv_eq_fderiv, hsh_fd.fderiv]
      rfl
    exact h1.symm.trans h2
  unfold nuForm
  simp only [_root_.sub_apply, _root_.smul_apply, smul_eq_mul,
    hg_inv, hG_inv, hst_inv]

/-- Kernel characterization for `mfderiv IC₅ 𝓘(ℝ, Plane) (projReg S) p` (`p ∈ regularExterior S`):
`mfderiv (projReg S) p u = 0 ↔ u ∈ span {K_0 p, K_1 p, K_2 p}`, together with surjectivity of
`mfderiv (projReg S) p`. -/
theorem mfderiv_projReg_ker_and_surj (S : SmoothVacuumBlackHoleExterior) {p : S.M}
    (hp : p ∈ regularExterior S) :
    Function.Surjective (mfderiv IC₅ 𝓘(ℝ, Plane) (projReg S) p) ∧
      ∀ u : TangentSpace IC₅ p,
        mfderiv IC₅ 𝓘(ℝ, Plane) (projReg S) p u = 0 ↔
          ∃ c : Fin 3 → ℝ, u = ∑ r : Fin 3, c r • killingFieldM S r p := by
  have hkill_ker : ∀ r : Fin 3,
      mfderiv IC₅ 𝓘(ℝ, Plane) (projReg S) p (killingFieldM S r p) = 0 := by
    intro r
    have hpr_md : MDifferentiableAt IC₅ 𝓘(ℝ, Plane) (projReg S) p :=
      ((projReg_smooth S).contMDiffAt ((isOpen_regularExterior S).mem_nhds hp)).mdifferentiableAt
        (by simp)
    fin_cases r
    · change mfderiv IC₅ 𝓘(ℝ, Plane) (projReg S) p (S.T p) = 0
      rw [S.T_gen p]
      have horb_md : MDifferentiableAt 𝓘(ℝ, ℝ) IC₅ (fun s => S.stationFlow s p) 0 :=
        (S.station_smooth.comp (contMDiff_id.prodMk contMDiff_const)).mdifferentiable (by simp) 0
      have hcomp := mfderiv_comp_apply (g := projReg S) (f := fun s => S.stationFlow s p) (0 : ℝ)
        (by simpa [S.station_zero] using hpr_md) horb_md (1 : ℝ)
      have h0 : S.stationFlow 0 p = p := S.station_zero p
      have haux : ∀ {q : S.M} (hq : q = p),
          mfderiv IC₅ 𝓘(ℝ, Plane) (projReg S) p
            (mfderiv 𝓘(ℝ, ℝ) IC₅ (fun s => S.stationFlow s p) 0 (1 : ℝ)) =
          (tangentSpaceCast 𝓘(ℝ, Plane) (projReg S q) (projReg S p))
            (mfderiv IC₅ 𝓘(ℝ, Plane) (projReg S) q
              (mfderiv 𝓘(ℝ, ℝ) IC₅ (fun s => S.stationFlow s p) 0 (1 : ℝ))) := by
        rintro _ rfl; rfl
      rw [haux h0, ← hcomp]
      have heq : (projReg S ∘ fun s => S.stationFlow s p) = fun _ => projReg S p := by
        funext s; exact projReg_station S s hp
      have hconst : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Plane) (projReg S ∘ fun s => S.stationFlow s p) 0 (1 : ℝ) = 0 := by
        rw [heq]; simp
      rw [hconst, map_zero]
    · change mfderiv IC₅ 𝓘(ℝ, Plane) (projReg S) p (S.Φ₁ p) = 0
      rw [S.Φ₁_gen p]
      have horb_md : MDifferentiableAt 𝓘(ℝ, ℝ) IC₅ (fun θ => S.axialFlow θ 0 p) 0 :=
        (S.axial_smooth.comp ((contMDiff_id.prodMk contMDiff_const).prodMk contMDiff_const)).mdifferentiable
          (by simp) 0
      have hcomp := mfderiv_comp_apply (g := projReg S) (f := fun θ => S.axialFlow θ 0 p) (0 : ℝ)
        (by simpa [S.axial_zero] using hpr_md) horb_md (1 : ℝ)
      have h0 : S.axialFlow 0 0 p = p := S.axial_zero p
      have haux : ∀ {q : S.M} (hq : q = p),
          mfderiv IC₅ 𝓘(ℝ, Plane) (projReg S) p
            (mfderiv 𝓘(ℝ, ℝ) IC₅ (fun θ => S.axialFlow θ 0 p) 0 (1 : ℝ)) =
          (tangentSpaceCast 𝓘(ℝ, Plane) (projReg S q) (projReg S p))
            (mfderiv IC₅ 𝓘(ℝ, Plane) (projReg S) q
              (mfderiv 𝓘(ℝ, ℝ) IC₅ (fun θ => S.axialFlow θ 0 p) 0 (1 : ℝ))) := by
        rintro _ rfl; rfl
      rw [haux h0, ← hcomp]
      have heq : (projReg S ∘ fun θ => S.axialFlow θ 0 p) = fun _ => projReg S p := by
        funext θ; exact projReg_axial S θ 0 hp
      have hconst : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Plane) (projReg S ∘ fun θ => S.axialFlow θ 0 p) 0 (1 : ℝ) = 0 := by
        rw [heq]; simp
      rw [hconst, map_zero]
    · change mfderiv IC₅ 𝓘(ℝ, Plane) (projReg S) p (S.Φ₂ p) = 0
      rw [S.Φ₂_gen p]
      have horb_md : MDifferentiableAt 𝓘(ℝ, ℝ) IC₅ (fun θ => S.axialFlow 0 θ p) 0 :=
        (S.axial_smooth.comp ((contMDiff_const.prodMk contMDiff_id).prodMk contMDiff_const)).mdifferentiable
          (by simp) 0
      have hcomp := mfderiv_comp_apply (g := projReg S) (f := fun θ => S.axialFlow 0 θ p) (0 : ℝ)
        (by simpa [S.axial_zero] using hpr_md) horb_md (1 : ℝ)
      have h0 : S.axialFlow 0 0 p = p := S.axial_zero p
      have haux : ∀ {q : S.M} (hq : q = p),
          mfderiv IC₅ 𝓘(ℝ, Plane) (projReg S) p
            (mfderiv 𝓘(ℝ, ℝ) IC₅ (fun θ => S.axialFlow 0 θ p) 0 (1 : ℝ)) =
          (tangentSpaceCast 𝓘(ℝ, Plane) (projReg S q) (projReg S p))
            (mfderiv IC₅ 𝓘(ℝ, Plane) (projReg S) q
              (mfderiv 𝓘(ℝ, ℝ) IC₅ (fun θ => S.axialFlow 0 θ p) 0 (1 : ℝ))) := by
        rintro _ rfl; rfl
      rw [haux h0, ← hcomp]
      have heq : (projReg S ∘ fun θ => S.axialFlow 0 θ p) = fun _ => projReg S p := by
        funext θ; exact projReg_axial S 0 θ hp
      have hconst : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Plane) (projReg S ∘ fun θ => S.axialFlow 0 θ p) 0 (1 : ℝ) = 0 := by
        rw [heq]; simp
      rw [hconst, map_zero]
  -- Surjectivity via local section of `projReg S` at `b = projReg S p` + fiber diffeomorphism
  set b := projReg S p
  let C₀ := (bregChart b).2
  have hb_src : b ∈ C₀.posChart.source := bregChart_mem_posChart_source b
  let σ₀ : BReg S → S.M := fun x => S.sliceMarking.map (C₀.sliceMap (C₀.posFlip (C₀.posChart x)))
  have hσ₀_reg : ∀ x ∈ C₀.posChart.source, σ₀ x ∈ regularExterior S ∧ projReg S (σ₀ x) = x := by
    intro x hx
    have hw : (C₀.posChart x).1 ^ 2 + (C₀.posChart x).2 ^ 2 < C₀.δ ^ 2 := by
      have ht := C₀.posChart.map_source hx; rwa [C₀.posChart_target] at ht
    have hfw : (C₀.posFlip (C₀.posChart x)).1 ^ 2 + (C₀.posFlip (C₀.posChart x)).2 ^ 2 < C₀.δ ^ 2 := by
      rw [C₀.posFlip_norm_sq]; exact hw
    refine ⟨C₀.sliceMap_regular _ hfw, ?_⟩
    change projSliceReg S (C₀.sliceMap (C₀.posFlip (C₀.posChart x))) = x
    rw [projSliceReg_sliceMap C₀ hfw, ← C₀.posChart_symm_apply, C₀.posChart.left_inv hx]
  have hσ₀_sm : ContMDiffAt 𝓘(ℝ, Plane) IC₅ ∞ σ₀ b := by
    have hc_at : ContMDiffAt 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) ∞ C₀.posChart b :=
      contMDiffAt_of_mem_maximalAtlas C₀.posChart_mem_maximalAtlas hb_src
    have hw : (C₀.posChart b).1 ^ 2 + (C₀.posChart b).2 ^ 2 < C₀.δ ^ 2 := by
      have ht := C₀.posChart.map_source hb_src; rwa [C₀.posChart_target] at ht
    have hfw : (C₀.posFlip (C₀.posChart b)).1 ^ 2 + (C₀.posFlip (C₀.posChart b)).2 ^ 2 < C₀.δ ^ 2 := by
      rw [C₀.posFlip_norm_sq]; exact hw
    have hsl_at : ContMDiffAt 𝓘(ℝ, Plane) 𝓘(ℝ, Coord4) ∞ C₀.sliceMap (C₀.posFlip (C₀.posChart b)) :=
      C₀.sliceMap_smooth.contMDiffAt
        ((isOpen_lt ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const).mem_nhds hfw)
    exact S.sliceMarking.embedded.contMDiff.contMDiffAt.comp b
      (hsl_at.comp b (C₀.posFlip.contDiff.contMDiff.contMDiffAt.comp b hc_at))
  obtain ⟨s, θ₁, θ₂, hF_eq⟩ :=
    (projReg_fiber_eq S (hσ₀_reg b hb_src).1 hp).mp (hσ₀_reg b hb_src).2
  let F : S.M → S.M := fun x => S.stationFlow s (S.axialFlow θ₁ θ₂ x)
  have hF_sm : ContMDiff IC₅ IC₅ ∞ F :=
    (stationFlow_contMDiff S s).comp
      (S.axial_smooth.comp ((contMDiff_const.prodMk contMDiff_const).prodMk contMDiff_id))
  let σ : BReg S → S.M := F ∘ σ₀
  have hσ_b : σ b = p := hF_eq
  have hσ_sm : ContMDiffAt 𝓘(ℝ, Plane) IC₅ ∞ σ b := (hF_sm (σ₀ b)).comp b hσ₀_sm
  have hev_sec : (projReg S ∘ σ) =ᶠ[𝓝 b] id := by
    filter_upwards [C₀.posChart.open_source.mem_nhds hb_src] with x hx
    dsimp [σ, F]
    rw [projReg_station S s (axialFlow_mem_regularExterior S θ₁ θ₂ (hσ₀_reg x hx).1),
        projReg_axial S θ₁ θ₂ (hσ₀_reg x hx).1, (hσ₀_reg x hx).2]
  have hsurj : Function.Surjective (mfderiv IC₅ 𝓘(ℝ, Plane) (projReg S) p) := by
    intro X
    refine ⟨(tangentSpaceCast IC₅ (σ b) p) (mfderiv 𝓘(ℝ, Plane) IC₅ σ b X), ?_⟩
    have hpr_md : MDifferentiableAt IC₅ 𝓘(ℝ, Plane) (projReg S) (σ b) := by
      rw [hσ_b]
      exact ((projReg_smooth S).contMDiffAt ((isOpen_regularExterior S).mem_nhds hp)).mdifferentiableAt
        (by simp)
    have hcomp := mfderiv_comp_apply b hpr_md (hσ_sm.mdifferentiableAt (by simp)) X
    rw [hev_sec.mfderiv_eq] at hcomp
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, mfderiv_id] at hcomp
    have htr : ∀ {q : S.M} (hq : q = p) (v : TangentSpace IC₅ q),
        mfderiv IC₅ 𝓘(ℝ, Plane) (projReg S) p ((tangentSpaceCast IC₅ q p) v) =
          (tangentSpaceCast 𝓘(ℝ, Plane) (projReg S q) (projReg S p))
            (mfderiv IC₅ 𝓘(ℝ, Plane) (projReg S) q v) := by
      rintro _ rfl _; rfl
    rw [htr hσ_b, ← hcomp]
    exact (tangentSpaceCast 𝓘(ℝ, Plane) b (projReg S (σ b))).symm_apply_apply X
  refine ⟨hsurj, fun u => ⟨?_, ?_⟩⟩
  · intro hu0
    let Llin : TangentSpace IC₅ p →ₗ[ℝ] TangentSpace 𝓘(ℝ, Plane) b :=
      (mfderiv IC₅ 𝓘(ℝ, Plane) (projReg S) p).toLinearMap
    let Ksub : Submodule ℝ (TangentSpace IC₅ p) :=
      Submodule.span ℝ (Set.range fun r : Fin 3 => killingFieldM S r p)
    have hK_le : Ksub ≤ LinearMap.ker Llin := by
      rw [Submodule.span_le]
      rintro _ ⟨r, rfl⟩
      exact hkill_ker r
    have hrange_top : LinearMap.range Llin = ⊤ := LinearMap.range_eq_top.mpr hsurj
    have hdim_dom : Module.finrank ℝ (TangentSpace IC₅ p) = 5 := by
      change Module.finrank ℝ Coord5 = 5; simp [Coord5]
    have hdim_cod : Module.finrank ℝ (TangentSpace 𝓘(ℝ, Plane) b) = 2 := by
      change Module.finrank ℝ Plane = 2; simp [Plane]
    have hrn := LinearMap.finrank_range_add_finrank_ker Llin
    rw [hrange_top, finrank_top, hdim_cod, hdim_dom] at hrn
    have hdim_ker : Module.finrank ℝ (LinearMap.ker Llin) = 3 := by omega
    have hdim_K : Module.finrank ℝ Ksub = 3 := by
      rw [finrank_span_eq_card (killingFieldM_linearIndependent S hp)]; simp
    have hK_eq : Ksub = LinearMap.ker Llin :=
      Submodule.eq_of_le_of_finrank_eq hK_le (hdim_K.trans hdim_ker.symm)
    have hu_K : u ∈ Ksub := by rw [hK_eq]; exact hu0
    rw [Submodule.mem_span_range_iff_exists_fun] at hu_K
    rcases hu_K with ⟨c, rfl⟩
    exact ⟨c, rfl⟩
  · rintro ⟨c, rfl⟩
    rw [map_sum]
    exact Finset.sum_eq_zero fun r _ => by rw [map_smul, hkill_ker r, smul_zero]

/-- Smooth local section `bregSection S b₀ : BReg S → S.M` of `projReg S` on
`(bregChart b₀).2.posChart.source`. -/
def bregSection (S : SmoothVacuumBlackHoleExterior) (b₀ : BReg S) : BReg S → S.M :=
  let C₀ := (bregChart b₀).2
  fun b => S.sliceMarking.map (C₀.sliceMap (C₀.posFlip (C₀.posChart b)))

theorem bregSection_spec (S : SmoothVacuumBlackHoleExterior) (b₀ : BReg S)
    {b : BReg S} (hb : b ∈ (bregChart b₀).2.posChart.source) :
    bregSection S b₀ b ∈ regularExterior S ∧ projReg S (bregSection S b₀ b) = b := by
  let C₀ := (bregChart b₀).2
  have hw : (C₀.posChart b).1 ^ 2 + (C₀.posChart b).2 ^ 2 < C₀.δ ^ 2 := by
    have ht := C₀.posChart.map_source hb; rwa [C₀.posChart_target] at ht
  have hfw : (C₀.posFlip (C₀.posChart b)).1 ^ 2 + (C₀.posFlip (C₀.posChart b)).2 ^ 2 < C₀.δ ^ 2 := by
    rw [C₀.posFlip_norm_sq]; exact hw
  refine ⟨C₀.sliceMap_regular _ hfw, ?_⟩
  change projSliceReg S (C₀.sliceMap (C₀.posFlip (C₀.posChart b))) = b
  rw [projSliceReg_sliceMap C₀ hfw, ← C₀.posChart_symm_apply, C₀.posChart.left_inv hb]

theorem bregSection_contMDiffOn (S : SmoothVacuumBlackHoleExterior) (b₀ : BReg S) :
    ContMDiffOn 𝓘(ℝ, Plane) IC₅ ∞ (bregSection S b₀) (bregChart b₀).2.posChart.source := by
  let C₀ := (bregChart b₀).2
  intro b hb
  refine ContMDiffAt.contMDiffWithinAt ?_
  have hc_at : ContMDiffAt 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) ∞ C₀.posChart b :=
    contMDiffAt_of_mem_maximalAtlas C₀.posChart_mem_maximalAtlas hb
  have hw : (C₀.posChart b).1 ^ 2 + (C₀.posChart b).2 ^ 2 < C₀.δ ^ 2 := by
    have ht := C₀.posChart.map_source hb; rwa [C₀.posChart_target] at ht
  have hfw : (C₀.posFlip (C₀.posChart b)).1 ^ 2 + (C₀.posFlip (C₀.posChart b)).2 ^ 2 < C₀.δ ^ 2 := by
    rw [C₀.posFlip_norm_sq]; exact hw
  have hsl_at : ContMDiffAt 𝓘(ℝ, Plane) 𝓘(ℝ, Coord4) ∞ C₀.sliceMap (C₀.posFlip (C₀.posChart b)) :=
    C₀.sliceMap_smooth.contMDiffAt
      ((isOpen_lt ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const).mem_nhds hfw)
  exact S.sliceMarking.embedded.contMDiff.contMDiffAt.comp b
    (hsl_at.comp b (C₀.posFlip.contDiff.contMDiff.contMDiffAt.comp b hc_at))

/-- Quotient 1-form `nuB S b` on `BReg S` whose pullback by `projReg S` equals `nuForm S`. -/
def nuB (S : SmoothVacuumBlackHoleExterior) (b : BReg S) :
    TangentSpace 𝓘(ℝ, Plane) b →L[ℝ] ℝ :=
  (nuForm S (bregSection S b b)).comp (mfderiv 𝓘(ℝ, Plane) IC₅ (bregSection S b) b)

theorem nuB_projReg (S : SmoothVacuumBlackHoleExterior) {p : S.M}
    (hp : p ∈ regularExterior S) (u : TangentSpace IC₅ p) :
    nuB S (projReg S p) (mfderiv IC₅ 𝓘(ℝ, Plane) (projReg S) p u) = nuForm S p u := by
  set b := projReg S p
  let C₀ := (bregChart b).2
  have hb_src : b ∈ C₀.posChart.source := bregChart_mem_posChart_source b
  let p₀ := bregSection S b b
  obtain ⟨hp₀_reg, hp₀_proj⟩ := bregSection_spec S b hb_src
  obtain ⟨s, θ₁, θ₂, hF_eq⟩ := (projReg_fiber_eq S hp hp₀_reg).mp hp₀_proj.symm
  let F : S.M → S.M := fun x => S.stationFlow s (S.axialFlow θ₁ θ₂ x)
  have hF_sm : ContMDiff IC₅ IC₅ ∞ F :=
    (stationFlow_contMDiff S s).comp
      (S.axial_smooth.comp ((contMDiff_const.prodMk contMDiff_const).prodMk contMDiff_id))
  -- Both `mfderiv (bregSection S b) b (mfderiv (projReg S) p u)` and `(cast) (mfderiv F p u)` push to `mfderiv (projReg S) p u`!
  have hev_sec : (projReg S ∘ bregSection S b) =ᶠ[𝓝 b] id := by
    filter_upwards [C₀.posChart.open_source.mem_nhds hb_src] with x hx
    exact (bregSection_spec S b hx).2
  have hsec_md : MDifferentiableAt 𝓘(ℝ, Plane) IC₅ (bregSection S b) b :=
    ((bregSection_contMDiffOn S b).contMDiffAt (C₀.posChart.open_source.mem_nhds hb_src)).mdifferentiableAt
      (by simp)
  have hpr_md_p0 : MDifferentiableAt IC₅ 𝓘(ℝ, Plane) (projReg S) p₀ :=
    ((projReg_smooth S).contMDiffAt ((isOpen_regularExterior S).mem_nhds hp₀_reg)).mdifferentiableAt
      (by simp)
  have hd_sec : ∀ X : TangentSpace 𝓘(ℝ, Plane) b,
      mfderiv IC₅ 𝓘(ℝ, Plane) (projReg S) p₀ (mfderiv 𝓘(ℝ, Plane) IC₅ (bregSection S b) b X) =
        (tangentSpaceCast 𝓘(ℝ, Plane) b (projReg S p₀)) X := by
    intro X
    have hc := mfderiv_comp_apply b hpr_md_p0 hsec_md X
    rw [hev_sec.mfderiv_eq] at hc
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, mfderiv_id] at hc
    exact (tangentSpaceCast 𝓘(ℝ, Plane) b (projReg S p₀)).symm.injective hc.symm
  have hev_F : (projReg S ∘ F) =ᶠ[𝓝 p] projReg S := by
    filter_upwards [(isOpen_regularExterior S).mem_nhds hp] with x hx
    dsimp [F]
    rw [projReg_station S s (axialFlow_mem_regularExterior S θ₁ θ₂ hx),
        projReg_axial S θ₁ θ₂ hx]
  have hd_F : mfderiv IC₅ 𝓘(ℝ, Plane) (projReg S) p₀
      ((tangentSpaceCast IC₅ (F p) p₀) (mfderiv IC₅ IC₅ F p u)) =
      (tangentSpaceCast 𝓘(ℝ, Plane) b (projReg S p₀)) (mfderiv IC₅ 𝓘(ℝ, Plane) (projReg S) p u) := by
    have htr : ∀ {q : S.M} (hq : q = p₀) (v : TangentSpace IC₅ q),
        mfderiv IC₅ 𝓘(ℝ, Plane) (projReg S) p₀ ((tangentSpaceCast IC₅ q p₀) v) =
          (tangentSpaceCast 𝓘(ℝ, Plane) (projReg S q) (projReg S p₀))
            (mfderiv IC₅ 𝓘(ℝ, Plane) (projReg S) q v) := by
      rintro _ rfl _; rfl
    rw [htr hF_eq]
    have hFp_eq : F p = p₀ := hF_eq
    have hpr_md_Fp : MDifferentiableAt IC₅ 𝓘(ℝ, Plane) (projReg S) (F p) := by
      rw [hFp_eq]; exact hpr_md_p0
    have hc := mfderiv_comp_apply p hpr_md_Fp ((hF_sm p).mdifferentiableAt (by simp)) u
    rw [hev_F.mfderiv_eq] at hc
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe] at hc
    change (tangentSpaceCast 𝓘(ℝ, Plane) (projReg S (F p)) (projReg S p₀))
        (mfderiv IC₅ 𝓘(ℝ, Plane) (projReg S) (F p) (mfderiv IC₅ IC₅ F p u)) = _
    rw [← hc]
    rfl
  have hdiff_ker : mfderiv IC₅ 𝓘(ℝ, Plane) (projReg S) p₀
      (mfderiv 𝓘(ℝ, Plane) IC₅ (bregSection S b) b (mfderiv IC₅ 𝓘(ℝ, Plane) (projReg S) p u) -
        (tangentSpaceCast IC₅ (F p) p₀) (mfderiv IC₅ IC₅ F p u)) = 0 := by
    rw [map_sub, hd_sec, hd_F, sub_self]
  obtain ⟨c, hspan⟩ := (mfderiv_projReg_ker_and_surj S hp₀_reg).2 _ |>.mp hdiff_ker
  have hnu_eq : nuForm S p₀
      (mfderiv 𝓘(ℝ, Plane) IC₅ (bregSection S b) b (mfderiv IC₅ 𝓘(ℝ, Plane) (projReg S) p u)) =
      nuForm S p₀ ((tangentSpaceCast IC₅ (F p) p₀) (mfderiv IC₅ IC₅ F p u)) := by
    rw [← sub_eq_zero, ← map_sub, hspan, map_sum]
    exact Finset.sum_eq_zero fun r _ => by rw [map_smul, nuForm_killing S hp₀_reg r, smul_zero]
  unfold nuB
  change nuForm S p₀
      (mfderiv 𝓘(ℝ, Plane) IC₅ (bregSection S b) b (mfderiv IC₅ 𝓘(ℝ, Plane) (projReg S) p u)) =
    nuForm S p u
  rw [hnu_eq]
  have htr2 : ∀ {q : S.M} (hq : q = p₀) (v : TangentSpace IC₅ q),
      nuForm S p₀ ((tangentSpaceCast IC₅ q p₀) v) = nuForm S q v := by
    rintro _ rfl _; rfl
  rw [htr2 hF_eq]
  exact nuForm_station_axial S s θ₁ θ₂ hp u

theorem nuB_apply_contMDiffAt (S : SmoothVacuumBlackHoleExterior) (b₀ : BReg S)
    (V : (b : BReg S) → TangentSpace 𝓘(ℝ, Plane) b)
    (hV : ContMDiffAt 𝓘(ℝ, Plane) (𝓘(ℝ, Plane)).tangent ∞
      (fun b => TotalSpace.mk' Plane b (V b)) b₀) :
    ContMDiffAt 𝓘(ℝ, Plane) 𝓘(ℝ, ℝ) ∞ (fun b => nuB S b (V b)) b₀ := by
  let C₀ := (bregChart b₀).2
  have hb₀ : b₀ ∈ C₀.posChart.source := bregChart_mem_posChart_source b₀
  let σ := bregSection S b₀
  have hσ_at : ContMDiffAt 𝓘(ℝ, Plane) IC₅ ∞ σ b₀ :=
    (bregSection_contMDiffOn S b₀).contMDiffAt (C₀.posChart.open_source.mem_nhds hb₀)
  have hp₀_reg : σ b₀ ∈ regularExterior S := (bregSection_spec S b₀ hb₀).1
  have htm : ContMDiffAt (𝓘(ℝ, Plane)).tangent IC₅.tangent ∞ (tangentMap 𝓘(ℝ, Plane) IC₅ σ)
      (TotalSpace.mk' Plane b₀ (V b₀)) :=
    hσ_at.contMDiffAt_tangentMap (by simp)
  have hW_at : ContMDiffAt 𝓘(ℝ, Plane) IC₅.tangent ∞
      (fun b => TotalSpace.mk' Coord5 (σ b) (mfderiv 𝓘(ℝ, Plane) IC₅ σ b (V b))) b₀ :=
    htm.comp b₀ hV
  have hℓ_at : ContMDiffAt 𝓘(ℝ, Plane) IC₅.tangent ∞
      (fun b => TotalSpace.mk' Coord5 (σ b) (ellVec S (σ b))) b₀ :=
    ((ellVec_smoothOn S).contMDiffAt ((isOpen_regularExterior S).mem_nhds hp₀_reg)).comp b₀ hσ_at
  have hg_at : ContMDiffAt 𝓘(ℝ, Plane) 𝓘(ℝ, ℝ) ∞
      (fun b => S.g.form (σ b) (ellVec S (σ b)) (mfderiv 𝓘(ℝ, Plane) IC₅ σ b (V b))) b₀ := by
    let cM := chartAt Coord5 (σ b₀)
    have hcM : cM ∈ IsManifold.maximalAtlas IC₅ ∞ S.M := IsManifold.chart_mem_maximalAtlas (σ b₀)
    have hp₀c : σ b₀ ∈ cM.source := mem_chart_source Coord5 (σ b₀)
    have hcM_at : ContMDiffAt IC₅ IC₅ ∞ cM (σ b₀) := contMDiffAt_of_mem_maximalAtlas hcM hp₀c
    have hB_at : ContMDiffAt 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5 →L[ℝ] Coord5 →L[ℝ] ℝ) ∞
        (fun b => AtlasChart.metricInChart S.g.toPseudoRiemannianMetric cM (cM (σ b))) b₀ :=
      ((AtlasChart.metricInChart_smooth S.g.toPseudoRiemannianMetric cM hcM).contDiffAt
        (cM.open_target.mem_nhds (cM.map_source hp₀c))).contMDiffAt.comp b₀ (hcM_at.comp b₀ hσ_at)
    have hsnd5 := (contMDiff_snd_tangentBundle_modelSpace (n := ∞) Coord5 IC₅)
    have htm_c1 : ContMDiffAt IC₅.tangent IC₅.tangent ∞ (tangentMap IC₅ IC₅ cM)
        (TotalSpace.mk' Coord5 (σ b₀) (ellVec S (σ b₀))) := hcM_at.contMDiffAt_tangentMap (by simp)
    have htm_c2 : ContMDiffAt IC₅.tangent IC₅.tangent ∞ (tangentMap IC₅ IC₅ cM)
        (TotalSpace.mk' Coord5 (σ b₀) (mfderiv 𝓘(ℝ, Plane) IC₅ σ b₀ (V b₀))) :=
      hcM_at.contMDiffAt_tangentMap (by simp)
    have hv1 : ContMDiffAt 𝓘(ℝ, Plane) IC₅ ∞
        (fun b => mvfderiv IC₅ cM (σ b) (ellVec S (σ b))) b₀ :=
      (hsnd5.contMDiffAt.comp b₀ (htm_c1.comp b₀ hℓ_at)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ => rfl)
    have hv2 : ContMDiffAt 𝓘(ℝ, Plane) IC₅ ∞
        (fun b => mvfderiv IC₅ cM (σ b) (mfderiv 𝓘(ℝ, Plane) IC₅ σ b (V b))) b₀ :=
      (hsnd5.contMDiffAt.comp b₀ (htm_c2.comp b₀ hW_at)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ => rfl)
    refine ((hB_at.clm_apply hv1).clm_apply hv2).congr_of_eventuallyEq ?_
    filter_upwards [hσ_at.continuousAt.preimage_mem_nhds (cM.open_source.mem_nhds hp₀c)] with b hb_c
    dsimp only [AtlasChart.metricInChart, ContinuousLinearMap.bilinearComp_apply]
    have hleft_c : cM.symm (cM (σ b)) = σ b := cM.left_inv hb_c
    have hinv_c := AtlasConnection.mvfderiv_chart_isInvertible cM hcM hb_c
    have haux_c : ∀ {q : S.M} (hq : q = σ b),
        S.g.form q
          ((mvfderiv IC₅ cM q).inverse (mvfderiv IC₅ cM (σ b) (ellVec S (σ b))))
          ((mvfderiv IC₅ cM q).inverse (mvfderiv IC₅ cM (σ b) (mfderiv 𝓘(ℝ, Plane) IC₅ σ b (V b)))) =
        S.g.form (σ b) (ellVec S (σ b)) (mfderiv 𝓘(ℝ, Plane) IC₅ σ b (V b)) := by
      rintro _ rfl
      rw [hinv_c.inverse_apply_self, hinv_c.inverse_apply_self]
    exact (haux_c hleft_c).symm
  have horth_at : ContMDiffAt 𝓘(ℝ, Plane) 𝓘(ℝ, ℝ) ∞
      (fun b => OrbitSpace.orthNormSq (S.killingGram (σ b))) b₀ :=
    (orthNormSq_contMDiffAt S hp₀_reg).comp b₀ hσ_at
  have hst_at : ContMDiffAt 𝓘(ℝ, Plane) 𝓘(ℝ, ℝ) ∞
      (fun b => mvfderiv IC₅ (sliceTime S) (σ b) (mfderiv 𝓘(ℝ, Plane) IC₅ σ b (V b))) b₀ := by
    have htm_st : ContMDiffAt IC₅.tangent (𝓘(ℝ, ℝ)).tangent ∞
        (tangentMap IC₅ 𝓘(ℝ, ℝ) (sliceTime S))
        (TotalSpace.mk' Coord5 (σ b₀) (mfderiv 𝓘(ℝ, Plane) IC₅ σ b₀ (V b₀))) :=
      ((sliceTime_smoothOn S).contMDiffAt ((isOpen_exterior S).mem_nhds hp₀_reg.1)).contMDiffAt_tangentMap
        (by simp)
    have hsnd := (contMDiff_snd_tangentBundle_modelSpace (n := ∞) ℝ 𝓘(ℝ, ℝ)).contMDiffAt
      (x := tangentMap IC₅ 𝓘(ℝ, ℝ) (sliceTime S)
        (TotalSpace.mk' Coord5 (σ b₀) (mfderiv 𝓘(ℝ, Plane) IC₅ σ b₀ (V b₀))))
    exact hsnd.comp b₀ (htm_st.comp b₀ hW_at)
  have hcomb : ContMDiffAt 𝓘(ℝ, Plane) 𝓘(ℝ, ℝ) ∞
      (fun b => nuForm S (σ b) (mfderiv 𝓘(ℝ, Plane) IC₅ σ b (V b))) b₀ :=
    contMDiffAt_real_sub hg_at (contMDiffAt_real_mul horth_at hst_at)
  refine hcomb.congr_of_eventuallyEq ?_
  have hev_sec : (projReg S ∘ σ) =ᶠ[𝓝 b₀] id := by
    filter_upwards [C₀.posChart.open_source.mem_nhds hb₀] with x hx
    exact (bregSection_spec S b₀ hx).2
  filter_upwards [C₀.posChart.open_source.mem_nhds hb₀, hev_sec.eventually_nhds] with b hb hev_b
  obtain ⟨hreg_b, hproj_b⟩ := bregSection_spec S b₀ hb
  have hσ_md : MDifferentiableAt 𝓘(ℝ, Plane) IC₅ σ b :=
    ((bregSection_contMDiffOn S b₀).contMDiffAt (C₀.posChart.open_source.mem_nhds hb)).mdifferentiableAt
      (by simp)
  have hpr_md : MDifferentiableAt IC₅ 𝓘(ℝ, Plane) (projReg S) (σ b) :=
    ((projReg_smooth S).contMDiffAt ((isOpen_regularExterior S).mem_nhds hreg_b)).mdifferentiableAt
      (by simp)
  have hd : mfderiv IC₅ 𝓘(ℝ, Plane) (projReg S) (σ b) (mfderiv 𝓘(ℝ, Plane) IC₅ σ b (V b)) =
      (tangentSpaceCast 𝓘(ℝ, Plane) b (projReg S (σ b))) (V b) := by
    have hc := mfderiv_comp_apply b hpr_md hσ_md (V b)
    rw [Filter.EventuallyEq.mfderiv_eq hev_b] at hc
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, mfderiv_id] at hc
    exact (tangentSpaceCast 𝓘(ℝ, Plane) b (projReg S (σ b))).symm.injective hc.symm
  have hnu := (nuB_projReg S hreg_b (mfderiv 𝓘(ℝ, Plane) IC₅ σ b (V b))).symm
  rw [hd] at hnu
  have htr : ∀ {x : BReg S} (hx : x = b),
      nuB S x ((tangentSpaceCast 𝓘(ℝ, Plane) b x) (V b)) = nuB S b (V b) := by
    rintro _ rfl; rfl
  rw [htr hproj_b] at hnu; exact hnu.symm

/-- Smooth quotient vector field `vecY S = areaDualVec S (nuB S)` on `BReg S`. -/
def vecY (S : SmoothVacuumBlackHoleExterior) (b : BReg S) : TangentSpace 𝓘(ℝ, Plane) b :=
  areaDualVec S (nuB S) b

theorem vecY_contMDiff (S : SmoothVacuumBlackHoleExterior) :
    ContMDiff 𝓘(ℝ, Plane) (𝓘(ℝ, Plane)).tangent ∞
      (fun b => TotalSpace.mk' Plane b (vecY S b)) :=
  areaDualVec_contMDiff S (nuB S) (nuB_apply_contMDiffAt S)

/-- Quotient 1-form `muB S b = riemBReg S b (vecY S b)` and its pullback `muPull S` to `S.M`. -/
def muB (S : SmoothVacuumBlackHoleExterior) (b : BReg S) :
    TangentSpace 𝓘(ℝ, Plane) b →L[ℝ] ℝ :=
  riemBReg S b (vecY S b)

def muPull (S : SmoothVacuumBlackHoleExterior) (p : S.M) : TangentSpace IC₅ p →L[ℝ] ℝ :=
  (muB S (projReg S p)).comp (mfderiv IC₅ 𝓘(ℝ, Plane) (projReg S) p)

theorem riemBReg_eq_riemInPosChart {S : SmoothVacuumBlackHoleExterior} {q₀ : S.SliceInt}
    (C : RegularSliceChart S q₀) {b : BReg S} (hb : b ∈ C.posChart.source)
    (X Z : TangentSpace 𝓘(ℝ, Plane) b) :
    riemBReg S b X Z =
      riemInPosChart C (C.posChart b)
        (mvfderiv 𝓘(ℝ, Plane) C.posChart b X)
        (mvfderiv 𝓘(ℝ, Plane) C.posChart b Z) := by
  let w := C.posChart b
  have hw : w ∈ C.posChart.target := C.posChart.map_source hb
  have hleft : C.posChart.symm w = b := C.posChart.left_inv hb
  have hc_md : MDifferentiableAt 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) C.posChart b :=
    (contMDiffAt_of_mem_maximalAtlas C.posChart_mem_maximalAtlas hb).mdifferentiableAt (by simp)
  have hs_md : MDifferentiableAt 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) C.posChart.symm w :=
    (contMDiffAt_symm_of_mem_maximalAtlas C.posChart_mem_maximalAtlas hw).mdifferentiableAt (by simp)
  have hev : (C.posChart.symm ∘ C.posChart) =ᶠ[𝓝 b] id := by
    filter_upwards [C.posChart.open_source.mem_nhds hb] with x hx
    exact C.posChart.left_inv hx
  have hsymm_mv : ∀ U : TangentSpace 𝓘(ℝ, Plane) b,
      mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) C.posChart.symm w
        (toTS w (mvfderiv 𝓘(ℝ, Plane) C.posChart b U)) =
      (tangentSpaceCast 𝓘(ℝ, Plane) b (C.posChart.symm w)) U := by
    intro U
    have hto : toTS w (mvfderiv 𝓘(ℝ, Plane) C.posChart b U) =
        mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) C.posChart b U := toTS_fromTS _ _
    rw [hto]
    have hc := mfderiv_comp_apply (g := (C.posChart.symm : Plane → BReg S))
      (f := (C.posChart : BReg S → Plane)) b hs_md hc_md U
    rw [hev.mfderiv_eq] at hc
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, mfderiv_id] at hc
    exact hc.symm
  dsimp only [riemInPosChart, ContinuousLinearMap.bilinearComp_apply, ContinuousLinearMap.comp_apply]
  change riemBReg S b X Z =
    riemBReg S (C.posChart.symm w)
      (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) C.posChart.symm w (toTS w (mvfderiv 𝓘(ℝ, Plane) C.posChart b X)))
      (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) C.posChart.symm w (toTS w (mvfderiv 𝓘(ℝ, Plane) C.posChart b Z)))
  rw [hsymm_mv X, hsymm_mv Z]
  have htr : ∀ {b₁ : BReg S} (hb₁ : b₁ = b),
      riemBReg S b X Z =
        riemBReg S b₁ ((tangentSpaceCast 𝓘(ℝ, Plane) b b₁) X) ((tangentSpaceCast 𝓘(ℝ, Plane) b b₁) Z) := by
    rintro _ rfl; rfl
  exact htr hleft

/-- Ambient vector field `wVec S p = (muPull S p)^♯` on `S.M`, smooth on `regularExterior S`. -/
def wVec (S : SmoothVacuumBlackHoleExterior) (p : S.M) : TangentSpace IC₅ p :=
  (gMusicalEquiv S p).symm (muPull S p)

theorem form_wVec (S : SmoothVacuumBlackHoleExterior) (p : S.M) (v : TangentSpace IC₅ p) :
    S.g.form p (wVec S p) v = muPull S p v :=
  form_gMusicalEquiv_symm S p (muPull S p) v

theorem wVec_smoothOn (S : SmoothVacuumBlackHoleExterior) :
    ContMDiffOn IC₅ IC₅.tangent ∞
      (fun p => TotalSpace.mk' Coord5 p (wVec S p)) (regularExterior S) := by
  refine contMDiffOn_gMusicalEquiv_symm S (isOpen_regularExterior S) (muPull S) ?_
  intro p₀ hp₀ W hW
  set b₀ := projReg S p₀
  let C₀ := (bregChart b₀).2
  have hb₀ : b₀ ∈ C₀.posChart.source := bregChart_mem_posChart_source b₀
  have hw₀ : C₀.posChart b₀ ∈ C₀.posChart.target := C₀.posChart.map_source hb₀
  have hpr_at : ContMDiffAt IC₅ 𝓘(ℝ, Plane) ∞ (projReg S) p₀ :=
    (projReg_smooth S).contMDiffAt ((isOpen_regularExterior S).mem_nhds hp₀)
  have hc_at : ContMDiffAt 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) ∞ C₀.posChart b₀ :=
    contMDiffAt_of_mem_maximalAtlas C₀.posChart_mem_maximalAtlas hb₀
  have hcp_at : ContMDiffAt IC₅ 𝓘(ℝ, Plane) ∞ (C₀.posChart ∘ projReg S) p₀ :=
    hc_at.comp p₀ hpr_at
  have hriem_at : ContMDiffAt IC₅ 𝓘(ℝ, Plane →L[ℝ] Plane →L[ℝ] ℝ) ∞
      (fun p => riemInPosChart C₀ (C₀.posChart (projReg S p))) p₀ :=
    ((riemInPosChart_contDiffOn C₀).contDiffAt (C₀.posChart.open_target.mem_nhds hw₀)).contMDiffAt.comp
      p₀ hcp_at
  have hY_chart_at : ContMDiffAt 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) ∞
      (fun b => mvfderiv 𝓘(ℝ, Plane) C₀.posChart b (vecY S b)) b₀ := by
    have htm : ContMDiffAt (𝓘(ℝ, Plane)).tangent (𝓘(ℝ, Plane)).tangent ∞
        (tangentMap 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) C₀.posChart)
        (TotalSpace.mk' Plane b₀ (vecY S b₀)) :=
      hc_at.contMDiffAt_tangentMap (by simp)
    have hsnd := (contMDiff_snd_tangentBundle_modelSpace (n := ∞) Plane 𝓘(ℝ, Plane)).contMDiffAt
      (x := tangentMap 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) C₀.posChart (TotalSpace.mk' Plane b₀ (vecY S b₀)))
    exact hsnd.comp b₀ (htm.comp b₀ (vecY_contMDiff S b₀))
  have hY_p_at : ContMDiffAt IC₅ 𝓘(ℝ, Plane) ∞
      (fun p => mvfderiv 𝓘(ℝ, Plane) C₀.posChart (projReg S p) (vecY S (projReg S p))) p₀ :=
    hY_chart_at.comp p₀ hpr_at
  have hW_p_at : ContMDiffAt IC₅ 𝓘(ℝ, Plane) ∞
      (fun p => mvfderiv IC₅ (C₀.posChart ∘ projReg S) p (W p)) p₀ := by
    have htm : ContMDiffAt IC₅.tangent (𝓘(ℝ, Plane)).tangent ∞
        (tangentMap IC₅ 𝓘(ℝ, Plane) (C₀.posChart ∘ projReg S))
        (TotalSpace.mk' Coord5 p₀ (W p₀)) :=
      hcp_at.contMDiffAt_tangentMap (by simp)
    have hsnd := (contMDiff_snd_tangentBundle_modelSpace (n := ∞) Plane 𝓘(ℝ, Plane)).contMDiffAt
      (x := tangentMap IC₅ 𝓘(ℝ, Plane) (C₀.posChart ∘ projReg S) (TotalSpace.mk' Coord5 p₀ (W p₀)))
    exact hsnd.comp p₀ (htm.comp p₀ hW)
  have hcomb : ContMDiffAt IC₅ 𝓘(ℝ, ℝ) ∞
      (fun p => riemInPosChart C₀ (C₀.posChart (projReg S p))
        (mvfderiv 𝓘(ℝ, Plane) C₀.posChart (projReg S p) (vecY S (projReg S p)))
        (mvfderiv IC₅ (C₀.posChart ∘ projReg S) p (W p))) p₀ :=
    (hriem_at.clm_apply hY_p_at).clm_apply hW_p_at
  refine hcomb.congr_of_eventuallyEq ?_
  have hnhds : {p : S.M | p ∈ regularExterior S ∧ projReg S p ∈ C₀.posChart.source} ∈ 𝓝 p₀ :=
    Filter.inter_mem ((isOpen_regularExterior S).mem_nhds hp₀)
      (hpr_at.continuousAt.preimage_mem_nhds (C₀.posChart.open_source.mem_nhds hb₀))
  filter_upwards [hnhds] with p ⟨hp_reg, hpb_src⟩
  dsimp [muPull, muB]
  rw [riemBReg_eq_riemInPosChart C₀ hpb_src]
  congr 1
  have hpr_md : MDifferentiableAt IC₅ 𝓘(ℝ, Plane) (projReg S) p :=
    ((projReg_smooth S).contMDiffAt ((isOpen_regularExterior S).mem_nhds hp_reg)).mdifferentiableAt
      (by simp)
  have hc_md : MDifferentiableAt 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) C₀.posChart (projReg S p) :=
    (contMDiffAt_of_mem_maximalAtlas C₀.posChart_mem_maximalAtlas hpb_src).mdifferentiableAt (by simp)
  rw [mvfderiv_comp p hc_md hpr_md, ContinuousLinearMap.comp_apply]

theorem wVec_orth_killing (S : SmoothVacuumBlackHoleExterior) {p : S.M}
    (hp : p ∈ regularExterior S) (r : Fin 3) :
    S.g.form p (killingFieldM S r p) (wVec S p) = 0 := by
  rw [S.g.symmetric, form_wVec]
  dsimp [muPull]
  have hk0 : mfderiv IC₅ 𝓘(ℝ, Plane) (projReg S) p (killingFieldM S r p) = 0 :=
    (mfderiv_projReg_ker_and_surj S hp).2 _ |>.mpr
      ⟨Pi.single r 1, by
        simp [Pi.single_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ]⟩
  rw [hk0, map_zero]

theorem wVec_pushforward_station_axial (S : SmoothVacuumBlackHoleExterior) (s θ₁ θ₂ : ℝ)
    {p : S.M} (hp : p ∈ regularExterior S) :
    let F : S.M → S.M := fun x => S.stationFlow s (S.axialFlow θ₁ θ₂ x)
    mfderiv IC₅ IC₅ F p (wVec S p) = wVec S (F p) := by
  intro F
  let F_inv : S.M → S.M := fun y => S.axialFlow (-θ₁) (-θ₂) (S.stationFlow (-s) y)
  have hF_sm : ContMDiff IC₅ IC₅ ∞ F :=
    (stationFlow_contMDiff S s).comp
      (S.axial_smooth.comp ((contMDiff_const.prodMk contMDiff_const).prodMk contMDiff_id))
  have hFinv_sm : ContMDiff IC₅ IC₅ ∞ F_inv :=
    (S.axial_smooth.comp ((contMDiff_const.prodMk contMDiff_const).prodMk contMDiff_id)).comp
      (stationFlow_contMDiff S (-s))
  have hright : ∀ y : S.M, F (F_inv y) = y := by
    intro y; dsimp [F, F_inv]
    rw [← S.axial_add, add_neg_cancel, add_neg_cancel, S.axial_zero,
        ← S.station_add, add_neg_cancel, S.station_zero]
  have hF_surj : Function.Surjective (mfderiv IC₅ IC₅ F p) := by
    intro v
    have hleft : F_inv (F p) = p := by
      dsimp [F, F_inv]
      rw [← S.station_add, neg_add_cancel, S.station_zero,
          ← S.axial_add, neg_add_cancel, neg_add_cancel, S.axial_zero]
    let u₀ : TangentSpace IC₅ p :=
      (tangentSpaceCast IC₅ (F_inv (F p)) p) (mfderiv IC₅ IC₅ F_inv (F p) v)
    refine ⟨u₀, ?_⟩
    have htr : ∀ {q : S.M} (hq : q = p) (w : TangentSpace IC₅ q),
        mfderiv IC₅ IC₅ F p ((tangentSpaceCast IC₅ q p) w) =
          (tangentSpaceCast IC₅ (F q) (F p)) (mfderiv IC₅ IC₅ F q w) := by
      rintro _ rfl _; rfl
    rw [htr hleft]
    have hc := mfderiv_comp_apply (F p) ((hF_sm _).mdifferentiableAt (by simp))
      ((hFinv_sm _).mdifferentiableAt (by simp)) v
    have heq_id : F ∘ F_inv = id := funext hright
    rw [← hc, heq_id, mfderiv_id]
    rfl
  have hev_proj : (projReg S ∘ F) =ᶠ[𝓝 p] projReg S := by
    filter_upwards [(isOpen_regularExterior S).mem_nhds hp] with x hx
    dsimp [F]
    rw [projReg_station S s (axialFlow_mem_regularExterior S θ₁ θ₂ hx),
        projReg_axial S θ₁ θ₂ hx]
  have hFp_reg : F p ∈ regularExterior S :=
    stationFlow_mem_regularExterior S s (axialFlow_mem_regularExterior S θ₁ θ₂ hp)
  have hproj_eq : projReg S (F p) = projReg S p := hev_proj.self_of_nhds
  apply S.g.eq_of_form_eq
  intro z
  obtain ⟨v, rfl⟩ := hF_surj z
  have hisom : S.g.form (F p) (mfderiv IC₅ IC₅ F p (wVec S p)) (mfderiv IC₅ IC₅ F p v) =
      S.g.form p (wVec S p) v := by
    let p₁ := S.axialFlow θ₁ θ₂ p
    have hd : ∀ a : TangentSpace IC₅ p,
        mfderiv IC₅ IC₅ F p a =
          mfderiv IC₅ IC₅ (S.stationFlow s) p₁ (mfderiv IC₅ IC₅ (S.axialFlow θ₁ θ₂) p a) := fun a =>
      mfderiv_comp_apply p ((stationFlow_contMDiff S s).mdifferentiable (by simp) p₁)
        ((S.axial_smooth.comp ((contMDiff_const.prodMk contMDiff_const).prodMk contMDiff_id)).mdifferentiable
          (by simp) p) a
    rw [hd (wVec S p), hd v, S.station_isom, S.axial_isom]
  rw [hisom, form_wVec, form_wVec]
  dsimp [muPull]
  have hc := mfderiv_comp_apply p
    (((projReg_smooth S).contMDiffAt ((isOpen_regularExterior S).mem_nhds hFp_reg)).mdifferentiableAt (by simp))
    ((hF_sm p).mdifferentiableAt (by simp)) v
  rw [hev_proj.mfderiv_eq] at hc
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe] at hc
  rw [← hc]
  have htr : ∀ {b₁ : BReg S} (hb₁ : b₁ = projReg S p) (X : TangentSpace 𝓘(ℝ, Plane) (projReg S p)),
      muB S (projReg S p) X =
        muB S b₁ ((tangentSpaceCast 𝓘(ℝ, Plane) (projReg S p) b₁) X) := by
    rintro _ rfl _; rfl
  exact htr hproj_eq _

/-- Smooth quotient vector field `vecY' S b = d(projReg S)(wVec S)` on `BReg S`. -/
def vecY' (S : SmoothVacuumBlackHoleExterior) (b : BReg S) : TangentSpace 𝓘(ℝ, Plane) b :=
  let p₀ := bregSection S b b
  (tangentSpaceCast 𝓘(ℝ, Plane) (projReg S p₀) b)
    (mfderiv IC₅ 𝓘(ℝ, Plane) (projReg S) p₀ (wVec S p₀))

theorem vecY'_projReg (S : SmoothVacuumBlackHoleExterior) {p : S.M}
    (hp : p ∈ regularExterior S) :
    vecY' S (projReg S p) = mfderiv IC₅ 𝓘(ℝ, Plane) (projReg S) p (wVec S p) := by
  set b := projReg S p
  let C₀ := (bregChart b).2
  have hb_src : b ∈ C₀.posChart.source := bregChart_mem_posChart_source b
  obtain ⟨hp₀_reg, hp₀_proj⟩ := bregSection_spec S b hb_src
  obtain ⟨s, θ₁, θ₂, hF_eq⟩ := (projReg_fiber_eq S hp hp₀_reg).mp hp₀_proj.symm
  let F : S.M → S.M := fun x => S.stationFlow s (S.axialFlow θ₁ θ₂ x)
  have hF_sm : ContMDiff IC₅ IC₅ ∞ F :=
    (stationFlow_contMDiff S s).comp
      (S.axial_smooth.comp ((contMDiff_const.prodMk contMDiff_const).prodMk contMDiff_id))
  have hev_proj : (projReg S ∘ F) =ᶠ[𝓝 p] projReg S := by
    filter_upwards [(isOpen_regularExterior S).mem_nhds hp] with x hx
    dsimp [F]
    rw [projReg_station S s (axialFlow_mem_regularExterior S θ₁ θ₂ hx),
        projReg_axial S θ₁ θ₂ hx]
  have hw_eq := wVec_pushforward_station_axial S s θ₁ θ₂ hp
  dsimp only [F] at hw_eq
  change (tangentSpaceCast 𝓘(ℝ, Plane) (projReg S (bregSection S b b)) b)
      (mfderiv IC₅ 𝓘(ℝ, Plane) (projReg S) (bregSection S b b) (wVec S (bregSection S b b))) = _
  have htr : ∀ {q : S.M} (hq : F p = q) (v : TangentSpace IC₅ (F p)),
      v = (tangentSpaceCast IC₅ q (F p)) (wVec S q) →
      (tangentSpaceCast 𝓘(ℝ, Plane) (projReg S q) b)
        (mfderiv IC₅ 𝓘(ℝ, Plane) (projReg S) q (wVec S q)) =
      (tangentSpaceCast 𝓘(ℝ, Plane) (projReg S (F p)) b)
        (mfderiv IC₅ 𝓘(ℝ, Plane) (projReg S) (F p) v) := by
    rintro _ rfl _ rfl; rfl
  rw [htr hF_eq (mfderiv IC₅ IC₅ F p (wVec S p)) (by rw [hw_eq, hF_eq]; rfl)]
  have hFp_reg : F p ∈ regularExterior S := by dsimp [F]; rw [hF_eq]; exact hp₀_reg
  have hc := mfderiv_comp_apply p
    (((projReg_smooth S).contMDiffAt ((isOpen_regularExterior S).mem_nhds hFp_reg)).mdifferentiableAt (by simp))
    ((hF_sm p).mdifferentiableAt (by simp)) (wVec S p)
  rw [hev_proj.mfderiv_eq] at hc
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe] at hc
  rw [← hc]
  exact (tangentSpaceCast 𝓘(ℝ, Plane) b (projReg S (F p))).apply_symm_apply _

theorem vecY'_contMDiff (S : SmoothVacuumBlackHoleExterior) :
    ContMDiff 𝓘(ℝ, Plane) (𝓘(ℝ, Plane)).tangent ∞
      (fun b => TotalSpace.mk' Plane b (vecY' S b)) := by
  intro b₀
  let C₀ := (bregChart b₀).2
  have hb₀ : b₀ ∈ C₀.posChart.source := bregChart_mem_posChart_source b₀
  let σ := bregSection S b₀
  have hσ_at : ContMDiffAt 𝓘(ℝ, Plane) IC₅ ∞ σ b₀ :=
    (bregSection_contMDiffOn S b₀).contMDiffAt (C₀.posChart.open_source.mem_nhds hb₀)
  have hp₀_reg : σ b₀ ∈ regularExterior S := (bregSection_spec S b₀ hb₀).1
  have hw_at : ContMDiffAt 𝓘(ℝ, Plane) IC₅.tangent ∞
      (fun b => TotalSpace.mk' Coord5 (σ b) (wVec S (σ b))) b₀ :=
    ((wVec_smoothOn S).contMDiffAt ((isOpen_regularExterior S).mem_nhds hp₀_reg)).comp b₀ hσ_at
  have htm : ContMDiffAt IC₅.tangent (𝓘(ℝ, Plane)).tangent ∞
      (tangentMap IC₅ 𝓘(ℝ, Plane) (projReg S))
      (TotalSpace.mk' Coord5 (σ b₀) (wVec S (σ b₀))) :=
    ((projReg_smooth S).contMDiffAt ((isOpen_regularExterior S).mem_nhds hp₀_reg)).contMDiffAt_tangentMap
      (by simp)
  refine (htm.comp b₀ hw_at).congr_of_eventuallyEq ?_
  filter_upwards [C₀.posChart.open_source.mem_nhds hb₀] with b hb
  obtain ⟨hreg_b, hproj_b⟩ := bregSection_spec S b₀ hb
  have heq := vecY'_projReg S hreg_b
  change TotalSpace.mk' Plane b (vecY' S b) =
    TotalSpace.mk' Plane (projReg S (σ b))
      (mfderiv IC₅ 𝓘(ℝ, Plane) (projReg S) (σ b) (wVec S (σ b)))
  rw [← heq, hproj_b]

/-- Closed zero locus `zeroSetB S = {b : BReg S | (gramOnB S b).det = 0}` on `BReg S`. -/
def zeroSetB (S : SmoothVacuumBlackHoleExterior) : Set (BReg S) :=
  {b : BReg S | (gramOnB S b).det = 0}

theorem isClosed_zeroSetB (S : SmoothVacuumBlackHoleExterior) : IsClosed (zeroSetB S) := by
  have hcont : Continuous (fun b : BReg S => (gramOnB S b).det) := by
    have heq : (fun b : BReg S => (gramOnB S b).det) =
        fun b => ∑ τ : Equiv.Perm (Fin 3), (Equiv.Perm.sign τ : ℝ) * ∏ k : Fin 3, gramOnB S b (τ k) k := by
      funext b; rw [Matrix.det_apply]
      refine Finset.sum_congr rfl fun τ _ => by rw [Units.smul_def, zsmul_eq_mul]
    rw [heq]
    exact continuous_finsetSum Finset.univ fun τ _ =>
      continuous_const.mul (continuous_finsetProd Finset.univ fun k _ =>
        continuous_gramOnB_entry S (τ k) k)
  exact isClosed_eq hcont continuous_const

/-- On `zeroSetB S`, `vecY' S b = f • vecY S b` with `0 < f`, and every future-timelike tangent
vector `v ∈ T_p M` at `p ∈ regularExterior S` over `b = projReg S p ∈ zeroSetB S` satisfies
`areaBReg S b (vecY' S b) (mfderiv (projReg S) p v) < 0`. -/
theorem vecY'_crossing_neg_on_zeroSetB (S : SmoothVacuumBlackHoleExterior) {p : S.M}
    (hp : p ∈ regularExterior S) (hbZ : projReg S p ∈ zeroSetB S)
    {v : TangentSpace IC₅ p} (hv_tl : S.g.form p v v < 0)
    (hv_fut : S.g.form p (S.timeOrient.field p) v < 0) :
    areaBReg S (projReg S p) (vecY' S (projReg S p))
      (mfderiv IC₅ 𝓘(ℝ, Plane) (projReg S) p v) < 0 := by
  set b := projReg S p
  have hdet0 : (S.killingGram p).det = 0 := by
    have hz : (gramOnB S b).det = 0 := hbZ
    rwa [gramOnB_eq S hp] at hz
  obtain ⟨horth0, hℓ_null, hτℓ_neg⟩ := ellVec_futureNull_of_det_zero S hp hdet0
  obtain ⟨_, hℓ_ne, _, _, _, _⟩ := ellVec_properties S hp
  have hnu_eq : ∀ u : TangentSpace IC₅ p, nuForm S p u = S.g.form p (ellVec S p) u := by
    intro u; unfold nuForm; simp [horth0]
  have hnuB_ne : nuB S b ≠ 0 := by
    intro h0
    apply hℓ_ne
    apply S.g.eq_of_form_eq
    intro u
    rw [map_zero, _root_.zero_apply, ← hnu_eq u, ← nuB_projReg S hp u, h0, _root_.zero_apply]
  have hY_ne : vecY S b ≠ 0 := by
    intro h0
    apply hnuB_ne
    ext X
    rw [← areaBReg_areaDualVec S (nuB S) b X]
    change areaBReg S b (vecY S b) X = 0
    rw [h0, map_zero, _root_.zero_apply]
  have hmuY_pos : 0 < muB S b (vecY S b) := riemBReg_pos S b hY_ne
  -- Collinearity `vecY' S b = f • vecY S b` in `T_b(BReg S)` via `areaBReg S b (vecY S b) (vecY' S b) = 0`
  have harea0 : areaBReg S b (vecY S b) (vecY' S b) = 0 := by
    rw [vecY, areaBReg_areaDualVec, vecY'_projReg S hp, nuB_projReg S hp, hnu_eq]
    unfold ellVec
    rw [map_sum, FunLike.coe_sum, Finset.sum_apply]
    exact Finset.sum_eq_zero fun r _ => by
      rw [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, wVec_orth_killing S hp r, mul_zero]
  have hex_f : ∃ f : ℝ, vecY' S b = f • vecY S b := by
    let C₀ := (bregChart b).2
    have hb_src : b ∈ C₀.posChart.source := bregChart_mem_posChart_source b
    have hw₀ : C₀.posChart b ∈ C₀.posChart.target := C₀.posChart.map_source hb_src
    have hα_pos : 0 < Real.sqrt (riemDetInPosChart C₀ (C₀.posChart b)) :=
      Real.sqrt_pos.mpr (riemDetInPosChart_pos C₀ hw₀)
    have hinv := AtlasConnection.mvfderiv_chart_isInvertible C₀.posChart
      C₀.posChart_mem_maximalAtlas hb_src
    set u1 : Plane := mvfderiv 𝓘(ℝ, Plane) C₀.posChart b (vecY S b)
    set u2 : Plane := mvfderiv 𝓘(ℝ, Plane) C₀.posChart b (vecY' S b)
    have hu1_ne : u1 ≠ 0 := fun h0 => hY_ne (hinv.injective (h0.trans (map_zero _).symm))
    have hu1_sq : 0 < u1.1 ^ 2 + u1.2 ^ 2 := by
      by_contra hle; push Not at hle
      have h1 : u1.1 = 0 := by nlinarith [sq_nonneg u1.1, sq_nonneg u1.2]
      have h2 : u1.2 = 0 := by nlinarith [sq_nonneg u1.1, sq_nonneg u1.2]
      exact hu1_ne (Prod.ext h1 h2)
    have hstd0 : u1.1 * u2.2 - u1.2 * u2.1 = 0 := by
      have ha := harea0
      rw [areaBReg_posChart_eq C₀ hb_src, stdAreaPlane_apply] at ha
      exact (mul_eq_zero.mp ha).resolve_left hα_pos.ne'
    let f : ℝ := (u1.1 * u2.1 + u1.2 * u2.2) / (u1.1 ^ 2 + u1.2 ^ 2)
    refine ⟨f, hinv.injective ?_⟩
    rw [map_smul]
    change u2 = f • u1
    ext
    · dsimp [f]; rw [div_mul_eq_mul_div, eq_div_iff hu1_sq.ne']
      calc u2.1 * (u1.1 ^ 2 + u1.2 ^ 2)
          = (u1.1 * u2.1 + u1.2 * u2.2) * u1.1 - u1.2 * (u1.1 * u2.2 - u1.2 * u2.1) := by ring
        _ = (u1.1 * u2.1 + u1.2 * u2.2) * u1.1 := by rw [hstd0]; ring
    · dsimp [f]; rw [div_mul_eq_mul_div, eq_div_iff hu1_sq.ne']
      calc u2.2 * (u1.1 ^ 2 + u1.2 ^ 2)
          = (u1.1 * u2.1 + u1.2 * u2.2) * u1.2 + u1.1 * (u1.1 * u2.2 - u1.2 * u2.1) := by ring
        _ = (u1.1 * u2.1 + u1.2 * u2.2) * u1.2 := by rw [hstd0]; ring
  obtain ⟨f, hf_eq⟩ := hex_f
  -- Strict spacelikeness `0 < g(wVec S p, wVec S p)` via perpendicular projection off `timeOrient` along `ellVec`
  have hw_pos : 0 < S.g.form p (wVec S p) (wVec S p) := by
    let τ := S.timeOrient.field p
    let ℓ := ellVec S p
    let a : ℝ := S.g.form p τ (wVec S p) / S.g.form p τ ℓ
    let z : TangentSpace IC₅ p := wVec S p - a • ℓ
    have hτz : S.g.form p τ z = 0 := by
      dsimp [z, a]
      rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hτℓ_neg.ne]
      ring
    have hwℓ : S.g.form p (wVec S p) ℓ = 0 := by
      rw [S.g.symmetric]
      dsimp [ℓ]; unfold ellVec
      rw [map_sum, FunLike.coe_sum, Finset.sum_apply]
      exact Finset.sum_eq_zero fun r _ => by
        rw [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, wVec_orth_killing S hp r, mul_zero]
    have hz_ne : z ≠ 0 := by
      intro hz0
      have hw_col : wVec S p = a • ℓ := sub_eq_zero.mp hz0
      obtain ⟨uY, huY⟩ := (mfderiv_projReg_ker_and_surj S hp).1 (vecY S b)
      have h1 : S.g.form p (wVec S p) uY = muB S b (vecY S b) := by
        rw [form_wVec]; dsimp [muPull]; rw [huY]
      have h2 : S.g.form p (wVec S p) uY = 0 := by
        rw [hw_col, map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
        have hℓu : S.g.form p ℓ uY = 0 := by
          dsimp [ℓ]
          rw [← hnu_eq uY, ← nuB_projReg S hp uY, huY, ← areaBReg_areaDualVec S (nuB S) b]
          exact areaBReg_self S b (vecY S b)
        rw [hℓu, mul_zero]
      linarith
    have hz_pos := ObserverFrame.positive_perpendicular S.g (S.timeOrient.timelike p) hz_ne hτz
    have hz_eq : S.g.form p z z = S.g.form p (wVec S p) (wVec S p) := by
      dsimp [z]
      simp only [map_sub, _root_.sub_apply, map_smul, _root_.smul_apply, smul_eq_mul]
      have hℓw : S.g.form p ℓ (wVec S p) = 0 := by rw [S.g.symmetric]; exact hwℓ
      have hℓ0 : S.g.form p ℓ ℓ = 0 := hℓ_null
      rw [hwℓ, hℓw, hℓ0]; ring
    linarith
  have hf_pos : 0 < f := by
    have h1 : S.g.form p (wVec S p) (wVec S p) = f * muB S b (vecY S b) := by
      rw [form_wVec]; dsimp [muPull]
      rw [← vecY'_projReg S hp, hf_eq, map_smul, smul_eq_mul]
    nlinarith
  have hvℓ_neg : S.g.form p (ellVec S p) v < 0 := by
    rw [S.g.symmetric]
    have hℓ_fc : S.g.FutureCausalAt (S.timeOrient.field p) (ellVec S p) :=
      ⟨hℓ_null.le, hτℓ_neg.le⟩
    exact S.g.pair_neg_of_future (S.timeOrient.timelike p) hv_tl hv_fut hℓ_fc hℓ_ne
  rw [hf_eq, map_smul, _root_.smul_apply, smul_eq_mul,
      vecY, areaBReg_areaDualVec, nuB_projReg S hp, hnu_eq]
  exact mul_neg_of_pos_of_neg hf_pos hvℓ_neg

/-- Pure real-analysis local Grönwall uniqueness for `f' = α * f` with bounded `|α| ≤ M`. -/
private theorem eq_zero_of_hasDerivAt_linear_bound {f α : ℝ → ℝ} {t_star δ M : ℝ}
    (hδ : 0 < δ) (hf0 : f t_star = 0)
    (hbd : ∀ t ∈ Set.Icc (t_star - δ) (t_star + δ), |α t| ≤ M)
    (hode : ∀ t ∈ Set.Icc (t_star - δ) (t_star + δ), HasDerivAt f (α t * f t) t) :
    ∀ t ∈ Set.Ioo (t_star - δ) (t_star + δ), f t = 0 := by
  have hgron : ∀ (sgn : ℝ), (sgn = 1 ∨ sgn = -1) →
      ∀ s ∈ Set.Icc (0 : ℝ) δ, f (t_star + sgn * s) = 0 := by
    intro sgn hsgn
    let C_g : ℝ := 2 * M + 1
    let G_fn : ℝ → ℝ := fun s => Real.exp (- C_g * s) * (f (t_star + sgn * s)) ^ 2
    have hG_hd : ∀ s ∈ Set.Icc (0 : ℝ) δ,
        ∃ d : ℝ, d ≤ 0 ∧ HasDerivAt G_fn d s := by
      intro s hs
      have hts_mem : t_star + sgn * s ∈ Set.Icc (t_star - δ) (t_star + δ) := by
        rcases hsgn with rfl | rfl <;> exact ⟨by linarith [hs.1, hs.2], by linarith [hs.1, hs.2]⟩
      have hlin : HasDerivAt (fun r : ℝ => t_star + sgn * r) sgn s := by
        simpa only [mul_one] using ((hasDerivAt_id' s).const_mul sgn).const_add t_star
      have hf_s : HasDerivAt (fun r => f (t_star + sgn * r))
          (sgn * (α (t_star + sgn * s) * f (t_star + sgn * s))) s := by
        have hc := HasDerivAt.scomp s (hode (t_star + sgn * s) hts_mem) hlin
        simpa only [Function.comp_def, smul_eq_mul] using hc
      have hfsq : HasDerivAt (fun r => (f (t_star + sgn * r)) ^ 2)
          (2 * f (t_star + sgn * s) * (sgn * (α (t_star + sgn * s) * f (t_star + sgn * s)))) s := by
        convert hf_s.pow 2 using 1; ring
      have hexp_s : HasDerivAt (fun r => Real.exp (- C_g * r))
          (- C_g * Real.exp (- C_g * s)) s := by
        have hl2 : HasDerivAt (fun r : ℝ => - C_g * r) (- C_g) s := by
          simpa only [mul_one] using (hasDerivAt_id' s).const_mul (- C_g)
        convert hl2.exp using 1; ring
      have hprod := hexp_s.mul hfsq
      refine ⟨_, ?_, hprod⟩
      have hexp_pos : 0 < Real.exp (- C_g * s) := Real.exp_pos _
      have habs_α : |α (t_star + sgn * s)| ≤ M := hbd _ hts_mem
      have hsgn_abs : |sgn| = 1 := by rcases hsgn with rfl | rfl <;> simp
      have hprod_le : 2 * f (t_star + sgn * s) *
          (sgn * (α (t_star + sgn * s) * f (t_star + sgn * s))) ≤
          2 * M * (f (t_star + sgn * s)) ^ 2 := by
        have h1 : 2 * f (t_star + sgn * s) *
            (sgn * (α (t_star + sgn * s) * f (t_star + sgn * s))) ≤
            |2 * f (t_star + sgn * s) *
              (sgn * (α (t_star + sgn * s) * f (t_star + sgn * s)))| := le_abs_self _
        have h2 : |2 * f (t_star + sgn * s) *
            (sgn * (α (t_star + sgn * s) * f (t_star + sgn * s)))| =
            2 * |α (t_star + sgn * s)| * (f (t_star + sgn * s)) ^ 2 := by
          rw [abs_mul, abs_mul, abs_mul, abs_mul, hsgn_abs,
              abs_of_pos (by norm_num : (0 : ℝ) < 2), one_mul, ← sq_abs]
          ring
        have h3 : 2 * |α (t_star + sgn * s)| * (f (t_star + sgn * s)) ^ 2 ≤
            2 * M * (f (t_star + sgn * s)) ^ 2 := by
          nlinarith [sq_nonneg (f (t_star + sgn * s))]
        linarith
      have hinner_le : (- C_g * Real.exp (- C_g * s)) * (f (t_star + sgn * s)) ^ 2 +
          Real.exp (- C_g * s) *
            (2 * f (t_star + sgn * s) * (sgn * (α (t_star + sgn * s) * f (t_star + sgn * s)))) ≤ 0 := by
        have hfac : (- C_g * Real.exp (- C_g * s)) * (f (t_star + sgn * s)) ^ 2 +
            Real.exp (- C_g * s) *
              (2 * f (t_star + sgn * s) * (sgn * (α (t_star + sgn * s) * f (t_star + sgn * s)))) =
            Real.exp (- C_g * s) *
              (2 * f (t_star + sgn * s) * (sgn * (α (t_star + sgn * s) * f (t_star + sgn * s))) -
                (2 * M + 1) * (f (t_star + sgn * s)) ^ 2) := by
          dsimp [C_g]; ring
        rw [hfac]
        exact mul_nonpos_of_nonneg_of_nonpos hexp_pos.le (by nlinarith [sq_nonneg (f (t_star + sgn * s))])
      exact hinner_le
    have hG_cont : ContinuousOn G_fn (Set.Icc (0 : ℝ) δ) :=
      fun s hs => (hG_hd s hs).choose_spec.2.continuousAt.continuousWithinAt
    have hanti : AntitoneOn G_fn (Set.Icc (0 : ℝ) δ) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc 0 δ) hG_cont ?_ ?_
      · intro s hs
        exact (hG_hd s (interior_subset hs)).choose_spec.2.differentiableAt.differentiableWithinAt
      · intro s hs
        obtain ⟨d, hd_le, hhd⟩ := hG_hd s (interior_subset hs)
        rwa [hhd.deriv]
    intro s hs
    have hle0 : G_fn s ≤ G_fn 0 := hanti ⟨le_rfl, hδ.le⟩ hs hs.1
    have hG0 : G_fn 0 = 0 := by simp [G_fn, hf0]
    rw [hG0] at hle0
    have hG_nn : 0 ≤ G_fn s := mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
    have hGs0 : G_fn s = 0 := le_antisymm hle0 hG_nn
    have hsq0 : (f (t_star + sgn * s)) ^ 2 = 0 :=
      (mul_eq_zero.mp hGs0).resolve_left (Real.exp_pos _).ne'
    exact sq_eq_zero_iff.mp hsq0
  intro t ht_ioo
  by_cases hge : t_star ≤ t
  · have := hgron 1 (Or.inl rfl) (t - t_star) ⟨by linarith, by linarith [ht_ioo.2]⟩
    simpa using this
  · have := hgron (-1) (Or.inr rfl) (t_star - t) ⟨by linarith, by linarith [ht_ioo.1]⟩
    simpa [sub_eq_add_neg] using this

/-- Flow invariance of `zeroSetB S` under `fundamental_theorem_on_flows (vecY'_contMDiff S)`:
along every integral curve of `vecY' S`, `(gramOnB S (γ t)).det` satisfies a homogeneous linear
ODE `f'(t) = α(t) * f(t)` with locally bounded `α`, so `f(0) = 0 ⇒ f ≡ 0`. -/
theorem zeroSetB_invariant_vecY' (S : SmoothVacuumBlackHoleExterior) :
    ∀ b₁ ∈ zeroSetB S, ∀ t : ℝ,
      (t, b₁) ∈ (fundamental_theorem_on_flows (vecY'_contMDiff S)).domain →
      (fundamental_theorem_on_flows (vecY'_contMDiff S)).flow t b₁ ∈ zeroSetB S := by
  intro b₁ hb₁
  set F := fundamental_theorem_on_flows (vecY'_contMDiff S)
  obtain ⟨D_M, hcM, htM⟩ := AtlasConnection.existsCompatibleTorsionFree S.g.toPseudoRiemannianMetric
  let J : Set ℝ := {t : ℝ | (t, b₁) ∈ F.domain}
  have hJ_open : IsOpen J := F.open_domain.preimage (continuous_id.prodMk continuous_const)
  have hJ_ord : J.OrdConnected := F.interval b₁
  have h0_J : (0 : ℝ) ∈ J := F.zero_mem b₁
  let γ : ℝ → BReg S := fun t => F.flow t b₁
  have hγ_sm : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, Plane) ∞ γ J :=
    F.smooth.comp (contMDiff_id.prodMk contMDiff_const).contMDiffOn (fun _ ht => ht)
  let f : ℝ → ℝ := fun t => (gramOnB S (γ t)).det
  have hf0 : f 0 = 0 := by
    change (gramOnB S (F.flow 0 b₁)).det = 0
    rw [F.initial b₁]; exact hb₁
  -- Derivative of `S.killingGram · i l` along any Killing field is `0`
  have hmv_gram_killing : ∀ {p : S.M} (r i l : Fin 3),
      mvfderiv IC₅ (fun q => S.killingGram q i l) p (killingFieldM S r p) = 0 := by
    intro p r i l
    have hmd : MDifferentiableAt IC₅ 𝓘(ℝ, ℝ) (fun q => S.killingGram q i l) p :=
      (killingGram_entry_contMDiffAt S p i l).mdifferentiableAt (by simp)
    fin_cases r
    · change fromTS _ (mfderiv IC₅ 𝓘(ℝ, ℝ) (fun q => S.killingGram q i l) p (S.T p)) = 0
      rw [S.T_gen p]
      have horb_md : MDifferentiableAt 𝓘(ℝ, ℝ) IC₅ (fun s => S.stationFlow s p) 0 :=
        (S.station_smooth.comp (contMDiff_id.prodMk contMDiff_const)).mdifferentiable (by simp) 0
      have hc := mfderiv_comp_apply (g := fun q => S.killingGram q i l)
        (f := fun s => S.stationFlow s p) (0 : ℝ) (by simpa [S.station_zero] using hmd) horb_md (1 : ℝ)
      have h0 : S.stationFlow 0 p = p := S.station_zero p
      have haux : ∀ {q : S.M} (hq : q = p),
          fromTS _ (mfderiv IC₅ 𝓘(ℝ, ℝ) (fun x => S.killingGram x i l) q
            (mfderiv 𝓘(ℝ, ℝ) IC₅ (fun s => S.stationFlow s p) 0 (1 : ℝ))) =
          fromTS _ (mfderiv IC₅ 𝓘(ℝ, ℝ) (fun x => S.killingGram x i l) p
            (mfderiv 𝓘(ℝ, ℝ) IC₅ (fun s => S.stationFlow s p) 0 (1 : ℝ))) := by
        rintro _ rfl; rfl
      rw [← haux h0, ← hc]
      have heq : ((fun q => S.killingGram q i l) ∘ fun s => S.stationFlow s p) =
          fun _ => S.killingGram p i l := by
        funext s
        simpa [S.axial_zero] using congrFun (congrFun (killingGram_station_axial S s 0 0 p) i) l
      rw [heq]; simp
    · change fromTS _ (mfderiv IC₅ 𝓘(ℝ, ℝ) (fun q => S.killingGram q i l) p (S.Φ₁ p)) = 0
      rw [S.Φ₁_gen p]
      have horb_md : MDifferentiableAt 𝓘(ℝ, ℝ) IC₅ (fun θ => S.axialFlow θ 0 p) 0 :=
        (S.axial_smooth.comp ((contMDiff_id.prodMk contMDiff_const).prodMk contMDiff_const)).mdifferentiable
          (by simp) 0
      have hc := mfderiv_comp_apply (g := fun q => S.killingGram q i l)
        (f := fun θ => S.axialFlow θ 0 p) (0 : ℝ) (by simpa [S.axial_zero] using hmd) horb_md (1 : ℝ)
      have h0 : S.axialFlow 0 0 p = p := S.axial_zero p
      have haux : ∀ {q : S.M} (hq : q = p),
          fromTS _ (mfderiv IC₅ 𝓘(ℝ, ℝ) (fun x => S.killingGram x i l) q
            (mfderiv 𝓘(ℝ, ℝ) IC₅ (fun θ => S.axialFlow θ 0 p) 0 (1 : ℝ))) =
          fromTS _ (mfderiv IC₅ 𝓘(ℝ, ℝ) (fun x => S.killingGram x i l) p
            (mfderiv 𝓘(ℝ, ℝ) IC₅ (fun θ => S.axialFlow θ 0 p) 0 (1 : ℝ))) := by
        rintro _ rfl; rfl
      rw [← haux h0, ← hc]
      have heq : ((fun q => S.killingGram q i l) ∘ fun θ => S.axialFlow θ 0 p) =
          fun _ => S.killingGram p i l := by
        funext θ
        simpa [S.station_zero] using congrFun (congrFun (killingGram_station_axial S 0 θ 0 p) i) l
      rw [heq]; simp
    · change fromTS _ (mfderiv IC₅ 𝓘(ℝ, ℝ) (fun q => S.killingGram q i l) p (S.Φ₂ p)) = 0
      rw [S.Φ₂_gen p]
      have horb_md : MDifferentiableAt 𝓘(ℝ, ℝ) IC₅ (fun θ => S.axialFlow 0 θ p) 0 :=
        (S.axial_smooth.comp ((contMDiff_const.prodMk contMDiff_id).prodMk contMDiff_const)).mdifferentiable
          (by simp) 0
      have hc := mfderiv_comp_apply (g := fun q => S.killingGram q i l)
        (f := fun θ => S.axialFlow 0 θ p) (0 : ℝ) (by simpa [S.axial_zero] using hmd) horb_md (1 : ℝ)
      have h0 : S.axialFlow 0 0 p = p := S.axial_zero p
      have haux : ∀ {q : S.M} (hq : q = p),
          fromTS _ (mfderiv IC₅ 𝓘(ℝ, ℝ) (fun x => S.killingGram x i l) q
            (mfderiv 𝓘(ℝ, ℝ) IC₅ (fun θ => S.axialFlow 0 θ p) 0 (1 : ℝ))) =
          fromTS _ (mfderiv IC₅ 𝓘(ℝ, ℝ) (fun x => S.killingGram x i l) p
            (mfderiv 𝓘(ℝ, ℝ) IC₅ (fun θ => S.axialFlow 0 θ p) 0 (1 : ℝ))) := by
        rintro _ rfl; rfl
      rw [← haux h0, ← hc]
      have heq : ((fun q => S.killingGram q i l) ∘ fun θ => S.axialFlow 0 θ p) =
          fun _ => S.killingGram p i l := by
        funext θ
        simpa [S.station_zero] using congrFun (congrFun (killingGram_station_axial S 0 0 θ p) i) l
      rw [heq]; simp
  -- Clopen argument on the connected subtype `J`
  let K_sub : Set J := {x : J | f x.1 = 0}
  have hK_closed : IsClosed K_sub := by
    have hγ_c : Continuous (fun x : J => γ x.1) :=
      hγ_sm.continuousOn.comp_continuous continuous_subtype_val fun x => x.2
    exact (isClosed_zeroSetB S).preimage hγ_c
  have hK_open : IsOpen K_sub := by
    rw [isOpen_iff_forall_mem_open]
    rintro ⟨t_star, ht_star⟩ hft_star
    change f t_star = 0 at hft_star
    let b_star := γ t_star
    let C_star := (bregChart b_star).2
    have hb_star_src : b_star ∈ C_star.posChart.source := bregChart_mem_posChart_source b_star
    let σ_star := bregSection S b_star
    have hp_star_reg : σ_star b_star ∈ regularExterior S :=
      (bregSection_spec S b_star hb_star_src).1
    obtain ⟨U₀, e, hU₀_open, hp_star_U₀, hU₀_reg, he_sm, hdual⟩ :=
      exists_local_dual_killing_fields S hp_star_reg
    let p_lift : ℝ → S.M := σ_star ∘ γ
    have hp_lift_at : ContMDiffAt 𝓘(ℝ, ℝ) IC₅ ∞ p_lift t_star :=
      ((bregSection_contMDiffOn S b_star).contMDiffAt
        (C_star.posChart.open_source.mem_nhds hb_star_src)).comp t_star
        (hγ_sm.contMDiffAt (hJ_open.mem_nhds ht_star))
    have hnhds_t : {t : ℝ | t ∈ J ∧ γ t ∈ C_star.posChart.source ∧ p_lift t ∈ U₀} ∈ 𝓝 t_star :=
      Filter.inter_mem (hJ_open.mem_nhds ht_star)
        (Filter.inter_mem
          ((hγ_sm.contMDiffAt (hJ_open.mem_nhds ht_star)).continuousAt.preimage_mem_nhds
            (C_star.posChart.open_source.mem_nhds hb_star_src))
          (hp_lift_at.continuousAt.preimage_mem_nhds (hU₀_open.mem_nhds hp_star_U₀)))
    obtain ⟨ρ_t, hρ_pos, hball_sub⟩ := Metric.mem_nhds_iff.mp hnhds_t
    let δ : ℝ := ρ_t / 2
    have hδ_pos : 0 < δ := half_pos hρ_pos
    have hsub_ρ : ∀ t : ℝ, |t - t_star| < ρ_t →
        t ∈ J ∧ γ t ∈ C_star.posChart.source ∧ p_lift t ∈ U₀ := by
      intro t ht
      apply hball_sub
      rwa [Metric.mem_ball, Real.dist_eq]
    have hsub_δ : ∀ t ∈ Set.Icc (t_star - δ) (t_star + δ), |t - t_star| < ρ_t := by
      intro t ht; rw [abs_lt]; dsimp [δ] at ht; constructor <;> linarith [ht.1, ht.2]
    -- Smoothness of the trace coefficient `α_M q = -2 * ∑ a, g(D_M K_a q (e a q), wVec S q)` on `U₀`
    let α_M : S.M → ℝ := fun q =>
      -2 * ∑ a : Fin 3, S.g.form q (D_M (killingFieldM S a) q (e a q)) (wVec S q)
    have hα_M_cont : ContinuousOn α_M U₀ := by
      intro q₀ hq₀
      have hDM_sm := S.g.toPseudoRiemannianMetric.compatible_torsionFree_smooth D_M hcM htM U₀ hU₀_open
      have hsum_at : ContMDiffAt IC₅ 𝓘(ℝ, ℝ) ∞
          (fun q => ∑ a : Fin 3, S.g.form q (D_M (killingFieldM S a) q (e a q)) (wVec S q)) q₀ := by
        refine contMDiffAt_real_sum Finset.univ fun a _ => ?_
        have hDK_at := (hDM_sm.contMDiff (killingFieldM_smooth S a).contMDiffOn).contMDiffAt
          (hU₀_open.mem_nhds hq₀)
        have he_at := (he_sm a).contMDiffAt (hU₀_open.mem_nhds hq₀)
        have hw_at := (wVec_smoothOn S).contMDiffAt ((isOpen_regularExterior S).mem_nhds (hU₀_reg hq₀))
        exact (Bundle.contMDiffAt_section q₀).mp
          ((S.g.smooth_form q₀).clm_bundle_apply₂ (hDK_at.clm_bundle_apply he_at) hw_at)
      exact (contMDiffAt_real_mul contMDiffAt_const hsum_at).continuousAt.continuousWithinAt
    let α : ℝ → ℝ := α_M ∘ p_lift
    have hα_cont_Icc : ContinuousOn α (Set.Icc (t_star - δ) (t_star + δ)) := by
      have hpl_c : ContinuousOn p_lift (Set.Icc (t_star - δ) (t_star + δ)) := by
        intro t ht
        obtain ⟨htJ, hγs, _⟩ := hsub_ρ t (hsub_δ t ht)
        exact (((bregSection_contMDiffOn S b_star).contMDiffAt
          (C_star.posChart.open_source.mem_nhds hγs)).comp t
          (hγ_sm.contMDiffAt (hJ_open.mem_nhds htJ))).continuousAt.continuousWithinAt
      exact hα_M_cont.comp hpl_c fun t ht => (hsub_ρ t (hsub_δ t ht)).2.2
    have hne_Icc : (Set.Icc (t_star - δ) (t_star + δ)).Nonempty :=
      ⟨t_star, ⟨by linarith, by linarith⟩⟩
    obtain ⟨t_max, _, hmax_α⟩ := isCompact_Icc.exists_isMaxOn hne_Icc hα_cont_Icc.norm
    let M : ℝ := max 1 ‖α t_max‖
    have hα_bd : ∀ t ∈ Set.Icc (t_star - δ) (t_star + δ), |α t| ≤ M := by
      intro t ht
      have h1 : ‖α t‖ ≤ ‖α t_max‖ := hmax_α ht
      rw [Real.norm_eq_abs] at h1
      exact le_trans h1 (le_max_right _ _)
    -- Pointwise ODE `HasDerivAt f (α t * f t) t` on `|t - t_star| < ρ_t`
    have hf_ode : ∀ t : ℝ, |t - t_star| < ρ_t → HasDerivAt f (α t * f t) t := by
      intro t ht_lt
      obtain ⟨htJ, hγs, hpl_U₀⟩ := hsub_ρ t ht_lt
      have hpl_reg : p_lift t ∈ regularExterior S := hU₀_reg hpl_U₀
      have hev_f : f =ᶠ[𝓝 t] fun s => (S.killingGram (p_lift s)).det := by
        have ho_ball : IsOpen {s : ℝ | |s - t_star| < ρ_t} :=
          isOpen_lt (continuous_id.sub continuous_const).abs continuous_const
        filter_upwards [ho_ball.mem_nhds ht_lt] with s hs
        obtain ⟨_, hγs', hpls_U₀⟩ := hsub_ρ s hs
        dsimp [f, p_lift, σ_star]
        conv_lhs => rw [← (bregSection_spec S b_star hγs').2]
        exact congrArg Matrix.det (gramOnB_eq S (hU₀_reg hpls_U₀))
      have hpl_at : ContMDiffAt 𝓘(ℝ, ℝ) IC₅ ∞ p_lift t :=
        ((bregSection_contMDiffOn S b_star).contMDiffAt
          (C_star.posChart.open_source.mem_nhds hγs)).comp t
          (hγ_sm.contMDiffAt (hJ_open.mem_nhds htJ))
      let v_t : TangentSpace IC₅ (p_lift t) := mfderiv 𝓘(ℝ, ℝ) IC₅ p_lift t (1 : ℝ)
      -- Show `v_t - wVec S (p_lift t) ∈ span {K_0, K_1, K_2}`
      have hγ_vel : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Plane) γ t (1 : ℝ) = vecY' S (γ t) := by
        have hint := (F.integral b₁ t htJ).hasMFDerivAt (hJ_open.mem_nhds htJ)
        have hm := hint.mfderiv
        change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Plane) (fun s => F.flow s b₁) t (1 : ℝ) = vecY' S (γ t)
        rw [hm]
        exact one_smul ℝ _
      have hev_pr_pl : (projReg S ∘ p_lift) =ᶠ[𝓝 t] γ := by
        have ho_ball : IsOpen {s : ℝ | |s - t_star| < ρ_t} :=
          isOpen_lt (continuous_id.sub continuous_const).abs continuous_const
        filter_upwards [ho_ball.mem_nhds ht_lt] with s hs
        exact (bregSection_spec S b_star (hsub_ρ s hs).2.1).2
      have hproj_pl_t : projReg S (p_lift t) = γ t := (bregSection_spec S b_star hγs).2
      have hdiff_ker : mfderiv IC₅ 𝓘(ℝ, Plane) (projReg S) (p_lift t)
          (v_t - wVec S (p_lift t)) = 0 := by
        rw [map_sub, ← vecY'_projReg S hpl_reg]
        have hc := mfderiv_comp_apply t
          (((projReg_smooth S).contMDiffAt ((isOpen_regularExterior S).mem_nhds hpl_reg)).mdifferentiableAt (by simp))
          (hpl_at.mdifferentiableAt (by simp)) (1 : ℝ)
        rw [hev_pr_pl.mfderiv_eq] at hc
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe] at hc
        change mfderiv IC₅ 𝓘(ℝ, Plane) (projReg S) (p_lift t) (mfderiv 𝓘(ℝ, ℝ) IC₅ p_lift t (1 : ℝ)) -
            vecY' S (projReg S (p_lift t)) = 0
        rw [← hc, hγ_vel]
        have htr : ∀ {x : BReg S} (hx : projReg S (p_lift t) = x),
            (tangentSpaceCast 𝓘(ℝ, Plane) x (projReg S (p_lift t))) (vecY' S x) -
              vecY' S (projReg S (p_lift t)) = 0 := by
          rintro _ rfl; exact sub_self _
        exact htr hproj_pl_t
      obtain ⟨c_k, hspan_k⟩ := (mfderiv_projReg_ker_and_surj S hpl_reg).2 _ |>.mp hdiff_ker
      let A_t : Matrix (Fin 3) (Fin 3) ℝ :=
        Matrix.of fun a b =>
          S.g.form (p_lift t) (D_M (killingFieldM S a) (p_lift t) (e b (p_lift t))) (wVec S (p_lift t))
      have hentry_hd : ∀ i l : Fin 3,
          HasDerivAt (fun s => S.killingGram (p_lift s) i l)
            (-(A_t * S.killingGram (p_lift t) + S.killingGram (p_lift t) * A_tᵀ) i l) t := by
        intro i l
        let g_il : ℝ → ℝ := (fun q => S.killingGram q i l) ∘ p_lift
        have hg_at : ContMDiffAt IC₅ 𝓘(ℝ, ℝ) ∞ (fun q => S.killingGram q i l) (p_lift t) :=
          killingGram_entry_contMDiffAt S (p_lift t) i l
        have hcomp_at : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ g_il t := hg_at.comp t hpl_at
        have hhd : HasDerivAt g_il (deriv g_il t) t :=
          ((contMDiffAt_iff_contDiffAt.mp hcomp_at).differentiableAt (by simp)).hasDerivAt
        refine hhd.congr_deriv ?_
        have h1 : deriv g_il t =
            mvfderiv IC₅ (fun q => S.killingGram q i l) (p_lift t) v_t := by
          have hmc := mfderiv_comp_apply (g := fun q => S.killingGram q i l) (f := p_lift) t
            (hg_at.mdifferentiableAt (by simp)) (hpl_at.mdifferentiableAt (by simp)) (1 : ℝ)
          change deriv g_il t =
            fromTS _ (mfderiv IC₅ 𝓘(ℝ, ℝ) (fun q => S.killingGram q i l) (p_lift t)
              (mfderiv 𝓘(ℝ, ℝ) IC₅ p_lift t (1 : ℝ)))
          rw [← hmc, mfderiv_eq_fderiv]
          change deriv g_il t = fderiv ℝ g_il t (1 : ℝ)
          rw [hhd.hasFDerivAt.fderiv]
          simp [ContinuousLinearMap.toSpanSingleton_apply]
        have h2 : mvfderiv IC₅ (fun q => S.killingGram q i l) (p_lift t) v_t =
            mvfderiv IC₅ (fun q => S.killingGram q i l) (p_lift t) (wVec S (p_lift t)) := by
          rw [← sub_eq_zero, ← map_sub, hspan_k, map_sum]
          exact Finset.sum_eq_zero fun r _ => by rw [map_smul, hmv_gram_killing r i l, smul_zero]
        have h3 := mvfderiv_killingGram_orth S D_M hcM htM hpl_reg
          (fun s => e s (p_lift t)) (hdual (p_lift t) hpl_U₀)
          (fun r => wVec_orth_killing S hpl_reg r) i l
        exact h1.trans (h2.trans h3)
      have hdet_hd := hasDerivAt_det_fin3_of_symm_mul (fun s => S.killingGram (p_lift s)) A_t hentry_hd
      have hα_eq : -2 * (A_t 0 0 + A_t 1 1 + A_t 2 2) = α t := by
        dsimp [α, α_M, A_t]; simp [Fin.sum_univ_three]
      rw [hα_eq] at hdet_hd
      have hft_eq : (S.killingGram (p_lift t)).det = f t := hev_f.self_of_nhds.symm
      rw [hft_eq] at hdet_hd
      exact hdet_hd.congr_of_eventuallyEq hev_f
    refine ⟨Subtype.val ⁻¹' Set.Ioo (t_star - δ) (t_star + δ), ?_,
      isOpen_Ioo.preimage continuous_subtype_val, ⟨by linarith, by linarith⟩⟩
    rintro ⟨t, htJ⟩ ht_ioo
    exact eq_zero_of_hasDerivAt_linear_bound hδ_pos hft_star hα_bd
      (fun s hs => hf_ode s (hsub_δ s hs)) t ht_ioo
  have : PreconnectedSpace J := isPreconnected_iff_preconnectedSpace.mp hJ_ord.isPreconnected
  have hK_ne : K_sub.Nonempty := ⟨⟨0, h0_J⟩, hf0⟩
  have hK_univ : K_sub = Set.univ := IsClopen.eq_univ ⟨hK_closed, hK_open⟩ hK_ne
  intro t ht
  have hmem : (⟨t, ht⟩ : J) ∈ K_sub := hK_univ ▸ Set.mem_univ _
  exact hmem

end QuotientNullFlow

end

end TruthMines.Results.VacuumBlackLensNonexistence.Reduction.OrbitManifold
