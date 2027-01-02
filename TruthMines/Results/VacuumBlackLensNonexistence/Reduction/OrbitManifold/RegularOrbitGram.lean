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

/-! ## Section 4: Smooth Axis-Avoiding Future-Timelike Crossing Curves & Theorem B -/

section CrossingCurveAndTheoremB

/-- Nonnegativity of `deriv Real.smoothTransition` everywhere on `ℝ`. -/
private theorem deriv_smoothTransition_nonneg (x : ℝ) :
    0 ≤ deriv Real.smoothTransition x := by
  by_contra hlt; push Not at hlt
  set d := deriv Real.smoothTransition x
  have hd_lt : d < 0 := hlt
  have hd_cont : Continuous (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl
  have hnhds : {y : ℝ | deriv Real.smoothTransition y < d / 2} ∈ 𝓝 x :=
    hd_cont.continuousAt.preimage_mem_nhds (isOpen_Iio.mem_nhds (show d < d / 2 by linarith))
  obtain ⟨ρ, hρ_pos, hball⟩ := Metric.mem_nhds_iff.mp hnhds
  let δ := ρ / 2
  have hδ_pos : 0 < δ := half_pos hρ_pos
  let g : ℝ → ℝ := fun y => Real.smoothTransition y - (d / 2) * (y - x)
  have hg_hd : ∀ y : ℝ, HasDerivAt g (deriv Real.smoothTransition y - d / 2) y := fun y => by
    have h1 := ((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp) y).hasDerivAt
    have h2 : HasDerivAt (fun z => (d / 2) * (z - x)) (d / 2) y := by
      simpa only [mul_one] using ((hasDerivAt_id' y).sub_const x).const_mul (d / 2)
    exact h1.sub h2
  have hanti : AntitoneOn g (Set.Icc x (x + δ)) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc x (x + δ))
      (fun y _ => (hg_hd y).continuousAt.continuousWithinAt)
      (fun y _ => (hg_hd y).differentiableAt.differentiableWithinAt) ?_
    intro y hy
    have hy_icc : y ∈ Set.Icc x (x + δ) := interior_subset hy
    have hy_b : y ∈ Metric.ball x ρ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by dsimp [δ] at hy_icc; linarith [hy_icc.1], by dsimp [δ] at hy_icc; linarith [hy_icc.2]⟩
    have hlt_y : deriv Real.smoothTransition y < d / 2 := hball hy_b
    rw [(hg_hd y).deriv]; linarith
  have hle := hanti ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith)
  have hmono := Real.smoothTransition.monotone (by linarith : x ≤ x + δ)
  dsimp [g] at hle
  nlinarith

private def cornerRampA (u : ℝ) : ℝ := u * Real.smoothTransition u

/-- `C^∞` corner-rounding ramp: vanishes on `(-∞, -1/2]`, equals `u` on `[3/2, ∞)`, maps `[-2, 2]`
into `[0, 2]`, and satisfies `0 ≤ deriv cornerRamp u` and
`(1/2) * Real.smoothTransition (1/2) ≤ deriv cornerRamp (-u) + deriv cornerRamp u` everywhere. -/
private def cornerRamp (u : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (cornerRampA (u + 1 / 2) + cornerRampA (u - 1 / 2))

private theorem cornerRamp_contDiff : ContDiff ℝ ∞ cornerRamp := by
  have hA : ContDiff ℝ ∞ cornerRampA :=
    contDiff_id.mul Real.smoothTransition.contDiff
  exact contDiff_const.mul
    ((hA.comp (contDiff_id.add contDiff_const)).add
      (hA.comp (contDiff_id.sub contDiff_const)))

private theorem cornerRamp_of_le {u : ℝ} (hu : u ≤ -1 / 2) : cornerRamp u = 0 := by
  unfold cornerRamp cornerRampA
  rw [Real.smoothTransition.zero_of_nonpos (by linarith),
      Real.smoothTransition.zero_of_nonpos (by linarith)]
  ring

private theorem cornerRamp_of_ge {u : ℝ} (hu : 3 / 2 ≤ u) : cornerRamp u = u := by
  unfold cornerRamp cornerRampA
  rw [Real.smoothTransition.one_of_one_le (by linarith),
      Real.smoothTransition.one_of_one_le (by linarith)]
  ring

private theorem cornerRamp_bounds_two {u : ℝ} (hu : u ≤ 2) :
    0 ≤ cornerRamp u ∧ cornerRamp u ≤ 2 := by
  have hA_nn : ∀ w : ℝ, 0 ≤ cornerRampA w := fun w => by
    unfold cornerRampA
    by_cases hw : w ≤ 0
    · rw [Real.smoothTransition.zero_of_nonpos hw, mul_zero]
    · exact mul_nonneg (not_le.mp hw).le (Real.smoothTransition.nonneg w)
  have hA_le : ∀ w : ℝ, cornerRampA w ≤ max 0 w := fun w => by
    unfold cornerRampA
    by_cases hw : w ≤ 0
    · rw [Real.smoothTransition.zero_of_nonpos hw, mul_zero]; exact le_max_left 0 w
    · have hw_pos : 0 < w := not_le.mp hw
      have h1 : w * Real.smoothTransition w ≤ w * 1 :=
        mul_le_mul_of_nonneg_left (Real.smoothTransition.le_one w) hw_pos.le
      exact le_trans (by linarith) (le_max_right 0 w)
  refine ⟨by unfold cornerRamp; exact mul_nonneg (by norm_num) (add_nonneg (hA_nn _) (hA_nn _)), ?_⟩
  unfold cornerRamp
  have h1 := hA_le (u + 1 / 2)
  have h2 := hA_le (u - 1 / 2)
  by_cases hc1 : u + 1 / 2 ≤ 0
  · rw [max_eq_left hc1] at h1
    rw [max_eq_left (by linarith)] at h2
    linarith
  · rw [max_eq_right (not_le.mp hc1).le] at h1
    by_cases hc2 : u - 1 / 2 ≤ 0
    · rw [max_eq_left hc2] at h2; linarith
    · rw [max_eq_right (not_le.mp hc2).le] at h2; linarith

private theorem deriv_cornerRamp_bounds (u : ℝ) :
    0 ≤ deriv cornerRamp u ∧
      (1 / 2 : ℝ) * Real.smoothTransition (1 / 2) ≤
        deriv cornerRamp (-u) + deriv cornerRamp u := by
  have hA_hd : ∀ w : ℝ, HasDerivAt cornerRampA
      (Real.smoothTransition w + w * deriv Real.smoothTransition w) w := fun w => by
    unfold cornerRampA
    convert (hasDerivAt_id' w).mul
      (((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp) w).hasDerivAt) using 1
    ring
  have hA_ge : ∀ w : ℝ, Real.smoothTransition w ≤
      Real.smoothTransition w + w * deriv Real.smoothTransition w := fun w => by
    by_cases hw : 0 ≤ w
    · have : 0 ≤ w * deriv Real.smoothTransition w :=
        mul_nonneg hw (deriv_smoothTransition_nonneg w)
      linarith
    · have hw_lt : w < 0 := not_le.mp hw
      have hev : Real.smoothTransition =ᶠ[𝓝 w] fun _ => (0 : ℝ) := by
        filter_upwards [isOpen_Iio.mem_nhds hw_lt] with z hz
        exact Real.smoothTransition.zero_of_nonpos (le_of_lt hz)
      have hd0 : deriv Real.smoothTransition w = 0 :=
        ((hasDerivAt_const w (0 : ℝ)).congr_of_eventuallyEq hev).deriv
      rw [hd0, mul_zero, add_zero]
  have hR_ge : ∀ v : ℝ, (1 / 2 : ℝ) * Real.smoothTransition (v + 1 / 2) ≤ deriv cornerRamp v := by
    intro v
    have hd1 : HasDerivAt (fun x => cornerRampA (x + 1 / 2))
        (Real.smoothTransition (v + 1 / 2) + (v + 1 / 2) * deriv Real.smoothTransition (v + 1 / 2)) v := by
      have hc := (hA_hd (v + 1 / 2)).comp v ((hasDerivAt_id' v).add_const (1 / 2))
      simpa only [Function.comp_def, mul_one] using hc
    have hd2 : HasDerivAt (fun x => cornerRampA (x - 1 / 2))
        (Real.smoothTransition (v - 1 / 2) + (v - 1 / 2) * deriv Real.smoothTransition (v - 1 / 2)) v := by
      have hc := (hA_hd (v - 1 / 2)).comp v ((hasDerivAt_id' v).sub_const (1 / 2))
      simpa only [Function.comp_def, mul_one] using hc
    have hd : HasDerivAt cornerRamp
        ((1 / 2 : ℝ) * ((Real.smoothTransition (v + 1 / 2) +
          (v + 1 / 2) * deriv Real.smoothTransition (v + 1 / 2)) +
          (Real.smoothTransition (v - 1 / 2) +
          (v - 1 / 2) * deriv Real.smoothTransition (v - 1 / 2)))) v :=
      (hd1.fun_add hd2).const_mul (1 / 2 : ℝ)
    rw [hd.deriv]
    have hge1 := hA_ge (v + 1 / 2)
    have hge2 := le_trans (Real.smoothTransition.nonneg (v - 1 / 2)) (hA_ge (v - 1 / 2))
    linarith
  have hnn : ∀ v : ℝ, 0 ≤ deriv cornerRamp v := fun v =>
    le_trans (mul_nonneg (by norm_num) (Real.smoothTransition.nonneg _)) (hR_ge v)
  refine ⟨hnn u, ?_⟩
  by_cases hu : 0 ≤ u
  · have hm : Real.smoothTransition (1 / 2) ≤ Real.smoothTransition (u + 1 / 2) :=
      Real.smoothTransition.monotone (by linarith)
    linarith [hR_ge u, hnn (-u)]
  · have hm : Real.smoothTransition (1 / 2) ≤ Real.smoothTransition (-u + 1 / 2) :=
      Real.smoothTransition.monotone (by linarith)
    linarith [hR_ge (-u), hnn u]

/-- Globally `C^∞`-extended future-timelike curve inside `regularExterior S` on `[a, b]`. -/
structure RegTimelikeCurveOn (S : SmoothVacuumBlackHoleExterior) (p q : S.M) (a b : ℝ) where
  hab : a < b
  δ : ℝ
  hδ : 0 < δ
  γ : ℝ → S.M
  smooth : ContMDiffOn 𝓘(ℝ, ℝ) IC₅ ∞ γ (Set.Ioo (a - δ) (b + δ))
  start_eq : γ a = p
  finish_eq : γ b = q
  reg : ∀ t ∈ Set.Icc a b, γ t ∈ regularExterior S
  timelike : ∀ t ∈ Set.Icc a b,
    S.g.form (γ t) (curveVelocity (I := IC₅) γ t) (curveVelocity (I := IC₅) γ t) < 0 ∧
      S.g.form (γ t) (S.timeOrient.field (γ t)) (curveVelocity (I := IC₅) γ t) < 0

/-- Positive affine reparametrization of `RegTimelikeCurveOn S p q a b` onto `[a', b']`. -/
def RegTimelikeCurveOn.reparam {S : SmoothVacuumBlackHoleExterior} {p q : S.M}
    {a b : ℝ} (C : RegTimelikeCurveOn S p q a b) {a' b' : ℝ} (hab' : a' < b') :
    RegTimelikeCurveOn S p q a' b' := by
  let k : ℝ := (b - a) / (b' - a')
  have hk_pos : 0 < k := div_pos (sub_pos.mpr C.hab) (sub_pos.mpr hab')
  let φ : ℝ → ℝ := fun t => a + k * (t - a')
  have hφ_cd : ContDiff ℝ ∞ φ :=
    contDiff_const.add (contDiff_const.mul (contDiff_id.sub contDiff_const))
  have hφ_a : φ a' = a := by simp [φ]
  have hφ_b : φ b' = b := by
    dsimp [φ, k]; rw [div_mul_cancel₀ _ (sub_pos.mpr hab').ne']; ring
  let δ' : ℝ := C.δ / k
  have hδ'_pos : 0 < δ' := div_pos C.hδ hk_pos
  have hφ_ioo : ∀ t ∈ Set.Ioo (a' - δ') (b' + δ'), φ t ∈ Set.Ioo (a - C.δ) (b + C.δ) := by
    intro t ⟨ht1, ht2⟩
    have h1 : k * (t - a') > - C.δ := by
      have : - δ' < t - a' := by linarith
      have hm := mul_lt_mul_of_pos_left this hk_pos
      dsimp [δ'] at hm
      rwa [mul_neg, mul_div_cancel₀ _ hk_pos.ne'] at hm
    have h2 : k * (t - b') < C.δ := by
      have : t - b' < δ' := by linarith
      have hm := mul_lt_mul_of_pos_left this hk_pos
      dsimp [δ'] at hm
      rwa [mul_div_cancel₀ _ hk_pos.ne'] at hm
    have hb_eq : φ t = b + k * (t - b') := by
      calc φ t = φ b' + k * (t - b') := by dsimp [φ]; ring
        _ = b + k * (t - b') := by rw [hφ_b]
    exact ⟨by dsimp [φ]; linarith, by linarith⟩
  have hφ_icc : ∀ t ∈ Set.Icc a' b', φ t ∈ Set.Icc a b := by
    intro t ⟨ht1, ht2⟩
    have h1 : 0 ≤ k * (t - a') := mul_nonneg hk_pos.le (sub_nonneg.mpr ht1)
    have h2 : k * (t - b') ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hk_pos.le (sub_nonpos.mpr ht2)
    have hb_eq : φ t = b + k * (t - b') := by
      calc φ t = φ b' + k * (t - b') := by dsimp [φ]; ring
        _ = b + k * (t - b') := by rw [hφ_b]
    exact ⟨by dsimp [φ]; linarith, by linarith⟩
  refine
    { hab := hab'
      δ := δ'
      hδ := hδ'_pos
      γ := C.γ ∘ φ
      smooth := C.smooth.comp hφ_cd.contMDiff.contMDiffOn hφ_ioo
      start_eq := by dsimp; rw [hφ_a, C.start_eq]
      finish_eq := by dsimp; rw [hφ_b, C.finish_eq]
      reg := fun t ht => C.reg (φ t) (hφ_icc t ht)
      timelike := fun t ht => ?_ }
  have hφt_ioo : φ t ∈ Set.Ioo (a - C.δ) (b + C.δ) :=
    hφ_ioo t ⟨by linarith [ht.1, hδ'_pos], by linarith [ht.2, hδ'_pos]⟩
  have hγ_md : MDifferentiableAt 𝓘(ℝ, ℝ) IC₅ C.γ (φ t) :=
    (C.smooth.contMDiffAt (isOpen_Ioo.mem_nhds hφt_ioo)).mdifferentiableAt (by simp)
  have hφ_hd : HasDerivAt φ k t := by
    simpa only [zero_add, mul_one] using
      (((hasDerivAt_id' t).sub_const a').const_mul k).const_add a
  have hvel : curveVelocity (I := IC₅) (C.γ ∘ φ) t =
      k • curveVelocity (I := IC₅) C.γ (φ t) := by
    unfold curveVelocity
    rw [mfderiv_comp_apply t hγ_md hφ_hd.differentiableAt.mdifferentiableAt (1 : ℝ)]
    have hdφ : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) φ t (1 : ℝ) =
        k • (show TangentSpace 𝓘(ℝ, ℝ) (φ t) from (1 : ℝ)) := by
      apply (NormedSpace.fromTangentSpace (𝕜 := ℝ) (φ t)).injective
      change fromTS (φ t) (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) φ t (1 : ℝ)) = fromTS (φ t) (k • (1 : ℝ))
      rw [mfderiv_eq_fderiv, hφ_hd.hasFDerivAt.fderiv, map_smul]
      simp [ContinuousLinearMap.toSpanSingleton_apply]
      change (1 : ℝ) * k = k * 1
      ring
    rw [hdφ, (mfderiv 𝓘(ℝ, ℝ) IC₅ C.γ (φ t)).map_smul]
  obtain ⟨htl1, htl2⟩ := C.timelike (φ t) (hφ_icc t ht)
  dsimp only [Function.comp_apply]
  rw [hvel]
  let F := S.g.form (C.γ (φ t))
  refine ⟨?_, ?_⟩
  · have h1 : F (k • curveVelocity (I := IC₅) C.γ (φ t)) (k • curveVelocity (I := IC₅) C.γ (φ t)) =
        k * (k * F (curveVelocity (I := IC₅) C.γ (φ t)) (curveVelocity (I := IC₅) C.γ (φ t))) := by
      rw [F.map_smul, _root_.smul_apply, ContinuousLinearMap.map_smul,
        smul_eq_mul, smul_eq_mul]
    change F (k • curveVelocity (I := IC₅) C.γ (φ t)) (k • curveVelocity (I := IC₅) C.γ (φ t)) < 0
    rw [h1]
    nlinarith [mul_pos hk_pos hk_pos]
  · have h2 : F (S.timeOrient.field (C.γ (φ t))) (k • curveVelocity (I := IC₅) C.γ (φ t)) =
        k * F (S.timeOrient.field (C.γ (φ t))) (curveVelocity (I := IC₅) C.γ (φ t)) := by
      rw [(F (S.timeOrient.field (C.γ (φ t)))).map_smul, smul_eq_mul]
    change F (S.timeOrient.field (C.γ (φ t))) (k • curveVelocity (I := IC₅) C.γ (φ t)) < 0
    rw [h2]
    exact mul_neg_of_pos_of_neg hk_pos htl2

/-- Chart coordinate formula for `curveVelocity` of `γ : ℝ → S.M` in `e : OpenPartialHomeomorph S.M Coord5`. -/
private theorem mvfderiv_chart_curveVelocity {S : SmoothVacuumBlackHoleExterior}
    (e : OpenPartialHomeomorph S.M Coord5) (he : e ∈ IsManifold.maximalAtlas IC₅ ∞ S.M)
    {γ : ℝ → S.M} {t : ℝ} (hγ_at : ContMDiffAt 𝓘(ℝ, ℝ) IC₅ ∞ γ t) (hsrc : γ t ∈ e.source) :
    mvfderiv IC₅ e (γ t) (curveVelocity (I := IC₅) γ t) = deriv (e ∘ γ) t := by
  have he_at : ContMDiffAt IC₅ IC₅ ∞ (e : S.M → Coord5) (γ t) :=
    contMDiffAt_of_mem_maximalAtlas he hsrc
  have hcd : ContDiffAt ℝ ∞ (e ∘ γ) t := contMDiffAt_iff_contDiffAt.mp (he_at.comp t hγ_at)
  have hhd : HasDerivAt (e ∘ γ) (deriv (e ∘ γ) t) t := (hcd.differentiableAt (by simp)).hasDerivAt
  unfold curveVelocity mvfderiv
  have hmc := mfderiv_comp_apply (g := (e : S.M → Coord5)) (f := γ) t
    (he_at.mdifferentiableAt (by simp)) (hγ_at.mdifferentiableAt (by simp)) (1 : ℝ)
  change fromTS _ (mfderiv IC₅ IC₅ (e : S.M → Coord5) (γ t) (mfderiv 𝓘(ℝ, ℝ) IC₅ γ t (1 : ℝ))) = _
  rw [← hmc, mfderiv_eq_fderiv]
  change fderiv ℝ (e ∘ γ) t (1 : ℝ) = deriv (e ∘ γ) t
  rw [hhd.hasFDerivAt.fderiv]
  simp [ContinuousLinearMap.toSpanSingleton_apply]

/-- Compactness tube lemma on `(Coord5 × Coord5 × Coord5) × K_ab`. -/
private theorem exists_uniform_ball_of_compact_neg
    {K : Set (ℝ × ℝ)} (hK_comp : IsCompact K) (hK_ne : K.Nonempty)
    {Φ : (Coord5 × Coord5 × Coord5) × (ℝ × ℝ) → ℝ} {u₀ : Coord5 × Coord5 × Coord5}
    (hcont : ∀ z ∈ K, ContinuousAt Φ (u₀, z))
    (hneg : ∀ z ∈ K, Φ (u₀, z) < 0) :
    ∃ δ_u : ℝ, 0 < δ_u ∧ ∀ u ∈ Metric.ball u₀ δ_u, ∀ z ∈ K, Φ (u, z) < 0 := by
  have hloc : ∀ z : K, ∃ ρ_z : ℝ, 0 < ρ_z ∧
      ∀ u ∈ Metric.ball u₀ ρ_z, ∀ z' ∈ Metric.ball z.1 ρ_z, Φ (u, z') < 0 := by
    intro z
    have hnhds := (hcont z.1 z.2).preimage_mem_nhds (isOpen_Iio.mem_nhds (hneg z.1 z.2))
    rw [nhds_prod_eq] at hnhds
    rcases Filter.mem_prod_iff.mp hnhds with ⟨U₁, hU₁, U₂, hU₂, hsub⟩
    obtain ⟨r₁, hr₁, hb₁⟩ := Metric.mem_nhds_iff.mp hU₁
    obtain ⟨r₂, hr₂, hb₂⟩ := Metric.mem_nhds_iff.mp hU₂
    refine ⟨min r₁ r₂, lt_min hr₁ hr₂, fun u hu z' hz' => ?_⟩
    exact hsub ⟨hb₁ (Metric.ball_subset_ball (min_le_left _ _) hu),
      hb₂ (Metric.ball_subset_ball (min_le_right _ _) hz')⟩
  choose ρ_fn hρ_pos hρ_neg using hloc
  obtain ⟨S_z, hcov⟩ := hK_comp.elim_finite_subcover
    (fun z : K => Metric.ball z.1 (ρ_fn z))
    (fun _ => Metric.isOpen_ball)
    (fun z hz => Set.mem_iUnion.mpr ⟨⟨z, hz⟩, Metric.mem_ball_self (hρ_pos ⟨z, hz⟩)⟩)
  have hSz_ne : S_z.Nonempty := by
    obtain ⟨z₀, hz₀⟩ := hK_ne
    have hm := hcov hz₀
    simp only [Set.mem_iUnion] at hm
    rcases hm with ⟨z, hzS, _⟩
    exact ⟨z, hzS⟩
  refine ⟨S_z.inf' hSz_ne ρ_fn, (Finset.lt_inf'_iff hSz_ne).mpr (fun z _ => hρ_pos z), ?_⟩
  intro u hu z hz
  have hm := hcov hz
  simp only [Set.mem_iUnion] at hm
  rcases hm with ⟨z_i, hzS, hzb⟩
  exact hρ_neg z_i u (Metric.ball_subset_ball (Finset.inf'_le ρ_fn hzS) hu) z hzb

/-- Smooth corner rounding of two adjacent `RegTimelikeCurveOn` pieces `C₁` on `[t₀, t₁]` and
`C₂` on `[t₁, t₂]`, keeping everything outside `(t₁ - ε_keep, t₁ + ε_keep)` untouched. -/
theorem merge_regTimelikeCurveOn (S : SmoothVacuumBlackHoleExterior)
    {p q r : S.M} {t₀ t₁ t₂ : ℝ} (h01 : t₀ < t₁) (h12 : t₁ < t₂)
    (C₁ : RegTimelikeCurveOn S p q t₀ t₁)
    (C₂ : RegTimelikeCurveOn S q r t₁ t₂)
    {ε_keep : ℝ} (hε : 0 < ε_keep) :
    ∃ C : RegTimelikeCurveOn S p r t₀ t₂,
      (∀ t ≤ t₁ - ε_keep, C.γ t = C₁.γ t) ∧
      (∀ t ≥ t₁ + ε_keep, C.γ t = C₂.γ t) := by
  let e := chartAt Coord5 q
  have he : e ∈ IsManifold.maximalAtlas IC₅ ∞ S.M := IsManifold.chart_mem_maximalAtlas q
  have hq_src : q ∈ e.source := mem_chart_source Coord5 q
  let x₀ : Coord5 := e q
  have hx₀_tgt : x₀ ∈ e.target := e.map_source hq_src
  have hq_reg : q ∈ regularExterior S := by
    rw [← C₁.finish_eq]; exact C₁.reg t₁ ⟨h01.le, le_rfl⟩
  let W_tgt : Set Coord5 := e.target ∩ e.symm ⁻¹' regularExterior S
  have hW_open : IsOpen W_tgt :=
    e.continuousOn_invFun.isOpen_inter_preimage e.open_target (isOpen_regularExterior S)
  have hx₀_W : x₀ ∈ W_tgt := ⟨hx₀_tgt, by change e.symm (e q) ∈ regularExterior S; rw [e.left_inv hq_src]; exact hq_reg⟩
  obtain ⟨ρ_ball, hρ_ball_pos, hball_W⟩ := Metric.isOpen_iff.mp hW_open x₀ hx₀_W
  -- Choose `η₀ > 0` so `C₁.γ, C₂.γ` are smooth and land in `e.source` on `(t₁ - 2*η₀, t₁ + 2*η₀)`
  have hC₁_at : ContMDiffAt 𝓘(ℝ, ℝ) IC₅ ∞ C₁.γ t₁ :=
    C₁.smooth.contMDiffAt (isOpen_Ioo.mem_nhds ⟨by linarith [C₁.hδ], by linarith [C₁.hδ]⟩)
  have hC₂_at : ContMDiffAt 𝓘(ℝ, ℝ) IC₅ ∞ C₂.γ t₁ :=
    C₂.smooth.contMDiffAt (isOpen_Ioo.mem_nhds ⟨by linarith [C₂.hδ], by linarith [C₂.hδ]⟩)
  have hsrc_nhds : (C₁.γ ⁻¹' e.source ∩ C₂.γ ⁻¹' e.source) ∈ 𝓝 t₁ :=
    Filter.inter_mem
      (hC₁_at.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds (C₁.finish_eq.symm ▸ hq_src)))
      (hC₂_at.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds (C₂.start_eq.symm ▸ hq_src)))
  obtain ⟨ρ_src, hρ_src_pos, hball_src⟩ := Metric.mem_nhds_iff.mp hsrc_nhds
  let η₀ : ℝ :=
    min (min (C₁.δ / 4) (C₂.δ / 4)) (min (min ((t₁ - t₀) / 4) ((t₂ - t₁) / 4)) (ρ_src / 4))
  have hη₀_pos : 0 < η₀ := by
    refine lt_min (lt_min (by linarith [C₁.hδ]) (by linarith [C₂.hδ]))
      (lt_min (lt_min (by linarith) (by linarith)) (by linarith))
  have hη₀_C1 : η₀ ≤ C₁.δ / 4 := le_trans (min_le_left _ _) (min_le_left _ _)
  have hη₀_C2 : η₀ ≤ C₂.δ / 4 := le_trans (min_le_left _ _) (min_le_right _ _)
  have hη₀_t0 : η₀ ≤ (t₁ - t₀) / 4 :=
    le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_left _ _))
  have hη₀_t2 : η₀ ≤ (t₂ - t₁) / 4 :=
    le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_right _ _))
  have hη₀_src : η₀ ≤ ρ_src / 4 := le_trans (min_le_right _ _) (min_le_right _ _)
  let y₁ : ℝ → Coord5 := e ∘ C₁.γ
  let y₂ : ℝ → Coord5 := e ∘ C₂.γ
  have hy_in_src : ∀ s : ℝ, |s - t₁| < 3 * η₀ → C₁.γ s ∈ e.source ∧ C₂.γ s ∈ e.source := by
    intro s hs
    apply hball_src
    rw [Metric.mem_ball, Real.dist_eq]
    linarith
  have hy₁_cd : ∀ s : ℝ, |s - t₁| < 3 * η₀ → ContDiffAt ℝ ∞ y₁ s := by
    intro s hs
    have hs_ioo : s ∈ Set.Ioo (t₀ - C₁.δ) (t₁ + C₁.δ) := by
      rw [abs_lt] at hs; exact ⟨by linarith [C₁.hδ], by linarith⟩
    have hc1 := C₁.smooth.contMDiffAt (isOpen_Ioo.mem_nhds hs_ioo)
    have he1 := contMDiffAt_of_mem_maximalAtlas he (hy_in_src s hs).1
    exact contMDiffAt_iff_contDiffAt.mp (he1.comp s hc1)
  have hy₂_cd : ∀ s : ℝ, |s - t₁| < 3 * η₀ → ContDiffAt ℝ ∞ y₂ s := by
    intro s hs
    have hs_ioo : s ∈ Set.Ioo (t₁ - C₂.δ) (t₂ + C₂.δ) := by
      rw [abs_lt] at hs; exact ⟨by linarith, by linarith [C₂.hδ]⟩
    have hc2 := C₂.smooth.contMDiffAt (isOpen_Ioo.mem_nhds hs_ioo)
    have he2 := contMDiffAt_of_mem_maximalAtlas he (hy_in_src s hs).2
    exact contMDiffAt_iff_contDiffAt.mp (he2.comp s hc2)
  let v₁ : Coord5 := deriv y₁ t₁
  let v₂ : Coord5 := deriv y₂ t₁
  -- Metric & time-orientation in chart `e`
  let B : Coord5 → Coord5 →L[ℝ] Coord5 →L[ℝ] ℝ :=
    AtlasChart.metricInChart S.g.toPseudoRiemannianMetric e
  have hB_cont : ContinuousOn B e.target :=
    (AtlasChart.metricInChart_smooth S.g.toPseudoRiemannianMetric e he).continuousOn
  let τ_ch : Coord5 → Coord5 := fun y =>
    mvfderiv IC₅ e (e.symm y) (S.timeOrient.field (e.symm y))
  have hτ_ch_cont : ContinuousOn τ_ch e.target := by
    intro y hy
    have hsymm_c : ContinuousAt e.symm y :=
      (contMDiffAt_symm_of_mem_maximalAtlas he hy).continuousAt
    have hsec_c : ContinuousAt (fun x => TotalSpace.mk' Coord5 x (S.timeOrient.field x)) (e.symm y) :=
      S.timeOrient.continuous.continuousAt
    have htm_sm : ContMDiffAt IC₅.tangent IC₅.tangent ∞ (tangentMap IC₅ IC₅ e)
        (TotalSpace.mk' Coord5 (e.symm y) (S.timeOrient.field (e.symm y))) :=
      (contMDiffAt_of_mem_maximalAtlas he (e.map_target hy)).contMDiffAt_tangentMap (by simp)
    have hsnd_c : Continuous (fun z : TangentBundle IC₅ Coord5 => z.2) :=
      (contMDiff_snd_tangentBundle_modelSpace (n := ∞) Coord5 IC₅).continuous
    have hc1 := ContinuousAt.comp
      (f := fun x => TotalSpace.mk' Coord5 x (S.timeOrient.field x)) htm_sm.continuousAt hsec_c
    have hc2 := ContinuousAt.comp (f := e.symm) hc1 hsymm_c
    exact (ContinuousAt.comp (g := fun z : TangentBundle IC₅ Coord5 => z.2) hsnd_c.continuousAt hc2).continuousWithinAt
  have hB_eval : ∀ {p' : S.M} (hp' : p' ∈ e.source) (u w : TangentSpace IC₅ p'),
      B (e p') (mvfderiv IC₅ e p' u) (mvfderiv IC₅ e p' w) = S.g.form p' u w := by
    intro p' hp' u w
    dsimp only [B, AtlasChart.metricInChart, ContinuousLinearMap.bilinearComp_apply]
    have hleft : e.symm (e p') = p' := e.left_inv hp'
    have hinv := AtlasConnection.mvfderiv_chart_isInvertible e he hp'
    have haux : ∀ {q' : S.M} (hq' : q' = p'),
        S.g.form q' ((mvfderiv IC₅ e q').inverse (mvfderiv IC₅ e p' u))
          ((mvfderiv IC₅ e q').inverse (mvfderiv IC₅ e p' w)) = S.g.form p' u w := by
      rintro _ rfl; rw [hinv.inverse_apply_self, hinv.inverse_apply_self]
    exact haux hleft
  have hτ_eval : ∀ {y : Coord5} (hy : y ∈ e.target) (w : TangentSpace IC₅ (e.symm y)),
      B y (τ_ch y) (mvfderiv IC₅ e (e.symm y) w) =
        S.g.form (e.symm y) (S.timeOrient.field (e.symm y)) w := by
    intro y hy w
    have hsrc : e.symm y ∈ e.source := e.map_target hy
    have hright : e (e.symm y) = y := e.right_inv hy
    have := hB_eval hsrc (S.timeOrient.field (e.symm y)) w
    rwa [hright] at this
  -- Strict future-timelikeness of `a • v₁ + b • v₂` on compact `K_ab`
  have hdρ_cont : Continuous (deriv cornerRamp) :=
    (cornerRamp_contDiff.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).continuous_deriv le_rfl
  obtain ⟨u_max, _, hmax_dρ⟩ :=
    isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr (by norm_num : (-2 : ℝ) ≤ 2))
      hdρ_cont.continuousOn
  let M_ρ : ℝ := max 1 (deriv cornerRamp u_max)
  let c_ρ : ℝ := (1 / 2 : ℝ) * Real.smoothTransition (1 / 2)
  have hc_ρ_pos : 0 < c_ρ :=
    mul_pos (by norm_num) (Real.smoothTransition.pos_of_pos (by norm_num))
  let K_ab : Set (ℝ × ℝ) :=
    {z : ℝ × ℝ | 0 ≤ z.1 ∧ 0 ≤ z.2 ∧ z.1 ≤ M_ρ ∧ z.2 ≤ M_ρ ∧ c_ρ ≤ z.1 + z.2}
  have hK_ab_comp : IsCompact K_ab := by
    have hsub : K_ab ⊆ Set.Icc 0 M_ρ ×ˢ Set.Icc 0 M_ρ := fun z hz =>
      ⟨⟨hz.1, hz.2.2.1⟩, ⟨hz.2.1, hz.2.2.2.1⟩⟩
    have hcl : IsClosed K_ab :=
      (isClosed_le continuous_const continuous_fst).inter
        ((isClosed_le continuous_const continuous_snd).inter
          ((isClosed_le continuous_fst continuous_const).inter
            ((isClosed_le continuous_snd continuous_const).inter
              (isClosed_le continuous_const (continuous_fst.add continuous_snd)))))
    exact (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset hcl hsub
  have hv_at_x0 : ∀ z ∈ K_ab,
      B x₀ (z.1 • v₁ + z.2 • v₂) (z.1 • v₁ + z.2 • v₂) < 0 ∧
        B x₀ (τ_ch x₀) (z.1 • v₁ + z.2 • v₂) < 0 := by
    intro z ⟨hz1, hz2, _, _, hsum⟩
    let V1 := curveVelocity (I := IC₅) C₁.γ t₁
    let V2 := curveVelocity (I := IC₅) C₂.γ t₁
    have hV1_tl := C₁.timelike t₁ ⟨h01.le, le_rfl⟩
    have hV2_tl := C₂.timelike t₁ ⟨le_rfl, h12.le⟩
    have hp1 : C₁.γ t₁ = q := C₁.finish_eq
    have hp2 : C₂.γ t₁ = q := C₂.start_eq
    let U1 : TangentSpace IC₅ q := (tangentSpaceCast IC₅ (C₁.γ t₁) q) V1
    let U2 : TangentSpace IC₅ q := (tangentSpaceCast IC₅ (C₂.γ t₁) q) V2
    have hU1_mv : mvfderiv IC₅ e q U1 = v₁ := by
      have hm := mvfderiv_chart_curveVelocity e he hC₁_at (hp1.symm ▸ hq_src)
      have htr : ∀ {p' : S.M} (hp' : p' = q) (w : TangentSpace IC₅ p'),
          mvfderiv IC₅ e q ((tangentSpaceCast IC₅ p' q) w) = mvfderiv IC₅ e p' w := by
        rintro _ rfl _; rfl
      exact (htr hp1 V1).trans hm
    have hU2_mv : mvfderiv IC₅ e q U2 = v₂ := by
      have hm := mvfderiv_chart_curveVelocity e he hC₂_at (hp2.symm ▸ hq_src)
      have htr : ∀ {p' : S.M} (hp' : p' = q) (w : TangentSpace IC₅ p'),
          mvfderiv IC₅ e q ((tangentSpaceCast IC₅ p' q) w) = mvfderiv IC₅ e p' w := by
        rintro _ rfl _; rfl
      exact (htr hp2 V2).trans hm
    have hU1_g : S.g.form q U1 U1 < 0 ∧ S.g.form q (S.timeOrient.field q) U1 < 0 := by
      have htr : ∀ {p' : S.M} (hp' : p' = q) (w : TangentSpace IC₅ p'),
          S.g.form p' w w < 0 ∧ S.g.form p' (S.timeOrient.field p') w < 0 →
          S.g.form q ((tangentSpaceCast IC₅ p' q) w) ((tangentSpaceCast IC₅ p' q) w) < 0 ∧
            S.g.form q (S.timeOrient.field q) ((tangentSpaceCast IC₅ p' q) w) < 0 := by
        rintro _ rfl _ h; exact h
      exact htr hp1 V1 hV1_tl
    have hU2_g : S.g.form q U2 U2 < 0 ∧ S.g.form q (S.timeOrient.field q) U2 < 0 := by
      have htr : ∀ {p' : S.M} (hp' : p' = q) (w : TangentSpace IC₅ p'),
          S.g.form p' w w < 0 ∧ S.g.form p' (S.timeOrient.field p') w < 0 →
          S.g.form q ((tangentSpaceCast IC₅ p' q) w) ((tangentSpaceCast IC₅ p' q) w) < 0 ∧
            S.g.form q (S.timeOrient.field q) ((tangentSpaceCast IC₅ p' q) w) < 0 := by
        rintro _ rfl _ h; exact h
      exact htr hp2 V2 hV2_tl
    have hpair12 : S.g.form q U1 U2 ≤ 0 :=
      S.g.future_pair_nonpos (S.timeOrient.timelike q)
        ⟨hU1_g.1.le, hU1_g.2.le⟩ ⟨hU2_g.1.le, hU2_g.2.le⟩
    have hcomb_mv : z.1 • v₁ + z.2 • v₂ = mvfderiv IC₅ e q (z.1 • U1 + z.2 • U2) := by
      rw [map_add, map_smul, map_smul, hU1_mv, hU2_mv]
    rw [hcomb_mv]
    constructor
    · dsimp only [x₀]
      rw [hB_eval hq_src]
      simp only [map_add, _root_.add_apply, map_smul, _root_.smul_apply, smul_eq_mul,
        S.g.symmetric q U2 U1]
      have hcross : 2 * z.1 * z.2 * S.g.form q U1 U2 ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) hpair12
      rcases eq_or_lt_of_le hz1 with h10 | h1p
      · have h2p : 0 < z.2 := by linarith
        have : z.2 * (z.2 * S.g.form q U2 U2) < 0 :=
          mul_neg_of_pos_of_neg h2p (mul_neg_of_pos_of_neg h2p hU2_g.1)
        rw [← h10] at *; linarith
      · have : z.1 * (z.1 * S.g.form q U1 U1) < 0 :=
          mul_neg_of_pos_of_neg h1p (mul_neg_of_pos_of_neg h1p hU1_g.1)
        have h2le : z.2 * (z.2 * S.g.form q U2 U2) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos hz2 (mul_nonpos_of_nonneg_of_nonpos hz2 hU2_g.1.le)
        linarith
    · have hsymm_x0 : e.symm x₀ = q := e.left_inv hq_src
      have hτ_eq : τ_ch x₀ = mvfderiv IC₅ e q (S.timeOrient.field q) := by
        dsimp [τ_ch]; rw [hsymm_x0]
      dsimp only [x₀] at hτ_eq ⊢
      rw [hτ_eq, hB_eval hq_src, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      rcases eq_or_lt_of_le hz1 with h10 | h1p
      · have h2p : 0 < z.2 := by linarith
        rw [← h10]; linarith [mul_neg_of_pos_of_neg h2p hU2_g.2]
      · linarith [mul_neg_of_pos_of_neg h1p hU1_g.2,
          mul_nonpos_of_nonneg_of_nonpos hz2 hU2_g.2.le]
  -- Tube lemma around `(x₀, v₁, v₂)` uniformly over `z ∈ K_ab`
  let Φ_tl : (Coord5 × Coord5 × Coord5) × (ℝ × ℝ) → ℝ := fun ⟨⟨y, w₁, w₂⟩, z⟩ =>
    max (B y (z.1 • w₁ + z.2 • w₂) (z.1 • w₁ + z.2 • w₂))
        (B y (τ_ch y) (z.1 • w₁ + z.2 • w₂))
  have hΦ_cont : ∀ z ∈ K_ab, ContinuousAt Φ_tl ((x₀, v₁, v₂), z) := by
    intro z _
    have hp11 : Continuous (fun p : (Coord5 × Coord5 × Coord5) × (ℝ × ℝ) => p.1.1) :=
      continuous_fst.comp continuous_fst
    have hBy : ContinuousAt (fun p : (Coord5 × Coord5 × Coord5) × (ℝ × ℝ) => B p.1.1)
        ((x₀, v₁, v₂), z) :=
      ContinuousAt.comp (f := fun p : (Coord5 × Coord5 × Coord5) × (ℝ × ℝ) => p.1.1)
        (hB_cont.continuousAt (e.open_target.mem_nhds hx₀_tgt)) hp11.continuousAt
    have hτy : ContinuousAt (fun p : (Coord5 × Coord5 × Coord5) × (ℝ × ℝ) => τ_ch p.1.1)
        ((x₀, v₁, v₂), z) :=
      ContinuousAt.comp (f := fun p : (Coord5 × Coord5 × Coord5) × (ℝ × ℝ) => p.1.1)
        (hτ_ch_cont.continuousAt (e.open_target.mem_nhds hx₀_tgt)) hp11.continuousAt
    have hvec : Continuous (fun p : (Coord5 × Coord5 × Coord5) × (ℝ × ℝ) =>
        p.2.1 • p.1.2.1 + p.2.2 • p.1.2.2) :=
      ((continuous_fst.comp continuous_snd).smul (continuous_fst.comp (continuous_snd.comp continuous_fst))).add
        ((continuous_snd.comp continuous_snd).smul (continuous_snd.comp (continuous_snd.comp continuous_fst)))
    exact ((hBy.clm_apply hvec.continuousAt).clm_apply hvec.continuousAt).max
      ((hBy.clm_apply hτy).clm_apply hvec.continuousAt)
  have hK_ne : K_ab.Nonempty := by
    refine ⟨(deriv cornerRamp 0, deriv cornerRamp 0), ?_⟩
    have hb0 := deriv_cornerRamp_bounds 0
    have hleM : deriv cornerRamp 0 ≤ M_ρ :=
      le_trans (hmax_dρ (by norm_num : (0 : ℝ) ∈ Set.Icc (-2) 2)) (le_max_right _ _)
    exact ⟨hb0.1, hb0.1, hleM, hleM, by dsimp only [c_ρ]; have h := hb0.2; rwa [neg_zero] at h⟩
  obtain ⟨δ_u, hδ_u_pos, hΦ_unif⟩ := exists_uniform_ball_of_compact_neg hK_ab_comp hK_ne hΦ_cont
    (fun z hz => max_lt (hv_at_x0 z hz).1 (hv_at_x0 z hz).2)
  -- Choose rounding scale `r > 0`
  let ε_pos : ℝ := min (ρ_ball / 3) (δ_u / 3)
  have hε_pos : 0 < ε_pos := lt_min (by positivity) (by positivity)
  have hy₁_t1 : y₁ t₁ = x₀ := by dsimp [y₁, x₀]; rw [C₁.finish_eq]
  have hy₂_t1 : y₂ t₁ = x₀ := by dsimp [y₂, x₀]; rw [C₂.start_eq]
  have hy₁_c : ContinuousAt y₁ t₁ := (hy₁_cd t₁ (by simp [hη₀_pos])).continuousAt
  have hy₂_c : ContinuousAt y₂ t₁ := (hy₂_cd t₁ (by simp [hη₀_pos])).continuousAt
  have hy₁_cdOn : ContDiffOn ℝ ∞ y₁ (Set.Ioo (t₁ - 3 * η₀) (t₁ + 3 * η₀)) :=
    fun s ⟨hs1, hs2⟩ => (hy₁_cd s (abs_lt.mpr ⟨by linarith, by linarith⟩)).contDiffWithinAt
  have hy₂_cdOn : ContDiffOn ℝ ∞ y₂ (Set.Ioo (t₁ - 3 * η₀) (t₁ + 3 * η₀)) :=
    fun s ⟨hs1, hs2⟩ => (hy₂_cd s (abs_lt.mpr ⟨by linarith, by linarith⟩)).contDiffWithinAt
  have ht1_mem_ioo : Set.Ioo (t₁ - 3 * η₀) (t₁ + 3 * η₀) ∈ 𝓝 t₁ :=
    isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩
  have hdy₁_c : ContinuousAt (deriv y₁) t₁ :=
    (hy₁_cdOn.continuousOn_deriv_of_isOpen isOpen_Ioo (by simp)).continuousAt ht1_mem_ioo
  have hdy₂_c : ContinuousAt (deriv y₂) t₁ :=
    (hy₂_cdOn.continuousOn_deriv_of_isOpen isOpen_Ioo (by simp)).continuousAt ht1_mem_ioo
  have hr_nhds :
      (y₁ ⁻¹' Metric.ball x₀ ε_pos ∩ y₂ ⁻¹' Metric.ball x₀ ε_pos ∩
       (deriv y₁) ⁻¹' Metric.ball v₁ δ_u ∩ (deriv y₂) ⁻¹' Metric.ball v₂ δ_u) ∈ 𝓝 t₁ :=
    Filter.inter_mem
      (Filter.inter_mem
        (Filter.inter_mem
          (hy₁_c.preimage_mem_nhds (hy₁_t1.symm ▸ Metric.ball_mem_nhds x₀ hε_pos))
          (hy₂_c.preimage_mem_nhds (hy₂_t1.symm ▸ Metric.ball_mem_nhds x₀ hε_pos)))
        (hdy₁_c.preimage_mem_nhds (Metric.ball_mem_nhds v₁ hδ_u_pos)))
      (hdy₂_c.preimage_mem_nhds (Metric.ball_mem_nhds v₂ hδ_u_pos))
  obtain ⟨ρ_r, hρ_r_pos, hball_r⟩ := Metric.mem_nhds_iff.mp hr_nhds
  let r_sc : ℝ := min (min (ε_keep / 3) (η₀ / 2)) (ρ_r / 3)
  have hr_pos : 0 < r_sc :=
    lt_min (lt_min (by positivity) (by positivity)) (by positivity)
  have hr_le_keep : 2 * r_sc < ε_keep := by
    have : r_sc ≤ ε_keep / 3 := le_trans (min_le_left _ _) (min_le_left _ _)
    linarith
  have hr_le_η₀ : 2 * r_sc ≤ η₀ := by
    have : r_sc ≤ η₀ / 2 := le_trans (min_le_left _ _) (min_le_right _ _)
    linarith
  have hr_lt_ρ : 2 * r_sc < ρ_r := by
    have : r_sc ≤ ρ_r / 3 := min_le_right _ _
    linarith
  -- Rounded coordinate path `x_r` and global curve `γ_m`
  let s₁_fn : ℝ → ℝ := fun t => t₁ - r_sc * cornerRamp (-(t - t₁) / r_sc)
  let s₂_fn : ℝ → ℝ := fun t => t₁ + r_sc * cornerRamp ((t - t₁) / r_sc)
  let x_r : ℝ → Coord5 := fun t => y₁ (s₁_fn t) + y₂ (s₂_fn t) - x₀
  let γ_m : ℝ → S.M := fun t =>
    if t ≤ t₁ - (7 / 4 : ℝ) * r_sc then C₁.γ t
    else if t₁ + (7 / 4 : ℝ) * r_sc ≤ t then C₂.γ t
    else e.symm (x_r t)
  have hs_bounds : ∀ t : ℝ, |t - t₁| < 2 * r_sc →
      |s₁_fn t - t₁| < 2 * r_sc ∧ |s₂_fn t - t₁| < 2 * r_sc ∧
      |(t - t₁) / r_sc| ≤ 2 ∧ |-(t - t₁) / r_sc| ≤ 2 := by
    intro t ht
    have hu_lt : |(t - t₁) / r_sc| < 2 := by
      rw [abs_div, abs_of_pos hr_pos, div_lt_iff₀ hr_pos]; linarith
    have hnu_lt : |-(t - t₁) / r_sc| < 2 := by
      rwa [neg_div, abs_neg]
    have hb1 := cornerRamp_bounds_two (abs_lt.mp hnu_lt).2.le
    have hb2 := cornerRamp_bounds_two (abs_lt.mp hu_lt).2.le
    have hstrict : ∀ u : ℝ, u < 2 → cornerRamp u < 2 := by
      intro u hu
      by_cases hge : 3 / 2 ≤ u
      · rw [cornerRamp_of_ge hge]; exact hu
      · unfold cornerRamp cornerRampA
        have hle1 : (u + 1 / 2) * Real.smoothTransition (u + 1 / 2) < 2 := by
          by_cases h1 : u + 1 / 2 ≤ 0
          · rw [Real.smoothTransition.zero_of_nonpos h1]; norm_num
          · have hp : 0 < u + 1 / 2 := not_le.mp h1
            calc (u + 1 / 2) * Real.smoothTransition (u + 1 / 2)
                ≤ (u + 1 / 2) * 1 := mul_le_mul_of_nonneg_left (Real.smoothTransition.le_one _) hp.le
              _ < 2 := by linarith
        have hle2 : (u - 1 / 2) * Real.smoothTransition (u - 1 / 2) < 1 := by
          by_cases h2 : u - 1 / 2 ≤ 0
          · rw [Real.smoothTransition.zero_of_nonpos h2]; norm_num
          · have hp : 0 < u - 1 / 2 := not_le.mp h2
            calc (u - 1 / 2) * Real.smoothTransition (u - 1 / 2)
                ≤ (u - 1 / 2) * 1 := mul_le_mul_of_nonneg_left (Real.smoothTransition.le_one _) hp.le
              _ < 1 := by linarith
        linarith
    have hc1_lt : cornerRamp (-(t - t₁) / r_sc) < 2 := hstrict _ (abs_lt.mp hnu_lt).2
    have hc2_lt : cornerRamp ((t - t₁) / r_sc) < 2 := hstrict _ (abs_lt.mp hu_lt).2
    refine ⟨?_, ?_, hu_lt.le, hnu_lt.le⟩
    · dsimp [s₁_fn]
      rw [sub_sub_cancel_left, abs_neg, abs_mul, abs_of_pos hr_pos, abs_of_nonneg hb1.1]
      nlinarith
    · dsimp [s₂_fn]
      rw [add_sub_cancel_left, abs_mul, abs_of_pos hr_pos, abs_of_nonneg hb2.1]
      nlinarith
  have hx_r_in_W : ∀ t : ℝ, |t - t₁| < 2 * r_sc →
      x_r t ∈ Metric.ball x₀ (2 * ε_pos) ∧ x_r t ∈ W_tgt := by
    intro t ht
    obtain ⟨hs1, hs2, _, _⟩ := hs_bounds t ht
    have hm1 := hball_r (show s₁_fn t ∈ Metric.ball t₁ ρ_r by
      rw [Metric.mem_ball, Real.dist_eq]; linarith)
    have hm2 := hball_r (show s₂_fn t ∈ Metric.ball t₁ ρ_r by
      rw [Metric.mem_ball, Real.dist_eq]; linarith)
    have hy1_b : ‖y₁ (s₁_fn t) - x₀‖ < ε_pos := by
      simpa [Metric.mem_ball, dist_eq_norm] using hm1.1.1.1
    have hy2_b : ‖y₂ (s₂_fn t) - x₀‖ < ε_pos := by
      simpa [Metric.mem_ball, dist_eq_norm] using hm2.1.1.2
    have hnorm : ‖x_r t - x₀‖ < 2 * ε_pos := by
      have heq : x_r t - x₀ = (y₁ (s₁_fn t) - x₀) + (y₂ (s₂_fn t) - x₀) := by
        dsimp [x_r]; abel
      rw [heq]
      exact lt_of_le_of_lt (norm_add_le _ _) (by linarith)
    have hball : x_r t ∈ Metric.ball x₀ (2 * ε_pos) := by
      rwa [Metric.mem_ball, dist_eq_norm]
    have h2ε_le : 2 * ε_pos ≤ ρ_ball := by
      have : ε_pos ≤ ρ_ball / 3 := min_le_left _ _
      linarith
    exact ⟨hball, hball_W (Metric.ball_subset_ball h2ε_le hball)⟩
  -- Agreement of `e.symm (x_r t)` with `C₁.γ t` on `(t₁ - 2*r_sc, t₁ - (3/2)*r_sc)` and with `C₂.γ t` on `(t₁ + (3/2)*r_sc, t₁ + 2*r_sc)`
  have hx_r_left : ∀ t : ℝ, t₁ - 2 * r_sc < t → t ≤ t₁ - (3 / 2 : ℝ) * r_sc →
      e.symm (x_r t) = C₁.γ t := by
    intro t ht_gt ht_le
    have hu_le : (t - t₁) / r_sc ≤ -3 / 2 := by
      rw [div_le_iff₀ hr_pos]; linarith
    have hnu_ge : 3 / 2 ≤ -(t - t₁) / r_sc := by
      rw [neg_div]; linarith
    have hs1_eq : s₁_fn t = t := by
      dsimp [s₁_fn]; rw [cornerRamp_of_ge hnu_ge, neg_div, mul_neg, mul_div_cancel₀ _ hr_pos.ne']
      ring
    have hs2_eq : s₂_fn t = t₁ := by
      dsimp [s₂_fn]; rw [cornerRamp_of_le (by linarith), mul_zero, add_zero]
    have hxr_eq : x_r t = y₁ t := by
      dsimp [x_r]; rw [hs1_eq, hs2_eq, hy₂_t1]; abel
    rw [hxr_eq]
    have ht_src : C₁.γ t ∈ e.source :=
      (hy_in_src t (by rw [abs_lt]; constructor <;> linarith)).1
    exact e.left_inv ht_src
  have hx_r_right : ∀ t : ℝ, t₁ + (3 / 2 : ℝ) * r_sc ≤ t → t < t₁ + 2 * r_sc →
      e.symm (x_r t) = C₂.γ t := by
    intro t ht_ge ht_lt
    have hu_ge : 3 / 2 ≤ (t - t₁) / r_sc := by
      rw [le_div_iff₀ hr_pos]; linarith
    have hnu_le : -(t - t₁) / r_sc ≤ -3 / 2 := by
      rw [neg_div]; linarith
    have hs1_eq : s₁_fn t = t₁ := by
      dsimp [s₁_fn]; rw [cornerRamp_of_le (by linarith), mul_zero, sub_zero]
    have hs2_eq : s₂_fn t = t := by
      dsimp [s₂_fn]; rw [cornerRamp_of_ge hu_ge, mul_div_cancel₀ _ hr_pos.ne']; ring
    have hxr_eq : x_r t = y₂ t := by
      dsimp [x_r]; rw [hs1_eq, hs2_eq, hy₁_t1]; abel
    rw [hxr_eq]
    have ht_src : C₂.γ t ∈ e.source :=
      (hy_in_src t (by rw [abs_lt]; constructor <;> linarith)).2
    exact e.left_inv ht_src
  have hev_L : ∀ t : ℝ, t < t₁ - (3 / 2 : ℝ) * r_sc → γ_m =ᶠ[𝓝 t] C₁.γ := by
    intro t ht
    by_cases hlt : t < t₁ - (7 / 4 : ℝ) * r_sc
    · filter_upwards [isOpen_Iio.mem_nhds hlt] with s hs
      have hle : s ≤ t₁ - (7 / 4 : ℝ) * r_sc := le_of_lt hs
      simp [γ_m, hle]
    · have hgt : t₁ - 2 * r_sc < t := by linarith
      filter_upwards [isOpen_Ioo.mem_nhds ⟨hgt, ht⟩] with s ⟨hs1, hs2⟩
      dsimp [γ_m]
      split_ifs with hc1 hc2
      · rfl
      · exfalso; linarith
      · exact hx_r_left s hs1 hs2.le
  have hev_R : ∀ t : ℝ, t₁ + (3 / 2 : ℝ) * r_sc < t → γ_m =ᶠ[𝓝 t] C₂.γ := by
    intro t ht
    by_cases hgt : t₁ + (7 / 4 : ℝ) * r_sc < t
    · filter_upwards [isOpen_Ioi.mem_nhds hgt] with s hs
      rw [Set.mem_Ioi] at hs
      have hnot1 : ¬ s ≤ t₁ - (7 / 4 : ℝ) * r_sc := by linarith
      have hge2 : t₁ + (7 / 4 : ℝ) * r_sc ≤ s := le_of_lt hs
      simp [γ_m, hnot1, hge2]
    · have hlt : t < t₁ + 2 * r_sc := by linarith
      filter_upwards [isOpen_Ioo.mem_nhds ⟨ht, hlt⟩] with s ⟨hs1, hs2⟩
      dsimp [γ_m]
      split_ifs with hc1 hc2
      · exfalso; linarith
      · rfl
      · exact hx_r_right s hs1.le hs2
  have hev_M : ∀ t : ℝ, |t - t₁| < 2 * r_sc → γ_m =ᶠ[𝓝 t] (e.symm ∘ x_r) := by
    intro t ht
    have ho : IsOpen {s : ℝ | |s - t₁| < 2 * r_sc} :=
      isOpen_lt (continuous_id.sub continuous_const).abs continuous_const
    filter_upwards [ho.mem_nhds ht] with s hs
    have ⟨hs_gt, hs_lt⟩ := abs_lt.mp hs
    dsimp [γ_m]
    split_ifs with hc1 hc2
    · exact (hx_r_left s (by linarith) (by linarith)).symm
    · exact (hx_r_right s (by linarith) (by linarith)).symm
    · rfl
  let δ_new : ℝ := min C₁.δ C₂.δ
  have hδ_new_pos : 0 < δ_new := lt_min C₁.hδ C₂.hδ
  have hxr_cd : ∀ t : ℝ, |t - t₁| < 2 * r_sc → ContDiffAt ℝ ∞ x_r t := by
    intro t ht
    obtain ⟨hs1, hs2, _, _⟩ := hs_bounds t ht
    have hs1_cd : ContDiff ℝ ∞ s₁_fn :=
      contDiff_const.sub (contDiff_const.mul
        (cornerRamp_contDiff.comp ((contDiff_id.sub contDiff_const).neg.div_const r_sc)))
    have hs2_cd : ContDiff ℝ ∞ s₂_fn :=
      contDiff_const.add (contDiff_const.mul
        (cornerRamp_contDiff.comp ((contDiff_id.sub contDiff_const).div_const r_sc)))
    have h1 := (hy₁_cd (s₁_fn t) (by linarith)).comp t hs1_cd.contDiffAt
    have h2 := (hy₂_cd (s₂_fn t) (by linarith)).comp t hs2_cd.contDiffAt
    exact (h1.add h2).sub contDiffAt_const
  have hγm_sm : ContMDiffOn 𝓘(ℝ, ℝ) IC₅ ∞ γ_m (Set.Ioo (t₀ - δ_new) (t₂ + δ_new)) := by
    intro t ⟨ht_lo, ht_hi⟩
    refine ContMDiffAt.contMDiffWithinAt ?_
    by_cases hM : |t - t₁| < 2 * r_sc
    · have hxt_tgt : x_r t ∈ e.target := (hx_r_in_W t hM).2.1
      have hsymm_at := contMDiffAt_symm_of_mem_maximalAtlas he hxt_tgt
      exact (hsymm_at.comp t (hxr_cd t hM).contMDiffAt).congr_of_eventuallyEq (hev_M t hM)
    · have hge2 : 2 * r_sc ≤ |t - t₁| := not_lt.mp hM
      rcases le_or_gt t t₁ with hle | hgt
      · have ht_lt : t < t₁ - (3 / 2 : ℝ) * r_sc := by
          rw [abs_of_nonpos (by linarith)] at hge2; linarith
        have ht_C1 : t ∈ Set.Ioo (t₀ - C₁.δ) (t₁ + C₁.δ) :=
          ⟨by linarith [min_le_left C₁.δ C₂.δ], by linarith [C₁.hδ]⟩
        exact (C₁.smooth.contMDiffAt (isOpen_Ioo.mem_nhds ht_C1)).congr_of_eventuallyEq (hev_L t ht_lt)
      · have ht_gt : t₁ + (3 / 2 : ℝ) * r_sc < t := by
          rw [abs_of_pos (by linarith)] at hge2; linarith
        have ht_C2 : t ∈ Set.Ioo (t₁ - C₂.δ) (t₂ + C₂.δ) :=
          ⟨by linarith [C₂.hδ], by linarith [min_le_right C₁.δ C₂.δ]⟩
        exact (C₂.smooth.contMDiffAt (isOpen_Ioo.mem_nhds ht_C2)).congr_of_eventuallyEq (hev_R t ht_gt)
  have hkeep_L : ∀ t ≤ t₁ - ε_keep, γ_m t = C₁.γ t := by
    intro t ht
    have hle : t ≤ t₁ - (7 / 4 : ℝ) * r_sc := by linarith
    simp [γ_m, hle]
  have hkeep_R : ∀ t ≥ t₁ + ε_keep, γ_m t = C₂.γ t := by
    intro t ht
    have hnot1 : ¬ t ≤ t₁ - (7 / 4 : ℝ) * r_sc := by linarith
    have hge2 : t₁ + (7 / 4 : ℝ) * r_sc ≤ t := by linarith
    simp [γ_m, hnot1, hge2]
  have hstart : γ_m t₀ = p := by
    have hle : t₀ ≤ t₁ - (7 / 4 : ℝ) * r_sc := by linarith
    simp [γ_m, hle, C₁.start_eq]
  have hfinish : γ_m t₂ = r := by
    have hnot1 : ¬ t₂ ≤ t₁ - (7 / 4 : ℝ) * r_sc := by linarith
    have hge2 : t₁ + (7 / 4 : ℝ) * r_sc ≤ t₂ := by linarith
    simp [γ_m, hnot1, hge2, C₂.finish_eq]
  refine ⟨{
    hab := lt_trans h01 h12
    δ := δ_new
    hδ := hδ_new_pos
    γ := γ_m
    smooth := hγm_sm
    start_eq := hstart
    finish_eq := hfinish
    reg := ?_
    timelike := ?_
  }, hkeep_L, hkeep_R⟩
  · intro t ⟨ht0, ht2⟩
    by_cases hM : |t - t₁| < 2 * r_sc
    · rw [(hev_M t hM).self_of_nhds]
      exact (hx_r_in_W t hM).2.2
    · have hge2 : 2 * r_sc ≤ |t - t₁| := not_lt.mp hM
      rcases le_or_gt t t₁ with hle | hgt
      · have ht_lt : t < t₁ - (3 / 2 : ℝ) * r_sc := by
          rw [abs_of_nonpos (by linarith)] at hge2; linarith
        rw [(hev_L t ht_lt).self_of_nhds]
        exact C₁.reg t ⟨ht0, hle⟩
      · have ht_gt : t₁ + (3 / 2 : ℝ) * r_sc < t := by
          rw [abs_of_pos (by linarith)] at hge2; linarith
        rw [(hev_R t ht_gt).self_of_nhds]
        exact C₂.reg t ⟨hgt.le, ht2⟩
  · intro t ⟨ht0, ht2⟩
    have ht_ioo : t ∈ Set.Ioo (t₀ - δ_new) (t₂ + δ_new) :=
      ⟨by linarith, by linarith⟩
    have hγm_at : ContMDiffAt 𝓘(ℝ, ℝ) IC₅ ∞ γ_m t :=
      hγm_sm.contMDiffAt (isOpen_Ioo.mem_nhds ht_ioo)
    by_cases hM : |t - t₁| < 2 * r_sc
    · obtain ⟨hs1, hs2, hu_le2, hnu_le2⟩ := hs_bounds t hM
      have hxt_W := (hx_r_in_W t hM).2
      have hγm_eq : γ_m t = e.symm (x_r t) := (hev_M t hM).self_of_nhds
      have hγm_src : γ_m t ∈ e.source := by rw [hγm_eq]; exact e.map_target hxt_W.1
      have hev_ch : (e ∘ γ_m) =ᶠ[𝓝 t] x_r := by
        have ho : IsOpen {s : ℝ | |s - t₁| < 2 * r_sc} :=
          isOpen_lt (continuous_id.sub continuous_const).abs continuous_const
        filter_upwards [hev_M t hM, ho.mem_nhds hM] with s heq hs
        dsimp; rw [heq]; exact e.right_inv (hx_r_in_W s hs).2.1
      -- Compute `deriv x_r t = a • deriv y₁ (s₁_fn t) + b • deriv y₂ (s₂_fn t)`
      let u_t : ℝ := (t - t₁) / r_sc
      let a_t : ℝ := deriv cornerRamp (-u_t)
      let b_t : ℝ := deriv cornerRamp u_t
      have hs1_hd : HasDerivAt s₁_fn a_t t := by
        let g1 : ℝ → ℝ := fun s => -(s - t₁) / r_sc
        have hg1 : HasDerivAt g1 (-(1 / r_sc)) t := by
          simpa only [g1, neg_div] using
            (((hasDerivAt_id' t).sub_const t₁).fun_neg).div_const r_sc
        have hc1 : HasDerivAt (fun s => cornerRamp (g1 s))
            (deriv cornerRamp (g1 t) * (-(1 / r_sc))) t :=
          HasDerivAt.comp (h₂ := cornerRamp) (h := g1) t
            ((cornerRamp_contDiff.differentiable (by simp) (g1 t)).hasDerivAt) hg1
        have h4 : HasDerivAt s₁_fn (-(r_sc * (deriv cornerRamp (g1 t) * (-(1 / r_sc))))) t :=
          (hc1.const_mul r_sc).const_sub t₁
        have hval : -(r_sc * (deriv cornerRamp (g1 t) * (-(1 / r_sc)))) = a_t := by
          have hgt : g1 t = -u_t := by dsimp [g1, u_t]; ring
          rw [hgt]; dsimp [a_t]; field_simp [hr_pos.ne']
        rwa [hval] at h4
      have hs2_hd : HasDerivAt s₂_fn b_t t := by
        let g2 : ℝ → ℝ := fun s => (s - t₁) / r_sc
        have hg2 : HasDerivAt g2 (1 / r_sc) t := by
          simpa only [g2] using ((hasDerivAt_id' t).sub_const t₁).div_const r_sc
        have hc2 : HasDerivAt (fun s => cornerRamp (g2 s))
            (deriv cornerRamp (g2 t) * (1 / r_sc)) t :=
          HasDerivAt.comp (h₂ := cornerRamp) (h := g2) t
            ((cornerRamp_contDiff.differentiable (by simp) (g2 t)).hasDerivAt) hg2
        have h4 : HasDerivAt s₂_fn (r_sc * (deriv cornerRamp (g2 t) * (1 / r_sc))) t :=
          (hc2.const_mul r_sc).const_add t₁
        have hval : r_sc * (deriv cornerRamp (g2 t) * (1 / r_sc)) = b_t := by
          dsimp [g2, u_t, b_t]; field_simp [hr_pos.ne']
        rwa [hval] at h4
      have hy1_hd : HasDerivAt y₁ (deriv y₁ (s₁_fn t)) (s₁_fn t) :=
        ((hy₁_cd (s₁_fn t) (by linarith)).differentiableAt (by simp)).hasDerivAt
      have hy2_hd : HasDerivAt y₂ (deriv y₂ (s₂_fn t)) (s₂_fn t) :=
        ((hy₂_cd (s₂_fn t) (by linarith)).differentiableAt (by simp)).hasDerivAt
      have hxr_hd : HasDerivAt x_r
          (a_t • deriv y₁ (s₁_fn t) + b_t • deriv y₂ (s₂_fn t)) t := by
        have hc1 : HasDerivAt (fun s => y₁ (s₁_fn s)) (a_t • deriv y₁ (s₁_fn t)) t :=
          HasDerivAt.scomp t hy1_hd hs1_hd
        have hc2 : HasDerivAt (fun s => y₂ (s₂_fn s)) (b_t • deriv y₂ (s₂_fn t)) t :=
          HasDerivAt.scomp t hy2_hd hs2_hd
        exact (hc1.fun_add hc2).sub_const x₀
      have hmv_vel : mvfderiv IC₅ e (γ_m t) (curveVelocity (I := IC₅) γ_m t) =
          a_t • deriv y₁ (s₁_fn t) + b_t • deriv y₂ (s₂_fn t) := by
        rw [mvfderiv_chart_curveVelocity e he hγm_at hγm_src,
            (hxr_hd.congr_of_eventuallyEq hev_ch).deriv]
      have hab_mem : (a_t, b_t) ∈ K_ab := by
        have hb_u := deriv_cornerRamp_bounds u_t
        have hb_nu := deriv_cornerRamp_bounds (-u_t)
        have hnu_eq : -u_t = -(t - t₁) / r_sc := by dsimp [u_t]; ring
        have hnu_abs : |-u_t| ≤ 2 := by rw [hnu_eq]; exact hnu_le2
        have ha_le : a_t ≤ M_ρ :=
          le_trans (hmax_dρ (abs_le.mp hnu_abs)) (le_max_right _ _)
        have hb_le : b_t ≤ M_ρ :=
          le_trans (hmax_dρ (abs_le.mp hu_le2)) (le_max_right _ _)
        exact ⟨hb_nu.1, hb_u.1, ha_le, hb_le, hb_u.2⟩
      have hu_ball : (x_r t, deriv y₁ (s₁_fn t), deriv y₂ (s₂_fn t)) ∈
          Metric.ball (x₀, v₁, v₂) δ_u := by
        have hm1 := hball_r (show s₁_fn t ∈ Metric.ball t₁ ρ_r by
          rw [Metric.mem_ball, Real.dist_eq]; linarith)
        have hm2 := hball_r (show s₂_fn t ∈ Metric.ball t₁ ρ_r by
          rw [Metric.mem_ball, Real.dist_eq]; linarith)
        have hx_d : dist (x_r t) x₀ < δ_u := by
          have h1 : dist (x_r t) x₀ < 2 * ε_pos := (hx_r_in_W t hM).1
          have h2 : ε_pos ≤ δ_u / 3 := min_le_right _ _
          linarith
        rw [Metric.mem_ball, Prod.dist_eq, Prod.dist_eq]
        exact max_lt hx_d (max_lt hm1.1.2 hm2.2)
      have hneg := hΦ_unif _ hu_ball (a_t, b_t) hab_mem
      have he_γm : e (γ_m t) = x_r t := by rw [hγm_eq, e.right_inv hxt_W.1]
      have hg1 : S.g.form (γ_m t) (curveVelocity (I := IC₅) γ_m t)
          (curveVelocity (I := IC₅) γ_m t) =
          B (x_r t) (a_t • deriv y₁ (s₁_fn t) + b_t • deriv y₂ (s₂_fn t))
            (a_t • deriv y₁ (s₁_fn t) + b_t • deriv y₂ (s₂_fn t)) := by
        rw [← hB_eval hγm_src, he_γm, hmv_vel]
      have hg2 : S.g.form (γ_m t) (S.timeOrient.field (γ_m t))
          (curveVelocity (I := IC₅) γ_m t) =
          B (x_r t) (τ_ch (x_r t))
            (a_t • deriv y₁ (s₁_fn t) + b_t • deriv y₂ (s₂_fn t)) := by
        have htr : ∀ {p' : S.M} (hp' : p' = e.symm (x_r t)) (v : TangentSpace IC₅ p'),
            S.g.form p' (S.timeOrient.field p') v =
              B (x_r t) (τ_ch (x_r t)) (mvfderiv IC₅ e p' v) := by
          rintro _ rfl v; exact (hτ_eval hxt_W.1 v).symm
        rw [htr hγm_eq, hmv_vel]
      rw [hg1, hg2]
      exact ⟨lt_of_le_of_lt (le_max_left _ _) hneg, lt_of_le_of_lt (le_max_right _ _) hneg⟩
    · have hge2 : 2 * r_sc ≤ |t - t₁| := not_lt.mp hM
      rcases le_or_gt t t₁ with hle | hgt
      · have ht_lt : t < t₁ - (3 / 2 : ℝ) * r_sc := by
          rw [abs_of_nonpos (by linarith)] at hge2; linarith
        have hev := hev_L t ht_lt
        have hpt : γ_m t = C₁.γ t := hev.self_of_nhds
        have hvel : curveVelocity (I := IC₅) γ_m t =
            (tangentSpaceCast IC₅ (C₁.γ t) (γ_m t)) (curveVelocity (I := IC₅) C₁.γ t) := by
          unfold curveVelocity
          rw [hev.mfderiv_eq]
          rfl
        rw [hvel]
        have htr : ∀ {p' : S.M} (hp' : p' = C₁.γ t) (v : TangentSpace IC₅ (C₁.γ t)),
            S.g.form (C₁.γ t) v v < 0 ∧ S.g.form (C₁.γ t) (S.timeOrient.field (C₁.γ t)) v < 0 →
            S.g.form p' ((tangentSpaceCast IC₅ (C₁.γ t) p') v)
              ((tangentSpaceCast IC₅ (C₁.γ t) p') v) < 0 ∧
            S.g.form p' (S.timeOrient.field p')
              ((tangentSpaceCast IC₅ (C₁.γ t) p') v) < 0 := by
          rintro _ rfl _ h; exact h
        exact htr hpt _ (C₁.timelike t ⟨ht0, hle⟩)
      · have ht_gt : t₁ + (3 / 2 : ℝ) * r_sc < t := by
          rw [abs_of_pos (by linarith)] at hge2; linarith
        have hev := hev_R t ht_gt
        have hpt : γ_m t = C₂.γ t := hev.self_of_nhds
        have hvel : curveVelocity (I := IC₅) γ_m t =
            (tangentSpaceCast IC₅ (C₂.γ t) (γ_m t)) (curveVelocity (I := IC₅) C₂.γ t) := by
          unfold curveVelocity
          rw [hev.mfderiv_eq]
          rfl
        rw [hvel]
        have htr : ∀ {p' : S.M} (hp' : p' = C₂.γ t) (v : TangentSpace IC₅ (C₂.γ t)),
            S.g.form (C₂.γ t) v v < 0 ∧ S.g.form (C₂.γ t) (S.timeOrient.field (C₂.γ t)) v < 0 →
            S.g.form p' ((tangentSpaceCast IC₅ (C₂.γ t) p') v)
              ((tangentSpaceCast IC₅ (C₂.γ t) p') v) < 0 ∧
            S.g.form p' (S.timeOrient.field p')
              ((tangentSpaceCast IC₅ (C₂.γ t) p') v) < 0 := by
          rintro _ rfl _ h; exact h
        exact htr hpt _ (C₂.timelike t ⟨hgt.le, ht2⟩)

/-- Every open neighborhood `U` of `p₀ ∈ S.exterior` meets `regularExterior S`. -/
theorem exists_regularExterior_mem_open (S : SmoothVacuumBlackHoleExterior) {p₀ : S.M}
    (hp₀ : p₀ ∈ S.exterior) {U : Set S.M} (hU : IsOpen U) (hpU : p₀ ∈ U) :
    ∃ p ∈ U, p ∈ regularExterior S := by
  let s₀ := sliceTime S p₀
  let q₀ := sliceProj S p₀
  have hflow0 : sliceFlow S (s₀, q₀) = p₀ := sliceFlow_sliceFlowInv S hp₀
  let V : Set S.SliceInt := (fun q => sliceFlow S (s₀, q)) ⁻¹' U
  have hV_open : IsOpen V :=
    hU.preimage ((sliceFlow_smooth S).continuous.comp (continuous_const.prodMk continuous_id))
  have hq₀_V : q₀ ∈ V := by change sliceFlow S (s₀, q₀) ∈ U; rwa [hflow0]
  obtain ⟨q, hqV, hq_reg⟩ := (dense_sliceIntReg S).inter_open_nonempty V hV_open ⟨q₀, hq₀_V⟩
  exact ⟨sliceFlow S (s₀, q), hqV, stationFlow_mem_regularExterior S s₀ hq_reg⟩

/-- 2D perpendicular quadratic bump: for any `A ≠ 0, B ≠ 0` in `Plane` and `ε > 0`, there exists
`n : Plane` with `‖n‖ < ε` such that `(1 - s) • A + s • B + (s * (1 - s)) • n ≠ (0, 0)` on `[0, 1]`. -/
private theorem exists_quad_bump_plane {A B : Plane} (hA : A ≠ (0, 0)) (hB : B ≠ (0, 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ n : Plane, ‖n‖ < ε ∧
      ∀ s ∈ Set.Icc (0 : ℝ) 1, (1 - s) • A + s • B + (s * (1 - s)) • n ≠ (0, 0) := by
  let uA : Plane := (-A.2, A.1)
  have huA_sq : 0 < uA.1 ^ 2 + uA.2 ^ 2 := by
    dsimp [uA]
    by_contra hle; push Not at hle
    have h1 : A.1 = 0 := by nlinarith [sq_nonneg A.1, sq_nonneg A.2]
    have h2 : A.2 = 0 := by nlinarith [sq_nonneg A.1, sq_nonneg A.2]
    exact hA (Prod.ext h1 h2)
  let v : Plane := if 0 ≤ B.1 * uA.1 + B.2 * uA.2 then uA else -uA
  have hv_props : A.1 * v.1 + A.2 * v.2 = 0 ∧
      0 ≤ B.1 * v.1 + B.2 * v.2 ∧ 0 < v.1 ^ 2 + v.2 ^ 2 := by
    dsimp [v]
    split_ifs with hdot
    · exact ⟨by dsimp [uA]; ring, hdot, huA_sq⟩
    · refine ⟨by dsimp [uA]; ring, ?_, by dsimp [uA]; nlinarith⟩
      simp only [Prod.fst_neg, Prod.snd_neg]; linarith
  let c : ℝ := ε / (2 * (|v.1| + |v.2| + 1))
  have hc_pos : 0 < c := div_pos hε (by positivity)
  let n : Plane := c • v
  have hn_norm : ‖n‖ < ε := by
    rw [Prod.norm_def]
    have h1 : |n.1| ≤ c * (|v.1| + |v.2|) := by
      dsimp [n]; rw [abs_mul, abs_of_pos hc_pos]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (abs_nonneg _)) hc_pos.le
    have h2 : |n.2| ≤ c * (|v.1| + |v.2|) := by
      dsimp [n]; rw [abs_mul, abs_of_pos hc_pos]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (abs_nonneg _)) hc_pos.le
    have hlt : c * (|v.1| + |v.2|) < ε := by
      dsimp [c]
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith [abs_nonneg v.1, abs_nonneg v.2]
    exact lt_of_le_of_lt (max_le h1 h2) hlt
  refine ⟨n, hn_norm, fun s ⟨hs0, hs1⟩ => ?_⟩
  rcases eq_or_lt_of_le hs0 with rfl | hs_pos
  · simpa using hA
  · rcases eq_or_lt_of_le hs1 with rfl | hs_lt1
    · simpa using hB
    · intro h0
      let P : Plane := (1 - s) • A + s • B + (s * (1 - s)) • n
      have hP0 : P.1 * v.1 + P.2 * v.2 = 0 := by
        change P = (0, 0) at h0; rw [h0]; simp
      have hP_pos : 0 < P.1 * v.1 + P.2 * v.2 := by
        have hexp : P.1 * v.1 + P.2 * v.2 =
            (1 - s) * (A.1 * v.1 + A.2 * v.2) + s * (B.1 * v.1 + B.2 * v.2) +
              (s * (1 - s) * c) * (v.1 ^ 2 + v.2 ^ 2) := by
          dsimp [P, n]; ring
        rw [hexp, hv_props.1, mul_zero, zero_add]
        have h1 : 0 ≤ s * (B.1 * v.1 + B.2 * v.2) := mul_nonneg hs_pos.le hv_props.2.1
        have h2 : 0 < (s * (1 - s) * c) * (v.1 ^ 2 + v.2 ^ 2) :=
          mul_pos (mul_pos (mul_pos hs_pos (sub_pos.mpr hs_lt1)) hc_pos) hv_props.2.2
        linarith
      linarith

/-- Unified local slice chart around any `q₀ : S.SliceInt` (regular, open-axis, or axis-corner)
supporting arbitrarily small quadratic perturbations that keep regular-endpoint segments inside
`sliceIntReg S`. -/
theorem exists_slice_avoiding_chart (S : SmoothVacuumBlackHoleExterior) (q₀ : S.SliceInt) :
    ∃ (η : ℝ) (V₄ : Set S.SliceInt) (Φ4 : Coord4 → S.SliceInt) (Ψ4 : S.SliceInt → Coord4),
      0 < η ∧ IsOpen V₄ ∧ q₀ ∈ V₄ ∧ Φ4 0 = q₀ ∧ Ψ4 q₀ = 0 ∧
      ContMDiffOn 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) ∞ Φ4 (Metric.ball 0 η) ∧
      ContMDiffOn 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) ∞ Ψ4 V₄ ∧
      (∀ z ∈ Metric.ball 0 η, Φ4 z ∈ V₄ ∧ Ψ4 (Φ4 z) = z) ∧
      (∀ q ∈ V₄, Ψ4 q ∈ Metric.ball 0 η ∧ Φ4 (Ψ4 q) = q) ∧
      (∀ {x y : Coord4} {r_b : ℝ}, r_b ≤ η →
        x ∈ Metric.ball 0 r_b → y ∈ Metric.ball 0 r_b →
        Φ4 x ∈ sliceIntReg S → Φ4 y ∈ sliceIntReg S →
        ∀ ε > 0, ∃ w : Coord4, ‖w‖ < ε ∧
          ∀ s ∈ Set.Icc (0 : ℝ) 1,
            (1 - s) • x + s • y + (s * (1 - s)) • w ∈ Metric.ball 0 r_b ∧
              Φ4 ((1 - s) • x + s • y + (s * (1 - s)) • w) ∈ sliceIntReg S) := by
  have hball_quad : ∀ {x y w : Coord4} {r_b : ℝ},
      x ∈ Metric.ball 0 r_b → y ∈ Metric.ball 0 r_b →
      ‖w‖ < r_b - max ‖x‖ ‖y‖ →
      ∀ s ∈ Set.Icc (0 : ℝ) 1,
        (1 - s) • x + s • y + (s * (1 - s)) • w ∈ Metric.ball 0 r_b := by
    intro x y w r_b hx hy hw s ⟨hs0, hs1⟩
    rw [Metric.mem_ball, dist_zero_right] at hx hy ⊢
    let m := max ‖x‖ ‖y‖
    have hs_prod : |s * (1 - s)| ≤ 1 := by
      rw [abs_of_nonneg (mul_nonneg hs0 (by linarith))]
      nlinarith
    calc ‖(1 - s) • x + s • y + (s * (1 - s)) • w‖
        ≤ ‖(1 - s) • x + s • y‖ + ‖(s * (1 - s)) • w‖ := norm_add_le _ _
      _ ≤ ‖(1 - s) • x‖ + ‖s • y‖ + |s * (1 - s)| * ‖w‖ := by
          gcongr
          · exact norm_add_le _ _
          · rw [norm_smul, Real.norm_eq_abs]
      _ = (1 - s) * ‖x‖ + s * ‖y‖ + |s * (1 - s)| * ‖w‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg hs0]
      _ ≤ (1 - s) * m + s * m + 1 * ‖w‖ := by
          gcongr
          · exact le_max_left _ _
          · exact le_max_right _ _
      _ = m + ‖w‖ := by ring
      _ < r_b := by dsimp [m]; linarith
  by_cases hreg : q₀ ∈ sliceIntReg S
  · let e := chartAt Coord4 q₀
    have he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, Coord4) ∞ S.SliceInt :=
      IsManifold.chart_mem_maximalAtlas q₀
    have hq₀_src : q₀ ∈ e.source := mem_chart_source Coord4 q₀
    let x₀ : Coord4 := e q₀
    let W : Set Coord4 := e.target ∩ e.symm ⁻¹' sliceIntReg S
    have hW_open : IsOpen W :=
      e.continuousOn_invFun.isOpen_inter_preimage e.open_target (isOpen_sliceIntReg S)
    have hx₀_W : x₀ ∈ W := ⟨e.map_source hq₀_src, by change e.symm (e q₀) ∈ sliceIntReg S; rw [e.left_inv hq₀_src]; exact hreg⟩
    obtain ⟨η, hη_pos, hball_W⟩ := Metric.isOpen_iff.mp hW_open x₀ hx₀_W
    let Φ4 : Coord4 → S.SliceInt := fun z => e.symm (x₀ + z)
    let Ψ4 : S.SliceInt → Coord4 := fun q => e q - x₀
    let V₄ : Set S.SliceInt := e.source ∩ e ⁻¹' Metric.ball x₀ η
    have hV₄_open : IsOpen V₄ :=
      e.continuousOn.isOpen_inter_preimage e.open_source Metric.isOpen_ball
    have hq₀_V₄ : q₀ ∈ V₄ := ⟨hq₀_src, Metric.mem_ball_self hη_pos⟩
    have hshift_ball : ∀ z ∈ Metric.ball (0 : Coord4) η, x₀ + z ∈ Metric.ball x₀ η := by
      intro z hz; simpa [Metric.mem_ball, dist_eq_norm] using hz
    refine ⟨η, V₄, Φ4, Ψ4, hη_pos, hV₄_open, hq₀_V₄,
      by dsimp [Φ4, x₀]; rw [add_zero, e.left_inv hq₀_src],
      by dsimp [Ψ4, x₀]; exact sub_self _,
      ?_, ?_, ?_, ?_, ?_⟩
    · intro z hz
      have hxz : x₀ + z ∈ e.target := (hball_W (hshift_ball z hz)).1
      exact ((contMDiffAt_symm_of_mem_maximalAtlas he hxz).comp z
        (contDiff_const.add contDiff_id).contMDiff.contMDiffAt).contMDiffWithinAt
    · intro q hq
      exact (((contDiff_id.sub contDiff_const).contMDiff.contMDiffAt).comp q
        (contMDiffAt_of_mem_maximalAtlas he hq.1)).contMDiffWithinAt
    · intro z hz
      have hxb := hshift_ball z hz
      have hxt := (hball_W hxb).1
      refine ⟨⟨e.map_target hxt, by change e (e.symm (x₀ + z)) ∈ Metric.ball x₀ η; rwa [e.right_inv hxt]⟩, ?_⟩
      dsimp [Φ4, Ψ4]; rw [e.right_inv hxt]; abel
    · intro q hq
      have hzb : e q - x₀ ∈ Metric.ball (0 : Coord4) η := by
        simpa [Metric.mem_ball, dist_eq_norm] using hq.2
      refine ⟨hzb, ?_⟩
      dsimp [Φ4, Ψ4]; rw [add_sub_cancel, e.left_inv hq.1]
    · intro x y r_b hrb hx hy _ _ ε hε
      have hm_lt : max ‖x‖ ‖y‖ < r_b :=
        max_lt (by simpa [Metric.mem_ball, dist_zero_right] using hx)
          (by simpa [Metric.mem_ball, dist_zero_right] using hy)
      refine ⟨0, by simpa using hε, fun s hs => ?_⟩
      have hmem := hball_quad (w := 0) hx hy (by rw [norm_zero]; linarith) s hs
      refine ⟨hmem, ?_⟩
      exact (hball_W (hshift_ball _ (Metric.ball_subset_ball hrb hmem))).2
  · by_cases hcor : S.sliceMarking.map q₀ ∈ axisCorners S
    · obtain ⟨vL, vR, ⟨C⟩⟩ := rawAxisCornerChart_exists S hcor
      let Ω4 : Set Coord4 := {w : Coord4 | ∑ i : Fin 4, w i ^ 2 < C.r_euc ^ 2}
      have hΩ4_open : IsOpen Ω4 :=
        isOpen_lt (continuous_finsetSum Finset.univ fun i _ => (continuous_apply i).pow 2)
          continuous_const
      have h0_Ω4 : (0 : Coord4) ∈ Ω4 := by simp [Ω4, sq_pos_of_pos C.r_euc_pos]
      obtain ⟨η, V₄, Ψ4, hη_pos, hball_Ω4, hV₄_open, hF0_V₄, himg, _, hleft, hright,
        hΦ_sm, hΨ_sm, _⟩ :=
        local_diffeo_of_bijective_mfderiv rfl hΩ4_open h0_Ω4 C.sliceMap_smooth
          (C.sliceMap_diffeo 0 h0_Ω4)
      have hq₀_V₄ : q₀ ∈ V₄ := C.sliceMap_zero ▸ hF0_V₄
      have hΨ0 : Ψ4 q₀ = 0 := by
        rw [← C.sliceMap_zero]; exact hleft 0 (Metric.mem_ball_self hη_pos)
      refine ⟨η, V₄, C.sliceMap, Ψ4, hη_pos, hV₄_open, hq₀_V₄, C.sliceMap_zero, hΨ0,
        hΦ_sm, hΨ_sm,
        fun z hz => ⟨himg ▸ ⟨z, hz, rfl⟩, hleft z hz⟩,
        fun q hq => ⟨by obtain ⟨z, hz, rfl⟩ := himg ▸ hq; rwa [hleft z hz], hright q hq⟩, ?_⟩
      intro x y r_b hrb hx hy hx_reg hy_reg ε hε
      have hm_lt : max ‖x‖ ‖y‖ < r_b :=
        max_lt (by simpa [Metric.mem_ball, dist_zero_right] using hx)
          (by simpa [Metric.mem_ball, dist_zero_right] using hy)
      let ε' : ℝ := min ε ((r_b - max ‖x‖ ‖y‖) / 2)
      have hε'_pos : 0 < ε' := lt_min hε (by linarith)
      have hx_pair := (C.sliceMap_regular_iff x (hball_Ω4 (Metric.ball_subset_ball hrb hx))).mp hx_reg
      have hy_pair := (C.sliceMap_regular_iff y (hball_Ω4 (Metric.ball_subset_ball hrb hy))).mp hy_reg
      have hne_of_or : ∀ {a b : ℝ}, (a ≠ 0 ∨ b ≠ 0) ↔ (a, b) ≠ (0, 0) := by
        intro a b; constructor
        · rintro (ha | hb) h
          · exact ha (congrArg Prod.fst h)
          · exact hb (congrArg Prod.snd h)
        · intro h; by_contra hnot; push Not at hnot; exact h (Prod.ext hnot.1 hnot.2)
      obtain ⟨n₁, hn₁_lt, hn₁_av⟩ := exists_quad_bump_plane
        (hne_of_or.mp hx_pair.1) (hne_of_or.mp hy_pair.1) hε'_pos
      obtain ⟨n₂, hn₂_lt, hn₂_av⟩ := exists_quad_bump_plane
        (hne_of_or.mp hx_pair.2) (hne_of_or.mp hy_pair.2) hε'_pos
      let w : Coord4 := ![n₁.1, n₁.2, n₂.1, n₂.2]
      have hw_lt_ε' : ‖w‖ < ε' := by
        rw [pi_norm_lt_iff hε'_pos]
        rw [Prod.norm_def] at hn₁_lt hn₂_lt
        intro i; fin_cases i
        · simpa [w, Real.norm_eq_abs] using lt_of_le_of_lt (le_max_left _ _) hn₁_lt
        · simpa [w, Real.norm_eq_abs] using lt_of_le_of_lt (le_max_right _ _) hn₁_lt
        · simpa [w, Real.norm_eq_abs] using lt_of_le_of_lt (le_max_left _ _) hn₂_lt
        · simpa [w, Real.norm_eq_abs] using lt_of_le_of_lt (le_max_right _ _) hn₂_lt
      refine ⟨w, lt_of_lt_of_le hw_lt_ε' (min_le_left _ _), fun s hs => ?_⟩
      have hmem := hball_quad hx hy
        (lt_of_lt_of_le hw_lt_ε' (le_trans (min_le_right _ _) (by linarith))) s hs
      refine ⟨hmem, ?_⟩
      rw [show C.sliceMap ((1 - s) • x + s • y + (s * (1 - s)) • w) ∈ sliceIntReg S ↔
          S.sliceMarking.map (C.sliceMap ((1 - s) • x + s • y + (s * (1 - s)) • w)) ∈ regularExterior S from Iff.rfl,
          C.sliceMap_regular_iff _ (hball_Ω4 (Metric.ball_subset_ball hrb hmem))]
      have hp1 : (((1 - s) • x + s • y + (s * (1 - s)) • w) 0,
          ((1 - s) • x + s • y + (s * (1 - s)) • w) 1) =
          (1 - s) • (x 0, x 1) + s • (y 0, y 1) + (s * (1 - s)) • n₁ := by ext <;> simp [w]
      have hp2 : (((1 - s) • x + s • y + (s * (1 - s)) • w) 2,
          ((1 - s) • x + s • y + (s * (1 - s)) • w) 3) =
          (1 - s) • (x 2, x 3) + s • (y 2, y 3) + (s * (1 - s)) • n₂ := by ext <;> simp [w]
      exact ⟨hne_of_or.mpr (hp1 ▸ hn₁_av s hs), hne_of_or.mpr (hp2 ▸ hn₂_av s hs)⟩
    · obtain ⟨v, ⟨C⟩⟩ := openAxisSliceChart_exists S hreg hcor
      let Ω4 : Set Coord4 := {z : Coord4 | z 1 ^ 2 + z 2 ^ 2 < C.δ ^ 2 ∧ |z 3| < C.δ}
      have hΩ4_open : IsOpen Ω4 :=
        (isOpen_lt (((continuous_apply (1 : Fin 4)).pow 2).add ((continuous_apply (2 : Fin 4)).pow 2))
          continuous_const).inter (isOpen_lt (continuous_apply (3 : Fin 4)).abs continuous_const)
      have h0_Ω4 : (0 : Coord4) ∈ Ω4 := by simp [Ω4, C.δ_pos, sq_pos_of_pos C.δ_pos]
      let F4 : Coord4 → S.SliceInt := fun z =>
        axialSlice S ((C.u.1 : ℝ) * z 0) ((C.u.2 : ℝ) * z 0) (C.sliceMap (z 1, z 2, z 3))
      have hF4_0 : F4 0 = q₀ := by
        dsimp [F4]; rw [mul_zero, mul_zero, C.sliceMap_zero, axialSlice_zero]
      have hF4_sm : ContMDiffOn 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) ∞ F4 Ω4 := by
        have hp123 : ContDiff ℝ ∞ (fun z : Coord4 => (z 1, z 2, z 3)) :=
          (contDiff_apply ℝ (fun _ : Fin 4 => ℝ) 1).prodMk
            ((contDiff_apply ℝ (fun _ : Fin 4 => ℝ) 2).prodMk
              (contDiff_apply ℝ (fun _ : Fin 4 => ℝ) 3))
        have hp0 : ContMDiffOn 𝓘(ℝ, Coord4) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ∞
            (fun z : Coord4 => ((C.u.1 : ℝ) * z 0, (C.u.2 : ℝ) * z 0)) Ω4 :=
          ((contDiff_const.mul (contDiff_apply ℝ (fun _ : Fin 4 => ℝ) 0)).contMDiff.contMDiffOn).prodMk
            ((contDiff_const.mul (contDiff_apply ℝ (fun _ : Fin 4 => ℝ) 0)).contMDiff.contMDiffOn)
        exact (axialSlice_smooth S).comp_contMDiffOn
          (hp0.prodMk (C.sliceMap_smooth.comp hp123.contMDiff.contMDiffOn fun _ hz => hz))
      have h04_eq : (![0, 0, 0, 0] : Coord4) = 0 := by ext i; fin_cases i <;> rfl
      have hF4_bij : Function.Bijective (mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) F4 0) := by
        rw [← h04_eq]; exact C.F4_diffeo (0, 0, 0) (by simp [sq_pos_of_pos C.δ_pos]) (by simp [C.δ_pos])
      obtain ⟨η, V₄, Ψ4, hη_pos, hball_Ω4, hV₄_open, hF0_V₄, himg, _, hleft, hright,
        hΦ_sm, hΨ_sm, _⟩ :=
        local_diffeo_of_bijective_mfderiv rfl hΩ4_open h0_Ω4 hF4_sm hF4_bij
      have hq₀_V₄ : q₀ ∈ V₄ := hF4_0 ▸ hF0_V₄
      have hΨ0 : Ψ4 q₀ = 0 := by
        rw [← hF4_0]; exact hleft 0 (Metric.mem_ball_self hη_pos)
      have hF4_reg_iff : ∀ z ∈ Ω4, F4 z ∈ sliceIntReg S ↔ (z 1, z 2) ≠ (0, 0) := by
        intro z hz
        have hax_iff : F4 z ∈ sliceIntReg S ↔ C.sliceMap (z 1, z 2, z 3) ∈ sliceIntReg S := by
          constructor
          · intro h1
            have h1' : S.sliceMarking.map (F4 z) ∈ regularExterior S := h1
            dsimp [F4] at h1'
            rw [sliceMarking_axialSlice] at h1'
            have := axialFlow_mem_regularExterior S (-((C.u.1 : ℝ) * z 0)) (-((C.u.2 : ℝ) * z 0)) h1'
            rw [← S.axial_add, neg_add_cancel, neg_add_cancel, S.axial_zero] at this
            exact this
          · intro h1
            dsimp [F4, sliceIntReg]
            rw [sliceMarking_axialSlice]
            exact axialFlow_mem_regularExterior S _ _ h1
        rw [hax_iff]
        change S.sliceMarking.map (C.sliceMap (z 1, z 2, z 3)) ∈ regularExterior S ↔ _
        rw [C.sliceMap_regular_iff (z 1, z 2, z 3) hz.1 hz.2]
        constructor
        · rintro (h1 | h2) h
          · exact h1 (congrArg Prod.fst h)
          · exact h2 (congrArg Prod.snd h)
        · intro h; by_contra hnot; push Not at hnot; exact h (Prod.ext hnot.1 hnot.2)
      refine ⟨η, V₄, F4, Ψ4, hη_pos, hV₄_open, hq₀_V₄, hF4_0, hΨ0,
        hΦ_sm, hΨ_sm,
        fun z hz => ⟨himg ▸ ⟨z, hz, rfl⟩, hleft z hz⟩,
        fun q hq => ⟨by obtain ⟨z, hz, rfl⟩ := himg ▸ hq; rwa [hleft z hz], hright q hq⟩, ?_⟩
      intro x y r_b hrb hx hy hx_reg hy_reg ε hε
      have hm_lt : max ‖x‖ ‖y‖ < r_b :=
        max_lt (by simpa [Metric.mem_ball, dist_zero_right] using hx)
          (by simpa [Metric.mem_ball, dist_zero_right] using hy)
      let ε' : ℝ := min ε ((r_b - max ‖x‖ ‖y‖) / 2)
      have hε'_pos : 0 < ε' := lt_min hε (by linarith)
      have hx12 := (hF4_reg_iff x (hball_Ω4 (Metric.ball_subset_ball hrb hx))).mp hx_reg
      have hy12 := (hF4_reg_iff y (hball_Ω4 (Metric.ball_subset_ball hrb hy))).mp hy_reg
      obtain ⟨n, hn_lt, hn_av⟩ := exists_quad_bump_plane hx12 hy12 hε'_pos
      let w : Coord4 := ![0, n.1, n.2, 0]
      have hw_lt_ε' : ‖w‖ < ε' := by
        rw [pi_norm_lt_iff hε'_pos]
        rw [Prod.norm_def] at hn_lt
        intro i; fin_cases i
        · simp [w, hε'_pos]
        · simpa [w, Real.norm_eq_abs] using lt_of_le_of_lt (le_max_left _ _) hn_lt
        · simpa [w, Real.norm_eq_abs] using lt_of_le_of_lt (le_max_right _ _) hn_lt
        · simp [w, hε'_pos]
      refine ⟨w, lt_of_lt_of_le hw_lt_ε' (min_le_left _ _), fun s hs => ?_⟩
      have hmem := hball_quad hx hy
        (lt_of_lt_of_le hw_lt_ε' (le_trans (min_le_right _ _) (by linarith))) s hs
      refine ⟨hmem, ?_⟩
      rw [hF4_reg_iff _ (hball_Ω4 (Metric.ball_subset_ball hrb hmem))]
      have hp12 : (((1 - s) • x + s • y + (s * (1 - s)) • w) 1,
          ((1 - s) • x + s • y + (s * (1 - s)) • w) 2) =
          (1 - s) • (x 1, x 2) + s • (y 1, y 2) + (s * (1 - s)) • n := by ext <;> simp [w]
      exact hp12 ▸ hn_av s hs

end CrossingCurveAndTheoremB

section PerturbationAndCompletion

private theorem contDiffAt_deriv_prod4 {f : ℝ → ℝ × Coord4} {t : ℝ}
    (hf : ContDiffAt ℝ ∞ f t) :
    ContDiffAt ℝ ∞ (deriv f) t := by
  have heq : deriv f = fun u => (fderiv ℝ f u) (1 : ℝ) := funext fun _ => rfl
  rw [heq]
  exact (ContinuousLinearMap.apply ℝ (ℝ × Coord4) (1 : ℝ)).contDiff.contDiffAt.comp t
    (hf.fderiv_right (m := (⊤ : ℕ∞)) (by simp))

private theorem continuousAt_pull_max
    (B : Coord5 → Coord5 →L[ℝ] Coord5 →L[ℝ] ℝ)
    (τ_ch : Coord5 → Coord5)
    (F : ℝ × Coord4 → Coord5)
    {u₀ v₀ : ℝ × Coord4}
    (hB : ContinuousAt B (F u₀))
    (hτ : ContinuousAt τ_ch (F u₀))
    (hF : ContDiffAt ℝ ∞ F u₀) :
    ContinuousAt (fun p : (ℝ × Coord4) × (ℝ × Coord4) =>
      max (B (F p.1) (fderiv ℝ F p.1 p.2) (fderiv ℝ F p.1 p.2))
          (B (F p.1) (τ_ch (F p.1)) (fderiv ℝ F p.1 p.2))) (u₀, v₀) := by
  have hFc : ContinuousAt (fun p : (ℝ × Coord4) × (ℝ × Coord4) => F p.1) (u₀, v₀) :=
    ContinuousAt.comp (f := Prod.fst) hF.continuousAt continuous_fst.continuousAt
  have hBc : ContinuousAt (fun p : (ℝ × Coord4) × (ℝ × Coord4) => B (F p.1)) (u₀, v₀) :=
    ContinuousAt.comp (f := fun p : (ℝ × Coord4) × (ℝ × Coord4) => F p.1) hB hFc
  have hτc : ContinuousAt (fun p : (ℝ × Coord4) × (ℝ × Coord4) => τ_ch (F p.1)) (u₀, v₀) :=
    ContinuousAt.comp (f := fun p : (ℝ × Coord4) × (ℝ × Coord4) => F p.1) hτ hFc
  have hdf : ContinuousAt (fderiv ℝ F) u₀ :=
    (hF.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).continuousAt
  have hvec : ContinuousAt (fun p : (ℝ × Coord4) × (ℝ × Coord4) => fderiv ℝ F p.1 p.2) (u₀, v₀) :=
    (ContinuousAt.comp (f := Prod.fst) hdf continuous_fst.continuousAt).clm_apply
      continuous_snd.continuousAt
  exact ((hBc.clm_apply hvec).clm_apply hvec).max ((hBc.clm_apply hτc).clm_apply hvec)

set_option maxHeartbeats 400000 in
/-- Local axis-avoiding tube around any point `tStar ∈ [c.start, c.finish]` of a future-timelike
curve piece `c` in `S.exterior`: there exists `δ_t > 0` such that every short sub-segment
`[t_L, t_R] ⊆ [c.start, c.finish] ∩ (tStar - δ_t, tStar + δ_t)` (`t_L < t_R`) admits open endpoint
neighborhoods `(V_L, V_R)` around `(c.curve t_L, c.curve t_R)` whose regular points can be joined
by a smooth axis-avoiding future-timelike curve `RegTimelikeCurveOn S q_L q_R 0 1`. -/
private theorem exists_local_regTimelike_tube (S : SmoothVacuumBlackHoleExterior)
    {p₁ p₂ : S.M} (c : SmoothCurvePiece IC₅ p₁ p₂)
    (htl : c.IsFutureTimelike S.timeOrient)
    (hsub : MapsTo c.curve (Set.Icc c.start c.finish) S.exterior)
    {tStar : ℝ} (htStar : tStar ∈ Set.Icc c.start c.finish) :
    ∃ δ_t : ℝ, 0 < δ_t ∧
      ∀ {t_L t_R : ℝ}, t_L ∈ Set.Icc c.start c.finish → t_R ∈ Set.Icc c.start c.finish →
        t_L < t_R → |t_L - tStar| < δ_t → |t_R - tStar| < δ_t →
        ∃ (V_L V_R : Set S.M), IsOpen V_L ∧ c.curve t_L ∈ V_L ∧
          IsOpen V_R ∧ c.curve t_R ∈ V_R ∧
          ∀ q_L ∈ V_L ∩ regularExterior S, ∀ q_R ∈ V_R ∩ regularExterior S,
            Nonempty (RegTimelikeCurveOn S q_L q_R 0 1) := by
  let rStar : S.M := c.curve tStar
  have hrStar_ext : rStar ∈ S.exterior := hsub htStar
  let sStar : ℝ := sliceTime S rStar
  let qStar : S.SliceInt := sliceProj S rStar
  obtain ⟨η, V₄, Φ4, Ψ4, hη_pos, hV₄_open, hqStar_V₄, hΦ4_0, hΨ4_0,
    hΦ4_sm, hΨ4_sm, hΦΨ4, hΨΦ4, hquad4⟩ := exists_slice_avoiding_chart S qStar
  let Ω₅ : Set (ℝ × Coord4) := Set.Ioo (-1 : ℝ) 1 ×ˢ Metric.ball (0 : Coord4) η
  have hΩ₅_open : IsOpen Ω₅ := isOpen_Ioo.prod Metric.isOpen_ball
  have h0_Ω₅ : ((0 : ℝ), (0 : Coord4)) ∈ Ω₅ :=
    ⟨⟨by norm_num, by norm_num⟩, Metric.mem_ball_self hη_pos⟩
  let Φ5 : ℝ × Coord4 → S.M := fun u => sliceFlow S (sStar + u.1, Φ4 u.2)
  have hΦ5_0 : Φ5 (0, 0) = rStar := by
    dsimp [Φ5]; rw [add_zero, hΦ4_0]; exact sliceFlow_sliceFlowInv S hrStar_ext
  have hΦ5_sm : ContMDiffOn 𝓘(ℝ, ℝ × Coord4) IC₅ ∞ Φ5 Ω₅ := by
    have h1 : ContMDiffOn 𝓘(ℝ, ℝ × Coord4) 𝓘(ℝ, ℝ) ∞
        (fun u : ℝ × Coord4 => sStar + u.1) Ω₅ :=
      (contDiff_const.add contDiff_fst).contMDiff.contMDiffOn
    have h2 : ContMDiffOn 𝓘(ℝ, ℝ × Coord4) 𝓘(ℝ, Coord4) ∞
        (fun u : ℝ × Coord4 => Φ4 u.2) Ω₅ :=
      hΦ4_sm.comp contDiff_snd.contMDiff.contMDiffOn fun _ hu => hu.2
    exact (sliceFlow_smooth S).comp_contMDiffOn (h1.prodMk h2)
  let W₅ : Set S.M :=
    S.exterior ∩ (fun p => (sliceTime S p - sStar, sliceProj S p)) ⁻¹' (Set.Ioo (-1 : ℝ) 1 ×ˢ V₄)
  have hst_sm : ContMDiffOn IC₅ 𝓘(ℝ, ℝ) ∞ (sliceTime S) S.exterior :=
    contMDiff_fst.comp_contMDiffOn (sliceFlowInv_smoothOn S)
  have hsp_sm : ContMDiffOn IC₅ 𝓘(ℝ, Coord4) ∞ (sliceProj S) S.exterior :=
    contMDiff_snd.comp_contMDiffOn (sliceFlowInv_smoothOn S)
  have hW₅_open : IsOpen W₅ := by
    have hc : ContinuousOn (fun p => (sliceTime S p - sStar, sliceProj S p)) S.exterior :=
      (hst_sm.continuousOn.sub continuousOn_const).prodMk hsp_sm.continuousOn
    exact hc.isOpen_inter_preimage (isOpen_exterior S) (isOpen_Ioo.prod hV₄_open)
  have hrStar_W₅ : rStar ∈ W₅ := by
    refine ⟨hrStar_ext, ⟨?_, hqStar_V₄⟩⟩
    change -1 < sStar - sStar ∧ sStar - sStar < 1
    rw [sub_self]; norm_num
  let Ψ5 : S.M → ℝ × Coord4 := fun p => (sliceTime S p - sStar, Ψ4 (sliceProj S p))
  have hΨ5_r : Ψ5 rStar = (0, 0) := by
    dsimp [Ψ5, sStar, qStar]; rw [sub_self, hΨ4_0]
  have hΨ5_sm : ContMDiffOn IC₅ 𝓘(ℝ, ℝ × Coord4) ∞ Ψ5 W₅ := by
    have h1 : ContMDiffOn IC₅ 𝓘(ℝ, ℝ) ∞ (fun p => sliceTime S p - sStar) W₅ :=
      ((contDiff_id.sub contDiff_const).contMDiff).comp_contMDiffOn
        (hst_sm.mono fun _ hp => hp.1)
    have h2 : ContMDiffOn IC₅ 𝓘(ℝ, Coord4) ∞ (fun p => Ψ4 (sliceProj S p)) W₅ :=
      hΨ4_sm.comp (hsp_sm.mono fun _ hp => hp.1) fun _ hp => hp.2.2
    have h1' := (ContinuousLinearMap.inl ℝ ℝ Coord4).contDiff.contMDiff.comp_contMDiffOn h1
    have h2' := (ContinuousLinearMap.inr ℝ ℝ Coord4).contDiff.contMDiff.comp_contMDiffOn h2
    exact (h1'.add h2').congr fun p _ => by ext <;> simp [Ψ5]
  have hΨΦ5 : ∀ p ∈ W₅, Ψ5 p ∈ Ω₅ ∧ Φ5 (Ψ5 p) = p := by
    intro p hp
    refine ⟨⟨hp.2.1, (hΨΦ4 _ hp.2.2).1⟩, ?_⟩
    dsimp [Φ5, Ψ5]
    rw [add_sub_cancel, (hΨΦ4 _ hp.2.2).2]
    exact sliceFlow_sliceFlowInv S hp.1
  have hΦΨ5 : ∀ u ∈ Ω₅, Φ5 u ∈ W₅ ∧ Ψ5 (Φ5 u) = u := by
    intro ⟨τ, z⟩ ⟨hτ, hz⟩
    have hinv : sliceFlowInv S (Φ5 (τ, z)) = (sStar + τ, Φ4 z) :=
      sliceFlowInv_sliceFlow S (sStar + τ, Φ4 z)
    have hst : sliceTime S (Φ5 (τ, z)) = sStar + τ := congrArg Prod.fst hinv
    have hsp : sliceProj S (Φ5 (τ, z)) = Φ4 z := congrArg Prod.snd hinv
    refine ⟨⟨sliceFlow_mem_exterior S _, ⟨by dsimp only; rw [hst, add_sub_cancel_left]; exact hτ,
      by dsimp only; rw [hsp]; exact (hΦΨ4 z hz).1⟩⟩, ?_⟩
    dsimp [Ψ5]; rw [hst, hsp, add_sub_cancel_left, (hΦΨ4 z hz).2]
  have hΦ5_reg : ∀ u ∈ Ω₅, Φ4 u.2 ∈ sliceIntReg S → Φ5 u ∈ regularExterior S :=
    fun u _ hreg => stationFlow_mem_regularExterior S (sStar + u.1) hreg
  have hΨ5_reg : ∀ p ∈ W₅ ∩ regularExterior S, Φ4 (Ψ5 p).2 ∈ sliceIntReg S := by
    intro p ⟨hpW, hpR⟩
    dsimp [Ψ5]; rw [(hΨΦ4 _ hpW.2.2).2]
    exact sliceProj_mem_sliceIntReg S hpR
  -- Pull back metric and time-orientation via `e = chartAt Coord5 rStar` around `(0, 0) ∈ Ω₅`
  let e := chartAt Coord5 rStar
  have he : e ∈ IsManifold.maximalAtlas IC₅ ∞ S.M := IsManifold.chart_mem_maximalAtlas rStar
  have hrStar_src : rStar ∈ e.source := mem_chart_source Coord5 rStar
  let Ω₅' : Set (ℝ × Coord4) := Ω₅ ∩ Φ5 ⁻¹' e.source
  have hΩ₅'_open : IsOpen Ω₅' :=
    (hΦ5_sm.continuousOn).isOpen_inter_preimage hΩ₅_open e.open_source
  have h0_Ω₅' : ((0 : ℝ), (0 : Coord4)) ∈ Ω₅' := ⟨h0_Ω₅, by change Φ5 (0, 0) ∈ e.source; rwa [hΦ5_0]⟩
  let F_ch : ℝ × Coord4 → Coord5 := e ∘ Φ5
  have hF_ch_cd : ContDiffOn ℝ ∞ F_ch Ω₅' := by
    intro u hu
    have h1 : ContMDiffAt 𝓘(ℝ, ℝ × Coord4) IC₅ ∞ Φ5 u :=
      hΦ5_sm.contMDiffAt (hΩ₅_open.mem_nhds hu.1)
    have h2 : ContMDiffAt IC₅ IC₅ ∞ (e : S.M → Coord5) (Φ5 u) :=
      contMDiffAt_of_mem_maximalAtlas he hu.2
    exact (contMDiffAt_iff_contDiffAt.mp (h2.comp u h1)).contDiffWithinAt
  let B : Coord5 → Coord5 →L[ℝ] Coord5 →L[ℝ] ℝ :=
    AtlasChart.metricInChart S.g.toPseudoRiemannianMetric e
  have hB_cont : ContinuousOn B e.target :=
    (AtlasChart.metricInChart_smooth S.g.toPseudoRiemannianMetric e he).continuousOn
  let τ_ch : Coord5 → Coord5 := fun y =>
    mvfderiv IC₅ e (e.symm y) (S.timeOrient.field (e.symm y))
  have hτ_ch_cont : ContinuousOn τ_ch e.target := by
    intro y hy
    have hsymm_c : ContinuousAt e.symm y :=
      (contMDiffAt_symm_of_mem_maximalAtlas he hy).continuousAt
    have hsec_c : ContinuousAt (fun x => TotalSpace.mk' Coord5 x (S.timeOrient.field x)) (e.symm y) :=
      S.timeOrient.continuous.continuousAt
    have htm_sm : ContMDiffAt IC₅.tangent IC₅.tangent ∞ (tangentMap IC₅ IC₅ e)
        (TotalSpace.mk' Coord5 (e.symm y) (S.timeOrient.field (e.symm y))) :=
      (contMDiffAt_of_mem_maximalAtlas he (e.map_target hy)).contMDiffAt_tangentMap (by simp)
    have hsnd_c : Continuous (fun z : TangentBundle IC₅ Coord5 => z.2) :=
      (contMDiff_snd_tangentBundle_modelSpace (n := ∞) Coord5 IC₅).continuous
    have hc1 := ContinuousAt.comp
      (f := fun x => TotalSpace.mk' Coord5 x (S.timeOrient.field x)) htm_sm.continuousAt hsec_c
    have hc2 := ContinuousAt.comp (f := e.symm) hc1 hsymm_c
    exact (ContinuousAt.comp (g := fun z : TangentBundle IC₅ Coord5 => z.2) hsnd_c.continuousAt hc2).continuousWithinAt
  have hB_eval : ∀ {p' : S.M} (hp' : p' ∈ e.source) (u w : TangentSpace IC₅ p'),
      B (e p') (mvfderiv IC₅ e p' u) (mvfderiv IC₅ e p' w) = S.g.form p' u w := by
    intro p' hp' u w
    dsimp only [B, AtlasChart.metricInChart, ContinuousLinearMap.bilinearComp_apply]
    have hleft : e.symm (e p') = p' := e.left_inv hp'
    have hinv := AtlasConnection.mvfderiv_chart_isInvertible e he hp'
    have haux : ∀ {q' : S.M} (hq' : q' = p'),
        S.g.form q' ((mvfderiv IC₅ e q').inverse (mvfderiv IC₅ e p' u))
          ((mvfderiv IC₅ e q').inverse (mvfderiv IC₅ e p' w)) = S.g.form p' u w := by
      rintro _ rfl; rw [hinv.inverse_apply_self, hinv.inverse_apply_self]
    exact haux hleft
  have hF_push : ∀ {u : ℝ × Coord4} (hu : u ∈ Ω₅') (w : ℝ × Coord4),
      mvfderiv IC₅ e (Φ5 u)
        (mfderiv 𝓘(ℝ, ℝ × Coord4) IC₅ Φ5 u w) = fderiv ℝ F_ch u w := by
    intro u hu w
    have h1 : ContMDiffAt 𝓘(ℝ, ℝ × Coord4) IC₅ ∞ Φ5 u :=
      hΦ5_sm.contMDiffAt (hΩ₅_open.mem_nhds hu.1)
    have h2 : ContMDiffAt IC₅ IC₅ ∞ (e : S.M → Coord5) (Φ5 u) :=
      contMDiffAt_of_mem_maximalAtlas he hu.2
    unfold mvfderiv
    have hmc := mfderiv_comp_apply (g := (e : S.M → Coord5)) (f := Φ5) u
      (h2.mdifferentiableAt (by simp)) (h1.mdifferentiableAt (by simp)) w
    change fromTS _ (mfderiv IC₅ IC₅ (e : S.M → Coord5) (Φ5 u)
      (mfderiv 𝓘(ℝ, ℝ × Coord4) IC₅ Φ5 u w)) = fderiv ℝ F_ch u w
    rw [← hmc, mfderiv_eq_fderiv]; rfl
  let Φ_pull : (ℝ × Coord4) × (ℝ × Coord4) → ℝ := fun p =>
    max (B (F_ch p.1) (fderiv ℝ F_ch p.1 p.2) (fderiv ℝ F_ch p.1 p.2))
        (B (F_ch p.1) (τ_ch (F_ch p.1)) (fderiv ℝ F_ch p.1 p.2))
  have hΦ_pull_eval : ∀ {u : ℝ × Coord4} (hu : u ∈ Ω₅') (w : ℝ × Coord4),
      let V : TangentSpace IC₅ (Φ5 u) := mfderiv 𝓘(ℝ, ℝ × Coord4) IC₅ Φ5 u w
      Φ_pull (u, w) = max (S.g.form (Φ5 u) V V) (S.g.form (Φ5 u) (S.timeOrient.field (Φ5 u)) V) := by
    intro u hu w V
    dsimp only [Φ_pull, F_ch, Function.comp_apply]
    rw [← hF_push hu w, hB_eval hu.2]
    congr 1
    have hright : e (e.symm (e (Φ5 u))) = e (Φ5 u) := e.right_inv (e.map_source hu.2)
    have hleft : e.symm (e (Φ5 u)) = Φ5 u := e.left_inv hu.2
    have hτ_eq : τ_ch (e (Φ5 u)) = mvfderiv IC₅ e (Φ5 u) (S.timeOrient.field (Φ5 u)) := by
      dsimp [τ_ch]; rw [hleft]
    rw [hτ_eq, hB_eval hu.2]
  -- Evaluate `Φ_pull ((0, 0), vStar) < 0` at `vStar = deriv (Ψ5 ∘ c.curve) tStar`
  let α_c : ℝ → ℝ × Coord4 := Ψ5 ∘ c.curve
  have hα_at : ∀ {t : ℝ}, t ∈ Set.Icc c.start c.finish → c.curve t ∈ W₅ →
      ContDiffAt ℝ ∞ α_c t := by
    intro t ht hW
    have hc_at : ContMDiffAt 𝓘(ℝ, ℝ) IC₅ ∞ c.curve t := c.smooth t ht
    have hΨ_at : ContMDiffAt IC₅ 𝓘(ℝ, ℝ × Coord4) ∞ Ψ5 (c.curve t) :=
      hΨ5_sm.contMDiffAt (hW₅_open.mem_nhds hW)
    exact contMDiffAt_iff_contDiffAt.mp (hΨ_at.comp t hc_at)
  let vStar : ℝ × Coord4 := deriv α_c tStar
  have hpush_vStar : mfderiv 𝓘(ℝ, ℝ × Coord4) IC₅ Φ5 (0, 0) vStar =
      (tangentSpaceCast IC₅ rStar (Φ5 (0, 0))) (curveVelocity (I := IC₅) c.curve tStar) := by
    have hc_at := c.smooth tStar htStar
    have hW_nhds : c.curve ⁻¹' W₅ ∈ 𝓝 tStar :=
      hc_at.continuousAt.preimage_mem_nhds (hW₅_open.mem_nhds hrStar_W₅)
    have hev_id : (Φ5 ∘ α_c) =ᶠ[𝓝 tStar] c.curve := by
      filter_upwards [hW_nhds] with t ht
      exact (hΨΦ5 (c.curve t) ht).2
    have hα_hd : HasDerivAt α_c vStar tStar :=
      ((hα_at htStar hrStar_W₅).differentiableAt (by simp)).hasDerivAt
    have hΦ0_md : MDifferentiableAt 𝓘(ℝ, ℝ × Coord4) IC₅ Φ5 (α_c tStar) := by
      have hα0 : α_c tStar = (0, 0) := hΨ5_r
      rw [hα0]
      exact (hΦ5_sm.contMDiffAt (hΩ₅_open.mem_nhds h0_Ω₅)).mdifferentiableAt (by simp)
    have hmc := mfderiv_comp_apply (g := Φ5) (f := α_c) tStar hΦ0_md
      hα_hd.differentiableAt.mdifferentiableAt (1 : ℝ)
    have hdα : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × Coord4) α_c tStar (1 : ℝ) = vStar := by
      rw [mfderiv_eq_fderiv, hα_hd.hasFDerivAt.fderiv]
      simp [ContinuousLinearMap.toSpanSingleton_apply]
      change (1 : ℝ) • vStar = vStar
      exact one_smul ℝ vStar
    rw [hdα] at hmc
    have hev_mf : mfderiv 𝓘(ℝ, ℝ) IC₅ (Φ5 ∘ α_c) tStar (1 : ℝ) =
        (tangentSpaceCast IC₅ rStar (Φ5 (α_c tStar))) (curveVelocity (I := IC₅) c.curve tStar) := by
      unfold curveVelocity
      rw [hev_id.mfderiv_eq]; rfl
    have hα0 : α_c tStar = (0, 0) := hΨ5_r
    have htr : ∀ {u₀ : ℝ × Coord4} (hu : u₀ = (0, 0))
        (w : TangentSpace 𝓘(ℝ, ℝ × Coord4) u₀),
        mfderiv 𝓘(ℝ, ℝ × Coord4) IC₅ Φ5 u₀ w =
          (tangentSpaceCast IC₅ rStar (Φ5 u₀)) (curveVelocity (I := IC₅) c.curve tStar) →
        mfderiv 𝓘(ℝ, ℝ × Coord4) IC₅ Φ5 (0, 0) w =
          (tangentSpaceCast IC₅ rStar (Φ5 (0, 0))) (curveVelocity (I := IC₅) c.curve tStar) := by
      rintro _ rfl _ h; exact h
    exact htr hα0 vStar (hmc.symm.trans hev_mf)
  have hΦ_neg_center : Φ_pull ((0, 0), vStar) < 0 := by
    rw [hΦ_pull_eval h0_Ω₅' vStar, hpush_vStar]
    obtain ⟨htl1, htl2⟩ := htl.2 tStar htStar
    have htr : ∀ {q' : S.M} (hq' : q' = rStar),
        max (S.g.form q' ((tangentSpaceCast IC₅ rStar q') (curveVelocity (I := IC₅) c.curve tStar))
              ((tangentSpaceCast IC₅ rStar q') (curveVelocity (I := IC₅) c.curve tStar)))
            (S.g.form q' (S.timeOrient.field q')
              ((tangentSpaceCast IC₅ rStar q') (curveVelocity (I := IC₅) c.curve tStar))) < 0 := by
      rintro _ rfl; exact max_lt htl1 htl2
    exact htr hΦ5_0
  have hΦ_cont_center : ContinuousAt Φ_pull ((0, 0), vStar) := by
    have hF0_tgt : F_ch (0, 0) ∈ e.target := by
      dsimp [F_ch]; rw [hΦ5_0]; exact e.map_source hrStar_src
    exact continuousAt_pull_max B τ_ch F_ch
      (hB_cont.continuousAt (e.open_target.mem_nhds hF0_tgt))
      (hτ_ch_cont.continuousAt (e.open_target.mem_nhds hF0_tgt))
      (hF_ch_cd.contDiffAt (hΩ₅'_open.mem_nhds h0_Ω₅'))
  -- Extract ball `Metric.ball (0, 0) r_u ×ˢ Metric.ball vStar ε_v` where `u ∈ Ω₅'` and `Φ_pull < 0`
  have hpull_nhds : Ω₅' ×ˢ Set.univ ∩ Φ_pull ⁻¹' Set.Iio 0 ∈ 𝓝 ((0, 0), vStar) :=
    Filter.inter_mem ((hΩ₅'_open.prod isOpen_univ).mem_nhds ⟨h0_Ω₅', trivial⟩)
      (hΦ_cont_center.preimage_mem_nhds (isOpen_Iio.mem_nhds hΦ_neg_center))
  rw [nhds_prod_eq] at hpull_nhds
  rcases Filter.mem_prod_iff.mp hpull_nhds with ⟨U_u, hUu, U_v, hUv, hsub_uv⟩
  obtain ⟨r_u0, hr_u0_pos, hb_u0⟩ := Metric.mem_nhds_iff.mp hUu
  obtain ⟨ε_v, hε_v_pos, hb_v⟩ := Metric.mem_nhds_iff.mp hUv
  let r_b : ℝ := min (r_u0 / 2) (min (1 / 2) (η / 2))
  have hr_b_pos : 0 < r_b :=
    lt_min (half_pos hr_u0_pos) (lt_min (by norm_num) (half_pos hη_pos))
  have hr_b_le_η : r_b ≤ η :=
    le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (by linarith))
  have hball_in_Ω₅' : ∀ u ∈ Metric.ball ((0 : ℝ), (0 : Coord4)) r_b,
      u ∈ Ω₅' ∧ ∀ w ∈ Metric.ball vStar ε_v, Φ_pull (u, w) < 0 := by
    intro u hu
    have hu' : u ∈ U_u :=
      hb_u0 (Metric.ball_subset_ball (le_trans (min_le_left _ _) (by linarith)) hu)
    have hmem0 : (u, vStar) ∈ U_u ×ˢ U_v := ⟨hu', hb_v (Metric.mem_ball_self hε_v_pos)⟩
    refine ⟨(hsub_uv hmem0).1.1, fun w hw => ?_⟩
    have hmemw : (u, w) ∈ U_u ×ˢ U_v := ⟨hu', hb_v hw⟩
    exact (hsub_uv hmemw).2
  -- Continuity at `tStar` of `c.curve`, `α_c`, and `deriv α_c`
  have hc_cont : ContinuousAt c.curve tStar := (c.smooth tStar htStar).continuousAt
  have hα_cont : ContinuousAt α_c tStar := (hα_at htStar hrStar_W₅).continuousAt
  have hdα_cont : ContinuousAt (deriv α_c) tStar :=
    (contDiffAt_deriv_prod4 (hα_at htStar hrStar_W₅)).continuousAt
  have ht_nhds :
      c.curve ⁻¹' W₅ ∩ α_c ⁻¹' Metric.ball (0, 0) (r_b / 2) ∩
        (deriv α_c) ⁻¹' Metric.ball vStar (ε_v / 4) ∈ 𝓝 tStar :=
    Filter.inter_mem
      (Filter.inter_mem
        (hc_cont.preimage_mem_nhds (hW₅_open.mem_nhds hrStar_W₅))
        (hα_cont.preimage_mem_nhds (by rw [show α_c tStar = (0, 0) from hΨ5_r]; exact Metric.ball_mem_nhds (0, 0) (half_pos hr_b_pos))))
      (hdα_cont.preimage_mem_nhds (Metric.ball_mem_nhds vStar (by positivity)))
  obtain ⟨δ_t, hδ_t_pos, hball_t⟩ := Metric.mem_nhds_iff.mp ht_nhds
  refine ⟨δ_t, hδ_t_pos, ?_⟩
  intro t_L t_R htL_icc htR_icc hLR htL_d htR_d
  let h_step : ℝ := t_R - t_L
  have hh_pos : 0 < h_step := sub_pos.mpr hLR
  -- Mean Value Inequality on `[t_L, t_R]` gives `‖(1 / h_step) • (α_c t_R - α_c t_L) - vStar‖ ≤ ε_v / 4`
  have hsub_t : ∀ t ∈ Set.Icc t_L t_R,
      t ∈ Set.Icc c.start c.finish ∧ t ∈ Metric.ball tStar δ_t := by
    intro t ⟨ht1, ht2⟩
    refine ⟨⟨le_trans htL_icc.1 ht1, le_trans ht2 htR_icc.2⟩, ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    have hL := abs_lt.mp htL_d
    have hR := abs_lt.mp htR_d
    exact ⟨by linarith, by linarith⟩
  have hsecant : ‖(1 / h_step) • (α_c t_R - α_c t_L) - vStar‖ ≤ ε_v / 4 := by
    let g_lin : ℝ → ℝ × Coord4 := fun t => α_c t - t • vStar
    have hg_diff : ∀ t ∈ Set.Icc t_L t_R,
        HasDerivWithinAt g_lin (deriv α_c t - vStar) (Set.Icc t_L t_R) t := by
      intro t ht
      obtain ⟨ht_icc, ht_b⟩ := hsub_t t ht
      have hW := (hball_t ht_b).1.1
      have h1 : HasDerivAt α_c (deriv α_c t) t :=
        ((hα_at ht_icc hW).differentiableAt (by simp)).hasDerivAt
      have h2 : HasDerivAt (fun s : ℝ => s • vStar) vStar t := by
        simpa only [one_smul] using (hasDerivAt_id' t).smul_const vStar
      exact (h1.sub h2).hasDerivWithinAt
    have hg_bd : ∀ t ∈ Set.Icc t_L t_R, ‖deriv α_c t - vStar‖ ≤ ε_v / 4 := by
      intro t ht
      have hdv : deriv α_c t ∈ Metric.ball vStar (ε_v / 4) := (hball_t (hsub_t t ht).2).2
      rw [Metric.mem_ball, dist_eq_norm] at hdv
      exact hdv.le
    have hmvi := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      hg_diff hg_bd (convex_Icc t_L t_R) ⟨le_rfl, hLR.le⟩ ⟨hLR.le, le_rfl⟩
    have hrew : (1 / h_step) • (α_c t_R - α_c t_L) - vStar =
        (1 / h_step) • (g_lin t_R - g_lin t_L) := by
      have hv1 : vStar = (1 / h_step) • ((t_R - t_L) • vStar) := by
        rw [show t_R - t_L = h_step from rfl, smul_smul, one_div_mul_cancel hh_pos.ne', one_smul]
      dsimp [g_lin]
      conv_lhs => rw [hv1]
      module
    rw [show t_R - t_L = h_step from rfl, Real.norm_of_nonneg hh_pos.le] at hmvi
    rw [hrew, norm_smul, Real.norm_of_nonneg (one_div_nonneg.mpr hh_pos.le)]
    calc (1 / h_step) * ‖g_lin t_R - g_lin t_L‖
        ≤ (1 / h_step) * (ε_v / 4 * h_step) :=
          mul_le_mul_of_nonneg_left hmvi (one_div_nonneg.mpr hh_pos.le)
      _ = ε_v / 4 := by field_simp [hh_pos.ne']
  -- Endpoint neighborhoods `V_L, V_R ⊆ W₅` around `c.curve t_L, c.curve t_R`
  let r_end : ℝ := min (r_b / 4) (h_step * ε_v / 8)
  have hr_end_pos : 0 < r_end := lt_min (by positivity) (by positivity)
  have hΨ5_cont : ContinuousOn Ψ5 W₅ := hΨ5_sm.continuousOn
  let V_L : Set S.M := W₅ ∩ Ψ5 ⁻¹' Metric.ball (α_c t_L) r_end
  let V_R : Set S.M := W₅ ∩ Ψ5 ⁻¹' Metric.ball (α_c t_R) r_end
  have hVL_open : IsOpen V_L := hΨ5_cont.isOpen_inter_preimage hW₅_open Metric.isOpen_ball
  have hVR_open : IsOpen V_R := hΨ5_cont.isOpen_inter_preimage hW₅_open Metric.isOpen_ball
  have htL_b : t_L ∈ Metric.ball tStar δ_t := (hsub_t t_L ⟨le_rfl, hLR.le⟩).2
  have htR_b : t_R ∈ Metric.ball tStar δ_t := (hsub_t t_R ⟨hLR.le, le_rfl⟩).2
  have hcL_VL : c.curve t_L ∈ V_L :=
    ⟨(hball_t htL_b).1.1, Metric.mem_ball_self hr_end_pos⟩
  have hcR_VR : c.curve t_R ∈ V_R :=
    ⟨(hball_t htR_b).1.1, Metric.mem_ball_self hr_end_pos⟩
  refine ⟨V_L, V_R, hVL_open, hcL_VL, hVR_open, hcR_VR, ?_⟩
  intro q_L ⟨hqL_V, hqL_reg⟩ q_R ⟨hqR_V, hqR_reg⟩
  let u_L : ℝ × Coord4 := Ψ5 q_L
  let u_R : ℝ × Coord4 := Ψ5 q_R
  have huL_norm : ‖u_L‖ < (3 / 4 : ℝ) * r_b := by
    have h1 : ‖u_L - α_c t_L‖ < r_end := by
      simpa [Metric.mem_ball, dist_eq_norm] using hqL_V.2
    have h2 : ‖α_c t_L‖ < r_b / 2 := by
      have hm : α_c t_L ∈ Metric.ball (0 : ℝ × Coord4) (r_b / 2) := (hball_t htL_b).1.2
      rwa [Metric.mem_ball, dist_zero_right] at hm
    have h3 : r_end ≤ r_b / 4 := min_le_left _ _
    calc ‖u_L‖ = ‖(u_L - α_c t_L) + α_c t_L‖ := by rw [sub_add_cancel]
      _ ≤ ‖u_L - α_c t_L‖ + ‖α_c t_L‖ := norm_add_le _ _
      _ < (3 / 4 : ℝ) * r_b := by linarith
  have huR_norm : ‖u_R‖ < (3 / 4 : ℝ) * r_b := by
    have h1 : ‖u_R - α_c t_R‖ < r_end := by
      simpa [Metric.mem_ball, dist_eq_norm] using hqR_V.2
    have h2 : ‖α_c t_R‖ < r_b / 2 := by
      have hm : α_c t_R ∈ Metric.ball (0 : ℝ × Coord4) (r_b / 2) := (hball_t htR_b).1.2
      rwa [Metric.mem_ball, dist_zero_right] at hm
    have h3 : r_end ≤ r_b / 4 := min_le_left _ _
    calc ‖u_R‖ = ‖(u_R - α_c t_R) + α_c t_R‖ := by rw [sub_add_cancel]
      _ ≤ ‖u_R - α_c t_R‖ + ‖α_c t_R‖ := norm_add_le _ _
      _ < (3 / 4 : ℝ) * r_b := by linarith
  have huL2_b : u_L.2 ∈ Metric.ball (0 : Coord4) r_b := by
    rw [Metric.mem_ball, dist_zero_right]
    have h1 : ‖u_L.2‖ ≤ ‖u_L‖ := by rw [Prod.norm_def]; exact le_max_right _ _
    linarith
  have huR2_b : u_R.2 ∈ Metric.ball (0 : Coord4) r_b := by
    rw [Metric.mem_ball, dist_zero_right]
    have h1 : ‖u_R.2‖ ≤ ‖u_R‖ := by rw [Prod.norm_def]; exact le_max_right _ _
    linarith
  let ε_w : ℝ := min (r_b / 8) (h_step * ε_v / 8)
  have hε_w_pos : 0 < ε_w := lt_min (by positivity) (by positivity)
  obtain ⟨w, hw_lt, hw_reg⟩ := hquad4 hr_b_le_η huL2_b huR2_b
    (hΨ5_reg q_L ⟨hqL_V.1, hqL_reg⟩) (hΨ5_reg q_R ⟨hqR_V.1, hqR_reg⟩) ε_w hε_w_pos
  let w5 : ℝ × Coord4 := ((0 : ℝ), w)
  have hw5_norm : ‖w5‖ = ‖w‖ := by
    simp [w5, Prod.norm_def]
  let β : ℝ → ℝ × Coord4 := fun s => (1 - s) • u_L + s • u_R + (s * (1 - s)) • w5
  have hβ_cd : ContDiff ℝ ∞ β :=
    (((contDiff_const.sub contDiff_id).smul contDiff_const).add
      (contDiff_id.smul contDiff_const)).add
      ((contDiff_id.mul (contDiff_const.sub contDiff_id)).smul contDiff_const)
  -- Choose `δ_seg > 0` small enough that `β s ∈ Metric.ball (0, 0) r_b` for `s ∈ (-δ_seg, 1 + δ_seg)`
  let δ_seg : ℝ := min (1 / 4) ((r_b / 16) / (‖u_L‖ + ‖u_R‖ + ‖w5‖ + 1))
  have hδ_seg_pos : 0 < δ_seg := lt_min (by norm_num) (div_pos (by positivity) (by positivity))
  have hβ_in_rb : ∀ s ∈ Set.Ioo (-δ_seg) (1 + δ_seg),
      β s ∈ Metric.ball ((0 : ℝ), (0 : Coord4)) r_b := by
    intro s ⟨hs_lo, hs_hi⟩
    change β s ∈ Metric.ball (0 : ℝ × Coord4) r_b
    rw [Metric.mem_ball, dist_zero_right]
    by_cases hs_icc : s ∈ Set.Icc (0 : ℝ) 1
    · rcases hs_icc with ⟨hs0, hs1⟩
      have hprod : |s * (1 - s)| ≤ 1 := by
        rw [abs_of_nonneg (mul_nonneg hs0 (by linarith))]; nlinarith
      calc ‖β s‖ ≤ ‖(1 - s) • u_L + s • u_R‖ + ‖(s * (1 - s)) • w5‖ := norm_add_le _ _
        _ ≤ (1 - s) * ‖u_L‖ + s * ‖u_R‖ + |s * (1 - s)| * ‖w5‖ := by
            gcongr
            · refine le_trans (norm_add_le _ _) ?_
              rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg hs0]
            · rw [norm_smul, Real.norm_eq_abs]
        _ ≤ (1 - s) * ((3 / 4 : ℝ) * r_b) + s * ((3 / 4 : ℝ) * r_b) + 1 * (r_b / 8) := by
            have hw_rb : ‖w5‖ ≤ r_b / 8 := by
              rw [hw5_norm]; exact le_trans hw_lt.le (min_le_left _ _)
            nlinarith [huL_norm.le, huR_norm.le, hw_rb, hprod, norm_nonneg w5]
        _ < r_b := by linarith
    · --Either `-δ_seg < s < 0` or `1 < s < 1 + δ_seg`
      have hδ_le14 : δ_seg ≤ 1 / 4 := min_le_left _ _
      have hδ_prod : δ_seg * (‖u_L‖ + ‖u_R‖ + ‖w5‖ + 1) ≤ r_b / 16 := by
        have hle : δ_seg ≤ (r_b / 16) / (‖u_L‖ + ‖u_R‖ + ‖w5‖ + 1) := min_le_right _ _
        have hden : 0 < ‖u_L‖ + ‖u_R‖ + ‖w5‖ + 1 := by positivity
        exact (le_div_iff₀ hden).mp hle
      by_cases hs_lt0 : s < 0
      · have habs_s : |s| < δ_seg := by rw [abs_of_neg hs_lt0]; linarith
        have hprod_s : |s * (1 - s)| ≤ 2 * δ_seg := by
          rw [abs_mul, abs_of_pos (show 0 < 1 - s by linarith)]
          nlinarith [habs_s.le, hδ_le14]
        have hrew : β s = u_L + s • (u_R - u_L) + (s * (1 - s)) • w5 := by
          dsimp [β]; module
        rw [hrew]
        calc ‖u_L + s • (u_R - u_L) + (s * (1 - s)) • w5‖
            ≤ ‖u_L‖ + |s| * (‖u_R‖ + ‖u_L‖) + |s * (1 - s)| * ‖w5‖ := by
              refine le_trans (norm_add_le _ _) ?_
              rw [norm_smul, Real.norm_eq_abs]
              gcongr
              refine le_trans (norm_add_le _ _) ?_
              rw [norm_smul, Real.norm_eq_abs]
              gcongr
              exact norm_sub_le _ _
          _ ≤ (3 / 4 : ℝ) * r_b + 2 * (δ_seg * (‖u_L‖ + ‖u_R‖ + ‖w5‖ + 1)) := by
              nlinarith [huL_norm.le, habs_s.le, hprod_s, norm_nonneg u_L, norm_nonneg u_R, norm_nonneg w5]
          _ < r_b := by linarith
      · have hs_gt1 : 1 < s := by
          have : ¬ (0 ≤ s ∧ s ≤ 1) := hs_icc
          by_contra hle1; exact this ⟨not_lt.mp hs_lt0, not_lt.mp hle1⟩
        let τ := s - 1
        have hτ_pos : 0 < τ := sub_pos.mpr hs_gt1
        have hτ_lt : τ < δ_seg := by dsimp [τ]; linarith
        have hprod_s : |s * (1 - s)| ≤ 2 * δ_seg := by
          have heq : s * (1 - s) = -(τ * (1 + τ)) := by dsimp [τ]; ring
          rw [heq, abs_neg, abs_of_pos (mul_pos hτ_pos (by linarith))]
          nlinarith [hτ_lt.le, hδ_le14]
        have hrew : β s = u_R + τ • (u_R - u_L) + (s * (1 - s)) • w5 := by
          dsimp [β, τ]; module
        rw [hrew]
        calc ‖u_R + τ • (u_R - u_L) + (s * (1 - s)) • w5‖
            ≤ ‖u_R‖ + τ * (‖u_R‖ + ‖u_L‖) + |s * (1 - s)| * ‖w5‖ := by
              refine le_trans (norm_add_le _ _) ?_
              rw [norm_smul, Real.norm_eq_abs]
              gcongr
              refine le_trans (norm_add_le _ _) ?_
              rw [norm_smul, Real.norm_of_nonneg hτ_pos.le]
              gcongr
              exact norm_sub_le _ _
          _ ≤ (3 / 4 : ℝ) * r_b + 2 * (δ_seg * (‖u_L‖ + ‖u_R‖ + ‖w5‖ + 1)) := by
              nlinarith [huR_norm.le, hτ_lt.le, hprod_s, norm_nonneg u_L, norm_nonneg u_R, norm_nonneg w5]
          _ < r_b := by linarith
  refine ⟨{
    hab := zero_lt_one
    δ := δ_seg
    hδ := hδ_seg_pos
    γ := Φ5 ∘ β
    smooth := hΦ5_sm.comp hβ_cd.contMDiff.contMDiffOn fun s hs =>
      (hball_in_Ω₅' (β s) (hβ_in_rb s (by simpa using hs))).1.1
    start_eq := by
      dsimp [β]
      have h0 : (1 - (0 : ℝ)) • u_L + (0 : ℝ) • u_R + ((0 : ℝ) * (1 - 0)) • w5 = u_L := by simp
      rw [h0]; exact (hΨΦ5 q_L hqL_V.1).2
    finish_eq := by
      dsimp [β]
      have h1 : (1 - (1 : ℝ)) • u_L + (1 : ℝ) • u_R + ((1 : ℝ) * (1 - 1)) • w5 = u_R := by simp
      rw [h1]; exact (hΨΦ5 q_R hqR_V.1).2
    reg := fun s hs => by
      have hβ_Ω : β s ∈ Ω₅ :=
        (hball_in_Ω₅' (β s) (hβ_in_rb s ⟨by linarith [hs.1], by linarith [hs.2]⟩)).1.1
      apply hΦ5_reg (β s) hβ_Ω
      have h2_eq : (β s).2 = (1 - s) • u_L.2 + s • u_R.2 + (s * (1 - s)) • w := by
        dsimp [β, w5]
      rw [h2_eq]
      exact (hw_reg s hs).2
    timelike := fun s ⟨hs0, hs1⟩ => ?_
  }⟩
  have hβ_rb : β s ∈ Metric.ball ((0 : ℝ), (0 : Coord4)) r_b :=
    hβ_in_rb s ⟨by linarith, by linarith⟩
  have hβ_Ω' : β s ∈ Ω₅' := (hball_in_Ω₅' (β s) hβ_rb).1
  have hβ_hd : HasDerivAt β ((u_R - u_L) + (1 - 2 * s) • w5) s := by
    have h1 : HasDerivAt (fun r : ℝ => (1 - r) • u_L) ((-1 : ℝ) • u_L) s := by
      simpa using ((hasDerivAt_id' s).const_sub (1 : ℝ)).smul_const u_L
    have h2 : HasDerivAt (fun r : ℝ => r • u_R) ((1 : ℝ) • u_R) s :=
      (hasDerivAt_id' s).smul_const u_R
    have h3_sc : HasDerivAt (fun r : ℝ => r * (1 - r)) (1 - 2 * s) s := by
      have hm := (hasDerivAt_id' s).mul ((hasDerivAt_id' s).const_sub (1 : ℝ))
      have hv : 1 * (1 - s) + s * (-1) = 1 - 2 * s := by ring
      rwa [hv] at hm
    have h3 := h3_sc.smul_const w5
    have h123 := (h1.fun_add h2).fun_add h3
    have hv123 : (-1 : ℝ) • u_L + (1 : ℝ) • u_R + (1 - 2 * s) • w5 =
        (u_R - u_L) + (1 - 2 * s) • w5 := by module
    rwa [hv123] at h123
  have hvel_eq : curveVelocity (I := IC₅) (Φ5 ∘ β) s =
      mfderiv 𝓘(ℝ, ℝ × Coord4) IC₅ Φ5 (β s) ((u_R - u_L) + (1 - 2 * s) • w5) := by
    unfold curveVelocity
    have hΦ_md : MDifferentiableAt 𝓘(ℝ, ℝ × Coord4) IC₅ Φ5 (β s) :=
      (hΦ5_sm.contMDiffAt (hΩ₅_open.mem_nhds hβ_Ω'.1)).mdifferentiableAt (by simp)
    rw [mfderiv_comp_apply s hΦ_md hβ_hd.differentiableAt.mdifferentiableAt (1 : ℝ)]
    have hdβ : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × Coord4) β s (1 : ℝ) =
        (u_R - u_L) + (1 - 2 * s) • w5 := by
      rw [mfderiv_eq_fderiv, hβ_hd.hasFDerivAt.fderiv]
      simp [ContinuousLinearMap.toSpanSingleton_apply]
      change (1 : ℝ) • (u_R - u_L) + (1 : ℝ) • ((1 - 2 * s) • w5) =
        (u_R - u_L) + (1 - 2 * s) • w5
      simp
    rw [hdβ]
  -- Scale velocity by `1 / h_step > 0` and check it lies in `Metric.ball vStar ε_v`
  let w_scaled : ℝ × Coord4 := (1 / h_step) • ((u_R - u_L) + (1 - 2 * s) • w5)
  have hw_ball : w_scaled ∈ Metric.ball vStar ε_v := by
    rw [Metric.mem_ball, dist_eq_norm]
    have hsplit : w_scaled - vStar =
        ((1 / h_step) • (α_c t_R - α_c t_L) - vStar) +
        (1 / h_step) • (u_R - α_c t_R) -
        (1 / h_step) • (u_L - α_c t_L) +
        ((1 - 2 * s) / h_step) • w5 := by
      have hdiv_w : ((1 - 2 * s) / h_step) • w5 = (1 / h_step) • ((1 - 2 * s) • w5) := by
        rw [smul_smul]; congr 1; ring
      dsimp [w_scaled]
      rw [hdiv_w]
      module
    have hn1 : ‖(1 / h_step) • (u_R - α_c t_R)‖ < ε_v / 8 := by
      rw [norm_smul, Real.norm_of_nonneg (one_div_nonneg.mpr hh_pos.le)]
      have h1 : ‖u_R - α_c t_R‖ < r_end := by
        simpa [Metric.mem_ball, dist_eq_norm] using hqR_V.2
      have h2 : r_end ≤ h_step * ε_v / 8 := min_le_right _ _
      calc (1 / h_step) * ‖u_R - α_c t_R‖
          < (1 / h_step) * (h_step * ε_v / 8) :=
            mul_lt_mul_of_pos_left (lt_of_lt_of_le h1 h2) (one_div_pos.mpr hh_pos)
        _ = ε_v / 8 := by field_simp [hh_pos.ne']
    have hn2 : ‖(1 / h_step) • (u_L - α_c t_L)‖ < ε_v / 8 := by
      rw [norm_smul, Real.norm_of_nonneg (one_div_nonneg.mpr hh_pos.le)]
      have h1 : ‖u_L - α_c t_L‖ < r_end := by
        simpa [Metric.mem_ball, dist_eq_norm] using hqL_V.2
      have h2 : r_end ≤ h_step * ε_v / 8 := min_le_right _ _
      calc (1 / h_step) * ‖u_L - α_c t_L‖
          < (1 / h_step) * (h_step * ε_v / 8) :=
            mul_lt_mul_of_pos_left (lt_of_lt_of_le h1 h2) (one_div_pos.mpr hh_pos)
        _ = ε_v / 8 := by field_simp [hh_pos.ne']
    have hn3 : ‖((1 - 2 * s) / h_step) • w5‖ < ε_v / 8 := by
      rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hh_pos, hw5_norm]
      have habs12 : |1 - 2 * s| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
      have hw_le : ‖w‖ < h_step * ε_v / 8 := lt_of_lt_of_le hw_lt (min_le_right _ _)
      calc (|1 - 2 * s| / h_step) * ‖w‖
          ≤ (1 / h_step) * ‖w‖ := by gcongr
        _ < (1 / h_step) * (h_step * ε_v / 8) :=
            mul_lt_mul_of_pos_left hw_le (one_div_pos.mpr hh_pos)
        _ = ε_v / 8 := by field_simp [hh_pos.ne']
    rw [hsplit]
    have htri : ‖((1 / h_step) • (α_c t_R - α_c t_L) - vStar) +
        (1 / h_step) • (u_R - α_c t_R) -
        (1 / h_step) • (u_L - α_c t_L) +
        ((1 - 2 * s) / h_step) • w5‖ ≤
        ‖(1 / h_step) • (α_c t_R - α_c t_L) - vStar‖ +
        ‖(1 / h_step) • (u_R - α_c t_R)‖ +
        ‖(1 / h_step) • (u_L - α_c t_L)‖ +
        ‖((1 - 2 * s) / h_step) • w5‖ := by
      refine le_trans (norm_add_le _ _) ?_
      gcongr
      refine le_trans (norm_sub_le _ _) ?_
      gcongr
      exact norm_add_le _ _
    linarith
  have hneg := (hball_in_Ω₅' (β s) hβ_rb).2 w_scaled hw_ball
  rw [hΦ_pull_eval hβ_Ω' w_scaled] at hneg
  let V_sc : TangentSpace IC₅ (Φ5 (β s)) := mfderiv 𝓘(ℝ, ℝ × Coord4) IC₅ Φ5 (β s) w_scaled
  have hvel_sc : curveVelocity (I := IC₅) (Φ5 ∘ β) s = h_step • V_sc := by
    rw [hvel_eq]
    dsimp [V_sc, w_scaled]
    rw [← (mfderiv 𝓘(ℝ, ℝ × Coord4) IC₅ Φ5 (β s)).map_smul,
        smul_smul, mul_one_div_cancel hh_pos.ne', one_smul]
  dsimp only [Function.comp_apply]
  rw [hvel_sc]
  let Fg := S.g.form (Φ5 (β s))
  have h1_sc : Fg V_sc V_sc < 0 := lt_of_le_of_lt (le_max_left _ _) hneg
  have h2_sc : Fg (S.timeOrient.field (Φ5 (β s))) V_sc < 0 :=
    lt_of_le_of_lt (le_max_right _ _) hneg
  refine ⟨?_, ?_⟩
  · have h1 : Fg (h_step • V_sc) (h_step • V_sc) = h_step * (h_step * Fg V_sc V_sc) := by
      rw [Fg.map_smul, _root_.smul_apply, ContinuousLinearMap.map_smul, smul_eq_mul, smul_eq_mul]
    change Fg (h_step • V_sc) (h_step • V_sc) < 0
    rw [h1]; nlinarith [mul_pos hh_pos hh_pos]
  · have h2 : Fg (S.timeOrient.field (Φ5 (β s))) (h_step • V_sc) =
        h_step * Fg (S.timeOrient.field (Φ5 (β s))) V_sc := by
      rw [(Fg (S.timeOrient.field (Φ5 (β s)))).map_smul, smul_eq_mul]
    change Fg (S.timeOrient.field (Φ5 (β s))) (h_step • V_sc) < 0
    rw [h2]; exact mul_neg_of_pos_of_neg hh_pos h2_sc

/-- Global perturbation of any single future-timelike `SmoothCurvePiece` in `S.exterior` into
`RegTimelikeCurveOn` between open endpoint neighborhoods. -/
theorem perturb_single_piece_to_regTimelike (S : SmoothVacuumBlackHoleExterior)
    {p₁ p₂ : S.M} (c : SmoothCurvePiece IC₅ p₁ p₂)
    (htl : c.IsFutureTimelike S.timeOrient)
    (hsub : MapsTo c.curve (Set.Icc c.start c.finish) S.exterior) :
    ∃ (U_L U_R : Set S.M), IsOpen U_L ∧ p₁ ∈ U_L ∧ IsOpen U_R ∧ p₂ ∈ U_R ∧
      ∀ p_L ∈ U_L ∩ regularExterior S, ∀ p_R ∈ U_R ∩ regularExterior S,
        Nonempty (RegTimelikeCurveOn S p_L p_R 0 1) := by
  have hloc : ∀ t : Set.Icc c.start c.finish, ∃ δ_t : ℝ, 0 < δ_t ∧
      ∀ {t_L t_R : ℝ}, t_L ∈ Set.Icc c.start c.finish → t_R ∈ Set.Icc c.start c.finish →
        t_L < t_R → |t_L - t.1| < δ_t → |t_R - t.1| < δ_t →
        ∃ (V_L V_R : Set S.M), IsOpen V_L ∧ c.curve t_L ∈ V_L ∧
          IsOpen V_R ∧ c.curve t_R ∈ V_R ∧
          ∀ q_L ∈ V_L ∩ regularExterior S, ∀ q_R ∈ V_R ∩ regularExterior S,
            Nonempty (RegTimelikeCurveOn S q_L q_R 0 1) :=
    fun t => exists_local_regTimelike_tube S c htl hsub t.2
  choose δ_fn hδ_pos htube using hloc
  -- Cover compact `Icc c.start c.finish` by half-radius balls `Metric.ball t.1 (δ_fn t / 2)`
  obtain ⟨S_t, hcov⟩ := isCompact_Icc.elim_finite_subcover
    (fun t : Set.Icc c.start c.finish => Metric.ball t.1 (δ_fn t / 2))
    (fun _ => Metric.isOpen_ball)
    (fun s hs => Set.mem_iUnion.mpr ⟨⟨s, hs⟩, Metric.mem_ball_self (half_pos (hδ_pos ⟨s, hs⟩))⟩)
  have hSt_ne : S_t.Nonempty := by
    have hm := hcov ⟨le_rfl, c.ordered.le⟩
    simp only [Set.mem_iUnion] at hm
    rcases hm with ⟨t_i, htS, _⟩
    exact ⟨t_i, htS⟩
  let δ_min : ℝ := S_t.inf' hSt_ne (fun t => δ_fn t / 2)
  have hδ_min_pos : 0 < δ_min :=
    (Finset.lt_inf'_iff hSt_ne).mpr fun t _ => half_pos (hδ_pos t)
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((c.finish - c.start) / δ_min)
  let N : ℕ := N₀ + 1
  have hN_pos : 0 < (N : ℝ) := by positivity
  let step : ℝ := (c.finish - c.start) / (N : ℝ)
  have hstep_pos : 0 < step := div_pos (sub_pos.mpr c.ordered) hN_pos
  have hstep_lt : step < δ_min := by
    dsimp [step]
    rw [div_lt_iff₀ hN_pos]
    have h1 : (c.finish - c.start) / δ_min < (N : ℝ) := by
      have : (N₀ : ℝ) < (N : ℝ) := by dsimp [N]; norm_cast; omega
      exact lt_trans hN₀ this
    have := mul_lt_mul_of_pos_right h1 hδ_min_pos
    rw [div_mul_cancel₀ _ hδ_min_pos.ne'] at this; linarith
  let t_node : ℕ → ℝ := fun k => c.start + (k : ℝ) * step
  have ht_node_icc : ∀ k ≤ N, t_node k ∈ Set.Icc c.start c.finish := by
    intro k hk
    have hk0 : (0 : ℝ) ≤ (k : ℝ) * step := mul_nonneg (Nat.cast_nonneg k) hstep_pos.le
    have hkN : (k : ℝ) * step ≤ c.finish - c.start := by
      have hkle : (k : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hk
      calc (k : ℝ) * step ≤ (N : ℝ) * step := mul_le_mul_of_nonneg_right hkle hstep_pos.le
        _ = c.finish - c.start := mul_div_cancel₀ _ hN_pos.ne'
    exact ⟨by dsimp [t_node]; linarith, by dsimp [t_node]; linarith⟩
  have hsub_seg : ∀ k < N,
      ∃ (V_L V_R : Set S.M), IsOpen V_L ∧ c.curve (t_node k) ∈ V_L ∧
        IsOpen V_R ∧ c.curve (t_node (k + 1)) ∈ V_R ∧
        ∀ q_L ∈ V_L ∩ regularExterior S, ∀ q_R ∈ V_R ∩ regularExterior S,
          Nonempty (RegTimelikeCurveOn S q_L q_R 0 1) := by
    intro k hk
    have hk_le : k ≤ N := Nat.le_of_lt hk
    have hk1_le : k + 1 ≤ N := hk
    have hm := hcov (ht_node_icc k hk_le)
    simp only [Set.mem_iUnion] at hm
    rcases hm with ⟨t_i, htS, htb⟩
    have hle_i : δ_min ≤ δ_fn t_i / 2 := Finset.inf'_le (fun t => δ_fn t / 2) htS
    rw [Metric.mem_ball, Real.dist_eq] at htb
    have hd1 : |t_node k - t_i.1| < δ_fn t_i := by linarith [hδ_pos t_i]
    have hdiff : t_node (k + 1) - t_node k = step := by
      dsimp [t_node]; push_cast; ring
    have hd2 : |t_node (k + 1) - t_i.1| < δ_fn t_i := by
      have heq : t_node (k + 1) - t_i.1 = (t_node k - t_i.1) + step := by linarith
      rw [heq]
      exact lt_of_le_of_lt (abs_add_le _ _) (by rw [abs_of_pos hstep_pos]; linarith)
    exact htube t_i (ht_node_icc k hk_le) (ht_node_icc (k + 1) hk1_le)
      (by linarith) hd1 hd2
  -- Induct over `m` (`1 ≤ m ≤ N`) to glue the `m` segments from `t_node 0` to `t_node m`
  have hind : ∀ m : ℕ, 1 ≤ m → m ≤ N →
      ∃ (U_L U_R : Set S.M), IsOpen U_L ∧ c.curve (t_node 0) ∈ U_L ∧
        IsOpen U_R ∧ c.curve (t_node m) ∈ U_R ∧
        ∀ p_L ∈ U_L ∩ regularExterior S, ∀ p_R ∈ U_R ∩ regularExterior S,
          Nonempty (RegTimelikeCurveOn S p_L p_R 0 1) := by
    intro m hm1 hmN
    induction m with
    | zero => omega
    | succ k ih =>
      by_cases hk0 : k = 0
      · subst hk0; exact hsub_seg 0 (by omega)
      · obtain ⟨U_L, U_mid, hUL_o, hc0_UL, hUm_o, hck_Um, hjoin1⟩ :=
          ih (by omega) (Nat.le_of_succ_le hmN)
        obtain ⟨V_L, V_R, hVL_o, hck_VL, hVR_o, hck1_VR, hjoin2⟩ :=
          hsub_seg k (Nat.lt_of_succ_le hmN)
        obtain ⟨q_mid, ⟨hq_Um, hq_VL⟩, hq_reg⟩ :=
          exists_regularExterior_mem_open S (hsub (ht_node_icc k (Nat.le_of_succ_le hmN)))
            (hUm_o.inter hVL_o) ⟨hck_Um, hck_VL⟩
        refine ⟨U_L, V_R, hUL_o, hc0_UL, hVR_o, hck1_VR, ?_⟩
        intro p_L hpL p_R hpR
        obtain ⟨C₁⟩ := hjoin1 p_L hpL q_mid ⟨hq_Um, hq_reg⟩
        obtain ⟨C₂⟩ := hjoin2 q_mid ⟨hq_VL, hq_reg⟩ p_R hpR
        let C₁' := C₁.reparam (by norm_num : (0 : ℝ) < 1 / 2)
        let C₂' := C₂.reparam (by norm_num : (1 / 2 : ℝ) < 1)
        obtain ⟨C, _, _⟩ := merge_regTimelikeCurveOn S
          (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
          C₁' C₂' (ε_keep := 1 / 4) (by norm_num)
        exact ⟨C⟩
  obtain ⟨U_L, U_R, hUL_o, hc0, hUR_o, hcN, hjoin⟩ := hind N (by dsimp [N]; omega) le_rfl
  have ht0 : c.curve (t_node 0) = p₁ := by
    have : t_node 0 = c.start := by simp [t_node]
    rw [this, c.start_eq]
  have htN : c.curve (t_node N) = p₂ := by
    have : t_node N = c.finish := by
      dsimp [t_node, step]; rw [mul_div_cancel₀ _ hN_pos.ne']; ring
    rw [this, c.finish_eq]
  rw [ht0] at hc0; rw [htN] at hcN
  exact ⟨U_L, U_R, hUL_o, hc0, hUR_o, hcN, hjoin⟩

/-- Every `TimelikeChainWithin S.timeOrient S.exterior p₁ p₂` perturbs to a single smooth
axis-avoiding `RegTimelikeCurveOn S p_L p_R 0 1` between regular points near `(p₁, p₂)`. -/
theorem timelikeChainWithin_to_regTimelikeCurveOn (S : SmoothVacuumBlackHoleExterior)
    {p₁ p₂ : S.M} (P : TimelikeChainWithin S.timeOrient S.exterior p₁ p₂) :
    ∃ (U_L U_R : Set S.M), IsOpen U_L ∧ p₁ ∈ U_L ∧ IsOpen U_R ∧ p₂ ∈ U_R ∧
      ∀ p_L ∈ U_L ∩ regularExterior S, ∀ p_R ∈ U_R ∩ regularExterior S,
        Nonempty (RegTimelikeCurveOn S p_L p_R 0 1) := by
  induction P with
  | single c htl hsub =>
    exact perturb_single_piece_to_regTimelike S c htl hsub
  | snoc prev c htl hsub ih =>
    obtain ⟨U_L1, U_R1, hUL1, ha_UL1, hUR1, hb_UR1, hjoin1⟩ := ih
    obtain ⟨U_L2, U_R2, hUL2, hb_UL2, hUR2, hd_UR2, hjoin2⟩ :=
      perturb_single_piece_to_regTimelike S c htl hsub
    have hb_ext := c.start_eq ▸ hsub ⟨le_rfl, c.ordered.le⟩
    obtain ⟨q_mid, ⟨hq_R1, hq_L2⟩, hq_reg⟩ :=
      exists_regularExterior_mem_open S hb_ext (hUR1.inter hUL2) ⟨hb_UR1, hb_UL2⟩
    refine ⟨U_L1, U_R2, hUL1, ha_UL1, hUR2, hd_UR2, ?_⟩
    intro p_L hpL p_R hpR
    obtain ⟨C₁⟩ := hjoin1 p_L hpL q_mid ⟨hq_R1, hq_reg⟩
    obtain ⟨C₂⟩ := hjoin2 q_mid ⟨hq_L2, hq_reg⟩ p_R hpR
    obtain ⟨C, _, _⟩ := merge_regTimelikeCurveOn S
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
      (C₁.reparam (by norm_num)) (C₂.reparam (by norm_num)) (ε_keep := 1 / 4) (by norm_num)
    exact ⟨C⟩

private theorem projectPiece_isFutureTimelike (S : SmoothVacuumBlackHoleExterior)
    {p q : UnivCov S} {c : SmoothCurvePiece 𝓘(ℝ, OrbitSpace.Model5) p q}
    (hc : c.IsFutureTimelike (timeOrientCov S)) :
    (projectPiece S c).IsFutureTimelike S.timeOrient := by
  refine ⟨fun t ht => ((projectPiece S c).smooth t ht).contMDiffWithinAt, fun t ht => ?_⟩
  obtain ⟨h1, h2⟩ := hc.2 t ht
  rw [curveVelocity_projectPiece S c ht]
  refine ⟨?_, ?_⟩
  · rw [covProjM_metric_isometry] at h1
    exact h1
  · rw [covProjM_metric_isometry] at h2
    have hT : (timeOrientCov S).field (c.curve t) =
        pullFieldCov S S.timeOrient.field (c.curve t) := rfl
    rw [hT, mfderiv_covProjM_pullFieldCov] at h2
    exact h2

private theorem covProjM_chronological (S : SmoothVacuumBlackHoleExterior)
    {p q : UnivCov S} (h : (timeOrientCov S).Chronological p q) :
    S.timeOrient.Chronological (covProjM S p) (covProjM S q) := by
  induction h with
  | single hpiece =>
    rcases hpiece with ⟨c, htl⟩
    exact TimeOrientation.TimelikePiece.chronological
      ⟨projectPiece S c, projectPiece_isFutureTimelike S htl⟩
  | tail _ hyz ih =>
    rcases hyz with ⟨c, htl⟩
    exact ih.trans (TimeOrientation.TimelikePiece.chronological
      ⟨projectPiece S c, projectPiece_isFutureTimelike S htl⟩)

/-- For any `R_end₀ > S.R_end` and any `pM, pP ∈ S.exterior`, there exist regular points
`p_in, p_out ∈ regularExterior S` whose projections `projReg S p_in, projReg S p_out` lie in
`endQuadBRegR S R_end₀` and satisfy `p_in ≪ pM` and `pP ≪ p_out`. -/
theorem exists_endQuad_chronological_in_out (S : SmoothVacuumBlackHoleExterior)
    {R_end₀ : ℝ} (hR₀ : S.R_end < R_end₀) {pM pP : S.M}
    (hpM : pM ∈ S.exterior) (hpP : pP ∈ S.exterior) :
    ∃ (p_in p_out : S.M),
      p_in ∈ regularExterior S ∧ p_out ∈ regularExterior S ∧
      projReg S p_in ∈ endQuadBRegR S R_end₀ ∧ projReg S p_out ∈ endQuadBRegR S R_end₀ ∧
      S.timeOrient.Chronological p_in pM ∧ S.timeOrient.Chronological pP p_out := by
  rcases hpM.2 with ⟨a_in, ⟨x_in, hx_in, rfl⟩, hchr_ain⟩
  rcases hpP.1 with ⟨a_out, ⟨x_out, hx_out, rfl⟩, hchr_aout⟩
  obtain ⟨R_good, hRg_gt, happrox, _⟩ := exists_asymptotic_good_radius S
  let R : ℝ := max R_good (R_end₀ + 1)
  have hR_gt_2end : 2 * S.R_end + 2 < R := lt_of_lt_of_le hRg_gt (le_max_left _ _)
  have hR_gt_R0 : R_end₀ < R := by
    have : R_end₀ + 1 ≤ R := le_max_right _ _
    linarith
  have hR_pos : 0 < R := lt_trans (lt_trans S.R_end_pos hR₀) hR_gt_R0
  have happrox_R : ∀ x : Coord5, R / 2 ≤ spatialRadius x →
      ∀ i j : Fin 5, |endMetricComp S x i j - minkowski5 i j| ≤ 1 / 500 := by
    intro x hx
    have hle : R_good / 2 ≤ R / 2 := by linarith [le_max_left R_good (R_end₀ + 1)]
    exact happrox x (le_trans hle hx)
  obtain ⟨q₀, _, hq₀, _, _, _⟩ := exists_endSheets_chronological_around S (covBase S)
  let w_in : UnivCov S := endSheetChart S q₀ hq₀ x_in
  let w_out : UnivCov S := endSheetChart S q₀ hq₀ x_out
  have hw_in : w_in ∈ endSheet S q₀ := endSheetChart_mem S q₀ hq₀ hx_in
  have hw_out : w_out ∈ endSheet S q₀ := endSheetChart_mem S q₀ hq₀ hx_out
  let z₀ : Coord5 := ![0, R, 0, 0, 0]
  let z_quad : Coord5 := ![0, R, 0, R, 0]
  have hz₀_dom : z₀ ∈ endDomain S.R_end := by
    change S.R_end < Real.sqrt (R ^ 2 + 0 ^ 2 + 0 ^ 2 + 0 ^ 2)
    rw [show R ^ 2 + 0 ^ 2 + 0 ^ 2 + 0 ^ 2 = R ^ 2 by ring, Real.sqrt_sq hR_pos.le]
    exact lt_trans hR₀ hR_gt_R0
  have hsq_quad : S.R_end < Real.sqrt (R ^ 2 + R ^ 2) := by
    rw [Real.lt_sqrt S.R_end_pos.le]
    have h1 : S.R_end < R := lt_trans hR₀ hR_gt_R0
    nlinarith [S.R_end_pos]
  have hz_quad_dom : z_quad ∈ endDomain S.R_end := by
    change S.R_end < Real.sqrt (R ^ 2 + 0 ^ 2 + R ^ 2 + 0 ^ 2)
    rw [show R ^ 2 + 0 ^ 2 + R ^ 2 + 0 ^ 2 = R ^ 2 + R ^ 2 by ring]
    exact hsq_quad
  have hseg_zq : ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      (1 - τ) • z_quad + τ • z₀ ∈ endDomain S.R_end := by
    intro τ _
    change S.R_end < spatialRadius ((1 - τ) • z_quad + τ • z₀)
    unfold spatialRadius
    rw [Real.lt_sqrt S.R_end_pos.le]
    simp only [z_quad, z₀, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have h1 : S.R_end < R := lt_trans hR₀ hR_gt_R0
    have hsq1 : ((1 - τ) * R + τ * R) ^ 2 = R ^ 2 := by ring
    nlinarith [S.R_end_pos, sq_nonneg ((1 - τ) * R + τ * 0)]
  have hseg_qz : ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      (1 - τ) • z₀ + τ • z_quad ∈ endDomain S.R_end := by
    intro τ ⟨h0, h1⟩
    have heq : (1 - τ) • z₀ + τ • z_quad = (1 - (1 - τ)) • z_quad + (1 - τ) • z₀ := by
      ext i; simp; ring
    rw [heq]; exact hseg_zq (1 - τ) ⟨by linarith, by linarith⟩
  obtain ⟨t_zq, _, hchr_zq⟩ := endSheetChart_segment_exists_chronological S q₀ hq₀
    (show z_quad 0 = 0 from rfl) (show z₀ 0 = 0 from rfl) hseg_zq
  obtain ⟨t_qz, _, hchr_qz⟩ := endSheetChart_segment_exists_chronological S q₀ hq₀
    (show z₀ 0 = 0 from rfl) (show z_quad 0 = 0 from rfl) hseg_qz
  obtain ⟨s₁, hchr_z_win⟩ :=
    (endSheet_pole_connects_all S q₀ hq₀ hR_gt_2end happrox_R hw_in).1
  obtain ⟨s₂, hchr_wout_z⟩ :=
    (endSheet_pole_connects_all S q₀ hq₀ hR_gt_2end happrox_R hw_out).2
  -- Build `p_in` and `p_out` as stationary shifts of `S.endChart z_quad`
  have hz_quad_reg : S.endChart z_quad ∈ regularExterior S :=
    (endChart_quadrant_regular_and_free S hR_pos hR_pos hsq_quad).2.1
  have hz_quad_B : projReg S (S.endChart z_quad) ∈ endQuadBRegR S R_end₀ :=
    ⟨R, R, hR_gt_R0, hR_gt_R0, rfl⟩
  let s_in : ℝ := -s₁ - t_zq
  let s_out : ℝ := s₂ + t_qz
  let p_in : S.M := S.stationFlow s_in (S.endChart z_quad)
  let p_out : S.M := S.stationFlow s_out (S.endChart z_quad)
  have hpin_reg : p_in ∈ regularExterior S :=
    stationFlow_mem_regularExterior S s_in hz_quad_reg
  have hpout_reg : p_out ∈ regularExterior S :=
    stationFlow_mem_regularExterior S s_out hz_quad_reg
  have hpin_B : projReg S p_in ∈ endQuadBRegR S R_end₀ := by
    dsimp [p_in]; rw [projReg_station S s_in hz_quad_reg]; exact hz_quad_B
  have hpout_B : projReg S p_out ∈ endQuadBRegR S R_end₀ := by
    dsimp [p_out]; rw [projReg_station S s_out hz_quad_reg]; exact hz_quad_B
  -- Chronology `p_in ≪ S.endChart x_in ≪ pM`
  have hcov_in : (timeOrientCov S).Chronological
      (stationFlowCov S s_in (endSheetChart S q₀ hq₀ z_quad)) w_in := by
    have h1 := stationFlowCov_preserves_chronological S s_in hchr_zq
    rw [endSheetChart_station S q₀ hq₀ t_zq hz₀_dom, ← stationFlowCov_add,
        show s_in + t_zq = -s₁ by dsimp [s_in]; ring] at h1
    have h2 := stationFlowCov_preserves_chronological S (-s₁) hchr_z_win
    rw [← stationFlowCov_add, neg_add_cancel, stationFlowCov_zero] at h2
    exact h1.trans h2
  have hM_in : S.timeOrient.Chronological p_in (S.endChart x_in) := by
    have hp := covProjM_chronological S hcov_in
    rw [covProjM_stationFlowCov, covProjM_endSheetChart S q₀ hq₀ hz_quad_dom,
        show covProjM S w_in = S.endChart x_in from covProjM_endSheetChart S q₀ hq₀ hx_in] at hp
    exact hp
  -- Chronology `pP ≪ S.endChart x_out ≪ p_out`
  have hcov_out : (timeOrientCov S).Chronological
      w_out (stationFlowCov S s_out (endSheetChart S q₀ hq₀ z_quad)) := by
    rw [endSheetChart_station S q₀ hq₀ s₂ hz₀_dom] at hchr_wout_z
    have h2 := stationFlowCov_preserves_chronological S s₂ hchr_qz
    rw [endSheetChart_station S q₀ hq₀ t_qz hz_quad_dom, ← stationFlowCov_add] at h2
    exact hchr_wout_z.trans h2
  have hM_out : S.timeOrient.Chronological (S.endChart x_out) p_out := by
    have hp := covProjM_chronological S hcov_out
    rw [show covProjM S w_out = S.endChart x_out from covProjM_endSheetChart S q₀ hq₀ hx_out,
        covProjM_stationFlowCov, covProjM_endSheetChart S q₀ hq₀ hz_quad_dom] at hp
    exact hp
  exact ⟨p_in, p_out, hpin_reg, hpout_reg, hpin_B, hpout_B,
    hM_in.trans hchr_ain, hchr_aout.trans hM_out⟩

/-- Through any point `p₀ ∈ regularExterior S`, construct a short smooth future-timelike segment
`C_mid : RegTimelikeCurveOn S pM pP (1 / 3) (2 / 3)` inside `regularExterior S` passing through
`p₀` at `t = 1 / 2`. -/
theorem exists_short_regular_timelike_through (S : SmoothVacuumBlackHoleExterior)
    {p₀ : S.M} (hp₀ : p₀ ∈ regularExterior S) :
    ∃ (pM pP : S.M) (C_mid : RegTimelikeCurveOn S pM pP (1 / 3) (2 / 3)),
      pM ∈ regularExterior S ∧ pP ∈ regularExterior S ∧ C_mid.γ (1 / 2) = p₀ := by
  let e := chartAt Coord5 p₀
  have he : e ∈ IsManifold.maximalAtlas IC₅ ∞ S.M := IsManifold.chart_mem_maximalAtlas p₀
  have hp₀_src : p₀ ∈ e.source := mem_chart_source Coord5 p₀
  let x₀ : Coord5 := e p₀
  have hx₀_tgt : x₀ ∈ e.target := e.map_source hp₀_src
  let W_tgt : Set Coord5 := e.target ∩ e.symm ⁻¹' regularExterior S
  have hW_open : IsOpen W_tgt :=
    e.continuousOn_invFun.isOpen_inter_preimage e.open_target (isOpen_regularExterior S)
  have hx₀_W : x₀ ∈ W_tgt :=
    ⟨hx₀_tgt, by change e.symm (e p₀) ∈ regularExterior S; rw [e.left_inv hp₀_src]; exact hp₀⟩
  let v₀ : Coord5 := mvfderiv IC₅ e p₀ (S.timeOrient.field p₀)
  let B : Coord5 → Coord5 →L[ℝ] Coord5 →L[ℝ] ℝ :=
    AtlasChart.metricInChart S.g.toPseudoRiemannianMetric e
  have hB_cont : ContinuousOn B e.target :=
    (AtlasChart.metricInChart_smooth S.g.toPseudoRiemannianMetric e he).continuousOn
  let τ_ch : Coord5 → Coord5 := fun y =>
    mvfderiv IC₅ e (e.symm y) (S.timeOrient.field (e.symm y))
  have hτ_ch_cont : ContinuousOn τ_ch e.target := by
    intro y hy
    have hsymm_c : ContinuousAt e.symm y :=
      (contMDiffAt_symm_of_mem_maximalAtlas he hy).continuousAt
    have hsec_c : ContinuousAt (fun x => TotalSpace.mk' Coord5 x (S.timeOrient.field x)) (e.symm y) :=
      S.timeOrient.continuous.continuousAt
    have htm_sm : ContMDiffAt IC₅.tangent IC₅.tangent ∞ (tangentMap IC₅ IC₅ e)
        (TotalSpace.mk' Coord5 (e.symm y) (S.timeOrient.field (e.symm y))) :=
      (contMDiffAt_of_mem_maximalAtlas he (e.map_target hy)).contMDiffAt_tangentMap (by simp)
    have hsnd_c : Continuous (fun z : TangentBundle IC₅ Coord5 => z.2) :=
      (contMDiff_snd_tangentBundle_modelSpace (n := ∞) Coord5 IC₅).continuous
    have hc1 := ContinuousAt.comp
      (f := fun x => TotalSpace.mk' Coord5 x (S.timeOrient.field x)) htm_sm.continuousAt hsec_c
    have hc2 := ContinuousAt.comp (f := e.symm) hc1 hsymm_c
    exact (ContinuousAt.comp (g := fun z : TangentBundle IC₅ Coord5 => z.2) hsnd_c.continuousAt hc2).continuousWithinAt
  have hB_eval : ∀ {p' : S.M} (hp' : p' ∈ e.source) (u w : TangentSpace IC₅ p'),
      B (e p') (mvfderiv IC₅ e p' u) (mvfderiv IC₅ e p' w) = S.g.form p' u w := by
    intro p' hp' u w
    dsimp only [B, AtlasChart.metricInChart, ContinuousLinearMap.bilinearComp_apply]
    have hleft : e.symm (e p') = p' := e.left_inv hp'
    have hinv := AtlasConnection.mvfderiv_chart_isInvertible e he hp'
    have haux : ∀ {q' : S.M} (hq' : q' = p'),
        S.g.form q' ((mvfderiv IC₅ e q').inverse (mvfderiv IC₅ e p' u))
          ((mvfderiv IC₅ e q').inverse (mvfderiv IC₅ e p' w)) = S.g.form p' u w := by
      rintro _ rfl; rw [hinv.inverse_apply_self, hinv.inverse_apply_self]
    exact haux hleft
  let φ_neg : Coord5 → ℝ := fun y => max (B y v₀ v₀) (B y (τ_ch y) v₀)
  have hφ_neg_x0 : φ_neg x₀ < 0 := by
    have hsymm : e.symm x₀ = p₀ := e.left_inv hp₀_src
    have hτ0 : τ_ch x₀ = v₀ := by dsimp [τ_ch, v₀]; rw [hsymm]
    dsimp [φ_neg]; rw [hτ0, max_self]
    dsimp [x₀, v₀]; rw [hB_eval hp₀_src]
    exact S.timeOrient.timelike p₀
  have hφ_cont_x0 : ContinuousAt φ_neg x₀ := by
    have hB_at : ContinuousAt B x₀ := hB_cont.continuousAt (e.open_target.mem_nhds hx₀_tgt)
    have hτ_at : ContinuousAt τ_ch x₀ := hτ_ch_cont.continuousAt (e.open_target.mem_nhds hx₀_tgt)
    exact ((hB_at.clm_apply continuousAt_const).clm_apply continuousAt_const).max
      ((hB_at.clm_apply hτ_at).clm_apply continuousAt_const)
  have hnhds : W_tgt ∩ φ_neg ⁻¹' Set.Iio 0 ∈ 𝓝 x₀ :=
    Filter.inter_mem (hW_open.mem_nhds hx₀_W)
      (hφ_cont_x0.preimage_mem_nhds (isOpen_Iio.mem_nhds hφ_neg_x0))
  obtain ⟨ρ₁, hρ₁_pos, hball₁⟩ := Metric.mem_nhds_iff.mp hnhds
  let κ : ℝ := ρ₁ / (2 * (‖v₀‖ + 1))
  have hκ_pos : 0 < κ := div_pos hρ₁_pos (by positivity)
  let x_lin : ℝ → Coord5 := fun t => x₀ + ((t - 1 / 2) * κ) • v₀
  have hx_lin_cd : ContDiff ℝ ∞ x_lin :=
    contDiff_const.add (((contDiff_id.sub contDiff_const).mul contDiff_const).smul contDiff_const)
  have hx_lin_ball : ∀ t ∈ Set.Ioo ((1 / 3 : ℝ) - 1 / 6) ((2 / 3 : ℝ) + 1 / 6),
      x_lin t ∈ Metric.ball x₀ ρ₁ := by
    intro t ⟨ht1, ht2⟩
    rw [Metric.mem_ball, dist_eq_norm]
    dsimp [x_lin]; rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos hκ_pos]
    have habs : |t - 1 / 2| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
    have hκv : κ * ‖v₀‖ < ρ₁ := by
      dsimp [κ]
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith [norm_nonneg v₀, hρ₁_pos]
    calc |t - 1 / 2| * κ * ‖v₀‖
        = |t - 1 / 2| * (κ * ‖v₀‖) := by ring
      _ ≤ 1 * (κ * ‖v₀‖) := mul_le_mul_of_nonneg_right habs.le (mul_nonneg hκ_pos.le (norm_nonneg v₀))
      _ < ρ₁ := by linarith
  let γ_mid : ℝ → S.M := e.symm ∘ x_lin
  have hγ_sm : ContMDiffOn 𝓘(ℝ, ℝ) IC₅ ∞ γ_mid
      (Set.Ioo ((1 / 3 : ℝ) - 1 / 6) ((2 / 3 : ℝ) + 1 / 6)) := by
    intro t ht
    have hxt : x_lin t ∈ e.target := (hball₁ (hx_lin_ball t ht)).1.1
    exact ((contMDiffAt_symm_of_mem_maximalAtlas he hxt).comp t
      hx_lin_cd.contMDiff.contMDiffAt).contMDiffWithinAt
  have hγ_reg : ∀ t ∈ Set.Icc (1 / 3 : ℝ) (2 / 3), γ_mid t ∈ regularExterior S := by
    intro t ⟨ht1, ht2⟩
    exact (hball₁ (hx_lin_ball t ⟨by linarith, by linarith⟩)).1.2
  have hγ_half : γ_mid (1 / 2) = p₀ := by
    dsimp [γ_mid, x_lin]
    rw [sub_self, zero_mul, zero_smul, add_zero]
    exact e.left_inv hp₀_src
  refine ⟨γ_mid (1 / 3), γ_mid (2 / 3), {
    hab := by norm_num
    δ := 1 / 6
    hδ := by norm_num
    γ := γ_mid
    smooth := hγ_sm
    start_eq := rfl
    finish_eq := rfl
    reg := hγ_reg
    timelike := fun t ⟨ht1, ht2⟩ => ?_
  }, hγ_reg (1 / 3) ⟨le_rfl, by norm_num⟩, hγ_reg (2 / 3) ⟨by norm_num, le_rfl⟩, hγ_half⟩
  have ht_ioo : t ∈ Set.Ioo ((1 / 3 : ℝ) - 1 / 6) ((2 / 3 : ℝ) + 1 / 6) :=
    ⟨by linarith, by linarith⟩
  have hxt_b := hx_lin_ball t ht_ioo
  obtain ⟨⟨hxt_tgt, _⟩, hφ_lt⟩ := hball₁ hxt_b
  have hγ_at : ContMDiffAt 𝓘(ℝ, ℝ) IC₅ ∞ γ_mid t :=
    hγ_sm.contMDiffAt (isOpen_Ioo.mem_nhds ht_ioo)
  have hγ_src : γ_mid t ∈ e.source := e.map_target hxt_tgt
  have hev_ch : (e ∘ γ_mid) =ᶠ[𝓝 t] x_lin := by
    filter_upwards [isOpen_Ioo.mem_nhds ht_ioo] with s hs
    dsimp [γ_mid]; exact e.right_inv (hball₁ (hx_lin_ball s hs)).1.1
  have hxl_hd : HasDerivAt x_lin (κ • v₀) t := by
    have h1 : HasDerivAt (fun s : ℝ => (s - 1 / 2) * κ) κ t := by
      simpa only [one_mul] using ((hasDerivAt_id' t).sub_const (1 / 2 : ℝ)).mul_const κ
    simpa only [zero_add] using (h1.smul_const v₀).const_add x₀
  have hmv_vel : mvfderiv IC₅ e (γ_mid t) (curveVelocity (I := IC₅) γ_mid t) = κ • v₀ := by
    rw [mvfderiv_chart_curveVelocity e he hγ_at hγ_src,
        (hxl_hd.congr_of_eventuallyEq hev_ch).deriv]
  have he_γ : e (γ_mid t) = x_lin t := e.right_inv hxt_tgt
  have hB1 : S.g.form (γ_mid t) (curveVelocity (I := IC₅) γ_mid t)
      (curveVelocity (I := IC₅) γ_mid t) =
      κ * (κ * B (x_lin t) v₀ v₀) := by
    rw [← hB_eval hγ_src, he_γ, hmv_vel, (B (x_lin t)).map_smul, _root_.smul_apply,
        ContinuousLinearMap.map_smul, smul_eq_mul, smul_eq_mul]
  have hB2 : S.g.form (γ_mid t) (S.timeOrient.field (γ_mid t))
      (curveVelocity (I := IC₅) γ_mid t) =
      κ * B (x_lin t) (τ_ch (x_lin t)) v₀ := by
    have hτ_eq : mvfderiv IC₅ e (γ_mid t) (S.timeOrient.field (γ_mid t)) = τ_ch (x_lin t) := rfl
    rw [← hB_eval hγ_src, he_γ, hτ_eq, hmv_vel,
        (B (x_lin t) (τ_ch (x_lin t))).map_smul, smul_eq_mul]
  rw [hB1, hB2]
  have hlt1 : B (x_lin t) v₀ v₀ < 0 := lt_of_le_of_lt (le_max_left _ _) hφ_lt
  have hlt2 : B (x_lin t) (τ_ch (x_lin t)) v₀ < 0 := lt_of_le_of_lt (le_max_right _ _) hφ_lt
  exact ⟨by nlinarith [mul_pos hκ_pos hκ_pos], mul_neg_of_pos_of_neg hκ_pos hlt2⟩

/-- The zero locus `zeroSetB S = {b : BReg S | (gramOnB S b).det = 0}` is empty. -/
theorem zeroSetB_eq_empty (S : SmoothVacuumBlackHoleExterior) : zeroSetB S = ∅ := by
  obtain ⟨R_end₀, hR₀, hdet_neg_end⟩ := exists_endQuad_gramOnB_det_neg S
  refine no_invariant_zero_set_crossed_from_end S hR₀ (isClosed_zeroSetB S)
    (fun b hb hbZ => (hdet_neg_end b hb).ne hbZ)
    (vecY' S) (vecY'_contMDiff S) (zeroSetB_invariant_vecY' S) ?_
  intro b₀ hb₀
  obtain ⟨p₀, hp₀_reg, rfl⟩ := projReg_surj S b₀
  obtain ⟨pM, pP, C_mid, hpM_reg, hpP_reg, hC_mid_half⟩ :=
    exists_short_regular_timelike_through S hp₀_reg
  obtain ⟨p_in, p_out, hpin_reg, hpout_reg, hb_in, hb_out, hchr_in, hchr_out⟩ :=
    exists_endQuad_chronological_in_out S hR₀ hpM_reg.1 hpP_reg.1
  obtain ⟨P_in⟩ := exists_timelikeChainWithin_exterior S hpin_reg.1 hpM_reg.1 hchr_in
  obtain ⟨P_out⟩ := exists_timelikeChainWithin_exterior S hpP_reg.1 hpout_reg.1 hchr_out
  obtain ⟨U_Lin, U_Rin, _, hpin_UL, _, hpM_UR, hjoin_in⟩ :=
    timelikeChainWithin_to_regTimelikeCurveOn S P_in
  obtain ⟨U_Lout, U_Rout, _, hpP_UL, _, hpout_UR, hjoin_out⟩ :=
    timelikeChainWithin_to_regTimelikeCurveOn S P_out
  obtain ⟨C_in0⟩ := hjoin_in p_in ⟨hpin_UL, hpin_reg⟩ pM ⟨hpM_UR, hpM_reg⟩
  obtain ⟨C_out0⟩ := hjoin_out pP ⟨hpP_UL, hpP_reg⟩ p_out ⟨hpout_UR, hpout_reg⟩
  let C_in := C_in0.reparam (by norm_num : (0 : ℝ) < 1 / 3)
  let C_out := C_out0.reparam (by norm_num : (2 / 3 : ℝ) < 1)
  obtain ⟨C_12, _, hkeep_R1⟩ := merge_regTimelikeCurveOn S
    (by norm_num : (0 : ℝ) < 1 / 3) (by norm_num : (1 / 3 : ℝ) < 2 / 3)
    C_in C_mid (ε_keep := 1 / 12) (by norm_num)
  obtain ⟨C_all, hkeep_L2, _⟩ := merge_regTimelikeCurveOn S
    (by norm_num : (0 : ℝ) < 2 / 3) (by norm_num : (2 / 3 : ℝ) < 1)
    C_12 C_out (ε_keep := 1 / 12) (by norm_num)
  have hC_all_half : C_all.γ (1 / 2) = p₀ := by
    rw [hkeep_L2 (1 / 2) (by norm_num), hkeep_R1 (1 / 2) (by norm_num), hC_mid_half]
  -- Choose `0 < δ_c < C_all.δ` keeping `C_all.γ` inside `regularExterior S` on `(-δ_c, 1 + δ_c)`
  have hγ0_at : ContMDiffAt 𝓘(ℝ, ℝ) IC₅ ∞ C_all.γ 0 :=
    C_all.smooth.contMDiffAt (isOpen_Ioo.mem_nhds ⟨by linarith [C_all.hδ], by linarith [C_all.hδ]⟩)
  have hγ1_at : ContMDiffAt 𝓘(ℝ, ℝ) IC₅ ∞ C_all.γ 1 :=
    C_all.smooth.contMDiffAt (isOpen_Ioo.mem_nhds ⟨by linarith [C_all.hδ], by linarith [C_all.hδ]⟩)
  obtain ⟨δ₀, hδ₀_pos, hb₀_reg⟩ := Metric.mem_nhds_iff.mp
    (hγ0_at.continuousAt.preimage_mem_nhds
      ((isOpen_regularExterior S).mem_nhds (C_all.reg 0 ⟨le_rfl, zero_le_one⟩)))
  obtain ⟨δ₁, hδ₁_pos, hb₁_reg⟩ := Metric.mem_nhds_iff.mp
    (hγ1_at.continuousAt.preimage_mem_nhds
      ((isOpen_regularExterior S).mem_nhds (C_all.reg 1 ⟨zero_le_one, le_rfl⟩)))
  let δ_c : ℝ := min (C_all.δ / 2) (min (δ₀ / 2) (δ₁ / 2))
  have hδ_c_pos : 0 < δ_c :=
    lt_min (half_pos C_all.hδ) (lt_min (half_pos hδ₀_pos) (half_pos hδ₁_pos))
  have hγ_reg_ext : ∀ s ∈ Set.Ioo (-δ_c) (1 + δ_c), C_all.γ s ∈ regularExterior S := by
    intro s ⟨hs_lo, hs_hi⟩
    by_cases hs0 : s < 0
    · apply hb₀_reg
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_neg hs0]
      have : δ_c ≤ δ₀ / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
      linarith
    · by_cases hs1 : s ≤ 1
      · exact C_all.reg s ⟨not_lt.mp hs0, hs1⟩
      · apply hb₁_reg
        rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (by linarith)]
        have : δ_c ≤ δ₁ / 2 := le_trans (min_le_right _ _) (min_le_right _ _)
        linarith
  let c : ℝ → BReg S := projReg S ∘ C_all.γ
  have hc_sm : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, Plane) ∞ c (Set.Ioo (-δ_c) (1 + δ_c)) := by
    have hsub_ioo : Set.Ioo (-δ_c) (1 + δ_c) ⊆ Set.Ioo (0 - C_all.δ) (1 + C_all.δ) := by
      intro s ⟨h1, h2⟩
      have : δ_c ≤ C_all.δ / 2 := min_le_left _ _
      exact ⟨by linarith [C_all.hδ], by linarith [C_all.hδ]⟩
    exact (projReg_smooth S).comp (C_all.smooth.mono hsub_ioo) hγ_reg_ext
  refine ⟨δ_c, c, hδ_c_pos, hc_sm,
    by dsimp [c]; rw [C_all.start_eq]; exact hb_in,
    by dsimp [c]; rw [C_all.finish_eq]; exact hb_out,
    ⟨1 / 2, ⟨by norm_num, by norm_num⟩, by dsimp [c]; rw [hC_all_half]⟩, ?_⟩
  intro s hs hsZ
  have hs_ioo : s ∈ Set.Ioo (0 - C_all.δ) (1 + C_all.δ) :=
    ⟨by linarith [hs.1, C_all.hδ], by linarith [hs.2, C_all.hδ]⟩
  have hγ_md : MDifferentiableAt 𝓘(ℝ, ℝ) IC₅ C_all.γ s :=
    (C_all.smooth.contMDiffAt (isOpen_Ioo.mem_nhds hs_ioo)).mdifferentiableAt (by simp)
  have hpr_md : MDifferentiableAt IC₅ 𝓘(ℝ, Plane) (projReg S) (C_all.γ s) :=
    ((projReg_smooth S).contMDiffAt ((isOpen_regularExterior S).mem_nhds (C_all.reg s hs))).mdifferentiableAt
      (by simp)
  have hmc : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Plane) c s (show TangentSpace 𝓘(ℝ, ℝ) s from (1 : ℝ)) =
      mfderiv IC₅ 𝓘(ℝ, Plane) (projReg S) (C_all.γ s) (curveVelocity (I := IC₅) C_all.γ s) :=
    mfderiv_comp_apply (g := projReg S) (f := C_all.γ) s hpr_md hγ_md
      (show TangentSpace 𝓘(ℝ, ℝ) s from (1 : ℝ))
  have hgoal := vecY'_crossing_neg_on_zeroSetB S (C_all.reg s hs)
    (by simpa only [c, Function.comp_apply] using hsZ)
    (C_all.timelike s hs).1 (C_all.timelike s hs).2
  rw [← hmc] at hgoal
  exact hgoal

/-- **Theorem B (`SmoothVacuumBlackHoleExterior.regular_orbit_gram`)**:
At every regular point `p ∈ S.exterior` where `(S.Φ₁ p, S.Φ₂ p)` are linearly independent,
the `2 × 2` axial Killing Gram block is strictly positive definite and the `3 × 3`
stationary-axial Killing Gram determinant `(S.killingGram p).det` is strictly negative. -/
theorem _root_.TruthMines.Results.VacuumBlackLensNonexistence.SmoothVacuumBlackHoleExterior.regular_orbit_gram
    (S : SmoothVacuumBlackHoleExterior) :
    ∀ p ∈ S.exterior,
      (∀ c : Fin 2 → ℝ, c 0 • S.Φ₁ p + c 1 • S.Φ₂ p = 0 → c = 0) →
      (∀ c : Fin 2 → ℝ, c ≠ 0 →
        0 < S.g.form p (c 0 • S.Φ₁ p + c 1 • S.Φ₂ p) (c 0 • S.Φ₁ p + c 1 • S.Φ₂ p)) ∧
      (S.killingGram p).det < 0 := by
  have hdet_cont : Continuous (fun b : BReg S => (gramOnB S b).det) := by
    have heq : (fun b : BReg S => (gramOnB S b).det) =
        fun b => ∑ τ : Equiv.Perm (Fin 3),
          (Equiv.Perm.sign τ : ℝ) * ∏ k : Fin 3, gramOnB S b (τ k) k := by
      funext b; rw [Matrix.det_apply]
      refine Finset.sum_congr rfl fun τ _ => by rw [Units.smul_def, zsmul_eq_mul]
    rw [heq]
    exact continuous_finsetSum Finset.univ fun τ _ =>
      continuous_const.mul (continuous_finsetProd Finset.univ fun k _ =>
        continuous_gramOnB_entry S (τ k) k)
  have hzero_empty : zeroSetB S = ∅ := zeroSetB_eq_empty S
  have hdet_ne : ∀ b : BReg S, (gramOnB S b).det ≠ 0 := by
    intro b h0
    have : b ∈ zeroSetB S := h0
    rw [hzero_empty] at this
    exact this
  let U_neg : Set (BReg S) := {b : BReg S | (gramOnB S b).det < 0}
  have hU_open : IsOpen U_neg := isOpen_lt hdet_cont continuous_const
  have hU_closed : IsClosed U_neg := by
    have heq : U_neg = {b : BReg S | (gramOnB S b).det ≤ 0} := by
      ext b; change (gramOnB S b).det < 0 ↔ (gramOnB S b).det ≤ 0
      exact ⟨le_of_lt, fun hle => lt_of_le_of_ne hle (hdet_ne b)⟩
    rw [heq]
    exact isClosed_le hdet_cont continuous_const
  obtain ⟨R_end₀, hR₀, hdet_neg_end⟩ := exists_endQuad_gramOnB_det_neg S
  have hU_ne : U_neg.Nonempty := by
    let r₁ : ℝ := R_end₀ + 1
    have hr₁_gt : R_end₀ < r₁ := by dsimp [r₁]; linarith
    let b_end : BReg S := projReg S (S.endChart ![0, r₁, 0, r₁, 0])
    have hb_mem : b_end ∈ endQuadBRegR S R_end₀ := ⟨r₁, r₁, hr₁_gt, hr₁_gt, rfl⟩
    exact ⟨b_end, hdet_neg_end b_end hb_mem⟩
  have hU_univ : U_neg = Set.univ := IsClopen.eq_univ ⟨hU_closed, hU_open⟩ hU_ne
  intro p hp hlin
  have hp_reg : p ∈ regularExterior S := ⟨hp, hlin⟩
  refine ⟨fun c hc => regular_axial_pos S hp_reg hc, ?_⟩
  rw [← gramOnB_eq S hp_reg]
  change projReg S p ∈ U_neg
  rw [hU_univ]
  trivial

end PerturbationAndCompletion

end

end TruthMines.Results.VacuumBlackLensNonexistence.Reduction.OrbitManifold
