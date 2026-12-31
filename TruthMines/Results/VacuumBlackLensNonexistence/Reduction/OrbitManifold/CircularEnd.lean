module

public import TruthMines.Results.VacuumBlackLensNonexistence.Reduction.OrbitManifold.AsymptoticDivision
public import TruthMines.Results.VacuumBlackLensNonexistence.Reduction.OrbitManifold.VacuumCircularity
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Asymptotically Circularized End Chart (`CircularEndChart S`)

Constructs `CircularEndChart S` for any `S : SmoothVacuumBlackHoleExterior` by:
1. Pulling back `S.g` along `S.endChart` on `endDomain (R0End S)` (`R0End S = max S.R_end 1`)
   and solving the normalized nondegenerate `3 × 3` circularity linear system
   `Gtilde1 * A_end = Mtilde1` via `divP2` / `divQ2` from `AsymptoticDivision.lean`.
2. Building the `C^∞` `ℝ_t × U(1)²`-invariant shift 1-forms `omegaComp S r i` with decay
   `O_∞(r^{-α})` (`r = 0`) and `O_∞(r^{-α - 1})` (`r = 1, 2`), and proving closedness
   `∂_j (omegaComp S r i) = ∂_i (omegaComp S r j)` on `endDomain R_inv` from
   `circularity_flat_connection_of_regular_section`, `axialRot5`-invariance, and density.
3. Integrating `omegaComp` radially from infinity (`∫_{Ioi 1}`) to obtain `C^∞` invariant shift
   potentials `psiPotential S r` with `HasFDerivAt (psiPotential S r) (-omegaCLM S r x) x`,
   inheriting `C^∞` smoothness and differentiated decay directly from `-omegaCLM`.
4. Defining `circEndMap S x := S.endChart (shiftMap S x)` and deriving its metric pullback
   `g_circ(x)(u, v) = gEnd S x (U_shift S x u) (U_shift S x v)` by flow-isometry equivariance,
   yielding `endMap_decay`, `endMap_diffeo`, `endMap_circular`, and `circularEndChart_exists`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.VacuumBlackLensNonexistence.Reduction.OrbitManifold

open Bundle Filter Matrix MeasureTheory Set Topology TruthMines.Results.WeylBlackLens
open scoped ContDiff Manifold

noncomputable section

/-! ## Section 1: Pullback Metric `gEnd`, Killing/Radial Fields, and Normalized System -/

/-- Base radius `R₀ = max S.R_end 1 ≥ 1`. -/
def R0End (S : SmoothVacuumBlackHoleExterior) : ℝ := max S.R_end 1

theorem R0End_ge_one (S : SmoothVacuumBlackHoleExterior) : 1 ≤ R0End S := le_max_right _ _

theorem R0End_pos (S : SmoothVacuumBlackHoleExterior) : 0 < R0End S :=
  lt_of_lt_of_le zero_lt_one (R0End_ge_one S)

theorem R0End_ge_Rend (S : SmoothVacuumBlackHoleExterior) : S.R_end ≤ R0End S := le_max_left _ _

private theorem timeShift5_apply (s : ℝ) (x : Coord5) (k : Fin 5) :
    timeShift5 s x k = x k + if k = 0 then s else 0 := by
  simp [timeShift5, Pi.single_apply]

private theorem hasFDerivAt_eq_fderiv {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {f₁' f₂' : E →L[ℝ] F} {x : E}
    (h : HasFDerivAt f f₁' x) (heq : f₁' = f₂') : HasFDerivAt f f₂' x :=
  heq ▸ h

/-- Helper eliminating `tangentSpaceCast` when evaluating `S.g.form` on derivatives of
locally equal manifold-valued maps. -/
theorem metric_eq_of_eventuallyEq {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : SmoothVacuumBlackHoleExterior) {f g : E → S.M} {x : E}
    (heq : f =ᶠ[𝓝 x] g) (u v : E) :
    S.g.form (f x) (mfderiv 𝓘(ℝ, E) IC₅ f x u) (mfderiv 𝓘(ℝ, E) IC₅ f x v) =
    S.g.form (g x) (mfderiv 𝓘(ℝ, E) IC₅ g x u) (mfderiv 𝓘(ℝ, E) IC₅ g x v) := by
  have hpt : f x = g x := heq.self_of_nhds
  have haux : ∀ {p q : S.M} (_ : p = q) (a b : TangentSpace IC₅ q),
      S.g.form p (tangentSpaceCast IC₅ q p a) (tangentSpaceCast IC₅ q p b) = S.g.form q a b := by
    rintro _ _ rfl _ _; rfl
  rw [heq.mfderiv_eq]
  exact haux hpt _ _

/-- Coordinate pullback of `S.g` by `S.endChart` on `Coord5`. -/
def gEnd (S : SmoothVacuumBlackHoleExterior) (x : Coord5) (u v : Coord5) : ℝ :=
  S.g.form (S.endChart x)
    (mfderiv 𝓘(ℝ, Coord5) IC₅ S.endChart x u)
    (mfderiv 𝓘(ℝ, Coord5) IC₅ S.endChart x v)

/-- Matrix entries of `gEnd` in the standard basis of `Coord5`. -/
def gEndMat (S : SmoothVacuumBlackHoleExterior) (x : Coord5) (i j : Fin 5) : ℝ :=
  gEnd S x (Pi.single i 1) (Pi.single j 1)

/-- Deviation `h_ij = (g_end)_ij - η_ij` from Minkowski metric. -/
def hEndMat (S : SmoothVacuumBlackHoleExterior) (x : Coord5) (i j : Fin 5) : ℝ :=
  gEndMat S x i j - minkowski5 i j

theorem gEnd_symm (S : SmoothVacuumBlackHoleExterior) (x u v : Coord5) :
    gEnd S x u v = gEnd S x v u :=
  S.g.symmetric (S.endChart x) _ _

theorem gEndMat_symm (S : SmoothVacuumBlackHoleExterior) (x : Coord5) (i j : Fin 5) :
    gEndMat S x i j = gEndMat S x j i :=
  gEnd_symm S x _ _

theorem hEndMat_symm (S : SmoothVacuumBlackHoleExterior) (x : Coord5) (i j : Fin 5) :
    hEndMat S x i j = hEndMat S x j i := by
  unfold hEndMat
  rw [gEndMat_symm]
  have hm : minkowski5 i j = minkowski5 j i := by
    fin_cases i <;> fin_cases j <;> simp [minkowski5]
  rw [hm]

theorem gEnd_bilin (S : SmoothVacuumBlackHoleExterior) (x u v : Coord5) :
    gEnd S x u v = ∑ i : Fin 5, ∑ j : Fin 5, gEndMat S x i j * u i * v j := by
  have hu : u = ∑ i : Fin 5, u i • (Pi.single i (1 : ℝ) : Coord5) := by
    ext k; simp [Finset.sum_apply, Pi.single_apply]
  have hv : v = ∑ j : Fin 5, v j • (Pi.single j (1 : ℝ) : Coord5) := by
    ext k; simp [Finset.sum_apply, Pi.single_apply]
  let D : Coord5 →L[ℝ] TangentSpace IC₅ (S.endChart x) := mfderiv 𝓘(ℝ, Coord5) IC₅ S.endChart x
  change S.g.form (S.endChart x) (D u) (D v) =
    ∑ i : Fin 5, ∑ j : Fin 5, S.g.form (S.endChart x) (D (Pi.single i 1)) (D (Pi.single j 1)) * u i * v j
  conv_lhs => rw [hu, hv]
  simp only [map_sum, map_smul, _root_.sum_apply, _root_.smul_apply,
    smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem gEnd_add_left (S : SmoothVacuumBlackHoleExterior) (x u₁ u₂ v : Coord5) :
    gEnd S x (u₁ + u₂) v = gEnd S x u₁ v + gEnd S x u₂ v := by
  let D : Coord5 →L[ℝ] TangentSpace IC₅ (S.endChart x) := mfderiv 𝓘(ℝ, Coord5) IC₅ S.endChart x
  change S.g.form (S.endChart x) (D (u₁ + u₂)) (D v) =
    S.g.form (S.endChart x) (D u₁) (D v) + S.g.form (S.endChart x) (D u₂) (D v)
  simp [map_add]

theorem gEnd_add_right (S : SmoothVacuumBlackHoleExterior) (x u v₁ v₂ : Coord5) :
    gEnd S x u (v₁ + v₂) = gEnd S x u v₁ + gEnd S x u v₂ := by
  let D : Coord5 →L[ℝ] TangentSpace IC₅ (S.endChart x) := mfderiv 𝓘(ℝ, Coord5) IC₅ S.endChart x
  change S.g.form (S.endChart x) (D u) (D (v₁ + v₂)) =
    S.g.form (S.endChart x) (D u) (D v₁) + S.g.form (S.endChart x) (D u) (D v₂)
  simp [map_add]

theorem gEnd_sub_right (S : SmoothVacuumBlackHoleExterior) (x u v₁ v₂ : Coord5) :
    gEnd S x u (v₁ - v₂) = gEnd S x u v₁ - gEnd S x u v₂ := by
  let D : Coord5 →L[ℝ] TangentSpace IC₅ (S.endChart x) := mfderiv 𝓘(ℝ, Coord5) IC₅ S.endChart x
  change S.g.form (S.endChart x) (D u) (D (v₁ - v₂)) =
    S.g.form (S.endChart x) (D u) (D v₁) - S.g.form (S.endChart x) (D u) (D v₂)
  simp [map_sub]

theorem gEnd_smul_left (S : SmoothVacuumBlackHoleExterior) (x : Coord5) (c : ℝ) (u v : Coord5) :
    gEnd S x (c • u) v = c * gEnd S x u v := by
  let D : Coord5 →L[ℝ] TangentSpace IC₅ (S.endChart x) := mfderiv 𝓘(ℝ, Coord5) IC₅ S.endChart x
  change S.g.form (S.endChart x) (D (c • u)) (D v) = c * S.g.form (S.endChart x) (D u) (D v)
  simp [map_smul]

theorem gEnd_smul_right (S : SmoothVacuumBlackHoleExterior) (x : Coord5) (c : ℝ) (u v : Coord5) :
    gEnd S x u (c • v) = c * gEnd S x u v := by
  let D : Coord5 →L[ℝ] TangentSpace IC₅ (S.endChart x) := mfderiv 𝓘(ℝ, Coord5) IC₅ S.endChart x
  change S.g.form (S.endChart x) (D u) (D (c • v)) = c * S.g.form (S.endChart x) (D u) (D v)
  simp [map_smul]

theorem gEnd_sum_right {ι : Type} (S : SmoothVacuumBlackHoleExterior) (x u : Coord5)
    (s : Finset ι) (v : ι → Coord5) :
    gEnd S x u (∑ k ∈ s, v k) = ∑ k ∈ s, gEnd S x u (v k) := by
  let D : Coord5 →L[ℝ] TangentSpace IC₅ (S.endChart x) := mfderiv 𝓘(ℝ, Coord5) IC₅ S.endChart x
  change S.g.form (S.endChart x) (D u) (D (∑ k ∈ s, v k)) =
    ∑ k ∈ s, S.g.form (S.endChart x) (D u) (D (v k))
  simp [map_sum]

theorem gEndMat_smooth (S : SmoothVacuumBlackHoleExterior) (i j : Fin 5) :
    ContDiffOn ℝ ∞ (fun x => gEndMat S x i j) (endDomain S.R_end) := by
  intro x hx
  have hAt : ContMDiffAt 𝓘(ℝ, Coord5) IC₅ ∞ S.endChart x :=
    S.endChart_smooth.contMDiffAt ((isOpen_endDomain S.R_end).mem_nhds hx)
  have hvel : ∀ k : Fin 5, ContMDiffAt 𝓘(ℝ, Coord5) IC₅.tangent ∞
      (fun y => TotalSpace.mk' Coord5 (S.endChart y)
        (mfderiv 𝓘(ℝ, Coord5) IC₅ S.endChart y (Pi.single k 1))) x := fun k => by
    let s : ∀ y : Coord5, TangentSpace 𝓘(ℝ, Coord5) y := fun _ => Pi.single k (1 : ℝ)
    have ht : ContMDiffAt (𝓘(ℝ, Coord5)).tangent IC₅.tangent ∞
        (tangentMap 𝓘(ℝ, Coord5) IC₅ S.endChart) (TotalSpace.mk' Coord5 x (s x)) :=
      hAt.contMDiffAt_tangentMap (X := TotalSpace.mk' Coord5 x (s x)) (by simp)
    have hsec : ContMDiffAt 𝓘(ℝ, Coord5) (𝓘(ℝ, Coord5)).tangent ∞
        (fun y : Coord5 => (TotalSpace.mk' Coord5 y (s y) :
          TangentBundle 𝓘(ℝ, Coord5) Coord5)) x := by
      rw [Bundle.contMDiffAt_section]
      have htriv : (fun y : Coord5 => (trivializationAt Coord5 (TangentSpace 𝓘(ℝ, Coord5)) x
          (TotalSpace.mk' Coord5 y (s y) :
            TangentBundle 𝓘(ℝ, Coord5) Coord5)).2) = fun _ => Pi.single k 1 := by
        funext y; simp [s]
      rw [htriv]; exact contMDiffAt_const
    exact ht.comp x hsec
  have hform : ContMDiffAt 𝓘(ℝ, Coord5)
      (𝓘(ℝ, Coord5).prod 𝓘(ℝ, Coord5 →L[ℝ] Coord5 →L[ℝ] ℝ)) ∞
      (fun y => TotalSpace.mk' (Coord5 →L[ℝ] Coord5 →L[ℝ] ℝ)
        (E := fun p : S.M => TangentSpace 𝓘(ℝ, Coord5) p →L[ℝ] TangentSpace 𝓘(ℝ, Coord5) p →L[ℝ] ℝ)
        (S.endChart y) (S.g.form (S.endChart y))) x :=
    (S.g.smooth_form (S.endChart x)).comp x hAt
  have htot := ContMDiffAt.clm_bundle_apply₂ (F₃ := ℝ) (E₃ := fun _ : S.M => ℝ)
    hform (hvel i) (hvel j)
  have hsc : ContMDiffAt 𝓘(ℝ, Coord5) 𝓘(ℝ, ℝ) ∞ (fun y => gEndMat S y i j) x :=
    (contMDiffAt_totalSpace.mp htot).2
  exact (contMDiffAt_iff_contDiffAt.mp hsc).contDiffWithinAt

theorem hEndMat_smooth (S : SmoothVacuumBlackHoleExterior) (i j : Fin 5) :
    ContDiffOn ℝ ∞ (fun x => hEndMat S x i j) (endDomain S.R_end) :=
  (gEndMat_smooth S i j).sub contDiffOn_const

theorem hEndMat_decay (S : SmoothVacuumBlackHoleExterior) (i j : Fin 5) :
    SmoothAsymptoticDecay S.α_decay (R0End S) (fun x => hEndMat S x i j) :=
  smoothAsymptoticDecay_restrict (R0End_ge_Rend S) (S.endChart_decay i j)

theorem gEndMat_decay_zero (S : SmoothVacuumBlackHoleExterior) (i j : Fin 5) :
    SmoothAsymptoticDecay 0 (R0End S) (fun x => gEndMat S x i j) := by
  have heq : (fun x => gEndMat S x i j) = fun x => minkowski5 i j + hEndMat S x i j := by
    ext x; simp [hEndMat]
  rw [heq]
  exact smoothAsymptoticDecay_add
    (smoothAsymptoticDecay_const (R0End S) (R0End_pos S).le (minkowski5 i j))
    (smoothAsymptoticDecay_mono (by linarith [S.α_decay_ge]) (R0End_ge_one S) (hEndMat_decay S i j))
    contDiffOn_const
    ((hEndMat_smooth S i j).mono (endDomain_subset_endDomain (R0End_ge_Rend S)))

theorem mfderiv_endChart_bijective (S : SmoothVacuumBlackHoleExterior) {x : Coord5}
    (hx : x ∈ endDomain S.R_end) :
    Function.Bijective (mfderiv 𝓘(ℝ, Coord5) IC₅ S.endChart x) := by
  have hf_md : MDifferentiableAt 𝓘(ℝ, Coord5) IC₅ S.endChart x :=
    (S.endChart_smooth.contMDiffAt ((isOpen_endDomain S.R_end).mem_nhds hx)).mdifferentiableAt (by simp)
  have hg_md : MDifferentiableAt IC₅ 𝓘(ℝ, Coord5) S.endChartInv (S.endChart x) :=
    (S.endChartInv_smooth.contMDiffAt (S.endChart_open.mem_nhds ⟨x, hx, rfl⟩)).mdifferentiableAt (by simp)
  have hleft_ev : (S.endChartInv ∘ S.endChart) =ᶠ[𝓝 x] id := by
    filter_upwards [(isOpen_endDomain S.R_end).mem_nhds hx] with y hy
    exact S.endChart_left_inv y hy
  have hcomp := mfderiv_comp x hg_md hf_md
  rw [hleft_ev.mfderiv_eq, mfderiv_id] at hcomp
  have hcast : ∀ {a b : Coord5} (hab : a = b) (w : Coord5),
      (tangentSpaceCast 𝓘(ℝ, Coord5) a b :
        TangentSpace 𝓘(ℝ, Coord5) a → TangentSpace 𝓘(ℝ, Coord5) b) w = w := by
    rintro _ _ rfl _; rfl
  have hpt : (S.endChartInv ∘ S.endChart) x = id x := hleft_ev.self_of_nhds
  have hinj : Function.Injective (mfderiv 𝓘(ℝ, Coord5) IC₅ S.endChart x) := fun u v huv => by
    have h1 : (mfderiv IC₅ 𝓘(ℝ, Coord5) S.endChartInv (S.endChart x))
        ((mfderiv 𝓘(ℝ, Coord5) IC₅ S.endChart x) u) = u := by
      have h := congrArg (fun T => T u) hcomp.symm
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h
      exact h.trans (hcast hpt.symm u)
    have h2 : (mfderiv IC₅ 𝓘(ℝ, Coord5) S.endChartInv (S.endChart x))
        ((mfderiv 𝓘(ℝ, Coord5) IC₅ S.endChart x) v) = v := by
      have h := congrArg (fun T => T v) hcomp.symm
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h
      exact h.trans (hcast hpt.symm v)
    rw [← h1, ← h2, huv]
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (mfderiv 𝓘(ℝ, Coord5) IC₅ S.endChart x).toLinearMap) rfl).mp hinj⟩

theorem gEnd_timeShift5 (S : SmoothVacuumBlackHoleExterior) (s : ℝ) {x : Coord5}
    (hx : x ∈ endDomain S.R_end) (u v : Coord5) :
    gEnd S (timeShift5 s x) u v = gEnd S x u v := by
  have hts_mem : timeShift5 s x ∈ endDomain S.R_end := by
    show S.R_end < spatialRadius (timeShift5 s x); rw [spatialRadius_timeShift5]; exact hx
  have hev : (S.endChart ∘ timeShift5 s) =ᶠ[𝓝 x] (S.stationFlow s ∘ S.endChart) := by
    filter_upwards [(isOpen_endDomain S.R_end).mem_nhds hx] with y hy
    exact S.endChart_station s y hy
  have hts_fd : HasFDerivAt (timeShift5 s) (ContinuousLinearMap.id ℝ Coord5) x :=
    (hasFDerivAt_id x).add_const _
  have hmd_e1 : MDifferentiableAt 𝓘(ℝ, Coord5) IC₅ S.endChart (timeShift5 s x) :=
    (S.endChart_smooth.contMDiffAt ((isOpen_endDomain S.R_end).mem_nhds hts_mem)).mdifferentiableAt (by simp)
  have hmd_e0 : MDifferentiableAt 𝓘(ℝ, Coord5) IC₅ S.endChart x :=
    (S.endChart_smooth.contMDiffAt ((isOpen_endDomain S.R_end).mem_nhds hx)).mdifferentiableAt (by simp)
  have hid : ∀ w : Coord5, mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (timeShift5 s) x w = w := fun w => by
    rw [mfderiv_eq_fderiv, hts_fd.fderiv]; rfl
  have hL : ∀ w : Coord5,
      mfderiv 𝓘(ℝ, Coord5) IC₅ (S.endChart ∘ timeShift5 s) x w =
        mfderiv 𝓘(ℝ, Coord5) IC₅ S.endChart (timeShift5 s x) w := fun w => by
    rw [mfderiv_comp_apply x hmd_e1 hts_fd.differentiableAt.mdifferentiableAt w, hid w]
  have hR : ∀ w : Coord5,
      mfderiv 𝓘(ℝ, Coord5) IC₅ (S.stationFlow s ∘ S.endChart) x w =
        mfderiv IC₅ IC₅ (S.stationFlow s) (S.endChart x)
          (mfderiv 𝓘(ℝ, Coord5) IC₅ S.endChart x w) := fun w =>
    mfderiv_comp_apply x ((stationFlow_contMDiff S s).mdifferentiable (by simp) _) hmd_e0 w
  unfold gEnd
  rw [← hL u, ← hL v]
  change S.g.form ((S.endChart ∘ timeShift5 s) x) _ _ = _
  rw [metric_eq_of_eventuallyEq S hev u v, hR u, hR v]
  exact S.station_isom s (S.endChart x) _ _

theorem gEnd_axialRot5 (S : SmoothVacuumBlackHoleExterior) (θ₁ θ₂ : ℝ) {x : Coord5}
    (hx : x ∈ endDomain S.R_end) (u v : Coord5) :
    gEnd S (axialRot5 θ₁ θ₂ x) (axialRot5 θ₁ θ₂ u) (axialRot5 θ₁ θ₂ v) = gEnd S x u v := by
  have hax_mem : axialRot5 θ₁ θ₂ x ∈ endDomain S.R_end := by
    show S.R_end < spatialRadius (axialRot5 θ₁ θ₂ x); rw [spatialRadius_axialRot5]; exact hx
  have hev : (S.endChart ∘ axialRot5 θ₁ θ₂) =ᶠ[𝓝 x] (S.axialFlow θ₁ θ₂ ∘ S.endChart) := by
    filter_upwards [(isOpen_endDomain S.R_end).mem_nhds hx] with y hy
    exact S.endChart_axial θ₁ θ₂ y hy
  let A : Coord5 →L[ℝ] Coord5 := (axialRot5CLM θ₁ θ₂).toContinuousLinearMap
  have hA_fd : HasFDerivAt (axialRot5 θ₁ θ₂) A x := A.hasFDerivAt
  have hmd_e1 : MDifferentiableAt 𝓘(ℝ, Coord5) IC₅ S.endChart (axialRot5 θ₁ θ₂ x) :=
    (S.endChart_smooth.contMDiffAt ((isOpen_endDomain S.R_end).mem_nhds hax_mem)).mdifferentiableAt (by simp)
  have hmd_e0 : MDifferentiableAt 𝓘(ℝ, Coord5) IC₅ S.endChart x :=
    (S.endChart_smooth.contMDiffAt ((isOpen_endDomain S.R_end).mem_nhds hx)).mdifferentiableAt (by simp)
  have hAw : ∀ w : Coord5, mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (axialRot5 θ₁ θ₂) x w = axialRot5 θ₁ θ₂ w :=
    fun w => by rw [mfderiv_eq_fderiv, hA_fd.fderiv]; rfl
  have hL : ∀ w : Coord5,
      mfderiv 𝓘(ℝ, Coord5) IC₅ (S.endChart ∘ axialRot5 θ₁ θ₂) x w =
        mfderiv 𝓘(ℝ, Coord5) IC₅ S.endChart (axialRot5 θ₁ θ₂ x) (axialRot5 θ₁ θ₂ w) := fun w => by
    rw [mfderiv_comp_apply x hmd_e1 hA_fd.differentiableAt.mdifferentiableAt w, hAw w]
  have hR : ∀ w : Coord5,
      mfderiv 𝓘(ℝ, Coord5) IC₅ (S.axialFlow θ₁ θ₂ ∘ S.endChart) x w =
        mfderiv IC₅ IC₅ (S.axialFlow θ₁ θ₂) (S.endChart x)
          (mfderiv 𝓘(ℝ, Coord5) IC₅ S.endChart x w) := fun w =>
    mfderiv_comp_apply x ((axialFlow_contMDiff S θ₁ θ₂).mdifferentiable (by simp) _) hmd_e0 w
  unfold gEnd
  rw [← hL u, ← hL v]
  change S.g.form ((S.endChart ∘ axialRot5 θ₁ θ₂) x) _ _ = _
  rw [metric_eq_of_eventuallyEq S hev u v, hR u, hR v]
  exact S.axial_isom θ₁ θ₂ (S.endChart x) _ _

/-- Coordinate Killing vector fields `(∂_t, x₁ ∂₂ - x₂ ∂₁, x₃ ∂₄ - x₄ ∂₃)` on `Coord5`. -/
def Kcoord : Fin 3 → Coord5 → Coord5
  | 0, _ => Pi.single 0 1
  | 1, x => ![0, -x 2, x 1, 0, 0]
  | 2, x => ![0, 0, 0, -x 4, x 3]

/-- Coordinate radial vector fields `(x₁ ∂₁ + x₂ ∂₂, x₃ ∂₃ + x₄ ∂₄)` on `Coord5`. -/
def Rcoord : Fin 2 → Coord5 → Coord5
  | 0, x => ![0, x 1, x 2, 0, 0]
  | 1, x => ![0, 0, 0, x 3, x 4]

theorem Kcoord_timeShift5 (r : Fin 3) (s : ℝ) (x : Coord5) :
    Kcoord r (timeShift5 s x) = Kcoord r x := by
  fin_cases r <;> ext i <;> fin_cases i <;> simp [Kcoord, timeShift5]

theorem Rcoord_timeShift5 (a : Fin 2) (s : ℝ) (x : Coord5) :
    Rcoord a (timeShift5 s x) = Rcoord a x := by
  fin_cases a <;> ext i <;> fin_cases i <;> simp [Rcoord, timeShift5]

theorem Kcoord_axialRot5 (r : Fin 3) (θ₁ θ₂ : ℝ) (x : Coord5) :
    Kcoord r (axialRot5 θ₁ θ₂ x) = axialRot5 θ₁ θ₂ (Kcoord r x) := by
  fin_cases r <;> ext i <;> fin_cases i <;> simp [Kcoord, axialRot5] <;> ring

theorem Rcoord_axialRot5 (a : Fin 2) (θ₁ θ₂ : ℝ) (x : Coord5) :
    Rcoord a (axialRot5 θ₁ θ₂ x) = axialRot5 θ₁ θ₂ (Rcoord a x) := by
  fin_cases a <;> ext i <;> fin_cases i <;> simp [Rcoord, axialRot5]

/-- Pushforward of `Kcoord r x` by `S.endChart` equals the Killing field `killingFieldM S r (S.endChart x)`. -/
theorem mfderiv_endChart_Kcoord (S : SmoothVacuumBlackHoleExterior) {x : Coord5}
    (hx : x ∈ endDomain S.R_end) (r : Fin 3) :
    mfderiv 𝓘(ℝ, Coord5) IC₅ S.endChart x (Kcoord r x) = killingFieldM S r (S.endChart x) := by
  have hmd_e : MDifferentiableAt 𝓘(ℝ, Coord5) IC₅ S.endChart x :=
    (S.endChart_smooth.contMDiffAt ((isOpen_endDomain S.R_end).mem_nhds hx)).mdifferentiableAt (by simp)
  have haux : ∀ (γ : ℝ → Coord5) (hγ0 : γ 0 = x) (hγd : HasDerivAt γ (Kcoord r x) 0)
      (hcurve : S.endChart ∘ γ = fun t => match r with
        | 0 => S.stationFlow t (S.endChart x)
        | 1 => S.axialFlow t 0 (S.endChart x)
        | 2 => S.axialFlow 0 t (S.endChart x)),
      mfderiv 𝓘(ℝ, Coord5) IC₅ S.endChart x (Kcoord r x) = killingFieldM S r (S.endChart x) := by
    intro γ hγ0 hγd hcurve
    have hcomp := mfderiv_comp_apply (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, Coord5)) (I'' := IC₅)
      (g := S.endChart) (f := γ) (0 : ℝ) (by rw [hγ0]; exact hmd_e)
      hγd.differentiableAt.mdifferentiableAt (1 : ℝ)
    have hγ1 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) γ 0 (1 : ℝ) = Kcoord r x := by
      rw [mfderiv_eq_fderiv, hγd.hasFDerivAt.fderiv]
      change (1 : ℝ) • Kcoord r x = Kcoord r x
      exact one_smul _ _
    rw [hγ1] at hcomp
    have hpt : ∀ {y : Coord5} (hy : y = x),
        mfderiv 𝓘(ℝ, Coord5) IC₅ S.endChart y (Kcoord r x) =
          mfderiv 𝓘(ℝ, ℝ) IC₅ (S.endChart ∘ γ) (0 : ℝ) (1 : ℝ) →
        mfderiv 𝓘(ℝ, Coord5) IC₅ S.endChart x (Kcoord r x) =
          mfderiv 𝓘(ℝ, ℝ) IC₅ (S.endChart ∘ γ) (0 : ℝ) (1 : ℝ) := by
      rintro _ rfl h; exact h
    rw [hpt hγ0 hcomp.symm, hcurve]
    fin_cases r
    · exact (S.T_gen (S.endChart x)).symm
    · exact (S.Φ₁_gen (S.endChart x)).symm
    · exact (S.Φ₂_gen (S.endChart x)).symm
  fin_cases r
  · refine haux (fun t => timeShift5 t x) (by ext i; fin_cases i <;> simp [timeShift5])
      ?_ (funext fun t => S.endChart_station t x hx)
    rw [hasDerivAt_pi]; intro i; fin_cases i <;> simp [timeShift5, Kcoord]
    · simpa using (hasDerivAt_const (0 : ℝ) (x 0)).fun_add (hasDerivAt_id' (0 : ℝ))
    · exact hasDerivAt_const (0 : ℝ) (x 1)
    · exact hasDerivAt_const (0 : ℝ) (x 2)
    · exact hasDerivAt_const (0 : ℝ) (x 3)
    · exact hasDerivAt_const (0 : ℝ) (x 4)
  · refine haux (fun t => axialRot5 t 0 x) (by ext i; fin_cases i <;> simp [axialRot5])
      ?_ (funext fun t => S.endChart_axial t 0 x hx)
    rw [hasDerivAt_pi]; intro i; fin_cases i
    · exact hasDerivAt_const (0 : ℝ) (x 0)
    · have h1 := ((Real.hasDerivAt_cos 0).mul_const (x 1)).fun_sub ((Real.hasDerivAt_sin 0).mul_const (x 2))
      simpa [axialRot5, Kcoord] using h1
    · have h1 := ((Real.hasDerivAt_sin 0).mul_const (x 1)).fun_add ((Real.hasDerivAt_cos 0).mul_const (x 2))
      simpa [axialRot5, Kcoord] using h1
    · simpa [axialRot5, Kcoord] using hasDerivAt_const (0 : ℝ) (x 3)
    · simpa [axialRot5, Kcoord] using hasDerivAt_const (0 : ℝ) (x 4)
  · refine haux (fun t => axialRot5 0 t x) (by ext i; fin_cases i <;> simp [axialRot5])
      ?_ (funext fun t => S.endChart_axial 0 t x hx)
    rw [hasDerivAt_pi]; intro i; fin_cases i
    · exact hasDerivAt_const (0 : ℝ) (x 0)
    · simpa [axialRot5, Kcoord] using hasDerivAt_const (0 : ℝ) (x 1)
    · simpa [axialRot5, Kcoord] using hasDerivAt_const (0 : ℝ) (x 2)
    · have h1 := ((Real.hasDerivAt_cos 0).mul_const (x 3)).fun_sub ((Real.hasDerivAt_sin 0).mul_const (x 4))
      simpa [axialRot5, Kcoord] using h1
    · have h1 := ((Real.hasDerivAt_sin 0).mul_const (x 3)).fun_add ((Real.hasDerivAt_cos 0).mul_const (x 4))
      simpa [axialRot5, Kcoord] using h1

/-- Killing Gram matrix `G_end r s x = gEnd x (Kcoord r x) (Kcoord s x)`. -/
def G_end (S : SmoothVacuumBlackHoleExterior) (r s : Fin 3) (x : Coord5) : ℝ :=
  gEnd S x (Kcoord r x) (Kcoord s x)

/-- Mixed Killing-radial pairing `M_end r a x = gEnd x (Kcoord r x) (Rcoord a x)`. -/
def M_end (S : SmoothVacuumBlackHoleExterior) (r : Fin 3) (a : Fin 2) (x : Coord5) : ℝ :=
  gEnd S x (Kcoord r x) (Rcoord a x)

theorem G_end_eq_killingGram (S : SmoothVacuumBlackHoleExterior) {x : Coord5}
    (hx : x ∈ endDomain S.R_end) (r s : Fin 3) :
    G_end S r s x = S.killingGram (S.endChart x) r s := by
  unfold G_end gEnd
  rw [mfderiv_endChart_Kcoord S hx r, mfderiv_endChart_Kcoord S hx s]
  fin_cases r <;> fin_cases s <;> rfl

theorem G_end_timeShift5 (S : SmoothVacuumBlackHoleExterior) (r s : Fin 3) (t : ℝ)
    {x : Coord5} (hx : x ∈ endDomain S.R_end) :
    G_end S r s (timeShift5 t x) = G_end S r s x := by
  unfold G_end; rw [Kcoord_timeShift5, Kcoord_timeShift5, gEnd_timeShift5 S t hx]

theorem G_end_axialRot5 (S : SmoothVacuumBlackHoleExterior) (r s : Fin 3) (θ₁ θ₂ : ℝ)
    {x : Coord5} (hx : x ∈ endDomain S.R_end) :
    G_end S r s (axialRot5 θ₁ θ₂ x) = G_end S r s x := by
  unfold G_end; rw [Kcoord_axialRot5, Kcoord_axialRot5, gEnd_axialRot5 S θ₁ θ₂ hx]

theorem M_end_timeShift5 (S : SmoothVacuumBlackHoleExterior) (r : Fin 3) (a : Fin 2) (t : ℝ)
    {x : Coord5} (hx : x ∈ endDomain S.R_end) :
    M_end S r a (timeShift5 t x) = M_end S r a x := by
  unfold M_end; rw [Kcoord_timeShift5, Rcoord_timeShift5, gEnd_timeShift5 S t hx]

theorem M_end_axialRot5 (S : SmoothVacuumBlackHoleExterior) (r : Fin 3) (a : Fin 2) (θ₁ θ₂ : ℝ)
    {x : Coord5} (hx : x ∈ endDomain S.R_end) :
    M_end S r a (axialRot5 θ₁ θ₂ x) = M_end S r a x := by
  unfold M_end; rw [Kcoord_axialRot5, Rcoord_axialRot5, gEnd_axialRot5 S θ₁ θ₂ hx]

/-- Explicit formulas for `G_end` in terms of `hEndMat` and spatial coordinates. -/
theorem G_end_expand (S : SmoothVacuumBlackHoleExterior) (x : Coord5) :
    G_end S 0 0 x = -1 + hEndMat S x 0 0 ∧
    G_end S 0 1 x = -x 2 * hEndMat S x 0 1 + x 1 * hEndMat S x 0 2 ∧
    G_end S 0 2 x = -x 4 * hEndMat S x 0 3 + x 3 * hEndMat S x 0 4 ∧
    G_end S 1 0 x = -x 2 * hEndMat S x 0 1 + x 1 * hEndMat S x 0 2 ∧
    G_end S 1 1 x = (x 1 ^ 2 + x 2 ^ 2) +
      (x 2 ^ 2 * hEndMat S x 1 1 - 2 * x 1 * x 2 * hEndMat S x 1 2 + x 1 ^ 2 * hEndMat S x 2 2) ∧
    G_end S 1 2 x = x 2 * x 4 * hEndMat S x 1 3 - x 2 * x 3 * hEndMat S x 1 4 -
      x 1 * x 4 * hEndMat S x 2 3 + x 1 * x 3 * hEndMat S x 2 4 ∧
    G_end S 2 0 x = -x 4 * hEndMat S x 0 3 + x 3 * hEndMat S x 0 4 ∧
    G_end S 2 1 x = x 2 * x 4 * hEndMat S x 1 3 - x 2 * x 3 * hEndMat S x 1 4 -
      x 1 * x 4 * hEndMat S x 2 3 + x 1 * x 3 * hEndMat S x 2 4 ∧
    G_end S 2 2 x = (x 3 ^ 2 + x 4 ^ 2) +
      (x 4 ^ 2 * hEndMat S x 3 3 - 2 * x 3 * x 4 * hEndMat S x 3 4 + x 3 ^ 2 * hEndMat S x 4 4) := by
  have hg : ∀ i j : Fin 5, gEndMat S x i j = minkowski5 i j + hEndMat S x i j := fun i j => by
    simp [hEndMat]
  have hsym := hEndMat_symm S x
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · unfold G_end
    rw [gEnd_bilin]
    simp only [Fin.sum_univ_five, Kcoord, hg, minkowski5, Matrix.diagonal_apply, Pi.single_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hsym 1 0, hsym 2 0, hsym 3 0,
      hsym 4 0, hsym 2 1, hsym 3 1, hsym 4 1, hsym 3 2, hsym 4 2, hsym 4 3]
    try norm_num
    try ring

/-- Explicit formulas for `M_end` in terms of `hEndMat` and spatial coordinates (Minkowski part vanishes!). -/
theorem M_end_expand (S : SmoothVacuumBlackHoleExterior) (x : Coord5) :
    M_end S 0 0 x = x 1 * hEndMat S x 0 1 + x 2 * hEndMat S x 0 2 ∧
    M_end S 0 1 x = x 3 * hEndMat S x 0 3 + x 4 * hEndMat S x 0 4 ∧
    M_end S 1 0 x = -x 1 * x 2 * hEndMat S x 1 1 + (x 1 ^ 2 - x 2 ^ 2) * hEndMat S x 1 2 +
      x 1 * x 2 * hEndMat S x 2 2 ∧
    M_end S 1 1 x = -x 2 * x 3 * hEndMat S x 1 3 - x 2 * x 4 * hEndMat S x 1 4 +
      x 1 * x 3 * hEndMat S x 2 3 + x 1 * x 4 * hEndMat S x 2 4 ∧
    M_end S 2 0 x = -x 1 * x 4 * hEndMat S x 1 3 - x 2 * x 4 * hEndMat S x 2 3 +
      x 1 * x 3 * hEndMat S x 1 4 + x 2 * x 3 * hEndMat S x 2 4 ∧
    M_end S 2 1 x = -x 3 * x 4 * hEndMat S x 3 3 + (x 3 ^ 2 - x 4 ^ 2) * hEndMat S x 3 4 +
      x 3 * x 4 * hEndMat S x 4 4 := by
  have hg : ∀ i j : Fin 5, gEndMat S x i j = minkowski5 i j + hEndMat S x i j := fun i j => by
    simp [hEndMat]
  have hsym := hEndMat_symm S x
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · unfold M_end
    rw [gEnd_bilin]
    simp only [Fin.sum_univ_five, Kcoord, Rcoord, hg, minkowski5, Matrix.diagonal_apply, Pi.single_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hsym 1 0, hsym 2 0, hsym 3 0,
      hsym 4 0, hsym 2 1, hsym 3 1, hsym 4 1, hsym 3 2, hsym 4 2, hsym 4 3]
    norm_num; ring

theorem G_end_smooth (S : SmoothVacuumBlackHoleExterior) (r s : Fin 3) :
    ContDiffOn ℝ ∞ (G_end S r s) (endDomain (R0End S)) := by
  have hsub := endDomain_subset_endDomain (R0End_ge_Rend S)
  have hh : ∀ i j, ContDiffOn ℝ ∞ (fun x => hEndMat S x i j) (endDomain (R0End S)) :=
    fun i j => (hEndMat_smooth S i j).mono hsub
  have hx : ∀ i : Fin 5, ContDiffOn ℝ ∞ (fun x : Coord5 => x i) (endDomain (R0End S)) :=
    fun i => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 => ℝ) i).contDiff.contDiffOn
  have he := G_end_expand S
  fin_cases r <;> fin_cases s
  · exact (contDiffOn_const.add (hh 0 0)).congr fun x _ => (he x).1
  · exact (((hx 2).neg.mul (hh 0 1)).add ((hx 1).mul (hh 0 2))).congr fun x _ => (he x).2.1
  · exact (((hx 4).neg.mul (hh 0 3)).add ((hx 3).mul (hh 0 4))).congr fun x _ => (he x).2.2.1
  · exact (((hx 2).neg.mul (hh 0 1)).add ((hx 1).mul (hh 0 2))).congr fun x _ => (he x).2.2.2.1
  · exact (((hx 1).pow 2 |>.add ((hx 2).pow 2)).add
      (((((hx 2).pow 2).mul (hh 1 1)).sub ((contDiffOn_const.mul (hx 1) |>.mul (hx 2)).mul (hh 1 2))).add
        (((hx 1).pow 2).mul (hh 2 2)))).congr fun x _ => (he x).2.2.2.2.1
  · exact ((((((hx 2).mul (hx 4)).mul (hh 1 3)).sub (((hx 2).mul (hx 3)).mul (hh 1 4))).sub
      (((hx 1).mul (hx 4)).mul (hh 2 3))).add (((hx 1).mul (hx 3)).mul (hh 2 4))).congr fun x _ =>
        (he x).2.2.2.2.2.1
  · exact (((hx 4).neg.mul (hh 0 3)).add ((hx 3).mul (hh 0 4))).congr fun x _ => (he x).2.2.2.2.2.2.1
  · exact ((((((hx 2).mul (hx 4)).mul (hh 1 3)).sub (((hx 2).mul (hx 3)).mul (hh 1 4))).sub
      (((hx 1).mul (hx 4)).mul (hh 2 3))).add (((hx 1).mul (hx 3)).mul (hh 2 4))).congr fun x _ =>
        (he x).2.2.2.2.2.2.2.1
  · exact (((hx 3).pow 2 |>.add ((hx 4).pow 2)).add
      (((((hx 4).pow 2).mul (hh 3 3)).sub ((contDiffOn_const.mul (hx 3) |>.mul (hx 4)).mul (hh 3 4))).add
        (((hx 3).pow 2).mul (hh 4 4)))).congr fun x _ => (he x).2.2.2.2.2.2.2.2

theorem M_end_smooth (S : SmoothVacuumBlackHoleExterior) (r : Fin 3) (a : Fin 2) :
    ContDiffOn ℝ ∞ (M_end S r a) (endDomain (R0End S)) := by
  have hsub := endDomain_subset_endDomain (R0End_ge_Rend S)
  have hh : ∀ i j, ContDiffOn ℝ ∞ (fun x => hEndMat S x i j) (endDomain (R0End S)) :=
    fun i j => (hEndMat_smooth S i j).mono hsub
  have hx : ∀ i : Fin 5, ContDiffOn ℝ ∞ (fun x : Coord5 => x i) (endDomain (R0End S)) :=
    fun i => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 => ℝ) i).contDiff.contDiffOn
  have he := M_end_expand S
  fin_cases r <;> fin_cases a
  · exact (((hx 1).mul (hh 0 1)).add ((hx 2).mul (hh 0 2))).congr fun x _ => (he x).1
  · exact (((hx 3).mul (hh 0 3)).add ((hx 4).mul (hh 0 4))).congr fun x _ => (he x).2.1
  · exact (((((hx 1).neg.mul (hx 2)).mul (hh 1 1)).add
      ((((hx 1).pow 2).sub ((hx 2).pow 2)).mul (hh 1 2))).add
        (((hx 1).mul (hx 2)).mul (hh 2 2))).congr fun x _ => (he x).2.2.1
  · exact ((((((hx 2).neg.mul (hx 3)).mul (hh 1 3)).sub (((hx 2).mul (hx 4)).mul (hh 1 4))).add
      (((hx 1).mul (hx 3)).mul (hh 2 3))).add (((hx 1).mul (hx 4)).mul (hh 2 4))).congr fun x _ =>
        (he x).2.2.2.1
  · exact ((((((hx 1).neg.mul (hx 4)).mul (hh 1 3)).sub (((hx 2).mul (hx 4)).mul (hh 2 3))).add
      (((hx 1).mul (hx 3)).mul (hh 1 4))).add (((hx 2).mul (hx 3)).mul (hh 2 4))).congr fun x _ =>
        (he x).2.2.2.2.1
  · exact (((((hx 3).neg.mul (hx 4)).mul (hh 3 3)).add
      ((((hx 3).pow 2).sub ((hx 4).pow 2)).mul (hh 3 4))).add
        (((hx 3).mul (hx 4)).mul (hh 4 4))).congr fun x _ => (he x).2.2.2.2.2

/-- Row-normalized `3 × 3` Killing Gram matrix `Gtilde1(x) = diag(1, p⁻², q₀⁻²) * G_end(x)`. -/
def Gtilde1 (S : SmoothVacuumBlackHoleExterior) (x : Coord5) : Matrix (Fin 3) (Fin 3) ℝ :=
  ![![G_end S 0 0 x,         G_end S 0 1 x,         G_end S 0 2 x],
    ![divP2 (G_end S 1 0) x, divP2 (G_end S 1 1) x, divP2 (G_end S 1 2) x],
    ![divQ2 (G_end S 2 0) x, divQ2 (G_end S 2 1) x, divQ2 (G_end S 2 2) x]]

/-- Row-and-column-normalized `3 × 2` mixed matrix `Mtilde1(x) = diag(1, p⁻², q₀⁻²) * M_end(x) * diag(p⁻², q₀⁻²)`. -/
def Mtilde1 (S : SmoothVacuumBlackHoleExterior) (x : Coord5) : Matrix (Fin 3) (Fin 2) ℝ :=
  ![![divP2 (M_end S 0 0) x,          divQ2 (M_end S 0 1) x],
    ![divP2 (divP2 (M_end S 1 0)) x,  divP2 (divQ2 (M_end S 1 1)) x],
    ![divQ2 (divP2 (M_end S 2 0)) x,  divQ2 (divQ2 (M_end S 2 1)) x]]

/-- Explicit `3 × 3` cofactor matrix (adjugate), avoiding `Matrix.inv` unfolding. -/
def adj3 (M : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  ![![  M 1 1 * M 2 2 - M 1 2 * M 2 1, -(M 0 1 * M 2 2 - M 0 2 * M 2 1),   M 0 1 * M 1 2 - M 0 2 * M 1 1],
    ![-(M 1 0 * M 2 2 - M 1 2 * M 2 0),  M 0 0 * M 2 2 - M 0 2 * M 2 0, -(M 0 0 * M 1 2 - M 0 2 * M 1 0)],
    ![  M 1 0 * M 2 1 - M 1 1 * M 2 0, -(M 0 0 * M 2 1 - M 0 1 * M 2 0),   M 0 0 * M 1 1 - M 0 1 * M 1 0]]

theorem mul_adj3 (M : Matrix (Fin 3) (Fin 3) ℝ) :
    M * adj3 M = M.det • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  ext i j
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.det_fin_three, Fin.sum_univ_three, adj3] <;> ring

/-- Solution `A_end(x) = Gtilde1(x)⁻¹ * Mtilde1(x)` using explicit `adj3`. -/
def A_end (S : SmoothVacuumBlackHoleExterior) (x : Coord5) : Matrix (Fin 3) (Fin 2) ℝ :=
  (Gtilde1 S x).det⁻¹ • (adj3 (Gtilde1 S x) * Mtilde1 S x)

theorem Gtilde1_mul_A_end (S : SmoothVacuumBlackHoleExterior) {x : Coord5}
    (hdet : (Gtilde1 S x).det ≠ 0) :
    Gtilde1 S x * A_end S x = Mtilde1 S x := by
  unfold A_end
  rw [Matrix.mul_smul, ← Matrix.mul_assoc, mul_adj3, Matrix.smul_mul, Matrix.one_mul,
      smul_smul, inv_mul_cancel₀ hdet, one_smul]

/-- Key algebraic identity: for every `x ∈ endDomain (2 * R0End S)` where `det (Gtilde1 S x) ≠ 0`,
`∑ s, G_end S r s x * (p² * A_end S x s 0) = M_end S r 0 x` and
`∑ s, G_end S r s x * (q₀² * A_end S x s 1) = M_end S r 1 x`! -/
theorem G_end_mul_A_end (S : SmoothVacuumBlackHoleExterior) {x : Coord5}
    (hx : x ∈ endDomain (2 * R0End S)) (hdet : (Gtilde1 S x).det ≠ 0) (r : Fin 3) :
    (∑ s : Fin 3, G_end S r s x * ((x 1 ^ 2 + x 2 ^ 2) * A_end S x s 0) = M_end S r 0 x) ∧
    (∑ s : Fin 3, G_end S r s x * ((x 3 ^ 2 + x 4 ^ 2) * A_end S x s 1) = M_end S r 1 x) := by
  have hx0 : x ∈ endDomain (R0End S) :=
    endDomain_subset_endDomain (by linarith [R0End_pos S]) hx
  have hsub0 : endDomain (R0End S) ⊆ endDomain S.R_end := endDomain_subset_endDomain (R0End_ge_Rend S)
  have hmat := Gtilde1_mul_A_end S hdet
  have hentry : ∀ (r' : Fin 3) (a : Fin 2),
      ∑ s : Fin 3, Gtilde1 S x r' s * A_end S x s a = Mtilde1 S x r' a := fun r' a => by
    have h := congrFun (congrFun hmat r') a
    simpa [Matrix.mul_apply] using h
  have hG1z : ∀ j : Fin 3, ∀ y ∈ endDomain (R0End S), y 1 = 0 → y 2 = 0 → G_end S 1 j y = 0 := by
    intro j y _ hy1 hy2; have he := G_end_expand S y
    fin_cases j
    · change G_end S 1 0 y = 0; rw [he.2.2.2.1, hy1, hy2]; ring
    · change G_end S 1 1 y = 0; rw [he.2.2.2.2.1, hy1, hy2]; ring
    · change G_end S 1 2 y = 0; rw [he.2.2.2.2.2.1, hy1, hy2]; ring
  have hG2z : ∀ j : Fin 3, ∀ y ∈ endDomain (R0End S), y 3 = 0 → y 4 = 0 → G_end S 2 j y = 0 := by
    intro j y _ hy3 hy4; have he := G_end_expand S y
    fin_cases j
    · change G_end S 2 0 y = 0; rw [he.2.2.2.2.2.2.1, hy3, hy4]; ring
    · change G_end S 2 1 y = 0; rw [he.2.2.2.2.2.2.2.1, hy3, hy4]; ring
    · change G_end S 2 2 y = 0; rw [he.2.2.2.2.2.2.2.2, hy3, hy4]; ring
  have hM00z : ∀ y ∈ endDomain (R0End S), y 1 = 0 → y 2 = 0 → M_end S 0 0 y = 0 := fun y _ h1 h2 => by
    rw [(M_end_expand S y).1, h1, h2]; ring
  have hM01z : ∀ y ∈ endDomain (R0End S), y 3 = 0 → y 4 = 0 → M_end S 0 1 y = 0 := fun y _ h3 h4 => by
    rw [(M_end_expand S y).2.1, h3, h4]; ring
  have hM10z : ∀ y ∈ endDomain (R0End S), y 1 = 0 → y 2 = 0 → M_end S 1 0 y = 0 := fun y _ h1 h2 => by
    rw [(M_end_expand S y).2.2.1, h1, h2]; ring
  have hM11z_q : ∀ y ∈ endDomain (R0End S), y 3 = 0 → y 4 = 0 → M_end S 1 1 y = 0 := fun y _ h3 h4 => by
    rw [(M_end_expand S y).2.2.2.1, h3, h4]; ring
  have hM11z_p : ∀ y ∈ endDomain (R0End S), y 1 = 0 → y 2 = 0 → M_end S 1 1 y = 0 := fun y _ h1 h2 => by
    rw [(M_end_expand S y).2.2.2.1, h1, h2]; ring
  have hM20z_p : ∀ y ∈ endDomain (R0End S), y 1 = 0 → y 2 = 0 → M_end S 2 0 y = 0 := fun y _ h1 h2 => by
    rw [(M_end_expand S y).2.2.2.2.1, h1, h2]; ring
  have hM20z_q : ∀ y ∈ endDomain (R0End S), y 3 = 0 → y 4 = 0 → M_end S 2 0 y = 0 := fun y _ h3 h4 => by
    rw [(M_end_expand S y).2.2.2.2.1, h3, h4]; ring
  have hM21z : ∀ y ∈ endDomain (R0End S), y 3 = 0 → y 4 = 0 → M_end S 2 1 y = 0 := fun y _ h3 h4 => by
    rw [(M_end_expand S y).2.2.2.2.2, h3, h4]; ring
  have hM10_divz : ∀ y ∈ endDomain (R0End S), y 1 = 0 → y 2 = 0 → divP2 (M_end S 1 0) y = 0 := fun y hy h1 h2 => by
    have heq : M_end S 1 0 = fun z => -z 1 * z 2 * hEndMat S z 1 1 +
        (z 1 ^ 2 - z 2 ^ 2) * hEndMat S z 1 2 + z 1 * z 2 * hEndMat S z 2 2 :=
      funext fun z => (M_end_expand S z).2.2.1
    rw [heq]
    exact divP2_harmonic_quad_zero ((hEndMat_smooth S 1 1).mono hsub0)
      ((hEndMat_smooth S 1 2).mono hsub0) ((hEndMat_smooth S 2 2).mono hsub0) hy h1 h2
  have hM21_divz : ∀ y ∈ endDomain (R0End S), y 3 = 0 → y 4 = 0 → divQ2 (M_end S 2 1) y = 0 := fun y hy h3 h4 => by
    have hsw : swapPlanes y ∈ endDomain (R0End S) := by
      show R0End S < spatialRadius (swapPlanes y); rw [spatialRadius_swapPlanes]; exact hy
    have heq : (M_end S 2 1) ∘ swapPlanes = fun z =>
        -z 1 * z 2 * (fun w => hEndMat S (swapPlanes w) 3 3) z +
        (z 1 ^ 2 - z 2 ^ 2) * (fun w => hEndMat S (swapPlanes w) 3 4) z +
        z 1 * z 2 * (fun w => hEndMat S (swapPlanes w) 4 4) z := by
      funext z
      change M_end S 2 1 (swapPlanes z) = _
      rw [(M_end_expand S (swapPlanes z)).2.2.2.2.2]
      have hsw3 : (swapPlanes z) 3 = z 1 := by simp [swapPlanes]
      have hsw4 : (swapPlanes z) 4 = z 2 := by simp [swapPlanes]
      rw [hsw3, hsw4]
    unfold divQ2
    rw [heq]
    have hsm_sw : ∀ i j : Fin 5, ContDiffOn ℝ ∞ (fun w => hEndMat S (swapPlanes w) i j) (endDomain (R0End S)) :=
      fun i j => ((hEndMat_smooth S i j).mono hsub0).comp swapPlanes.contDiff.contDiffOn
        (fun w hw => by show R0End S < spatialRadius (swapPlanes w); rw [spatialRadius_swapPlanes]; exact hw)
    exact divP2_harmonic_quad_zero (hsm_sw 3 3) (hsm_sw 3 4) (hsm_sw 4 4) hsw h3 h4
  have hGmul1 : ∀ s : Fin 3, (x 1 ^ 2 + x 2 ^ 2) * Gtilde1 S x 1 s = G_end S 1 s x := fun s => by
    fin_cases s <;> exact divP2_mul_pSq (hG1z _) hx0
  have hGmul2 : ∀ s : Fin 3, (x 3 ^ 2 + x 4 ^ 2) * Gtilde1 S x 2 s = G_end S 2 s x := fun s => by
    fin_cases s <;> exact divQ2_mul_q0Sq (hG2z _) hx0
  fin_cases r
  · constructor
    · calc ∑ s : Fin 3, G_end S 0 s x * ((x 1 ^ 2 + x 2 ^ 2) * A_end S x s 0)
          = (x 1 ^ 2 + x 2 ^ 2) * ∑ s : Fin 3, Gtilde1 S x 0 s * A_end S x s 0 := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ => by fin_cases s <;> simp [Gtilde1] <;> ring
        _ = (x 1 ^ 2 + x 2 ^ 2) * divP2 (M_end S 0 0) x := by rw [hentry 0 0]; rfl
        _ = M_end S 0 0 x := divP2_mul_pSq hM00z hx0
    · calc ∑ s : Fin 3, G_end S 0 s x * ((x 3 ^ 2 + x 4 ^ 2) * A_end S x s 1)
          = (x 3 ^ 2 + x 4 ^ 2) * ∑ s : Fin 3, Gtilde1 S x 0 s * A_end S x s 1 := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ => by fin_cases s <;> simp [Gtilde1] <;> ring
        _ = (x 3 ^ 2 + x 4 ^ 2) * divQ2 (M_end S 0 1) x := by rw [hentry 0 1]; rfl
        _ = M_end S 0 1 x := divQ2_mul_q0Sq hM01z hx0
  · constructor
    · calc ∑ s : Fin 3, G_end S 1 s x * ((x 1 ^ 2 + x 2 ^ 2) * A_end S x s 0)
          = (x 1 ^ 2 + x 2 ^ 2) * ((x 1 ^ 2 + x 2 ^ 2) * ∑ s : Fin 3, Gtilde1 S x 1 s * A_end S x s 0) := by
              rw [Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun s _ => by rw [← hGmul1 s]; ring
        _ = (x 1 ^ 2 + x 2 ^ 2) * ((x 1 ^ 2 + x 2 ^ 2) * divP2 (divP2 (M_end S 1 0)) x) := by
              rw [hentry 1 0]; rfl
        _ = (x 1 ^ 2 + x 2 ^ 2) * divP2 (M_end S 1 0) x := by rw [divP2_mul_pSq hM10_divz hx0]
        _ = M_end S 1 0 x := divP2_mul_pSq hM10z hx0
    · calc ∑ s : Fin 3, G_end S 1 s x * ((x 3 ^ 2 + x 4 ^ 2) * A_end S x s 1)
          = (x 3 ^ 2 + x 4 ^ 2) * ((x 1 ^ 2 + x 2 ^ 2) * ∑ s : Fin 3, Gtilde1 S x 1 s * A_end S x s 1) := by
              rw [Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun s _ => by rw [← hGmul1 s]; ring
        _ = (x 3 ^ 2 + x 4 ^ 2) * ((x 1 ^ 2 + x 2 ^ 2) * divP2 (divQ2 (M_end S 1 1)) x) := by
              rw [hentry 1 1]; rfl
        _ = (x 3 ^ 2 + x 4 ^ 2) * divQ2 (M_end S 1 1) x := by
              rw [divP2_mul_pSq (fun y hy h1 h2 => divQ2_zero_of_zero_p (R0End_pos S).le hM11z_p hy h1 h2) hx0]
        _ = M_end S 1 1 x := divQ2_mul_q0Sq hM11z_q hx0
  · constructor
    · calc ∑ s : Fin 3, G_end S 2 s x * ((x 1 ^ 2 + x 2 ^ 2) * A_end S x s 0)
          = (x 1 ^ 2 + x 2 ^ 2) * ((x 3 ^ 2 + x 4 ^ 2) * ∑ s : Fin 3, Gtilde1 S x 2 s * A_end S x s 0) := by
              rw [Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun s _ => by rw [← hGmul2 s]; ring
        _ = (x 1 ^ 2 + x 2 ^ 2) * ((x 3 ^ 2 + x 4 ^ 2) * divQ2 (divP2 (M_end S 2 0)) x) := by
              rw [hentry 2 0]; rfl
        _ = (x 1 ^ 2 + x 2 ^ 2) * divP2 (M_end S 2 0) x := by
              rw [divQ2_mul_q0Sq (fun y hy h3 h4 => divP2_zero_of_zero_q0 (R0End_pos S).le hM20z_q hy h3 h4) hx0]
        _ = M_end S 2 0 x := divP2_mul_pSq hM20z_p hx0
    · calc ∑ s : Fin 3, G_end S 2 s x * ((x 3 ^ 2 + x 4 ^ 2) * A_end S x s 1)
          = (x 3 ^ 2 + x 4 ^ 2) * ((x 3 ^ 2 + x 4 ^ 2) * ∑ s : Fin 3, Gtilde1 S x 2 s * A_end S x s 1) := by
              rw [Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun s _ => by rw [← hGmul2 s]; ring
        _ = (x 3 ^ 2 + x 4 ^ 2) * ((x 3 ^ 2 + x 4 ^ 2) * divQ2 (divQ2 (M_end S 2 1)) x) := by
              rw [hentry 2 1]; rfl
        _ = (x 3 ^ 2 + x 4 ^ 2) * divQ2 (M_end S 2 1) x := by rw [divQ2_mul_q0Sq hM21_divz hx0]
        _ = M_end S 2 1 x := divQ2_mul_q0Sq hM21z hx0

/-! ## Section 2: Smoothness, Decay, Invariance, and Closedness of the Shift 1-Forms `ω_r` -/

/-- The smooth shift 1-form components `ω_r(x)(e_i)` (`r : Fin 3`, `i : Fin 5`) on `Coord5`. -/
def omegaComp (S : SmoothVacuumBlackHoleExterior) (r : Fin 3) (i : Fin 5) (x : Coord5) : ℝ :=
  match i with
  | 0 => 0
  | 1 => x 1 * A_end S x r 0
  | 2 => x 2 * A_end S x r 0
  | 3 => x 3 * A_end S x r 1
  | 4 => x 4 * A_end S x r 1

/-- The shift 1-form as a continuous linear functional `Coord5 →L[ℝ] ℝ`. -/
def omegaCLM (S : SmoothVacuumBlackHoleExterior) (r : Fin 3) (x : Coord5) : Coord5 →L[ℝ] ℝ :=
  ∑ i : Fin 5, omegaComp S r i x • ContinuousLinearMap.proj (R := ℝ) i

theorem omegaCLM_apply (S : SmoothVacuumBlackHoleExterior) (r : Fin 3) (x v : Coord5) :
    omegaCLM S r x v = ∑ i : Fin 5, omegaComp S r i x * v i := by
  simp [omegaCLM]

theorem omegaComp_Kcoord_zero (S : SmoothVacuumBlackHoleExterior) (r s : Fin 3) (x : Coord5) :
    ∑ i : Fin 5, omegaComp S r i x * (Kcoord s x) i = 0 := by
  fin_cases s <;> simp [Fin.sum_univ_five, omegaComp, Kcoord, Pi.single_apply] <;> ring

private theorem laplacian12_sub_pSq {R0 : ℝ} {f : Coord5 → ℝ}
    (hf : ContDiffOn ℝ ∞ f (endDomain R0)) {x : Coord5} (hx : x ∈ endDomain R0) :
    laplacian12 (fun y => f y - (y 1 ^ 2 + y 2 ^ 2)) x = laplacian12 f x - 4 := by
  have hp_sm : ContDiffOn ℝ ∞ (fun y : Coord5 => y 1 ^ 2 + y 2 ^ 2) (endDomain R0) :=
    (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 => ℝ) (1 : Fin 5)).contDiff.contDiffOn).pow 2).add
      (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 => ℝ) (2 : Fin 5)).contDiff.contDiffOn).pow 2)
  have hfd_p : ∀ y : Coord5, HasFDerivAt (fun z : Coord5 => z 1 ^ 2 + z 2 ^ 2)
      ((2 * y 1) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 => ℝ) (1 : Fin 5) +
       (2 * y 2) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 => ℝ) (2 : Fin 5)) y := fun y => by
    have ha := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 => ℝ) (1 : Fin 5)).hasFDerivAt (x := y)).pow 2
    have hb := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 => ℝ) (2 : Fin 5)).hasFDerivAt (x := y)).pow 2
    simpa [mul_comm] using ha.fun_add hb
  have hlap_pSq : laplacian12 (fun y : Coord5 => y 1 ^ 2 + y 2 ^ 2) x = 4 := by
    have h1d : (fun y : Coord5 => fderiv ℝ (fun z : Coord5 => z 1 ^ 2 + z 2 ^ 2) y (Pi.single 1 1)) =
        fun y => 2 * y 1 := by ext y; rw [(hfd_p y).fderiv]; simp
    have h2d : (fun y : Coord5 => fderiv ℝ (fun z : Coord5 => z 1 ^ 2 + z 2 ^ 2) y (Pi.single 2 1)) =
        fun y => 2 * y 2 := by ext y; rw [(hfd_p y).fderiv]; simp
    unfold laplacian12; rw [h1d, h2d]
    have hd1 : HasFDerivAt (fun y : Coord5 => 2 * y 1)
        ((2 : ℝ) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 => ℝ) (1 : Fin 5)) x :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 => ℝ) (1 : Fin 5)).hasFDerivAt (x := x)).const_mul 2
    have hd2 : HasFDerivAt (fun y : Coord5 => 2 * y 2)
        ((2 : ℝ) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 => ℝ) (2 : Fin 5)) x :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 => ℝ) (2 : Fin 5)).hasFDerivAt (x := x)).const_mul 2
    rw [hd1.fderiv, hd2.fderiv]; simp; norm_num
  have hpart : ∀ j : Fin 5,
      (fun y => fderiv ℝ (fun z => f z - (z 1 ^ 2 + z 2 ^ 2)) y (Pi.single j 1)) =ᶠ[𝓝 x]
      (fun y => fderiv ℝ f y (Pi.single j 1) -
        fderiv ℝ (fun z : Coord5 => z 1 ^ 2 + z 2 ^ 2) y (Pi.single j 1)) := fun j => by
    filter_upwards [(isOpen_endDomain R0).mem_nhds hx] with y hy
    have hd1 := (hf.contDiffAt ((isOpen_endDomain R0).mem_nhds hy)).differentiableAt (by simp)
    have hd2 := (hp_sm.contDiffAt ((isOpen_endDomain R0).mem_nhds hy)).differentiableAt (by simp)
    rw [fderiv_fun_sub hd1 hd2]; simp
  have h2nd : ∀ j : Fin 5,
      fderiv ℝ (fun y => fderiv ℝ (fun z => f z - (z 1 ^ 2 + z 2 ^ 2)) y (Pi.single j 1)) x (Pi.single j 1) =
      fderiv ℝ (fun y => fderiv ℝ f y (Pi.single j 1)) x (Pi.single j 1) -
      fderiv ℝ (fun y => fderiv ℝ (fun z : Coord5 => z 1 ^ 2 + z 2 ^ 2) y (Pi.single j 1)) x (Pi.single j 1) := fun j => by
    rw [(hpart j).fderiv_eq]
    have hd1 : DifferentiableAt ℝ (fun y => fderiv ℝ f y (Pi.single j 1)) x :=
      (((hf.fderiv_of_isOpen (m := ∞) (isOpen_endDomain R0) (by simp)).clm_apply
        contDiffOn_const).contDiffAt ((isOpen_endDomain R0).mem_nhds hx)).differentiableAt (by simp)
    have hd2 : DifferentiableAt ℝ (fun y => fderiv ℝ (fun z : Coord5 => z 1 ^ 2 + z 2 ^ 2) y (Pi.single j 1)) x :=
      (((hp_sm.fderiv_of_isOpen (m := ∞) (isOpen_endDomain R0) (by simp)).clm_apply
        contDiffOn_const).contDiffAt ((isOpen_endDomain R0).mem_nhds hx)).differentiableAt (by simp)
    rw [fderiv_fun_sub hd1 hd2]; simp
  rw [← hlap_pSq]; unfold laplacian12; rw [h2nd 1, h2nd 2]; ring

/-- Helper 1 for `exists_R_inv_omega_data`: smoothness, decay, determinant bound, and symmetry
invariance of `Gtilde1 S`. -/
private theorem gtilde1_smooth_decay_det (S : SmoothVacuumBlackHoleExterior) :
    ∃ R_inv : ℝ, 4 * R0End S ≤ R_inv ∧
      (∀ x ∈ endDomain R_inv, (Gtilde1 S x).det ≤ -(1 / 2 : ℝ)) ∧
      ContDiffOn ℝ ∞ (fun x => (Gtilde1 S x).det⁻¹) (endDomain R_inv) ∧
      SmoothAsymptoticDecay 0 R_inv (fun x => (Gtilde1 S x).det⁻¹) ∧
      (∀ r s : Fin 3, ContDiffOn ℝ ∞ (fun x => Gtilde1 S x r s) (endDomain R_inv)) ∧
      (∀ r s : Fin 3, SmoothAsymptoticDecay 0 R_inv (fun x => Gtilde1 S x r s)) ∧
      SmoothAsymptoticDecay (S.α_decay + 1) R_inv (fun x => Gtilde1 S x 1 0) ∧
      SmoothAsymptoticDecay S.α_decay R_inv (fun x => Gtilde1 S x 1 2) ∧
      SmoothAsymptoticDecay (S.α_decay + 1) R_inv (fun x => Gtilde1 S x 2 0) ∧
      SmoothAsymptoticDecay S.α_decay R_inv (fun x => Gtilde1 S x 2 1) ∧
      (∀ t, ∀ x ∈ endDomain R_inv, Gtilde1 S (timeShift5 t x) = Gtilde1 S x) ∧
      (∀ θ₁ θ₂, ∀ x ∈ endDomain R_inv, Gtilde1 S (axialRot5 θ₁ θ₂ x) = Gtilde1 S x) := by
  let R0 := R0End S
  have hR0_ge1 : 1 ≤ R0 := R0End_ge_one S
  have hR0_pos : 0 < R0 := R0End_pos S
  have h2R0_ge1 : 1 ≤ 2 * R0 := by linarith
  have hsub0 : endDomain R0 ⊆ endDomain S.R_end := endDomain_subset_endDomain (R0End_ge_Rend S)
  have hα2 : 2 ≤ S.α_decay := S.α_decay_ge
  let α := S.α_decay
  have hh_sm : ∀ i j, ContDiffOn ℝ ∞ (fun x => hEndMat S x i j) (endDomain R0) :=
    fun i j => (hEndMat_smooth S i j).mono hsub0
  have hh_dec : ∀ i j, SmoothAsymptoticDecay α R0 (fun x => hEndMat S x i j) :=
    fun i j => hEndMat_decay S i j
  have hx_sm : ∀ i : Fin 5, ContDiffOn ℝ ∞ (fun x : Coord5 => x i) (endDomain R0) :=
    fun i => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 => ℝ) i).contDiff.contDiffOn
  have hx_dec : ∀ i : Fin 5, i ≠ 0 → SmoothAsymptoticDecay (-1) R0 (fun x : Coord5 => x i) :=
    fun i hi => smoothAsymptoticDecay_spatial_coord hR0_pos i hi
  have hxh : ∀ (a : Fin 5) (ha : a ≠ 0) (i j : Fin 5),
      ContDiffOn ℝ ∞ (fun x => x a * hEndMat S x i j) (endDomain R0) ∧
      SmoothAsymptoticDecay (α - 1) R0 (fun x => x a * hEndMat S x i j) := fun a ha i j =>
    ⟨(hx_sm a).mul (hh_sm i j), by
      have := smoothAsymptoticDecay_mul hR0_pos.le (hx_dec a ha) (hh_dec i j) (hx_sm a) (hh_sm i j)
      rwa [show (-1 : ℝ) + α = α - 1 by ring] at this⟩
  have hxxh : ∀ (a b : Fin 5) (ha : a ≠ 0) (hb : b ≠ 0) (i j : Fin 5),
      ContDiffOn ℝ ∞ (fun x => x a * x b * hEndMat S x i j) (endDomain R0) ∧
      SmoothAsymptoticDecay (α - 2) R0 (fun x => x a * x b * hEndMat S x i j) := fun a b ha hb i j => by
    have hab_sm : ContDiffOn ℝ ∞ (fun x : Coord5 => x a * x b) (endDomain R0) := (hx_sm a).mul (hx_sm b)
    have hab_dec : SmoothAsymptoticDecay (-2) R0 (fun x : Coord5 => x a * x b) := by
      have := smoothAsymptoticDecay_mul hR0_pos.le (hx_dec a ha) (hx_dec b hb) (hx_sm a) (hx_sm b)
      rwa [show (-1 : ℝ) + (-1 : ℝ) = -2 by ring] at this
    exact ⟨hab_sm.mul (hh_sm i j), by
      have := smoothAsymptoticDecay_mul hR0_pos.le hab_dec (hh_dec i j) hab_sm (hh_sm i j)
      rwa [show (-2 : ℝ) + α = α - 2 by ring] at this⟩
  have hG00_err : ContDiffOn ℝ ∞ (fun x => Gtilde1 S x 0 0 + 1) (endDomain (2 * R0)) ∧
      SmoothAsymptoticDecay α (2 * R0) (fun x => Gtilde1 S x 0 0 + 1) := by
    have heq : (fun x => Gtilde1 S x 0 0 + 1) = fun x => hEndMat S x 0 0 := by
      ext x; simp [Gtilde1, (G_end_expand S x).1]
    rw [heq]; exact ⟨(hh_sm 0 0).mono (endDomain_subset_endDomain (by linarith)),
      smoothAsymptoticDecay_restrict (by linarith) (hh_dec 0 0)⟩
  have hG01_raw : SmoothAsymptoticDecay (α - 1) R0 (G_end S 0 1) := by
    have heq : G_end S 0 1 = fun x => -(x 2 * hEndMat S x 0 1) + x 1 * hEndMat S x 0 2 := by
      ext x; rw [(G_end_expand S x).2.1]; ring
    rw [heq]
    exact smoothAsymptoticDecay_add
      (smoothAsymptoticDecay_neg (hxh 2 (by decide) 0 1).2 (hxh 2 (by decide) 0 1).1)
      (hxh 1 (by decide) 0 2).2 (hxh 2 (by decide) 0 1).1.neg (hxh 1 (by decide) 0 2).1
  have hG02_raw : SmoothAsymptoticDecay (α - 1) R0 (G_end S 0 2) := by
    have heq : G_end S 0 2 = fun x => -(x 4 * hEndMat S x 0 3) + x 3 * hEndMat S x 0 4 := by
      ext x; rw [(G_end_expand S x).2.2.1]; ring
    rw [heq]
    exact smoothAsymptoticDecay_add
      (smoothAsymptoticDecay_neg (hxh 4 (by decide) 0 3).2 (hxh 4 (by decide) 0 3).1)
      (hxh 3 (by decide) 0 4).2 (hxh 4 (by decide) 0 3).1.neg (hxh 3 (by decide) 0 4).1
  have hG10_raw : SmoothAsymptoticDecay (α - 1) R0 (G_end S 1 0) := by
    have heq : G_end S 1 0 = G_end S 0 1 := funext fun x => by
      rw [(G_end_expand S x).2.2.2.1, (G_end_expand S x).2.1]
    rw [heq]; exact hG01_raw
  have hG20_raw : SmoothAsymptoticDecay (α - 1) R0 (G_end S 2 0) := by
    have heq : G_end S 2 0 = G_end S 0 2 := funext fun x => by
      rw [(G_end_expand S x).2.2.2.2.2.2.1, (G_end_expand S x).2.2.1]
    rw [heq]; exact hG02_raw
  have hG12_raw : SmoothAsymptoticDecay (α - 2) R0 (G_end S 1 2) := by
    have heq : G_end S 1 2 = fun x =>
        ((x 2 * x 4 * hEndMat S x 1 3 - x 2 * x 3 * hEndMat S x 1 4) -
          x 1 * x 4 * hEndMat S x 2 3) + x 1 * x 3 * hEndMat S x 2 4 := by
      ext x; rw [(G_end_expand S x).2.2.2.2.2.1]
    rw [heq]
    have h1 := hxxh 2 4 (by decide) (by decide) 1 3
    have h2 := hxxh 2 3 (by decide) (by decide) 1 4
    have h3 := hxxh 1 4 (by decide) (by decide) 2 3
    have h4 := hxxh 1 3 (by decide) (by decide) 2 4
    exact smoothAsymptoticDecay_add
      (smoothAsymptoticDecay_sub (smoothAsymptoticDecay_sub h1.2 h2.2 h1.1 h2.1) h3.2 (h1.1.sub h2.1) h3.1)
      h4.2 ((h1.1.sub h2.1).sub h3.1) h4.1
  have hG21_raw : SmoothAsymptoticDecay (α - 2) R0 (G_end S 2 1) := by
    have heq : G_end S 2 1 = G_end S 1 2 := funext fun x => by
      rw [(G_end_expand S x).2.2.2.2.2.2.2.1, (G_end_expand S x).2.2.2.2.2.1]
    rw [heq]; exact hG12_raw
  have hG11_err_raw : ContDiffOn ℝ ∞ (fun x => G_end S 1 1 x - (x 1 ^ 2 + x 2 ^ 2)) (endDomain R0) ∧
      SmoothAsymptoticDecay (α - 2) R0 (fun x => G_end S 1 1 x - (x 1 ^ 2 + x 2 ^ 2)) := by
    have heq : (fun x => G_end S 1 1 x - (x 1 ^ 2 + x 2 ^ 2)) = fun x =>
        (x 2 * x 2 * hEndMat S x 1 1 - 2 * (x 1 * x 2 * hEndMat S x 1 2)) + x 1 * x 1 * hEndMat S x 2 2 := by
      ext x; rw [(G_end_expand S x).2.2.2.2.1]; ring
    rw [heq]
    have h1 := hxxh 2 2 (by decide) (by decide) 1 1
    have h2 := hxxh 1 2 (by decide) (by decide) 1 2
    have h3 := hxxh 1 1 (by decide) (by decide) 2 2
    exact ⟨((h1.1.sub (contDiffOn_const.mul h2.1)).add h3.1),
      smoothAsymptoticDecay_add
        (smoothAsymptoticDecay_sub h1.2 (smoothAsymptoticDecay_const_mul 2 h2.2 h2.1)
          h1.1 (contDiffOn_const.mul h2.1))
        h3.2 (h1.1.sub (contDiffOn_const.mul h2.1)) h3.1⟩
  have hG22_err_raw : ContDiffOn ℝ ∞ (fun x => G_end S 2 2 x - (x 3 ^ 2 + x 4 ^ 2)) (endDomain R0) ∧
      SmoothAsymptoticDecay (α - 2) R0 (fun x => G_end S 2 2 x - (x 3 ^ 2 + x 4 ^ 2)) := by
    have heq : (fun x => G_end S 2 2 x - (x 3 ^ 2 + x 4 ^ 2)) = fun x =>
        (x 4 * x 4 * hEndMat S x 3 3 - 2 * (x 3 * x 4 * hEndMat S x 3 4)) + x 3 * x 3 * hEndMat S x 4 4 := by
      ext x; rw [(G_end_expand S x).2.2.2.2.2.2.2.2]; ring
    rw [heq]
    have h1 := hxxh 4 4 (by decide) (by decide) 3 3
    have h2 := hxxh 3 4 (by decide) (by decide) 3 4
    have h3 := hxxh 3 3 (by decide) (by decide) 4 4
    exact ⟨((h1.1.sub (contDiffOn_const.mul h2.1)).add h3.1),
      smoothAsymptoticDecay_add
        (smoothAsymptoticDecay_sub h1.2 (smoothAsymptoticDecay_const_mul 2 h2.2 h2.1)
          h1.1 (contDiffOn_const.mul h2.1))
        h3.2 (h1.1.sub (contDiffOn_const.mul h2.1)) h3.1⟩
  have hG10_div := divP2_smooth_and_decay hR0_pos (by linarith) (G_end_smooth S 1 0) hG10_raw
    (fun θ₁ θ₂ y hy => G_end_axialRot5 S 1 0 θ₁ θ₂ (hsub0 hy))
    (fun y _ h1 h2 => by rw [(G_end_expand S y).2.2.2.1, h1, h2]; ring)
  have hG12_div := divP2_smooth_and_decay hR0_pos (by linarith) (G_end_smooth S 1 2) hG12_raw
    (fun θ₁ θ₂ y hy => G_end_axialRot5 S 1 2 θ₁ θ₂ (hsub0 hy))
    (fun y _ h1 h2 => by rw [(G_end_expand S y).2.2.2.2.2.1, h1, h2]; ring)
  have hG20_div := divQ2_smooth_and_decay hR0_pos (by linarith) (G_end_smooth S 2 0) hG20_raw
    (fun θ₁ θ₂ y hy => G_end_axialRot5 S 2 0 θ₁ θ₂ (hsub0 hy))
    (fun y _ h3 h4 => by rw [(G_end_expand S y).2.2.2.2.2.2.1, h3, h4]; ring)
  have hG21_div := divQ2_smooth_and_decay hR0_pos (by linarith) (G_end_smooth S 2 1) hG21_raw
    (fun θ₁ θ₂ y hy => G_end_axialRot5 S 2 1 θ₁ θ₂ (hsub0 hy))
    (fun y _ h3 h4 => by rw [(G_end_expand S y).2.2.2.2.2.2.2.1, h3, h4]; ring)
  have hG11_err_div := divP2_smooth_and_decay hR0_pos (by linarith) hG11_err_raw.1 hG11_err_raw.2
    (fun θ₁ θ₂ y hy => by
      rw [G_end_axialRot5 S 1 1 θ₁ θ₂ (hsub0 hy)]
      have hp : (axialRot5 θ₁ θ₂ y) 1 ^ 2 + (axialRot5 θ₁ θ₂ y) 2 ^ 2 = y 1 ^ 2 + y 2 ^ 2 := by
        simp only [axialRot5, Matrix.cons_val_one, Matrix.cons_val]; nlinarith [Real.sin_sq_add_cos_sq θ₁]
      rw [hp])
    (fun y _ h1 h2 => by rw [(G_end_expand S y).2.2.2.2.1, h1, h2]; ring)
  have hG22_err_div := divQ2_smooth_and_decay hR0_pos (by linarith) hG22_err_raw.1 hG22_err_raw.2
    (fun θ₁ θ₂ y hy => by
      rw [G_end_axialRot5 S 2 2 θ₁ θ₂ (hsub0 hy)]
      have hq : (axialRot5 θ₁ θ₂ y) 3 ^ 2 + (axialRot5 θ₁ θ₂ y) 4 ^ 2 = y 3 ^ 2 + y 4 ^ 2 := by
        simp only [axialRot5, Matrix.cons_val]; nlinarith [Real.sin_sq_add_cos_sq θ₂]
      rw [hq])
    (fun y _ h3 h4 => by rw [(G_end_expand S y).2.2.2.2.2.2.2.2, h3, h4]; ring)
  have hG11_eq : Set.EqOn (fun x => Gtilde1 S x 1 1 - 1)
      (divP2 (fun x => G_end S 1 1 x - (x 1 ^ 2 + x 2 ^ 2))) (endDomain (2 * R0)) := fun x hx => by
    have hx0 : x ∈ endDomain R0 := endDomain_subset_endDomain (by linarith) hx
    change divP2 (G_end S 1 1) x - 1 = _
    by_cases hp0 : x 1 ^ 2 + x 2 ^ 2 = 0
    · unfold divP2; simp only [hp0, ↓reduceIte]
      rw [laplacian12_sub_pSq (G_end_smooth S 1 1) hx0]; ring
    · unfold divP2; simp only [hp0, ↓reduceIte]; field_simp [hp0]
  have hG22_eq : Set.EqOn (fun x => Gtilde1 S x 2 2 - 1)
      (divQ2 (fun x => G_end S 2 2 x - (x 3 ^ 2 + x 4 ^ 2))) (endDomain (2 * R0)) := fun x hx => by
    have hx0 : x ∈ endDomain R0 := endDomain_subset_endDomain (by linarith) hx
    have hsw0 : swapPlanes x ∈ endDomain R0 := by
      show R0 < spatialRadius (swapPlanes x); rw [spatialRadius_swapPlanes]; exact hx0
    change divQ2 (G_end S 2 2) x - 1 = _
    unfold divQ2
    by_cases hq0 : x 3 ^ 2 + x 4 ^ 2 = 0
    · have hsw_p0 : (swapPlanes x) 1 ^ 2 + (swapPlanes x) 2 ^ 2 = 0 := hq0
      unfold divP2; simp only [hsw_p0, ↓reduceIte]
      have hG22_sw_sm : ContDiffOn ℝ ∞ (G_end S 2 2 ∘ swapPlanes) (endDomain R0) :=
        (G_end_smooth S 2 2).comp swapPlanes.contDiff.contDiffOn
          (fun y hy => by show R0 < spatialRadius (swapPlanes y); rw [spatialRadius_swapPlanes]; exact hy)
      have hfun_eq : (fun x => G_end S 2 2 x - (x 3 ^ 2 + x 4 ^ 2)) ∘ swapPlanes =
          fun y => (G_end S 2 2 ∘ swapPlanes) y - (y 1 ^ 2 + y 2 ^ 2) := by
        ext y; simp [swapPlanes]
      rw [hfun_eq, laplacian12_sub_pSq hG22_sw_sm hsw0]; ring
    · have hsw_p0 : (swapPlanes x) 1 ^ 2 + (swapPlanes x) 2 ^ 2 ≠ 0 := hq0
      unfold divP2; simp only [hsw_p0, ↓reduceIte]
      simp only [Function.comp_apply, swapPlanes, LinearEquiv.coe_toContinuousLinearEquiv',
        LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_one, Matrix.cons_val]
      field_simp [hq0]
  have hdecay_congr : ∀ {β R' : ℝ} {f g : Coord5 → ℝ}, Set.EqOn f g (endDomain R') →
      SmoothAsymptoticDecay β R' g → SmoothAsymptoticDecay β R' f := fun {β R' f g} heq hg k => by
    obtain ⟨C, hC⟩ := hg k
    refine ⟨C, fun x hx => ?_⟩
    have hev : f =ᶠ[𝓝 x] g := Filter.eventuallyEq_iff_exists_mem.mpr ⟨endDomain R', (isOpen_endDomain R').mem_nhds hx, heq⟩
    rw [(hev.iteratedFDeriv ℝ k).eq_of_nhds]; exact hC x hx
  have hGt_sm : ∀ r s : Fin 3, ContDiffOn ℝ ∞ (fun x => Gtilde1 S x r s) (endDomain (2 * R0)) := fun r s => by
    fin_cases r <;> fin_cases s
    · exact (G_end_smooth S 0 0).mono (endDomain_subset_endDomain (by linarith))
    · exact (G_end_smooth S 0 1).mono (endDomain_subset_endDomain (by linarith))
    · exact (G_end_smooth S 0 2).mono (endDomain_subset_endDomain (by linarith))
    · exact hG10_div.1
    · exact (hG11_err_div.1.add (contDiffOn_const (c := (1 : ℝ)))).congr fun x hx => by
        have h := hG11_eq hx; change Gtilde1 S x 1 1 = _; linarith
    · exact hG12_div.1
    · exact hG20_div.1
    · exact hG21_div.1
    · exact (hG22_err_div.1.add (contDiffOn_const (c := (1 : ℝ)))).congr fun x hx => by
        have h := hG22_eq hx; change Gtilde1 S x 2 2 = _; linarith
  have hGt00_dec : SmoothAsymptoticDecay 0 (2 * R0) (fun x => Gtilde1 S x 0 0) := by
    have heq : (fun x => Gtilde1 S x 0 0) = fun x => (-1 : ℝ) + (Gtilde1 S x 0 0 + 1) := by ext x; ring
    rw [heq]
    exact smoothAsymptoticDecay_add (smoothAsymptoticDecay_const (2 * R0) (by linarith) (-1))
      (smoothAsymptoticDecay_mono (by linarith) h2R0_ge1 hG00_err.2) contDiffOn_const hG00_err.1
  have hGt01_dec : SmoothAsymptoticDecay (α - 1) (2 * R0) (fun x => Gtilde1 S x 0 1) :=
    smoothAsymptoticDecay_restrict (by linarith) hG01_raw
  have hGt02_dec : SmoothAsymptoticDecay (α - 1) (2 * R0) (fun x => Gtilde1 S x 0 2) :=
    smoothAsymptoticDecay_restrict (by linarith) hG02_raw
  have hGt10_dec : SmoothAsymptoticDecay (α + 1) (2 * R0) (fun x => Gtilde1 S x 1 0) := by
    change SmoothAsymptoticDecay (α + 1) (2 * R0) (divP2 (G_end S 1 0))
    simpa [show α - 1 + 2 = α + 1 by ring] using hG10_div.2
  have hGt11_err_dec : SmoothAsymptoticDecay α (2 * R0) (fun x => Gtilde1 S x 1 1 - 1) :=
    hdecay_congr hG11_eq (by simpa [show α - 2 + 2 = α by ring] using hG11_err_div.2)
  have hGt11_dec : SmoothAsymptoticDecay 0 (2 * R0) (fun x => Gtilde1 S x 1 1) := by
    have heq : (fun x => Gtilde1 S x 1 1) = fun x => (1 : ℝ) + (Gtilde1 S x 1 1 - 1) := by ext x; ring
    rw [heq]
    exact smoothAsymptoticDecay_add (smoothAsymptoticDecay_const (2 * R0) (by linarith) 1)
      (smoothAsymptoticDecay_mono (by linarith) h2R0_ge1 hGt11_err_dec) contDiffOn_const
      ((hGt_sm 1 1).sub contDiffOn_const)
  have hGt12_dec : SmoothAsymptoticDecay α (2 * R0) (fun x => Gtilde1 S x 1 2) := by
    change SmoothAsymptoticDecay α (2 * R0) (divP2 (G_end S 1 2))
    simpa [show α - 2 + 2 = α by ring] using hG12_div.2
  have hGt20_dec : SmoothAsymptoticDecay (α + 1) (2 * R0) (fun x => Gtilde1 S x 2 0) := by
    change SmoothAsymptoticDecay (α + 1) (2 * R0) (divQ2 (G_end S 2 0))
    simpa [show α - 1 + 2 = α + 1 by ring] using hG20_div.2
  have hGt21_dec : SmoothAsymptoticDecay α (2 * R0) (fun x => Gtilde1 S x 2 1) := by
    change SmoothAsymptoticDecay α (2 * R0) (divQ2 (G_end S 2 1))
    simpa [show α - 2 + 2 = α by ring] using hG21_div.2
  have hGt22_err_dec : SmoothAsymptoticDecay α (2 * R0) (fun x => Gtilde1 S x 2 2 - 1) :=
    hdecay_congr hG22_eq (by simpa [show α - 2 + 2 = α by ring] using hG22_err_div.2)
  have hGt22_dec : SmoothAsymptoticDecay 0 (2 * R0) (fun x => Gtilde1 S x 2 2) := by
    have heq : (fun x => Gtilde1 S x 2 2) = fun x => (1 : ℝ) + (Gtilde1 S x 2 2 - 1) := by ext x; ring
    rw [heq]
    exact smoothAsymptoticDecay_add (smoothAsymptoticDecay_const (2 * R0) (by linarith) 1)
      (smoothAsymptoticDecay_mono (by linarith) h2R0_ge1 hGt22_err_dec) contDiffOn_const
      ((hGt_sm 2 2).sub contDiffOn_const)
  let d_err : Coord5 → ℝ := fun x => (Gtilde1 S x).det + 1
  have hd_err_sm : ContDiffOn ℝ ∞ d_err (endDomain (2 * R0)) := by
    have hdet_sm : ContDiffOn ℝ ∞ (fun x => (Gtilde1 S x).det) (endDomain (2 * R0)) := by
      have heq : (fun x => (Gtilde1 S x).det) = fun x =>
          Gtilde1 S x 0 0 * (Gtilde1 S x 1 1 * Gtilde1 S x 2 2 - Gtilde1 S x 1 2 * Gtilde1 S x 2 1) -
          Gtilde1 S x 0 1 * (Gtilde1 S x 1 0 * Gtilde1 S x 2 2 - Gtilde1 S x 1 2 * Gtilde1 S x 2 0) +
          Gtilde1 S x 0 2 * (Gtilde1 S x 1 0 * Gtilde1 S x 2 1 - Gtilde1 S x 1 1 * Gtilde1 S x 2 0) := by
        ext x; rw [Matrix.det_fin_three]; ring
      rw [heq]
      exact (((hGt_sm 0 0).mul (((hGt_sm 1 1).mul (hGt_sm 2 2)).sub ((hGt_sm 1 2).mul (hGt_sm 2 1)))).sub
        ((hGt_sm 0 1).mul (((hGt_sm 1 0).mul (hGt_sm 2 2)).sub ((hGt_sm 1 2).mul (hGt_sm 2 0))))).add
        ((hGt_sm 0 2).mul (((hGt_sm 1 0).mul (hGt_sm 2 1)).sub ((hGt_sm 1 1).mul (hGt_sm 2 0))))
    exact hdet_sm.add contDiffOn_const
  have hd_err_dec : SmoothAsymptoticDecay α (2 * R0) d_err := by
    let e00 := fun x => Gtilde1 S x 0 0 + 1
    let e11 := fun x => Gtilde1 S x 1 1 - 1
    let e22 := fun x => Gtilde1 S x 2 2 - 1
    let t1 := fun x => e11 x + e22 x + e11 x * e22 x - Gtilde1 S x 1 2 * Gtilde1 S x 2 1
    let t2 := fun x => Gtilde1 S x 0 1 * (Gtilde1 S x 1 0 * Gtilde1 S x 2 2 - Gtilde1 S x 1 2 * Gtilde1 S x 2 0)
    let t3 := fun x => Gtilde1 S x 0 2 * (Gtilde1 S x 1 0 * Gtilde1 S x 2 1 - Gtilde1 S x 1 1 * Gtilde1 S x 2 0)
    have heq : d_err = fun x => (e00 x + Gtilde1 S x 0 0 * t1 x - t2 x) + t3 x := by
      ext x; simp only [d_err, e00, e11, e22, t1, t2, t3, Matrix.det_fin_three]; ring
    rw [heq]
    have he11_sm : ContDiffOn ℝ ∞ e11 (endDomain (2 * R0)) := (hGt_sm 1 1).sub contDiffOn_const
    have he22_sm : ContDiffOn ℝ ∞ e22 (endDomain (2 * R0)) := (hGt_sm 2 2).sub contDiffOn_const
    have ht1_sm : ContDiffOn ℝ ∞ t1 (endDomain (2 * R0)) :=
      ((he11_sm.add he22_sm).add (he11_sm.mul he22_sm)).sub ((hGt_sm 1 2).mul (hGt_sm 2 1))
    have ht1_dec : SmoothAsymptoticDecay α (2 * R0) t1 :=
      smoothAsymptoticDecay_sub
        (smoothAsymptoticDecay_add (smoothAsymptoticDecay_add hGt11_err_dec hGt22_err_dec he11_sm he22_sm)
          (smoothAsymptoticDecay_mono (by linarith) h2R0_ge1
            (smoothAsymptoticDecay_mul (by linarith) hGt11_err_dec hGt22_err_dec he11_sm he22_sm))
          (he11_sm.add he22_sm) (he11_sm.mul he22_sm))
        (smoothAsymptoticDecay_mono (by linarith) h2R0_ge1
          (smoothAsymptoticDecay_mul (by linarith) hGt12_dec hGt21_dec (hGt_sm 1 2) (hGt_sm 2 1)))
        ((he11_sm.add he22_sm).add (he11_sm.mul he22_sm)) ((hGt_sm 1 2).mul (hGt_sm 2 1))
    have hGt0t1_dec : SmoothAsymptoticDecay α (2 * R0) (fun x => Gtilde1 S x 0 0 * t1 x) := by
      simpa using smoothAsymptoticDecay_mul (by linarith) hGt00_dec ht1_dec (hGt_sm 0 0) ht1_sm
    have hm1_sm : ContDiffOn ℝ ∞ (fun x => Gtilde1 S x 1 0 * Gtilde1 S x 2 2 - Gtilde1 S x 1 2 * Gtilde1 S x 2 0)
        (endDomain (2 * R0)) := ((hGt_sm 1 0).mul (hGt_sm 2 2)).sub ((hGt_sm 1 2).mul (hGt_sm 2 0))
    have hm1_dec : SmoothAsymptoticDecay (α + 1) (2 * R0)
        (fun x => Gtilde1 S x 1 0 * Gtilde1 S x 2 2 - Gtilde1 S x 1 2 * Gtilde1 S x 2 0) :=
      smoothAsymptoticDecay_sub
        (by simpa using smoothAsymptoticDecay_mul (by linarith) hGt10_dec hGt22_dec (hGt_sm 1 0) (hGt_sm 2 2))
        (smoothAsymptoticDecay_mono (by linarith) h2R0_ge1
          (smoothAsymptoticDecay_mul (by linarith) hGt12_dec hGt20_dec (hGt_sm 1 2) (hGt_sm 2 0)))
        ((hGt_sm 1 0).mul (hGt_sm 2 2)) ((hGt_sm 1 2).mul (hGt_sm 2 0))
    have ht2_dec : SmoothAsymptoticDecay α (2 * R0) t2 :=
      smoothAsymptoticDecay_mono (by linarith) h2R0_ge1
        (smoothAsymptoticDecay_mul (by linarith) hGt01_dec hm1_dec (hGt_sm 0 1) hm1_sm)
    have hm2_sm : ContDiffOn ℝ ∞ (fun x => Gtilde1 S x 1 0 * Gtilde1 S x 2 1 - Gtilde1 S x 1 1 * Gtilde1 S x 2 0)
        (endDomain (2 * R0)) := ((hGt_sm 1 0).mul (hGt_sm 2 1)).sub ((hGt_sm 1 1).mul (hGt_sm 2 0))
    have hm2_dec : SmoothAsymptoticDecay (α + 1) (2 * R0)
        (fun x => Gtilde1 S x 1 0 * Gtilde1 S x 2 1 - Gtilde1 S x 1 1 * Gtilde1 S x 2 0) :=
      smoothAsymptoticDecay_sub
        (smoothAsymptoticDecay_mono (by linarith) h2R0_ge1
          (smoothAsymptoticDecay_mul (by linarith) hGt10_dec hGt21_dec (hGt_sm 1 0) (hGt_sm 2 1)))
        (by simpa using smoothAsymptoticDecay_mul (by linarith) hGt11_dec hGt20_dec (hGt_sm 1 1) (hGt_sm 2 0))
        ((hGt_sm 1 0).mul (hGt_sm 2 1)) ((hGt_sm 1 1).mul (hGt_sm 2 0))
    have ht3_dec : SmoothAsymptoticDecay α (2 * R0) t3 :=
      smoothAsymptoticDecay_mono (by linarith) h2R0_ge1
        (smoothAsymptoticDecay_mul (by linarith) hGt02_dec hm2_dec (hGt_sm 0 2) hm2_sm)
    exact smoothAsymptoticDecay_add
      (smoothAsymptoticDecay_sub
        (smoothAsymptoticDecay_add hG00_err.2 hGt0t1_dec hG00_err.1 ((hGt_sm 0 0).mul ht1_sm))
        ht2_dec (hG00_err.1.add ((hGt_sm 0 0).mul ht1_sm)) ((hGt_sm 0 1).mul hm1_sm))
      ht3_dec ((hG00_err.1.add ((hGt_sm 0 0).mul ht1_sm)).sub ((hGt_sm 0 1).mul hm1_sm)) ((hGt_sm 0 2).mul hm2_sm)
  obtain ⟨Cd0, hCd0⟩ := hd_err_dec 0
  let R_inv : ℝ := max (4 * R0) (2 * max Cd0 0 + 1)
  have hR_ge4 : 4 * R0 ≤ R_inv := le_max_left _ _
  have hR_ge2 : 2 * R0 ≤ R_inv := by linarith
  have hR_ge1 : 1 ≤ R_inv := by linarith
  have hd_half : ∀ x ∈ endDomain R_inv, |d_err x| ≤ 1 / 2 := fun x hx => by
    have h1 := hCd0 x (endDomain_subset_endDomain hR_ge2 hx)
    simp only [Nat.cast_zero, sub_zero, norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h1
    have hr_gt : 2 * max Cd0 0 + 1 < spatialRadius x := lt_of_le_of_lt (le_max_right _ _) hx
    have hr1 : 1 ≤ spatialRadius x := le_trans hR_ge1 (le_of_lt hx)
    have hr_pow : spatialRadius x ^ (-α) ≤ (spatialRadius x)⁻¹ := by
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le hr1 (by linarith)
    have h2 : |d_err x| ≤ max Cd0 0 * (spatialRadius x)⁻¹ :=
      h1.trans ((mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (by linarith) _)).trans
        (mul_le_mul_of_nonneg_left hr_pow (le_max_right _ _)))
    have hr_pos : 0 < spatialRadius x := lt_of_lt_of_le zero_lt_one hr1
    have hmul : |d_err x| * spatialRadius x ≤ max Cd0 0 := by
      calc |d_err x| * spatialRadius x
          ≤ (max Cd0 0 * (spatialRadius x)⁻¹) * spatialRadius x :=
            mul_le_mul_of_nonneg_right h2 hr_pos.le
        _ = max Cd0 0 := by rw [mul_assoc, inv_mul_cancel₀ hr_pos.ne', mul_one]
    have hnn : 0 ≤ max Cd0 0 := le_max_right _ _
    have h3 : max Cd0 0 ≤ (1 / 2 : ℝ) * spatialRadius x := by linarith
    have : |d_err x| * spatialRadius x ≤ (1 / 2 : ℝ) * spatialRadius x := hmul.trans h3
    nlinarith [hr_pos]
  have hdet_neg_half : ∀ x ∈ endDomain R_inv, (Gtilde1 S x).det ≤ -(1 / 2 : ℝ) := fun x hx => by
    have := (abs_le.mp (hd_half x hx)).2; dsimp only [d_err] at this; linarith
  have hdet_inv_data : ContDiffOn ℝ ∞ (fun x => (Gtilde1 S x).det⁻¹) (endDomain R_inv) ∧
      SmoothAsymptoticDecay 0 R_inv (fun x => (Gtilde1 S x).det⁻¹) := by
    have hneg_sm : ContDiffOn ℝ ∞ (fun x => -d_err x) (endDomain R_inv) :=
      (hd_err_sm.mono (endDomain_subset_endDomain hR_ge2)).neg
    have hneg_dec : SmoothAsymptoticDecay α R_inv (fun x => -d_err x) :=
      smoothAsymptoticDecay_neg (smoothAsymptoticDecay_restrict hR_ge2 hd_err_dec)
        (hd_err_sm.mono (endDomain_subset_endDomain hR_ge2))
    obtain ⟨hg_sm, hg_dec⟩ := smoothAsymptoticDecay_inv_one_add (by linarith) hR_ge1 hneg_dec hneg_sm
      (fun x hx => by simpa using hd_half x hx)
    have heq : (fun x => (Gtilde1 S x).det⁻¹) = fun x => -(1 + ((1 + (-d_err x))⁻¹ - 1)) := by
      ext x; dsimp only [d_err]; ring_nf
    rw [heq]
    refine ⟨(contDiffOn_const.add hg_sm).neg,
      smoothAsymptoticDecay_neg
        (smoothAsymptoticDecay_add (smoothAsymptoticDecay_const R_inv (by linarith) 1)
          (smoothAsymptoticDecay_mono (by linarith) hR_ge1 hg_dec) contDiffOn_const hg_sm)
        (contDiffOn_const.add hg_sm)⟩
  have hGt_sm' : ∀ r s : Fin 3, ContDiffOn ℝ ∞ (fun x => Gtilde1 S x r s) (endDomain R_inv) :=
    fun r s => (hGt_sm r s).mono (endDomain_subset_endDomain hR_ge2)
  have hGt_dec0 : ∀ r s : Fin 3, SmoothAsymptoticDecay 0 R_inv (fun x => Gtilde1 S x r s) := fun r s => by
    fin_cases r <;> fin_cases s
    · exact smoothAsymptoticDecay_restrict hR_ge2 hGt00_dec
    · exact smoothAsymptoticDecay_mono (by linarith) hR_ge1 (smoothAsymptoticDecay_restrict hR_ge2 hGt01_dec)
    · exact smoothAsymptoticDecay_mono (by linarith) hR_ge1 (smoothAsymptoticDecay_restrict hR_ge2 hGt02_dec)
    · exact smoothAsymptoticDecay_mono (by linarith) hR_ge1 (smoothAsymptoticDecay_restrict hR_ge2 hGt10_dec)
    · exact smoothAsymptoticDecay_restrict hR_ge2 hGt11_dec
    · exact smoothAsymptoticDecay_mono (by linarith) hR_ge1 (smoothAsymptoticDecay_restrict hR_ge2 hGt12_dec)
    · exact smoothAsymptoticDecay_mono (by linarith) hR_ge1 (smoothAsymptoticDecay_restrict hR_ge2 hGt20_dec)
    · exact smoothAsymptoticDecay_mono (by linarith) hR_ge1 (smoothAsymptoticDecay_restrict hR_ge2 hGt21_dec)
    · exact smoothAsymptoticDecay_restrict hR_ge2 hGt22_dec
  have hGt_t : ∀ t, ∀ x ∈ endDomain R_inv, Gtilde1 S (timeShift5 t x) = Gtilde1 S x := fun t x hx => by
    have hx0 : x ∈ endDomain R0 := endDomain_subset_endDomain (by linarith) hx
    ext r s; fin_cases r <;> fin_cases s
    · exact G_end_timeShift5 S 0 0 t (hsub0 hx0)
    · exact G_end_timeShift5 S 0 1 t (hsub0 hx0)
    · exact G_end_timeShift5 S 0 2 t (hsub0 hx0)
    · exact divP2_timeShift5 (fun s' y hy => G_end_timeShift5 S 1 0 s' (hsub0 hy)) t hx0
    · exact divP2_timeShift5 (fun s' y hy => G_end_timeShift5 S 1 1 s' (hsub0 hy)) t hx0
    · exact divP2_timeShift5 (fun s' y hy => G_end_timeShift5 S 1 2 s' (hsub0 hy)) t hx0
    · exact divQ2_timeShift5 (fun s' y hy => G_end_timeShift5 S 2 0 s' (hsub0 hy)) t hx0
    · exact divQ2_timeShift5 (fun s' y hy => G_end_timeShift5 S 2 1 s' (hsub0 hy)) t hx0
    · exact divQ2_timeShift5 (fun s' y hy => G_end_timeShift5 S 2 2 s' (hsub0 hy)) t hx0
  have hGt_ax : ∀ θ₁ θ₂, ∀ x ∈ endDomain R_inv, Gtilde1 S (axialRot5 θ₁ θ₂ x) = Gtilde1 S x := fun θ₁ θ₂ x hx => by
    have hx0 : x ∈ endDomain R0 := endDomain_subset_endDomain (by linarith) hx
    ext r s; fin_cases r <;> fin_cases s
    · exact G_end_axialRot5 S 0 0 θ₁ θ₂ (hsub0 hx0)
    · exact G_end_axialRot5 S 0 1 θ₁ θ₂ (hsub0 hx0)
    · exact G_end_axialRot5 S 0 2 θ₁ θ₂ (hsub0 hx0)
    · exact divP2_axialRot5 (G_end_smooth S 1 0) (fun a b y hy => G_end_axialRot5 S 1 0 a b (hsub0 hy)) θ₁ θ₂ hx0
    · exact divP2_axialRot5 (G_end_smooth S 1 1) (fun a b y hy => G_end_axialRot5 S 1 1 a b (hsub0 hy)) θ₁ θ₂ hx0
    · exact divP2_axialRot5 (G_end_smooth S 1 2) (fun a b y hy => G_end_axialRot5 S 1 2 a b (hsub0 hy)) θ₁ θ₂ hx0
    · exact divQ2_axialRot5 (G_end_smooth S 2 0) (fun a b y hy => G_end_axialRot5 S 2 0 a b (hsub0 hy)) θ₁ θ₂ hx0
    · exact divQ2_axialRot5 (G_end_smooth S 2 1) (fun a b y hy => G_end_axialRot5 S 2 1 a b (hsub0 hy)) θ₁ θ₂ hx0
    · exact divQ2_axialRot5 (G_end_smooth S 2 2) (fun a b y hy => G_end_axialRot5 S 2 2 a b (hsub0 hy)) θ₁ θ₂ hx0
  exact ⟨R_inv, hR_ge4, hdet_neg_half, hdet_inv_data.1, hdet_inv_data.2, hGt_sm', hGt_dec0,
    smoothAsymptoticDecay_restrict hR_ge2 hGt10_dec,
    smoothAsymptoticDecay_restrict hR_ge2 hGt12_dec,
    smoothAsymptoticDecay_restrict hR_ge2 hGt20_dec,
    smoothAsymptoticDecay_restrict hR_ge2 hGt21_dec, hGt_t, hGt_ax⟩

/-- Helper 2 for `exists_R_inv_omega_data`: smoothness, decay, and symmetry invariance of `Mtilde1 S`. -/
private theorem mtilde1_smooth_decay_inv (S : SmoothVacuumBlackHoleExterior) {R_inv : ℝ}
    (hR_ge4 : 4 * R0End S ≤ R_inv) :
    (∀ r : Fin 3, ∀ a : Fin 2, ContDiffOn ℝ ∞ (fun x => Mtilde1 S x r a) (endDomain R_inv)) ∧
    (∀ a : Fin 2, SmoothAsymptoticDecay (S.α_decay + 1) R_inv (fun x => Mtilde1 S x 0 a)) ∧
    (∀ a : Fin 2, SmoothAsymptoticDecay (S.α_decay + 2) R_inv (fun x => Mtilde1 S x 1 a)) ∧
    (∀ a : Fin 2, SmoothAsymptoticDecay (S.α_decay + 2) R_inv (fun x => Mtilde1 S x 2 a)) ∧
    (∀ t, ∀ x ∈ endDomain R_inv, Mtilde1 S (timeShift5 t x) = Mtilde1 S x) ∧
    (∀ θ₁ θ₂, ∀ x ∈ endDomain R_inv, Mtilde1 S (axialRot5 θ₁ θ₂ x) = Mtilde1 S x) := by
  let R0 := R0End S
  have hR0_pos : 0 < R0 := R0End_pos S
  have hsub0 : endDomain R0 ⊆ endDomain S.R_end := endDomain_subset_endDomain (R0End_ge_Rend S)
  have hα2 : 2 ≤ S.α_decay := S.α_decay_ge
  let α := S.α_decay
  have hR_ge2 : 2 * R0 ≤ R_inv := by linarith
  have hR_ge22 : 2 * (2 * R0) ≤ R_inv := by linarith
  have hh_sm : ∀ i j, ContDiffOn ℝ ∞ (fun x => hEndMat S x i j) (endDomain R0) :=
    fun i j => (hEndMat_smooth S i j).mono hsub0
  have hh_dec : ∀ i j, SmoothAsymptoticDecay α R0 (fun x => hEndMat S x i j) :=
    fun i j => hEndMat_decay S i j
  have hx_sm : ∀ i : Fin 5, ContDiffOn ℝ ∞ (fun x : Coord5 => x i) (endDomain R0) :=
    fun i => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 => ℝ) i).contDiff.contDiffOn
  have hx_dec : ∀ i : Fin 5, i ≠ 0 → SmoothAsymptoticDecay (-1) R0 (fun x : Coord5 => x i) :=
    fun i hi => smoothAsymptoticDecay_spatial_coord hR0_pos i hi
  have hxh : ∀ (a : Fin 5) (ha : a ≠ 0) (i j : Fin 5),
      ContDiffOn ℝ ∞ (fun x => x a * hEndMat S x i j) (endDomain R0) ∧
      SmoothAsymptoticDecay (α - 1) R0 (fun x => x a * hEndMat S x i j) := fun a ha i j =>
    ⟨(hx_sm a).mul (hh_sm i j), by
      have := smoothAsymptoticDecay_mul hR0_pos.le (hx_dec a ha) (hh_dec i j) (hx_sm a) (hh_sm i j)
      rwa [show (-1 : ℝ) + α = α - 1 by ring] at this⟩
  have hxxh : ∀ (a b : Fin 5) (ha : a ≠ 0) (hb : b ≠ 0) (i j : Fin 5),
      ContDiffOn ℝ ∞ (fun x => x a * x b * hEndMat S x i j) (endDomain R0) ∧
      SmoothAsymptoticDecay (α - 2) R0 (fun x => x a * x b * hEndMat S x i j) := fun a b ha hb i j => by
    have hab_sm : ContDiffOn ℝ ∞ (fun x : Coord5 => x a * x b) (endDomain R0) := (hx_sm a).mul (hx_sm b)
    have hab_dec : SmoothAsymptoticDecay (-2) R0 (fun x : Coord5 => x a * x b) := by
      have := smoothAsymptoticDecay_mul hR0_pos.le (hx_dec a ha) (hx_dec b hb) (hx_sm a) (hx_sm b)
      rwa [show (-1 : ℝ) + (-1 : ℝ) = -2 by ring] at this
    exact ⟨hab_sm.mul (hh_sm i j), by
      have := smoothAsymptoticDecay_mul hR0_pos.le hab_dec (hh_dec i j) hab_sm (hh_sm i j)
      rwa [show (-2 : ℝ) + α = α - 2 by ring] at this⟩
  have hM00_raw : SmoothAsymptoticDecay (α - 1) R0 (M_end S 0 0) := by
    have heq : M_end S 0 0 = fun x => x 1 * hEndMat S x 0 1 + x 2 * hEndMat S x 0 2 :=
      funext fun x => (M_end_expand S x).1
    rw [heq]
    exact smoothAsymptoticDecay_add (hxh 1 (by decide) 0 1).2 (hxh 2 (by decide) 0 2).2
      (hxh 1 (by decide) 0 1).1 (hxh 2 (by decide) 0 2).1
  have hM01_raw : SmoothAsymptoticDecay (α - 1) R0 (M_end S 0 1) := by
    have heq : M_end S 0 1 = fun x => x 3 * hEndMat S x 0 3 + x 4 * hEndMat S x 0 4 :=
      funext fun x => (M_end_expand S x).2.1
    rw [heq]
    exact smoothAsymptoticDecay_add (hxh 3 (by decide) 0 3).2 (hxh 4 (by decide) 0 4).2
      (hxh 3 (by decide) 0 3).1 (hxh 4 (by decide) 0 4).1
  have hM10_raw : SmoothAsymptoticDecay (α - 2) R0 (M_end S 1 0) := by
    have heq : M_end S 1 0 = fun x =>
        (-(x 1 * x 2 * hEndMat S x 1 1) + (x 1 * x 1 * hEndMat S x 1 2 - x 2 * x 2 * hEndMat S x 1 2)) +
        x 1 * x 2 * hEndMat S x 2 2 := by
      ext x; rw [(M_end_expand S x).2.2.1]; ring
    rw [heq]
    have h1 := hxxh 1 2 (by decide) (by decide) 1 1
    have h2 := hxxh 1 1 (by decide) (by decide) 1 2
    have h3 := hxxh 2 2 (by decide) (by decide) 1 2
    have h4 := hxxh 1 2 (by decide) (by decide) 2 2
    exact smoothAsymptoticDecay_add
      (smoothAsymptoticDecay_add (smoothAsymptoticDecay_neg h1.2 h1.1)
        (smoothAsymptoticDecay_sub h2.2 h3.2 h2.1 h3.1) h1.1.neg (h2.1.sub h3.1))
      h4.2 (h1.1.neg.add (h2.1.sub h3.1)) h4.1
  have hM11_raw : SmoothAsymptoticDecay (α - 2) R0 (M_end S 1 1) := by
    have heq : M_end S 1 1 = fun x =>
        ((-(x 2 * x 3 * hEndMat S x 1 3) - x 2 * x 4 * hEndMat S x 1 4) +
          x 1 * x 3 * hEndMat S x 2 3) + x 1 * x 4 * hEndMat S x 2 4 := by
      ext x; rw [(M_end_expand S x).2.2.2.1]; ring
    rw [heq]
    have h1 := hxxh 2 3 (by decide) (by decide) 1 3
    have h2 := hxxh 2 4 (by decide) (by decide) 1 4
    have h3 := hxxh 1 3 (by decide) (by decide) 2 3
    have h4 := hxxh 1 4 (by decide) (by decide) 2 4
    exact smoothAsymptoticDecay_add
      (smoothAsymptoticDecay_add (smoothAsymptoticDecay_sub (smoothAsymptoticDecay_neg h1.2 h1.1) h2.2 h1.1.neg h2.1)
        h3.2 (h1.1.neg.sub h2.1) h3.1)
      h4.2 ((h1.1.neg.sub h2.1).add h3.1) h4.1
  have hM20_raw : SmoothAsymptoticDecay (α - 2) R0 (M_end S 2 0) := by
    have heq : M_end S 2 0 = fun x =>
        ((-(x 1 * x 4 * hEndMat S x 1 3) - x 2 * x 4 * hEndMat S x 2 3) +
          x 1 * x 3 * hEndMat S x 1 4) + x 2 * x 3 * hEndMat S x 2 4 := by
      ext x; rw [(M_end_expand S x).2.2.2.2.1]; ring
    rw [heq]
    have h1 := hxxh 1 4 (by decide) (by decide) 1 3
    have h2 := hxxh 2 4 (by decide) (by decide) 2 3
    have h3 := hxxh 1 3 (by decide) (by decide) 1 4
    have h4 := hxxh 2 3 (by decide) (by decide) 2 4
    exact smoothAsymptoticDecay_add
      (smoothAsymptoticDecay_add (smoothAsymptoticDecay_sub (smoothAsymptoticDecay_neg h1.2 h1.1) h2.2 h1.1.neg h2.1)
        h3.2 (h1.1.neg.sub h2.1) h3.1)
      h4.2 ((h1.1.neg.sub h2.1).add h3.1) h4.1
  have hM21_raw : SmoothAsymptoticDecay (α - 2) R0 (M_end S 2 1) := by
    have heq : M_end S 2 1 = fun x =>
        (-(x 3 * x 4 * hEndMat S x 3 3) + (x 3 * x 3 * hEndMat S x 3 4 - x 4 * x 4 * hEndMat S x 3 4)) +
        x 3 * x 4 * hEndMat S x 4 4 := by
      ext x; rw [(M_end_expand S x).2.2.2.2.2]; ring
    rw [heq]
    have h1 := hxxh 3 4 (by decide) (by decide) 3 3
    have h2 := hxxh 3 3 (by decide) (by decide) 3 4
    have h3 := hxxh 4 4 (by decide) (by decide) 3 4
    have h4 := hxxh 3 4 (by decide) (by decide) 4 4
    exact smoothAsymptoticDecay_add
      (smoothAsymptoticDecay_add (smoothAsymptoticDecay_neg h1.2 h1.1)
        (smoothAsymptoticDecay_sub h2.2 h3.2 h2.1 h3.1) h1.1.neg (h2.1.sub h3.1))
      h4.2 (h1.1.neg.add (h2.1.sub h3.1)) h4.1
  have hMt00 := divP2_smooth_and_decay hR0_pos (by linarith) (M_end_smooth S 0 0) hM00_raw
    (fun θ₁ θ₂ y hy => M_end_axialRot5 S 0 0 θ₁ θ₂ (hsub0 hy))
    (fun y _ h1 h2 => by rw [(M_end_expand S y).1, h1, h2]; ring)
  have hMt01 := divQ2_smooth_and_decay hR0_pos (by linarith) (M_end_smooth S 0 1) hM01_raw
    (fun θ₁ θ₂ y hy => M_end_axialRot5 S 0 1 θ₁ θ₂ (hsub0 hy))
    (fun y _ h3 h4 => by rw [(M_end_expand S y).2.1, h3, h4]; ring)
  have hM10_1 := divP2_smooth_and_decay hR0_pos (by linarith) (M_end_smooth S 1 0) hM10_raw
    (fun θ₁ θ₂ y hy => M_end_axialRot5 S 1 0 θ₁ θ₂ (hsub0 hy))
    (fun y _ h1 h2 => by rw [(M_end_expand S y).2.2.1, h1, h2]; ring)
  have hMt10 := divP2_smooth_and_decay (by linarith : 0 < 2 * R0) (by linarith) hM10_1.1 hM10_1.2
    (fun θ₁ θ₂ y hy => divP2_axialRot5 (M_end_smooth S 1 0)
      (fun a b z hz => M_end_axialRot5 S 1 0 a b (hsub0 hz)) θ₁ θ₂ (endDomain_subset_endDomain (by linarith) hy))
    (fun y hy h1 h2 => by
      have hy0 : y ∈ endDomain R0 := endDomain_subset_endDomain (by linarith) hy
      have heq : M_end S 1 0 = fun z => -z 1 * z 2 * hEndMat S z 1 1 +
          (z 1 ^ 2 - z 2 ^ 2) * hEndMat S z 1 2 + z 1 * z 2 * hEndMat S z 2 2 :=
        funext fun z => (M_end_expand S z).2.2.1
      rw [heq]
      exact divP2_harmonic_quad_zero (hh_sm 1 1) (hh_sm 1 2) (hh_sm 2 2) hy0 h1 h2)
  have hM11_1 := divQ2_smooth_and_decay hR0_pos (by linarith) (M_end_smooth S 1 1) hM11_raw
    (fun θ₁ θ₂ y hy => M_end_axialRot5 S 1 1 θ₁ θ₂ (hsub0 hy))
    (fun y _ h3 h4 => by rw [(M_end_expand S y).2.2.2.1, h3, h4]; ring)
  have hMt11 := divP2_smooth_and_decay (by linarith : 0 < 2 * R0) (by linarith) hM11_1.1 hM11_1.2
    (fun θ₁ θ₂ y hy => divQ2_axialRot5 (M_end_smooth S 1 1)
      (fun a b z hz => M_end_axialRot5 S 1 1 a b (hsub0 hz)) θ₁ θ₂ (endDomain_subset_endDomain (by linarith) hy))
    (fun y hy h1 h2 => divQ2_zero_of_zero_p hR0_pos.le
      (fun z _ z1 z2 => by rw [(M_end_expand S z).2.2.2.1, z1, z2]; ring)
      (endDomain_subset_endDomain (by linarith) hy) h1 h2)
  have hM20_1 := divP2_smooth_and_decay hR0_pos (by linarith) (M_end_smooth S 2 0) hM20_raw
    (fun θ₁ θ₂ y hy => M_end_axialRot5 S 2 0 θ₁ θ₂ (hsub0 hy))
    (fun y _ h1 h2 => by rw [(M_end_expand S y).2.2.2.2.1, h1, h2]; ring)
  have hMt20 := divQ2_smooth_and_decay (by linarith : 0 < 2 * R0) (by linarith) hM20_1.1 hM20_1.2
    (fun θ₁ θ₂ y hy => divP2_axialRot5 (M_end_smooth S 2 0)
      (fun a b z hz => M_end_axialRot5 S 2 0 a b (hsub0 hz)) θ₁ θ₂ (endDomain_subset_endDomain (by linarith) hy))
    (fun y hy h3 h4 => divP2_zero_of_zero_q0 hR0_pos.le
      (fun z _ z3 z4 => by rw [(M_end_expand S z).2.2.2.2.1, z3, z4]; ring)
      (endDomain_subset_endDomain (by linarith) hy) h3 h4)
  have hM21_1 := divQ2_smooth_and_decay hR0_pos (by linarith) (M_end_smooth S 2 1) hM21_raw
    (fun θ₁ θ₂ y hy => M_end_axialRot5 S 2 1 θ₁ θ₂ (hsub0 hy))
    (fun y _ h3 h4 => by rw [(M_end_expand S y).2.2.2.2.2, h3, h4]; ring)
  have hMt21 := divQ2_smooth_and_decay (by linarith : 0 < 2 * R0) (by linarith) hM21_1.1 hM21_1.2
    (fun θ₁ θ₂ y hy => divQ2_axialRot5 (M_end_smooth S 2 1)
      (fun a b z hz => M_end_axialRot5 S 2 1 a b (hsub0 hz)) θ₁ θ₂ (endDomain_subset_endDomain (by linarith) hy))
    (fun y hy h3 h4 => by
      have hy0 : y ∈ endDomain R0 := endDomain_subset_endDomain (by linarith) hy
      have hsw0 : swapPlanes y ∈ endDomain R0 := by
        show R0 < spatialRadius (swapPlanes y); rw [spatialRadius_swapPlanes]; exact hy0
      have heq : (M_end S 2 1) ∘ swapPlanes = fun z =>
          -z 1 * z 2 * (fun w => hEndMat S (swapPlanes w) 3 3) z +
          (z 1 ^ 2 - z 2 ^ 2) * (fun w => hEndMat S (swapPlanes w) 3 4) z +
          z 1 * z 2 * (fun w => hEndMat S (swapPlanes w) 4 4) z := by
        funext z
        change M_end S 2 1 (swapPlanes z) = _
        rw [(M_end_expand S (swapPlanes z)).2.2.2.2.2]
        have hsw3 : (swapPlanes z) 3 = z 1 := by simp [swapPlanes]
        have hsw4 : (swapPlanes z) 4 = z 2 := by simp [swapPlanes]
        rw [hsw3, hsw4]
      unfold divQ2; rw [heq]
      have hsm_sw : ∀ i j : Fin 5, ContDiffOn ℝ ∞ (fun w => hEndMat S (swapPlanes w) i j) (endDomain R0) :=
        fun i j => (hh_sm i j).comp swapPlanes.contDiff.contDiffOn
          (fun w hw => by show R0 < spatialRadius (swapPlanes w); rw [spatialRadius_swapPlanes]; exact hw)
      exact divP2_harmonic_quad_zero (hsm_sw 3 3) (hsm_sw 3 4) (hsm_sw 4 4) hsw0 h3 h4)
  have hMt_sm : ∀ r : Fin 3, ∀ a : Fin 2, ContDiffOn ℝ ∞ (fun x => Mtilde1 S x r a) (endDomain R_inv) := fun r a => by
    fin_cases r <;> fin_cases a
    · exact hMt00.1.mono (endDomain_subset_endDomain hR_ge2)
    · exact hMt01.1.mono (endDomain_subset_endDomain hR_ge2)
    · exact hMt10.1.mono (endDomain_subset_endDomain hR_ge22)
    · exact hMt11.1.mono (endDomain_subset_endDomain hR_ge22)
    · exact hMt20.1.mono (endDomain_subset_endDomain hR_ge22)
    · exact hMt21.1.mono (endDomain_subset_endDomain hR_ge22)
  have hMt_dec0 : ∀ a : Fin 2, SmoothAsymptoticDecay (α + 1) R_inv (fun x => Mtilde1 S x 0 a) := fun a => by
    fin_cases a
    · change SmoothAsymptoticDecay (α + 1) R_inv (divP2 (M_end S 0 0))
      exact smoothAsymptoticDecay_restrict hR_ge2 (by simpa [show α - 1 + 2 = α + 1 by ring] using hMt00.2)
    · change SmoothAsymptoticDecay (α + 1) R_inv (divQ2 (M_end S 0 1))
      exact smoothAsymptoticDecay_restrict hR_ge2 (by simpa [show α - 1 + 2 = α + 1 by ring] using hMt01.2)
  have hMt_dec1 : ∀ a : Fin 2, SmoothAsymptoticDecay (α + 2) R_inv (fun x => Mtilde1 S x 1 a) := fun a => by
    fin_cases a
    · change SmoothAsymptoticDecay (α + 2) R_inv (divP2 (divP2 (M_end S 1 0)))
      exact smoothAsymptoticDecay_restrict hR_ge22 (by simpa [show α - 2 + 2 + 2 = α + 2 by ring] using hMt10.2)
    · change SmoothAsymptoticDecay (α + 2) R_inv (divP2 (divQ2 (M_end S 1 1)))
      exact smoothAsymptoticDecay_restrict hR_ge22 (by simpa [show α - 2 + 2 + 2 = α + 2 by ring] using hMt11.2)
  have hMt_dec2 : ∀ a : Fin 2, SmoothAsymptoticDecay (α + 2) R_inv (fun x => Mtilde1 S x 2 a) := fun a => by
    fin_cases a
    · change SmoothAsymptoticDecay (α + 2) R_inv (divQ2 (divP2 (M_end S 2 0)))
      exact smoothAsymptoticDecay_restrict hR_ge22 (by simpa [show α - 2 + 2 + 2 = α + 2 by ring] using hMt20.2)
    · change SmoothAsymptoticDecay (α + 2) R_inv (divQ2 (divQ2 (M_end S 2 1)))
      exact smoothAsymptoticDecay_restrict hR_ge22 (by simpa [show α - 2 + 2 + 2 = α + 2 by ring] using hMt21.2)
  have hMt_t : ∀ t, ∀ x ∈ endDomain R_inv, Mtilde1 S (timeShift5 t x) = Mtilde1 S x := fun t x hx => by
    have hx0 : x ∈ endDomain R0 := endDomain_subset_endDomain (by linarith) hx
    have hx2 : x ∈ endDomain (2 * R0) := endDomain_subset_endDomain hR_ge2 hx
    ext r a; fin_cases r <;> fin_cases a
    · exact divP2_timeShift5 (fun s' y hy => M_end_timeShift5 S 0 0 s' (hsub0 hy)) t hx0
    · exact divQ2_timeShift5 (fun s' y hy => M_end_timeShift5 S 0 1 s' (hsub0 hy)) t hx0
    · exact divP2_timeShift5 (fun s' y hy => divP2_timeShift5 (fun s'' z hz => M_end_timeShift5 S 1 0 s'' (hsub0 hz)) s' (endDomain_subset_endDomain (by linarith) hy)) t hx2
    · exact divP2_timeShift5 (fun s' y hy => divQ2_timeShift5 (fun s'' z hz => M_end_timeShift5 S 1 1 s'' (hsub0 hz)) s' (endDomain_subset_endDomain (by linarith) hy)) t hx2
    · exact divQ2_timeShift5 (fun s' y hy => divP2_timeShift5 (fun s'' z hz => M_end_timeShift5 S 2 0 s'' (hsub0 hz)) s' (endDomain_subset_endDomain (by linarith) hy)) t hx2
    · exact divQ2_timeShift5 (fun s' y hy => divQ2_timeShift5 (fun s'' z hz => M_end_timeShift5 S 2 1 s'' (hsub0 hz)) s' (endDomain_subset_endDomain (by linarith) hy)) t hx2
  have hMt_ax : ∀ θ₁ θ₂, ∀ x ∈ endDomain R_inv, Mtilde1 S (axialRot5 θ₁ θ₂ x) = Mtilde1 S x := fun θ₁ θ₂ x hx => by
    have hx0 : x ∈ endDomain R0 := endDomain_subset_endDomain (by linarith) hx
    have hx2 : x ∈ endDomain (2 * R0) := endDomain_subset_endDomain hR_ge2 hx
    ext r a; fin_cases r <;> fin_cases a
    · exact divP2_axialRot5 (M_end_smooth S 0 0) (fun a b y hy => M_end_axialRot5 S 0 0 a b (hsub0 hy)) θ₁ θ₂ hx0
    · exact divQ2_axialRot5 (M_end_smooth S 0 1) (fun a b y hy => M_end_axialRot5 S 0 1 a b (hsub0 hy)) θ₁ θ₂ hx0
    · exact divP2_axialRot5 hM10_1.1 (fun a b y hy => divP2_axialRot5 (M_end_smooth S 1 0) (fun c d z hz => M_end_axialRot5 S 1 0 c d (hsub0 hz)) a b (endDomain_subset_endDomain (by linarith) hy)) θ₁ θ₂ hx2
    · exact divP2_axialRot5 hM11_1.1 (fun a b y hy => divQ2_axialRot5 (M_end_smooth S 1 1) (fun c d z hz => M_end_axialRot5 S 1 1 c d (hsub0 hz)) a b (endDomain_subset_endDomain (by linarith) hy)) θ₁ θ₂ hx2
    · exact divQ2_axialRot5 hM20_1.1 (fun a b y hy => divP2_axialRot5 (M_end_smooth S 2 0) (fun c d z hz => M_end_axialRot5 S 2 0 c d (hsub0 hz)) a b (endDomain_subset_endDomain (by linarith) hy)) θ₁ θ₂ hx2
    · exact divQ2_axialRot5 hM21_1.1 (fun a b y hy => divQ2_axialRot5 (M_end_smooth S 2 1) (fun c d z hz => M_end_axialRot5 S 2 1 c d (hsub0 hz)) a b (endDomain_subset_endDomain (by linarith) hy)) θ₁ θ₂ hx2
  exact ⟨hMt_sm, hMt_dec0, hMt_dec1, hMt_dec2, hMt_t, hMt_ax⟩

/-- Decay and smoothness package for `Gtilde1`, `Mtilde1`, `A_end`, and `omegaComp` on an outer
domain `endDomain R_inv` (`R_inv ≥ 4 * R0End S`) where `det (Gtilde1 S x) ≤ -1/2 < 0`. -/
theorem exists_R_inv_omega_data (S : SmoothVacuumBlackHoleExterior) :
    ∃ R_inv : ℝ, 4 * R0End S ≤ R_inv ∧
      (∀ x ∈ endDomain R_inv, (Gtilde1 S x).det ≤ -(1 / 2 : ℝ)) ∧
      (∀ r a, ContDiffOn ℝ ∞ (fun x => A_end S x r a) (endDomain R_inv)) ∧
      (∀ r a t, ∀ x ∈ endDomain R_inv, A_end S (timeShift5 t x) r a = A_end S x r a) ∧
      (∀ r a θ₁ θ₂, ∀ x ∈ endDomain R_inv, A_end S (axialRot5 θ₁ θ₂ x) r a = A_end S x r a) ∧
      (∀ i : Fin 5, SmoothAsymptoticDecay S.α_decay R_inv (omegaComp S 0 i)) ∧
      (∀ i : Fin 5, SmoothAsymptoticDecay (S.α_decay + 1) R_inv (omegaComp S 1 i)) ∧
      (∀ i : Fin 5, SmoothAsymptoticDecay (S.α_decay + 1) R_inv (omegaComp S 2 i)) ∧
      (∀ r i, ContDiffOn ℝ ∞ (omegaComp S r i) (endDomain R_inv)) := by
  obtain ⟨R_inv, hR_ge4, hdet_neg_half, hdet_inv_sm, hdet_inv_dec, hGt_sm', hGt_dec0,
    hGt10_dec, hGt12_dec, hGt20_dec, hGt21_dec, hGt_t, hGt_ax⟩ := gtilde1_smooth_decay_det S
  obtain ⟨hMt_sm, hMt_dec0, hMt_dec1, hMt_dec2, hMt_t, hMt_ax⟩ := mtilde1_smooth_decay_inv S hR_ge4
  have hR0_ge1 : 1 ≤ R0End S := R0End_ge_one S
  have hR_ge1 : 1 ≤ R_inv := by linarith
  have hα2 : 2 ≤ S.α_decay := S.α_decay_ge
  let α := S.α_decay
  have hadj_sm : ∀ r s : Fin 3, ContDiffOn ℝ ∞ (fun x => adj3 (Gtilde1 S x) r s) (endDomain R_inv) := fun r s => by
    fin_cases r <;> fin_cases s <;> dsimp only [adj3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    · exact ((hGt_sm' 1 1).mul (hGt_sm' 2 2)).sub ((hGt_sm' 1 2).mul (hGt_sm' 2 1))
    · exact (((hGt_sm' 0 1).mul (hGt_sm' 2 2)).sub ((hGt_sm' 0 2).mul (hGt_sm' 2 1))).neg
    · exact ((hGt_sm' 0 1).mul (hGt_sm' 1 2)).sub ((hGt_sm' 0 2).mul (hGt_sm' 1 1))
    · exact (((hGt_sm' 1 0).mul (hGt_sm' 2 2)).sub ((hGt_sm' 1 2).mul (hGt_sm' 2 0))).neg
    · exact ((hGt_sm' 0 0).mul (hGt_sm' 2 2)).sub ((hGt_sm' 0 2).mul (hGt_sm' 2 0))
    · exact (((hGt_sm' 0 0).mul (hGt_sm' 1 2)).sub ((hGt_sm' 0 2).mul (hGt_sm' 1 0))).neg
    · exact ((hGt_sm' 1 0).mul (hGt_sm' 2 1)).sub ((hGt_sm' 1 1).mul (hGt_sm' 2 0))
    · exact (((hGt_sm' 0 0).mul (hGt_sm' 2 1)).sub ((hGt_sm' 0 1).mul (hGt_sm' 2 0))).neg
    · exact ((hGt_sm' 0 0).mul (hGt_sm' 1 1)).sub ((hGt_sm' 0 1).mul (hGt_sm' 1 0))
  have hadj_dec0 : ∀ r s : Fin 3, SmoothAsymptoticDecay 0 R_inv (fun x => adj3 (Gtilde1 S x) r s) := fun r s => by
    have hmul0 : ∀ a b c d : Fin 3, SmoothAsymptoticDecay 0 R_inv (fun x => Gtilde1 S x a b * Gtilde1 S x c d) :=
      fun a b c d => by simpa using smoothAsymptoticDecay_mul (by linarith) (hGt_dec0 a b) (hGt_dec0 c d) (hGt_sm' a b) (hGt_sm' c d)
    fin_cases r <;> fin_cases s <;> dsimp only [adj3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    · exact smoothAsymptoticDecay_sub (hmul0 1 1 2 2) (hmul0 1 2 2 1) ((hGt_sm' 1 1).mul (hGt_sm' 2 2)) ((hGt_sm' 1 2).mul (hGt_sm' 2 1))
    · exact smoothAsymptoticDecay_neg (smoothAsymptoticDecay_sub (hmul0 0 1 2 2) (hmul0 0 2 2 1) ((hGt_sm' 0 1).mul (hGt_sm' 2 2)) ((hGt_sm' 0 2).mul (hGt_sm' 2 1))) (((hGt_sm' 0 1).mul (hGt_sm' 2 2)).sub ((hGt_sm' 0 2).mul (hGt_sm' 2 1)))
    · exact smoothAsymptoticDecay_sub (hmul0 0 1 1 2) (hmul0 0 2 1 1) ((hGt_sm' 0 1).mul (hGt_sm' 1 2)) ((hGt_sm' 0 2).mul (hGt_sm' 1 1))
    · exact smoothAsymptoticDecay_neg (smoothAsymptoticDecay_sub (hmul0 1 0 2 2) (hmul0 1 2 2 0) ((hGt_sm' 1 0).mul (hGt_sm' 2 2)) ((hGt_sm' 1 2).mul (hGt_sm' 2 0))) (((hGt_sm' 1 0).mul (hGt_sm' 2 2)).sub ((hGt_sm' 1 2).mul (hGt_sm' 2 0)))
    · exact smoothAsymptoticDecay_sub (hmul0 0 0 2 2) (hmul0 0 2 2 0) ((hGt_sm' 0 0).mul (hGt_sm' 2 2)) ((hGt_sm' 0 2).mul (hGt_sm' 2 0))
    · exact smoothAsymptoticDecay_neg (smoothAsymptoticDecay_sub (hmul0 0 0 1 2) (hmul0 0 2 1 0) ((hGt_sm' 0 0).mul (hGt_sm' 1 2)) ((hGt_sm' 0 2).mul (hGt_sm' 1 0))) (((hGt_sm' 0 0).mul (hGt_sm' 1 2)).sub ((hGt_sm' 0 2).mul (hGt_sm' 1 0)))
    · exact smoothAsymptoticDecay_sub (hmul0 1 0 2 1) (hmul0 1 1 2 0) ((hGt_sm' 1 0).mul (hGt_sm' 2 1)) ((hGt_sm' 1 1).mul (hGt_sm' 2 0))
    · exact smoothAsymptoticDecay_neg (smoothAsymptoticDecay_sub (hmul0 0 0 2 1) (hmul0 0 1 2 0) ((hGt_sm' 0 0).mul (hGt_sm' 2 1)) ((hGt_sm' 0 1).mul (hGt_sm' 2 0))) (((hGt_sm' 0 0).mul (hGt_sm' 2 1)).sub ((hGt_sm' 0 1).mul (hGt_sm' 2 0)))
    · exact smoothAsymptoticDecay_sub (hmul0 0 0 1 1) (hmul0 0 1 1 0) ((hGt_sm' 0 0).mul (hGt_sm' 1 1)) ((hGt_sm' 0 1).mul (hGt_sm' 1 0))
  have hadj10_dec : SmoothAsymptoticDecay (α + 1) R_inv (fun x => adj3 (Gtilde1 S x) 1 0) := by
    dsimp only [adj3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have h1 := smoothAsymptoticDecay_mul (by linarith) hGt10_dec (hGt_dec0 2 2) (hGt_sm' 1 0) (hGt_sm' 2 2)
    have h2 := smoothAsymptoticDecay_mono (by linarith : α + 1 ≤ α + (α + 1)) hR_ge1
      (smoothAsymptoticDecay_mul (by linarith) hGt12_dec hGt20_dec (hGt_sm' 1 2) (hGt_sm' 2 0))
    exact smoothAsymptoticDecay_neg
      (smoothAsymptoticDecay_sub (by simpa using h1) h2 ((hGt_sm' 1 0).mul (hGt_sm' 2 2)) ((hGt_sm' 1 2).mul (hGt_sm' 2 0)))
      (((hGt_sm' 1 0).mul (hGt_sm' 2 2)).sub ((hGt_sm' 1 2).mul (hGt_sm' 2 0)))
  have hadj20_dec : SmoothAsymptoticDecay (α + 1) R_inv (fun x => adj3 (Gtilde1 S x) 2 0) := by
    dsimp only [adj3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have h1 := smoothAsymptoticDecay_mono (by linarith : α + 1 ≤ (α + 1) + α) hR_ge1
      (smoothAsymptoticDecay_mul (by linarith) hGt10_dec hGt21_dec (hGt_sm' 1 0) (hGt_sm' 2 1))
    have h2 := smoothAsymptoticDecay_mul (by linarith) (hGt_dec0 1 1) hGt20_dec (hGt_sm' 1 1) (hGt_sm' 2 0)
    exact smoothAsymptoticDecay_sub h1 (by simpa using h2) ((hGt_sm' 1 0).mul (hGt_sm' 2 1)) ((hGt_sm' 1 1).mul (hGt_sm' 2 0))
  have hA_sm : ∀ r a, ContDiffOn ℝ ∞ (fun x => A_end S x r a) (endDomain R_inv) := fun r a => by
    have heq : (fun x => A_end S x r a) = fun x =>
        (Gtilde1 S x).det⁻¹ * ∑ s : Fin 3, adj3 (Gtilde1 S x) r s * Mtilde1 S x s a := by
      ext x; simp [A_end, Matrix.mul_apply]
    rw [heq]
    exact hdet_inv_sm.mul (ContDiffOn.sum fun s _ => (hadj_sm r s).mul (hMt_sm s a))
  have hA0_dec : ∀ a, SmoothAsymptoticDecay (α + 1) R_inv (fun x => A_end S x 0 a) := fun a => by
    have heq : (fun x => A_end S x 0 a) = fun x =>
        (Gtilde1 S x).det⁻¹ * ∑ s : Fin 3, adj3 (Gtilde1 S x) 0 s * Mtilde1 S x s a := by
      ext x; simp [A_end, Matrix.mul_apply]
    rw [heq]
    have hsum_sm : ContDiffOn ℝ ∞ (fun x => ∑ s : Fin 3, adj3 (Gtilde1 S x) 0 s * Mtilde1 S x s a) (endDomain R_inv) :=
      ContDiffOn.sum fun s _ => (hadj_sm 0 s).mul (hMt_sm s a)
    have hsum_dec : SmoothAsymptoticDecay (α + 1) R_inv
        (fun x => ∑ s : Fin 3, adj3 (Gtilde1 S x) 0 s * Mtilde1 S x s a) := by
      refine smoothAsymptoticDecay_sum (by linarith) Finset.univ (fun s _ => ?_)
        (fun s _ => (hadj_sm 0 s).mul (hMt_sm s a))
      fin_cases s
      · simpa using smoothAsymptoticDecay_mul (by linarith) (hadj_dec0 0 0) (hMt_dec0 a) (hadj_sm 0 0) (hMt_sm 0 a)
      · have hm := smoothAsymptoticDecay_mul (by linarith) (hadj_dec0 0 1) (hMt_dec1 a) (hadj_sm 0 1) (hMt_sm 1 a)
        rw [zero_add] at hm
        exact smoothAsymptoticDecay_mono (by linarith) hR_ge1 hm
      · have hm := smoothAsymptoticDecay_mul (by linarith) (hadj_dec0 0 2) (hMt_dec2 a) (hadj_sm 0 2) (hMt_sm 2 a)
        rw [zero_add] at hm
        exact smoothAsymptoticDecay_mono (by linarith) hR_ge1 hm
    simpa using smoothAsymptoticDecay_mul (by linarith) hdet_inv_dec hsum_dec hdet_inv_sm hsum_sm
  have hA1_dec : ∀ a, SmoothAsymptoticDecay (α + 2) R_inv (fun x => A_end S x 1 a) := fun a => by
    have heq : (fun x => A_end S x 1 a) = fun x =>
        (Gtilde1 S x).det⁻¹ * ∑ s : Fin 3, adj3 (Gtilde1 S x) 1 s * Mtilde1 S x s a := by
      ext x; simp [A_end, Matrix.mul_apply]
    rw [heq]
    have hsum_sm : ContDiffOn ℝ ∞ (fun x => ∑ s : Fin 3, adj3 (Gtilde1 S x) 1 s * Mtilde1 S x s a) (endDomain R_inv) :=
      ContDiffOn.sum fun s _ => (hadj_sm 1 s).mul (hMt_sm s a)
    have hsum_dec : SmoothAsymptoticDecay (α + 2) R_inv
        (fun x => ∑ s : Fin 3, adj3 (Gtilde1 S x) 1 s * Mtilde1 S x s a) := by
      refine smoothAsymptoticDecay_sum (by linarith) Finset.univ (fun s _ => ?_)
        (fun s _ => (hadj_sm 1 s).mul (hMt_sm s a))
      fin_cases s
      · exact smoothAsymptoticDecay_mono (by linarith : α + 2 ≤ (α + 1) + (α + 1)) hR_ge1
          (smoothAsymptoticDecay_mul (by linarith) hadj10_dec (hMt_dec0 a) (hadj_sm 1 0) (hMt_sm 0 a))
      · simpa using smoothAsymptoticDecay_mul (by linarith) (hadj_dec0 1 1) (hMt_dec1 a) (hadj_sm 1 1) (hMt_sm 1 a)
      · simpa using smoothAsymptoticDecay_mul (by linarith) (hadj_dec0 1 2) (hMt_dec2 a) (hadj_sm 1 2) (hMt_sm 2 a)
    simpa using smoothAsymptoticDecay_mul (by linarith) hdet_inv_dec hsum_dec hdet_inv_sm hsum_sm
  have hA2_dec : ∀ a, SmoothAsymptoticDecay (α + 2) R_inv (fun x => A_end S x 2 a) := fun a => by
    have heq : (fun x => A_end S x 2 a) = fun x =>
        (Gtilde1 S x).det⁻¹ * ∑ s : Fin 3, adj3 (Gtilde1 S x) 2 s * Mtilde1 S x s a := by
      ext x; simp [A_end, Matrix.mul_apply]
    rw [heq]
    have hsum_sm : ContDiffOn ℝ ∞ (fun x => ∑ s : Fin 3, adj3 (Gtilde1 S x) 2 s * Mtilde1 S x s a) (endDomain R_inv) :=
      ContDiffOn.sum fun s _ => (hadj_sm 2 s).mul (hMt_sm s a)
    have hsum_dec : SmoothAsymptoticDecay (α + 2) R_inv
        (fun x => ∑ s : Fin 3, adj3 (Gtilde1 S x) 2 s * Mtilde1 S x s a) := by
      refine smoothAsymptoticDecay_sum (by linarith) Finset.univ (fun s _ => ?_)
        (fun s _ => (hadj_sm 2 s).mul (hMt_sm s a))
      fin_cases s
      · exact smoothAsymptoticDecay_mono (by linarith : α + 2 ≤ (α + 1) + (α + 1)) hR_ge1
          (smoothAsymptoticDecay_mul (by linarith) hadj20_dec (hMt_dec0 a) (hadj_sm 2 0) (hMt_sm 0 a))
      · simpa using smoothAsymptoticDecay_mul (by linarith) (hadj_dec0 2 1) (hMt_dec1 a) (hadj_sm 2 1) (hMt_sm 1 a)
      · simpa using smoothAsymptoticDecay_mul (by linarith) (hadj_dec0 2 2) (hMt_dec2 a) (hadj_sm 2 2) (hMt_sm 2 a)
    simpa using smoothAsymptoticDecay_mul (by linarith) hdet_inv_dec hsum_dec hdet_inv_sm hsum_sm
  have hA_t : ∀ r a t, ∀ x ∈ endDomain R_inv, A_end S (timeShift5 t x) r a = A_end S x r a :=
    fun r a t x hx => by unfold A_end; rw [hGt_t t x hx, hMt_t t x hx]
  have hA_ax : ∀ r a θ₁ θ₂, ∀ x ∈ endDomain R_inv, A_end S (axialRot5 θ₁ θ₂ x) r a = A_end S x r a :=
    fun r a θ₁ θ₂ x hx => by unfold A_end; rw [hGt_ax θ₁ θ₂ x hx, hMt_ax θ₁ θ₂ x hx]
  have hx_sm' : ∀ i : Fin 5, ContDiffOn ℝ ∞ (fun x : Coord5 => x i) (endDomain R_inv) :=
    fun i => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 => ℝ) i).contDiff.contDiffOn
  have hx_dec' : ∀ i : Fin 5, i ≠ 0 → SmoothAsymptoticDecay (-1) R_inv (fun x : Coord5 => x i) :=
    fun i hi => smoothAsymptoticDecay_spatial_coord (by linarith) i hi
  have hom_sm : ∀ r i, ContDiffOn ℝ ∞ (omegaComp S r i) (endDomain R_inv) := fun r i => by
    fin_cases i
    · exact contDiffOn_const
    · exact (hx_sm' 1).mul (hA_sm r 0)
    · exact (hx_sm' 2).mul (hA_sm r 0)
    · exact (hx_sm' 3).mul (hA_sm r 1)
    · exact (hx_sm' 4).mul (hA_sm r 1)
  have hom0_dec : ∀ i : Fin 5, SmoothAsymptoticDecay α R_inv (omegaComp S 0 i) := fun i => by
    fin_cases i
    · exact smoothAsymptoticDecay_zero α R_inv (by linarith)
    · change SmoothAsymptoticDecay α R_inv (fun x => x 1 * A_end S x 0 0)
      simpa [show (-1 : ℝ) + (α + 1) = α by ring] using
        smoothAsymptoticDecay_mul (by linarith) (hx_dec' 1 (by decide)) (hA0_dec 0) (hx_sm' 1) (hA_sm 0 0)
    · change SmoothAsymptoticDecay α R_inv (fun x => x 2 * A_end S x 0 0)
      simpa [show (-1 : ℝ) + (α + 1) = α by ring] using
        smoothAsymptoticDecay_mul (by linarith) (hx_dec' 2 (by decide)) (hA0_dec 0) (hx_sm' 2) (hA_sm 0 0)
    · change SmoothAsymptoticDecay α R_inv (fun x => x 3 * A_end S x 0 1)
      simpa [show (-1 : ℝ) + (α + 1) = α by ring] using
        smoothAsymptoticDecay_mul (by linarith) (hx_dec' 3 (by decide)) (hA0_dec 1) (hx_sm' 3) (hA_sm 0 1)
    · change SmoothAsymptoticDecay α R_inv (fun x => x 4 * A_end S x 0 1)
      simpa [show (-1 : ℝ) + (α + 1) = α by ring] using
        smoothAsymptoticDecay_mul (by linarith) (hx_dec' 4 (by decide)) (hA0_dec 1) (hx_sm' 4) (hA_sm 0 1)
  have hom1_dec : ∀ i : Fin 5, SmoothAsymptoticDecay (α + 1) R_inv (omegaComp S 1 i) := fun i => by
    fin_cases i
    · exact smoothAsymptoticDecay_zero (α + 1) R_inv (by linarith)
    · change SmoothAsymptoticDecay (α + 1) R_inv (fun x => x 1 * A_end S x 1 0)
      simpa [show (-1 : ℝ) + (α + 2) = α + 1 by ring] using
        smoothAsymptoticDecay_mul (by linarith) (hx_dec' 1 (by decide)) (hA1_dec 0) (hx_sm' 1) (hA_sm 1 0)
    · change SmoothAsymptoticDecay (α + 1) R_inv (fun x => x 2 * A_end S x 1 0)
      simpa [show (-1 : ℝ) + (α + 2) = α + 1 by ring] using
        smoothAsymptoticDecay_mul (by linarith) (hx_dec' 2 (by decide)) (hA1_dec 0) (hx_sm' 2) (hA_sm 1 0)
    · change SmoothAsymptoticDecay (α + 1) R_inv (fun x => x 3 * A_end S x 1 1)
      simpa [show (-1 : ℝ) + (α + 2) = α + 1 by ring] using
        smoothAsymptoticDecay_mul (by linarith) (hx_dec' 3 (by decide)) (hA1_dec 1) (hx_sm' 3) (hA_sm 1 1)
    · change SmoothAsymptoticDecay (α + 1) R_inv (fun x => x 4 * A_end S x 1 1)
      simpa [show (-1 : ℝ) + (α + 2) = α + 1 by ring] using
        smoothAsymptoticDecay_mul (by linarith) (hx_dec' 4 (by decide)) (hA1_dec 1) (hx_sm' 4) (hA_sm 1 1)
  have hom2_dec : ∀ i : Fin 5, SmoothAsymptoticDecay (α + 1) R_inv (omegaComp S 2 i) := fun i => by
    fin_cases i
    · exact smoothAsymptoticDecay_zero (α + 1) R_inv (by linarith)
    · change SmoothAsymptoticDecay (α + 1) R_inv (fun x => x 1 * A_end S x 2 0)
      simpa [show (-1 : ℝ) + (α + 2) = α + 1 by ring] using
        smoothAsymptoticDecay_mul (by linarith) (hx_dec' 1 (by decide)) (hA2_dec 0) (hx_sm' 1) (hA_sm 2 0)
    · change SmoothAsymptoticDecay (α + 1) R_inv (fun x => x 2 * A_end S x 2 0)
      simpa [show (-1 : ℝ) + (α + 2) = α + 1 by ring] using
        smoothAsymptoticDecay_mul (by linarith) (hx_dec' 2 (by decide)) (hA2_dec 0) (hx_sm' 2) (hA_sm 2 0)
    · change SmoothAsymptoticDecay (α + 1) R_inv (fun x => x 3 * A_end S x 2 1)
      simpa [show (-1 : ℝ) + (α + 2) = α + 1 by ring] using
        smoothAsymptoticDecay_mul (by linarith) (hx_dec' 3 (by decide)) (hA2_dec 1) (hx_sm' 3) (hA_sm 2 1)
    · change SmoothAsymptoticDecay (α + 1) R_inv (fun x => x 4 * A_end S x 2 1)
      simpa [show (-1 : ℝ) + (α + 2) = α + 1 by ring] using
        smoothAsymptoticDecay_mul (by linarith) (hx_dec' 4 (by decide)) (hA2_dec 1) (hx_sm' 4) (hA_sm 2 1)
  exact ⟨R_inv, hR_ge4, hdet_neg_half, hA_sm, hA_t, hA_ax, hom0_dec, hom1_dec, hom2_dec, hom_sm⟩

/-- **Closedness of `omegaComp S r` on `endDomain R_inv`:**
`fderiv (omegaComp S r j) x e_i = fderiv (omegaComp S r i) x e_j` and
`fderiv (omegaComp S r j) x e_0 = 0` for all `x ∈ endDomain R_inv`, `r : Fin 3`, `i j : Fin 5`. -/
theorem omegaComp_closed (S : SmoothVacuumBlackHoleExterior) {R_inv : ℝ}
    (hR_ge : 4 * R0End S ≤ R_inv)
    (hdet : ∀ x ∈ endDomain R_inv, (Gtilde1 S x).det ≤ -(1 / 2 : ℝ))
    (hA_sm : ∀ r a, ContDiffOn ℝ ∞ (fun x => A_end S x r a) (endDomain R_inv))
    (hA_t : ∀ r a t, ∀ x ∈ endDomain R_inv, A_end S (timeShift5 t x) r a = A_end S x r a)
    (hA_ax : ∀ r a θ₁ θ₂, ∀ x ∈ endDomain R_inv, A_end S (axialRot5 θ₁ θ₂ x) r a = A_end S x r a)
    (r : Fin 3) {x : Coord5} (hx : x ∈ endDomain R_inv) :
    (∀ j : Fin 5, fderiv ℝ (omegaComp S r j) x (Pi.single 0 1) = 0) ∧
    (∀ i j : Fin 5, fderiv ℝ (omegaComp S r j) x (Pi.single i 1) =
      fderiv ℝ (omegaComp S r i) x (Pi.single j 1)) := by
  have hR_pos : 0 < R_inv := lt_of_lt_of_le (by linarith [R0End_pos S]) hR_ge
  -- Helper 1: directional derivative identities for any smooth `timeShift5`- and `axialRot5`-invariant `F`
  have hinv_deriv : ∀ {F : Coord5 → ℝ},
      ContDiffOn ℝ ∞ F (endDomain R_inv) →
      (∀ t y, y ∈ endDomain R_inv → F (timeShift5 t y) = F y) →
      (∀ θ₁ θ₂ y, y ∈ endDomain R_inv → F (axialRot5 θ₁ θ₂ y) = F y) →
      ∀ y ∈ endDomain R_inv,
        fderiv ℝ F y (Pi.single 0 1) = 0 ∧
        -y 2 * fderiv ℝ F y (Pi.single 1 1) + y 1 * fderiv ℝ F y (Pi.single 2 1) = 0 ∧
        -y 4 * fderiv ℝ F y (Pi.single 3 1) + y 3 * fderiv ℝ F y (Pi.single 4 1) = 0 := by
    intro F hF_sm hF_t hF_ax y hy
    have hd : DifferentiableAt ℝ F y :=
      (hF_sm.contDiffAt ((isOpen_endDomain R_inv).mem_nhds hy)).differentiableAt (by simp)
    refine ⟨?_, ?_, ?_⟩
    · have hconst : (fun t : ℝ => F (timeShift5 t y)) = fun _ => F y := funext fun t => hF_t t y hy
      have hγ : HasDerivAt (fun t : ℝ => timeShift5 t y) (Pi.single 0 1) 0 := by
        rw [hasDerivAt_pi]; intro i; fin_cases i <;> simp [timeShift5]
        · simpa using (hasDerivAt_const (0 : ℝ) (y 0)).fun_add (hasDerivAt_id' (0 : ℝ))
        · exact hasDerivAt_const (0 : ℝ) (y 1)
        · exact hasDerivAt_const (0 : ℝ) (y 2)
        · exact hasDerivAt_const (0 : ℝ) (y 3)
        · exact hasDerivAt_const (0 : ℝ) (y 4)
      have h0 : timeShift5 0 y = y := by ext i; fin_cases i <;> simp [timeShift5]
      have h1 := (by rw [h0]; exact hd.hasFDerivAt : HasFDerivAt F (fderiv ℝ F y) (timeShift5 0 y)).comp_hasDerivAt 0 hγ
      change HasDerivAt (fun t : ℝ => F (timeShift5 t y)) _ 0 at h1
      rw [hconst] at h1
      exact h1.unique (hasDerivAt_const (0 : ℝ) (F y))
    · have hconst : (fun θ : ℝ => F (axialRot5 θ 0 y)) = fun _ => F y := funext fun θ => hF_ax θ 0 y hy
      have hγ : HasDerivAt (fun θ : ℝ => axialRot5 θ 0 y) (Kcoord 1 y) 0 := by
        rw [hasDerivAt_pi]; intro i; fin_cases i
        · exact hasDerivAt_const (0 : ℝ) (y 0)
        · simpa [axialRot5, Kcoord] using ((Real.hasDerivAt_cos 0).mul_const (y 1)).fun_sub ((Real.hasDerivAt_sin 0).mul_const (y 2))
        · simpa [axialRot5, Kcoord] using ((Real.hasDerivAt_sin 0).mul_const (y 1)).fun_add ((Real.hasDerivAt_cos 0).mul_const (y 2))
        · simpa [axialRot5, Kcoord] using hasDerivAt_const (0 : ℝ) (y 3)
        · simpa [axialRot5, Kcoord] using hasDerivAt_const (0 : ℝ) (y 4)
      have h1 := (by rw [axialRot5_zero]; exact hd.hasFDerivAt : HasFDerivAt F (fderiv ℝ F y) (axialRot5 0 0 y)).comp_hasDerivAt 0 hγ
      change HasDerivAt (fun θ : ℝ => F (axialRot5 θ 0 y)) _ 0 at h1
      rw [hconst] at h1
      have h0 := h1.unique (hasDerivAt_const (0 : ℝ) (F y))
      have hK1 : Kcoord 1 y = (-y 2) • Pi.single 1 1 + y 1 • Pi.single 2 1 := by
        ext i; fin_cases i <;> simp [Kcoord]
      rw [hK1, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at h0
      exact h0
    · have hconst : (fun θ : ℝ => F (axialRot5 0 θ y)) = fun _ => F y := funext fun θ => hF_ax 0 θ y hy
      have hγ : HasDerivAt (fun θ : ℝ => axialRot5 0 θ y) (Kcoord 2 y) 0 := by
        rw [hasDerivAt_pi]; intro i; fin_cases i
        · exact hasDerivAt_const (0 : ℝ) (y 0)
        · simpa [axialRot5, Kcoord] using hasDerivAt_const (0 : ℝ) (y 1)
        · simpa [axialRot5, Kcoord] using hasDerivAt_const (0 : ℝ) (y 2)
        · simpa [axialRot5, Kcoord] using ((Real.hasDerivAt_cos 0).mul_const (y 3)).fun_sub ((Real.hasDerivAt_sin 0).mul_const (y 4))
        · simpa [axialRot5, Kcoord] using ((Real.hasDerivAt_sin 0).mul_const (y 3)).fun_add ((Real.hasDerivAt_cos 0).mul_const (y 4))
      have h1 := (by rw [axialRot5_zero]; exact hd.hasFDerivAt : HasFDerivAt F (fderiv ℝ F y) (axialRot5 0 0 y)).comp_hasDerivAt 0 hγ
      change HasDerivAt (fun θ : ℝ => F (axialRot5 0 θ y)) _ 0 at h1
      rw [hconst] at h1
      have h0 := h1.unique (hasDerivAt_const (0 : ℝ) (F y))
      have hK2 : Kcoord 2 y = (-y 4) • Pi.single 3 1 + y 3 • Pi.single 4 1 := by
        ext i; fin_cases i <;> simp [Kcoord]
      rw [hK2, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at h0
      exact h0
  -- Helper 2: flatness on the positive quadrant `U = {(p, q₀) | 0 < p ∧ 0 < q₀ ∧ R_inv < √(p² + q₀²)}`
  -- via `circularity_flat_connection_of_regular_section`!
  have hquad_flat : ∀ p q₀ : ℝ, 0 < p → 0 < q₀ → R_inv < Real.sqrt (p ^ 2 + q₀ ^ 2) →
      let y : Coord5 := ![0, p, 0, q₀, 0]
      q₀ * fderiv ℝ (fun z => A_end S z r 1) y (Pi.single 1 1) =
        p * fderiv ℝ (fun z => A_end S z r 0) y (Pi.single 3 1) := by
    let U : Set Plane := {w : Plane | 0 < w.1 ∧ 0 < w.2 ∧ R_inv < Real.sqrt (w.1 ^ 2 + w.2 ^ 2)}
    have hU_open : IsOpen U :=
      (isOpen_lt continuous_const continuous_fst).inter
        ((isOpen_lt continuous_const continuous_snd).inter
          (isOpen_lt continuous_const (((continuous_fst.pow 2).add (continuous_snd.pow 2)).sqrt)))
    let secC : Plane → Coord5 := fun w => ![0, w.1, 0, w.2, 0]
    let σ : Plane → S.M := S.endChart ∘ secC
    have hsecC_mem : ∀ w ∈ U, secC w ∈ endDomain R_inv := fun w hw => by
      show R_inv < spatialRadius ![0, w.1, 0, w.2, 0]
      unfold spatialRadius; simpa using hw.2.2
    have hsecC_mem_end : ∀ w ∈ U, secC w ∈ endDomain S.R_end := fun w hw =>
      lt_of_le_of_lt (le_trans (R0End_ge_Rend S) (by linarith [R0End_pos S])) (hsecC_mem w hw)
    have hsecC_sm : ContDiff ℝ ∞ secC := by
      refine contDiff_pi.mpr fun i => ?_
      fin_cases i
      · exact contDiff_const
      · exact contDiff_fst
      · exact contDiff_const
      · exact contDiff_snd
      · exact contDiff_const
    have hσ_sm : ContMDiffOn 𝓘(ℝ, Plane) IC₅ ∞ σ U :=
      S.endChart_smooth.comp hsecC_sm.contMDiff.contMDiffOn (fun w hw => hsecC_mem_end w hw)
    have hσ_reg : ∀ w ∈ U, σ w ∈ regularExterior S := fun w hw => by
      refine ⟨endRegion_subset_exterior S ⟨secC w, hsecC_mem_end w hw, rfl⟩, fun c hc => ?_⟩
      have hK1 := mfderiv_endChart_Kcoord S (hsecC_mem_end w hw) 1
      have hK2 := mfderiv_endChart_Kcoord S (hsecC_mem_end w hw) 2
      let D : Coord5 →L[ℝ] TangentSpace IC₅ (S.endChart (secC w)) :=
        mfderiv 𝓘(ℝ, Coord5) IC₅ S.endChart (secC w)
      change c 0 • killingFieldM S 1 (S.endChart (secC w)) +
          c 1 • killingFieldM S 2 (S.endChart (secC w)) = 0 at hc
      rw [← hK1, ← hK2] at hc
      change c 0 • D (Kcoord 1 (secC w)) + c 1 • D (Kcoord 2 (secC w)) = 0 at hc
      rw [← map_smul, ← map_smul, ← map_add] at hc
      have h0 : c 0 • Kcoord 1 (secC w) + c 1 • Kcoord 2 (secC w) = 0 :=
        (mfderiv_endChart_bijective S (hsecC_mem_end w hw)).1 (hc.trans (map_zero _).symm)
      funext i; fin_cases i
      · have h2 := congrFun h0 2; simp [Kcoord, secC] at h2; exact h2.resolve_right hw.1.ne'
      · have h4 := congrFun h0 4; simp [Kcoord, secC] at h4; exact h4.resolve_right hw.2.1.ne'
    -- `invMap S σ v = S.endChart (pol v)` near `planeToSlot w`, and `fderiv pol (planeToSlot w)` is bijective!
    have hσ_bij : ∀ w ∈ U,
        Function.Bijective (mfderiv 𝓘(ℝ, Slot → ℝ) IC₅ (invMap S σ) (planeToSlot w)) := fun w hw => by
      let pol : (Slot → ℝ) → Coord5 := fun v =>
        timeShift5 (v (.inr 0)) (axialRot5 (v (.inr 1)) (v (.inr 2)) ![0, v (.inl 0), 0, v (.inl 1), 0])
      have hpol_at : pol (planeToSlot w) = secC w := by
        ext i; fin_cases i <;> simp [pol, planeToSlot, timeShift5, axialRot5, secC]
      have hev : invMap S σ =ᶠ[𝓝 (planeToSlot w)] (S.endChart ∘ pol) := by
        have hopen_v : IsOpen {v : Slot → ℝ | (v (.inl 0), v (.inl 1)) ∈ U} :=
          hU_open.preimage ((continuous_apply (.inl 0 : Slot)).prodMk (continuous_apply (.inl 1 : Slot)))
        filter_upwards [hopen_v.mem_nhds (by simpa [planeToSlot] using hw)] with v hv
        have hmem : secC (v (.inl 0), v (.inl 1)) ∈ endDomain S.R_end := hsecC_mem_end _ hv
        have hmem_ax : axialRot5 (v (.inr 1)) (v (.inr 2)) (secC (v (.inl 0), v (.inl 1))) ∈ endDomain S.R_end := by
          show S.R_end < spatialRadius _; rw [spatialRadius_axialRot5]; exact hmem
        simp only [Function.comp_apply, invMap, σ, pol]
        rw [S.endChart_station _ _ hmem_ax, S.endChart_axial _ _ _ hmem]
      -- Compute `HasFDerivAt pol L_pol (planeToSlot w)` explicitly!
      let L_pol : (Slot → ℝ) →L[ℝ] Coord5 :=
        ({ toFun := fun v => ![v (.inr 0), v (.inl 0), w.1 * v (.inr 1), v (.inl 1), w.2 * v (.inr 2)]
           map_add' := fun a b => by ext i; fin_cases i <;> simp <;> ring
           map_smul' := fun c a => by ext i; fin_cases i <;> simp <;> ring } : (Slot → ℝ) →ₗ[ℝ] Coord5).toContinuousLinearMap
      have hpol_fd : HasFDerivAt pol L_pol (planeToSlot w) := by
        have hL_pi : L_pol = ContinuousLinearMap.pi fun i =>
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 => ℝ) i).comp L_pol := by
          ext v i; rfl
        rw [hL_pi, hasFDerivAt_pi]; intro i
        have hp : ∀ s : Slot, HasFDerivAt (fun v : Slot → ℝ => v s)
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Slot => ℝ) s) (planeToSlot w) :=
          fun s => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Slot => ℝ) s).hasFDerivAt
        fin_cases i
        · change HasFDerivAt (fun v => pol v 0)
            ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 => ℝ) (0 : Fin 5)).comp L_pol) (planeToSlot w)
          have heq : (fun v => pol v 0) = fun v => v (.inr 0) := by
            ext v; simp [pol, timeShift5_apply, axialRot5]
          rw [heq]; exact hasFDerivAt_eq_fderiv (hp (.inr 0)) (by ext v; rfl)
        · change HasFDerivAt (fun v => pol v 1)
            ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 => ℝ) (1 : Fin 5)).comp L_pol) (planeToSlot w)
          have heq : (fun v => pol v 1) = fun v => Real.cos (v (.inr 1)) * v (.inl 0) := by
            ext v; simp [pol, timeShift5_apply, axialRot5]
          rw [heq]
          have hcos := (Real.hasDerivAt_cos (planeToSlot w (.inr 1))).comp_hasFDerivAt (planeToSlot w) (hp (.inr 1))
          exact hasFDerivAt_eq_fderiv (hcos.fun_mul (hp (.inl 0))) (by
            ext v; simp [planeToSlot, L_pol, Function.comp_apply])
        · change HasFDerivAt (fun v => pol v 2)
            ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 => ℝ) (2 : Fin 5)).comp L_pol) (planeToSlot w)
          have heq : (fun v => pol v 2) = fun v => Real.sin (v (.inr 1)) * v (.inl 0) := by
            ext v; simp [pol, timeShift5_apply, axialRot5]
          rw [heq]
          have hsin := (Real.hasDerivAt_sin (planeToSlot w (.inr 1))).comp_hasFDerivAt (planeToSlot w) (hp (.inr 1))
          exact hasFDerivAt_eq_fderiv (hsin.fun_mul (hp (.inl 0))) (by
            ext v; simp [planeToSlot, L_pol, Function.comp_apply])
        · change HasFDerivAt (fun v => pol v 3)
            ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 => ℝ) (3 : Fin 5)).comp L_pol) (planeToSlot w)
          have heq : (fun v => pol v 3) = fun v => Real.cos (v (.inr 2)) * v (.inl 1) := by
            ext v; simp [pol, timeShift5_apply, axialRot5]
          rw [heq]
          have hcos := (Real.hasDerivAt_cos (planeToSlot w (.inr 2))).comp_hasFDerivAt (planeToSlot w) (hp (.inr 2))
          exact hasFDerivAt_eq_fderiv (hcos.fun_mul (hp (.inl 1))) (by
            ext v; simp [planeToSlot, L_pol, Function.comp_apply])
        · change HasFDerivAt (fun v => pol v 4)
            ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 => ℝ) (4 : Fin 5)).comp L_pol) (planeToSlot w)
          have heq : (fun v => pol v 4) = fun v => Real.sin (v (.inr 2)) * v (.inl 1) := by
            ext v; simp [pol, timeShift5_apply, axialRot5]
          rw [heq]
          have hsin := (Real.hasDerivAt_sin (planeToSlot w (.inr 2))).comp_hasFDerivAt (planeToSlot w) (hp (.inr 2))
          exact hasFDerivAt_eq_fderiv (hsin.fun_mul (hp (.inl 1))) (by
            ext v; simp [planeToSlot, L_pol, Function.comp_apply])
      have hL_bij : Function.Bijective L_pol := by
        have hinj : Function.Injective L_pol := fun a b hab => by
          funext s; rcases s with α | k
          · fin_cases α
            · exact congrFun hab 1
            · exact congrFun hab 3
          · fin_cases k
            · exact congrFun hab 0
            · have h2 := congrFun hab 2; simp [L_pol] at h2; exact h2.resolve_right hw.1.ne'
            · have h4 := congrFun hab 4; simp [L_pol] at h4; exact h4.resolve_right hw.2.1.ne'
        have hfr : Module.finrank ℝ (Slot → ℝ) = Module.finrank ℝ Coord5 := by
          simp [Fintype.card_sum]
        exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := L_pol.toLinearMap) hfr).mp hinj⟩
      have hcomp := mfderiv_comp (planeToSlot w)
        ((S.endChart_smooth.contMDiffAt ((isOpen_endDomain S.R_end).mem_nhds
          (by rw [hpol_at]; exact hsecC_mem_end w hw))).mdifferentiableAt (by simp))
        hpol_fd.differentiableAt.mdifferentiableAt
      have hpt_eq : invMap S σ (planeToSlot w) = (S.endChart ∘ pol) (planeToSlot w) := hev.self_of_nhds
      have haux_bij : ∀ {q₁ q₂ : S.M} (_ : q₁ = q₂)
          (T : TangentSpace 𝓘(ℝ, Slot → ℝ) (planeToSlot w) →L[ℝ] TangentSpace IC₅ q₂),
          Function.Bijective T →
          Function.Bijective ((tangentSpaceCast IC₅ q₂ q₁).toContinuousLinearMap.comp T) := by
        rintro _ _ rfl T hT; exact hT
      rw [hev.mfderiv_eq]
      apply haux_bij hpt_eq
      rw [hcomp]
      have hbij_e : Function.Bijective (mfderiv 𝓘(ℝ, Coord5) IC₅ S.endChart (pol (planeToSlot w))) := by
        rw [hpol_at]; exact mfderiv_endChart_bijective S (hsecC_mem_end w hw)
      have hbij_pol : Function.Bijective (mfderiv 𝓘(ℝ, Slot → ℝ) 𝓘(ℝ, Coord5) pol (planeToSlot w)) := by
        rw [hpol_fd.hasMFDerivAt.mfderiv]; exact hL_bij
      exact hbij_e.comp hbij_pol
    -- Apply `circularity_flat_connection_of_regular_section` on `U`!
    have hcirc := circularity_flat_connection_of_regular_section S hU_open hσ_sm hσ_reg hσ_bij
    have hflat_U := hcirc.2.2.2.2.2
    -- Identify `conn w r 0 = w.1 * A_end S (secC w) r 0` and `conn w r 1 = w.2 * A_end S (secC w) r 1` for `w ∈ U`!
    have hconn_eq : ∀ w ∈ U, ∀ r' : Fin 3,
        (((S.killingGram (σ w))⁻¹ *
          Matrix.of fun k α => S.g.form (σ w) (killingFieldM S k (σ w))
            (mfderiv 𝓘(ℝ, Plane) IC₅ σ w (WeylBlackLens.dir α))) r' 0 = w.1 * A_end S (secC w) r' 0) ∧
        (((S.killingGram (σ w))⁻¹ *
          Matrix.of fun k α => S.g.form (σ w) (killingFieldM S k (σ w))
            (mfderiv 𝓘(ℝ, Plane) IC₅ σ w (WeylBlackLens.dir α))) r' 1 = w.2 * A_end S (secC w) r' 1) := by
      intro w hw r'
      let Gw : Matrix (Fin 3) (Fin 3) ℝ := S.killingGram (σ w)
      have hGw_det : Gw.det ≠ 0 :=
        (S.regular_orbit_gram (σ w) (hσ_reg w hw).1 (hσ_reg w hw).2).2.ne
      have hsecC_d0 : mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) secC w (WeylBlackLens.dir 0) =
          (Pi.single 1 (1 : ℝ) : Coord5) := by
        let L_s : Plane →L[ℝ] Coord5 :=
          ({ toFun := secC
             map_add' := fun a b => by ext i; fin_cases i <;> simp [secC]
             map_smul' := fun c a => by ext i; fin_cases i <;> simp [secC] } : Plane →ₗ[ℝ] Coord5).toContinuousLinearMap
        have hmfd : HasMFDerivAt 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) secC w L_s := L_s.hasFDerivAt.hasMFDerivAt
        rw [hmfd.mfderiv]
        change secC (WeylBlackLens.dir 0) = _
        ext i; fin_cases i <;> simp [secC, WeylBlackLens.dir]
      have hsecC_d1 : mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) secC w (WeylBlackLens.dir 1) =
          (Pi.single 3 (1 : ℝ) : Coord5) := by
        let L_s : Plane →L[ℝ] Coord5 :=
          ({ toFun := secC
             map_add' := fun a b => by ext i; fin_cases i <;> simp [secC]
             map_smul' := fun c a => by ext i; fin_cases i <;> simp [secC] } : Plane →ₗ[ℝ] Coord5).toContinuousLinearMap
        have hmfd : HasMFDerivAt 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) secC w L_s := L_s.hasFDerivAt.hasMFDerivAt
        rw [hmfd.mfderiv]
        change secC (WeylBlackLens.dir 1) = _
        ext i; fin_cases i <;> simp [secC, WeylBlackLens.dir]
      have hσ_d0 : mfderiv 𝓘(ℝ, Plane) IC₅ σ w (WeylBlackLens.dir 0) =
          mfderiv 𝓘(ℝ, Coord5) IC₅ S.endChart (secC w) (Pi.single 1 (1 : ℝ) : Coord5) := by
        have hmd_e : HasMFDerivAt 𝓘(ℝ, Coord5) IC₅ S.endChart (secC w)
            (mfderiv 𝓘(ℝ, Coord5) IC₅ S.endChart (secC w)) :=
          ((S.endChart_smooth.contMDiffAt ((isOpen_endDomain S.R_end).mem_nhds
            (hsecC_mem_end w hw))).mdifferentiableAt (by simp)).hasMFDerivAt
        have hmd_s : HasMFDerivAt 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) secC w
            (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) secC w) :=
          (hsecC_sm.contMDiff.mdifferentiable (by simp) w).hasMFDerivAt
        change mfderiv 𝓘(ℝ, Plane) IC₅ (S.endChart ∘ secC) w (WeylBlackLens.dir 0) = _
        rw [(hmd_e.comp w hmd_s).mfderiv]
        change mfderiv 𝓘(ℝ, Coord5) IC₅ S.endChart (secC w)
          (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) secC w (WeylBlackLens.dir 0)) = _
        rw [hsecC_d0]
      have hσ_d1 : mfderiv 𝓘(ℝ, Plane) IC₅ σ w (WeylBlackLens.dir 1) =
          mfderiv 𝓘(ℝ, Coord5) IC₅ S.endChart (secC w) (Pi.single 3 (1 : ℝ) : Coord5) := by
        have hmd_e : HasMFDerivAt 𝓘(ℝ, Coord5) IC₅ S.endChart (secC w)
            (mfderiv 𝓘(ℝ, Coord5) IC₅ S.endChart (secC w)) :=
          ((S.endChart_smooth.contMDiffAt ((isOpen_endDomain S.R_end).mem_nhds
            (hsecC_mem_end w hw))).mdifferentiableAt (by simp)).hasMFDerivAt
        have hmd_s : HasMFDerivAt 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) secC w
            (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) secC w) :=
          (hsecC_sm.contMDiff.mdifferentiable (by simp) w).hasMFDerivAt
        change mfderiv 𝓘(ℝ, Plane) IC₅ (S.endChart ∘ secC) w (WeylBlackLens.dir 1) = _
        rw [(hmd_e.comp w hmd_s).mfderiv]
        change mfderiv 𝓘(ℝ, Coord5) IC₅ S.endChart (secC w)
          (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) secC w (WeylBlackLens.dir 1)) = _
        rw [hsecC_d1]
      have hG_inv_mul : Gw⁻¹ * Gw = 1 := Matrix.nonsing_inv_mul Gw (isUnit_iff_ne_zero.mpr hGw_det)
      have hmix_eq : ∀ k : Fin 3,
          S.g.form (σ w) (killingFieldM S k (σ w)) (mfderiv 𝓘(ℝ, Plane) IC₅ σ w (WeylBlackLens.dir 0)) =
            ∑ s : Fin 3, Gw k s * (w.1 * A_end S (secC w) s 0) ∧
          S.g.form (σ w) (killingFieldM S k (σ w)) (mfderiv 𝓘(ℝ, Plane) IC₅ σ w (WeylBlackLens.dir 1)) =
            ∑ s : Fin 3, Gw k s * (w.2 * A_end S (secC w) s 1) := fun k => by
        have hGA := G_end_mul_A_end S (endDomain_subset_endDomain (by linarith [R0End_pos S]) (hsecC_mem w hw))
          (by linarith [hdet (secC w) (hsecC_mem w hw)]) k
        have hGw_k : ∀ s : Fin 3, Gw k s = G_end S k s (secC w) := fun s =>
          (G_end_eq_killingGram S (hsecC_mem_end w hw) k s).symm
        constructor
        · rw [hσ_d0]
          change S.g.form (S.endChart (secC w)) (killingFieldM S k (S.endChart (secC w)))
            (mfderiv 𝓘(ℝ, Coord5) IC₅ S.endChart (secC w) (Pi.single 1 1)) = _
          rw [← mfderiv_endChart_Kcoord S (hsecC_mem_end w hw) k]
          change gEnd S (secC w) (Kcoord k (secC w)) (Pi.single 1 1) = _
          have hR0 : Rcoord 0 (secC w) = w.1 • Pi.single 1 1 := by
            ext i; fin_cases i <;> simp [Rcoord, secC]
          have hM0 : w.1 * gEnd S (secC w) (Kcoord k (secC w)) (Pi.single 1 1) = M_end S k 0 (secC w) := by
            unfold M_end; rw [hR0, gEnd_smul_right]
          have hpSq : (secC w) 1 ^ 2 + (secC w) 2 ^ 2 = w.1 ^ 2 := by simp [secC]
          have hsum := hGA.1; rw [hpSq] at hsum
          apply mul_left_cancel₀ hw.1.ne'
          rw [hM0, ← hsum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun s _ => by rw [hGw_k s]; ring
        · rw [hσ_d1]
          change S.g.form (S.endChart (secC w)) (killingFieldM S k (S.endChart (secC w)))
            (mfderiv 𝓘(ℝ, Coord5) IC₅ S.endChart (secC w) (Pi.single 3 1)) = _
          rw [← mfderiv_endChart_Kcoord S (hsecC_mem_end w hw) k]
          change gEnd S (secC w) (Kcoord k (secC w)) (Pi.single 3 1) = _
          have hR1 : Rcoord 1 (secC w) = w.2 • Pi.single 3 1 := by
            ext i; fin_cases i <;> simp [Rcoord, secC]
          have hM1 : w.2 * gEnd S (secC w) (Kcoord k (secC w)) (Pi.single 3 1) = M_end S k 1 (secC w) := by
            unfold M_end; rw [hR1, gEnd_smul_right]
          have hqSq : (secC w) 3 ^ 2 + (secC w) 4 ^ 2 = w.2 ^ 2 := by simp [secC]
          have hsum := hGA.2; rw [hqSq] at hsum
          apply mul_left_cancel₀ hw.2.1.ne'
          rw [hM1, ← hsum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun s _ => by rw [hGw_k s]; ring
      constructor
      · simp only [Matrix.mul_apply, Matrix.of_apply]
        calc ∑ k : Fin 3, Gw⁻¹ r' k * S.g.form (σ w) (killingFieldM S k (σ w)) (mfderiv 𝓘(ℝ, Plane) IC₅ σ w (WeylBlackLens.dir 0))
            = ∑ k : Fin 3, Gw⁻¹ r' k * ∑ s : Fin 3, Gw k s * (w.1 * A_end S (secC w) s 0) :=
              Finset.sum_congr rfl fun k _ => by rw [(hmix_eq k).1]
          _ = ∑ s : Fin 3, (∑ k : Fin 3, Gw⁻¹ r' k * Gw k s) * (w.1 * A_end S (secC w) s 0) := by
              simp_rw [Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun k _ => by ring
          _ = w.1 * A_end S (secC w) r' 0 := by
              have h1 : ∀ s : Fin 3, ∑ k : Fin 3, Gw⁻¹ r' k * Gw k s = (1 : Matrix (Fin 3) (Fin 3) ℝ) r' s := fun s =>
                congrFun (congrFun hG_inv_mul r') s
              simp only [h1, Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      · simp only [Matrix.mul_apply, Matrix.of_apply]
        calc ∑ k : Fin 3, Gw⁻¹ r' k * S.g.form (σ w) (killingFieldM S k (σ w)) (mfderiv 𝓘(ℝ, Plane) IC₅ σ w (WeylBlackLens.dir 1))
            = ∑ k : Fin 3, Gw⁻¹ r' k * ∑ s : Fin 3, Gw k s * (w.2 * A_end S (secC w) s 1) :=
              Finset.sum_congr rfl fun k _ => by rw [(hmix_eq k).2]
          _ = ∑ s : Fin 3, (∑ k : Fin 3, Gw⁻¹ r' k * Gw k s) * (w.2 * A_end S (secC w) s 1) := by
              simp_rw [Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun k _ => by ring
          _ = w.2 * A_end S (secC w) r' 1 := by
              have h1 : ∀ s : Fin 3, ∑ k : Fin 3, Gw⁻¹ r' k * Gw k s = (1 : Matrix (Fin 3) (Fin 3) ℝ) r' s := fun s =>
                congrFun (congrFun hG_inv_mul r') s
              simp only [h1, Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    intro p q₀ hp hq₀ hRpq
    have hwU : (p, q₀) ∈ U := ⟨hp, hq₀, hRpq⟩
    have hfl := hflat_U (p, q₀) hwU r
    have hev0 : (fun w : Plane => ((S.killingGram (σ w))⁻¹ *
        Matrix.of fun k α => S.g.form (σ w) (killingFieldM S k (σ w))
          (mfderiv 𝓘(ℝ, Plane) IC₅ σ w (WeylBlackLens.dir α))) r 0) =ᶠ[𝓝 (p, q₀)]
        (fun w : Plane => w.1 * A_end S (secC w) r 0) := by
      filter_upwards [hU_open.mem_nhds hwU] with w hw; exact (hconn_eq w hw r).1
    have hev1 : (fun w : Plane => ((S.killingGram (σ w))⁻¹ *
        Matrix.of fun k α => S.g.form (σ w) (killingFieldM S k (σ w))
          (mfderiv 𝓘(ℝ, Plane) IC₅ σ w (WeylBlackLens.dir α))) r 1) =ᶠ[𝓝 (p, q₀)]
        (fun w : Plane => w.2 * A_end S (secC w) r 1) := by
      filter_upwards [hU_open.mem_nhds hwU] with w hw; exact (hconn_eq w hw r).2
    unfold WeylMap.partialP at hfl
    rw [hev1.fderiv_eq, hev0.fderiv_eq] at hfl
    -- Compute `fderiv (fun w => w.2 * A (secC w) r 1) (p, q₀) (1, 0) = q₀ * ∂₁ (A · r 1) y`
    -- and `fderiv (fun w => w.1 * A (secC w) r 0) (p, q₀) (0, 1) = p * ∂₃ (A · r 0) y`!
    let L_s : Plane →L[ℝ] Coord5 :=
      ({ toFun := secC
         map_add' := fun a b => by ext i; fin_cases i <;> simp [secC]
         map_smul' := fun c a => by ext i; fin_cases i <;> simp [secC] } : Plane →ₗ[ℝ] Coord5).toContinuousLinearMap
    have hA1_d : DifferentiableAt ℝ (fun z => A_end S z r 1) (secC (p, q₀)) :=
      ((hA_sm r 1).contDiffAt ((isOpen_endDomain R_inv).mem_nhds (hsecC_mem (p, q₀) hwU))).differentiableAt (by simp)
    have hA0_d : DifferentiableAt ℝ (fun z => A_end S z r 0) (secC (p, q₀)) :=
      ((hA_sm r 0).contDiffAt ((isOpen_endDomain R_inv).mem_nhds (hsecC_mem (p, q₀) hwU))).differentiableAt (by simp)
    have hfd1 : HasFDerivAt (fun w : Plane => w.2 * A_end S (secC w) r 1) _ (p, q₀) :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.fun_mul (hA1_d.hasFDerivAt.comp (p, q₀) L_s.hasFDerivAt)
    have hfd0 : HasFDerivAt (fun w : Plane => w.1 * A_end S (secC w) r 0) _ (p, q₀) :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.fun_mul (hA0_d.hasFDerivAt.comp (p, q₀) L_s.hasFDerivAt)
    rw [hfd1.fderiv, hfd0.fderiv] at hfl
    have hL0 : L_s (WeylBlackLens.dir 0) = Pi.single 1 1 := by
      ext i; fin_cases i <;> simp [L_s, secC, WeylBlackLens.dir]
    have hL1 : L_s (WeylBlackLens.dir 1) = Pi.single 3 1 := by
      ext i; fin_cases i <;> simp [L_s, secC, WeylBlackLens.dir]
    simp only [_root_.add_apply, _root_.smul_apply, ContinuousLinearMap.comp_apply, hL0, hL1] at hfl
    simpa [WeylBlackLens.dir] using hfl
  -- Part 1: `∂₀ (omegaComp S r j) x = 0`
  have hpart0 : ∀ j : Fin 5, fderiv ℝ (omegaComp S r j) x (Pi.single 0 1) = 0 := fun j => by
    have hA0d := (hinv_deriv (hA_sm r 0) (hA_t r 0) (hA_ax r 0) x hx).1
    have hA1d := (hinv_deriv (hA_sm r 1) (hA_t r 1) (hA_ax r 1) x hx).1
    have hA0_diff : DifferentiableAt ℝ (fun z => A_end S z r 0) x :=
      ((hA_sm r 0).contDiffAt ((isOpen_endDomain R_inv).mem_nhds hx)).differentiableAt (by simp)
    have hA1_diff : DifferentiableAt ℝ (fun z => A_end S z r 1) x :=
      ((hA_sm r 1).contDiffAt ((isOpen_endDomain R_inv).mem_nhds hx)).differentiableAt (by simp)
    have hp_fd : ∀ k : Fin 5, HasFDerivAt (fun z : Coord5 => z k)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 => ℝ) k) x :=
      fun k => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 => ℝ) k).hasFDerivAt
    fin_cases j
    · change fderiv ℝ (fun _ : Coord5 => (0 : ℝ)) x (Pi.single 0 1) = 0; simp
    · have hfd := (hp_fd 1).fun_mul hA0_diff.hasFDerivAt
      change fderiv ℝ (fun z => z 1 * A_end S z r 0) x (Pi.single 0 1) = 0
      rw [hfd.fderiv]; simp [hA0d]
    · have hfd := (hp_fd 2).fun_mul hA0_diff.hasFDerivAt
      change fderiv ℝ (fun z => z 2 * A_end S z r 0) x (Pi.single 0 1) = 0
      rw [hfd.fderiv]; simp [hA0d]
    · have hfd := (hp_fd 3).fun_mul hA1_diff.hasFDerivAt
      change fderiv ℝ (fun z => z 3 * A_end S z r 1) x (Pi.single 0 1) = 0
      rw [hfd.fderiv]; simp [hA1d]
    · have hfd := (hp_fd 4).fun_mul hA1_diff.hasFDerivAt
      change fderiv ℝ (fun z => z 4 * A_end S z r 1) x (Pi.single 0 1) = 0
      rw [hfd.fderiv]; simp [hA1d]
  refine ⟨hpart0, ?_⟩
  -- Part 2: Prove `fderiv (omegaComp S r j) y e_i = fderiv (omegaComp S r i) y e_j` first for ALL `y ∈ endDomain R_inv`
  -- with `p(y) > 0` and `q₀(y) > 0`, then extend to ALL `x ∈ endDomain R_inv` by continuity & density!
  have hclosed_dense : ∀ y ∈ endDomain R_inv,
      0 < y 1 ^ 2 + y 2 ^ 2 → 0 < y 3 ^ 2 + y 4 ^ 2 →
      ∀ i j : Fin 5,
        fderiv ℝ (omegaComp S r j) y (Pi.single i 1) =
          fderiv ℝ (omegaComp S r i) y (Pi.single j 1) := by
    intro y hy hp_pos hq_pos i j
    have hA0_diff : DifferentiableAt ℝ (fun z => A_end S z r 0) y :=
      ((hA_sm r 0).contDiffAt ((isOpen_endDomain R_inv).mem_nhds hy)).differentiableAt (by simp)
    have hA1_diff : DifferentiableAt ℝ (fun z => A_end S z r 1) y :=
      ((hA_sm r 1).contDiffAt ((isOpen_endDomain R_inv).mem_nhds hy)).differentiableAt (by simp)
    have hA0_inv := hinv_deriv (hA_sm r 0) (hA_t r 0) (hA_ax r 0) y hy
    have hA1_inv := hinv_deriv (hA_sm r 1) (hA_t r 1) (hA_ax r 1) y hy
    -- Cross-plane relation at `y`: `y_j * ∂_i (A r 1) y = y_i * ∂_j (A r 0) y` for `i ∈ {1, 2}, j ∈ {3, 4}`!
    have hcross : ∀ (i0 : Fin 5) (j0 : Fin 5), (i0 = 1 ∨ i0 = 2) → (j0 = 3 ∨ j0 = 4) →
        y j0 * fderiv ℝ (fun z => A_end S z r 1) y (Pi.single i0 1) =
          y i0 * fderiv ℝ (fun z => A_end S z r 0) y (Pi.single j0 1) := by
      let p : ℝ := Real.sqrt (y 1 ^ 2 + y 2 ^ 2)
      let q₀ : ℝ := Real.sqrt (y 3 ^ 2 + y 4 ^ 2)
      have hp : 0 < p := Real.sqrt_pos.mpr hp_pos
      have hq₀ : 0 < q₀ := Real.sqrt_pos.mpr hq_pos
      have hp2 : p ^ 2 = y 1 ^ 2 + y 2 ^ 2 := Real.sq_sqrt hp_pos.le
      have hq2 : q₀ ^ 2 = y 3 ^ 2 + y 4 ^ 2 := Real.sq_sqrt hq_pos.le
      have hRpq : R_inv < Real.sqrt (p ^ 2 + q₀ ^ 2) := by
        have hy' : R_inv < spatialRadius y := hy
        unfold spatialRadius at hy'
        rw [hp2, hq2]; convert hy' using 2; ring
      let y0 : Coord5 := ![0, p, 0, q₀, 0]
      have hy0_mem : y0 ∈ endDomain R_inv := by
        show R_inv < spatialRadius y0; unfold spatialRadius; simpa [y0] using hRpq
      -- Find rotation angles `(φ₁, φ₂)` so `timeShift5 (y 0) (axialRot5 φ₁ φ₂ y0) = y`
      obtain ⟨φ₁, hc1, hs1⟩ : ∃ φ₁ : ℝ, Real.cos φ₁ = y 1 / p ∧ Real.sin φ₁ = y 2 / p := by
        have hsq : (y 1 / p) ^ 2 + (y 2 / p) ^ 2 = 1 := by field_simp [hp.ne']; linarith
        refine ⟨Complex.arg ⟨y 1 / p, y 2 / p⟩, ?_, ?_⟩
        · have hn : ‖(⟨y 1 / p, y 2 / p⟩ : ℂ)‖ = 1 := by rw [Complex.norm_def, Complex.normSq_apply]; simp [← sq, hsq]
          simpa [hn] using Complex.cos_arg (x := (⟨y 1 / p, y 2 / p⟩ : ℂ)) (by intro h0; rw [h0, norm_zero] at hn; norm_num at hn)
        · have hn : ‖(⟨y 1 / p, y 2 / p⟩ : ℂ)‖ = 1 := by rw [Complex.norm_def, Complex.normSq_apply]; simp [← sq, hsq]
          simpa [hn] using Complex.sin_arg (x := (⟨y 1 / p, y 2 / p⟩ : ℂ))
      obtain ⟨φ₂, hc2, hs2⟩ : ∃ φ₂ : ℝ, Real.cos φ₂ = y 3 / q₀ ∧ Real.sin φ₂ = y 4 / q₀ := by
        have hsq : (y 3 / q₀) ^ 2 + (y 4 / q₀) ^ 2 = 1 := by field_simp [hq₀.ne']; linarith
        refine ⟨Complex.arg ⟨y 3 / q₀, y 4 / q₀⟩, ?_, ?_⟩
        · have hn : ‖(⟨y 3 / q₀, y 4 / q₀⟩ : ℂ)‖ = 1 := by rw [Complex.norm_def, Complex.normSq_apply]; simp [← sq, hsq]
          simpa [hn] using Complex.cos_arg (x := (⟨y 3 / q₀, y 4 / q₀⟩ : ℂ)) (by intro h0; rw [h0, norm_zero] at hn; norm_num at hn)
        · have hn : ‖(⟨y 3 / q₀, y 4 / q₀⟩ : ℂ)‖ = 1 := by rw [Complex.norm_def, Complex.normSq_apply]; simp [← sq, hsq]
          simpa [hn] using Complex.sin_arg (x := (⟨y 3 / q₀, y 4 / q₀⟩ : ℂ))
      have hy_rot : timeShift5 (y 0) (axialRot5 φ₁ φ₂ y0) = y := by
        ext k; fin_cases k
        · simp [timeShift5, axialRot5, y0]
        · simp [timeShift5, axialRot5, y0, hc1]; field_simp [hp.ne']
        · simp [timeShift5, axialRot5, y0, hs1]; field_simp [hp.ne']
        · simp [timeShift5, axialRot5, y0, hc2]; field_simp [hq₀.ne']
        · simp [timeShift5, axialRot5, y0, hs2]; field_simp [hq₀.ne']
      -- Push derivatives of `A_end · r a` from `y0` to `y`!
      have hpush_A : ∀ (a : Fin 2) (v : Coord5),
          fderiv ℝ (fun z => A_end S z r a) y v =
            fderiv ℝ (fun z => A_end S z r a) y0 (axialRot5 (-φ₁) (-φ₂) v) := fun a v => by
        let T : Coord5 → Coord5 := fun z => timeShift5 (-y 0) (axialRot5 (-φ₁) (-φ₂) z)
        have hTy : T y = y0 := by
          have h0 : T (timeShift5 (y 0) (axialRot5 φ₁ φ₂ y0)) = y0 := by
            dsimp only [T]
            rw [← timeShift5_axialRot5_comm, ← axialRot5_add]
            ext k; fin_cases k <;> simp [timeShift5_apply, axialRot5, y0]
          rw [← hy_rot]; exact h0
        have hT_fd : HasFDerivAt T (axialRot5CLM (-φ₁) (-φ₂)).toContinuousLinearMap y := by
          have heq : T = fun z => (axialRot5CLM (-φ₁) (-φ₂)).toContinuousLinearMap z + (-y 0) • Pi.single 0 1 := by
            ext z; rfl
          rw [heq]; exact (axialRot5CLM (-φ₁) (-φ₂)).toContinuousLinearMap.hasFDerivAt.add_const _
        have hev_A : (fun z => A_end S z r a) =ᶠ[𝓝 y] (fun z => A_end S (T z) r a) := by
          filter_upwards [(isOpen_endDomain R_inv).mem_nhds hy] with z hz
          dsimp only [T]
          have hz_ax : axialRot5 (-φ₁) (-φ₂) z ∈ endDomain R_inv := by
            show R_inv < spatialRadius _; rw [spatialRadius_axialRot5]; exact hz
          rw [hA_t r a (-y 0) _ hz_ax, hA_ax r a (-φ₁) (-φ₂) z hz]
        have hd0 : DifferentiableAt ℝ (fun z => A_end S z r a) y0 :=
          ((hA_sm r a).contDiffAt ((isOpen_endDomain R_inv).mem_nhds hy0_mem)).differentiableAt (by simp)
        have hcomp := ((by rw [hTy]; exact hd0.hasFDerivAt : HasFDerivAt (fun z => A_end S z r a)
          (fderiv ℝ (fun z => A_end S z r a) y0) (T y)).comp y hT_fd).fderiv
        rw [hev_A.fderiv_eq]
        change fderiv ℝ ((fun z => A_end S z r a) ∘ T) y v = _
        rw [hcomp]; rfl
      -- At `y0`, `∂₂ (A r 1) y0 = 0` and `∂₄ (A r 0) y0 = 0`!
      have hA1_d2 : fderiv ℝ (fun z => A_end S z r 1) y0 (Pi.single 2 1) = 0 := by
        have h := (hinv_deriv (hA_sm r 1) (hA_t r 1) (hA_ax r 1) y0 hy0_mem).2.1
        simp only [y0, Matrix.cons_val_one, Matrix.cons_val, neg_zero, zero_mul, zero_add] at h
        exact (mul_eq_zero.mp h).resolve_left hp.ne'
      have hA0_d4 : fderiv ℝ (fun z => A_end S z r 0) y0 (Pi.single 4 1) = 0 := by
        have h := (hinv_deriv (hA_sm r 0) (hA_t r 0) (hA_ax r 0) y0 hy0_mem).2.2
        simp only [y0, Matrix.cons_val, neg_zero, zero_mul, zero_add] at h
        exact (mul_eq_zero.mp h).resolve_left hq₀.ne'
      have hfl := hquad_flat p q₀ hp hq₀ hRpq
      have hrot_e1 : axialRot5 (-φ₁) (-φ₂) (Pi.single 1 1) =
          Real.cos φ₁ • Pi.single 1 1 + (-Real.sin φ₁) • Pi.single 2 1 := by
        ext k; fin_cases k <;> simp [axialRot5, Real.cos_neg, Real.sin_neg]
      have hrot_e2 : axialRot5 (-φ₁) (-φ₂) (Pi.single 2 1) =
          Real.sin φ₁ • Pi.single 1 1 + Real.cos φ₁ • Pi.single 2 1 := by
        ext k; fin_cases k <;> simp [axialRot5, Real.cos_neg, Real.sin_neg]
      have hrot_e3 : axialRot5 (-φ₁) (-φ₂) (Pi.single 3 1) =
          Real.cos φ₂ • Pi.single 3 1 + (-Real.sin φ₂) • Pi.single 4 1 := by
        ext k; fin_cases k <;> simp [axialRot5, Real.cos_neg, Real.sin_neg]
      have hrot_e4 : axialRot5 (-φ₁) (-φ₂) (Pi.single 4 1) =
          Real.sin φ₂ • Pi.single 3 1 + Real.cos φ₂ • Pi.single 4 1 := by
        ext k; fin_cases k <;> simp [axialRot5, Real.cos_neg, Real.sin_neg]
      have hy1 : y 1 = p * Real.cos φ₁ := by rw [hc1]; field_simp [hp.ne']
      have hy2 : y 2 = p * Real.sin φ₁ := by rw [hs1]; field_simp [hp.ne']
      have hy3 : y 3 = q₀ * Real.cos φ₂ := by rw [hc2]; field_simp [hq₀.ne']
      have hy4 : y 4 = q₀ * Real.sin φ₂ := by rw [hs2]; field_simp [hq₀.ne']
      intro i0 j0 hi0 hj0
      rcases hi0 with rfl | rfl <;> rcases hj0 with rfl | rfl
      · rw [hpush_A 1, hpush_A 0, hrot_e1, hrot_e3]
        simp only [map_add, map_smul, smul_eq_mul, hA1_d2, hA0_d4, mul_zero, add_zero]
        rw [hy1, hy3]; linear_combination Real.cos φ₁ * Real.cos φ₂ * hfl
      · rw [hpush_A 1, hpush_A 0, hrot_e1, hrot_e4]
        simp only [map_add, map_smul, smul_eq_mul, hA1_d2, hA0_d4, mul_zero, add_zero]
        rw [hy1, hy4]; linear_combination Real.cos φ₁ * Real.sin φ₂ * hfl
      · rw [hpush_A 1, hpush_A 0, hrot_e2, hrot_e3]
        simp only [map_add, map_smul, smul_eq_mul, hA1_d2, hA0_d4, mul_zero, add_zero]
        rw [hy2, hy3]; linear_combination Real.sin φ₁ * Real.cos φ₂ * hfl
      · rw [hpush_A 1, hpush_A 0, hrot_e2, hrot_e4]
        simp only [map_add, map_smul, smul_eq_mul, hA1_d2, hA0_d4, mul_zero, add_zero]
        rw [hy2, hy4]; linear_combination Real.sin φ₁ * Real.sin φ₂ * hfl
    -- Compute `fderiv (omegaComp S r k) y e_l` for all `k, l`
    have hfd_om : ∀ k l : Fin 5,
        fderiv ℝ (omegaComp S r k) y (Pi.single l 1) =
          match k with
          | 0 => 0
          | 1 => (if l = 1 then A_end S y r 0 else 0) + y 1 * fderiv ℝ (fun z => A_end S z r 0) y (Pi.single l 1)
          | 2 => (if l = 2 then A_end S y r 0 else 0) + y 2 * fderiv ℝ (fun z => A_end S z r 0) y (Pi.single l 1)
          | 3 => (if l = 3 then A_end S y r 1 else 0) + y 3 * fderiv ℝ (fun z => A_end S z r 1) y (Pi.single l 1)
          | 4 => (if l = 4 then A_end S y r 1 else 0) + y 4 * fderiv ℝ (fun z => A_end S z r 1) y (Pi.single l 1) := by
      have hp_fd : ∀ m : Fin 5, HasFDerivAt (fun z : Coord5 => z m)
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 => ℝ) m) y :=
        fun m => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 => ℝ) m).hasFDerivAt
      intro k l; fin_cases k
      · change fderiv ℝ (fun _ : Coord5 => (0 : ℝ)) y (Pi.single l 1) = 0; simp
      · have hfd := (hp_fd 1).fun_mul hA0_diff.hasFDerivAt
        change fderiv ℝ (fun z => z 1 * A_end S z r 0) y (Pi.single l 1) =
          (if l = 1 then A_end S y r 0 else 0) + y 1 * fderiv ℝ (fun z => A_end S z r 0) y (Pi.single l 1)
        rw [hfd.fderiv]; simp [Pi.single_apply, eq_comm]; ring
      · have hfd := (hp_fd 2).fun_mul hA0_diff.hasFDerivAt
        change fderiv ℝ (fun z => z 2 * A_end S z r 0) y (Pi.single l 1) =
          (if l = 2 then A_end S y r 0 else 0) + y 2 * fderiv ℝ (fun z => A_end S z r 0) y (Pi.single l 1)
        rw [hfd.fderiv]; simp [Pi.single_apply, eq_comm]; ring
      · have hfd := (hp_fd 3).fun_mul hA1_diff.hasFDerivAt
        change fderiv ℝ (fun z => z 3 * A_end S z r 1) y (Pi.single l 1) =
          (if l = 3 then A_end S y r 1 else 0) + y 3 * fderiv ℝ (fun z => A_end S z r 1) y (Pi.single l 1)
        rw [hfd.fderiv]; simp [Pi.single_apply, eq_comm]; ring
      · have hfd := (hp_fd 4).fun_mul hA1_diff.hasFDerivAt
        change fderiv ℝ (fun z => z 4 * A_end S z r 1) y (Pi.single l 1) =
          (if l = 4 then A_end S y r 1 else 0) + y 4 * fderiv ℝ (fun z => A_end S z r 1) y (Pi.single l 1)
        rw [hfd.fderiv]; simp [Pi.single_apply, eq_comm]; ring
    rw [hfd_om j i, hfd_om i j]
    fin_cases i <;> fin_cases j <;> simp [hA0_inv.1, hA1_inv.1]
    · linarith [hA0_inv.2.1]
    · exact hcross 1 3 (Or.inl rfl) (Or.inl rfl)
    · exact hcross 1 4 (Or.inl rfl) (Or.inr rfl)
    · linarith [hA0_inv.2.1]
    · exact hcross 2 3 (Or.inr rfl) (Or.inl rfl)
    · exact hcross 2 4 (Or.inr rfl) (Or.inr rfl)
    · exact (hcross 1 3 (Or.inl rfl) (Or.inl rfl)).symm
    · exact (hcross 2 3 (Or.inr rfl) (Or.inl rfl)).symm
    · linarith [hA1_inv.2.2]
    · exact (hcross 1 4 (Or.inl rfl) (Or.inr rfl)).symm
    · exact (hcross 2 4 (Or.inr rfl) (Or.inr rfl)).symm
    · linarith [hA1_inv.2.2]
  -- Extend from `{p > 0 ∧ q₀ > 0}` to arbitrary `x ∈ endDomain R_inv` by continuity!
  intro i j
  have hom_sm : ∀ k : Fin 5, ContDiffOn ℝ ∞ (omegaComp S r k) (endDomain R_inv) := fun k => by
    fin_cases k
    · exact contDiffOn_const
    · exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 => ℝ) (1 : Fin 5)).contDiff.contDiffOn.mul (hA_sm r 0)
    · exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 => ℝ) (2 : Fin 5)).contDiff.contDiffOn.mul (hA_sm r 0)
    · exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 => ℝ) (3 : Fin 5)).contDiff.contDiffOn.mul (hA_sm r 1)
    · exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 => ℝ) (4 : Fin 5)).contDiff.contDiffOn.mul (hA_sm r 1)
  let D : Coord5 → ℝ := fun y =>
    fderiv ℝ (omegaComp S r j) y (Pi.single i 1) - fderiv ℝ (omegaComp S r i) y (Pi.single j 1)
  have hD_cont : ContinuousAt D x := by
    have hc : ∀ a b : Fin 5, ContinuousOn (fun y => fderiv ℝ (omegaComp S r a) y (Pi.single b 1)) (endDomain R_inv) :=
      fun a b => (((hom_sm a).fderiv_of_isOpen (m := ∞) (isOpen_endDomain R_inv) (by simp)).clm_apply
        contDiffOn_const).continuousOn
    exact ((hc j i).continuousAt ((isOpen_endDomain R_inv).mem_nhds hx)).sub
      ((hc i j).continuousAt ((isOpen_endDomain R_inv).mem_nhds hx))
  -- Construct sequence `seq n → x` in `endDomain R_inv` with `p(seq n) > 0` and `q₀(seq n) > 0`!
  let sgn : ℝ → ℝ := fun a => if 0 ≤ a then 1 else -1
  let seq : ℕ → Coord5 := fun n =>
    ![x 0, x 1 + sgn (x 1) / (n + 1 : ℝ), x 2, x 3 + sgn (x 3) / (n + 1 : ℝ), x 4]
  have hseq_tend : Tendsto seq atTop (𝓝 x) := by
    rw [tendsto_pi_nhds]; intro k
    fin_cases k
    · exact tendsto_const_nhds
    · simpa [seq] using tendsto_const_nhds.add
        ((tendsto_const_nhds (x := sgn (x 1))).div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    · exact tendsto_const_nhds
    · simpa [seq] using tendsto_const_nhds.add
        ((tendsto_const_nhds (x := sgn (x 3))).div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    · exact tendsto_const_nhds
  have hseq_D0 : ∀ᶠ n in atTop, D (seq n) = 0 := by
    filter_upwards [hseq_tend.eventually ((isOpen_endDomain R_inv).mem_nhds hx)] with n hn
    have hpos_pert : ∀ a : ℝ, (a + sgn a / (n + 1 : ℝ)) ^ 2 > 0 := fun a => by
      have hdiv_pos : (0 : ℝ) < 1 / (n + 1 : ℝ) := by positivity
      dsimp only [sgn]; split_ifs with ha
      · positivity
      · push Not at ha
        have hneg : a + (-1) / (n + 1 : ℝ) < 0 := by rw [neg_div]; linarith
        nlinarith
    have hp_n : 0 < (seq n) 1 ^ 2 + (seq n) 2 ^ 2 := by
      simp only [seq, Matrix.cons_val_one, Matrix.cons_val]; linarith [hpos_pert (x 1), sq_nonneg (x 2)]
    have hq_n : 0 < (seq n) 3 ^ 2 + (seq n) 4 ^ 2 := by
      simp only [seq, Matrix.cons_val]; linarith [hpos_pert (x 3), sq_nonneg (x 4)]
    exact sub_eq_zero.mpr (hclosed_dense (seq n) hn hp_n hq_n i j)
  have hlim : Tendsto (D ∘ seq) atTop (𝓝 (D x)) := hD_cont.tendsto.comp hseq_tend
  have hlim0 : Tendsto (D ∘ seq) atTop (𝓝 (0 : ℝ)) :=
    tendsto_const_nhds.congr' (hseq_D0.mono fun _ h => h.symm)
  exact sub_eq_zero.mp (tendsto_nhds_unique hlim hlim0)

/-! ## Section 3: Radial Shift Potentials `psiPotential` (`dψ_r = -ω_r`) -/

/-- Pure spatial scaling `scaleSpatial t x = ![x 0, t x₁, t x₂, t x₃, t x₄]`. -/
def scaleSpatial (t : ℝ) : Coord5 →L[ℝ] Coord5 :=
  ({ toFun := fun x => ![x 0, t * x 1, t * x 2, t * x 3, t * x 4]
     map_add' := fun x y => by ext i; fin_cases i <;> simp <;> ring
     map_smul' := fun c x => by ext i; fin_cases i <;> simp <;> ring } : Coord5 →ₗ[ℝ] Coord5).toContinuousLinearMap

theorem scaleSpatial_one (x : Coord5) : scaleSpatial 1 x = x := by
  ext i; fin_cases i <;> simp [scaleSpatial]

theorem spatialRadius_scaleSpatial {t : ℝ} (ht : 0 ≤ t) (x : Coord5) :
    spatialRadius (scaleSpatial t x) = t * spatialRadius x := by
  unfold spatialRadius
  have hsum : (scaleSpatial t x) 1 ^ 2 + (scaleSpatial t x) 2 ^ 2 +
      (scaleSpatial t x) 3 ^ 2 + (scaleSpatial t x) 4 ^ 2 =
      t ^ 2 * (x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 + x 4 ^ 2) := by
    simp [scaleSpatial]; ring
  rw [hsum, Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht]

theorem scaleSpatial_opNorm_le {t : ℝ} (ht : 1 ≤ t) : ‖scaleSpatial t‖ ≤ t :=
  ContinuousLinearMap.opNorm_le_bound _ (by linarith) fun x => by
    rw [pi_norm_le_iff_of_nonneg (mul_nonneg (by linarith) (norm_nonneg x))]
    intro i; fin_cases i
    · calc ‖x 0‖ ≤ ‖x‖ := norm_le_pi_norm x 0
        _ = 1 * ‖x‖ := (one_mul _).symm
        _ ≤ t * ‖x‖ := mul_le_mul_of_nonneg_right ht (norm_nonneg x)
    · change |t * x 1| ≤ t * ‖x‖
      rw [abs_mul, abs_of_nonneg (by linarith)]
      exact mul_le_mul_of_nonneg_left (norm_le_pi_norm x 1) (by linarith)
    · change |t * x 2| ≤ t * ‖x‖
      rw [abs_mul, abs_of_nonneg (by linarith)]
      exact mul_le_mul_of_nonneg_left (norm_le_pi_norm x 2) (by linarith)
    · change |t * x 3| ≤ t * ‖x‖
      rw [abs_mul, abs_of_nonneg (by linarith)]
      exact mul_le_mul_of_nonneg_left (norm_le_pi_norm x 3) (by linarith)
    · change |t * x 4| ≤ t * ‖x‖
      rw [abs_mul, abs_of_nonneg (by linarith)]
      exact mul_le_mul_of_nonneg_left (norm_le_pi_norm x 4) (by linarith)

theorem scaleSpatial_timeShift5 (t s : ℝ) (x : Coord5) :
    scaleSpatial t (timeShift5 s x) = timeShift5 s (scaleSpatial t x) := by
  ext i; fin_cases i <;> simp [scaleSpatial, timeShift5]

theorem scaleSpatial_axialRot5 (t θ₁ θ₂ : ℝ) (x : Coord5) :
    scaleSpatial t (axialRot5 θ₁ θ₂ x) = axialRot5 θ₁ θ₂ (scaleSpatial t x) := by
  ext i; fin_cases i <;> simp [scaleSpatial, axialRot5] <;> ring

/-- Radial integrand `∑ i, ω_r(scaleSpatial t x)_i * x_i`. -/
def psiIntegrand (S : SmoothVacuumBlackHoleExterior) (r : Fin 3) (x : Coord5) (t : ℝ) : ℝ :=
  ∑ i : Fin 5, omegaComp S r i (scaleSpatial t x) * x i

/-- Radial shift potential `ψ_r(x) = ∫ t in Ioi 1, ∑ i, ω_r(scaleSpatial t x)_i * x_i`. -/
def psiPotential (S : SmoothVacuumBlackHoleExterior) (r : Fin 3) (x : Coord5) : ℝ :=
  ∫ t in Set.Ioi (1 : ℝ), psiIntegrand S r x t

theorem psiPotential_timeShift5 (S : SmoothVacuumBlackHoleExterior) {R_inv : ℝ}
    (hA_t : ∀ r a s, ∀ x ∈ endDomain R_inv, A_end S (timeShift5 s x) r a = A_end S x r a)
    (r : Fin 3) (s : ℝ) {x : Coord5} (hx : x ∈ endDomain R_inv) :
    psiPotential S r (timeShift5 s x) = psiPotential S r x := by
  unfold psiPotential
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  have hrx : R_inv < spatialRadius x := hx
  have ht1 : 1 < t := Set.mem_Ioi.mp ht
  have htx : scaleSpatial t x ∈ endDomain R_inv := by
    show R_inv < spatialRadius (scaleSpatial t x)
    rw [spatialRadius_scaleSpatial (by linarith)]
    nlinarith [spatialRadius_nonneg x]
  unfold psiIntegrand
  rw [scaleSpatial_timeShift5]
  refine Finset.sum_congr rfl fun i _ => ?_
  fin_cases i
  · simp [omegaComp]
  · simp only [omegaComp, hA_t r 0 s _ htx]; simp [timeShift5]
  · simp only [omegaComp, hA_t r 0 s _ htx]; simp [timeShift5]
  · simp only [omegaComp, hA_t r 1 s _ htx]; simp [timeShift5]
  · simp only [omegaComp, hA_t r 1 s _ htx]; simp [timeShift5]

theorem psiPotential_axialRot5 (S : SmoothVacuumBlackHoleExterior) {R_inv : ℝ}
    (hA_ax : ∀ r a θ₁ θ₂, ∀ x ∈ endDomain R_inv, A_end S (axialRot5 θ₁ θ₂ x) r a = A_end S x r a)
    (r : Fin 3) (θ₁ θ₂ : ℝ) {x : Coord5} (hx : x ∈ endDomain R_inv) :
    psiPotential S r (axialRot5 θ₁ θ₂ x) = psiPotential S r x := by
  unfold psiPotential
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  have hrx : R_inv < spatialRadius x := hx
  have ht1 : 1 < t := Set.mem_Ioi.mp ht
  have htx : scaleSpatial t x ∈ endDomain R_inv := by
    show R_inv < spatialRadius (scaleSpatial t x)
    rw [spatialRadius_scaleSpatial (by linarith)]
    nlinarith [spatialRadius_nonneg x]
  unfold psiIntegrand
  rw [scaleSpatial_axialRot5]
  simp only [Fin.sum_univ_five, omegaComp, zero_mul, zero_add, hA_ax r 0 θ₁ θ₂ _ htx,
    hA_ax r 1 θ₁ θ₂ _ htx]
  set A0 := A_end S (scaleSpatial t x) r 0
  set A1 := A_end S (scaleSpatial t x) r 1
  simp only [scaleSpatial, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
    axialRot5, Matrix.cons_val_one, Matrix.cons_val]
  have h1 : (Real.cos θ₁ * x 1 - Real.sin θ₁ * x 2) ^ 2 +
      (Real.sin θ₁ * x 1 + Real.cos θ₁ * x 2) ^ 2 = x 1 ^ 2 + x 2 ^ 2 := by
    nlinarith [Real.sin_sq_add_cos_sq θ₁]
  have h2 : (Real.cos θ₂ * x 3 - Real.sin θ₂ * x 4) ^ 2 +
      (Real.sin θ₂ * x 3 + Real.cos θ₂ * x 4) ^ 2 = x 3 ^ 2 + x 4 ^ 2 := by
    nlinarith [Real.sin_sq_add_cos_sq θ₂]
  linear_combination t * A0 * h1 + t * A1 * h2

/-- Helper for `psiPotential_hasFDerivAt_and_smooth`: evaluates the improper integral of the
differentiated integrand via exact total derivative in `t` and closedness of `omegaComp`. -/
private theorem psiPotential_integral_eq_neg_omega (S : SmoothVacuumBlackHoleExterior)
    {R_inv β : ℝ} (hR_ge : 4 * R0End S ≤ R_inv) (hβ : 2 ≤ β)
    (hdet : ∀ x ∈ endDomain R_inv, (Gtilde1 S x).det ≤ -(1 / 2 : ℝ))
    (hA_sm : ∀ r a, ContDiffOn ℝ ∞ (fun x => A_end S x r a) (endDomain R_inv))
    (hA_t : ∀ r a t, ∀ x ∈ endDomain R_inv, A_end S (timeShift5 t x) r a = A_end S x r a)
    (hA_ax : ∀ r a θ₁ θ₂, ∀ x ∈ endDomain R_inv, A_end S (axialRot5 θ₁ θ₂ x) r a = A_end S x r a)
    (r : Fin 3)
    (hom_sm : ∀ i : Fin 5, ContDiffOn ℝ ∞ (omegaComp S r i) (endDomain R_inv))
    {C0 : Fin 5 → ℝ} (_hC0_nn : ∀ i, 0 ≤ C0 i)
    (hC0_bd : ∀ i, ∀ y ∈ endDomain R_inv, |omegaComp S r i y| ≤ C0 i * spatialRadius y ^ (-β))
    {x₀ : Coord5} (hx₀ : x₀ ∈ endDomain R_inv)
    {F' : ℝ → (Coord5 →L[ℝ] ℝ)}
    (hF'_def : ∀ t, F' t = ∑ i : Fin 5,
      (x₀ i • ((fderiv ℝ (omegaComp S r i) (scaleSpatial t x₀)).comp (scaleSpatial t)) +
       omegaComp S r i (scaleSpatial t x₀) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 => ℝ) i))
    (hF'_int : IntegrableOn F' (Set.Ioi (1 : ℝ))) :
    (∫ t in Set.Ioi (1 : ℝ), F' t) = -omegaCLM S r x₀ := by
  have hR_pos : 0 < R_inv := lt_of_lt_of_le (by linarith [R0End_pos S]) hR_ge
  have hr0_pos : 0 < spatialRadius x₀ := lt_trans hR_pos hx₀
  have htx_all : ∀ t ∈ Set.Ici (1 : ℝ), scaleSpatial t x₀ ∈ endDomain R_inv := fun t ht => by
    show R_inv < spatialRadius (scaleSpatial t x₀)
    have ht1 : 1 ≤ t := Set.mem_Ici.mp ht
    have hx₀' : R_inv < spatialRadius x₀ := hx₀
    rw [spatialRadius_scaleSpatial (by linarith)]
    nlinarith
  ext v
  have heval_int : (∫ t in Set.Ioi (1 : ℝ), F' t) v = ∫ t in Set.Ioi (1 : ℝ), F' t v :=
    ContinuousLinearMap.integral_apply hF'_int v
  rw [heval_int]
  let g : ℝ → ℝ := fun t => t * ∑ j : Fin 5, omegaComp S r j (scaleSpatial t x₀) * v j
  have hg_deriv : ∀ t ∈ Set.Ici (1 : ℝ), HasDerivAt g (F' t v) t := by
    intro t ht
    have htx : scaleSpatial t x₀ ∈ endDomain R_inv := htx_all t ht
    have hcl := omegaComp_closed S hR_ge hdet hA_sm hA_t hA_ax r htx
    have hsc_d : HasDerivAt (fun s : ℝ => scaleSpatial s x₀) ![0, x₀ 1, x₀ 2, x₀ 3, x₀ 4] t := by
      rw [hasDerivAt_pi]; intro i; fin_cases i
      · exact hasDerivAt_const t (x₀ 0)
      · simpa [scaleSpatial] using (hasDerivAt_id t).mul_const (x₀ 1)
      · simpa [scaleSpatial] using (hasDerivAt_id t).mul_const (x₀ 2)
      · simpa [scaleSpatial] using (hasDerivAt_id t).mul_const (x₀ 3)
      · simpa [scaleSpatial] using (hasDerivAt_id t).mul_const (x₀ 4)
    have hsum_d : HasDerivAt (fun s => ∑ j : Fin 5, omegaComp S r j (scaleSpatial s x₀) * v j)
        (∑ j : Fin 5, fderiv ℝ (omegaComp S r j) (scaleSpatial t x₀) ![0, x₀ 1, x₀ 2, x₀ 3, x₀ 4] * v j) t := by
      refine HasDerivAt.fun_sum fun j _ => ?_
      have hd_om : DifferentiableAt ℝ (omegaComp S r j) (scaleSpatial t x₀) :=
        ((hom_sm j).contDiffAt ((isOpen_endDomain R_inv).mem_nhds htx)).differentiableAt (by simp)
      exact (hd_om.hasFDerivAt.comp_hasDerivAt t hsc_d).mul_const (v j)
    have hprod := (hasDerivAt_id' t).fun_mul hsum_d
    convert hprod using 1
    have hexp_v : ∀ w : Coord5,
        w = ∑ k : Fin 5, w k • (Pi.single k (1 : ℝ) : Coord5) := fun w => by
      ext m; simp [Finset.sum_apply, Pi.single_apply]
    have hsc_c1 : scaleSpatial t v 1 = t * v 1 := rfl
    have hsc_c2 : scaleSpatial t v 2 = t * v 2 := rfl
    have hsc_c3 : scaleSpatial t v 3 = t * v 3 := rfl
    have hsc_c4 : scaleSpatial t v 4 = t * v 4 := rfl
    have hterm_eq : ∀ i : Fin 5,
        fderiv ℝ (omegaComp S r i) (scaleSpatial t x₀) (scaleSpatial t v) =
          t * ∑ j : Fin 5, fderiv ℝ (omegaComp S r i) (scaleSpatial t x₀) (Pi.single j 1) * v j := fun i => by
      let L : Coord5 →L[ℝ] ℝ := fderiv ℝ (omegaComp S r i) (scaleSpatial t x₀)
      have hL0 : L (Pi.single 0 1) = 0 := hcl.1 i
      change L (scaleSpatial t v) = t * ∑ j : Fin 5, L (Pi.single j 1) * v j
      conv_lhs => rw [hexp_v (scaleSpatial t v)]
      rw [map_sum]
      simp only [map_smul, smul_eq_mul, Fin.sum_univ_five, hL0, hsc_c1, hsc_c2, hsc_c3, hsc_c4,
        mul_zero, zero_add]
      ring
    have hterm_x : ∀ j : Fin 5,
        fderiv ℝ (omegaComp S r j) (scaleSpatial t x₀) ![0, x₀ 1, x₀ 2, x₀ 3, x₀ 4] =
          ∑ i : Fin 5, fderiv ℝ (omegaComp S r j) (scaleSpatial t x₀) (Pi.single i 1) * x₀ i := fun j => by
      let L : Coord5 →L[ℝ] ℝ := fderiv ℝ (omegaComp S r j) (scaleSpatial t x₀)
      have hL0 : L (Pi.single 0 1) = 0 := hcl.1 j
      change L ![0, x₀ 1, x₀ 2, x₀ 3, x₀ 4] = ∑ i : Fin 5, L (Pi.single i 1) * x₀ i
      conv_lhs => rw [hexp_v ![0, x₀ 1, x₀ 2, x₀ 3, x₀ 4]]
      rw [map_sum]
      simp only [map_smul, smul_eq_mul, Fin.sum_univ_five, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, hL0, zero_mul, mul_zero, zero_add]
      ring
    rw [hF'_def t]
    simp only [_root_.sum_apply, _root_.add_apply, _root_.smul_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
      Finset.sum_add_distrib, one_mul]
    rw [add_comm]
    congr 1
    simp_rw [hterm_eq, hterm_x, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hcl.2 i j]; ring
  have hg_tend : Tendsto g atTop (𝓝 (0 : ℝ)) := by
    let K : ℝ := ∑ j : Fin 5, C0 j * spatialRadius x₀ ^ (-β) * |v j|
    have hK_tend : Tendsto (fun t : ℝ => K * t ^ (1 - β)) atTop (𝓝 (0 : ℝ)) := by
      simpa using (tendsto_rpow_neg_atTop (by linarith : 0 < β - 1)).const_mul K |>.congr
        (fun t => by rw [show -(β - 1) = 1 - β by ring])
    refine squeeze_zero_norm' ?_ hK_tend
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht
    have htx : scaleSpatial t x₀ ∈ endDomain R_inv := htx_all t ht
    have h_rpow0 : spatialRadius (scaleSpatial t x₀) ^ (-β) = spatialRadius x₀ ^ (-β) * t ^ (-β) := by
      rw [spatialRadius_scaleSpatial ht_pos.le, Real.mul_rpow ht_pos.le (spatialRadius_nonneg x₀), mul_comm]
    have hmul_t : t * t ^ (-β) = t ^ (1 - β) := by
      calc t * t ^ (-β) = t ^ (1 : ℝ) * t ^ (-β) := by rw [Real.rpow_one]
        _ = t ^ (1 + (-β)) := (Real.rpow_add ht_pos _ _).symm
        _ = t ^ (1 - β) := by rw [sub_eq_add_neg]
    dsimp only [g, K]
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos ht_pos, Finset.sum_mul]
    calc t * |∑ j : Fin 5, omegaComp S r j (scaleSpatial t x₀) * v j|
        ≤ t * ∑ j : Fin 5, |omegaComp S r j (scaleSpatial t x₀) * v j| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) ht_pos.le
      _ = ∑ j : Fin 5, t * (|omegaComp S r j (scaleSpatial t x₀)| * |v j|) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by rw [abs_mul]
      _ ≤ ∑ j : Fin 5, C0 j * spatialRadius x₀ ^ (-β) * |v j| * t ^ (1 - β) := by
          refine Finset.sum_le_sum fun j _ => ?_
          calc t * (|omegaComp S r j (scaleSpatial t x₀)| * |v j|)
              ≤ t * ((C0 j * spatialRadius (scaleSpatial t x₀) ^ (-β)) * |v j|) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hC0_bd j _ htx) (abs_nonneg _)) ht_pos.le
            _ = C0 j * spatialRadius x₀ ^ (-β) * |v j| * (t * t ^ (-β)) := by rw [h_rpow0]; ring
            _ = C0 j * spatialRadius x₀ ^ (-β) * |v j| * t ^ (1 - β) := by rw [hmul_t]
  have hF'v_int : IntegrableOn (fun t => F' t v) (Set.Ioi (1 : ℝ)) :=
    (ContinuousLinearMap.apply ℝ ℝ v).integrable_comp hF'_int
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hg_deriv hF'v_int hg_tend
  rw [hftc]
  simp [g, scaleSpatial_one, omegaCLM_apply]

/-- **Key Differentiation Theorem for `psiPotential`:**
On `endDomain R_inv`, `HasFDerivAt (psiPotential S r) (-omegaCLM S r x) x`, hence
`psiPotential S r` is `C^∞` on `endDomain R_inv`! -/
theorem psiPotential_hasFDerivAt_and_smooth (S : SmoothVacuumBlackHoleExterior) {R_inv β : ℝ}
    (hR_ge : 4 * R0End S ≤ R_inv) (hβ : 2 ≤ β)
    (hdet : ∀ x ∈ endDomain R_inv, (Gtilde1 S x).det ≤ -(1 / 2 : ℝ))
    (hA_sm : ∀ r a, ContDiffOn ℝ ∞ (fun x => A_end S x r a) (endDomain R_inv))
    (hA_t : ∀ r a t, ∀ x ∈ endDomain R_inv, A_end S (timeShift5 t x) r a = A_end S x r a)
    (hA_ax : ∀ r a θ₁ θ₂, ∀ x ∈ endDomain R_inv, A_end S (axialRot5 θ₁ θ₂ x) r a = A_end S x r a)
    (r : Fin 3)
    (hom_sm : ∀ i : Fin 5, ContDiffOn ℝ ∞ (omegaComp S r i) (endDomain R_inv))
    (hom_dec : ∀ i : Fin 5, SmoothAsymptoticDecay β R_inv (omegaComp S r i)) :
    (∀ x ∈ endDomain R_inv, HasFDerivAt (psiPotential S r) (-omegaCLM S r x) x) ∧
    ContDiffOn ℝ ∞ (psiPotential S r) (endDomain R_inv) := by
  have hR_pos : 0 < R_inv := lt_of_lt_of_le (by linarith [R0End_pos S]) hR_ge
  have hC0 : ∀ i : Fin 5, ∃ C ≥ 0, ∀ y ∈ endDomain R_inv,
      |omegaComp S r i y| ≤ C * spatialRadius y ^ (-β) := fun i => by
    obtain ⟨C, hC⟩ := hom_dec i 0
    refine ⟨max C 0, le_max_right _ _, fun y hy => ?_⟩
    have h := hC y hy
    simp only [Nat.cast_zero, sub_zero, norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (spatialRadius_nonneg y) _))
  have hC1 : ∀ i : Fin 5, ∃ C ≥ 0, ∀ y ∈ endDomain R_inv,
      ‖fderiv ℝ (omegaComp S r i) y‖ ≤ C * spatialRadius y ^ (-β - 1) := fun i => by
    obtain ⟨C, hC⟩ := hom_dec i 1
    refine ⟨max C 0, le_max_right _ _, fun y hy => ?_⟩
    have h := hC y hy
    simp only [Nat.cast_one, norm_iteratedFDeriv_one] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (spatialRadius_nonneg y) _))
  choose C0 hC0_nn hC0_bd using hC0
  choose C1 hC1_nn hC1_bd using hC1
  have hfd_all : ∀ x₀ ∈ endDomain R_inv, HasFDerivAt (psiPotential S r) (-omegaCLM S r x₀) x₀ := by
    intro x₀ hx₀
    have hrx₀ : R_inv < spatialRadius x₀ := hx₀
    let rMin : ℝ := (R_inv + spatialRadius x₀) / 2
    have hrMin_gt : R_inv < rMin := by dsimp only [rMin]; linarith
    have hrMin_lt : rMin < spatialRadius x₀ := by dsimp only [rMin]; linarith
    have hrMin_pos : 0 < rMin := lt_trans hR_pos hrMin_gt
    let s : Set Coord5 := {x : Coord5 | rMin < spatialRadius x ∧ ‖x‖ < ‖x₀‖ + 1}
    have hs_open : IsOpen s :=
      (isOpen_lt continuous_const continuous_spatialRadius).inter (isOpen_lt continuous_norm continuous_const)
    have hx₀_s : x₀ ∈ s := ⟨hrMin_lt, by linarith⟩
    have hs_sub : ∀ x ∈ s, ∀ t ∈ Set.Ici (1 : ℝ), scaleSpatial t x ∈ endDomain R_inv := fun x hx t ht => by
      show R_inv < spatialRadius (scaleSpatial t x)
      rw [spatialRadius_scaleSpatial (by linarith [Set.mem_Ici.mp ht])]
      have h1 : 1 * rMin ≤ t * spatialRadius x :=
        mul_le_mul (Set.mem_Ici.mp ht) hx.1.le hrMin_pos.le (by linarith [Set.mem_Ici.mp ht])
      linarith
    let proj5 : Fin 5 → (Coord5 →L[ℝ] ℝ) := fun i =>
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 => ℝ) i
    let F' : Coord5 → ℝ → (Coord5 →L[ℝ] ℝ) := fun x t =>
      ∑ i : Fin 5,
        (x i • ((fderiv ℝ (omegaComp S r i) (scaleSpatial t x)).comp (scaleSpatial t)) +
         omegaComp S r i (scaleSpatial t x) • proj5 i)
    have hdiff_F : ∀ t ∈ Set.Ioi (1 : ℝ), ∀ x ∈ s,
        HasFDerivAt (fun y => psiIntegrand S r y t) (F' x t) x := fun t ht x hx => by
      have htx : scaleSpatial t x ∈ endDomain R_inv := hs_sub x hx t ht.le
      refine HasFDerivAt.fun_sum fun i _ => ?_
      have hd_om : DifferentiableAt ℝ (omegaComp S r i) (scaleSpatial t x) :=
        ((hom_sm i).contDiffAt ((isOpen_endDomain R_inv).mem_nhds htx)).differentiableAt (by simp)
      have h1 : HasFDerivAt (fun y => omegaComp S r i (scaleSpatial t y))
          ((fderiv ℝ (omegaComp S r i) (scaleSpatial t x)).comp (scaleSpatial t)) x :=
        hd_om.hasFDerivAt.comp x (scaleSpatial t).hasFDerivAt
      have h2 : HasFDerivAt (fun y : Coord5 => y i) (proj5 i) x := (proj5 i).hasFDerivAt
      convert h1.fun_mul h2 using 1
      ext v; simp [add_comm]
    let M : ℝ := ∑ i : Fin 5,
      ((‖x₀‖ + 1) * (C1 i * rMin ^ (-β - 1)) + C0 i * rMin ^ (-β))
    have hbound : ∀ t ∈ Set.Ioi (1 : ℝ), ∀ x ∈ s, ‖F' x t‖ ≤ M * t ^ (-β) := by
      intro t ht x hx
      have ht1 : 1 ≤ t := ht.le
      have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht1
      have htx : scaleSpatial t x ∈ endDomain R_inv := hs_sub x hx t ht1
      have hrx_ge : rMin ≤ spatialRadius x := hx.1.le
      have h_rpow0 : spatialRadius (scaleSpatial t x) ^ (-β) ≤ rMin ^ (-β) * t ^ (-β) := by
        rw [spatialRadius_scaleSpatial ht_pos.le, Real.mul_rpow ht_pos.le (spatialRadius_nonneg x), mul_comm]
        exact mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow_of_nonpos hrMin_pos hrx_ge (by linarith)) (Real.rpow_nonneg ht_pos.le _)
      have h_rpow1 : spatialRadius (scaleSpatial t x) ^ (-β - 1) ≤ rMin ^ (-β - 1) * t ^ (-β - 1) := by
        rw [spatialRadius_scaleSpatial ht_pos.le, Real.mul_rpow ht_pos.le (spatialRadius_nonneg x), mul_comm]
        exact mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow_of_nonpos hrMin_pos hrx_ge (by linarith)) (Real.rpow_nonneg ht_pos.le _)
      have ht_mul : t ^ (-β - 1) * t = t ^ (-β) := by
        calc t ^ (-β - 1) * t = t ^ (-β - 1) * t ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = t ^ ((-β - 1) + 1) := (Real.rpow_add ht_pos _ _).symm
          _ = t ^ (-β) := by congr 1; ring
      dsimp only [F', M]
      rw [Finset.sum_mul]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      have hxi : |x i| ≤ ‖x₀‖ + 1 := (norm_le_pi_norm x i).trans hx.2.le
      have hproj : ‖proj5 i‖ ≤ 1 :=
        ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by rw [one_mul]; exact norm_le_pi_norm v i
      have hterm1 : ‖x i • ((fderiv ℝ (omegaComp S r i) (scaleSpatial t x)).comp (scaleSpatial t))‖ ≤
          (‖x₀‖ + 1) * (C1 i * rMin ^ (-β - 1)) * t ^ (-β) := by
        rw [norm_smul, Real.norm_eq_abs]
        have hcomp_le : ‖(fderiv ℝ (omegaComp S r i) (scaleSpatial t x)).comp (scaleSpatial t)‖ ≤
            (C1 i * rMin ^ (-β - 1)) * t ^ (-β) := by
          calc ‖(fderiv ℝ (omegaComp S r i) (scaleSpatial t x)).comp (scaleSpatial t)‖
              ≤ ‖fderiv ℝ (omegaComp S r i) (scaleSpatial t x)‖ * ‖scaleSpatial t‖ :=
                ContinuousLinearMap.opNorm_comp_le _ _
            _ ≤ (C1 i * spatialRadius (scaleSpatial t x) ^ (-β - 1)) * t :=
                mul_le_mul (hC1_bd i _ htx) (scaleSpatial_opNorm_le ht1) (norm_nonneg _)
                  (mul_nonneg (hC1_nn i) (Real.rpow_nonneg (spatialRadius_nonneg _) _))
            _ ≤ (C1 i * (rMin ^ (-β - 1) * t ^ (-β - 1))) * t :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h_rpow1 (hC1_nn i)) ht_pos.le
            _ = (C1 i * rMin ^ (-β - 1)) * (t ^ (-β - 1) * t) := by ring
            _ = (C1 i * rMin ^ (-β - 1)) * t ^ (-β) := by rw [ht_mul]
        calc |x i| * ‖(fderiv ℝ (omegaComp S r i) (scaleSpatial t x)).comp (scaleSpatial t)‖
            ≤ (‖x₀‖ + 1) * ((C1 i * rMin ^ (-β - 1)) * t ^ (-β)) :=
              mul_le_mul hxi hcomp_le (norm_nonneg _) (by positivity)
          _ = (‖x₀‖ + 1) * (C1 i * rMin ^ (-β - 1)) * t ^ (-β) := by ring
      have hterm2 : ‖omegaComp S r i (scaleSpatial t x) • proj5 i‖ ≤
          C0 i * rMin ^ (-β) * t ^ (-β) := by
        rw [norm_smul, Real.norm_eq_abs]
        calc |omegaComp S r i (scaleSpatial t x)| * ‖proj5 i‖
            ≤ (C0 i * spatialRadius (scaleSpatial t x) ^ (-β)) * 1 :=
              mul_le_mul (hC0_bd i _ htx) hproj (norm_nonneg _)
                (mul_nonneg (hC0_nn i) (Real.rpow_nonneg (spatialRadius_nonneg _) _))
          _ = C0 i * spatialRadius (scaleSpatial t x) ^ (-β) := mul_one _
          _ ≤ C0 i * (rMin ^ (-β) * t ^ (-β)) := mul_le_mul_of_nonneg_left h_rpow0 (hC0_nn i)
          _ = C0 i * rMin ^ (-β) * t ^ (-β) := by ring
      calc ‖x i • ((fderiv ℝ (omegaComp S r i) (scaleSpatial t x)).comp (scaleSpatial t)) +
            omegaComp S r i (scaleSpatial t x) • proj5 i‖
          ≤ ‖x i • ((fderiv ℝ (omegaComp S r i) (scaleSpatial t x)).comp (scaleSpatial t))‖ +
            ‖omegaComp S r i (scaleSpatial t x) • proj5 i‖ := norm_add_le _ _
        _ ≤ (‖x₀‖ + 1) * (C1 i * rMin ^ (-β - 1)) * t ^ (-β) + C0 i * rMin ^ (-β) * t ^ (-β) :=
            add_le_add hterm1 hterm2
        _ = ((‖x₀‖ + 1) * (C1 i * rMin ^ (-β - 1)) + C0 i * rMin ^ (-β)) * t ^ (-β) := by ring
    have hcont_sc : ∀ x : Coord5, Continuous (fun t : ℝ => scaleSpatial t x) := fun x => by
      refine continuous_pi fun i => ?_
      fin_cases i
      · exact continuous_const
      · exact continuous_id.mul continuous_const
      · exact continuous_id.mul continuous_const
      · exact continuous_id.mul continuous_const
      · exact continuous_id.mul continuous_const
    have hF_cont : ∀ x ∈ s, ContinuousOn (psiIntegrand S r x) (Set.Ioi (1 : ℝ)) := fun x hx =>
      continuousOn_finsetSum Finset.univ fun i _ =>
        ((hom_sm i).continuousOn.comp (hcont_sc x).continuousOn (fun t ht => hs_sub x hx t ht.le)).mul continuousOn_const
    have hF_int : IntegrableOn (psiIntegrand S r x₀) (Set.Ioi (1 : ℝ)) := by
      let M0 : ℝ := ∑ i : Fin 5, C0 i * rMin ^ (-β) * ‖x₀‖
      have hdom : IntegrableOn (fun t : ℝ => M0 * t ^ (-β)) (Set.Ioi (1 : ℝ)) :=
        (integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one).const_mul M0
      refine hdom.mono' ((hF_cont x₀ hx₀_s).aestronglyMeasurable measurableSet_Ioi) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have htx := hs_sub x₀ hx₀_s t ht.le
      have ht_pos : 0 < t := lt_trans zero_lt_one ht
      have h_rpow0 : spatialRadius (scaleSpatial t x₀) ^ (-β) ≤ rMin ^ (-β) * t ^ (-β) := by
        rw [spatialRadius_scaleSpatial ht_pos.le, Real.mul_rpow ht_pos.le (spatialRadius_nonneg x₀), mul_comm]
        exact mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow_of_nonpos hrMin_pos hrMin_lt.le (by linarith)) (Real.rpow_nonneg ht_pos.le _)
      dsimp only [psiIntegrand, M0]
      rw [Finset.sum_mul]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [Real.norm_eq_abs, abs_mul]
      calc |omegaComp S r i (scaleSpatial t x₀)| * |x₀ i|
          ≤ (C0 i * spatialRadius (scaleSpatial t x₀) ^ (-β)) * ‖x₀‖ :=
            mul_le_mul (hC0_bd i _ htx) (norm_le_pi_norm x₀ i) (abs_nonneg _)
              (mul_nonneg (hC0_nn i) (Real.rpow_nonneg (spatialRadius_nonneg _) _))
        _ ≤ (C0 i * (rMin ^ (-β) * t ^ (-β))) * ‖x₀‖ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h_rpow0 (hC0_nn i)) (norm_nonneg _)
        _ = C0 i * rMin ^ (-β) * ‖x₀‖ * t ^ (-β) := by ring
    have hF'_cont : ContinuousOn (F' x₀) (Set.Ioi (1 : ℝ)) := by
      refine continuousOn_finsetSum Finset.univ fun i _ => ?_
      have hfd_c : ContinuousOn (fun t : ℝ => fderiv ℝ (omegaComp S r i) (scaleSpatial t x₀)) (Set.Ioi (1 : ℝ)) :=
        ((hom_sm i).fderiv_of_isOpen (m := ∞) (isOpen_endDomain R_inv) (by simp)).continuousOn.comp
          (hcont_sc x₀).continuousOn (fun t ht => hs_sub x₀ hx₀_s t ht.le)
      have hsc_c : Continuous (fun t : ℝ => scaleSpatial t) := by
        let e_sp : Coord5 →L[ℝ] Coord5 :=
          ({ toFun := fun v => ![0, v 1, v 2, v 3, v 4]
             map_add' := fun a b => by ext k; fin_cases k <;> simp
             map_smul' := fun c a => by ext k; fin_cases k <;> simp } : Coord5 →ₗ[ℝ] Coord5).toContinuousLinearMap
        let e_0 : Coord5 →L[ℝ] Coord5 :=
          ({ toFun := fun v => ![v 0, 0, 0, 0, 0]
             map_add' := fun a b => by ext k; fin_cases k <;> simp
             map_smul' := fun c a => by ext k; fin_cases k <;> simp } : Coord5 →ₗ[ℝ] Coord5).toContinuousLinearMap
        have heq : (fun t : ℝ => scaleSpatial t) = fun t => e_0 + t • e_sp := by
          ext t v k; fin_cases k <;> simp [scaleSpatial, e_0, e_sp]
        rw [heq]; fun_prop
      have hcomp_c : ContinuousOn (fun t : ℝ => (fderiv ℝ (omegaComp S r i) (scaleSpatial t x₀)).comp (scaleSpatial t))
          (Set.Ioi (1 : ℝ)) :=
        (ContinuousLinearMap.compL ℝ Coord5 Coord5 ℝ).continuous₂.comp_continuousOn (hfd_c.prodMk hsc_c.continuousOn)
      have hom_c : ContinuousOn (fun t : ℝ => omegaComp S r i (scaleSpatial t x₀)) (Set.Ioi (1 : ℝ)) :=
        (hom_sm i).continuousOn.comp (hcont_sc x₀).continuousOn (fun t ht => hs_sub x₀ hx₀_s t ht.le)
      exact ((continuousOn_const (c := (x₀ i : ℝ))).smul hcomp_c).add
        (hom_c.smul (continuousOn_const (c := proj5 i)))
    have hbound_int : IntegrableOn (fun t : ℝ => M * t ^ (-β)) (Set.Ioi (1 : ℝ)) :=
      (integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one).const_mul M
    have hparam : HasFDerivAt (psiPotential S r) (∫ t in Set.Ioi (1 : ℝ), F' x₀ t) x₀ := by
      refine hasFDerivAt_integral_of_dominated_of_fderiv_le (hs := hs_open.mem_nhds hx₀_s)
        (bound := fun t => M * t ^ (-β)) ?_ hF_int
        (hF'_cont.aestronglyMeasurable measurableSet_Ioi) ?_ hbound_int ?_
      · filter_upwards [hs_open.mem_nhds hx₀_s] with x hx
        exact (hF_cont x hx).aestronglyMeasurable measurableSet_Ioi
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        exact hbound t ht
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        exact hdiff_F t ht
    have hF'_int : IntegrableOn (F' x₀) (Set.Ioi (1 : ℝ)) :=
      hbound_int.mono' (hF'_cont.aestronglyMeasurable measurableSet_Ioi)
        (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht; exact hbound t ht x₀ hx₀_s)
    have hint_eq := psiPotential_integral_eq_neg_omega S hR_ge hβ hdet hA_sm hA_t hA_ax r hom_sm
      hC0_nn hC0_bd hx₀ (fun _ => rfl) hF'_int
    rwa [hint_eq] at hparam
  have hom_clm_sm : ContDiffOn ℝ ∞ (fun x => -omegaCLM S r x) (endDomain R_inv) := by
    unfold omegaCLM
    refine (ContDiffOn.sum fun i _ => ?_).neg
    exact (hom_sm i).smul contDiffOn_const
  have hpsi_sm : ContDiffOn ℝ ∞ (psiPotential S r) (endDomain R_inv) := by
    rw [show (∞ : WithTop ℕ∞) = ∞ + 1 by simp]
    rw [contDiffOn_succ_iff_fderiv_of_isOpen (isOpen_endDomain R_inv)]
    refine ⟨fun x hx => (hfd_all x hx).differentiableAt.differentiableWithinAt,
      fun h => (WithTop.coe_ne_top h).elim, ?_⟩
    exact hom_clm_sm.congr fun x hx => (hfd_all x hx).fderiv
  exact ⟨hfd_all, hpsi_sm⟩

/-! ## Section 4: Circularized End Map `circEndMap`, Pullback `U_shift`, Decay, Diffeo & Assembly -/

/-- Coordinate shift `shiftMap S x = timeShift5 (ψ₀ x) (axialRot5 (ψ₁ x) (ψ₂ x) x)`. -/
def shiftMap (S : SmoothVacuumBlackHoleExterior) (x : Coord5) : Coord5 :=
  timeShift5 (psiPotential S 0 x) (axialRot5 (psiPotential S 1 x) (psiPotential S 2 x) x)

/-- Asymptotically circularized end map `circEndMap S x = S.endChart (shiftMap S x)`. -/
def circEndMap (S : SmoothVacuumBlackHoleExterior) (x : Coord5) : S.M :=
  S.endChart (shiftMap S x)

/-- Tangent shear linear map `U_shift S x v = v - ∑ r, ω_r(x)(v) • Kcoord r x` at `x`. -/
def U_shift (S : SmoothVacuumBlackHoleExterior) (x : Coord5) : Coord5 →L[ℝ] Coord5 :=
  ContinuousLinearMap.id ℝ Coord5 -
    ∑ r : Fin 3, (omegaCLM S r x).smulRight (Kcoord r x)

theorem U_shift_apply (S : SmoothVacuumBlackHoleExterior) (x v : Coord5) :
    U_shift S x v = v - ∑ r : Fin 3, (∑ i : Fin 5, omegaComp S r i x * v i) • Kcoord r x := by
  simp [U_shift, omegaCLM_apply]

private theorem U_shift_coord (S : SmoothVacuumBlackHoleExterior) (x v : Coord5) :
    (U_shift S x v 0 = v 0 - omegaCLM S 0 x v) ∧
    (U_shift S x v 1 = v 1 + x 2 * omegaCLM S 1 x v) ∧
    (U_shift S x v 2 = v 2 - x 1 * omegaCLM S 1 x v) ∧
    (U_shift S x v 3 = v 3 + x 4 * omegaCLM S 2 x v) ∧
    (U_shift S x v 4 = v 4 - x 3 * omegaCLM S 2 x v) := by
  have hK : ∀ k : Fin 5,
      U_shift S x v k = v k - (omegaCLM S 0 x v * Kcoord 0 x k +
        omegaCLM S 1 x v * Kcoord 1 x k + omegaCLM S 2 x v * Kcoord 2 x k) := fun k => by
    simp [U_shift, Fin.sum_univ_three]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [hK, Kcoord]
  · simp [hK, Kcoord]; ring
  · simp [hK, Kcoord]; ring
  · simp [hK, Kcoord]; ring
  · simp [hK, Kcoord]; ring

theorem spatialRadius_shiftMap (S : SmoothVacuumBlackHoleExterior) (x : Coord5) :
    spatialRadius (shiftMap S x) = spatialRadius x := by
  unfold shiftMap
  rw [spatialRadius_timeShift5, spatialRadius_axialRot5]

/-- **Pullback Identity & Derivative Factorization for `circEndMap`:**
At every `x₀ ∈ endDomain R_inv`, letting `Φ₀ p := S.stationFlow (ψ₀ x₀) (S.axialFlow (ψ₁ x₀) (ψ₂ x₀) p)`,
we have:
1. `mfderiv (circEndMap S) x₀ v = mfderiv Φ₀ (S.endChart x₀) (mfderiv S.endChart x₀ (U_shift S x₀ v))`.
2. `S.g.form (circEndMap S x₀) (mfderiv (circEndMap S) x₀ u) (mfderiv (circEndMap S) x₀ v) =
    gEnd S x₀ (U_shift S x₀ u) (U_shift S x₀ v)`! -/
theorem circEndMap_deriv_and_metric (S : SmoothVacuumBlackHoleExterior) {R_inv : ℝ}
    (hR_ge : 4 * R0End S ≤ R_inv)
    (hpsi_fd : ∀ r : Fin 3, ∀ x ∈ endDomain R_inv,
      HasFDerivAt (psiPotential S r) (-omegaCLM S r x) x)
    {x₀ : Coord5} (hx₀ : x₀ ∈ endDomain R_inv) :
    let Φ₀ : S.M → S.M := fun p =>
      S.stationFlow (psiPotential S 0 x₀) (S.axialFlow (psiPotential S 1 x₀) (psiPotential S 2 x₀) p)
    (∀ v : Coord5,
      mfderiv 𝓘(ℝ, Coord5) IC₅ (circEndMap S) x₀ v =
        mfderiv IC₅ IC₅ Φ₀ (S.endChart x₀)
          (mfderiv 𝓘(ℝ, Coord5) IC₅ S.endChart x₀ (U_shift S x₀ v))) ∧
    (∀ u v : Coord5,
      S.g.form (circEndMap S x₀)
        (mfderiv 𝓘(ℝ, Coord5) IC₅ (circEndMap S) x₀ u)
        (mfderiv 𝓘(ℝ, Coord5) IC₅ (circEndMap S) x₀ v) =
      gEnd S x₀ (U_shift S x₀ u) (U_shift S x₀ v)) := by
  intro Φ₀
  have hsub : endDomain R_inv ⊆ endDomain S.R_end :=
    endDomain_subset_endDomain (le_trans (R0End_ge_Rend S) (by linarith [R0End_pos S]))
  let s₀ := psiPotential S 0 x₀
  let θ₁₀ := psiPotential S 1 x₀
  let θ₂₀ := psiPotential S 2 x₀
  let Δmap : Coord5 → Coord5 := fun x =>
    timeShift5 (psiPotential S 0 x - s₀)
      (axialRot5 (psiPotential S 1 x - θ₁₀) (psiPotential S 2 x - θ₂₀) x)
  have hΔ_x₀ : Δmap x₀ = x₀ := by
    dsimp only [Δmap, s₀, θ₁₀, θ₂₀]
    simp only [sub_self, axialRot5_zero]
    ext i; fin_cases i <;> simp [timeShift5]
  -- `circEndMap S =ᶠ[𝓝 x₀] Φ₀ ∘ S.endChart ∘ Δmap`!
  have hev_map : circEndMap S =ᶠ[𝓝 x₀] (fun x => Φ₀ (S.endChart (Δmap x))) := by
    filter_upwards [(isOpen_endDomain R_inv).mem_nhds hx₀] with x hx
    have hx_end : x ∈ endDomain S.R_end := hsub hx
    have hΔ_end : Δmap x ∈ endDomain S.R_end := by
      show S.R_end < spatialRadius (Δmap x)
      dsimp only [Δmap]; rw [spatialRadius_timeShift5, spatialRadius_axialRot5]; exact hx_end
    have hax_end : axialRot5 (psiPotential S 1 x) (psiPotential S 2 x) x ∈ endDomain S.R_end := by
      show S.R_end < spatialRadius _; rw [spatialRadius_axialRot5]; exact hx_end
    have haxΔ_end : axialRot5 (psiPotential S 1 x - θ₁₀) (psiPotential S 2 x - θ₂₀) x ∈ endDomain S.R_end := by
      show S.R_end < spatialRadius _; rw [spatialRadius_axialRot5]; exact hx_end
    simp only [circEndMap, shiftMap, Φ₀, Δmap]
    rw [S.endChart_station _ _ hax_end, S.endChart_axial _ _ _ hx_end,
        S.endChart_station _ _ haxΔ_end, S.endChart_axial _ _ _ hx_end,
        ← S.flow_comm, ← S.station_add, ← S.axial_add]
    congr 1 <;> [ring; (congr 1 <;> ring)]
  -- Compute `HasFDerivAt Δmap (U_shift S x₀) x₀`!
  have hΔ_fd : HasFDerivAt Δmap (U_shift S x₀) x₀ := by
    have hp : ∀ i : Fin 5, HasFDerivAt (fun x : Coord5 => x i)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 => ℝ) i) x₀ :=
      fun i => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 => ℝ) i).hasFDerivAt
    have hdψ : ∀ r : Fin 3, HasFDerivAt (fun x => psiPotential S r x - psiPotential S r x₀)
        (-omegaCLM S r x₀) x₀ := fun r => (hpsi_fd r x₀ hx₀).sub_const _
    have hU_pi : U_shift S x₀ = ContinuousLinearMap.pi fun i =>
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 => ℝ) i).comp (U_shift S x₀) := by
      ext v i; rfl
    rw [hU_pi, hasFDerivAt_pi]; intro i
    fin_cases i
    · change HasFDerivAt (fun x => Δmap x 0)
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 => ℝ) (0 : Fin 5)).comp (U_shift S x₀)) x₀
      have heq : (fun x => Δmap x 0) = fun x => x 0 + (psiPotential S 0 x - s₀) := by
        ext x; simp [Δmap, timeShift5_apply, axialRot5]
      rw [heq]
      exact hasFDerivAt_eq_fderiv ((hp 0).fun_add (hdψ 0)) (by
        ext v; simp [(U_shift_coord S x₀ v).1]; ring)
    · change HasFDerivAt (fun x => Δmap x 1)
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 => ℝ) (1 : Fin 5)).comp (U_shift S x₀)) x₀
      have heq : (fun x => Δmap x 1) = fun x =>
          Real.cos (psiPotential S 1 x - θ₁₀) * x 1 - Real.sin (psiPotential S 1 x - θ₁₀) * x 2 := by
        ext x; simp [Δmap, timeShift5_apply, axialRot5]
      rw [heq]
      have hcos := (Real.hasDerivAt_cos (psiPotential S 1 x₀ - θ₁₀)).comp_hasFDerivAt x₀ (hdψ 1)
      have hsin := (Real.hasDerivAt_sin (psiPotential S 1 x₀ - θ₁₀)).comp_hasFDerivAt x₀ (hdψ 1)
      exact hasFDerivAt_eq_fderiv ((hcos.fun_mul (hp 1)).fun_sub (hsin.fun_mul (hp 2))) (by
        ext v; simp [θ₁₀, (U_shift_coord S x₀ v).2.1, Function.comp_apply])
    · change HasFDerivAt (fun x => Δmap x 2)
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 => ℝ) (2 : Fin 5)).comp (U_shift S x₀)) x₀
      have heq : (fun x => Δmap x 2) = fun x =>
          Real.sin (psiPotential S 1 x - θ₁₀) * x 1 + Real.cos (psiPotential S 1 x - θ₁₀) * x 2 := by
        ext x; simp [Δmap, timeShift5_apply, axialRot5]
      rw [heq]
      have hsin := (Real.hasDerivAt_sin (psiPotential S 1 x₀ - θ₁₀)).comp_hasFDerivAt x₀ (hdψ 1)
      have hcos := (Real.hasDerivAt_cos (psiPotential S 1 x₀ - θ₁₀)).comp_hasFDerivAt x₀ (hdψ 1)
      exact hasFDerivAt_eq_fderiv ((hsin.fun_mul (hp 1)).fun_add (hcos.fun_mul (hp 2))) (by
        ext v; simp [θ₁₀, (U_shift_coord S x₀ v).2.2.1, Function.comp_apply]; ring)
    · change HasFDerivAt (fun x => Δmap x 3)
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 => ℝ) (3 : Fin 5)).comp (U_shift S x₀)) x₀
      have heq : (fun x => Δmap x 3) = fun x =>
          Real.cos (psiPotential S 2 x - θ₂₀) * x 3 - Real.sin (psiPotential S 2 x - θ₂₀) * x 4 := by
        ext x; simp [Δmap, timeShift5_apply, axialRot5]
      rw [heq]
      have hcos := (Real.hasDerivAt_cos (psiPotential S 2 x₀ - θ₂₀)).comp_hasFDerivAt x₀ (hdψ 2)
      have hsin := (Real.hasDerivAt_sin (psiPotential S 2 x₀ - θ₂₀)).comp_hasFDerivAt x₀ (hdψ 2)
      exact hasFDerivAt_eq_fderiv ((hcos.fun_mul (hp 3)).fun_sub (hsin.fun_mul (hp 4))) (by
        ext v; simp [θ₂₀, (U_shift_coord S x₀ v).2.2.2.1, Function.comp_apply])
    · change HasFDerivAt (fun x => Δmap x 4)
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 => ℝ) (4 : Fin 5)).comp (U_shift S x₀)) x₀
      have heq : (fun x => Δmap x 4) = fun x =>
          Real.sin (psiPotential S 2 x - θ₂₀) * x 3 + Real.cos (psiPotential S 2 x - θ₂₀) * x 4 := by
        ext x; simp [Δmap, timeShift5_apply, axialRot5]
      rw [heq]
      have hsin := (Real.hasDerivAt_sin (psiPotential S 2 x₀ - θ₂₀)).comp_hasFDerivAt x₀ (hdψ 2)
      have hcos := (Real.hasDerivAt_cos (psiPotential S 2 x₀ - θ₂₀)).comp_hasFDerivAt x₀ (hdψ 2)
      exact hasFDerivAt_eq_fderiv ((hsin.fun_mul (hp 3)).fun_add (hcos.fun_mul (hp 4))) (by
        ext v; simp [θ₂₀, (U_shift_coord S x₀ v).2.2.2.2, Function.comp_apply]; ring)
  have hΦ₀_sm : ContMDiff IC₅ IC₅ ∞ Φ₀ :=
    (stationFlow_contMDiff S _).comp (axialFlow_contMDiff S _ _)
  have hmd_e : MDifferentiableAt 𝓘(ℝ, Coord5) IC₅ S.endChart x₀ :=
    (S.endChart_smooth.contMDiffAt ((isOpen_endDomain S.R_end).mem_nhds (hsub hx₀))).mdifferentiableAt (by simp)
  have hΦ₀_isom : ∀ p a b,
      S.g.form (Φ₀ p) (mfderiv IC₅ IC₅ Φ₀ p a) (mfderiv IC₅ IC₅ Φ₀ p b) = S.g.form p a b := fun p a b => by
    have hcomp_p : ∀ v, mfderiv IC₅ IC₅ Φ₀ p v =
        mfderiv IC₅ IC₅ (S.stationFlow s₀) (S.axialFlow θ₁₀ θ₂₀ p)
          (mfderiv IC₅ IC₅ (S.axialFlow θ₁₀ θ₂₀) p v) := fun v =>
      mfderiv_comp_apply (g := S.stationFlow s₀) (f := S.axialFlow θ₁₀ θ₂₀) p
        ((stationFlow_contMDiff S s₀).mdifferentiable (by simp) _)
        ((axialFlow_contMDiff S θ₁₀ θ₂₀).mdifferentiable (by simp) _) v
    change S.g.form (S.stationFlow s₀ (S.axialFlow θ₁₀ θ₂₀ p)) _ _ = _
    rw [hcomp_p a, hcomp_p b, S.station_isom, S.axial_isom]
  -- Evaluate `mfderiv (Φ₀ ∘ S.endChart ∘ Δmap) x₀ v`!
  have hcomp_rhs : ∀ v : Coord5,
      mfderiv 𝓘(ℝ, Coord5) IC₅ (fun x => Φ₀ (S.endChart (Δmap x))) x₀ v =
        mfderiv IC₅ IC₅ Φ₀ (S.endChart (Δmap x₀))
          (mfderiv 𝓘(ℝ, Coord5) IC₅ S.endChart (Δmap x₀) (U_shift S x₀ v)) := fun v => by
    have hmd_eΔ : MDifferentiableAt 𝓘(ℝ, Coord5) IC₅ S.endChart (Δmap x₀) := by rw [hΔ_x₀]; exact hmd_e
    have hmd_eΔc : MDifferentiableAt 𝓘(ℝ, Coord5) IC₅ (S.endChart ∘ Δmap) x₀ :=
      hmd_eΔ.comp x₀ hΔ_fd.differentiableAt.mdifferentiableAt
    have h1 := mfderiv_comp_apply (g := Φ₀) (f := S.endChart ∘ Δmap) x₀
      (hΦ₀_sm.mdifferentiable (by simp) _) hmd_eΔc v
    have h2 := mfderiv_comp_apply (g := S.endChart) (f := Δmap) x₀ hmd_eΔ
      hΔ_fd.differentiableAt.mdifferentiableAt v
    have hΔv : mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) Δmap x₀ v = U_shift S x₀ v := by
      rw [mfderiv_eq_fderiv, hΔ_fd.fderiv]; rfl
    rw [hΔv] at h2
    exact h1.trans (congrArg (mfderiv IC₅ IC₅ Φ₀ (S.endChart (Δmap x₀))) h2)
  -- Notice `circEndMap S x₀ = Φ₀ (S.endChart x₀)`!
  have hpt_glob : circEndMap S x₀ = Φ₀ (S.endChart x₀) := by
    have h1 := hev_map.self_of_nhds; dsimp only at h1; rwa [hΔ_x₀] at h1
  constructor
  · -- Note: `circEndMap S x₀ = Φ₀ (S.endChart x₀)`, wait: both sides have type `TangentSpace IC₅ (circEndMap S x₀)`
    -- vs `TangentSpace IC₅ (Φ₀ (S.endChart x₀))` — they are ONLY propositionally equal unless we prove `circEndMap S = Φ₀ ∘ S.endChart ∘ Δmap`?
    -- Wait: in the theorem statement, the LHS has type `TangentSpace IC₅ (circEndMap S x₀)` and the RHS has type
    -- `TangentSpace IC₅ (Φ₀ (S.endChart x₀))`! Since `TangentSpace IC₅ p = Coord5` is defeq to `Coord5` (a normed space!),
    -- wait: is `TangentSpace IC₅ p` defeq to `Coord5`?! YES! `TangentSpace 𝓘(ℝ, Coord5) p = Coord5` IS DEFQ!
    intro v
    have h1 := congrArg (fun T => T v) (hev_map.mfderiv_eq (I := 𝓘(ℝ, Coord5)) (I' := IC₅))
    have hcomp_v := hcomp_rhs v
    have haux_Δ : ∀ {y : Coord5} (hy : y = x₀) (w : Coord5),
        mfderiv IC₅ IC₅ Φ₀ (S.endChart y) (mfderiv 𝓘(ℝ, Coord5) IC₅ S.endChart y w) =
          mfderiv IC₅ IC₅ Φ₀ (S.endChart x₀) (mfderiv 𝓘(ℝ, Coord5) IC₅ S.endChart x₀ w) := by
      rintro _ rfl _; rfl
    rw [haux_Δ hΔ_x₀] at hcomp_v
    have haux_cast : ∀ {p q : S.M} (hpq : p = q) (w : TangentSpace IC₅ q),
        ((tangentSpaceCast IC₅ q p w : TangentSpace IC₅ p) : Coord5) = (w : Coord5) := by
      rintro _ _ rfl _; rfl
    have hpt_ev : circEndMap S x₀ = Φ₀ (S.endChart (Δmap x₀)) := hev_map.self_of_nhds
    exact (congrArg (fun x : TangentSpace IC₅ (circEndMap S x₀) => (x : Coord5)) h1).trans
      ((haux_cast hpt_ev _).trans hcomp_v)
  · intro u v
    rw [metric_eq_of_eventuallyEq S hev_map u v, hcomp_rhs u, hcomp_rhs v, hΦ₀_isom]
    have haux_g : ∀ {y : Coord5} (hy : y = x₀) (a b : Coord5),
        S.g.form (S.endChart y)
          (mfderiv 𝓘(ℝ, Coord5) IC₅ S.endChart y a)
          (mfderiv 𝓘(ℝ, Coord5) IC₅ S.endChart y b) =
        gEnd S x₀ a b := by
      rintro _ rfl _ _; rfl
    exact haux_g hΔ_x₀ _ _

/-- **Main Theorem of Module 3 (`CircularEndChart S`):**
Every smooth 5D asymptotically flat stationary bi-axisymmetric pure-vacuum black hole exterior
admits an asymptotically circularized smooth end diffeomorphism `CircularEndChart S`. -/
theorem circularEndChart_exists (S : SmoothVacuumBlackHoleExterior) :
    Nonempty (CircularEndChart S) := by
  obtain ⟨R_inv, hR_ge4, hdet_neg, hA_sm, hA_t, hA_ax, hom0_dec, hom1_dec, hom2_dec, hom_sm⟩ :=
    exists_R_inv_omega_data S
  have hR0_ge1 : 1 ≤ R0End S := R0End_ge_one S
  have hR_ge1 : 1 ≤ R_inv := by linarith
  have hR_pos : 0 < R_inv := by linarith
  have hα2 : 2 ≤ S.α_decay := S.α_decay_ge
  let α := S.α_decay
  -- 1. Differentiability & smoothness of all 3 potentials `psiPotential S r` on `endDomain R_inv`
  have hpsi0 := psiPotential_hasFDerivAt_and_smooth S hR_ge4 hα2 hdet_neg hA_sm hA_t hA_ax 0
    (hom_sm 0) hom0_dec
  have hpsi1 := psiPotential_hasFDerivAt_and_smooth S hR_ge4 (by linarith) hdet_neg hA_sm hA_t hA_ax 1
    (hom_sm 1) hom1_dec
  have hpsi2 := psiPotential_hasFDerivAt_and_smooth S hR_ge4 (by linarith) hdet_neg hA_sm hA_t hA_ax 2
    (hom_sm 2) hom2_dec
  have hpsi_fd : ∀ r : Fin 3, ∀ x ∈ endDomain R_inv,
      HasFDerivAt (psiPotential S r) (-omegaCLM S r x) x := fun r => by
    fin_cases r
    · exact hpsi0.1
    · exact hpsi1.1
    · exact hpsi2.1
  have hpsi_sm : ∀ r : Fin 3, ContDiffOn ℝ ∞ (psiPotential S r) (endDomain R_inv) := fun r => by
    fin_cases r
    · exact hpsi0.2
    · exact hpsi1.2
    · exact hpsi2.2
  -- 2. Decay `O_∞(r^{-α})` of the perturbation entries `δU i j x := (U_shift S x (Pi.single i 1)) j - (if j = i then 1 else 0)`!
  let δU : Fin 5 → Fin 5 → Coord5 → ℝ := fun i j x =>
    -∑ r : Fin 3, omegaComp S r i x * (Kcoord r x) j
  have hU_entry : ∀ (x : Coord5) (i j : Fin 5),
      (U_shift S x (Pi.single i 1)) j = (if j = i then 1 else 0) + δU i j x := fun x i j => by
    rw [U_shift_apply]
    simp only [δU, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    ring
  have hK_sm : ∀ (r : Fin 3) (j : Fin 5), ContDiffOn ℝ ∞ (fun x => (Kcoord r x) j) (endDomain R_inv) :=
    fun r j => by
      have hx : ∀ k : Fin 5, ContDiffOn ℝ ∞ (fun x : Coord5 => x k) (endDomain R_inv) :=
        fun k => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 => ℝ) k).contDiff.contDiffOn
      fin_cases r <;> fin_cases j <;> dsimp only [Kcoord, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]
      all_goals first | exact contDiffOn_const | exact hx _ | exact (hx _).neg
  have hδU_sm : ∀ i j : Fin 5, ContDiffOn ℝ ∞ (δU i j) (endDomain R_inv) := fun i j =>
    (ContDiffOn.sum fun r _ => (hom_sm r i).mul (hK_sm r j)).neg
  have hδU_dec : ∀ i j : Fin 5, SmoothAsymptoticDecay α R_inv (δU i j) := fun i j => by
    have hterm_dec : ∀ r : Fin 3, SmoothAsymptoticDecay α R_inv (fun x => omegaComp S r i x * (Kcoord r x) j) := by
      intro r
      have hK0_dec : ∀ j' : Fin 5, SmoothAsymptoticDecay 0 R_inv (fun x => (Kcoord 0 x) j') := fun j' => by
        fin_cases j' <;> simp only [Kcoord, Pi.single_apply] <;> exact smoothAsymptoticDecay_const R_inv hR_pos.le _
      have hK1_dec : ∀ j' : Fin 5, SmoothAsymptoticDecay (-1) R_inv (fun x => (Kcoord 1 x) j') := fun j' => by
        fin_cases j' <;> dsimp only [Kcoord, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        · exact smoothAsymptoticDecay_zero (-1) R_inv hR_pos.le
        · exact smoothAsymptoticDecay_neg (smoothAsymptoticDecay_spatial_coord hR_pos 2 (by decide))
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 => ℝ) (2 : Fin 5)).contDiff.contDiffOn
        · exact smoothAsymptoticDecay_spatial_coord hR_pos 1 (by decide)
        · exact smoothAsymptoticDecay_zero (-1) R_inv hR_pos.le
        · exact smoothAsymptoticDecay_zero (-1) R_inv hR_pos.le
      have hK2_dec : ∀ j' : Fin 5, SmoothAsymptoticDecay (-1) R_inv (fun x => (Kcoord 2 x) j') := fun j' => by
        fin_cases j' <;> dsimp only [Kcoord, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        · exact smoothAsymptoticDecay_zero (-1) R_inv hR_pos.le
        · exact smoothAsymptoticDecay_zero (-1) R_inv hR_pos.le
        · exact smoothAsymptoticDecay_zero (-1) R_inv hR_pos.le
        · exact smoothAsymptoticDecay_neg (smoothAsymptoticDecay_spatial_coord hR_pos 4 (by decide))
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 => ℝ) (4 : Fin 5)).contDiff.contDiffOn
        · exact smoothAsymptoticDecay_spatial_coord hR_pos 3 (by decide)
      fin_cases r
      · simpa using smoothAsymptoticDecay_mul hR_pos.le (hom0_dec i) (hK0_dec j) (hom_sm 0 i) (hK_sm 0 j)
      · simpa [show α + 1 + (-1 : ℝ) = α by ring] using
          smoothAsymptoticDecay_mul hR_pos.le (hom1_dec i) (hK1_dec j) (hom_sm 1 i) (hK_sm 1 j)
      · simpa [show α + 1 + (-1 : ℝ) = α by ring] using
          smoothAsymptoticDecay_mul hR_pos.le (hom2_dec i) (hK2_dec j) (hom_sm 2 i) (hK_sm 2 j)
    exact smoothAsymptoticDecay_neg
      (smoothAsymptoticDecay_sum hR_pos.le Finset.univ (fun r _ => hterm_dec r)
        (fun r _ => (hom_sm r i).mul (hK_sm r j)))
      (ContDiffOn.sum fun r _ => (hom_sm r i).mul (hK_sm r j))
  -- 3. Pick `R_circ ≥ R_inv` large enough so `‖U_shift S x - id‖ ≤ 1/2` (hence `U_shift S x` is bijective!)
  have hC_δU : ∀ i j : Fin 5, ∃ C ≥ 0, ∀ x ∈ endDomain R_inv,
      |δU i j x| ≤ C * spatialRadius x ^ (-α) := fun i j => by
    obtain ⟨C, hC⟩ := hδU_dec i j 0
    refine ⟨max C 0, le_max_right _ _, fun x hx => ?_⟩
    have h := hC x hx
    simp only [Nat.cast_zero, sub_zero, norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (spatialRadius_nonneg x) _))
  choose Cδ hCδ_nn hCδ_bd using hC_δU
  let Ctot : ℝ := ∑ i : Fin 5, ∑ j : Fin 5, Cδ i j
  have hCtot_nn : 0 ≤ Ctot := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hCδ_nn i j
  let R_circ : ℝ := max R_inv (2 * Ctot + 1)
  have hRc_ge_inv : R_inv ≤ R_circ := le_max_left _ _
  have hRc_ge1 : 1 ≤ R_circ := le_trans hR_ge1 hRc_ge_inv
  have hRc_pos : 0 < R_circ := lt_of_lt_of_le zero_lt_one hRc_ge1
  have hRc_ge_end : S.R_end ≤ R_circ := le_trans (R0End_ge_Rend S) (by linarith [R0End_pos S])
  have hsub_inv : endDomain R_circ ⊆ endDomain R_inv := endDomain_subset_endDomain hRc_ge_inv
  have hsub_end : endDomain R_circ ⊆ endDomain S.R_end := endDomain_subset_endDomain hRc_ge_end
  -- Prove `U_shift S x` is bijective on `endDomain R_circ`!
  have hU_bij : ∀ x ∈ endDomain R_circ, Function.Bijective (U_shift S x) := fun x hx => by
    have hinj : Function.Injective (U_shift S x) := by
      have hker : ∀ v : Coord5, U_shift S x v = 0 → v = 0 := fun v hv => by
        by_contra hv0
        have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv0
        -- `‖(U_shift S x - id) v‖ ≤ (1/2) ‖v‖`, contradicting `U_shift S x v = 0`!
        have hdiff_v : ∀ j : Fin 5, |(U_shift S x v - v) j| ≤ (1 / 2 : ℝ) * ‖v‖ := fun j => by
          have hexp : (U_shift S x v - v) j = ∑ i : Fin 5, δU i j x * v i := by
            have hv_sum : v = ∑ i : Fin 5, v i • (Pi.single i (1 : ℝ) : Coord5) := by
              ext k; simp [Finset.sum_apply, Pi.single_apply]
            conv_lhs => rw [hv_sum]
            rw [map_sum]
            simp only [map_smul, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
              hU_entry x, mul_add, Finset.sum_add_distrib, Pi.single_apply]
            have h1 : ∑ i : Fin 5, v i * (if j = i then 1 else 0) = v j := by
              simp [mul_ite]
            rw [h1, add_sub_cancel_left]
            exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
          rw [hexp]
          have hr1 : 1 ≤ spatialRadius x := le_trans hRc_ge1 (le_of_lt hx)
          have hr_gt : 2 * Ctot + 1 < spatialRadius x := lt_of_le_of_lt (le_max_right _ _) hx
          have hr_pow : spatialRadius x ^ (-α) ≤ (spatialRadius x)⁻¹ := by
            rw [← Real.rpow_neg_one]; exact Real.rpow_le_rpow_of_exponent_le hr1 (by linarith)
          have hsum_C : ∑ i : Fin 5, |δU i j x| ≤ Ctot * (spatialRadius x)⁻¹ := by
            calc ∑ i : Fin 5, |δU i j x|
                ≤ ∑ i : Fin 5, Cδ i j * spatialRadius x ^ (-α) :=
                  Finset.sum_le_sum fun i _ => hCδ_bd i j x (hsub_inv hx)
              _ = (∑ i : Fin 5, Cδ i j) * spatialRadius x ^ (-α) := (Finset.sum_mul ..).symm
              _ ≤ Ctot * spatialRadius x ^ (-α) := by
                  refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (by linarith) _)
                  dsimp only [Ctot]
                  exact Finset.sum_le_sum fun i _ =>
                    Finset.single_le_sum (fun j' _ => hCδ_nn i j') (Finset.mem_univ j)
              _ ≤ Ctot * (spatialRadius x)⁻¹ := mul_le_mul_of_nonneg_left hr_pow hCtot_nn
          have hC_half : Ctot * (spatialRadius x)⁻¹ ≤ 1 / 2 := by
            rw [mul_inv_le_iff₀ (by linarith)]; linarith
          calc |∑ i : Fin 5, δU i j x * v i|
              ≤ ∑ i : Fin 5, |δU i j x * v i| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ i : Fin 5, |δU i j x| * ‖v‖ :=
                Finset.sum_le_sum fun i _ => by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (norm_le_pi_norm v i) (abs_nonneg _)
            _ = (∑ i : Fin 5, |δU i j x|) * ‖v‖ := (Finset.sum_mul ..).symm
            _ ≤ (Ctot * (spatialRadius x)⁻¹) * ‖v‖ := mul_le_mul_of_nonneg_right hsum_C hvn.le
            _ ≤ (1 / 2 : ℝ) * ‖v‖ := mul_le_mul_of_nonneg_right hC_half hvn.le
        have hnorm_le : ‖U_shift S x v - v‖ ≤ (1 / 2 : ℝ) * ‖v‖ := by
          rw [pi_norm_le_iff_of_nonneg (by positivity)]; intro j; exact hdiff_v j
        rw [hv, zero_sub, norm_neg] at hnorm_le
        linarith
      intro u v huv
      exact sub_eq_zero.mp (hker (u - v) (by rw [map_sub, huv, sub_self]))
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (U_shift S x).toLinearMap) rfl).mp hinj⟩
  -- 4. Assemble `CircularEndChart S`!
  refine ⟨{
    R_circ := R_circ
    R_circ_ge := hRc_ge_end
    R_circ_pos := hRc_pos
    α_circ := α
    α_circ_pos := by linarith
    endMap := circEndMap S
    endMap_smooth := by
      have hsh_sm : ContDiffOn ℝ ∞ (shiftMap S) (endDomain R_circ) := by
        refine contDiffOn_pi.mpr fun i => ?_
        have hx : ∀ k : Fin 5, ContDiffOn ℝ ∞ (fun x : Coord5 => x k) (endDomain R_circ) :=
          fun k => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 => ℝ) k).contDiff.contDiffOn
        have hp : ∀ r : Fin 3, ContDiffOn ℝ ∞ (psiPotential S r) (endDomain R_circ) :=
          fun r => (hpsi_sm r).mono hsub_inv
        fin_cases i
        · exact ((hx 0).add (hp 0)).congr fun x _ => by simp [shiftMap, timeShift5, axialRot5]
        · exact (((Real.contDiff_cos.comp_contDiffOn (hp 1)).mul (hx 1)).sub
            ((Real.contDiff_sin.comp_contDiffOn (hp 1)).mul (hx 2))).congr fun x _ => by
              simp [shiftMap, timeShift5, axialRot5]
        · exact (((Real.contDiff_sin.comp_contDiffOn (hp 1)).mul (hx 1)).add
            ((Real.contDiff_cos.comp_contDiffOn (hp 1)).mul (hx 2))).congr fun x _ => by
              simp [shiftMap, timeShift5, axialRot5]
        · exact (((Real.contDiff_cos.comp_contDiffOn (hp 2)).mul (hx 3)).sub
            ((Real.contDiff_sin.comp_contDiffOn (hp 2)).mul (hx 4))).congr fun x _ => by
              simp [shiftMap, timeShift5, axialRot5]
        · exact (((Real.contDiff_sin.comp_contDiffOn (hp 2)).mul (hx 3)).add
            ((Real.contDiff_cos.comp_contDiffOn (hp 2)).mul (hx 4))).congr fun x _ => by
              simp [shiftMap, timeShift5, axialRot5]
      exact S.endChart_smooth.comp (contMDiffOn_iff_contDiffOn.mpr hsh_sm) fun x hx => by
        show S.R_end < spatialRadius (shiftMap S x); rw [spatialRadius_shiftMap]; exact hsub_end hx
    endMap_mem_exterior := fun x hx =>
      endRegion_subset_exterior S ⟨shiftMap S x,
        by show S.R_end < spatialRadius (shiftMap S x); rw [spatialRadius_shiftMap]; exact hsub_end hx, rfl⟩
    endMap_station := fun s x hx => by
      have hx_inv : x ∈ endDomain R_inv := hsub_inv hx
      have hsh_end : shiftMap S x ∈ endDomain S.R_end := by
        show S.R_end < spatialRadius (shiftMap S x); rw [spatialRadius_shiftMap]; exact hsub_end hx
      have hts_sh : shiftMap S (timeShift5 s x) = timeShift5 s (shiftMap S x) := by
        unfold shiftMap
        rw [psiPotential_timeShift5 S hA_t 0 s hx_inv,
            psiPotential_timeShift5 S hA_t 1 s hx_inv,
            psiPotential_timeShift5 S hA_t 2 s hx_inv,
            ← timeShift5_axialRot5_comm]
        ext i; fin_cases i <;> simp [timeShift5_apply]
        ring
      unfold circEndMap
      rw [hts_sh, S.endChart_station s _ hsh_end]
    endMap_axial := fun θ₁ θ₂ x hx => by
      have hx_inv : x ∈ endDomain R_inv := hsub_inv hx
      have hsh_end : shiftMap S x ∈ endDomain S.R_end := by
        show S.R_end < spatialRadius (shiftMap S x); rw [spatialRadius_shiftMap]; exact hsub_end hx
      have hax_sh : shiftMap S (axialRot5 θ₁ θ₂ x) = axialRot5 θ₁ θ₂ (shiftMap S x) := by
        unfold shiftMap
        rw [psiPotential_axialRot5 S hA_ax 0 θ₁ θ₂ hx_inv,
            psiPotential_axialRot5 S hA_ax 1 θ₁ θ₂ hx_inv,
            psiPotential_axialRot5 S hA_ax 2 θ₁ θ₂ hx_inv,
            ← axialRot5_add, ← timeShift5_axialRot5_comm, ← axialRot5_add,
            add_comm (psiPotential S 1 x) θ₁, add_comm (psiPotential S 2 x) θ₂]
      unfold circEndMap
      rw [hax_sh, S.endChart_axial θ₁ θ₂ _ hsh_end]
    endMap_same_orbit := fun x hx => by
      refine ⟨psiPotential S 0 x, psiPotential S 1 x, psiPotential S 2 x, ?_⟩
      have hx_end : x ∈ endDomain S.R_end := hsub_end hx
      have hax_end : axialRot5 (psiPotential S 1 x) (psiPotential S 2 x) x ∈ endDomain S.R_end := by
        show S.R_end < spatialRadius _; rw [spatialRadius_axialRot5]; exact hx_end
      unfold circEndMap shiftMap
      rw [S.endChart_station _ _ hax_end, S.endChart_axial _ _ _ hx_end]
    endMap_diffeo := fun x hx => by
      have hdm := (circEndMap_deriv_and_metric S hR_ge4 hpsi_fd (hsub_inv hx)).1
      let Φ₀ : S.M → S.M := fun p =>
        S.stationFlow (psiPotential S 0 x) (S.axialFlow (psiPotential S 1 x) (psiPotential S 2 x) p)
      let Φ₀_inv : S.M → S.M := fun p =>
        S.axialFlow (-psiPotential S 1 x) (-psiPotential S 2 x) (S.stationFlow (-psiPotential S 0 x) p)
      have hΦ_sm : ContMDiff IC₅ IC₅ ∞ Φ₀ := (stationFlow_contMDiff S _).comp (axialFlow_contMDiff S _ _)
      have hΦi_sm : ContMDiff IC₅ IC₅ ∞ Φ₀_inv := (axialFlow_contMDiff S _ _).comp (stationFlow_contMDiff S _)
      have hΦ_li : Φ₀_inv ∘ Φ₀ = id := by
        funext p; simp only [Function.comp_apply, id_eq, Φ₀_inv, Φ₀, ← S.station_add,
          neg_add_cancel, S.station_zero, ← S.axial_add, S.axial_zero]
      have hΦ_bij : Function.Bijective (mfderiv IC₅ IC₅ Φ₀ (S.endChart x)) := by
        have hinj : Function.Injective (mfderiv IC₅ IC₅ Φ₀ (S.endChart x)) := fun u v huv => by
          have hcomp_app : ∀ w, mfderiv IC₅ IC₅ (Φ₀_inv ∘ Φ₀) (S.endChart x) w =
              mfderiv IC₅ IC₅ Φ₀_inv (Φ₀ (S.endChart x)) (mfderiv IC₅ IC₅ Φ₀ (S.endChart x) w) :=
            fun w => mfderiv_comp_apply (S.endChart x)
              (hΦi_sm.mdifferentiable (by simp) _) (hΦ_sm.mdifferentiable (by simp) _) w
          have hu := hcomp_app u
          have hv := hcomp_app v
          rw [hΦ_li, mfderiv_id] at hu hv
          exact hu.trans ((congrArg (mfderiv IC₅ IC₅ Φ₀_inv (Φ₀ (S.endChart x))) huv).trans hv.symm)
        exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
          (f := (mfderiv IC₅ IC₅ Φ₀ (S.endChart x)).toLinearMap) rfl).mp hinj⟩
      have heq_fn : (mfderiv 𝓘(ℝ, Coord5) IC₅ (circEndMap S) x : Coord5 → Coord5) =
          (mfderiv IC₅ IC₅ Φ₀ (S.endChart x)) ∘ (mfderiv 𝓘(ℝ, Coord5) IC₅ S.endChart x) ∘ (U_shift S x) :=
        funext hdm
      change Function.Bijective (mfderiv 𝓘(ℝ, Coord5) IC₅ (circEndMap S) x : Coord5 → Coord5)
      rw [heq_fn]
      exact hΦ_bij.comp ((mfderiv_endChart_bijective S (hsub_end hx)).comp (hU_bij x hx))
    endMap_decay := fun i j => by
      -- On `endDomain R_circ`, `g_circ(x)_{ij} - η_{ij}` equals
      -- `hEndMat x i j + ∑ k, gEndMat x k j * δU i k x + ∑ l, gEndMat x i l * δU j l x + ∑ k l, gEndMat x k l * δU i k x * δU j l x`!
      let target : Coord5 → ℝ := fun x =>
        hEndMat S x i j +
        (∑ k : Fin 5, gEndMat S x k j * δU i k x) +
        (∑ l : Fin 5, gEndMat S x i l * δU j l x) +
        (∑ k : Fin 5, ∑ l : Fin 5, gEndMat S x k l * δU i k x * δU j l x)
      have heq_on : Set.EqOn
          (fun x => S.g.form (circEndMap S x)
            (mfderiv 𝓘(ℝ, Coord5) IC₅ (circEndMap S) x (Pi.single i 1))
            (mfderiv 𝓘(ℝ, Coord5) IC₅ (circEndMap S) x (Pi.single j 1)) - minkowski5 i j)
          target (endDomain R_circ) := fun x hx => by
        dsimp only
        have hmet := (circEndMap_deriv_and_metric S hR_ge4 hpsi_fd (hsub_inv hx)).2
          (Pi.single i 1) (Pi.single j 1)
        refine (congrArg (· - minkowski5 i j) hmet).trans ?_
        rw [gEnd_bilin]
        simp_rw [hU_entry x]
        dsimp only [target, hEndMat]
        have h1 : ∀ k l : Fin 5,
            gEndMat S x k l * ((if k = i then 1 else 0) + δU i k x) * ((if l = j then 1 else 0) + δU j l x) =
            (gEndMat S x k l * (if k = i then 1 else 0) * (if l = j then 1 else 0) +
             gEndMat S x k l * δU i k x * (if l = j then 1 else 0)) +
            (gEndMat S x k l * (if k = i then 1 else 0) * δU j l x +
             gEndMat S x k l * δU i k x * δU j l x) := fun k l => by ring
        simp_rw [h1, Finset.sum_add_distrib]
        have hs1 : ∑ k : Fin 5, ∑ l : Fin 5, gEndMat S x k l * (if k = i then 1 else 0) * (if l = j then 1 else 0) =
            gEndMat S x i j := by
          simp [mul_ite, Finset.sum_ite_eq']
        have hs2 : ∑ k : Fin 5, ∑ l : Fin 5, gEndMat S x k l * δU i k x * (if l = j then 1 else 0) =
            ∑ k : Fin 5, gEndMat S x k j * δU i k x := by
          refine Finset.sum_congr rfl fun k _ => by simp [mul_ite]
        have hs3 : ∑ k : Fin 5, ∑ l : Fin 5, gEndMat S x k l * (if k = i then 1 else 0) * δU j l x =
            ∑ l : Fin 5, gEndMat S x i l * δU j l x := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun l _ => by simp [mul_ite, ite_mul]
        rw [hs1, hs2, hs3]; ring
      have hg_sm : ∀ a b : Fin 5, ContDiffOn ℝ ∞ (fun x => gEndMat S x a b) (endDomain R_circ) :=
        fun a b => (gEndMat_smooth S a b).mono hsub_end
      have hg_dec : ∀ a b : Fin 5, SmoothAsymptoticDecay 0 R_circ (fun x => gEndMat S x a b) :=
        fun a b => smoothAsymptoticDecay_restrict (by linarith [R0End_pos S]) (gEndMat_decay_zero S a b)
      have hh_sm : ContDiffOn ℝ ∞ (fun x => hEndMat S x i j) (endDomain R_circ) :=
        (hEndMat_smooth S i j).mono hsub_end
      have hh_dec : SmoothAsymptoticDecay α R_circ (fun x => hEndMat S x i j) :=
        smoothAsymptoticDecay_restrict (by linarith [R0End_pos S]) (hEndMat_decay S i j)
      have hδ_sm : ∀ a b : Fin 5, ContDiffOn ℝ ∞ (δU a b) (endDomain R_circ) :=
        fun a b => (hδU_sm a b).mono hsub_inv
      have hδ_dec : ∀ a b : Fin 5, SmoothAsymptoticDecay α R_circ (δU a b) :=
        fun a b => smoothAsymptoticDecay_restrict hRc_ge_inv (hδU_dec a b)
      have hT1_sm : ContDiffOn ℝ ∞ (fun x => ∑ k : Fin 5, gEndMat S x k j * δU i k x) (endDomain R_circ) :=
        ContDiffOn.sum fun k _ => (hg_sm k j).mul (hδ_sm i k)
      have hT1_dec : SmoothAsymptoticDecay α R_circ (fun x => ∑ k : Fin 5, gEndMat S x k j * δU i k x) :=
        smoothAsymptoticDecay_sum hRc_pos.le Finset.univ
          (fun k _ => by simpa using smoothAsymptoticDecay_mul hRc_pos.le (hg_dec k j) (hδ_dec i k) (hg_sm k j) (hδ_sm i k))
          (fun k _ => (hg_sm k j).mul (hδ_sm i k))
      have hT2_sm : ContDiffOn ℝ ∞ (fun x => ∑ l : Fin 5, gEndMat S x i l * δU j l x) (endDomain R_circ) :=
        ContDiffOn.sum fun l _ => (hg_sm i l).mul (hδ_sm j l)
      have hT2_dec : SmoothAsymptoticDecay α R_circ (fun x => ∑ l : Fin 5, gEndMat S x i l * δU j l x) :=
        smoothAsymptoticDecay_sum hRc_pos.le Finset.univ
          (fun l _ => by simpa using smoothAsymptoticDecay_mul hRc_pos.le (hg_dec i l) (hδ_dec j l) (hg_sm i l) (hδ_sm j l))
          (fun l _ => (hg_sm i l).mul (hδ_sm j l))
      have hT3_sm : ContDiffOn ℝ ∞ (fun x => ∑ k : Fin 5, ∑ l : Fin 5, gEndMat S x k l * δU i k x * δU j l x) (endDomain R_circ) :=
        ContDiffOn.sum fun k _ => ContDiffOn.sum fun l _ => ((hg_sm k l).mul (hδ_sm i k)).mul (hδ_sm j l)
      have hT3_dec : SmoothAsymptoticDecay α R_circ
          (fun x => ∑ k : Fin 5, ∑ l : Fin 5, gEndMat S x k l * δU i k x * δU j l x) :=
        smoothAsymptoticDecay_sum hRc_pos.le Finset.univ
          (fun k _ => smoothAsymptoticDecay_sum hRc_pos.le Finset.univ
            (fun l _ => smoothAsymptoticDecay_mono (by linarith : α ≤ α + α) hRc_ge1
              (smoothAsymptoticDecay_mul hRc_pos.le
                (by simpa using smoothAsymptoticDecay_mul hRc_pos.le (hg_dec k l) (hδ_dec i k) (hg_sm k l) (hδ_sm i k))
                (hδ_dec j l) ((hg_sm k l).mul (hδ_sm i k)) (hδ_sm j l)))
            (fun l _ => ((hg_sm k l).mul (hδ_sm i k)).mul (hδ_sm j l)))
          (fun k _ => ContDiffOn.sum fun l _ => ((hg_sm k l).mul (hδ_sm i k)).mul (hδ_sm j l))
      have htarget_dec : SmoothAsymptoticDecay α R_circ target :=
        smoothAsymptoticDecay_add
          (smoothAsymptoticDecay_add
            (smoothAsymptoticDecay_add hh_dec hT1_dec hh_sm hT1_sm)
            hT2_dec (hh_sm.add hT1_sm) hT2_sm)
          hT3_dec ((hh_sm.add hT1_sm).add hT2_sm) hT3_sm
      intro k
      obtain ⟨C, hC⟩ := htarget_dec k
      refine ⟨C, fun x hx => ?_⟩
      have hev : (fun y => S.g.form (circEndMap S y)
          (mfderiv 𝓘(ℝ, Coord5) IC₅ (circEndMap S) y (Pi.single i 1))
          (mfderiv 𝓘(ℝ, Coord5) IC₅ (circEndMap S) y (Pi.single j 1)) - minkowski5 i j) =ᶠ[𝓝 x] target :=
        Filter.eventuallyEq_iff_exists_mem.mpr ⟨endDomain R_circ, (isOpen_endDomain R_circ).mem_nhds hx, heq_on⟩
      rw [(hev.iteratedFDeriv ℝ k).eq_of_nhds]
      exact hC x hx
    endMap_circular := fun p q₀ hp hq₀ hRpq i hi j hj => by
      dsimp only
      let x : Coord5 := ![0, p, 0, q₀, 0]
      have hx_circ : x ∈ endDomain R_circ := by
        show R_circ < spatialRadius ![0, p, 0, q₀, 0]; unfold spatialRadius; simpa [x] using hRpq
      -- First prove the vanishing for `p' > 0, q₀' > 0` with `R_circ < √(p'² + q₀'²)`!
      have hpos_vanish : ∀ p' q₀' : ℝ, 0 < p' → 0 < q₀' → R_circ < Real.sqrt (p' ^ 2 + q₀' ^ 2) →
          let y : Coord5 := ![0, p', 0, q₀', 0]
          gEnd S y (U_shift S y (Pi.single i 1)) (U_shift S y (Pi.single j 1)) = 0 := by
        intro p' q₀' hp' hq₀' hR' y
        have hy_circ : y ∈ endDomain R_circ := by
          show R_circ < spatialRadius y; unfold spatialRadius; simpa [y] using hR'
        have hy_2 : y ∈ endDomain (2 * R0End S) :=
          endDomain_subset_endDomain (by linarith [R0End_pos S]) hy_circ
        have hdet_ne : (Gtilde1 S y).det ≠ 0 := by linarith [hdet_neg y (hsub_inv hy_circ)]
        -- `U_shift S y (Pi.single i 1) = Pi.single i 1` since `i ∈ {0, 2, 4}` and `y 2 = y 4 = 0`!
        have hUi : U_shift S y (Pi.single i 1) = Pi.single i 1 := by
          rw [U_shift_apply]
          have hsum0 : ∑ r : Fin 3, (∑ k : Fin 5, omegaComp S r k y * (Pi.single i (1 : ℝ) : Coord5) k) • Kcoord r y = 0 :=
            Finset.sum_eq_zero fun r _ => by
              have hi0 : omegaComp S r i y = 0 := by
                simp only [Finset.mem_insert, Finset.mem_singleton] at hi
                rcases hi with rfl | rfl | rfl <;> simp [omegaComp, y]
              simp [Pi.single_apply, hi0]
          rw [hsum0, sub_zero]
        rw [hUi]
        -- Relate `Pi.single i 1` to `Kcoord s y` and `Pi.single j 1` to `Rcoord a y`!
        have hGA := G_end_mul_A_end S hy_2 hdet_ne
        have hpSq : y 1 ^ 2 + y 2 ^ 2 = p' ^ 2 := by simp [y]
        have hqSq : y 3 ^ 2 + y 4 ^ 2 = q₀' ^ 2 := by simp [y]
        have hK_pair : ∀ s : Fin 3, gEnd S y (Kcoord s y) (U_shift S y (Pi.single j 1)) = 0 := fun s => by
          rw [U_shift_apply, gEnd_sub_right, gEnd_sum_right]
          simp only [Finset.mem_insert, Finset.mem_singleton] at hj
          rcases hj with rfl | rfl
          · apply mul_left_cancel₀ hp'.ne'
            rw [mul_zero, mul_sub, ← gEnd_smul_right]
            have hR0 : p' • (Pi.single 1 (1 : ℝ) : Coord5) = Rcoord 0 y := by
              ext k; fin_cases k <;> simp [Rcoord, y]
            rw [hR0]
            have hsum_eq : p' * ∑ r : Fin 3, gEnd S y (Kcoord s y)
                ((∑ k : Fin 5, omegaComp S r k y * (Pi.single 1 (1 : ℝ) : Coord5) k) • Kcoord r y) =
                ∑ r : Fin 3, G_end S s r y * ((y 1 ^ 2 + y 2 ^ 2) * A_end S y r 0) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => ?_
              rw [gEnd_smul_right]; change p' * (_ * G_end S s r y) = _
              simp [omegaComp, y, Pi.single_apply]; ring
            rw [hsum_eq, (hGA s).1]; exact sub_self _
          · apply mul_left_cancel₀ hq₀'.ne'
            rw [mul_zero, mul_sub, ← gEnd_smul_right]
            have hR1 : q₀' • (Pi.single 3 (1 : ℝ) : Coord5) = Rcoord 1 y := by
              ext k; fin_cases k <;> simp [Rcoord, y]
            rw [hR1]
            have hsum_eq : q₀' * ∑ r : Fin 3, gEnd S y (Kcoord s y)
                ((∑ k : Fin 5, omegaComp S r k y * (Pi.single 3 (1 : ℝ) : Coord5) k) • Kcoord r y) =
                ∑ r : Fin 3, G_end S s r y * ((y 3 ^ 2 + y 4 ^ 2) * A_end S y r 1) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => ?_
              rw [gEnd_smul_right]; change q₀' * (_ * G_end S s r y) = _
              simp [omegaComp, y, Pi.single_apply]; ring
            rw [hsum_eq, (hGA s).2]; exact sub_self _
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl | rfl
        · exact hK_pair 0
        · apply mul_left_cancel₀ hp'.ne'
          rw [mul_zero, ← gEnd_smul_left]
          have hK1 : p' • (Pi.single 2 (1 : ℝ) : Coord5) = Kcoord 1 y := by
            ext k; fin_cases k <;> simp [Kcoord, y]
          rw [hK1]; exact hK_pair 1
        · apply mul_left_cancel₀ hq₀'.ne'
          rw [mul_zero, ← gEnd_smul_left]
          have hK2 : q₀' • (Pi.single 4 (1 : ℝ) : Coord5) = Kcoord 2 y := by
            ext k; fin_cases k <;> simp [Kcoord, y]
          rw [hK2]; exact hK_pair 2
      -- Extend to boundary `0 ≤ p, 0 ≤ q₀` by continuity along `(p + 1/(n+1), q₀ + 1/(n+1)) → (p, q₀)`!
      have hmet := (circEndMap_deriv_and_metric S hR_ge4 hpsi_fd (hsub_inv hx_circ)).2
        (Pi.single i 1) (Pi.single j 1)
      refine hmet.trans ?_
      let F_circ : Coord5 → ℝ := fun y => gEnd S y (U_shift S y (Pi.single i 1)) (U_shift S y (Pi.single j 1))
      have hF_contOn : ContinuousOn F_circ (endDomain R_circ) := by
        have heq : F_circ = fun y => ∑ a : Fin 5, ∑ b : Fin 5,
            gEndMat S y a b * ((if a = i then 1 else 0) + δU i a y) * ((if b = j then 1 else 0) + δU j b y) := by
          ext y; unfold F_circ; rw [gEnd_bilin]; simp_rw [hU_entry y]
        rw [heq]
        refine continuousOn_finsetSum Finset.univ fun a _ =>
          continuousOn_finsetSum Finset.univ fun b _ => ?_
        have hc_g : ContinuousOn (fun y => gEndMat S y a b) (endDomain R_circ) :=
          ((gEndMat_smooth S a b).mono hsub_end).continuousOn
        have hc_1 : ContinuousOn (δU i a) (endDomain R_circ) :=
          ((hδU_sm i a).mono hsub_inv).continuousOn
        have hc_2 : ContinuousOn (δU j b) (endDomain R_circ) :=
          ((hδU_sm j b).mono hsub_inv).continuousOn
        exact (hc_g.mul (continuousOn_const.add hc_1)).mul (continuousOn_const.add hc_2)
      have hF_cont : ContinuousAt F_circ x :=
        hF_contOn.continuousAt ((isOpen_endDomain R_circ).mem_nhds hx_circ)
      let seq : ℕ → Coord5 := fun n => ![0, p + 1 / (n + 1 : ℝ), 0, q₀ + 1 / (n + 1 : ℝ), 0]
      have hinv : Tendsto (fun n : ℕ => (1 : ℝ) / (n + 1 : ℝ)) atTop (𝓝 (0 : ℝ)) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have hseq_tend : Tendsto seq atTop (𝓝 x) := by
        rw [tendsto_pi_nhds]; intro k; fin_cases k
        · exact tendsto_const_nhds
        · simpa [seq, x] using (tendsto_const_nhds (x := p)).add hinv
        · exact tendsto_const_nhds
        · simpa [seq, x] using (tendsto_const_nhds (x := q₀)).add hinv
        · exact tendsto_const_nhds
      have hseq_0 : ∀ n : ℕ, F_circ (seq n) = 0 := fun n => by
        have hpos_n : (0 : ℝ) < 1 / (n + 1 : ℝ) := by positivity
        have hp' : 0 < p + 1 / (n + 1 : ℝ) := by linarith
        have hq' : 0 < q₀ + 1 / (n + 1 : ℝ) := by linarith
        have hR' : R_circ < Real.sqrt ((p + 1 / (n + 1 : ℝ)) ^ 2 + (q₀ + 1 / (n + 1 : ℝ)) ^ 2) :=
          lt_of_lt_of_le hRpq (Real.sqrt_le_sqrt (by nlinarith))
        exact hpos_vanish (p + 1 / (n + 1 : ℝ)) (q₀ + 1 / (n + 1 : ℝ)) hp' hq' hR'
      have hlim : Tendsto (F_circ ∘ seq) atTop (𝓝 (F_circ x)) := hF_cont.tendsto.comp hseq_tend
      have hlim0 : Tendsto (F_circ ∘ seq) atTop (𝓝 (0 : ℝ)) := by
        have hfeq : F_circ ∘ seq = fun _ => (0 : ℝ) := funext hseq_0
        rw [hfeq]; exact tendsto_const_nhds
      exact tendsto_nhds_unique hlim hlim0
  }⟩

end

end TruthMines.Results.VacuumBlackLensNonexistence.Reduction.OrbitManifold
