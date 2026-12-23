module

public import TruthMines.Core.Analysis.ODE.SmoothFlow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.Linarith

/-! # Smooth geodesic spray and its affine reparametrization

The quadratic velocity dependence of an affine connection makes its
geodesic flow scale exactly under affine changes of parameter. We use
the shared smooth Banach flow, with no extra existence hypothesis.
-/
@[expose] public noncomputable section
open Filter Set Metric
open scoped ContDiff Topology
namespace TruthMines.Core.Geometry.Lorentzian.GeodesicExponential
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- The coordinate spray associated with the bilinear connection symbol. -/
def spray (Γ : E → E →L[ℝ] E →L[ℝ] E) (z : E × E) : E × E :=
  (z.2,-Γ z.1 z.2 z.2)

theorem spray_smooth {Γ : E → E →L[ℝ] E →L[ℝ] E} {U : Set E}
    (hΓ : ContDiffOn ℝ ∞ Γ U) :
    ContDiffOn ℝ ∞ (spray Γ) (U ×ˢ (univ : Set E)) := by
  have h : ContDiffOn ℝ ∞ (fun z : E × E => Γ z.1) (U ×ˢ univ) :=
    hΓ.comp contDiff_fst.contDiffOn (fun _ hz => hz.1)
  exact contDiff_snd.contDiffOn.prodMk
    ((h.clm_apply contDiff_snd.contDiffOn).clm_apply contDiff_snd.contDiffOn).neg

/-- Multiplication of the tangent velocity by a scalar does not change
the base point. -/
def scalePhase (a : ℝ) : E × E →L[ℝ] (E × E) :=
  (ContinuousLinearMap.fst ℝ E E).prod (a • ContinuousLinearMap.snd ℝ E E)

private theorem scale_spray (Γ : E → E →L[ℝ] E →L[ℝ] E) (a : ℝ) (z : E × E) :
    scalePhase a (a • spray Γ z) = spray Γ (scalePhase a z) := by
  ext <;> simp [spray,scalePhase,smul_smul,smul_neg]

/-- The solution family obtained from the shared ODE theorem on a chart. -/
structure SprayFlow (Γ : E → E →L[ℝ] E →L[ℝ] E) (U : Set E) (x₀ : E) where
  flow : ℝ → E × E → E × E
  δ : ℝ
  r : ℝ
  δ_pos : 0 < δ
  r_pos : 0 < r
  mem_domain : ∀ {t z}, t ∈ Ioo (-δ) δ → z ∈ ball (x₀,0) r → (flow t z).1 ∈ U
  zero_time : ∀ {z}, z ∈ ball (x₀,0) r → flow 0 z = z
  derivative : ∀ {t z}, t ∈ Ioo (-δ) δ → z ∈ ball (x₀,0) r →
    HasDerivAt (fun s => flow s z) (spray Γ (flow t z)) t
  smooth : ContDiffOn ℝ ∞ (fun q : ℝ × (E × E) => flow q.1 q.2)
    (Ioo (-δ) δ ×ˢ ball (x₀,0) r)

/-- A smooth connection symbol supplies a smooth phase flow for all
initial conditions in one neighborhood of the zero velocity. -/
theorem exists_sprayFlow {Γ : E → E →L[ℝ] E →L[ℝ] E} {U : Set E}
    (hU : IsOpen U) (hΓ : ContDiffOn ℝ ∞ Γ U) {x₀ : E} (hx₀ : x₀ ∈ U) :
    Nonempty (SprayFlow Γ U x₀) := by
  obtain ⟨φ,δ,r,hδ,hr,_,hdom,hzero,hder,_,_,hs⟩ :=
    TruthMines.Core.Analysis.ODE.exists_autonomous_smooth_flow
      (E := E × E) (n := ∞) (by simp) le_rfl
      (hU.prod isOpen_univ) (spray_smooth (E := E) hΓ) (x₀ := (x₀,0)) ⟨hx₀,trivial⟩
  exact ⟨⟨φ,δ,r,hδ,hr,fun ht hz => (hdom ht hz).1,hzero,hder,hs⟩⟩

namespace SprayFlow
variable {Γ : E → E →L[ℝ] E →L[ℝ] E} {U : Set E} {x₀ : E}
    (F : SprayFlow Γ U x₀)

private theorem zero_mem : (0 : ℝ) ∈ Ioo (-F.δ) F.δ :=
  ⟨by linarith [F.δ_pos],F.δ_pos⟩

private theorem scaled_time_mem {a t : ℝ} (ha : |a| ≤ 1)
    (ht : t ∈ Ioo (-F.δ) F.δ) : a*t ∈ Ioo (-F.δ) F.δ := by
  apply abs_lt.mp
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg t) ha).trans_lt (abs_lt.mpr ht)

/-- Affine reparametrization is proved by uniqueness of the actual shared
flow. This includes zero and negative scaling. -/
theorem scale_flow (hU : IsOpen U) (hΓ : ContDiffOn ℝ ∞ Γ U)
    {z : E × E} (hz : z ∈ ball (x₀,0) F.r) {a : ℝ} (ha : |a| ≤ 1)
    (hza : scalePhase a z ∈ ball (x₀,0) F.r)
    {t : ℝ} (ht : t ∈ Ioo (-F.δ) F.δ) :
    F.flow t (scalePhase a z) = scalePhase a (F.flow (a*t) z) := by
  let S := U ×ˢ (univ : Set E)
  let V : ℝ × (E × E) → E × E := fun y => spray Γ y.2
  have hv : ContDiffOn ℝ 1 V (univ ×ˢ S) :=
    (spray_smooth hΓ).of_le (by simp) |>.comp contDiff_snd.contDiffOn (fun _ h => h.2)
  have e := TruthMines.Core.Analysis.ODE.eqOn_of_hasDerivAt_Ioo
    (v := V) (U := univ ×ˢ S) (f := fun s => F.flow s (scalePhase a z))
    (g := fun s => scalePhase a (F.flow (a*s) z)) (isOpen_univ.prod (hU.prod isOpen_univ))
    hv F.zero_mem
    (fun s hs => ⟨F.derivative hs hza,trivial,F.mem_domain hs hza,trivial⟩)
    (fun s hs => by
      have has := F.derivative (F.scaled_time_mem ha hs) hz
      have htime : HasDerivAt (fun y : ℝ => a*y) a s := by
        simpa using (hasDerivAt_id s).const_mul a
      have hc := has.hasFDerivAt.comp_hasDerivAt s htime
      have hd := (scalePhase a : E × E →L[ℝ] E × E).hasFDerivAt.comp_hasDerivAt s hc
      have hd' : HasDerivAt (fun s => scalePhase a (F.flow (a*s) z))
          (scalePhase a (a • spray Γ (F.flow (a*s) z))) s := by
        simpa [Function.comp_def,ContinuousLinearMap.smulRight_apply] using hd
      rw [scale_spray] at hd'
      exact ⟨hd',trivial,F.mem_domain (F.scaled_time_mem ha hs) hz,trivial⟩)
    (by simp only [mul_zero,F.zero_time hz,F.zero_time hza])
  exact e ht

/-- The equilibrium corresponding to zero initial velocity is constant. -/
theorem zero_velocity (hU : IsOpen U) (hΓ : ContDiffOn ℝ ∞ Γ U)
    {x : E} (hx : (x,(0:E)) ∈ ball (x₀,0) F.r)
    {t : ℝ} (ht : t ∈ Ioo (-F.δ) F.δ) : F.flow t (x,0) = (x,0) := by
  have hs : scalePhase (E := E) 0 (x,0) = (x,0) := by simp [scalePhase]
  have hza : scalePhase (E := E) 0 (x,0) ∈ ball (x₀,0) F.r := by rw [hs]; exact hx
  have h := F.scale_flow hU hΓ (z := (x,0)) hx (a := 0) (by norm_num) hza ht
  simpa [hs,F.zero_time hx] using h

end SprayFlow
end TruthMines.Core.Geometry.Lorentzian.GeodesicExponential
