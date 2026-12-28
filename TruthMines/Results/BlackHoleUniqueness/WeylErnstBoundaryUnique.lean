module

public import TruthMines.Results.BlackHoleUniqueness.IntrinsicWeylMazur
public import TruthMines.Core.Geometry.Lorentzian.Ernst.ProlateCovariance
public import TruthMines.Core.Geometry.Lorentzian.Ernst.RodComparison
import Mathlib.Tactic.FinCases

/-!
# Boundary uniqueness in an actual axial Weyl chart

The intrinsic vacuum Mazur comparison is transported to a prolate exterior
rod of any nonnegative half-length. The matched rod estimates then imply
equality of the two axial norms and the normalized twists on the full
Weyl exterior. Global circularity, production of a Killing action, the
construction of the global quotient, and derivation of the rod data from
spacetime regularity are not asserted here.
-/

@[expose] public section

namespace TruthMines.BlackHoleUniqueness.WeylMazur

open Set Filter
open scoped ContDiff Topology Matrix.Norms.Frobenius
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.Prolate

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Embed the meridional orbit plane at zero cyclic coordinates. -/
def meridionalSlice : OrbitPoint →L[ℝ] Vec4 :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (basisVec4 1) +
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (basisVec4 2)

private theorem lift_fst (p : OrbitPoint) : meridionalSlice p 1 = p.1 := by
  simp [meridionalSlice, basisVec4_apply]

private theorem lift_snd (p : OrbitPoint) : meridionalSlice p 2 = p.2 := by
  simp [meridionalSlice, basisVec4_apply]

private theorem lift_dir (i : Fin 2) : meridionalSlice (directions i) = meridionalDirection i := by
  fin_cases i <;> ext j <;> fin_cases j <;>
    simp [meridionalSlice, directions, radial, polar, meridionalDirection, basisVec4_apply]

private theorem lift_weight (i : Fin 2) (p : OrbitPoint) :
    weights 0 i p = meridionalWeight i (meridionalSlice p) := by
  fin_cases i <;> simp [weights, radialWeight, polarWeight, meridionalWeight, lift_fst, lift_snd]

/-- The full spherical exterior in the actual axial Weyl chart. -/
def meridionalExterior : Set Vec4 := {p | (p 1, p 2) ∈ domain 0}

private theorem open_exterior4 : IsOpen meridionalExterior := by
  have h (i : Fin 4) : Continuous (fun z : Vec4 => z i) :=
    continuous_iff_continuousAt.mpr (fun z => (differentiableAt_coord4 i z).continuousAt)
  exact (isOpen_Ioi.prod isOpen_Ioo).preimage ((h 1).prodMk (h 2))

private theorem lift_exterior {p : OrbitPoint} (hp : p ∈ domain 0) :
    meridionalSlice p ∈ meridionalExterior := by
  change (meridionalSlice p 1, meridionalSlice p 2) ∈ domain 0
  simpa only [lift_fst, lift_snd, Prod.eta] using hp

private theorem directional_comp_domain {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    (L : E →L[ℝ] E') {F : E' → ℝ} {x : E} (v : E)
    (hf : DifferentiableAt ℝ F (L x)) :
    directional v (F ∘ L) x = directional (L v) F (L x) := by
  unfold directional
  rw [(hf.hasFDerivAt.comp x L.hasFDerivAt).fderiv]
  rfl

private theorem lift_laplacian {F : Vec4 → ℝ} {p : OrbitPoint}
    (hF : ContDiffAt ℝ 2 F (meridionalSlice p)) :
    weightedLaplacian directions (weights 0) (F ∘ meridionalSlice) p =
      weightedLaplacian meridionalDirection meridionalWeight F (meridionalSlice p) := by
  unfold weightedLaplacian weightedDivergence
  apply Finset.sum_congr rfl
  intro i _
  let J (q : Vec4) := meridionalWeight i q * directional (meridionalDirection i) F q
  have hw : DifferentiableAt ℝ (meridionalWeight i) (meridionalSlice p) := by
    fin_cases i
    · exact (differentiableAt_coord4 1 (meridionalSlice p)).fun_pow 2
    · exact (differentiableAt_const _).fun_sub ((differentiableAt_coord4 2 (meridionalSlice p)).fun_pow 2)
  have hJ : DifferentiableAt ℝ J (meridionalSlice p) :=
    hw.fun_mul ((directional_contDiffAt (n := 1) (meridionalDirection i) hF).differentiableAt (by simp))
  have hnear : ∀ᶠ q in 𝓝 p, ContDiffAt ℝ 2 F (meridionalSlice q) :=
    meridionalSlice.continuous.continuousAt (hF.eventually (by simp))
  have hEq :
      (fun q => weights 0 i q * directional (directions i) (F ∘ meridionalSlice) q) =ᶠ[𝓝 p]
        J ∘ meridionalSlice := by
    filter_upwards [hnear] with q hq
    rw [directional_comp_domain meridionalSlice (directions i) (hq.differentiableAt (by simp)), lift_dir,
      lift_weight]
    rfl
  change directional (directions i) (fun q => weights 0 i q * directional (directions i) (F ∘ meridionalSlice) q) p =
    directional (meridionalDirection i) J (meridionalSlice p)
  rw [directional_congr (directions i) hEq, directional_comp_domain meridionalSlice (directions i) hJ, lift_dir]

/-- The exact joined vacuum theorem. It uses the genuine axial Weyl chart and the
same prolate rod of any half-length, including the zero-length degenerate end.
The conclusion is equality of axial norm and normalized twist in the full orbit
exterior; it does not assume a subharmonicity inequality for the input fields. -/
theorem vacuum_weyl_prolate_boundary_unique {c : ℝ} (hc : 0 ≤ c)
    {f₁ w₁ M₁ u₁ f₂ w₂ M₂ u₂ : Vec4 → ℝ}
    (h₁ : VacuumAxialChartOn f₁ w₁ M₁ u₁ meridionalExterior)
    (h₂ : VacuumAxialChartOn f₂ w₂ M₂ u₂ meridionalExterior)
    (hB : MatchedRodData c
      (fun p => -f₁ (meridionalSlice (toSpherical c p))) (u₁ ∘ meridionalSlice ∘ toSpherical c)
      (fun p => -f₂ (meridionalSlice (toSpherical c p))) (u₂ ∘ meridionalSlice ∘ toSpherical c)) :
    EqOn f₁ f₂ meridionalExterior ∧ EqOn u₁ u₂ meridionalExterior := by
  let F₁ (z : Vec4) := -f₁ z
  let F₂ (z : Vec4) := -f₂ z
  let σ₄ := deviation F₁ u₁ F₂ u₂
  let σ₀ := σ₄ ∘ meridionalSlice
  let σ := σ₀ ∘ toSpherical c
  have inside (p : OrbitPoint) (hp : p ∈ domain c) : meridionalSlice (toSpherical c p) ∈ meridionalExterior :=
    lift_exterior (toSpherical_mem hc hp)
  have hpos₁ (p : OrbitPoint) (hp : p ∈ domain c) : 0 < F₁ (meridionalSlice (toSpherical c p)) :=
    h₁.axialNorm_pos _ (inside p hp)
  have hpos₂ (p : OrbitPoint) (hp : p ∈ domain c) : 0 < F₂ (meridionalSlice (toSpherical c p)) :=
    h₂.axialNorm_pos _ (inside p hp)
  have hs₄ (z : Vec4) (hz : z ∈ meridionalExterior) : ContDiffAt ℝ 2 σ₄ z := by
    have hnear := open_exterior4.mem_nhds hz
    have hf₁ : ContDiffOn ℝ 2 F₁ meridionalExterior := (h₁.weyl.smooth_f.of_le (by simp)).neg
    have hf₂ : ContDiffOn ℝ 2 F₂ meridionalExterior := (h₂.weyl.smooth_f.of_le (by simp)).neg
    exact deviation_contDiffAt_of_pos (hf₁.contDiffAt hnear) (h₁.twist_smooth.contDiffAt hnear)
      (hf₂.contDiffAt hnear) (h₂.twist_smooth.contDiffAt hnear) (h₁.axialNorm_pos z hz) (h₂.axialNorm_pos z hz)
  have hs₀ (p : OrbitPoint) (hp : p ∈ domain 0) : ContDiffAt ℝ 2 σ₀ p :=
    (hs₄ _ (lift_exterior hp)).comp p meridionalSlice.contDiff.contDiffAt
  have hsub₀ (p : OrbitPoint) (hp : p ∈ domain 0) : 0 ≤ weightedLaplacian directions (weights 0) σ₀ p := by
    have hm := (vacuum_axial_weyl_mazur h₁ h₂ (lift_exterior hp)).2.1
    change 0 ≤ weightedLaplacian directions (weights 0) (σ₄ ∘ meridionalSlice) p
    rwa [lift_laplacian (hs₄ _ (lift_exterior hp))]
  have hs (p : OrbitPoint) (hp : p ∈ domain c) : ContDiffAt ℝ 2 σ p :=
    (hs₀ _ (toSpherical_mem hc hp)).comp p
      (toSpherical_contDiffAt hc hp)
  have hsub (p : OrbitPoint) (hp : p ∈ domain c) : 0 ≤ weightedLaplacian directions (weights c) σ p := by
    change 0 ≤ weightedLaplacian directions (weights c) (σ₀ ∘ toSpherical c) p
    rw [prolate_laplacian_covariance hc hp (hs₀ _ (toSpherical_mem hc hp))]
    exact mul_nonneg (div_nonneg (prolateVolume_pos hc hp).le (sq_nonneg _)) (hsub₀ _ (toSpherical_mem hc hp))
  have hxy := matchedRod_eq_of_subharmonic_deviation hc hpos₁ hpos₂ hs hsub hB
  have ht (z : Vec4) (hz : z ∈ meridionalExterior) : f₁ z = f₂ z ∧ u₁ z = u₂ z := by
    let p : OrbitPoint := (z 1,z 2)
    have hp : p ∈ domain 0 := hz
    obtain ⟨q,hq,hqp⟩ := toSpherical_surjectiveOn_zero hc hp
    have hn := hxy.1 hq
    have hu := hxy.2 hq
    change F₁ (meridionalSlice (toSpherical c q)) = F₂ (meridionalSlice (toSpherical c q)) at hn
    change u₁ (meridionalSlice (toSpherical c q)) = u₂ (meridionalSlice (toSpherical c q)) at hu
    rw [hqp] at hn hu
    have hf : f₁ (meridionalSlice p) = f₂ (meridionalSlice p) := neg_injective hn
    have hy₁ : z 1 = meridionalSlice p 1 := (lift_fst p).symm
    have hy₂ : z 2 = meridionalSlice p 2 := (lift_snd p).symm
    exact ⟨(h₁.weyl.indep_f _ _ hy₁ hy₂).trans (hf.trans (h₂.weyl.indep_f _ _ hy₁ hy₂).symm),
      (h₁.twist.indep_u _ _ hy₁ hy₂).trans (hu.trans (h₂.twist.indep_u _ _ hy₁ hy₂).symm)⟩
  exact ⟨fun z hz => (ht z hz).1, fun z hz => (ht z hz).2⟩

end
end TruthMines.BlackHoleUniqueness.WeylMazur
