module

public import TruthMines.Results.VacuumBlackLensNonexistence.Reduction.OrbitManifold.OrbitQuotientBase
public import TruthMines.Results.VacuumBlackLensNonexistence.Reduction.OrbitManifold.VacuumCircularity
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
import Mathlib.Tactic.Ring

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.VacuumBlackLensNonexistence.Reduction.OrbitManifold

open Filter Matrix Set Topology
open scoped ContDiff Manifold Real
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumLens
open TruthMines.Results.WeylBlackLens
open TruthMines.Results.VacuumBlackLensNonexistence
open TruthMines.Results.VacuumBlackLensNonexistence.Reduction

noncomputable section

/-- Local circular block-diagonal chart atlas covering every point `b : BReg S`. -/
theorem localCircularAtlas (S : SmoothVacuumBlackHoleExterior) (b : BReg S) :
    ∃ c : LocalCircularChart S (BReg S) (projReg S), b ∈ c.chart.source := by
  obtain ⟨q₀, hq₀, hqb⟩ := b.2
  obtain ⟨C⟩ := regularSliceChart_exists S hq₀
  let U : Set Plane := C.regChart.target
  have hU_open : IsOpen U := C.regChart.open_target
  have hU_conn : IsConnected U := isConnected_planeDisk C.δ_pos
  have hU_sc : SimplyConnectedSpace U := simplyConnectedSpace_planeDisk C.δ_pos
  let σ : Plane → S.M := fun w => S.sliceMarking.map (C.sliceMap w)
  have hσ_sm : ContMDiffOn 𝓘(ℝ, Plane) IC₅ ∞ σ U :=
    S.sliceMarking.embedded.contMDiff.comp_contMDiffOn C.sliceMap_smooth
  have hσ_reg : ∀ w ∈ U, σ w ∈ regularExterior S := fun w hw => C.sliceMap_regular w hw
  -- Prove `mfderiv (circularChartMap S σ) (planeToSlot w)` is bijective via `sliceFlow S ∘ g_lift`!
  let F4 : Coord4 → S.SliceInt := fun x => axialSlice S (x 0) (x 1) (C.sliceMap (x 2, x 3))
  let Ω4 : Set Coord4 := {x : Coord4 | x 2 ^ 2 + x 3 ^ 2 < C.δ ^ 2}
  have hΩ4_o : IsOpen Ω4 :=
    isOpen_lt (((continuous_apply (2 : Fin 4)).pow 2).add ((continuous_apply (3 : Fin 4)).pow 2))
      continuous_const
  have hF4_sm : ContMDiffOn 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) ∞ F4 Ω4 := by
    have hp23 : ContDiff ℝ ∞ (fun x : Coord4 => (x 2, x 3)) :=
      (contDiff_apply ℝ (fun _ : Fin 4 => ℝ) (2 : Fin 4)).prodMk
        (contDiff_apply ℝ (fun _ : Fin 4 => ℝ) (3 : Fin 4))
    have hp01 : ContMDiffOn 𝓘(ℝ, Coord4) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ∞
        (fun x : Coord4 => (x 0, x 1)) Ω4 :=
      (contDiff_apply ℝ (fun _ : Fin 4 => ℝ) (0 : Fin 4)).contMDiff.contMDiffOn.prodMk
        (contDiff_apply ℝ (fun _ : Fin 4 => ℝ) (1 : Fin 4)).contMDiff.contMDiffOn
    have hsm_slice : ContMDiffOn 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) ∞
        (fun x : Coord4 => C.sliceMap (x 2, x 3)) Ω4 :=
      C.sliceMap_smooth.comp hp23.contMDiff.contMDiffOn (fun _ hx => hx)
    exact (axialSlice_smooth S).comp_contMDiffOn (hp01.prodMk hsm_slice)
  let p0 : (Slot → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (Sum.inr 0 : Slot)
  let p4 : (Slot → ℝ) →L[ℝ] Coord4 :=
    ({ toFun := fun v => ![v (.inr 1), v (.inr 2), v (.inl 0), v (.inl 1)]
       map_add' := fun a b => by ext i; fin_cases i <;> simp
       map_smul' := fun c a => by ext i; fin_cases i <;> simp } :
      (Slot → ℝ) →ₗ[ℝ] Coord4).toContinuousLinearMap
  let glift : (Slot → ℝ) → ℝ × S.SliceInt := fun v => (p0 v, F4 (p4 v))
  have hcirc_eq : circularChartMap S σ = sliceFlow S ∘ glift := by
    funext v
    simp only [Function.comp_apply, circularChartMap, sliceFlow, glift, p0, p4, F4, σ,
      ContinuousLinearMap.proj_apply, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
      AddHom.coe_mk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    rw [sliceMarking_axialSlice]
  have hσ_bij : ∀ w ∈ U,
      Function.Bijective (mfderiv 𝓘(ℝ, Slot → ℝ) IC₅ (circularChartMap S σ) (planeToSlot w)) := by
    intro w hw
    have hp4_w : p4 (planeToSlot w) = ![0, 0, w.1, w.2] := by
      ext i; fin_cases i <;> rfl
    have hF4_md : MDifferentiableAt 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) F4 (p4 (planeToSlot w)) := by
      have hw' : w.1 ^ 2 + w.2 ^ 2 < C.δ ^ 2 := by
        dsimp only [U] at hw; rw [C.regChart_target] at hw; exact hw
      rw [hp4_w]
      exact (hF4_sm.contMDiffAt (hΩ4_o.mem_nhds (by simpa [Ω4] using hw'))).mdifferentiableAt (by simp)
    have hF4p4_md : MDifferentiableAt 𝓘(ℝ, Slot → ℝ) 𝓘(ℝ, Coord4) (F4 ∘ p4) (planeToSlot w) :=
      hF4_md.comp (planeToSlot w) p4.hasFDerivAt.hasMFDerivAt.mdifferentiableAt
    have hp0_md : MDifferentiableAt 𝓘(ℝ, Slot → ℝ) 𝓘(ℝ, ℝ) p0 (planeToSlot w) :=
      p0.hasFDerivAt.hasMFDerivAt.mdifferentiableAt
    have hglift_md : MDifferentiableAt 𝓘(ℝ, Slot → ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord4)) glift (planeToSlot w) :=
      hp0_md.prodMk hF4p4_md
    have hsf_md : MDifferentiableAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord4)) IC₅ (sliceFlow S) (glift (planeToSlot w)) :=
      (sliceFlow_smooth S).mdifferentiable (by simp) _
    rw [hcirc_eq, mfderiv_comp (planeToSlot w) hsf_md hglift_md]
    have hbij_glift : Function.Bijective
        (mfderiv 𝓘(ℝ, Slot → ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord4)) glift (planeToSlot w)) := by
      have hprod_eq := mfderiv_prodMk hp0_md hF4p4_md
      have hcomp2 := mfderiv_comp (planeToSlot w) hF4_md p4.hasFDerivAt.hasMFDerivAt.mdifferentiableAt
      have hp0_eq : mfderiv 𝓘(ℝ, Slot → ℝ) 𝓘(ℝ, ℝ) p0 (planeToSlot w) = p0 :=
        p0.hasFDerivAt.hasMFDerivAt.mfderiv
      have hp4_eq : mfderiv 𝓘(ℝ, Slot → ℝ) 𝓘(ℝ, Coord4) p4 (planeToSlot w) = p4 :=
        p4.hasFDerivAt.hasMFDerivAt.mfderiv
      have hbij_F4 : Function.Bijective (mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) F4 (p4 (planeToSlot w))) := by
        have haux : ∀ {y : Coord4} (_ : y = ![0, 0, w.1, w.2]),
            Function.Bijective (mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) F4 ![0, 0, w.1, w.2]) →
            Function.Bijective (mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) F4 y) := by rintro _ rfl h; exact h
        have hw' : w.1 ^ 2 + w.2 ^ 2 < C.δ ^ 2 := by simpa [U, C.regChart_target] using hw
        exact haux hp4_w (C.F4_diffeo w hw')
      have hglift_eq : glift = fun x : Slot → ℝ => (p0 x, (F4 ∘ p4) x) := rfl
      have hinj : Function.Injective
          (mfderiv 𝓘(ℝ, Slot → ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord4)) glift (planeToSlot w)) := by
        intro u v huv
        rw [hglift_eq, hprod_eq] at huv
        change (mfderiv 𝓘(ℝ, Slot → ℝ) 𝓘(ℝ, ℝ) p0 (planeToSlot w) u,
            mfderiv 𝓘(ℝ, Slot → ℝ) 𝓘(ℝ, Coord4) (F4 ∘ p4) (planeToSlot w) u) =
          (mfderiv 𝓘(ℝ, Slot → ℝ) 𝓘(ℝ, ℝ) p0 (planeToSlot w) v,
            mfderiv 𝓘(ℝ, Slot → ℝ) 𝓘(ℝ, Coord4) (F4 ∘ p4) (planeToSlot w) v) at huv
        have h1 : (u : Slot → ℝ) (.inr 0) = (v : Slot → ℝ) (.inr 0) := by
          have hfst := congrArg Prod.fst huv
          dsimp only at hfst
          rw [hp0_eq] at hfst; exact hfst
        have h2 : p4 (u : Slot → ℝ) = p4 (v : Slot → ℝ) := by
          have hsnd := congrArg Prod.snd huv
          dsimp only at hsnd
          rw [hcomp2, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hp4_eq] at hsnd
          exact hbij_F4.1 hsnd
        exact funext fun s => by
          rcases s with a | b
          · fin_cases a
            · exact congrFun h2 2
            · exact congrFun h2 3
          · fin_cases b
            · exact h1
            · exact congrFun h2 0
            · exact congrFun h2 1
      have hdim : Module.finrank ℝ (TangentSpace 𝓘(ℝ, Slot → ℝ) (planeToSlot w)) =
          Module.finrank ℝ (TangentSpace (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord4)) (glift (planeToSlot w))) := by
        change Module.finrank ℝ (Slot → ℝ) = Module.finrank ℝ (ℝ × (Fin 4 → ℝ))
        simp [Module.finrank_prod]
      exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hinj⟩
    exact (mfderiv_sliceFlow_bijective S (glift (planeToSlot w))).comp hbij_glift
  obtain ⟨Φ, q, _, hsec_sm, hsec_reg, hq_sm, hq_pd, hpull, hloc_dif⟩ :=
    local_circular_splitting S hU_open hU_sc hσ_sm hσ_reg hσ_bij
  let sec : Plane → S.M := fun z =>
    S.stationFlow (Φ z 0) (S.axialFlow (Φ z 1) (Φ z 2) (σ z))
  refine ⟨{
    chart := C.regChart
    chart_mem := C.regChart_mem_maximalAtlas
    chart_connected := hU_conn
    sec := sec
    sec_smooth := hsec_sm
    sec_mem := hsec_reg
    proj_sec := fun z hz => by
      have hσz : σ z ∈ regularExterior S := hσ_reg z hz
      dsimp only [sec]
      rw [projReg_station S (Φ z 0) (axialFlow_mem_regularExterior S (Φ z 1) (Φ z 2) hσz),
          projReg_axial S (Φ z 1) (Φ z 2) hσz]
      apply Subtype.ext
      rw [projReg_eq_of_mem hσz, sliceProj_sliceMarking, C.regChart_symm_val hz]
    q := q
    q_smooth := hq_sm
    q_pos := hq_pd
    metric_pullback := hpull
    local_diffeo := hloc_dif }, ?_⟩
  change b.1 ∈ C.quotTube
  rw [← hqb]
  exact C.center_mem_quotTube


end

end TruthMines.Results.VacuumBlackLensNonexistence.Reduction.OrbitManifold
