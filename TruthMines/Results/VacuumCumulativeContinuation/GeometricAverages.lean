module

public import TruthMines.Results.VacuumCumulativeContinuation.AverageSegment
import Mathlib.Tactic.Linarith

/-! # One-step and two-step estimates averaged over past directions -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumSimilarityRigidity
open TruthMines.Results.VacuumCumulativeContinuation.Atlas
namespace TruthMines.Results.VacuumCumulativeContinuation

open TruthMines.VacuumShrinkingEndContinuation
open TruthMines.VacuumTrappedSurfaces
open TruthMines.Results.VacuumCumulativeContinuation.Polar
variable {M : Type*} [TopologicalSpace M] {dev : VacuumDevelopment4 M}
  {R Λ t : ℝ} {Φ : V → M} {g : Sym2Field4} {p : V}

def gather (g : Sym2Field4) (j : ℕ) (t s : ℝ) :=
  sampleBall s (curv g j (t-s))

variable {r K : ℝ} {x : Vec3}

theorem gather_cont (W : ShrinkingVacuumEndWindow4 dev R Λ Φ) (hr : Reach R t r) (j : ℕ) :
    ContinuousOn (fun z : Vec3 × ℝ => gather (dev.pullbackMetric Φ) j t z.2 z.1)
      (ballAt t ×ˢ Icc 0 r) :=
  continuousOn_setIntegral_closedBall (F := fun z => flight (dev.pullbackMetric Φ)
    j t z.1.1 z.2 z.1.2) ((isCompact_closedBall _ _).prod isCompact_Icc) 0 1
      (flight_cont (P := (Vec3 × ℝ) × Vec3) W hr j
        (X := fun z => z.1.1) (Y := Prod.snd) (S := fun z => z.1.2)
        (by fun_prop) (by fun_prop) (by fun_prop)
        (fun _ h => h.1.1) (fun _ h => h.2) (fun _ h => h.1.2))

theorem gather_fixed (W : ShrinkingVacuumEndWindow4 dev R Λ Φ) (hr : Reach R t r)
    (j : ℕ) (hx : x ∈ ballAt t) :
    ContinuousOn (fun s => gather (dev.pullbackMetric Φ) j t s x) (Icc 0 r) :=
  (gather_cont W hr j).comp (f := fun s => (x,s)) (continuousOn_const.prodMk continuousOn_id)
    (fun _ hs => ⟨hx,hs⟩)

theorem flight_endpoint (W : ShrinkingVacuumEndWindow4 dev R Λ Φ) (hr : Reach R t r)
    (j : ℕ) (hx : x ∈ ballAt t) :
    ContinuousOn (fun y => flight (dev.pullbackMetric Φ) j t x y r) disk :=
  flight_cont W hr j continuousOn_const continuousOn_id continuousOn_const
    (fun _ _ => hx) (fun _ h => h) (fun _ _ => right_mem_Icc.mpr hr.radius.le)

theorem flight_fixed (W : ShrinkingVacuumEndWindow4 dev R Λ Φ) (hr : Reach R t r)
    (j : ℕ) (hx : x ∈ ballAt t) :
    ContinuousOn (fun z : Vec3 × ℝ => flight (dev.pullbackMetric Φ) j t x z.1 z.2)
      (disk ×ˢ Icc 0 r) :=
  flight_cont W hr j continuousOn_const continuousOn_fst continuousOn_snd
    (fun _ _ => hx) (fun _ h => h.1) (fun _ h => h.2)

theorem gather_once (hΛ : 2 ≤ Λ) (W : ShrinkingVacuumEndWindow4 dev R Λ Φ)
    (hr : Reach R t r) (j : ℕ) (hk : rateFactor Λ j ≤ K) (hx : x ∈ ballAt t) :
    let g := dev.pullbackMetric Φ
    let B := growth g R K t
    diskVol * curv g j t x ≤ B * gather g j t r x +
      B*K * ∫ s in (0:ℝ)..r, gather g (j+1) t s x := by
  intro g B
  refine average_segment (v := curv g j t x) (a := B) (b := B*K)
    (f := fun y => flight g j t x y r) (F := fun y => flight g (j+1) t x y) hr.radius
    (flight_endpoint W hr j hx) (flight_fixed W hr (j+1) hx) ?_
  intro y hy
  have h := along_ray hΛ W hr j hk hx hy
  simpa only [flight,sub_zero,zero_smul,add_zero] using h.once (growth_bound W hr h.rate)

theorem gather_twice (hΛ : 2 ≤ Λ) (W : ShrinkingVacuumEndWindow4 dev R Λ Φ)
    (hr : Reach R t r) (j : ℕ) (hk : rateFactor Λ (j+1) ≤ K) (hx : x ∈ ballAt t) :
    let g := dev.pullbackMetric Φ
    let B := growth g R K t
    diskVol * curv g j t x ≤ B * (gather g j t r x + K*r*gather g (j+1) t r x) +
      B*K^2 * ∫ s in (0:ℝ)..r, s*gather g (j+2) t s x := by
  intro g B
  have hk' : rateFactor Λ j ≤ K := by
    refine le_trans ?_ hk
    unfold rateFactor
    rw [Nat.cast_add,Nat.cast_one]
    linarith only [sq_nonneg Λ]
  have hf := flight_endpoint W hr j hx
  have hg := (flight_endpoint W hr (j+1) hx).const_mul (K*r)
  have h := average_segment (F := fun y s => s * flight g (j+2) t x y s)
    (a := B) (b := B*K^2) (v := curv g j t x) hr.radius (hf.add hg)
    (continuousOn_snd.mul (flight_fixed W hr (j+2) hx)) (fun y hy => by
      have h₁ := along_ray hΛ W hr j hk' hx hy
      have h₂ := along_ray hΛ W hr (j+1) hk hx hy
      simpa only [flight,sub_zero,zero_smul,add_zero,Pi.add_apply] using
        h₁.twice h₂ (growth_bound W hr h₁.rate))
  simp only [Pi.add_apply] at h
  rw [integral_add (hf.integrableOn_compact (isCompact_closedBall _ _))
    (hg.integrableOn_compact (isCompact_closedBall _ _))] at h
  simp_rw [integral_const_mul] at h
  exact h

end TruthMines.Results.VacuumCumulativeContinuation
