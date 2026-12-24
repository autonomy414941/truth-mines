module

public import TruthMines.Results.RamifiedKS.Proof.ElevenTwist.FirstOrder

/-!
# Analytic point and tangent evaluation on a parametrized disk
-/

@[expose] public section

namespace TruthMines.ElevenTwist

noncomputable section

namespace Bend

namespace Tilt

open Filter Metric Set
open scoped Topology

namespace Seam

namespace Jet

def readAt (P : Params → A) (p : Frame) := extend (P p.2).val p.1
def speed (P : Params → A) (p : Frame) := fderiv ℂ (readAt P) p (1,0)
def tangentMap (P Q : Params → A) (p : Frame) :=
  (readAt P p,readAt Q p,speed Q p / speed P p)

variable {P Q : Params → A} {r : ℂ}

theorem analytic_read (hp : AnalyticAt ℂ P 0) : AnalyticAt ℂ (readAt P) 0 := by
  have he : AnalyticAt ℂ (fun z : Frame => (z.1,P z.2)) 0 :=
    analyticAt_fst.prod (AnalyticAt.comp (g:=P) (f:=fun p : Frame => p.2) (x:=0) hp
      analyticAt_snd)
  exact (analytic_evaluation (P 0)).comp (f:=fun z : Frame => (z.1,P z.2)) (x:=0) he

theorem analytic_speed (hp : AnalyticAt ℂ P 0) : AnalyticAt ℂ (speed P) 0 :=
  ((ContinuousLinearMap.apply ℂ ℂ ((1,0):Frame)).analyticAt _).comp (analytic_read hp).fderiv

theorem speed_deriv (hp : AnalyticAt ℂ P 0) :
    ∀ᶠ p in 𝓝 (0:Frame), HasDerivAt (extend (P p.2).val) (speed P p) p.1 := by
  filter_upwards [(analytic_read hp).eventually_analyticAt] with p ha
  have hd := (hasDerivAt_id' p.1).prodMk (hasDerivAt_const p.1 p.2)
  exact ha.differentiableAt.hasFDerivAt.comp_hasDerivAt _ hd

theorem speed_center (hp : AnalyticAt ℂ P 0) :
    ∀ᶠ b in 𝓝 (0:Params), speed P (0,b) = linearCoeff (P b) := by
  have ht : Tendsto (fun b : Params => ((0:ℂ),b)) (𝓝 0) (𝓝 0) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  filter_upwards [ht.eventually (speed_deriv hp)] with b hb
  exact hb.unique (first_at_zero _)

theorem speed_initial (hp : AnalyticAt ℂ P 0) (h₀ : P 0 = r • Z) : speed P 0 = r := by
  change speed P (0,0) = _
  rw [(speed_center hp).self_of_nhds,h₀,map_smul,linear_Z,smul_eq_mul,mul_one]

theorem central_tangent (hp : P 0 = r • Z) (hq : AnalyticAt ℂ Q 0) (hq₀ : Q 0 = 0) :
    ∀ᶠ z : ℂ in 𝓝 0, tangentMap P Q (z,0) = (r*z,0,0) := by
  have ht : Tendsto (fun z : ℂ => (z,(0:Params))) (𝓝 0) (𝓝 0) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  filter_upwards [ht.eventually (speed_deriv hq),closedBall_mem_nhds (0:ℂ) one_pos] with z hd hz
  have h : speed Q (z,0) = 0 := by
    change HasDerivAt (extend (Q 0).val) (speed Q (z,0)) z at hd
    rw [hq₀] at hd
    exact hd.unique (hasDerivAt_const z (0:ℂ))
  unfold tangentMap readAt
  simp only [hp,hq₀,h,zero_div]
  change (r*(clip z).val,(0:ℂ),(0:ℂ)) = _
  rw [clip_val hz]

end Jet

end Seam

end Tilt

end Bend

end

end TruthMines.ElevenTwist
