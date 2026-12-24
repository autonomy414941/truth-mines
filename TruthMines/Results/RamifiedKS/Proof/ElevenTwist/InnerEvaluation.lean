module

public import TruthMines.Results.RamifiedKS.Proof.ElevenTwist.FamilyOnBand
public import TruthMines.Results.RamifiedKS.Proof.ElevenTwist.Transverse

/-!
# Evaluation of the inner chart recovers a transverse deformation
-/

@[expose] public section

namespace TruthMines.ElevenTwist

noncomputable section

namespace Bend

namespace Tilt

open Filter Metric Set
open scoped Topology

namespace Seam

def evaluation (P Q : ℂ → A) (x : ℂ × ℂ) := (evaluate P x,evaluate Q x)

theorem evaluation_transverse {r : ℂ} {ε : ℝ} {h g : ℂ × ℂ → ℂ}
    {X Y P Q : ℂ → A} (hr : r ≠ 0) (a : Charts h g r ε X Y P Q) :
    Transverse (evaluation P Q) r := by
  have he : AnalyticAt ℂ (evaluation P Q) 0 :=
    (eval_analytic a.hP).prod (eval_analytic a.hQ)
  refine ⟨he,?_,hr,?_⟩
  · filter_upwards [closedBall_mem_nhds (0:ℂ) one_pos] with z hz
    change ((P 0).val (clip z),(Q 0).val (clip z)) = _
    rw [a.initP,a.initQ]
    change (r * (clip z).val,(0:ℂ)) = _
    rw [clip_val hz]
  · have hd := (hasDerivAt_const (0:ℂ) (0:ℂ)).prodMk (hasDerivAt_id' (0:ℂ))
    have hq := (he.differentiableAt.hasFDerivAt.comp_hasDerivAt (f:=fun z : ℂ => ((0:ℂ),z)) 0 hd)
    have h₁ := (ContinuousLinearMap.snd ℂ ℂ ℂ).hasFDerivAt.comp_hasDerivAt _ hq
    have h₂ := (ev A (clip 0)).hasFDerivAt.comp_hasDerivAt (0:ℂ) a.tangent
    have hg : (fderiv ℂ (evaluation P Q) 0 (0,1)).2 = 1 := h₁.unique h₂
    rw [hg]
    exact one_ne_zero

end Seam

end Tilt

end Bend

end

end TruthMines.ElevenTwist
