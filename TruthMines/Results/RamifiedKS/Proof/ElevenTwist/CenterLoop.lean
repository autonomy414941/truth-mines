module

public import TruthMines.Results.RamifiedKS.Proof.ElevenTwist.TangentLift

/-!
# Linearization on the undeformed loop
-/

@[expose] public section

namespace TruthMines.ElevenTwist

noncomputable section

namespace Bend

namespace Tilt

open Filter Metric Set
open scoped Topology

namespace Seam

structure Axis (h g : ℂ × ℂ → ℂ) (H G : L × L → L) (t : L) : Prop where
  left : traceable h H (t,0)
  right : traceable g G (t,0)
  zero₁ : H (t,0) = t
  zero₂ : G (t,0) = 0
  d₁ : ∀ x, fderiv ℂ H (t,0) (x,0) = x
  d₂ : ∀ x y, fderiv ℂ G (t,0) (x,y) = t*y

theorem center_loops {h g : ℂ × ℂ → ℂ} (e : Normalized h g) :
    ∃ H G : L × L → L, ∀ᶠ t in 𝓝 0, Axis h g H G t := by
  obtain ⟨H,hH⟩ := realize_germ e.tangent
  obtain ⟨G,hG⟩ := realize_germ e.normal
  have ht : Tendsto (fun z : L => (z,(0:L))) (𝓝 0) (𝓝 0) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  refine ⟨H,G,?_⟩
  filter_upwards [ht.eventually hH,ht.eventually hG,compact_ev (d_axis e)] with t hl hr he
  have pt (x : L) (k : Band) : point k (x,0) = (ev L k x,0) := by simp [point]
  refine ⟨hl,hr,?_,?_,?_,?_⟩
  · apply ev_ext
    intro k
    rw [hl.2.self_of_nhds k,pt]
    exact (he k).2.2.1
  · apply ev_ext
    intro k
    rw [hr.2.self_of_nhds k,pt,map_zero]
    exact (he k).2.2.2.1
  · intro x
    apply ev_ext
    intro k
    have ha : AnalyticAt ℂ h (point k (t,0)) := by rw [pt]; exact (he k).1
    rw [tangent_point hl k ha,pt,pt]
    rw [show (ev L k x,(0:ℂ)) = ev L k x • ((1,0):ℂ × ℂ) by simp,map_smul,
      (he k).2.2.2.2.2.1,smul_eq_mul,mul_one]
  · intro x y
    apply ev_ext
    intro k
    obtain ⟨_,hg,_,_,hd,_,hz⟩ := he k
    have ha : AnalyticAt ℂ g (point k (t,0)) := by rw [pt]; exact hg
    have hp : point k (x,y) =
        ev L k x • ((1,0) : ℂ × ℂ) + ev L k y • ((0,1) : ℂ × ℂ) := by simp [point]
    rw [tangent_point hr k ha,pt,hp,map_add,map_smul,map_smul,hd,hz,smul_zero,
      zero_add,smul_eq_mul,mul_comm]
    rfl

end Seam

end Tilt

end Bend

end

end TruthMines.ElevenTwist
