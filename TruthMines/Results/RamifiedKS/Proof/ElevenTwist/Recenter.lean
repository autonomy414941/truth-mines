module

public import TruthMines.Results.RamifiedKS.Proof.ElevenTwist.JointValue

/-!
# Joint evaluation on the full open disk

Restriction to a smaller closed disk is a bounded linear map on
the disk algebra. This reduces every interior point to its center.
-/

@[expose] public section

namespace TruthMines.ElevenTwist

noncomputable section

namespace Bend

namespace Tilt

open Filter Metric Set
open scoped Topology

namespace Seam

variable {z s : ℂ}

def subdisk (h : ‖z‖+‖s‖ ≤ 1) : C(D,D) where
  toFun x := ⟨z + s*x.val, by
    rw [mem_closedBall_zero_iff]
    refine (norm_add_le _ _).trans (le_trans ?_ h)
    rw [norm_mul]
    exact add_le_add_right
      (mul_le_of_le_one_right (norm_nonneg _) (mem_closedBall_zero_iff.mp x.property)) _⟩
  continuous_toFun := by fun_prop

theorem subdisk_poly (h : ‖z‖+‖s‖ ≤ 1) {f : C(D,ℂ)} (hf : f ∈ Poly) :
    f.comp (subdisk h) ∈ Poly := by
  unfold Poly at hf
  induction hf using Algebra.adjoin_induction with
  | mem x hx =>
    rw [mem_singleton_iff] at hx
    subst x
    have he : coord.comp (subdisk h) = z • (1:C(D,ℂ)) + s • coord := by
      ext1 y
      change z + s*y.val = z*1 + s*y.val
      ring
    rw [he]
    exact Poly.add_mem (Poly.smul_mem Poly.one_mem _)
      (Poly.smul_mem (Algebra.subset_adjoin (mem_singleton _)) _)
  | algebraMap a => exact Poly.algebraMap_mem a
  | add x y _ _ hx hy => exact Poly.add_mem hx hy
  | mul x y _ _ hx hy => exact Poly.mul_mem hx hy

def scaleDisk (h : ‖z‖+‖s‖ ≤ 1) : A →L[ℂ] A where
  toFun f := ⟨f.val.comp (subdisk h),map_mem_closure (f:=ContinuousMap.compCLM ℂ ℂ (subdisk h))
    (ContinuousMap.compCLM ℂ ℂ (subdisk h)).continuous
    (show f.val ∈ closure (Poly : Set C(D,ℂ)) from f.property)
    (t:= (Poly : Set C(D,ℂ))) (fun _ hg => subdisk_poly h hg)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := ((ContinuousMap.compCLM ℂ ℂ (subdisk h)).continuous.comp
    continuous_subtype_val).subtype_mk _

attribute [local fun_prop] analyticAt_fst analyticAt_snd

theorem analytic_atPoint (hz : z ∈ U) (f : A) : AnalyticAt ℂ atPoint (z,f) := by
  have hz' := mem_ball_zero_iff.mp hz
  let t : ℂ := ↑(1-‖z‖)
  have ht : ‖t‖ = 1-‖z‖ := by rw [show t = Complex.ofReal (1-‖z‖) from rfl,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (sub_pos.mpr hz')]
  have hn : t ≠ 0 := norm_pos_iff.mp (ht.symm ▸ sub_pos.mpr hz')
  have h : ‖z‖ + ‖t‖ ≤ 1 := by linarith
  let g := fun p : ℂ × A => ((p.1-z)/t,scaleDisk h p.2)
  have hg : AnalyticAt ℂ g (z,f) := by
    exact ((analyticAt_fst.sub analyticAt_const).div analyticAt_const hn).prod
      (((scaleDisk h).analyticAt _).comp analyticAt_snd)
  have h₀ : g (z,f) = (0,scaleDisk h f) := by simp [g]
  apply ((analytic_evaluation _).comp_of_eq hg h₀).congr
  have hu : ∀ᶠ p in 𝓝 (z,f), (g p).1 ∈ closedBall (0:ℂ) 1 := by
    apply hg.continuousAt.fst.eventually
    dsimp only;rw [h₀];exact closedBall_mem_nhds _ one_pos
  filter_upwards [hu] with p hp
  change p.2.val (subdisk h (clip ((p.1-z)/t))) = p.2.val (clip p.1)
  have he : (subdisk h (clip ((p.1-z)/t))).val = p.1 := by
    change z + t*(clip ((p.1-z)/t)).val = _
    rw [clip_val hp,mul_div_cancel₀ _ hn,add_sub_cancel]
  conv_rhs => rw [← he,clip_coe]

theorem evaluate_joint {X : ℂ → A} {b : ℂ} (hx : AnalyticAt ℂ X b) (hz : z ∈ U) :
    AnalyticAt ℂ (evaluate X) (z,b) :=
  (analytic_atPoint hz (X b)).comp (f:=fun w : ℂ × ℂ => (w.1,X w.2)) (x:=(z,b))
    (analyticAt_fst.prod (hx.comp (f:=fun w : ℂ × ℂ => w.2) (x:=(z,b)) analyticAt_snd))

end Seam

end Tilt

end Bend

end

end TruthMines.ElevenTwist
