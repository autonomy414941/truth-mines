module

public import TruthMines.Results.RamifiedKS.Proof.ElevenTwist.LiftNorm

/-!
# Division by the disk coordinate with a constant remainder

This gives a short Banach-space proof of joint analyticity of
evaluation, without differentiating a family on a boundary circle.
-/

@[expose] public section

namespace TruthMines.ElevenTwist

noncomputable section

namespace Bend

namespace Tilt

open Filter Metric Set
open scoped Topology

namespace Seam

def assemble : ℂ × A →L[ℂ] C(D,ℂ) where
  toFun x := x.1 • (1 : C(D,ℂ)) + coord * x.2.val
  map_add' x y := by simp [add_smul,mul_add]; abel
  map_smul' c x := by simp [mul_smul,smul_add]
  cont := by fun_prop

theorem assembled (z : D) (x : ℂ × A) : assemble x z = x.1 + z.val*x.2.val z := by
  change x.1 * 1 + z.val*x.2.val z = _
  rw [mul_one]

theorem assembly_bound : AntilipschitzWith 2 assemble := by
  apply assemble.antilipschitz_of_bound
  rintro ⟨a,g⟩
  have ha := (assemble (a,g)).norm_coe_le_norm ⟨0,mem_closedBall_self (by norm_num)⟩
  rw [assembled] at ha
  simp only [zero_mul,add_zero] at ha
  rw [Prod.norm_def]
  push_cast
  refine max_le (by linarith [norm_nonneg (assemble (a,g))]) ?_
  apply disk_norm _ (by positivity)
  intro z hz
  have hb := (assemble (a,g)).norm_coe_le_norm z
  rw [assembled] at hb
  have hs := norm_sub_le (a + z.val*g.val z) a
  rw [add_sub_cancel_left,norm_mul,hz,one_mul] at hs
  linarith

theorem assembly_range {f : C(D,ℂ)} (hf : f ∈ Poly) : f ∈ Set.range assemble := by
  unfold Poly at hf
  induction hf using Algebra.adjoin_induction with
  | mem x hx =>
    rw [mem_singleton_iff] at hx
    subst x
    exact ⟨(0,1),ContinuousMap.ext fun z => by rw [assembled]; simp [coord]⟩
  | algebraMap r =>
    refine ⟨(r,0),ContinuousMap.ext fun z => ?_⟩
    rw [assembled]
    change r + z.val*0 = r
    ring
  | add x y _ _ h k =>
    obtain ⟨u,rfl⟩ := h
    obtain ⟨v,rfl⟩ := k
    exact ⟨u+v,map_add _ _ _⟩
  | mul x y _ _ h k =>
    obtain ⟨⟨a,f⟩,rfl⟩ := h
    obtain ⟨⟨b,g⟩,rfl⟩ := k
    refine ⟨(a*b,a • g + b • f + Z*f*g),ContinuousMap.ext fun z => ?_⟩
    rw [ContinuousMap.mul_apply,assembled,assembled,assembled]
    change a*b + z.val*(a*g.val z + b*f.val z + z.val*f.val z*g.val z) =
      (a+z.val*f.val z)*(b+z.val*g.val z)
    ring

def assembleA : ℂ × A →L[ℂ] A :=
  assemble.codRestrict A.toSubmodule fun x =>
    A.add_mem (A.smul_mem A.one_mem _) (A.mul_mem Z.property x.2.property)

theorem assembleA_bijective : Function.Bijective assembleA := by
  refine ⟨fun _ _ h => assembly_bound.injective (congrArg Subtype.val h),?_⟩
  intro f
  have hc : (f : C(D,ℂ)) ∈ closure (Poly : Set C(D,ℂ)) := f.property
  obtain ⟨x,hx⟩ := closure_minimal (fun _ hf => assembly_range hf)
    (assembly_bound.isClosed_range assemble.uniformContinuous) hc
  exact ⟨x,Subtype.ext hx⟩

def separate : A ≃L[ℂ] ℂ × A :=
  (ContinuousLinearEquiv.ofBijective assembleA
    (LinearMap.ker_eq_bot.mpr assembleA_bijective.1)
    (LinearMap.range_eq_top.mpr assembleA_bijective.2)).symm

theorem separate_value (x : A) (z : D) :
    x.val z = (separate x).1 + z.val*(separate x).2.val z :=
  (congrArg (fun y : A => y.val z) (separate.symm_apply_apply x).symm).trans (assembled z _)

end Seam

end Tilt

end Bend

end

end TruthMines.ElevenTwist
