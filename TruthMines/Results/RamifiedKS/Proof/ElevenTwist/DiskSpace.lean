module

public import Mathlib.Analysis.Complex.AbsMax
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.ContinuousMap.Algebra
public import Mathlib.Analysis.Normed.Operator.Banach
public import Mathlib.Analysis.Normed.Algebra.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# The disk algebra for the outer and inner parametrizations

Use the uniform closure of polynomials. We only need this inclusion
in the algebra of functions holomorphic in the open disk.
-/

@[expose] public section

namespace TruthMines.ElevenTwist

noncomputable section

namespace Bend

namespace Tilt

open Filter Metric Set
open scoped Topology

namespace Seam

abbrev D := ↥(closedBall (0:ℂ) 1)
abbrev U := ball (0:ℂ) 1

def coord : C(D,ℂ) := ⟨Subtype.val,continuous_subtype_val⟩

def Poly : Subalgebra ℂ C(D,ℂ) := Algebra.adjoin ℂ {coord}

def A : Subalgebra ℂ C(D,ℂ) := Poly.topologicalClosure

instance : CompleteSpace A :=
  Poly.isClosed_topologicalClosure.completeSpace_coe

def Z : A := ⟨coord,Poly.le_topologicalClosure (Algebra.subset_adjoin (mem_singleton _))⟩

open Classical in
def clip (z : ℂ) : D :=
  if hz : z ∈ closedBall (0:ℂ) 1 then ⟨z,hz⟩ else ⟨0,mem_closedBall_self (by norm_num)⟩

@[simp] theorem clip_coe (z : D) : clip z.val = z := by simp [clip,z.property]

theorem clip_val {z : ℂ} (hz : z ∈ closedBall (0:ℂ) 1) : (clip z).val = z := by
  simp [clip,hz]

def extend (f : C(D,ℂ)) (z : ℂ) : ℂ := f (clip z)

theorem extend_cont (f : C(D,ℂ)) : ContinuousOn (extend f) (closedBall (0:ℂ) 1) := by
  rw [continuousOn_iff_continuous_domRestrict]
  simpa [extend,domRestrict_def] using f.continuous

theorem entire {f : C(D,ℂ)} (h : f ∈ Poly) :
    ∃ H : ℂ → ℂ, Differentiable ℂ H ∧ ∀ z : D, f z = H z := by
  unfold Poly at h
  induction h using Algebra.adjoin_induction with
  | mem x hx =>
    rw [mem_singleton_iff] at hx
    subst x
    exact ⟨id,differentiable_id,fun _ => rfl⟩
  | algebraMap z => exact ⟨fun _ => z,differentiable_const z, fun _ => rfl⟩
  | add f g _ _ ih jh =>
    obtain ⟨F,hF,hf⟩ := ih
    obtain ⟨G,hG,hg⟩ := jh
    exact ⟨F+G,hF.add hG,fun z => by simp [hf,hg]⟩
  | mul f g _ _ ih jh =>
    obtain ⟨F,hF,hf⟩ := ih
    obtain ⟨G,hG,hg⟩ := jh
    exact ⟨F*G,hF.mul hG,fun z => by simp [hf,hg]⟩

theorem poly_diff {f : C(D,ℂ)} (h : f ∈ Poly) : DifferentiableOn ℂ (extend f) U := by
  obtain ⟨H,hH,he⟩ := entire h
  apply hH.differentiableOn.congr
  intro z hz
  rw [extend,he,clip_val (ball_subset_closedBall hz)]

theorem disk_diff (f : A) : DifferentiableOn ℂ (extend f) U := by
  have h : (f : C(D,ℂ)) ∈ closure (Poly : Set C(D,ℂ)) := f.property
  obtain ⟨s,hs,hl⟩ := mem_closure_iff_seq_limit.mp h
  have hu : TendstoUniformlyOn (fun n => extend (s n)) (extend f) atTop U := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [Metric.tendstoUniformly_iff.mp
      (ContinuousMap.tendsto_iff_tendstoUniformly.mp hl) ε hε] with n hn
    exact fun z _ => hn (clip z)
  exact hu.tendstoLocallyUniformlyOn.differentiableOn
    (Eventually.of_forall fun n => poly_diff (hs n)) isOpen_ball

theorem disk_norm (f : A) {M : ℝ} (hp : 0 ≤ M)
    (h : ∀ z : D, ‖z.val‖ = 1 → ‖f.val z‖ ≤ M) : ‖f‖ ≤ M := by
  refine ((f : C(D,ℂ)).norm_le hp).mpr fun z => ?_
  have hd : DiffContOnCl ℂ (extend f) U :=
    ⟨disk_diff f,(extend_cont f).mono closure_ball_subset_closedBall⟩
  have hz : z.val ∈ closure U := by
    rw [closure_ball _ one_ne_zero]
    exact z.property
  have hb (x : ℂ) (hx : x ∈ frontier U) : ‖extend f x‖ ≤ M := by
    rw [frontier_ball _ one_ne_zero] at hx
    apply h
    rw [clip_val (sphere_subset_closedBall hx)]
    simpa [mem_sphere_iff_norm] using hx
  simpa [extend] using Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hd hb hz

end Seam

end Tilt

end Bend

end

end TruthMines.ElevenTwist
