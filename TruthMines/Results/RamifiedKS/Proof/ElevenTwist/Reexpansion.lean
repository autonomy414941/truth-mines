module

public import TruthMines.Results.RamifiedKS.Proof.ElevenTwist.Outer
public import TruthMines.Results.RamifiedKS.Proof.ElevenTwist.Clutch

/-!
# Expanding the polar part at another disk

A principal part on a distant circle is regular throughout the
present disk. Both the extension and the boundary estimates use
the completed disk algebra.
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

def kernel (a r z : ℂ) := (r/4)/(a+r*z)

theorem moving_kernel {a : ℂ} (ha : a ≠ 0) :
    ∀ᶠ r in 𝓝 (0:ℂ), ∃ f : A, ∀ z : D,
      f.val z = kernel a r z.val ∧ f.val z ∈ U := by
  let R := fun r : ℂ => a • (1:A) + r • Z
  have hc : Continuous R := by unfold R;fun_prop
  have hu : IsUnit (R 0) := by
    have e : R 0 = algebraMap ℂ A a := by simp [R,Algebra.algebraMap_eq_smul_one]
    exact e.symm ▸ (isUnit_iff_ne_zero.mpr ha).map (algebraMap ℂ A)
  have ht : ∀ᶠ r in 𝓝 (0:ℂ), ∀ z : D, a+r*z.val ≠ 0 ∧ kernel a r z.val ∈ U := by
    apply on_closed
    intro z
    have hf : ContinuousAt (fun p : ℂ × D => a+p.1*p.2.val) (0,z) := by fun_prop
    have hn : a+0*z.val ≠ 0 := by simp [ha]
    have hg : ContinuousAt (fun p : ℂ × D => kernel a p.1 p.2.val) (0,z) :=
      (continuous_fst.continuousAt.div_const _).div hf hn
    exact (hf.eventually_ne hn).and (hg.eventually (isOpen_ball.mem_nhds
      (by simp [kernel] : kernel a 0 z.val ∈ U)))
  filter_upwards [ht,hc.continuousAt.eventually (Units.isOpen.mem_nhds hu)] with r h h'
  obtain ⟨b,hb⟩ := isUnit_iff_exists_inv.mp h'
  refine ⟨(r/4) • b,fun z => ?_⟩
  have he : (a+r*z.val)*b.val z = 1 := by
    have he' := congrArg (fun x : A => x.val z) hb
    change (a*(1:ℂ)+r*z.val)*b.val z = 1 at he'
    simpa using he'
  have hd : ((r/4) • b : A).val z = kernel a r z.val := by
    change r/4 * b.val z = _
    rw [kernel,eq_div_iff (h z).1,mul_assoc,mul_comm (b.val z),he,mul_one]
  exact ⟨hd,hd.symm ▸ (h z).2⟩

def asDisk (f : A) (h : ∀ z : D, f.val z ∈ U) : C(D,D) :=
  ⟨fun z => ⟨f.val z,ball_subset_closedBall (h z)⟩,by fun_prop⟩

theorem closed_compose (w : C(D,D)) (hw : coord.comp w ∈ A) (f : A) :
    f.val.comp w ∈ A := by
  let h := ContinuousMap.compRightAlgHom ℂ ℂ w
  have H : A ≤ A.comap h := by
    apply Subalgebra.topologicalClosure_minimal
    · rw [Poly,Algebra.adjoin_le_iff]
      exact Set.singleton_subset_iff.mpr hw
    · exact Poly.isClosed_topologicalClosure.preimage (ContinuousMap.compCLM ℂ ℂ w).continuous
  exact H f.property

def reexpand (f : A) (h : ∀ z : D, f.val z ∈ U) : A →L[ℂ] A :=
  let w := asDisk f h
  let C := (ContinuousMap.compCLM ℂ ℂ w).comp A.toSubmodule.subtypeL
  let H : A →L[ℂ] A := C.codRestrict A.toSubmodule (closed_compose w f.property)
  (ContinuousLinearMap.mul ℂ A f).comp H

theorem reexpand_eval (f : A) (h : ∀ z : D, f.val z ∈ U) (g : A) (z : D) :
    (reexpand f h g).val z = f.val z * extend g.val (f.val z) := by
  change f.val z * g.val (asDisk f h z) = _
  rw [show f.val z = (asDisk f h z).val from rfl,extend,clip_coe]

def term (g : A) (z : ℂ) := z * extend g.val z

structure Spill (a r : ℂ) (C : L →L[ℂ] L) : Prop where
  regular : ∀ g : L, polar (C g) = 0
  values : ∀ g : L, ∀ k : Band, ev L k (C g) = term (polar g) (kernel a r (p k))
  inside : ∀ z : D, kernel a r z.val ∈ U

theorem spill {a : ℂ} (ha : a ≠ 0) :
    ∀ᶠ r in 𝓝 (0:ℂ), ∃ C, Spill a r C := by
  filter_upwards [moving_kernel ha] with r hr
  obtain ⟨f,hf⟩ := hr
  have hi := fun z => (hf z).2
  refine ⟨inc.comp ((reexpand f hi).comp polar),fun g => pol_inc _,?_,?_⟩
  · intro g k
    change (reexpand f hi (polar g)).val (left k) = _
    rw [reexpand_eval,(hf (left k)).1]
    rfl
  · intro z
    rw [← (hf z).1]
    exact hi z

end Jet

end Seam

end Tilt

end Bend

end

end TruthMines.ElevenTwist
