module

public import TruthMines.Results.RamifiedKS.Proof.ElevenTwist.Opening
public import TruthMines.Results.RamifiedKS.Proof.ElevenTwist.TwoBranches

/-!
# Simple roots on a full disk are preserved on multiplying by a holomorphic unit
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

abbrev disk := closedBall (0:ℂ) 1
abbrev coreDisk := ball (0:ℂ) (1/4)

def Branches (f : ℂ → ℂ) : Prop :=
  ∃ x ∈ coreDisk, ∃ y ∈ coreDisk, x ≠ y ∧
    (∀ z ∈ disk, f z = 0 ↔ z = x ∨ z = y) ∧
    ∀ z ∈ disk, f z = 0 → deriv f z ≠ 0

def Single (f : ℂ → ℂ) : Prop :=
  ∃ x ∈ coreDisk, (∀ z ∈ disk, f z = 0 ↔ z = x) ∧ deriv f x ≠ 0

structure Equivalent (f g : ℂ → ℂ) : Prop where
  zeros : ∀ z ∈ disk, f z = 0 ↔ g z = 0
  simple : ∀ z ∈ U, g z = 0 → deriv g z ≠ 0 → deriv f z ≠ 0

theorem in_open {z : ℂ} (hz : z ∈ coreDisk) : z ∈ U :=
  ball_subset_ball (by norm_num) hz

variable {f g : ℂ → ℂ}

theorem Equivalent.branches (e : Equivalent f g) (h : Branches g) : Branches f := by
  obtain ⟨x,hx,y,hy,hne,he,hd⟩ := h
  refine ⟨x,hx,y,hy,hne,fun z hz => (e.zeros z hz).trans (he z hz),?_⟩
  intro z hz hf
  have h' := (e.zeros z hz).mp hf
  have hu : z ∈ U := by
    rcases (he z hz).mp h' with rfl|rfl
    · exact in_open hx
    · exact in_open hy
  exact e.simple z hu h' (hd z hz h')

theorem Equivalent.single (e : Equivalent f g) (h : Single g) : Single f := by
  obtain ⟨x,hx,he,hd⟩ := h
  refine ⟨x,hx,fun z hz => (e.zeros z hz).trans (he z hz),e.simple x (in_open hx) ?_ hd⟩
  exact (he x (ball_subset_closedBall (in_open hx))).mpr rfl

theorem equivalent_mul {u : ℂ → ℂ} (hu : ∀ z ∈ U, AnalyticAt ℂ u z)
    (hn : ∀ z ∈ disk, u z ≠ 0) (he : ∀ z ∈ disk, f z = u z * g z) :
    Equivalent f g := by
  refine ⟨fun z hz => by rw [he z hz,mul_eq_zero,or_iff_right (hn z hz)],?_⟩
  intro z hz hg hd
  have h : f =ᶠ[𝓝 z] u*g := by
    filter_upwards [isOpen_ball.mem_nhds hz] with t ht
    exact he t (ball_subset_closedBall ht)
  have hh := (hu z hz).differentiableAt.hasDerivAt.mul
    (differentiableAt_of_deriv_ne_zero hd).hasDerivAt
  rw [h.deriv_eq,hh.deriv,hg,mul_zero,zero_add]
  exact mul_ne_zero (hn z (ball_subset_closedBall hz)) hd

theorem at_disk (a : A) {z : ℂ} (hz : z ∈ U) : AnalyticAt ℂ (extend a.val) z :=
  (analytic_atPoint hz a).comp (f:=fun w => (w,a)) (x:=z) (analyticAt_id.prod analyticAt_const)

theorem unit_near :
    ∀ᶠ a : A in 𝓝 0, ∀ z : ℂ, 1 + extend a.val z ≠ 0 := by
  filter_upwards [ball_mem_nhds (0:A) one_pos] with a ha z
  have hv : ‖extend a.val z‖ < 1 :=
    (a.val.norm_coe_le_norm (clip z)).trans_lt (mem_ball_zero_iff.mp ha)
  intro h
  rw [show extend a.val z = -1 from eq_neg_of_add_eq_zero_left ((add_comm _ _).trans h)] at hv
  norm_num at hv

end Jet

end Seam

end Tilt

end Bend

end

end TruthMines.ElevenTwist
