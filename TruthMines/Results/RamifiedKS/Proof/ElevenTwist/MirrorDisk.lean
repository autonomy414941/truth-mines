module

public import TruthMines.Results.RamifiedKS.Proof.ElevenTwist.MirrorUnit

/-!
# Exact first variation of the separation of a pair of branch points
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

theorem constant_mul (f g : A) : constant (f*g) = constant f * constant g := by
  rw [← at_zero,← at_zero,← at_zero]
  rfl

def mirrorDisk (P Q : Params → A) (H : A → A) (r : ℂ) (b : Params) : A :=
  (r^2)⁻¹ • (P b * P b + H (P b)*Q b)

variable {P Q : Params → A} {H : A → A} {r c : ℂ} {f : ℂ → ℂ}

namespace Variation

variable (e : Variation P Q c r) (h : ScalarLift f r H)
include e h

theorem mirror_analytic : AnalyticAt ℂ (mirrorDisk P Q H r) 0 := by
  have hh : AnalyticAt ℂ (H ∘ P) 0 := h.1.comp_of_eq e.hP e.initP
  have ks : AnalyticAt ℂ (fun _ : Params => (r^2)⁻¹) 0 := analyticAt_const
  exact ks.smul ((e.hP.mul e.hP).add (hh.mul e.hQ))

omit h in
theorem mirror_origin (H : A → A) (hr : r ≠ 0) : mirrorDisk P Q H r 0 = Z^2 := by
  rw [mirrorDisk,e.initP,e.initQ,mul_zero,add_zero,smul_mul_assoc,mul_smul_comm,
    smul_smul r r,← pow_two,← pow_two,inv_smul_smul₀ (pow_ne_zero _ hr)]

theorem mirror_tangent (v : Params) :
    constant (fderiv ℂ (mirrorDisk P Q H r) 0 v) = (r^2)⁻¹ * (f 0 * affine v c) := by
  have hh : AnalyticAt ℂ (H ∘ P) 0 := h.1.comp_of_eq e.hP e.initP
  have hd := e.hP.differentiableAt.hasFDerivAt
  have hm := (hd.mul hd).add (hh.differentiableAt.hasFDerivAt.mul e.normal)
  have hs := (hasFDerivAt_const (𝕜:=ℂ) (x:=(0:Params)) ((r^2)⁻¹)).smul hm
  erw [hs.fderiv]
  simp [e.initQ,e.initP,smul_eq_mul,constant_mul,constant_Z,motion_constant,affine,
    constant_lift h]

theorem mirror_separation (hr : r ≠ 0) (hn : f 0 ≠ 0) :
    ∃ x, Prepared (mirrorDisk P Q H r) x ∧ LinearOpening (opening ∘ x) c := by
  obtain ⟨x,hx⟩ := prepare_two (e.mirror_analytic h) (e.mirror_origin H hr)
  refine ⟨x,hx,hx.holo,by rw [Function.comp_apply,hx.origin,opening_zero],
    -((r^2)⁻¹ * f 0),neg_ne_zero.mpr (mul_ne_zero (inv_ne_zero (pow_ne_zero _ hr)) hn),fun v => ?_⟩
  rw [hx.d_open,e.mirror_tangent h]
  ring

end Variation

end Jet

end Seam

end Tilt

end Bend

end

end TruthMines.ElevenTwist
