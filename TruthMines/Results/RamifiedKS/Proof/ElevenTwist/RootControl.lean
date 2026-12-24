module

public import TruthMines.Results.RamifiedKS.Proof.ElevenTwist.DiskZeros
public import TruthMines.Results.RamifiedKS.Proof.ElevenTwist.MirrorDisk

/-!
# Uniform root statements for the interior maps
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

theorem shrink_disk {S : ℂ → Prop} (h : ∀ᶠ z in 𝓝 0, S z) :
    ∀ᶠ P : A in 𝓝 0, ∀ z, S (extend P.val z) := by
  obtain ⟨R,hR,hS⟩ := Metric.mem_nhds_iff.mp h
  filter_upwards [ball_mem_nhds (0:A) hR] with P hp z
  exact hS (mem_ball_zero_iff.mpr ((P.val.norm_coe_le_norm (clip z)).trans_lt
    (mem_ball_zero_iff.mp hp)))

theorem prepared_splits {F : Params → A} {x : Params → Remainders} (e : Prepared F x) :
    ∀ᶠ b in 𝓝 0, opening (x b) ≠ 0 → Branches (extend (F b).val) := by
  have ht : Tendsto x (𝓝 0) (𝓝 0) := by simpa only [e.origin] using e.analytic.continuousAt.tendsto
  filter_upwards [ht.eventually scale_quadratic,e.factor] with b hb he
  rwa [← he]

theorem old_root {r : ℂ} (hr : r ≠ 0) {P : Params → A} (hp : AnalyticAt ℂ P 0)
    (h₀ : P 0 = r • Z) : ∀ᶠ b in 𝓝 0, Single (extend (P b).val) := by
  have ht : AnalyticAt ℂ (fun b => r⁻¹ • P b) 0 :=
    (show AnalyticAt ℂ (fun _ : Params => r⁻¹) 0 from analyticAt_const).smul hp
  obtain ⟨x,ha,hx,he⟩ := prepare_one ht (by rw [h₀,inv_smul_smul₀ hr])
  have hv : Tendsto x (𝓝 0) (𝓝 0) := by simpa only [hx] using ha.continuousAt.tendsto
  filter_upwards [hv.eventually scale_linear,he] with b hb he'
  exact (equivalent_mul (u:=fun _ => r) (fun _ _ => analyticAt_const) (fun _ _ => hr)
    (by
      intro z _
      rw [he']
      change extend (P b).val z = r * (r⁻¹ * extend (P b).val z)
      rw [mul_inv_cancel_left₀ hr])).single hb

def branchEquation (a : ℂ) (R : ℂ × ℂ → ℂ) (m : ℂ → ℂ)
    (P Q : Params → A) (b : Params) (z : ℂ) :=
  extend (Q b).val z * m (extend (P b).val z) + (a*central R (extend (P b).val z))^2

def Opens (c a : ℂ) (R : ℂ × ℂ → ℂ) (m : ℂ → ℂ) (P Q : Params → A) : Prop :=
  ∃ f, LinearOpening f c ∧
    ∀ᶠ b in 𝓝 0, f b ≠ 0 → Branches (branchEquation a R m P Q b)

end Jet

end Seam

end Tilt

end Bend

end

end TruthMines.ElevenTwist
