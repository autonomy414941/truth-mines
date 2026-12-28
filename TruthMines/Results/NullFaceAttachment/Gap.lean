module

public import TruthMines.Results.NullFaceAttachment.Action
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # A differential inequality preserving a longitudinal gap -/

@[expose] public noncomputable section

open Set Metric Filter MeasureTheory Function
open scoped ContDiff Topology
open TruthMines.Results.WeakNullPatchEnergy

namespace TruthMines.Results.NullFaceAttachment

open Chart

lemma gap_estimate {w : Plane} {K k v u u' c c' : ℝ} (hv : 0 < v)
    (h : 0 < k) (hA : ‖w‖^2 ≤ K * v * (v + u))
    (hB : -(1+‖v⁻¹ • w‖^2) ≤ k * (c - c'))
    (hc : c ≤ v⁻¹ * u) (hc' : v⁻¹ * u' ≤ c') :
    0 ≤ k * (u-u') + (1+K) * v + K*u := by
  have h1 := hB.trans (mul_le_mul_of_nonneg_left (sub_le_sub hc hc') h.le)
  rw [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs] at h1
  have h2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg v)
  have hh : v^2 * -(1+(v⁻¹)^2 * ‖w‖^2) = -v^2-‖w‖^2 := by
    field_simp
    ring
  have hh' : v^2 * (k * (v⁻¹ * u - v⁻¹ * u')) = v * (k * (u-u')) := by
    field_simp
  rw [hh,hh'] at h2
  exact nonneg_of_mul_nonneg_right (by linarith only [hA,h2]) hv

namespace Crossing

variable {g : Optical} {Y : Chart} {m : Event → Form} (d : Crossing g Y m)
  {p q : Event} {h : ℝ → ℝ}
include d

lemma vertical_scaled (hp : p ∈ Y.source) (r : ℝ) :
    g.metric p (r • vertical Y p) (r • vertical Y p) ≤ 0 := by
  have h := d.vertical_neg hp
  rw [d.hit.isometry _ hp] at h ⊢
  simp only [map_smul, smul_apply,smul_eq_mul]
  linarith only [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg r) h.le]

/-- A vertical and a constant-time comparison curve are evaluated
at the same (v,x) and with the same angular velocity. -/
lemma comparison (hp : p ∈ Y.source) (hq : q ∈ Y.source)
    (Z : Event) (hz : (Z.1,Z.2.1,dt Y q Z) =
      ((vertical Y p).1,(vertical Y p).2.1,(0:ℝ)))
    (hh : 0 < h (p.2.2 - q.2.2))
    (hcost : ∀ w, -(1+‖w‖^2) ≤ h (p.2.2-q.2.2) * (cost g p w - cost g q w)) :
    let V := vertical Y p
    0 ≤ h (p.2.2 - q.2.2) * (V.2.2-Z.2.2) + (1+d.K)*V.1 + d.K*V.2.2 := by
  let V := vertical Y p
  have hV : 0 < V.1 := d.vpos hp
  have hm : Z.1 = V.1 := by have h' := congrArg Prod.fst hz; exact h'
  have hn : Z.2.1 = V.2.1 := by have h' := congrArg (fun e : Event => e.2.1) hz; exact h'
  have ht : dt Y q Z = 0 := congrArg (fun e : Event => e.2.2) hz
  have h1 := d.timelike_cost hp (Z := V.1⁻¹ • V) (inv_mul_cancel₀ hV.ne')
    (d.vertical_scaled hp _)
  have h2 := d.level_cost hq (Z := V.1⁻¹ • Z)
    (by change V.1⁻¹ * Z.1 = 1;rw [hm,inv_mul_cancel₀ hV.ne'])
    (by unfold dt at *;rw [map_smul,Prod.smul_fst,ht,smul_zero])
  change V.1⁻¹ * Z.2.2 ≤ cost g q (V.1⁻¹ • Z.2.1) at h2
  rw [hn] at h2
  exact gap_estimate hV hh (d.vertical_rates hp).2 (hcost _) h1 h2

end Crossing

end TruthMines.Results.NullFaceAttachment
