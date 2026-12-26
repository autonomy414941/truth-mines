module

public import TruthMines.Results.KillingScreenRigidity.Coefficients
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

@[expose] public section

noncomputable section
open Filter Set Real
open scoped ContDiff Topology
open TruthMines.Results.SmoothExtremalKerrUniqueness

namespace TruthMines.Results.KillingScreenRigidity

open TruthMines.Results.StationaryPrehorizonClosure (along ex ey along_smooth along_comm along_eq along_zero)

/-! # The circle inequality forces a null normal disk germ -/

variable {g : Sym2Field4} {T : VecField4} {d : Surface} {U : Set Vec4} {Z : Vec4}

namespace Centered
variable (h : Centered g T U d)
include h

theorem leading_pos (hz : 0 < bilinForm4 (g (d 0)) (T (d 0)) Z) (θ : ℝ) :
    0 < leading g T d Z (0,θ) := by
  rw [leading, (h.initial θ).1, zero_mul, sub_zero]
  exact mul_pos (pow_pos (h.center θ).positive_scale 2) (by simpa [crossT,curve,point] using hz)

theorem signed_ne (hz : 0 < bilinForm4 (g (d 0)) (T (d 0)) Z) (θ : ℝ) :
    signed g T d Z (0,θ) ≠ 0 := by
  intro he
  have hh := (h.center θ).det Z
  rw [he, (h.initial θ).1, (h.initial θ).2] at hh
  have hz' := pow_pos (h.leading_pos hz θ) 2
  simpa using (ne_of_gt hz') (by simpa using hh.symm)

theorem polar_result (hm : CircleBound g T d) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ θ ∈ angles, L g T d (r,θ) = 0 ∧ X g T d (r,θ) = 0 := by
  obtain ⟨Z,hz⟩ := h.transverse
  have hc := fun θ => (h.center θ).coeffs_cont (h.leading_pos hz θ) (h.signed_ne hz θ)
  obtain ⟨K,hk,hb⟩ := uniform_bound (fun θ => (hc θ).1) (fun θ => (hc θ).2)
  have hu := uniform_positive (fun θ => ((h.center θ).smooth_leading Z).continuousAt)
    (fun θ => (h.center θ).signed_cont Z) (h.leading_pos hz) (h.signed_ne hz)
  refine vanish (h.near.mono fun _ hr θ => (hr θ).smooth_L)
    (h.near.mono fun _ hr θ => (hr θ).smooth_scale)
    (h.near.mono fun _ hr θ => (hr θ).smooth_X)
    (h.near.mono fun _ hr θ => (hr θ).positive_scale)
    h.angular_smooth h.twist_average h.initial hm hk ?_
  filter_upwards [h.regular.filter_mono nhdsWithin_le_nhds, hu.filter_mono nhdsWithin_le_nhds,
    hb, self_mem_nhdsWithin] with r hr hf ht (hp : 0 < r)
  obtain ⟨σ,hσ⟩ := orientation (line_cont (fun θ => (hr θ).self_of_nhds.signed_cont Z))
    (fun θ hθ => (hf θ hθ).2)
  refine ⟨σ, fun θ hθ => ?_⟩
  exact local_bound (hr θ).self_of_nhds.positive_scale hk (ht.2 θ hθ).1 (ht.2 θ hθ).2 ht.1
    (DiskPoint.balance (hr θ) hp (hf θ hθ).1 (hf θ hθ).2 (hσ θ hθ))

end Centered

theorem decompose (θ : ℝ) (v : Plane) :
    ∃ a b : ℝ, a • ray θ + b • tangent θ = v := by
  let c := cos (θ - π)
  let s := sin (θ - π)
  refine ⟨c * v.1 + s * v.2, -s * v.1 + c * v.2, ?_⟩
  have he : s^2 + c^2 = 1 := sin_sq_add_cos_sq _
  apply Prod.ext
  · change (c * v.1 + s * v.2) * c + (-s * v.1 + c * v.2) * (-s) = v.1
    linear_combination v.1 * he
  · change (c * v.1 + s * v.2) * s + (-s * v.1 + c * v.2) * c = v.2
    linear_combination v.2 * he

theorem DiskPoint.normal {q : Plane} (h : DiskPoint g T U d q)
    (hl : L g T d q = 0) (v : Plane) :
    bilinForm4 (g (d (arg q))) (T (d (arg q))) (fderiv ℝ d (arg q) v) = 0 := by
  obtain ⟨a,b,hv⟩ := decompose q.2 v
  change bilinForm4 (g (curve d q)) (T (curve d q)) (fderiv ℝ d (arg q) v) = 0
  rw [sym_pair (h.sym h.mem), ← eval_lower, ← hv, map_add, map_smul, map_smul]
  change evaluate (flat g T (curve d q)) (a • V d q + b • W d q) = 0
  have he (α x y : Vec4) : evaluate α (x + y) = evaluate α x + evaluate α y := by
    simp only [evaluate, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  rw [he, eval_smul, eval_smul]
  change a * compV d (flat g T) q + b * compW d (flat g T) q = 0
  rw [h.flat_V, h.flat_W, hl, mul_zero, mul_zero, add_zero]

theorem polar_near {P : Plane → Prop} (h0 : P 0)
    (h : ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ θ ∈ angles, P (arg (r,θ))) :
    ∀ᶠ a in 𝓝 (0:Plane), P a := by
  let z (a : Plane) : ℂ := ⟨a.1,a.2⟩
  have hc : Continuous z := by
    have he : z = fun x : Plane => (x.1 : ℂ) + x.2 * Complex.I := by
      funext x
      apply Complex.ext <;> simp [z]
    rw [he]
    fun_prop
  have hz : z 0 = 0 := rfl
  have ht : Tendsto (fun x => ‖z x‖) (𝓝 (0:Plane)) (𝓝 (0:ℝ)) := by
    simpa [hz] using (hc.norm.continuousAt (x := 0)).tendsto
  filter_upwards [ht.eventually (eventually_nhdsWithin_iff.mp h)] with a ha
  by_cases he : z a = 0
  · have hx : a = 0 := Prod.ext (congrArg Complex.re he) (congrArg Complex.im he)
    rwa [hx]
  have hp := norm_pos_iff.mpr he
  have hi : (z a).arg + π ∈ angles :=
    ⟨by linarith [Complex.neg_pi_lt_arg (z a)],
      by unfold period; linarith [Complex.arg_le_pi (z a)]⟩
  have hh : arg (‖z a‖, (z a).arg + π) = a := by
    apply Prod.ext
    · change ‖z a‖ * cos ((z a).arg + π - π) = a.1
      rw [add_sub_cancel_right, Complex.cos_arg he, mul_div_cancel₀ _ hp.ne']
    · change ‖z a‖ * sin ((z a).arg + π - π) = a.2
      rw [add_sub_cancel_right, Complex.sin_arg, mul_div_cancel₀ _ hp.ne']
  exact hh ▸ ha hp _ hi


end TruthMines.Results.KillingScreenRigidity
end
