module

public import TruthMines.Results.KerrDeSitterKillingObstruction.Velocity
public import TruthMines.Results.KerrDeSitterKillingObstruction.Acceleration
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! At an edge the ray is parallel to the stationary field. Its angular
acceleration points into the band, or vanishes in the degenerate case. -/
@[expose] public noncomputable section
open Set Filter Matrix
open scoped Topology
open TruthMines.Core.Geometry.Lorentzian.Coordinate
namespace TruthMines.Results.KerrDeSitterKillingObstruction

namespace Parameters
variable {b : Parameters} {l u r x ω : ℝ} {p v : V}

private theorem edge_ray (z : b.B ω r x = 0) :
    b.ray ω r x 1 = 0 ∧ b.ray ω r x = b.ray ω r x 2 • stationary ω := by
  have y : b.ray ω r x 1 = 0 := by simp [ray,z]
  refine ⟨y,?_⟩
  have t := b.rate ω r x
  rw [z,mul_zero] at t
  ext i
  fin_cases i <;> simp [stationary,y,sub_eq_zero.mp t,mul_comm]

theorem edge_turn (h : b.Exterior l u) (hr : p 0 ∈ Ioo l u) (hx : p 1 ∈ Ioo (-1) 1)
    (z : b.B ω (p 0) (p 1) = 0) :
    ∃ c : ℝ, 0 ≤ c ∧ acceleration b p (b.ray ω (p 0) (p 1)) 1 =
      c * deriv (b.B ω (p 0)) (p 1) := by
  let v := b.ray ω (p 0) (p 1)
  have j := h.angular hx
  have s := h.sig hr (p 1)
  have i := h.xi
  refine ⟨b.J (p 1)*v 2^2 / (2*b.Ξ^2*b.σ (p 0) (p 1)^2),by positivity,?_⟩
  obtain ⟨y,o⟩ := edge_ray z
  have m (t : ℝ) : pair (b.metric (axis p 1 t)) v v =
      v 2 ^ 2 * (b.B ω (p 0) t / (b.Ξ^2*b.σ (p 0) t)) := by
    have pv : v = v 2 • stationary ω := o
    conv_lhs => rw [pv]
    rw [pair,mulVec_smul,smul_dotProduct,dotProduct_smul,← pair,norm,axis_same,
      axis_other p (by decide : (0 : Fin 4) ≠ 1)]
    simp only [smul_eq_mul]
    ring
  have db : DifferentiableAt ℝ (b.B ω (p 0)) (p 1) := by unfold B J W; fun_prop
  have ds : DifferentiableAt ℝ (fun t => b.Ξ^2*b.σ (p 0) t) (p 1) := by unfold σ; fun_prop
  have d := (db.hasDerivAt.div ds.hasDerivAt (mul_pos (sq_pos_of_pos i) s).ne').const_mul
    (v 2^2)
  change acceleration b p v 1 = _
  rw [h.turn (v := v) hr hx (Or.inr rfl) y]
  rw [funext m]
  simp only [Pi.div_apply] at d
  rw [d.deriv,z]
  change b.J (p 1)/b.σ (p 0) (p 1)/2 * _ = _
  field_simp
  ring

private theorem inward {g : ℝ → ℝ} {c a : ℝ} (z : g x = 0) (dg : DifferentiableAt ℝ g x)
    (hc : 0 ≤ c) (ha : a = c * deriv g x) :
    ∀ᶠ s : ℝ in 𝓝 0, 0 ≤ g (x + s^2/2*a) := by
  by_cases az : a = 0
  · simp [az,z]
  have dn : deriv g x ≠ 0 := by intro v; simp [v] at ha; contradiction
  have cp := hc.lt_of_ne (by intro e; rw [← e,zero_mul] at ha; contradiction)
  have pos : 0 < deriv g x*a := by
    rw [ha,mul_left_comm,← sq]
    exact mul_pos cp (sq_pos_of_ne_zero dn)
  have d : HasDerivAt (fun t => g (x+t*a)) (deriv g x*a) 0 := by
    have k : HasDerivAt g (deriv g x) (x+0*a) := by simpa using dg.hasDerivAt
    have dd := k.comp 0 (((hasDerivAt_id' (0:ℝ)).mul_const a).const_add x)
    rw [one_mul] at dd
    exact dd
  have pt := eventually_nhdsWithin_iff.mp (d.tendsto_slope_zero_right.eventually
    (lt_mem_nhds pos))
  have lim : Tendsto (fun s : ℝ => s^2/2) (𝓝 0) (𝓝 0) := by
    simpa using (show ContinuousAt (fun s : ℝ => s^2/2) 0 from by fun_prop).tendsto
  filter_upwards [lim.eventually pt] with t ht
  rcases (div_nonneg (sq_nonneg t) (show (0:ℝ) ≤ 2 by norm_num)).eq_or_lt with e | lt
  · simp [← e,z]
  have k := ht lt
  simp only [zero_add,zero_mul,add_zero,z,sub_zero,smul_eq_mul] at k
  exact (pos_of_mul_pos_right k (inv_pos.mpr lt).le).le

theorem edge_stays (h : b.Exterior l u) (hr : p 0 ∈ Ioo l u) (hx : p 1 ∈ Ioo (-1) 1)
    (z : b.B ω (p 0) (p 1) = 0) :
    ∀ᶠ t in 𝓝 0, 0 ≤ b.B ω (p 0) (jet b p (b.ray ω (p 0) (p 1)) t 1) := by
  obtain ⟨c,hc,e⟩ := edge_turn h hr hx z
  have db : DifferentiableAt ℝ (b.B ω (p 0)) (p 1) := by unfold B J W; fun_prop
  simpa only [jet,Pi.add_apply,Pi.smul_apply,smul_eq_mul,(edge_ray z).1,mul_zero,add_zero]
    using inward z db hc e

end Parameters

end TruthMines.Results.KerrDeSitterKillingObstruction
