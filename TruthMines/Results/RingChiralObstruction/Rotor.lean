module

public import TruthMines.Results.RingChiralObstruction.Vector
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section

open Set Filter VectorField
open scoped ContDiff Topology

namespace TruthMines.Results.RingChiralObstruction

open Real
open scoped RealInnerProductSpace

/-! Variation for the constant bracket −2 times the vector product.
The two perpendicular coefficients integrate rotation through angle 2rt. -/

namespace Rotor

def s (r t : ℝ) := sin (2*r*t)/(2*r)
def c (r t : ℝ) := (1-cos (2*r*t))/(2*r)

lemma s_deriv {r : ℝ} (h : 0 < r) (t : ℝ) :
    HasDerivAt (s r) (1-2*r*c r t) t := by
  have d := (((hasDerivAt_id' t).const_mul (2*r)).sin).div_const (2*r)
  convert d using 1
  · rfl
  unfold c
  field_simp
  ring

lemma c_deriv {r : ℝ} (h : 0 < r) (t : ℝ) :
    HasDerivAt (c r) (2*r*s r t) t := by
  have d := ((((hasDerivAt_id' t).const_mul (2*r)).cos).const_sub 1).div_const (2*r)
  convert d using 1
  · rfl
  unfold s
  field_simp

lemma sq_sum {r : ℝ} (h : 0 < r) (t : ℝ) :
    s r t ^ 2 + c r t ^ 2 = (sin (r*t)/r)^2 := by
  unfold s c
  rw [mul_assoc, sin_two_mul,cos_two_mul]
  field_simp
  have e := sin_sq_add_cos_sq (r*t)
  rw [show cos (r*t)^2 = 1 - sin (r*t)^2 by linarith]
  ring

def model (r a : ℝ) (n d : V) (t : ℝ) : V :=
  (t*a) • n + (s r t • d + c r t • cross n d)

lemma initial (r a : ℝ) (n d : V) : model r a n d 0 = 0 := by simp [model,s,c]

variable {r a : ℝ} {n d : V}

lemma rate (hr : 0 < r) (hn : ‖n‖ = 1) (hd : ⟪n,d⟫ = 0) (a t : ℝ) :
    HasDerivAt (model r a n d)
      (a • n + d + (2 : ℝ) • cross (r • n) (model r a n d t)) t := by
  have p := ((hasDerivAt_id' t).mul_const a).smul_const n
  have q := (s_deriv hr t).smul_const d
  have u := (c_deriv hr t).smul_const (cross n d)
  convert p.add (q.add u) using 1
  · rfl
  unfold model
  rw [scale_cross,cross_add,cross_scale,cross_same,cross_add,cross_scale,cross_scale,
    cross_rotate hn hd]
  module

lemma model_sq (hr : 0 < r) (hn : ‖n‖ = 1) (hd : ⟪n,d⟫ = 0) (a t : ℝ) :
    ‖model r a n d t‖^2 = t^2*a^2 + (sin (r*t)/r)^2 * ‖d‖^2 := by
  have u : ⟪(t*a) • n, s r t • d + c r t • cross n d⟫ = 0 := by
    simp [inner_add_right,real_inner_smul_left,real_inner_smul_right,hd]
  have v : ⟪s r t • d,c r t • cross n d⟫ = 0 := by
    simp [real_inner_smul_left,real_inner_smul_right]
  unfold model
  rw [pyth u,pyth v,scal_sq,scal_sq,scal_sq,hn,cross_unit hn hd,← sq_sum hr]
  ring

lemma lower {x : ℝ} (hx : 0 < x) (h : x ≤ radius) : 3/8 ≤ sin x / x := by
  have hr := radius_pos
  have t : 3/8 * radius ≤ sin radius := by
    rw [show radius = π - π/3 by unfold radius; ring,sin_pi_sub,sin_pi_div_three]
    have p : 5/3 ≤ √3 := by
      have q := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
      nlinarith [Real.sqrt_nonneg 3]
    linarith [pi_upper]
  have z := strictConcaveOn_sin_Icc.concaveOn.2 ⟨le_rfl,pi_pos.le⟩
    ⟨hr.le,radius_lt.le⟩ (sub_nonneg.mpr ((div_le_one hr).mpr h))
    (div_nonneg hx.le hr.le) (sub_add_cancel 1 (x / radius))
  simp only [smul_eq_mul,sin_zero,mul_zero,zero_add,div_mul_cancel₀ _ hr.ne'] at z
  apply (le_div_iff₀ hx).mpr
  calc
    _ = x/radius * (3/8*radius) := by field_simp
    _ ≤ _ := (mul_le_mul_of_nonneg_left t (div_nonneg hx.le hr.le)).trans z

end Rotor

namespace Rotor

structure Solution (v b : V) (M : ℝ → V) : Prop where
  init : M 0 = 0
  rate : ∀ t : ℝ, HasDerivAt M (b + (2:ℝ) • cross v (M t)) t

variable {r : ℝ} {n d : V}

lemma inside_bounds (hr : 0 < r) (hs : r ≤ radius) (hn : ‖n‖ = 1) (hd : ⟪n,d⟫ = 0)
    (a : ℝ) :
    (∀ t ∈ Icc (0:ℝ) 1, ‖model r a n d t‖ ≤ ‖a • n + d‖) ∧
    3/8 * ‖a • n + d‖ ≤ ‖model r a n d 1‖ := by
  have eq : ‖a • n + d‖^2 = a^2 + ‖d‖^2 := by
    rw [pyth (by rw [real_inner_smul_left,hd,mul_zero]),scal_sq,hn]
    ring
  constructor
  · intro t ht
    have h := (div_le_one hr).mpr (show sin (r*t) ≤ r by
      have p := sin_le (mul_nonneg hr.le ht.1)
      nlinarith [ht.2])
    have lo : 0 ≤ sin (r*t)/r :=
      div_nonneg (sin_nonneg_of_nonneg_of_le_pi (mul_nonneg hr.le ht.1)
        (by nlinarith [ht.2,radius_lt])) hr.le
    have m : (sin (r*t)/r)^2 ≤ 1 := by nlinarith
    have k : t^2 ≤ 1 := by nlinarith [ht.1,ht.2]
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [eq,model_sq hr hn hd]
    exact add_le_add (mul_le_of_le_one_left (sq_nonneg _) k)
      (mul_le_of_le_one_left (sq_nonneg _) m)
  · apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [mul_pow,eq,model_sq hr hn hd,mul_one]
    have h : (3/8:ℝ)^2 ≤ (sin r/r)^2 := by nlinarith [lower hr hs]
    nlinarith [mul_le_mul_of_nonneg_right h (sq_nonneg ‖d‖),sq_nonneg a]

lemma inside {v : V} (h : ‖v‖ ≤ radius) (b : V) :
    ∃ M, Solution v b M ∧ (∀ t ∈ Icc (0:ℝ) 1, ‖M t‖ ≤ ‖b‖) ∧
      3/8 * ‖b‖ ≤ ‖M 1‖ := by
  by_cases z : v = 0
  · subst v
    refine ⟨fun t : ℝ => t • b, ⟨zero_smul ..,fun t => ?_⟩,fun t ht => ?_,?_⟩
    · simpa [cross] using (hasDerivAt_id' t).smul_const b
    · rw [norm_smul,Real.norm_of_nonneg ht.1]
      exact mul_le_of_le_one_left (norm_nonneg _) ht.2
    · simp only [one_smul]
      linarith [norm_nonneg b]
  have p := norm_pos_iff.mpr z
  obtain ⟨n,hn,ev⟩ := normalized_v p
  obtain ⟨a,d,hd,rfl⟩ := perp_split hn b
  refine ⟨model ‖v‖ a n d, ⟨initial ..,fun t => ?_⟩, inside_bounds p h hn hd a⟩
  have a₀ := rate p hn hd a t
  rw [← ev] at a₀
  exact a₀

lemma pole {v b : V} (e : ‖v‖ = π) (orth : ⟪v,b⟫ = 0) :
    ∃ M, Solution v b M ∧ (∀ t ∈ Icc (0:ℝ) 1, ‖M t‖ ≤ ‖b‖ / π) ∧ M 1 = 0 := by
  obtain ⟨n,hn,ev⟩ := normalized_v (show 0 < ‖v‖ by rw [e]; exact pi_pos)
  rw [e] at ev
  rw [ev,real_inner_smul_left] at orth
  have o := (mul_eq_zero.mp orth).resolve_left pi_pos.ne'
  refine ⟨model π 0 n b, ⟨initial ..,fun t => ?_⟩,fun t _ => ?_,?_⟩
  · rw [ev]
    simpa using rate pi_pos hn o 0 t
  · apply le_of_sq_le_sq _ (by positivity)
    rw [model_sq pi_pos hn o,div_pow,div_pow]
    have h : sin (π*t)^2 ≤ 1 := by
      nlinarith [sin_sq_add_cos_sq (π*t),sq_nonneg (cos (π*t))]
    have m := mul_le_of_le_one_left (show 0 ≤ ‖b‖^2 / π^2 by positivity) h
    simpa [mul_div_assoc,div_mul_eq_mul_div] using m
  · have h := model_sq pi_pos hn o 0 1
    simp at h
    exact h

end Rotor

namespace Arc

variable {e f u : V}

lemma decompose (he : ‖e‖ = 1) (hf : ‖f‖ = 1) (o : ⟪e,f⟫ = 0) (hu : ‖u‖ = 1) :
    ∃ (z : V) (a : ℝ), ‖z‖ = 1 ∧ ⟪e,z⟫ = 0 ∧ 0 ≤ a ∧ a ≤ π ∧
      u = cos a • e + sin a • z := by
  obtain ⟨b,d,hd,rfl⟩ := perp_split he u
  have sq := pyth (a := b • e) (b := d) (by rw [real_inner_smul_left,hd,mul_zero])
  rw [hu,scal_sq,he] at sq
  have c : cos (arccos b) = b := cos_arccos (by nlinarith [sq_nonneg ‖d‖])
    (by nlinarith [sq_nonneg ‖d‖])
  have s : sin (arccos b) = ‖d‖ := by
    rw [sin_arccos,show 1-b^2 = ‖d‖^2 by nlinarith,Real.sqrt_sq (norm_nonneg _)]
  by_cases t : d = 0
  · exact ⟨f,arccos b,hf,o,arccos_nonneg b,arccos_le_pi b,by simp [c,s,t]⟩
  obtain ⟨z,hz,dz⟩ := normalized_v (norm_pos_iff.mpr t)
  have h := congrArg (fun w => ⟪e,w⟫) dz
  rw [hd,real_inner_smul_right] at h
  have oz := (mul_eq_zero.mp h.symm).resolve_left (norm_ne_zero_iff.mpr t)
  exact ⟨z,arccos b,hz,oz,arccos_nonneg b,arccos_le_pi b,by rw [c,s,← dz]⟩

def arc (e f : V) (a t : ℝ) := cos (a*t) • e + sin (a*t) • f
def vel (e f : V) (a t : ℝ) := a • (-(sin (a*t)) • e + cos (a*t) • f)

lemma unit (he : ‖e‖ = 1) (hf : ‖f‖ = 1) (o : ⟪e,f⟫ = 0) (a t : ℝ) :
    ‖arc e f a t‖ = 1 := by
  have h := pyth (a := cos (a*t) • e) (b := sin (a*t) • f)
    (by rw [real_inner_smul_left,real_inner_smul_right,o]; ring)
  rw [scal_sq,scal_sq,he,hf] at h
  unfold arc
  nlinarith [sin_sq_add_cos_sq (a*t),norm_nonneg (cos (a*t) • e + sin (a*t) • f)]

lemma speed (he : ‖e‖ = 1) (hf : ‖f‖ = 1) (o : ⟪e,f⟫ = 0) {a : ℝ} (ha : 0 ≤ a)
    (t : ℝ) : ‖vel e f a t‖ = a := by
  have u := unit he hf o 1 (a*t + π/2)
  simp only [arc,one_mul,cos_add_pi_div_two,sin_add_pi_div_two] at u
  rw [vel,norm_smul,Real.norm_of_nonneg ha,u,mul_one]

lemma perp (he : ‖e‖ = 1) (hf : ‖f‖ = 1) (o : ⟪e,f⟫ = 0) (a t : ℝ) :
    ⟪arc e f a t,vel e f a t⟫ = 0 := by
  have op : ⟪f,e⟫ = 0 := (real_inner_comm ..).trans o
  simp only [arc,vel,real_inner_smul_right,inner_add_left,inner_add_right,
    real_inner_smul_left,real_inner_self_eq_norm_sq,he,hf,o,op]
  ring

lemma deriv (e f : V) (a t : ℝ) : HasDerivAt (arc e f a) (vel e f a t) t := by
  have h := (hasDerivAt_id' t).const_mul a
  convert (h.cos.smul_const e).add (h.sin.smul_const f) using 1
  · rfl
  unfold vel
  module

/-- Short path on the velocity sphere, allowing antipodal directions. -/
theorem join (he : ‖e‖ = 1) (hf : ‖f‖ = 1) (o : ⟪e,f⟫ = 0) (hu : ‖u‖ = 1) :
    ∃ γ : ℝ → V, γ 0 = π • e ∧ γ 1 = π • u ∧
      ∀ t, ‖γ t‖ = π ∧ ∃ b, HasDerivAt γ b t ∧ ⟪γ t,b⟫ = 0 ∧ ‖b‖ ≤ π^2 := by
  obtain ⟨z,a,hz,oz,ha,la,rfl⟩ := decompose he hf o hu
  refine ⟨fun t => π • arc e z a t,by simp [arc],by simp [arc],
    fun t => ?_⟩
  refine ⟨by simp [norm_smul,unit he hz oz,Real.norm_of_nonneg pi_pos.le],
    π • vel e z a t,(deriv e z a t).const_smul π,?_,?_⟩
  · rw [real_inner_smul_left,real_inner_smul_right,perp he hz oz]
    ring
  · rw [norm_smul,Real.norm_of_nonneg pi_pos.le,speed he hz oz ha,pow_two]
    exact mul_le_mul_of_nonneg_left la pi_pos.le

end Arc

end TruthMines.Results.RingChiralObstruction
