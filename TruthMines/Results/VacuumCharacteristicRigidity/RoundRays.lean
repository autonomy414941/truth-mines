module
public import TruthMines.Results.VacuumCharacteristicRigidity.RoundFlows
public import TruthMines.Results.VacuumCharacteristicRigidity.RoundAngular
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Affine generators, limits and angular frames on the same tube -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Bundle Filter
open scoped Manifold ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.CurvatureOperator
open TruthMines.Results.VacuumSimilarityRigidity
namespace TruthMines.Results.VacuumCharacteristicRigidity
namespace Round
open ConeExample AtlasConnection
local notation "I₄" => 𝓘(ℝ, V)
local notation "∂₀" => AtlasConnection.chosenFlat (E := V) (M := V)
local notation "T" => axes 0
local notation "Fld" => PseudoRiemannianMetric.TangentField I₄ V

def depth (t : ℝ) : ℝ := width*(1-t)
def ray (x : V) (t : ℝ) := pt (outward x) (r x) (depth t ^ 4 * r x)

variable {x : V} {t : ℝ}

theorem depth_pos (ht : t ∈ Ico (0:ℝ) 1) : 0 < depth t := mul_pos wp (sub_pos.mpr ht.2)

theorem values (hx : x ∈ tube) (ht : t ∈ Ico (0:ℝ) 1) :
    Polar (ray x t) (outward x) (r x) (depth t ^ 4 * r x) := by
  have h : depth t ≤ width := mul_le_of_le_one_right wp.le (by linarith [ht.1])
  exact polar (time_zero _) (unit_out hx.1) (rpos hx.1) hx.2.1
    (mul_pos (pow_pos (depth_pos ht) _) (rpos hx.1)) (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (depth_pos ht).le h _) (rpos hx.1).le)

theorem position (hx : x ∈ tube) (ht : t ∈ Ico (0:ℝ) 1) :
    A.z (ray x t) = depth t :=
  z_val (values hx ht).mem (depth_pos ht)
    ((values hx ht).qval.trans (mul_div_cancel_right₀ _ (rpos hx.1).ne'))

theorem passes (hx : x ∈ tube) : x ∈ ray x '' Ico 0 1 := by
  have h := div_pos (zpos hx.1) wp
  have g := (div_le_one wp).mpr (zbound hx)
  refine ⟨1 - z x / width,⟨by linarith,by linarith⟩,?_⟩
  have v : depth (1-z x/width) = z x := by rw [depth,sub_sub_cancel,mul_div_cancel₀ _ wp.ne']
  rw [ray,v,fourth hx.1,q,div_mul_cancel₀ _ (rpos hx.1).ne',unroll hx.1]

theorem motion (hx : x ∈ tube) (ht : t ∈ Ico (0:ℝ) 1) :
    Moves (ray x) t ((4*width*A.z (ray x t)^3) • A.out (ray x t)) := by
  have hd : HasDerivAt depth (-width) t := by
    have h := ((hasDerivAt_id' t).const_sub 1).const_mul width
    rw [mul_neg,mul_one] at h
    exact h
  refine path_rate (outward x) (hasDerivAt_const t (r x))
    ((hd.fun_pow 4).mul_const (r x)) _ ?_
  change (_ : V) = ((4*width*A.z (ray x t)^3) •
    (r (ray x t) • (T+outward (ray x t)) : V) : V)
  rw [position hx ht,(values hx ht).rn,(values hx ht).direction]
  norm_num
  module

theorem generator (hx : x ∈ tube) : Generator A tube width (ray x) := by
  have H : ∀ᶠ t in 𝓝[<] (1:ℝ), t ∈ Ico (0:ℝ) 1 := by
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht
    exact ⟨ht.1.le,ht.2⟩
  have ht : Tendsto id (𝓝[<] (1:ℝ)) (𝓝 1) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hd : Tendsto depth (𝓝[<] (1:ℝ)) (𝓝 0) := by
    unfold depth
    simpa only [id_eq,sub_self,mul_zero] using
      (tendsto_const_nhds (x := width)).mul ((tendsto_const_nhds (x := 1)).sub ht)
  have hq : Tendsto (fun t => q (ray x t)) (𝓝[<] 1) (𝓝 0) := by
    have h4 : Tendsto (fun t => depth t ^ 4) (𝓝[<] 1) (𝓝 0) := by simpa using hd.pow 4
    apply h4.congr'
    filter_upwards [H] with t e
    exact ((values hx e).qval.trans (mul_div_cancel_right₀ _ (rpos hx.1).ne')).symm
  have hh : Tendsto (fun t => 1-q (ray x t)) (𝓝[<] 1) (𝓝 1) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1:ℝ))).sub hq
  have hi : Tendsto (fun t => ratio (ray x t)) (𝓝[<] 1) (𝓝 1) := by
    have e := hh.inv₀ one_ne_zero
    rw [inv_one] at e
    apply e.congr'
    filter_upwards [H] with t h
    exact (ratio_inv (values hx h).mem.1).symm
  refine ⟨fun _ h => (values hx h).mem,fun _ => position hx,
    fun _ => motion hx,?_,?_,?_,?_⟩
  · have l := (tendsto_const_nhds (x := (2:ℝ))).mul
      ((Real.continuousAt_log one_ne_zero).tendsto.comp hh)
    rw [Real.log_one,mul_zero] at l
    apply l.congr'
    filter_upwards [H] with t h
    change 2 * Real.log (1 - q (ray x t)) = 2 * Real.log (radius (ray x t)/r (ray x t))
    rw [ratio_eq (values hx h).mem.1]
  · have l := (tendsto_const_nhds (x := (2:ℝ))).sub ((tendsto_const_nhds (x := (2:ℝ))).mul hi)
    rw [mul_one,sub_self] at l
    exact l
  · have l := hq.mul ((tendsto_const_nhds (x := (2:ℝ))).mul hi)
    rw [zero_mul] at l
    apply l.congr'
    filter_upwards [H] with t h
    rw [← fourth (values hx h).mem.1]
    rfl
  · exact tendsto_const_nhds

theorem rays (hx : x ∈ tube) :
    ∃ (γ : ℝ → V) (c : Spin (V → ℝ)), Generator A tube width γ ∧
      ParallelRay flat ∂₀ observer A small γ c ∧ x ∈ γ '' Ico 0 1 := by
  obtain ⟨a,he⟩ := pole_at _ (time_zero x) (unit_out hx.1)
  refine ⟨ray x,a.spin,generator hx,⟨?_,?_,?_⟩,passes hx⟩
  · simp [Pole.spin]
    positivity
  · intro _ _
    simp [Pole.spin]
    positivity
  intro t ht
  have h := (values hx ht).mem
  have d := (values hx ht).direction.trans he.symm
  have k := a.centre h.1 d
  refine ⟨a.basis k,a.calibrated k d sp (bound h),rfl,Eventually.of_forall (fun _ => rfl),?_⟩
  simp [Pole.spin,a.vanishes d _ a.ni,a.vanishes d _ a.nj,sp.le]

theorem layer : Layer flat ∂₀ observer A tube width small where
  width := wp
  small := by norm_num [width,small]
  size := by norm_num [small]
  scales := fun _ h => ⟨rpos h.1,zpos h.1,zbound h⟩
  rays := fun _ => rays
  cut := fun _ h _ => cut_data h
  flow := ⟨fun _ h e b _ => cyl_flow h e b,fun _ h b _ => inc_flow h b⟩
  z_diff := fun _ h => z_diff h.1
  fourth := by
    intro x hx
    filter_upwards [(show IsOpen side from collar.side_open).eventually_mem hx.1] with y h
    change r y * z y ^ 4 = -w y
    rw [fourth h,q,mul_div_cancel₀ _ (rpos h).ne']

end Round

end TruthMines.Results.VacuumCharacteristicRigidity
