module

public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Tactic.Linarith

/-! Grids of arbitrary positive real scale, including dimension zero. -/
@[expose] public section

noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology
open scoped Classical

namespace Projection.Thermal
variable {ι : Type} [Fintype ι] {s : ℝ}

def grid (s : ℝ) (z : ι → ℤ) : ι → ℝ := fun i => (z i:ℝ)/s
def cell (s : ℝ) (z : ι → ℤ) :=
  univ.pi (fun i => Ico (grid s z i) (((z i:ℝ)+1)/s))

def tag (s : ℝ) (x : ι → ℝ) : ι → ℤ := fun i => ⌊x i*s⌋
def round (s : ℝ) (x : ι → ℝ) := grid s (tag s x)

theorem measurable_round (s : ℝ) : Measurable (round (ι:=ι) s) := by
  have hm : Measurable (tag (ι:=ι) s) := Measurable.of_eval fun i =>
    Int.measurable_floor.comp ((show Measurable (fun x : ι → ℝ => x i) from measurable_pi_apply i).mul_const s)
  exact (measurable_of_countable (grid (ι:=ι) s)).comp hm

omit [Fintype ι] in
theorem mem_cell (hs : 0 < s) (z : ι → ℤ) (x : ι → ℝ) :
    x ∈ cell s z ↔ tag s x = z := by
  simp only [cell,mem_univ_pi,mem_Ico,grid,div_le_iff₀ hs,lt_div_iff₀ hs,funext_iff,
    tag,Int.floor_eq_iff]

theorem cell_volume (hs : 0 < s) (z : ι → ℤ) :
    volume.real (cell s z) = (s^Fintype.card ι)⁻¹ := by
  have he (i : ι) : ((z i:ℝ)+1)/s-grid s z i = s⁻¹ := by
    rw [grid,add_div,add_sub_cancel_left,one_div]
  simp [Measure.real,cell,Real.volume_pi_Ico,he,
    ENNReal.toReal_ofReal (inv_nonneg.mpr hs.le)]

theorem round_bound (hs : 0 < s) (x : ι → ℝ) :
    ‖round s x - x‖ ≤ s⁻¹ := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  rw [Pi.sub_apply,Real.norm_eq_abs,abs_le]
  have hx := Int.floor_le (x i*s)
  have hy := Int.lt_floor_add_one (x i*s)
  change -s⁻¹ ≤ (↑⌊x i*s⌋:ℝ)/s - x i ∧ (↑⌊x i*s⌋:ℝ)/s - x i ≤ s⁻¹
  rw [le_sub_iff_add_le,le_div_iff₀ hs,sub_le_iff_le_add,div_le_iff₀ hs,
    add_mul,neg_mul,inv_mul_cancel₀ hs.ne',add_mul,inv_mul_cancel₀ hs.ne']
  constructor <;> linarith

theorem round_tendsto (x : ι → ℝ) :
    Tendsto (fun s : ℝ => round s x) atTop (𝓝 x) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) ?_ tendsto_inv_atTop_zero
  filter_upwards [eventually_gt_atTop (0:ℝ)] with s hs
  exact round_bound hs x

theorem grid_sum (hs : 0 < s) {f : (ι → ℝ) → ℝ}
    (hi : Integrable (fun x => f (round s x))) :
    HasSum (fun z : ι → ℤ => f (grid s z) / s^Fintype.card ι) (∫ x, f (round s x)) := by
  have hU : ⋃ z : ι → ℤ, cell s z = univ :=
    eq_univ_of_forall fun x => mem_iUnion.mpr ⟨tag s x,(mem_cell hs _ x).mpr rfl⟩
  have hd : Pairwise (Function.onFun Disjoint (cell (ι:=ι) s)) := by
    intro a b hab
    exact disjoint_left.mpr fun {x} hx hy =>
      hab (((mem_cell hs a x).mp hx).symm.trans ((mem_cell hs b x).mp hy))
  have hm (z : ι → ℤ) : MeasurableSet (cell s z) :=
    MeasurableSet.pi (to_countable _) fun _ _ => measurableSet_Ico
  have ht := hasSum_integral_iUnion hm hd (hi.integrableOn)
  rw [hU,setIntegral_univ] at ht
  refine ht.congr_fun ?_
  intro z
  rw [setIntegral_congr_fun (hm z) (g:=fun _ => f (grid s z))
    (fun x hx => by rw [round,(mem_cell hs z x).mp hx]),
    setIntegral_const,cell_volume hs,smul_eq_mul,mul_comm,div_eq_mul_inv]

end Projection.Thermal
