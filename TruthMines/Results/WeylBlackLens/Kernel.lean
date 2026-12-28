module

public import TruthMines.Results.WeylBlackLens.LocalTrace
public import TruthMines.Results.WeylBlackLens.TransportData
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.LHopital
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# The open-rod current kills the limiting Gram matrix
-/

@[expose] public section

namespace TruthMines.Results.WeylBlackLens

noncomputable section

open Set Filter Topology
open scoped Matrix Matrix.Norms.Frobenius
open Matrix
open TruthMines.Results.VacuumLens

set_option backward.isDefEq.respectTransparency false

namespace Weyl

variable {w : Weyl} {S : Finset ℝ} {p : Plane}

variable {x : ℝ}

def approach (x a t : ℝ) : Plane := (t,x+a*t)

theorem approach_rate (x a t : ℝ) :
    HasDerivAt (approach x a) (1,a) t := by
  simpa only [mul_one] using! (hasDerivAt_id' t).prodMk
    (((hasDerivAt_id' t).const_mul a).const_add x)

theorem approach_limit (x a : ℝ) :
    Tendsto (approach x a) (𝓝[>] 0) (𝓝 (0,x)) := by
  simpa [approach] using!
    ((approach_rate x a 0).continuousAt.tendsto.mono_left
      (show 𝓝[>] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds))

theorem Chart.weighted_gram (h : w.Chart S) (x a : ℝ) {t : ℝ} (ht : 0 < t) :
    let q := approach x a t
    HasDerivAt (fun s => s • w.g (approach x a s))
      (w.g q + (w.U q + a • w.V q) * w.g q) t := by
  have hd := (h.gram (approach x a t) ht).comp_hasDerivAt t (approach_rate x a t)
  have he := (hasDerivAt_id' t).smul hd
  have hj (u v : Mat) : jet u v (1,a) = (1:ℝ) • u + a • v := rfl
  rw [hj,one_smul,show (approach x a t).1 = t by rfl,smul_add,smul_comm t a,
    smul_inv_smul₀ ht.ne',smul_inv_smul₀ ht.ne'] at he
  simpa only [add_mul,smul_mul_assoc,add_comm,one_smul,Function.comp_apply,Pi.smul_apply] using! he

/-- Apply the 0/0 rule to t g(t,x+at) divided by t. Continuity suffices
even though the partial derivatives of g could a priori be singular. -/
theorem Chart.ray_zero (h : w.Chart S) (hx : x ∉ S)
    (hc : ContinuousAt w.g (0,x)) (a : ℝ) :
    (w.U (0,x) + a • w.V (0,x)) * w.g (0,x) = 0 := by
  have hp : smoothPoint S (0,x) := ⟨le_rfl,fun _ => hx⟩
  let f t := w.g (approach x a t)
  let d t := (w.U (approach x a t) + a • w.V (approach x a t)) * f t
  have hg : Tendsto f (𝓝[>] 0) (𝓝 (w.g (0,x))) := hc.tendsto.comp (approach_limit x a)
  have hu := (h.Ujet _ hp).continuousAt.tendsto.comp (approach_limit x a)
  have hv := (h.Vjet _ hp).continuousAt.tendsto.comp (approach_limit x a)
  have hd := hg.add ((hu.add (hv.const_smul a)).mul hg)
  have ht : Tendsto (fun t => t) (𝓝[>] (0:ℝ)) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  ext i j
  have he : ∀ᶠ t in 𝓝[>] (0:ℝ), HasDerivAt (fun u => u*f u i j) ((f t + d t) i j) t := by
    filter_upwards [self_mem_nhdsWithin] with t ht'
    exact (entry i j).hasFDerivAt.comp_hasDerivAt t (h.weighted_gram x a ht')
  have hz := ht.mul (elem_limit hg i j)
  rw [zero_mul] at hz
  have hh := HasDerivAt.lhopital_zero_nhdsGT he
    (Eventually.of_forall hasDerivAt_id') (Eventually.of_forall fun _ => one_ne_zero)
    hz ht (by simpa only [div_one] using! elem_limit hd i j)
  have hh' := tendsto_nhds_unique (elem_limit hg i j) (hh.congr' (by
    filter_upwards [self_mem_nhdsWithin] with t ht'
    exact mul_div_cancel_left₀ _ (mem_Ioi.mp ht').ne'))
  simpa only [Matrix.add_apply,Matrix.zero_apply,left_eq_add] using! hh'

theorem Chart.kill (h : w.Chart S) (hx : x ∉ S) (hc : ContinuousAt w.g (0,x)) :
    w.U (0,x) * w.g (0,x) = 0 ∧ w.V (0,x) * w.g (0,x) = 0 := by
  have hu := h.ray_zero hx hc 0
  simp only [zero_smul,add_zero] at hu
  exact ⟨hu,by simpa only [one_smul,add_mul,hu,zero_add] using! h.ray_zero hx hc 1⟩

end Weyl

/-! ## The surviving determinant from the Weyl area and transverse expansion -/

section

/-- Minus the determinant on the two surviving directions of the rod.
Adding the unit dual dyad fills the vanishing last row and column in
a unimodular adapted basis. -/
def Rod.gap (j : Rod) (w : Weyl) (x : ℝ) :=
  -(w.g (0,x) + vecMulVec j.c j.c).det

def loss (w : Weyl) (c : Line) (d : End) (i a : ℝ) : Prop :=
  Tendsto (fun z => (c.beside d i).gap w z / (d.sign*(z-i))) (d.germ i) (𝓝 a)

namespace Rod
variable {j : Rod} {w : Weyl} {k : ℝ} {S : Finset ℝ}

theorem det_dilate (h : j.n ⬝ᵥ j.c = 1) (d : ℝ) :
    (dilate j.proj d).det = d := by
  have he : dilate j.proj d = -(-1 + vecMulVec ((1-d) • j.c) j.n) := by
    rw [dilate,proj,smul_vecMulVec,neg_add,neg_neg,← neg_smul,neg_sub]
  rw [he,det_neg,det_dyad,dotProduct_smul,h,smul_eq_mul]
  norm_num

theorem det_transverse (hw : w.Vacuum S) (h : j.Regular w k) :
    (w.g (0,k) + (j.scale k / 4) • vecMulVec j.c j.c).det = -1/4 := by
  have hd := (continuous_id.matrix_det.tendsto _).comp h.transverse
  apply tendsto_nhds_unique hd
  apply tendsto_const_nhds.congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hp : 0 < r := hr
  simp only [Function.comp_apply,id_eq,det_mul,det_transpose,hw.area (r,k) hp,
    det_dilate (j := j) h.dual.1]
  field_simp

theorem det_update (g : Mat) (c : Vec) (a : ℝ) :
    (g + a • vecMulVec c c).det = (1-a)*g.det + a*(g + vecMulVec c c).det := by
  simp only [det_fin_three,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,vecMulVec_apply]
  ring

theorem det_axis (h : j.Regular w k) : (w.g (0,k)).det = 0 := by
  apply exists_mulVec_eq_zero_iff.mp
  refine ⟨j.n,fun he => ?_,h.ker⟩
  have hh := h.dual.1
  simp [he] at hh

/-- In particular the transverse scale cannot vanish at any open rod.
No hypothesis on a spectral pole or its residue is needed. -/
theorem scale_gap (hw : w.Vacuum S) (h : j.Regular w k) :
    j.scale k * j.gap w k = 1 := by
  have hd := det_transverse hw h
  rw [det_update,det_axis h,mul_zero,zero_add] at hd
  unfold gap
  linarith

theorem scale_eq (hw : w.Vacuum S) (h : j.Regular w k) :
    j.scale k = (j.gap w k)⁻¹ := eq_inv_of_mul_eq_one_left (scale_gap hw h)

end Rod

end

/-! ## Rank two on an open interval determines the boundary currents -/

namespace Rod

variable {j : Rod} {w : Weyl} {S : Finset ℝ} {k : ℝ}

/-- Only the kernel and surviving rank are used here. -/
structure Open (j : Rod) (w : Weyl) (S : Finset ℝ) (k : ℝ) : Prop where
  vac : w.Vacuum S
  pt : k ∉ S
  dual : j.n ⬝ᵥ j.c = 1
  continuous : ContinuousAt w.g (0,k)
  ker : w.g (0,k) *ᵥ j.n = 0
  rank : IsUnit (w.g (0,k) + vecMulVec j.c j.c).det

namespace Open
open Weyl

theorem point (h : j.Open w S k) : smoothPoint S (0,k) := ⟨le_rfl,fun _ => h.pt⟩

theorem traces (h : j.Open w S k) :
    (w.U (0,k)).trace = 2 ∧ (w.V (0,k)).trace = 0 := by
  have aux (a : Fin 2) : (w.flux a (0,k)).trace = 2*(dir a).1 := by
    have hc : ContinuousAt (w.flux a) (0,k) := by
      fin_cases a
      · exact (h.vac.Ujet _ h.point).continuousAt
      · exact (h.vac.Vjet _ h.point).continuousAt
    have ht := (continuous_id.matrix_trace.tendsto _).comp
      (hc.tendsto.comp (approach_limit k 0))
    apply tendsto_nhds_unique ht
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht'
    have hh : 0 < (approach k 0 t).1 := ht'
    have he := h.vac.trace_log hh a
    rw [logRate,trace_smul,smul_eq_mul] at he
    field_simp at he
    exact he.symm
  exact ⟨by simpa [dir] using! aux 0,by simpa [dir] using! aux 1⟩

theorem vanishing (h : j.Open w S k) : j.proj * w.g (0,k) = 0 := by
  rw [proj,vecMulVec_mul,← mulVec_transpose,h.vac.symmetry (0,k) le_rfl,h.ker,vecMulVec_zero]

theorem projected_right (h : j.Open w S k) {M : Mat} (hm : M * w.g (0,k) = 0) :
    M * j.proj = M := by
  apply ((Matrix.isUnit_iff_isUnit_det _).mpr h.rank).mul_right_cancel
  rw [mul_assoc,mul_add,h.vanishing,zero_add,mul_add,hm,zero_add]
  rw [proj,vecMulVec_mul_vecMulVec,h.dual,one_smul]

theorem projected_left {M : Mat} (hm : M * j.proj = M) :
    j.proj * M = M.trace • j.proj := by
  have hv : M = vecMulVec (M *ᵥ j.c) j.n := hm.symm.trans (mul_vecMulVec _ _ _)
  conv_lhs => rhs; rw [hv]
  conv_rhs => lhs; rw [hv]
  rw [proj,vecMulVec_mul_vecMulVec,trace_vecMulVec,dotProduct_comm,vecMulVec_smul]

theorem radial (h : j.Open w S k) :
    w.U (0,k) * j.proj = w.U (0,k) ∧ j.proj * w.U (0,k) = (2:ℝ) • j.proj := by
  have hu := h.projected_right (h.vac.kill h.pt h.continuous).1
  exact ⟨hu,by rw [projected_left hu,h.traces.1]⟩

theorem current (h : j.Open w S k) :
    (0 : Mat) = w.V (0,k) + (w.U (0,k)*w.V (0,k) - w.V (0,k)*w.U (0,k)) := by
  have hl := approach_limit k 0
  have hu := (h.vac.Ujet _ h.point).continuousAt.tendsto.comp hl
  have hv := (h.vac.Vjet _ h.point).continuousAt.tendsto.comp hl
  obtain ⟨_,hx,hy,_⟩ := h.vac.regular _ h.point
  have ha := (hy.tendsto.comp hl).sub (hx.tendsto.comp hl)
  have hg := (tendsto_id.mono_left
    (show 𝓝[>] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)).smul ha
  rw [zero_smul] at hg
  apply tendsto_nhds_unique hg
  apply (hv.add ((hu.mul hv).sub (hv.mul hu))).congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (h.vac.current (approach k 0 t) ht).symm

theorem tangent (h : j.Open w S k) : w.V (0,k) = 0 := by
  have hv := h.projected_right (h.vac.kill h.pt h.continuous).2
  have ha := projected_left hv
  rw [h.traces.2,zero_smul] at ha
  have he := h.current
  have h₁ : w.U (0,k) * w.V (0,k) = 0 := by
    rw [← h.radial.1,mul_assoc,ha,mul_zero]
  have h₂ : w.V (0,k) * w.U (0,k) = (2:ℝ) • w.V (0,k) := by
    calc
      _ = w.V (0,k) * (j.proj * w.U (0,k)) := by rw [← mul_assoc,hv]
      _ = _ := by rw [h.radial.2,mul_smul_comm,hv]
  rw [h₁,h₂] at he
  calc
    _ = 0 - (w.V (0,k) + (0 - (2:ℝ) • w.V (0,k))) := by module
    _ = 0 := by rw [← he,sub_self]

end Open

end Rod

end

end TruthMines.Results.WeylBlackLens
