module

public import TruthMines.Results.WeylBlackLens.BoundaryJets
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# The transverse Gram coefficient and the continuous primitive on each rod
-/

@[expose] public section

namespace TruthMines.Results.WeylBlackLens

noncomputable section

open Set Filter Topology
open scoped Matrix Matrix.Norms.Frobenius
open Matrix
open TruthMines.Results.VacuumLens

set_option backward.isDefEq.respectTransparency false

namespace Rod

variable {j : Rod} {w : Weyl} {S : Finset ℝ} {k : ℝ}

namespace Open

def baseTerm (j : Rod) (w : Weyl) (k r : ℝ) :=
  let G := w.g (r,k)
  let T := r⁻¹ • (j.proj*G) - j.proj*G
  G + T + Tᵀ

def normalTerm (j : Rod) (w : Weyl) (k r : ℝ) :=
  (r⁻¹-1)^2 * (j.n ⬝ᵥ w.g (r,k) *ᵥ j.n)

theorem split (h : j.Open w S k) {r : ℝ} (hr : 0 < r) :
    dilate j.proj r⁻¹ * w.g (r,k) * (dilate j.proj r⁻¹)ᵀ =
      baseTerm j w k r + normalTerm j w k r • vecMulVec j.c j.c := by
  have he : j.proj * w.g (r,k) * j.projᵀ =
      (j.n ⬝ᵥ w.g (r,k) *ᵥ j.n) • vecMulVec j.c j.c := by
    rw [proj,vecMulVec_mul,transpose_vecMulVec,vecMulVec_mul_vecMulVec,
      dotProduct_mulVec,vecMulVec_smul]
  simp only [baseTerm,normalTerm,dilate,transpose_add,transpose_sub,transpose_mul,transpose_one,
    transpose_smul,h.vac.symmetry (r,k) hr.le,add_mul,mul_add,one_mul,mul_one,mul_smul_comm,
    smul_mul_assoc,he]
  module

theorem Nearby.base (h : Nearby j w S k) :
    Tendsto (baseTerm j w k) (𝓝[>] 0) (𝓝 (w.g (0,k))) := by
  have hg : Tendsto (fun r => w.g (r,k)) (𝓝[>] (0:ℝ)) (𝓝 (w.g (0,k))) := by
    simpa [Weyl.approach,Function.comp_def] using!
      h.atPoint.continuous.tendsto.comp (Weyl.approach_limit k 0)
  have hu := h.mixed.sub (hg.const_mul j.proj)
  rw [h.atPoint.vanishing,sub_zero] at hu
  simpa only [add_zero,transpose_zero] using! (hg.add hu).add (tr_limit hu)

theorem axis_det (h : j.Open w S k) : (w.g (0,k)).det = 0 := by
  apply exists_mulVec_eq_zero_iff.mp
  refine ⟨j.n,fun he => ?_,h.ker⟩
  simpa [he] using h.dual

theorem determinant (h : j.Open w S k) {r : ℝ} (hr : 0 < r) :
    let B := baseTerm j w k r
    normalTerm j w k r * ((B + vecMulVec j.c j.c).det - B.det) = -1/4 - B.det := by
  have hd : (dilate j.proj r⁻¹ * w.g (r,k) * (dilate j.proj r⁻¹)ᵀ).det = -1/4 := by
    rw [det_mul,det_mul,det_transpose,det_dilate (j := j) h.dual,h.vac.area _ hr]
    dsimp only
    field_simp
  rw [h.split hr,det_update] at hd
  dsimp only
  linarith

theorem Nearby.normal_limit (h : Nearby j w S k) :
    Tendsto (normalTerm j w k) (𝓝[>] 0) (𝓝 ((j.gap w k)⁻¹/4)) := by
  have hd := (continuous_id.matrix_det.tendsto _).comp h.base
  have hl := ((continuous_id.matrix_det.tendsto _).comp
    (h.base.add_const (vecMulVec j.c j.c))).sub hd
  simp only [Function.comp_def,id_eq,h.atPoint.axis_det,sub_zero] at hd hl
  have hg := h.atPoint.rank.ne_zero
  have hu := (hd.const_sub (-1/4)).div hl hg
  rw [sub_zero,show -1/4 / (w.g (0,k) + vecMulVec j.c j.c).det =
    (j.gap w k)⁻¹ / 4 by rw [gap]; field_simp] at hu
  apply hu.congr'
  filter_upwards [self_mem_nhdsWithin,hl.eventually_ne hg] with r hr he
  exact (div_eq_iff he).mpr (h.atPoint.determinant hr).symm

theorem Nearby.transverse (h : Nearby j w S k) :
    Tendsto (fun r => dilate j.proj r⁻¹ * w.g (r,k) * (dilate j.proj r⁻¹)ᵀ)
      (𝓝[>] 0) (𝓝 (w.g (0,k) + ((j.gap w k)⁻¹/4) • vecMulVec j.c j.c)) := by
  apply (h.base.add (h.normal_limit.smul_const (vecMulVec j.c j.c))).congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact (h.atPoint.split hr).symm

end Open

end Rod

/-! ## Integrating the physical current on the boundary -/

namespace Weyl

variable {w : Weyl} {S : Finset ℝ} {p : Plane}

open MeasureTheory

def traceU (w : Weyl) (x : ℝ) := w.U (0,x)

def primitive (w : Weyl) (x : ℝ) := ∫ t in (0:ℝ)..x, w.traceU t

theorem Chart.traceU_cont (h : w.Chart S) {x : ℝ} (hx : x ∉ S) :
    ContinuousAt w.traceU x :=
  (h.Ujet (0,x) ⟨le_rfl,fun _ => hx⟩).continuousAt.comp
    (show ContinuousAt (fun z => ((0:ℝ),z)) x from continuousAt_const.prodMk_nhds continuousAt_id)

theorem Chart.traceU_measurable (h : w.Chart S) : AEStronglyMeasurable w.traceU volume := by
  have hc : ContinuousOn w.traceU (S : Set ℝ)ᶜ := fun _ hx => (h.traceU_cont hx).continuousWithinAt
  have hm : ∀ᵐ x ∂(volume : Measure ℝ), x ∈ (S : Set ℝ)ᶜ := by
    rw [ae_iff]
    simpa using! S.measure_zero (volume : Measure ℝ)
  have he := hc.aestronglyMeasurable (μ := volume) S.measurableSet.compl
  rwa [Measure.restrict_eq_self_of_ae_mem hm] at he

theorem Chart.traceU_integrable (h : w.Chart S) (hb : w.AxisBound) (a b : ℝ) :
    IntervalIntegrable w.traceU volume a b := by
  obtain ⟨r,hr⟩ := (isCompact_uIcc (a := a) (b := b)).isBounded.subset_closedBall 0
  obtain ⟨M,hM⟩ := hb r
  rw [intervalIntegrable_iff]
  apply IntegrableOn.of_bound measure_Ioc_lt_top h.traceU_measurable.restrict M
  filter_upwards [ae_restrict_mem (measurableSet_uIoc (a := a) (b := b))] with x hx
  exact hM x (by simpa [Metric.mem_closedBall,Real.norm_eq_abs] using hr (uIoc_subset_uIcc hx))

theorem Chart.primitive_cont (h : w.Chart S) (hb : w.AxisBound) : Continuous w.primitive :=
  intervalIntegral.continuous_primitive (h.traceU_integrable hb) 0

theorem Chart.primitive_rate (h : w.Chart S) (hb : w.AxisBound) {x : ℝ} (hx : x ∉ S) :
    HasDerivAt w.primitive (w.U (0,x)) x :=
  intervalIntegral.integral_hasDerivAt_right (h.traceU_integrable hb 0 x)
    h.traceU_measurable.stronglyMeasurableAtFilter (h.traceU_cont hx)

end Weyl

/-! ## Canonical rod potentials from a global real primitive -/

namespace Rod

variable {w : Weyl} {n : Vec} {T : Mat} {S : Finset ℝ} {x : ℝ}

theorem dual_pair (hn : n ≠ 0) : n ⬝ᵥ dualVector n = 1 := by
  have hp : 0 < n ⬝ᵥ n := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
    exact Finset.sum_pos' (fun _ _ => mul_self_nonneg _) ⟨i,Finset.mem_univ i,mul_self_pos.mpr hi⟩
  rw [dualVector,dotProduct_smul,smul_eq_mul,inv_mul_cancel₀ hp.ne']

theorem dual_unit (d : End) : dualVector d.unit = d.unit := by
  simp [dualVector,End.unit_product]

def project (n : Vec) : Mat →L[ℝ] Vec := LinearMap.toContinuousLinearMap
  { toFun := fun M => (1 - vecMulVec (dualVector n) n) *ᵥ (M *ᵥ dualVector n)
    map_add' := fun A B => by rw [add_mulVec,mulVec_add]
    map_smul' := fun r M => by rw [smul_mulVec,mulVec_smul]; rfl }

theorem project_eq (n : Vec) (M : Mat) :
    project n M = M *ᵥ dualVector n - (n ⬝ᵥ M *ᵥ dualVector n) • dualVector n := by
  change (1 - vecMulVec _ n) *ᵥ (M *ᵥ _) = _
  rw [sub_mulVec,one_mulVec,vecMulVec_mulVec,op_smul_eq_smul]

theorem orthogonal (hn : n ≠ 0) (M : Mat) : n ⬝ᵥ project n M = 0 := by
  rw [project_eq,dotProduct_sub,dotProduct_smul,dual_pair hn,smul_eq_mul,mul_one,sub_self]

/-- The constant matrix T selects integration constants. The whole
primitive is shared by every rod in a fixed Killing basis. -/
def build (w : Weyl) (T : Mat) (n : Vec) : Rod where
  n := n
  c := dualVector n
  b x := dualVector n - project n T - (1/2:ℝ) • project n (w.primitive x)
  db x := -((1/2:ℝ) • project n (w.U (0,x)))
  scale x := (-(w.g (0,x) + vecMulVec (dualVector n) (dualVector n)).det)⁻¹

theorem build_frame (hn : n ≠ 0) : (build w T n).frame x := by
  simp only [frame,build,dual_pair hn,dotProduct_sub,dotProduct_smul,orthogonal hn,
    smul_zero,sub_zero,and_self]

theorem build_cont (h : w.Chart S) (hb : w.AxisBound) (T : Mat) (n : Vec) : Continuous (build w T n).b :=
  continuous_const.sub (((project n).continuous.comp (h.primitive_cont hb)).const_smul (1/2:ℝ))

theorem build_rate (h : w.Chart S) (hb : w.AxisBound) (hx : x ∉ S) :
    HasDerivAt (build w T n).b ((build w T n).db x) x :=
  (((project n).hasFDerivAt.comp_hasDerivAt x (h.primitive_rate hb hx)).const_smul
    (1/2:ℝ)).const_sub _

theorem build_twist (h : (build w T n).Open w S x) :
    w.U (0,x) = (2:ℝ) • vecMulVec ((build w T n).c - (build w T n).db x) n := by
  have hh := h.radial.1
  change w.U (0,x) * vecMulVec (dualVector n) n = w.U (0,x) at hh
  have ht := congrArg Matrix.trace hh
  rw [mul_vecMulVec,trace_vecMulVec,dotProduct_comm,h.traces.1] at ht
  rw [mul_vecMulVec] at hh
  simp only [build,project_eq,ht,sub_neg_eq_add,add_vecMulVec,sub_vecMulVec,
    smul_vecMulVec,hh]
  module

theorem build_regular (hb : w.AxisBound) (h : Open.Nearby (build w T n) w S x) :
    (build w T n).Regular w x := by
  have ho := h.atPoint
  have hn : n ≠ 0 := by
    intro he
    have hh := ho.dual
    simp [he,build] at hh
  exact ⟨build_frame hn,ho.ker,build_rate ho.vac.toChart hb ho.pt,build_twist ho,
    h.transverse,h.currents⟩

end Rod

end

end TruthMines.Results.WeylBlackLens
