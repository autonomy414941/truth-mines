/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicHelicalFrameDerivative
public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicAngularPartition

/-!
# Actual infinitesimal helical generator and bounded slot coefficients

The angular map is jointly smooth in the genuine rotation parameter
and angular coordinates. Its full block Jacobian is smooth, and the
ordinary parameter derivative at zero is a uniformly bounded coefficient
on any compact subset of an actual normal strip.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open Filter Set Finset Matrix
open scoped ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.CoordinateTensor
open TruthMines.Results.FiveDimDegenerateHawkingRigidity

namespace TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
namespace NormalChart4

variable {S : HorizonShell4} (c d : NormalChart4 S)

def angularBaseDomain : Set E3 := angularBaseCLM ⁻¹' c.coord.target

lemma angularBaseDomain_open : IsOpen c.angularBaseDomain :=
  c.coord.open_target.preimage angularBaseCLM.continuous

/-- Joint smoothness in the true stationary rotation parameter. -/
lemma helicalAngularMap_joint_smooth (Ω : ℝ) :
    ContDiffOn ℝ ∞ (fun p : ℝ × E3 => c.helicalAngularMap d Ω p.1 p.2)
      (univ ×ˢ c.angularBaseDomain) := by
  have hb : ContDiff ℝ ∞ (fun p : ℝ × E3 => angularBaseCLM p.2) :=
    angularBaseCLM.contDiff.comp contDiff_snd
  have hm : MapsTo (fun p : ℝ × E3 => angularBaseCLM p.2)
      (univ ×ˢ c.angularBaseDomain) c.coord.target := fun _ hp => hp.2
  have hc := c.smooth_inv.comp hb.contDiffOn hm
  have hs : ContDiff ℝ ∞ (fun p : ℝ × E3 => p.1 * Ω) :=
    contDiff_fst.mul contDiff_const
  have hR := S.smooth_rot.comp (hs.contDiffOn.prodMk hc)
    (show MapsTo (fun p : ℝ × E3 => (p.1 * Ω, c.coord.symm (angularBaseCLM p.2)))
      (univ ×ˢ c.angularBaseDomain) (univ ×ˢ S.U_shell) from
      fun _ hp => ⟨mem_univ _, c.inverse_mem_shell hp.2⟩)
  let L : E4 →L[ℝ] E3 :=
    ContinuousLinearMap.pi fun a => ContinuousLinearMap.proj (d.index.succAbove a)
  exact L.contDiff.comp_contDiffOn hR

lemma helicalAngularMap_fderiv_eq_joint (Ω s : ℝ) {y : E3}
    (hy : y ∈ c.angularBaseDomain) (u : E3) :
    fderiv ℝ (c.helicalAngularMap d Ω s) y u =
      fderiv ℝ (fun p : ℝ × E3 => c.helicalAngularMap d Ω p.1 p.2) (s, y) (0, u) := by
  let H := fun p : ℝ × E3 => c.helicalAngularMap d Ω p.1 p.2
  have hH : DifferentiableAt ℝ H (s, y) :=
    ((c.helicalAngularMap_joint_smooth d Ω).contDiffAt
      ((isOpen_univ.prod c.angularBaseDomain_open).mem_nhds ⟨mem_univ _, hy⟩)).differentiableAt
      (by simp)
  have hp := (hasFDerivAt_const (𝕜 := ℝ) s y).prodMk (hasFDerivAt_id y)
  have hd := (hH.hasFDerivAt.comp y hp).fderiv
  exact DFunLike.congr_fun hd u

/-- The block differential formula is smooth jointly in the action
parameter and the actual local strip coordinates. -/
lemma helicalBlockDerivative_joint_smooth (Ω : ℝ) {U : Set E}
    (hstrip : ∀ z ∈ U, c.helicalStripPoint z) (a b : I) :
    ContDiffOn ℝ ∞
      (fun p : ℝ × E => c.helicalBlockDerivative d Ω p.1 (angularProjectionCLM p.2)
        (e b) a) (univ ×ˢ U) := by
  refine Fin.cases ?_ (fun j => ?_) a
  · exact contDiffOn_const
  · refine Fin.cases ?_ (fun i => ?_) j
    · exact contDiffOn_const
    · let H := fun p : ℝ × E3 => c.helicalAngularMap d Ω p.1 p.2
      let P : ℝ × E → ℝ × E3 := fun p => (p.1, angularProjectionCLM p.2)
      have hP : ContDiff ℝ ∞ P :=
        contDiff_fst.prodMk (angularProjectionCLM.contDiff.comp contDiff_snd)
      have hmaps : MapsTo P (univ ×ˢ U) (univ ×ˢ c.angularBaseDomain) :=
        fun p hp => ⟨mem_univ _, (hstrip p.2 hp.2).1⟩
      have h := ((c.helicalAngularMap_joint_smooth d Ω).fderiv_of_isOpen
        (isOpen_univ.prod c.angularBaseDomain_open) (m := ∞) (by simp)).comp
        hP.contDiffOn hmaps
      have he := h.clm_apply (contDiffOn_const (c := (0, angularProjectionCLM (e b))))
      have hi := (contDiffOn_const : ContDiffOn ℝ ∞
        (fun _ : ℝ × E => (ContinuousLinearMap.proj i : E3 →L[ℝ] ℝ)) _).clm_apply he
      apply hi.congr
      intro p hp
      change (fderiv ℝ (c.helicalAngularMap d Ω p.1)
        (angularProjectionCLM p.2) (angularProjectionCLM (e b))) i = _
      rw [c.helicalAngularMap_fderiv_eq_joint d Ω p.1 (hstrip p.2 hp.2).1]
      rfl

/-- Even when described through the block formula, this remains the
actual Jacobian of the helical chart map on the local strip. -/
lemma helicalJacobian_eq_blockDerivative {Ω : ℝ} {g : MetricField}
    (hg : GaussianNullVacuumData4 S Ω g) (s : ℝ) {U : Set E} (hU : IsOpen U)
    (hstrip : ∀ z ∈ U, c.helicalStripPoint z) {z : E} (hz : z ∈ U) (a b : I) :
    c.helicalJacobian d Ω s z a b =
      c.helicalBlockDerivative d Ω s (angularProjectionCLM z) (e b) a := by
  have he : c.helicalChartMap d Ω s =ᶠ[𝓝 z] c.helicalBlockMap d Ω s := by
    filter_upwards [hU.mem_nhds hz] with z' hz'
    exact c.helicalChartMap_eq_block d hg s (hstrip z' hz')
  have hΦ := (c.helicalBlockMap_hasFDerivAt d Ω s (hstrip z hz).1).congr_of_eventuallyEq he
  have hh := ((ContinuousLinearMap.proj a : E →L[ℝ] ℝ).hasFDerivAt.comp z hΦ).fderiv
  exact DFunLike.congr_fun hh (e b)

lemma helicalJacobian_joint_smooth {Ω : ℝ} {g : MetricField}
    (hg : GaussianNullVacuumData4 S Ω g) {U : Set E} (hU : IsOpen U)
    (hstrip : ∀ z ∈ U, c.helicalStripPoint z) (a b : I) :
    ContDiffOn ℝ ∞ (fun p : ℝ × E => c.helicalJacobian d Ω p.1 p.2 a b)
      (univ ×ˢ U) :=
  (c.helicalBlockDerivative_joint_smooth d Ω hstrip a b).congr
    (fun p hp => c.helicalJacobian_eq_blockDerivative d hg p.1 hU hstrip hp.2 a b)

/-- The actual infinitesimal coefficient matrix, obtained from the
actual Jacobian rather than postulating a rotation matrix. -/
def helicalGenerator (Ω : ℝ) (z : E) : Matrix I I ℝ :=
  fun a b => deriv (fun s => c.helicalJacobian c Ω s z a b) 0

lemma helicalJacobian_parameter_hasDeriv {Ω : ℝ} {g : MetricField}
    (hg : GaussianNullVacuumData4 S Ω g) {U : Set E} (hU : IsOpen U)
    (hstrip : ∀ z ∈ U, c.helicalStripPoint z) {z : E} (hz : z ∈ U) (a b : I) :
    HasDerivAt (fun s => c.helicalJacobian c Ω s z a b) (c.helicalGenerator Ω z a b) 0 := by
  have hJ : ContDiffAt ℝ ∞ (fun p : ℝ × E => c.helicalJacobian c Ω p.1 p.2 a b) (0, z) :=
    ((c.helicalJacobian_joint_smooth c hg hU hstrip a b).contDiffAt
      ((isOpen_univ.prod hU).mem_nhds ⟨mem_univ _, hz⟩))
  have hparam : ContDiff ℝ ∞ (fun s : ℝ => (s, z)) :=
    contDiff_id.prodMk contDiff_const
  exact ((hJ.comp 0 hparam.contDiffAt).differentiableAt (by simp)).hasDerivAt

lemma helicalGenerator_eq_joint {Ω : ℝ} {g : MetricField}
    (hg : GaussianNullVacuumData4 S Ω g) {U : Set E} (hU : IsOpen U)
    (hstrip : ∀ z ∈ U, c.helicalStripPoint z) {z : E} (hz : z ∈ U) (a b : I) :
    c.helicalGenerator Ω z a b =
      fderiv ℝ (fun p : ℝ × E => c.helicalJacobian c Ω p.1 p.2 a b) (0, z) (1, 0) := by
  have hJ : DifferentiableAt ℝ (fun p : ℝ × E => c.helicalJacobian c Ω p.1 p.2 a b)
      (0, z) :=
    ((c.helicalJacobian_joint_smooth c hg hU hstrip a b).contDiffAt
      ((isOpen_univ.prod hU).mem_nhds ⟨mem_univ _, hz⟩)).differentiableAt (by simp)
  have hp : HasDerivAt (fun s : ℝ => (s, z)) (1, 0) 0 :=
    (hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const 0 z)
  have h := hJ.hasFDerivAt.comp_hasDerivAt 0 hp
  change HasDerivAt (fun s : ℝ => c.helicalJacobian c Ω s z a b)
    (fderiv ℝ (fun p : ℝ × E => c.helicalJacobian c Ω p.1 p.2 a b) (0, z) (1, 0)) 0 at h
  exact h.deriv

lemma helicalGenerator_smooth {Ω : ℝ} {g : MetricField}
    (hg : GaussianNullVacuumData4 S Ω g) {U : Set E} (hU : IsOpen U)
    (hstrip : ∀ z ∈ U, c.helicalStripPoint z) (a b : I) :
    ContDiffOn ℝ ∞ (fun z => c.helicalGenerator Ω z a b) U := by
  have hJ := (c.helicalJacobian_joint_smooth c hg hU hstrip a b).fderiv_of_isOpen
    (isOpen_univ.prod hU) (m := ∞) (by simp)
  have hp : ContDiff ℝ ∞ (fun z : E => ((0 : ℝ), z)) :=
    contDiff_const.prodMk contDiff_id
  have hm : MapsTo (fun z : E => ((0 : ℝ), z)) U (univ ×ˢ U) :=
    fun _ hz => ⟨mem_univ _, hz⟩
  have h := (hJ.comp hp.contDiffOn hm).clm_apply
    (contDiffOn_const (c := ((1 : ℝ), (0 : E))))
  exact h.congr (fun _ hz => c.helicalGenerator_eq_joint hg hU hstrip hz a b)

/-- All the coefficients of the actual mixed-slot generator are
uniformly bounded on a compact subset of any genuine open strip. -/
theorem helicalGenerator_bound {Ω : ℝ} {g : MetricField}
    (hg : GaussianNullVacuumData4 S Ω g) {U : Set E} (hU : IsOpen U)
    (hstrip : ∀ z ∈ U, c.helicalStripPoint z)
    {L : Set E} (hL : IsCompact L) (hLU : L ⊆ U) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ L, ∀ a b : I, |c.helicalGenerator Ω z a b| ≤ C := by
  classical
  have hb (ab : I × I) : ∃ C : ℝ, ∀ z ∈ L, |c.helicalGenerator Ω z ab.1 ab.2| ≤ C := by
    simpa only [Real.norm_eq_abs] using hL.exists_bound_of_continuousOn
      ((c.helicalGenerator_smooth hg hU hstrip ab.1 ab.2).continuousOn.mono hLU)
  choose C hC using hb
  refine ⟨∑ ab : I × I, max 0 (C ab), sum_nonneg (fun _ _ => le_max_left ..), ?_⟩
  intro z hz a b
  exact (hC (a, b) z hz).trans ((le_max_right _ _).trans
    (single_le_sum (fun ab _ => le_max_left 0 (C ab)) (mem_univ (a, b))))

end NormalChart4
end TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
