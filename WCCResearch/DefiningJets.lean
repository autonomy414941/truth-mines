module
public import WCCResearch.TailSpaces
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Topology.Connected.LocallyPathConnected

/-!
# Smooth scalar functions in the compact-open topology on all jets

This space imposes no support bounds and no condition at infinity. A cut will
carry a separate radius that bounds the entire domain, including components
that could otherwise appear arbitrarily far out.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 950000
set_option backward.isDefEq.respectTransparency false

open Set Bundle Filter Topology
open scoped Topology Manifold ContDiff BoundedContinuousFunction
open TruthMines.Core.Geometry.Lorentzian
namespace TruthMines.Results.WeakCosmicCensorship

namespace Weighted

namespace Domains

open TopologicalSpace Metric

abbrev ScalarJets := ∀ n : ℕ, C(Space, FieldDerivative ℝ n)

theorem scalar_second (n : ℕ) : SecondCountableTopology C(Space, FieldDerivative ℝ n) := by
  let _ := finite_jets ℝ n
  let _ := FiniteDimensional.proper ℝ (FieldDerivative ℝ n)
  infer_instance

theorem scalar_polish : PolishSpace ScalarJets := by
  let _ := scalar_second
  let _ : ∀ n, IsCompletelyMetrizableSpace C(Space, FieldDerivative ℝ n) := by
    intro n
    let _ := finite_jets ℝ n
    let _ := FiniteDimensional.proper ℝ (FieldDerivative ℝ n)
    let _ : (uniformity (FieldDerivative ℝ n)).IsCountablyGenerated := by infer_instance
    let _ : (uniformity C(Space, FieldDerivative ℝ n)).IsCountablyGenerated := by infer_instance
    exact IsCompletelyMetrizableSpace.of_completeSpace_metrizable
      (X := C(Space, FieldDerivative ℝ n))
  let _ : SecondCountableTopology ScalarJets := by unfold ScalarJets; infer_instance
  let _ : IsCompletelyMetrizableSpace ScalarJets := by unfold ScalarJets; infer_instance
  exact PolishSpace.mk

def scalarJets (f : Space → ℝ) (h : ContDiff ℝ ∞ f) : ScalarJets :=
  fun n => ⟨iteratedFDeriv ℝ n f, h.continuous_iteratedFDeriv (m := n) (by simp)⟩

def scalarValue (j : ScalarJets) : Space → ℝ :=
  (continuousMultilinearCurryFin0 ℝ Space ℝ) ∘ (j 0)

theorem scalarValue_eq (f : Space → ℝ) (h : ContDiff ℝ ∞ f) :
    scalarValue (scalarJets f h) = f := by
  change (continuousMultilinearCurryFin0 ℝ Space ℝ) ∘ iteratedFDeriv ℝ 0 f = f
  rw [iteratedFDeriv_zero_eq_comp]
  funext x
  exact LinearIsometryEquiv.apply_symm_apply _ _

def actualJets : Set ScalarJets :=
  {j | ∃ f : Space → ℝ, ∃ h : ContDiff ℝ ∞ f, j = scalarJets f h}

theorem coherent {j : ScalarJets} (hj : j ∈ closure actualJets) :
    ContDiff ℝ ∞ (scalarValue j) ∧
    ∀ n, iteratedFDeriv ℝ n (scalarValue j) = ⇑(j n) := by
  let _ := scalar_polish
  obtain ⟨s,hs,ht⟩ := mem_closure_iff_seq_limit.mp hj
  choose u hu heu using (show ∀ i, ∃ f : Space → ℝ, ∃ h : ContDiff ℝ ∞ f,
    s i = scalarJets f h from hs)
  have hlim (n : ℕ) :
      TendstoLocallyUniformly (fun i => iteratedFDeriv ℝ n (u i)) (j n) atTop := by
    have h := ContinuousMap.tendsto_iff_tendstoLocallyUniformly.mp
      (tendsto_pi_nhds.mp ht n)
    simp_rw [heu] at h
    exact h
  let D (n : ℕ) := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n+1) => Space) ℝ
  have deriv (n : ℕ) (x : Space) : HasFDerivAt (j n) (D n (j (n+1) x)) x := by
    have hc := (D n).isometry.uniformContinuous.comp_tendstoLocallyUniformly (hlim (n+1))
    apply hasFDerivAt_of_tendstoLocallyUniformlyOn isOpen_univ
      hc.tendstoLocallyUniformlyOn _
      (fun _ hz => (hlim n).tendstoLocallyUniformlyOn.tendsto_at hz) (mem_univ x)
    intro i z _
    rw [Function.comp_apply, iteratedFDeriv_succ_eq_comp_left, Function.comp_apply,
      show continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n+1) => Space) ℝ = D n
      from rfl, LinearIsometryEquiv.apply_symm_apply]
    exact ((hu i).differentiable_iteratedFDeriv (m := n)
      (mod_cast ENat.natCast_lt_top n) z).hasFDerivAt
  have eq (n : ℕ) : iteratedFDeriv ℝ n (scalarValue j) = ⇑(j n) := by
    induction n with
    | zero =>
      rw [iteratedFDeriv_zero_eq_comp]
      funext x
      exact LinearIsometryEquiv.symm_apply_apply _ _
    | succ n ih =>
      rw [iteratedFDeriv_succ_eq_comp_left,ih]
      funext x
      rw [Function.comp_apply, (deriv n x).fderiv]
      exact (D n).symm_apply_apply _
  refine ⟨?_,eq⟩
  rw [contDiff_iff_continuous_differentiable]
  exact ⟨fun n _ => eq n ▸ (j n).continuous,
    fun n _ => by rw [eq n]; exact fun x => (deriv n x).differentiableAt⟩

theorem actual_closed : IsClosed actualJets := by
  apply isClosed_of_closure_subset
  intro j hj
  obtain ⟨hf,he⟩ := coherent hj
  exact ⟨scalarValue j,hf,funext fun n => ContinuousMap.ext (congrFun (he n).symm)⟩

abbrev Scalar := ↥actualJets

theorem smooth_polish : PolishSpace Scalar := by
  let _ := scalar_polish
  let _ := actual_closed.isCompletelyMetrizableSpace
  exact PolishSpace.mk

def value (f : Scalar) := scalarValue f.val

theorem smooth (f : Scalar) : ContDiff ℝ ∞ (value f) :=
  (coherent (subset_closure f.property)).1

theorem reads (f : Scalar) (n : ℕ) :
    iteratedFDeriv ℝ n (value f) = ⇑(f.val n) :=
  (coherent (subset_closure f.property)).2 n

theorem first_zero (f : Scalar) (x : Space) :
    f.val 1 x = 0 ↔ fderiv ℝ (value f) x = 0 := by
  rw [← congrFun (reads f 1) x]
  constructor
  · intro h
    ext v
    have he := congrArg (fun T : FieldDerivative ℝ 1 => T (fun _ => v)) h
    exact (iteratedFDeriv_one_apply _).symm.trans he
  · intro h
    ext v
    rw [iteratedFDeriv_one_apply, h]
    rfl

theorem eval_joint : Continuous (fun z : Scalar × Space => value z.1 z.2) := by
  exact (continuousMultilinearCurryFin0 ℝ Space ℝ).continuous.comp
    (((continuous_apply 0).comp (continuous_subtype_val.comp continuous_fst)).eval
      continuous_snd)

theorem jet_joint (n : ℕ) : Continuous (fun z : Scalar × Space => z.1.val n z.2) :=
  ((continuous_apply n).comp (continuous_subtype_val.comp continuous_fst)).eval continuous_snd

end Domains

end Weighted
end TruthMines.Results.WeakCosmicCensorship
