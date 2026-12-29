module
public import WCCResearch.WeightedJets

/-!
# No loss of derivatives at a weighted limit

The derivative relation survives the limit on all of space. The limit
of the first forms is allowed to lose strict positivity in this file.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

open Set Bundle Filter Topology
open scoped Topology Manifold ContDiff BoundedContinuousFunction
open TruthMines.Core.Geometry.Lorentzian
namespace TruthMines.Results.WeakCosmicCensorship


namespace Weighted

section Coherence

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

def unscale (k : ℕ) (u : Space →ᵇ F) (x : Space) : F :=
  (weight x ^ k)⁻¹ • u x

theorem unscale_tendsto {u : ℕ → Space →ᵇ F} {v : Space →ᵇ F}
    (h : Tendsto u atTop (𝓝 v)) (k : ℕ) :
    TendstoUniformly (fun i => unscale k (u i)) (unscale k v) atTop := by
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  filter_upwards [Metric.tendstoUniformly_iff.mp
    (BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp h) ε hε] with i hi
  intro x
  unfold unscale
  refine lt_of_le_of_lt ?_ (hi x)
  rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr (pow_pos (weight_pos x) _))]
  exact mul_le_of_le_one_left (norm_nonneg _)
    (inv_le_one_of_one_le₀ (one_le_pow₀ (one_le_weight x)))

abbrev JetFamily (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] :=
  ∀ n : ℕ, Space →ᵇ FieldDerivative F n

def readField (d : ℕ) (j : JetFamily F) : Space → F :=
  (continuousMultilinearCurryFin0 ℝ Space F) ∘ unscale (d+0) (j 0)

theorem derivative_coherence {t : ∀ n, Space → FieldDerivative F n}
    {u : ℕ → Space → F} (hs : ∀ i, ContDiff ℝ ∞ (u i))
    (hc : ∀ n, TendstoUniformly (fun i => iteratedFDeriv ℝ n (u i)) (t n) atTop) :
    let f := (continuousMultilinearCurryFin0 ℝ Space F) ∘ t 0
    ContDiff ℝ ∞ f ∧ ∀ n, iteratedFDeriv ℝ n f = t n := by
  let D (n : ℕ) := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n+1) => Space) F
  have dt (n : ℕ) (x : Space) : HasFDerivAt (t n) (D n (t (n+1) x)) x := by
    have hlim := (D n).isometry.uniformContinuous.comp_tendstoUniformly (hc (n+1))
    apply hasFDerivAt_of_tendstoUniformly hlim _ (fun z => (hc n).tendsto_at z)
    intro i z
    rw [Function.comp_apply, iteratedFDeriv_succ_eq_comp_left, Function.comp_apply,
      show continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n+1) => Space) F = D n
        from rfl, LinearIsometryEquiv.apply_symm_apply]
    exact ((hs i).differentiable_iteratedFDeriv (m := n) (mod_cast ENat.natCast_lt_top n) z).hasFDerivAt
  intro f
  have eq (n : ℕ) : iteratedFDeriv ℝ n f = t n := by
    induction n with
    | zero =>
      rw [iteratedFDeriv_zero_eq_comp]
      funext x
      exact LinearIsometryEquiv.symm_apply_apply _ _
    | succ n ih =>
      rw [iteratedFDeriv_succ_eq_comp_left, ih]
      funext x
      rw [Function.comp_apply, (dt n x).fderiv]
      exact (D n).symm_apply_apply _
  refine ⟨?_,eq⟩
  rw [contDiff_iff_continuous_differentiable]
  have diff (n : ℕ) : Differentiable ℝ (iteratedFDeriv ℝ n f) := by
    rw [eq n]
    exact fun x => (dt n x).differentiableAt
  exact ⟨fun n _ => (diff n).continuous, fun n _ => diff n⟩

theorem field_limit {u : ℕ → Space → F} {j : JetFamily F} {d : ℕ}
    {q : ℕ → JetFamily F}
    (hs : ∀ i, ContDiff ℝ ∞ (u i))
    (hq : ∀ i n x, q i n x = weight x ^ (d+n) • iteratedFDeriv ℝ n (u i) x)
    (hc : ∀ n, Tendsto (fun i => q i n) atTop (𝓝 (j n))) :
    ContDiff ℝ ∞ (readField d j) ∧
    (∀ n x, j n x = weight x ^ (d+n) • iteratedFDeriv ℝ n (readField d j) x) ∧
    ∀ n, TendstoUniformly (fun i => iteratedFDeriv ℝ n (u i))
      (iteratedFDeriv ℝ n (readField d j)) atTop := by
  let t (n : ℕ) := unscale (d+n) (j n)
  have conv (n : ℕ) : TendstoUniformly (fun i => iteratedFDeriv ℝ n (u i)) (t n) atTop := by
    have eq (i : ℕ) : iteratedFDeriv ℝ n (u i) = unscale (d+n) (q i n) := by
      funext x
      rw [unscale, hq, inv_smul_smul₀ (ne_of_gt (pow_pos (weight_pos x) _))]
    simp_rw [eq]
    exact unscale_tendsto (hc n) _
  have h : ContDiff ℝ ∞ (readField d j) ∧ ∀ n, iteratedFDeriv ℝ n (readField d j) = t n :=
    derivative_coherence hs conv
  refine ⟨h.1,?_,?_⟩
  · intro n x
    rw [h.2]
    unfold t unscale
    exact (smul_inv_smul₀ (ne_of_gt (pow_pos (weight_pos x) _)) (j n x)).symm
  · intro n
    rw [h.2]
    exact conv n

end Coherence

/-- The only input here is the prescribed topology of the draft. -/
theorem sequence_in_range {j : Jets} (hj : j ∈ closure (range jet)) :
    ∃ a : ℕ → Data, Tendsto (fun i => jet (a i)) atTop (𝓝 j) := by
  obtain ⟨x,hx,h⟩ := mem_closure_iff_seq_limit.mp hj
  choose a ha using hx
  exact ⟨a,by simpa only [ha]⟩

def firstPart (j : Jets) : JetFamily Form := fun n => (j n).1
def secondPart (j : Jets) : JetFamily Form := fun n => (j n).2
def readDev (j : Jets) := readField 1 (firstPart j)
def readFirst (j : Jets) := readDev j + flatField
def readSecond (j : Jets) := readField 2 (secondPart j)

structure Realizes (j : Jets) : Prop where
  first : ContDiff ℝ ∞ (readDev j)
  second : ContDiff ℝ ∞ (readSecond j)
  fst : ∀ n x, (j n).1 x = weight x ^ (1+n) • iteratedFDeriv ℝ n (readDev j) x
  snd : ∀ n x, (j n).2 x = weight x ^ (2+n) • iteratedFDeriv ℝ n (readSecond j) x

theorem realizes_and_tendsto {j : Jets} {a : ℕ → Data}
    (h : Tendsto (fun i => jet (a i)) atTop (𝓝 j)) :
    Realizes j ∧
      (∀ n, TendstoUniformly (fun i => iteratedFDeriv ℝ n (deviation (a i)))
        (iteratedFDeriv ℝ n (readDev j)) atTop) ∧
      ∀ n, TendstoUniformly (fun i => iteratedFDeriv ℝ n (secondField (a i).datum))
        (iteratedFDeriv ℝ n (readSecond j)) atTop := by
  have f := field_limit (d := 1) (u := fun i => deviation (a i))
    (q := fun i => firstPart (jet (a i))) (j := firstPart j)
    (fun i => deviation_smooth (a i)) (fun i => jet_fst (a i))
    (fun n => (continuous_fst.tendsto (j n)).comp (tendsto_pi_nhds.mp h n))
  have g := field_limit (d := 2) (u := fun i => secondField (a i).datum)
    (q := fun i => secondPart (jet (a i))) (j := secondPart j)
    (fun i => second_smooth (a i).datum) (fun i => jet_snd (a i))
    (fun n => (continuous_snd.tendsto (j n)).comp (tendsto_pi_nhds.mp h n))
  exact ⟨⟨f.1,g.1,f.2.1,g.2.1⟩,f.2.2,g.2.2⟩

theorem realizes_of_mem_closure {j : Jets} (hj : j ∈ closure (range jet)) : Realizes j := by
  obtain ⟨a,h⟩ := sequence_in_range hj
  exact (realizes_and_tendsto h).1

theorem Realizes.smooth_first {j : Jets} (hj : Realizes j) : ContDiff ℝ ∞ (readFirst j) :=
  hj.first.add (contDiff_const (c := innerSL ℝ))

theorem Realizes.decay {j : Jets} (hj : Realizes j) (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ boundedJets m C (readFirst j - flatField) (readSecond j) := by
  let f (n : ℕ) := max ‖(j n).1‖ ‖(j n).2‖
  obtain ⟨i,hi,hm⟩ := Finset.exists_max_image (Finset.range (m+1)) f
      ⟨0,Finset.mem_range.mpr (by omega)⟩
  refine ⟨max 1 (f i),lt_of_lt_of_le zero_lt_one (le_max_left ..),?_⟩
  intro n hn x
  have hb := (hm n (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))).trans
    (le_max_right (1:ℝ) (f i))
  have hu := BoundedContinuousFunction.norm_coe_le_norm (j n).1 x
  have hv := BoundedContinuousFunction.norm_coe_le_norm (j n).2 x
  rw [hj.fst, norm_mul_J _ _ (pow_pos (weight_pos x) _)] at hu
  rw [hj.snd, norm_mul_J _ _ (pow_pos (weight_pos x) _)] at hv
  have hfirst : readFirst j - flatField = readDev j := by
    unfold readFirst
    abel
  rw [hfirst]
  exact ⟨hu.trans ((le_max_left ..).trans hb), hv.trans ((le_max_right ..).trans hb)⟩

end Weighted
end TruthMines.Results.WeakCosmicCensorship
