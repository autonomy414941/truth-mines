module

public import TruthMines.Core.Geometry.Lorentzian.BelRobinsonObserver
public import TruthMines.Core.Geometry.Lorentzian.CauchyChart

/-!
# The standard time slice of Minkowski space is Cauchy

This global test uses the actual smooth Minkowski metric and quantifies over
all inextendible smooth future timelike curves, not just straight lines.
The vertical worldline through every point of the initial slice separately
witnesses that this class of curves is nonempty.
-/
@[expose] public section
open Set Filter Bundle
open scoped Topology Manifold ContDiff
namespace TruthMines.Core.Geometry.Lorentzian.MinkowskiWitness
noncomputable section
set_option autoImplicit false

/-- In every spatial dimension the entire zero-time hyperplane of the standard
time-oriented Minkowski metric is Cauchy. There is an actual inextendible
smooth timelike worldline through each of its points. -/
theorem standard_time_zero_is_cauchy (n : ℕ) :
    ∃ G : LorentzianMetric 𝓘(ℝ, ℝ × (Fin n → ℝ)) (ℝ × (Fin n → ℝ)),
    ∃ T : TimeOrientation G,
      (∀ (p u v : ℝ × (Fin n → ℝ)), G.form p u v = -u.1 * v.1 + ∑ i, u.2 i * v.2 i) ∧
      T.IsCauchyOn {p | p.1 = 0} univ ∧
      ∀ z : Fin n → ℝ, T.IsFutureTimelikeCurveOn univ (fun t : ℝ => (t,z)) ∧
        EndpointFreeOn (fun t : ℝ => (t,z)) univ univ := by
  classical
  let X := Fin n → ℝ
  let E := ℝ × X
  obtain ⟨G, eval, _⟩ := flat_slice_pairing n
  let T : TimeOrientation G := {
    field := fun _ => (1,0)
    continuous := (tangentBundleModelSpaceHomeomorph 𝓘(ℝ,E)).symm.continuous.comp
      (continuous_id.prodMk (continuous_const (y := ((1,0) : E))))
    timelike := fun x => by rw [eval]; simp }
  have speed (p v : E) (hv : G.form p v v < 0) (hf : G.form p (T.field p) v < 0) :
      0 < v.1 ∧ ‖v.2‖ ≤ v.1 := by
    rw [eval] at hf hv
    change -(1:ℝ) * v.1 + ∑ i : Fin n, (0 : ℝ) * v.2 i < 0 at hf
    have pos : 0 < v.1 := by simpa using hf
    refine ⟨pos,(pi_norm_le_iff_of_nonneg pos.le).2 fun i => ?_⟩
    rw [Real.norm_eq_abs]
    apply abs_le_of_sq_le_sq _ pos.le
    have one := Finset.single_le_sum (f := fun j => v.2 j * v.2 j)
      (fun j _ => mul_self_nonneg _) (Finset.mem_univ i)
    nlinarith
  refine ⟨G,T,eval,⟨subset_univ _,?_⟩,?_⟩
  · let A : Set E := {p | p.1 = 0}
    let D : ℝ → Set E := CausalDiamond.region (0 : X) 1
    have cover : (⋃ r,D r) = univ := by
      apply eq_univ_of_forall
      intro x
      refine mem_iUnion.2 ⟨‖x.2 - 0‖ + 1 * |x.1| + 1,?_⟩
      change ‖x.2 - 0‖ + 1 * |x.1| < ‖x.2 - 0‖ + 1 * |x.1| + 1
      linarith
    have localC (r : ℝ) : T.IsCauchyOn (A ∩ D r) (D r) := by
      let e := OpenPartialHomeomorph.refl E
      have cauchy := T.isCauchyOn_chart_diamond e contMDiffOn_id (0:X) 1 r
        (subset_univ _) (fun p _ v hv hf => by
          have b := speed p v hv hf
          change 0 < (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) id p v).1 ∧
            ‖(mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) id p v).2‖ ≤ 1 * (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) id p v).1
          simpa using b)
      change T.IsCauchyOn ((univ ∩ (id : E → E) ⁻¹' D r) ∩ A)
        (univ ∩ (id : E → E) ⁻¹' D r) at cauchy
      simpa only [preimage_id,univ_inter,inter_comm (D r) A] using cauchy
    intro J nj oj ord γ future into free
    rw [← cover] at into free
    obtain ⟨s,hs,zero⟩ := T.exists_hit_of_cauchy_cover D
      (CausalDiamond.isOpen_region (0:X) 1) A localC nj oj ord future into free
    refine ⟨s,⟨hs,zero⟩,?_⟩
    let τ (t : ℝ) := (γ t).1
    have dt (t : ℝ) (ht : t ∈ J) : HasDerivAt τ (curveVelocity (I := 𝓘(ℝ,E)) γ t).1 t := by
      have dg : HasDerivAt γ (curveVelocity (I := 𝓘(ℝ,E)) γ t) t := by
        rw [curveVelocity,mfderiv_eq_fderiv]
        exact (mdifferentiableAt_iff_differentiableAt.1
          ((future.1.contMDiffAt (oj.mem_nhds ht)).mdifferentiableAt (by simp))).hasFDerivAt.hasDerivAt
      exact (ContinuousLinearMap.fst ℝ ℝ X).hasFDerivAt.comp_hasDerivAt t dg
    have hmono : StrictMonoOn τ J := strictMonoOn_of_deriv_pos (convex_iff_ordConnected.2 ord)
      (fun t ht => (dt t ht).continuousAt.continuousWithinAt) (fun t ht => by
        have h := interior_subset ht
        rw [(dt t h).deriv]
        exact (speed _ _ (future.2 t h).1 (future.2 t h).2).1)
    rintro t ⟨ht,zt⟩
    exact hmono.injOn ht hs (zt.trans zero.symm)
  · intro z
    have vel (t : ℝ) : curveVelocity (I := 𝓘(ℝ,E)) (fun r : ℝ => (r,z)) t = ((1,0) : E) := by
      unfold curveVelocity
      rw [(hasFDerivAt_prodMk_left t z).hasMFDerivAt.mfderiv]
      rfl
    refine ⟨⟨(contDiff_id.prodMk contDiff_const).contMDiff.contMDiffOn,fun t _ => ?_⟩,?_⟩
    · rw [vel]
      exact ⟨T.timelike _,T.timelike _⟩
    · intro p _
      have past : Tendsto (fun t : (univ : Set ℝ) => t.val) atBot atBot :=
        tendsto_atBot.2 (fun b => eventually_le_atBot (⟨b,mem_univ b⟩ : (univ : Set ℝ)))
      have fut : Tendsto (fun t : (univ : Set ℝ) => t.val) atTop atTop :=
        tendsto_atTop.2 (fun b => eventually_ge_atTop (⟨b,mem_univ b⟩ : (univ : Set ℝ)))
      exact ⟨fun l => not_tendsto_nhds_of_tendsto_atBot past p.1 (continuous_fst.tendsto p |>.comp l),
        fun l => not_tendsto_nhds_of_tendsto_atTop fut p.1 (continuous_fst.tendsto p |>.comp l)⟩
end
end TruthMines.Core.Geometry.Lorentzian.MinkowskiWitness
