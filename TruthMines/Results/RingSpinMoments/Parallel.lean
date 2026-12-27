module

public import TruthMines.Results.RingSpinMoments.MovingLine

/-! A parallel projective line with a limiting direction satisfies all radial tests. No derivative of the representative at the inversion point is used. -/
@[expose] public noncomputable section
open Filter Matrix
open scoped ContDiff Topology
namespace TruthMines.Results.RingSpinMoments


namespace Kelvin


lemma puncture_local {E : Type*} [Zero E] [TopologicalSpace E] [T1Space E]
    {P : E → Prop} (h : ∀ᶠ x in 𝓝[≠] 0, P x) :
    ∀ᶠ x in 𝓝[≠] 0, ∀ᶠ y in 𝓝 x, P y := by
  rw [eventually_nhdsWithin_iff] at h ⊢
  filter_upwards [h.eventually_nhds] with x hx hne
  filter_upwards [hx, eventually_ne_nhds (show x ≠ 0 from hne)] with y hy he
  exact hy he

lemma line_tendsto (x : Point) :
    Tendsto (fun s : ℝ => s • x) (𝓝[≠] 0) (𝓝 0) := by
  have h : ContinuousAt (fun s : ℝ => s • x) 0 := continuousAt_id.smul continuousAt_const
  simpa only [zero_smul] using h.tendsto.mono_left (nhdsWithin_le_nhds
    (s := ({0} : Set ℝ)ᶜ))

lemma real_ray {x : Point} (hx : x ≠ 0) :
    Tendsto (fun s : ℝ => s • x) (𝓝[≠] 0) (𝓝[≠] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨line_tendsto x,?_⟩
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact smul_ne_zero (show s ≠ 0 from hs) hx

lemma limit_preserves {ψ : Point → Vec} {M : MatFn} {x : Point}
    (hψ : ContinuousAt ψ 0)
    (h : ∀ᶠ s : ℝ in 𝓝[≠] 0, atPoint (s • x) M ∈ stab (ψ (s • x))) :
    atPoint 0 M ∈ stab (ψ 0) := by
  apply stab_iff.mpr
  intro i j
  have hψ' (l : Axis) : ContinuousAt (fun p => ψ p l) 0 :=
    (continuousAt_apply l _).comp hψ
  have hm (l : Axis) : ContinuousAt (fun p => action M ψ p l) 0 := by
    change ContinuousAt (fun p => ∑ k, value p (M l k) * ψ p k) 0
    exact tendsto_finsetSum (f := fun k p => value p (M l k) * ψ p k)
      (a := fun k => value 0 (M l k) * ψ 0 k) Finset.univ
      (fun k _ => ((val_diff _ _).continuousAt.mul (hψ' k)).tendsto)
  have he : ContinuousAt (fun p => wedge (ψ p) i j (atPoint p M)) 0 :=
    ((hm i).mul (hψ' j)).sub ((hm j).mul (hψ' i))
  have hl := he.tendsto.comp (line_tendsto x)
  exact tendsto_nhds_unique hl (tendsto_const_nhds.congr'
    (h.mono fun s hs => (stab_iff.mp hs i j).symm))

lemma ray_zero (A : Potential) (M : MatFn) : ray A (vector 0) M = 0 := by
  change (dir (vector 0)).toLinearMap.mapMatrix M + M * along A (vector 0) -
    along A (vector 0) * M = 0
  have h : (dir (vector 0)).toLinearMap.mapMatrix M = 0 := by
    rw [dir_vector]
    apply Matrix.ext
    intro i j
    apply value_ext
    intro p
    change value p (pd 0 (M i j)) = value p 0
    rw [value_pd,map_zero,map_zero]
  simp [h,along,vector]

lemma equation_holonomy {A : Potential} {ψ : Point → Vec} {α : Axis → Point → ℂ}
    (hψ : ContinuousAt ψ 0) (h : ∀ᶠ p in 𝓝[≠] 0, Equation A ψ α p) :
    RadialHolonomy A (ψ 0) := by
  intro i j x k
  by_cases hx : x = 0
  · subst x
    cases k with
    | zero => simpa only [Function.iterate_zero_apply, curl_zero] using (stab (ψ 0)).zero_mem
    | succ k => rw [Function.iterate_succ_apply', ray_zero, map_zero]; exact (stab _).zero_mem
  apply limit_preserves (x := x) hψ
  have hs := real_ray hx
  induction k with
  | zero =>
    filter_upwards [hs.eventually (puncture_local h), hs.eventually self_mem_nhdsWithin]
      with s he hn
    exact Equation.curl_mem hn he _ _
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    filter_upwards [hs.eventually h, hs.eventually self_mem_nhdsWithin, puncture_local ih]
      with s he hn hm
    exact he.ray_mem hn hm

lemma ParallelLine.holonomy {A : Potential} (h : ParallelLine A) :
    ∃ v : Vec, v ≠ 0 ∧ RadialHolonomy A v := by
  obtain ⟨ψ,α,hv,hψ,he⟩ := h.equation
  exact ⟨ψ 0,hv,equation_holonomy hψ he⟩

end Kelvin

end TruthMines.Results.RingSpinMoments
