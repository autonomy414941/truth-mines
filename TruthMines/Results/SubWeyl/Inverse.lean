module

public import TruthMines.Results.SubWeyl.Family
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# A smooth local inverse with parameters

Extend the local inverse by a smooth cutoff before using it as a
phase parameter. The inverse identity is only asserted near the base
point, while the resulting coefficient functions are smooth everywhere.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.SubWeyl

open Filter Topology Set
open scoped ContDiff

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem extend_germ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {a : E} {f : E → F} (h : ∀ᶠ x in 𝓝 a, ContDiffAt ℝ ∞ f x) :
    ∃ g : E → F, ContDiff ℝ ∞ g ∧ g =ᶠ[𝓝 a] f := by
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp h
  let b : ContDiffBump a := ⟨r/4,r/2,by linarith,by linarith⟩
  refine ⟨fun x => b x • f x,contDiff_iff_contDiffAt.mpr ?_,?_⟩
  · intro x
    by_cases hx : x ∈ tsupport b
    · rw [b.tsupport_eq] at hx
      have hx' : ContDiffAt ℝ ∞ f x :=
        hs (Metric.closedBall_subset_ball (by dsimp [b]; linarith) hx)
      exact (b.contDiff.contDiffAt.smul hx')
    · have hh : (b : E → ℝ) =ᶠ[𝓝 x] 0 := by
        filter_upwards [(isClosed_tsupport b).isOpen_compl.mem_nhds hx] with y hy
        exact image_eq_zero_of_notMem_tsupport hy
      apply (contDiffAt_const (c := (0 : F))).congr_of_eventuallyEq
      filter_upwards [hh] with y hy
      simp [hy]
  · filter_upwards [b.eventuallyEq_one] with x hx
    simp [hx]

theorem smooth_inverse_at {c : ℝ} (hc : c ≠ 0) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ ∀ᶠ x in 𝓝 c, g x = x⁻¹ := by
  apply extend_germ (f := fun x => x⁻¹)
  filter_upwards [eventually_ne_nhds hc] with x hx
  exact contDiffAt_id.inv hx

private def graphMap (f : E → ℝ → ℝ) (p : E × ℝ) := (p.1, f p.1 p.2)

private theorem nonsingular {f : E → ℝ → ℝ} (h : Joint f) (p : E × ℝ)
    (hne : deriv (f p.1) p.2 ≠ 0) : ∃ T : (E × ℝ) ≃L[ℝ] (E × ℝ),
      HasFDerivAt (graphMap f) (T : (E × ℝ) →L[ℝ] (E × ℝ)) p := by
  let l := fderiv ℝ (Function.uncurry f) p
  let m := (ContinuousLinearMap.fst ℝ E ℝ).prod l
  have hd := (ContDiff.differentiable h (by simp) p).hasFDerivAt
  have hm : HasFDerivAt (graphMap f) m p := hasFDerivAt_fst.prodMk hd
  have he : deriv (f p.1) p.2 = l (0,1) :=
    (hd.comp (f := fun t => (p.1,t)) p.2
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) p.1 p.2)).hasDerivAt.deriv
  have hi : Function.Injective m.toLinearMap := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    rintro ⟨x,t⟩ ht
    change (x,l (x,t)) = (0,0) at ht
    obtain ⟨rfl,hz⟩ := Prod.mk.inj ht
    have hh : t * deriv (f p.1) p.2 = 0 := by
      rw [he,← smul_eq_mul,← map_smul]
      simpa using hz
    exact Prod.ext rfl ((mul_eq_zero.mp hh).resolve_right hne)
  exact ⟨(LinearEquiv.ofInjectiveEndo _ hi).toContinuousLinearEquiv,hm⟩

theorem smooth_local_inverse {f : E → ℝ → ℝ} (h : Joint f) (a : E) (c : ℝ)
    (hne : deriv (f a) c ≠ 0) :
    ∃ g : E → ℝ → ℝ, Joint g ∧ g a (f a c) = c ∧
      ∀ᶠ p : E × ℝ in 𝓝 (a,f a c), f p.1 (g p.1 p.2) = p.2 := by
  let z := (a,c)
  let y := (a,f a c)
  have hd : ContDiff ℝ ∞ (graphMap f) := contDiff_fst.prodMk (show ContDiff ℝ ∞ _ from h)
  obtain ⟨T,hT⟩ := nonsingular h z hne
  let e := hd.contDiffAt.toOpenPartialHomeomorph _ hT (by simp)
  have hz : z ∈ e.source := hd.contDiffAt.mem_toOpenPartialHomeomorph_source hT (by simp)
  have hy : y ∈ e.target := e.map_source hz
  have he : e.symm y = z := e.left_inv hz
  have hs : ∀ᶠ p in 𝓝 y, ContDiffAt ℝ ∞ (fun q => (e.symm q).2) p := by
    have hg : ∀ᶠ q : E × ℝ in 𝓝 z, deriv (f q.1) q.2 ≠ 0 :=
      (h.dx.continuous.tendsto z).eventually (eventually_ne_nhds hne)
    have hc : Tendsto e.symm (𝓝 y) (𝓝 z) := he ▸ e.continuousAt_symm hy
    filter_upwards [hc.eventually hg,e.open_target.mem_nhds hy] with p hp hpe
    obtain ⟨M,hM⟩ := nonsingular h (e.symm p) hp
    exact contDiffAt_snd.comp p (e.contDiffAt_symm hpe hM hd.contDiffAt)
  obtain ⟨g,hg,hg'⟩ := extend_germ hs
  refine ⟨Function.curry g,hg,?_,?_⟩
  · change g y = c
    exact hg'.eq_of_nhds.trans (congrArg Prod.snd he)
  · filter_upwards [hg',e.eventually_right_inverse hy] with p hp hp'
    have hx := congrArg Prod.fst hp'
    change (e.symm p).1 = p.1 at hx
    change f p.1 (g p) = p.2
    rw [hp,← hx]
    exact congrArg Prod.snd hp'

end TruthMines.Results.SubWeyl
