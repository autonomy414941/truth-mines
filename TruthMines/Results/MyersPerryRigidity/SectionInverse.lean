module
public import TruthMines.Results.MyersPerryRigidity.RadialSection
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A smooth map fixing a compact set with invertible differential admits
one smooth inverse on a neighborhood of the whole set. -/

@[expose] public noncomputable section
open TruthMines.Results.FiveDimDegenerateHawkingRigidity
open TruthMines.Results.FiveDimDegenerateHawkingRigidity.IKFive
open scoped ContDiff
open Set
namespace TruthMines.Results.MyersPerryRigidity


open Matrix
open TruthMines.Core.Geometry.Lorentzian
open Filter Topology
open Multiplier
open Optics
namespace Congruence

variable {F : Vec5 → Vec5} {U K : Set Vec5}

private theorem injective_near (hk : IsCompact K) (hi : K ⊆ U)
    (ho : IsOpen U) (hf : ContDiffOn ℝ ∞ F U) (he : EqOn F id K)
    (hd : ∀ x ∈ K, (fderiv ℝ F x).IsInvertible) :
    ∃ V : Set Vec5, IsOpen V ∧ K ⊆ V ∧ InjOn F V := by
  let A : Set (Vec5 × Vec5) := {p | F p.1 = F p.2 → p.1 = p.2}
  have hsub : K ×ˢ K ⊆ interior A := by
    rintro ⟨x,y⟩ ⟨hx,hy⟩
    have hX := hf.contDiffAt (ho.mem_nhds (hi hx))
    have hY := hf.contDiffAt (ho.mem_nhds (hi hy))
    apply mem_interior_iff_mem_nhds.mpr
    by_cases h : x = y
    · subst y
      obtain ⟨e',he'⟩ := hd x hx
      have hD : HasFDerivAt F (e' : Vec5 →L[ℝ] Vec5) x := by
        rw [he']
        exact (hX.differentiableAt (by simp)).hasFDerivAt
      have hp := hX.mem_toOpenPartialHomeomorph_source hD (by simp)
      let e := hX.toOpenPartialHomeomorph F hD (by simp)
      have hn := e.open_source.mem_nhds hp
      filter_upwards [prod_mem_nhds hn hn] with p hp'
      exact e.injOn hp'.1 hp'.2
    · have hn : F x ≠ F y := by rw [he hx,he hy]; exact h
      have h₁ : ContinuousAt (fun z : Vec5 × Vec5 => F z.1) (x,y) :=
        hX.continuousAt.comp continuousAt_fst
      have h₂ : ContinuousAt (fun z : Vec5 × Vec5 => F z.2) (x,y) :=
        hY.continuousAt.comp continuousAt_snd
      filter_upwards [(h₁.sub h₂).eventually_ne (sub_ne_zero.mpr hn)] with p hp
      exact fun heq => (hp (sub_eq_zero.mpr heq)).elim
  obtain ⟨V,W,hV,hW,hv,hw,h⟩ := generalized_tube_lemma hk hk isOpen_interior hsub
  exact ⟨V ∩ W,hV.inter hW,subset_inter hv hw,
    fun x hx y hy => interior_subset (h (show (x,y) ∈ V ×ˢ W from ⟨hx.1,hy.2⟩))⟩

theorem inverse_of_regular (hk : IsCompact K) (hi : K ⊆ U)
    (ho : IsOpen U) (hf : ContDiffOn ℝ ∞ F U) (he : EqOn F id K)
    (hd : ∀ x ∈ K, (fderiv ℝ F x).IsInvertible) :
    ∃ (V : Set Vec5) (G : Vec5 → Vec5), IsOpen V ∧ K ⊆ V ∧ V ⊆ U ∧
      LeftInvOn G F V ∧ IsOpen (F '' V) ∧ ContDiffOn ℝ ∞ G (F '' V) := by
  obtain ⟨W,hW,hw,hj⟩ := injective_near hk hi ho hf he hd
  let V := W ∩ (U ∩ (fderiv ℝ F) ⁻¹' {T : Vec5 →L[ℝ] Vec5 | T.IsInvertible})
  have hD₀ : ContDiffOn ℝ ∞ (fderiv ℝ F) U := hf.fderiv_of_isOpen ho (by simp)
  have hv : IsOpen V := hW.inter
    (hD₀.continuousOn.isOpen_inter_preimage ho
      ContinuousLinearMap.isOpen_setOfPred_isInvertible)
  have hK : K ⊆ V := by
    intro x hx
    refine ⟨hw hx,hi hx,?_⟩
    exact hd x hx
  let G := Function.invFunOn F V
  have hL : LeftInvOn G F V := (hj.mono inter_subset_left).leftInvOn_invFunOn
  have h {x : Vec5} (hx : x ∈ V) :
      F '' V ∈ 𝓝 (F x) ∧ ContDiffAt ℝ ∞ G (F x) := by
    have hX := hf.contDiffAt (ho.mem_nhds hx.2.1)
    obtain ⟨e,he'⟩ := (show (fderiv ℝ F x).IsInvertible from hx.2.2)
    have hD : HasFDerivAt F (e : Vec5 →L[ℝ] Vec5) x := by
      rw [he']
      exact (hX.differentiableAt (by simp)).hasFDerivAt
    have hs := hX.hasStrictFDerivAt' hD (by simp)
    refine ⟨?_,(hX.to_localInverse hD (by simp)).congr_of_eventuallyEq
      (hs.localInverse_unique (g := G) ?_)⟩
    · filter_upwards [hs.eventually_right_inverse,hs.localInverse_tendsto
        (hv.mem_nhds hx)] with y hy hy'
      exact ⟨_,hy',hy⟩
    · filter_upwards [hv.mem_nhds hx] with y hy
      exact hL hy
  refine ⟨V,G,hv,hK,fun _ hx => hx.2.1,hL,isOpen_iff_mem_nhds.mpr ?_,?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact (h hx).1
  · rintro _ ⟨x,hx,rfl⟩
    exact (h hx).2.contDiffWithinAt

theorem inverse_near (hk : IsCompact K) (hi : K ⊆ U)
    (ho : IsOpen U) (hf : ContDiffOn ℝ ∞ F U) (he : EqOn F id K)
    (hd : ∀ x ∈ K, HasFDerivAt F (ContinuousLinearMap.id ℝ Vec5) x) :
    ∃ (V : Set Vec5) (G : Vec5 → Vec5), IsOpen V ∧ K ⊆ V ∧ V ⊆ U ∧
      LeftInvOn G F V ∧ IsOpen (F '' V) ∧ ContDiffOn ℝ ∞ G (F '' V) := by
  apply inverse_of_regular hk hi ho hf he
  intro x hx
  rw [(hd x hx).fderiv]
  exact ⟨ContinuousLinearEquiv.refl ℝ Vec5,rfl⟩

end Congruence

end TruthMines.Results.MyersPerryRigidity
