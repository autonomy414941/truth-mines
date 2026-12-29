module

public import TruthMines.Results.ErnstFiberRigidity.Cover
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
public import Mathlib.Topology.Algebra.Module.FiniteDimension

@[expose] public section

noncomputable section
open Filter Set Real
open scoped ContDiff Topology
open TruthMines.Results.SmoothExtremalKerrUniqueness
open TruthMines.Results.StationaryPrehorizonClosure

namespace TruthMines.Results.ErnstFiberRigidity

/-! # Inverting two independent equations on a slice

Smoothness of the inverse is needed on a full open interval, so we
retain a neighborhood of smooth points in the infinite-order case.
-/

variable {p : Vec4} {S : Set Vec4}

/-- A smooth germ vanishing on the residual set. -/
structure Vanishes (S : Set Vec4) (p : Vec4) (f : Vec4 → ℝ) : Prop where
  sm : ∀ᶠ q in 𝓝 p, ContDiffAt ℝ ∞ f q
  zero : ∀ᶠ q in 𝓝 p, q ∈ residual S → f q = 0

theorem inverse_near {F : Vec4 → Vec4}
    (hs : ∀ᶠ q in 𝓝 p, ContDiffAt ℝ ∞ F q)
    (hi : Function.Injective (fderiv ℝ F p)) :
    ∃ G : Vec4 → Vec4, (∀ᶠ q in 𝓝 p, G (F q) = q) ∧
      (∀ᶠ y in 𝓝 (F p), ContDiffAt ℝ ∞ G y) ∧
      ∀ᶠ y in 𝓝 (F p), F (G y) = y := by
  have hp := hs.self_of_nhds
  let L := (fderiv ℝ F p).toLinearMap
  have hL : Function.Injective L := hi
  let A := (LinearEquiv.ofBijective L ⟨hL,
    LinearMap.injective_iff_surjective.mp hL⟩).toContinuousLinearEquiv
  have ha : (A : Vec4 →L[ℝ] Vec4) = fderiv ℝ F p := ContinuousLinearMap.ext fun _ => rfl
  have hd : HasFDerivAt F (A : Vec4 →L[ℝ] Vec4) p := ha.symm ▸
    (hp.differentiableAt (by simp)).hasFDerivAt
  have hu : (fderiv ℝ F p).IsInvertible := ⟨A, ha⟩
  have hv := (hp.continuousAt_fderiv (by simp)).eventually hu.eventually_nhds
  let e := hp.toOpenPartialHomeomorph F hd (by simp)
  have he : p ∈ e.source := hp.mem_toOpenPartialHomeomorph_source hd (by simp)
  have hF : F p ∈ e.target := e.map_source he
  have hG : Tendsto e.symm (𝓝 (F p)) (𝓝 p) := by
    have hh : e.symm (F p) = p := e.left_inv he
    have ht := (e.symm.continuousAt hF).tendsto
    rw [hh] at ht
    exact ht
  refine ⟨e.symm, (e.open_source.eventually_mem he).mono (fun q hq => e.left_inv hq), ?_,
    (e.open_target.eventually_mem hF).mono fun _ hy => e.right_inv hy⟩
  filter_upwards [e.open_target.eventually_mem hF, hG.eventually hs, hG.eventually hv]
    with y hy hs' hin
  obtain ⟨B, hb⟩ := hin
  have hy' : HasFDerivAt F (B : Vec4 →L[ℝ] Vec4) (e.symm y) := by
    rw [hb]
    exact (hs'.differentiableAt (by simp)).hasFDerivAt
  exact e.contDiffAt_symm hy hy' hs'

/-- At a residual point a smooth coordinate change cannot put the
residual set on the image of a smooth path. -/
lemma no_straightening {F : Vec4 → Vec4} {r : Vec4 → ℝ} {γ : ℝ → Vec4}
    (hp : p ∈ residual S)
    (hs : ∀ᶠ q in 𝓝 p, ContDiffAt ℝ ∞ F q)
    (hi : Function.Injective (fderiv ℝ F p)) (hr : ContinuousAt r p)
    (hγ : ContDiff ℝ ∞ γ)
    (h : ∀ᶠ q in 𝓝 p, q ∈ residual S → F q = γ (r q)) : False := by
  obtain ⟨G, hG, hsG, _⟩ := inverse_near hs hi
  rw [h.self_of_nhds hp] at hsG
  obtain ⟨D, hD, ho, hd⟩ := mem_nhds_iff.mp (hγ.continuous.continuousAt.eventually hsG)
  let V := {q | r q ∈ D ∧ G (F q) = q ∧ (q ∈ residual S → F q = γ (r q))}
  have hv : V ∈ 𝓝 p := (hr.eventually (ho.eventually_mem hd)).and (hG.and h)
  apply residual_obstruction hp hv
  apply CurveCovered.single (γ := G ∘ γ) ho
  · exact fun x hx => ((show ContDiffAt ℝ ∞ G (γ x) from hD hx).comp x hγ.contDiffAt).contDiffWithinAt
  · rintro q ⟨hq, hqD, he, heq⟩
    exact ⟨r q, hqD, by rw [Function.comp_apply, ← heq hq, he]⟩

end TruthMines.Results.ErnstFiberRigidity
end
