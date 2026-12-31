/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.NormalRayGeometry
public import TruthMines.Core.Geometry.Lorentzian.SpacelikeCollar
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Pi

/-!
# Smooth Gaussian-null angular charts on the actual shell

The coordinate map takes the actual radius and three Cartesian
components of the normal retraction. One of the four Cartesian
coordinates can be deleted wherever its normal component is nonzero.
The inverse function theorem supplies the local inverse, whose radial
derivative is the actual frozen normal vector. No orbit coordinates,
freeness, or assumed angular atlas are needed.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open Filter Finset Set Matrix
open scoped ContDiff Topology

namespace TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
namespace HorizonShell4

/-- Keep the true radius and three components of the retraction. -/
def normalCoordinates (S : HorizonShell4) (j : I4) (X : E4) : E4 :=
  Fin.cases (S.r_fn X) (fun a : Fin 3 => S.normalProjection X (j.succAbove a))

@[simp] lemma normalCoordinates_zero (S : HorizonShell4) (j : I4) (X : E4) :
    S.normalCoordinates j X 0 = S.r_fn X := rfl

@[simp] lemma normalCoordinates_succ (S : HorizonShell4) (j : I4) (X : E4) (a : Fin 3) :
    S.normalCoordinates j X a.succ = S.normalProjection X (j.succAbove a) := rfl

lemma normalCoordinates_smooth (S : HorizonShell4) (j : I4) :
    ContDiffOn ℝ ∞ (S.normalCoordinates j) S.U_shell := by
  rw [contDiffOn_pi]
  intro a
  refine Fin.cases ?_ (fun b => ?_) a
  · exact S.smooth_r
  · exact (contDiffOn_const : ContDiffOn ℝ ∞
      (fun _ : E4 => (ContinuousLinearMap.proj (j.succAbove b) : E4 →L[ℝ] ℝ)) S.U_shell).clm_apply
      S.normalProjection_smooth

lemma exists_gradR_component_ne_zero (S : HorizonShell4) {q : E4} (hq : q ∈ S.U_shell) :
    ∃ j : I4, S.gradR q j ≠ 0 := by
  by_contra! h
  have hu : dot4 (S.gradR q) (S.gradR q) = 1 := S.eikonal q hq
  simp [dot4, h] at hu

/-- Exact differential of the retraction at radius zero. -/
def normalProjectionDerivative (S : HorizonShell4) (q : E4) : E4 →L[ℝ] E4 :=
  ContinuousLinearMap.id ℝ E4 - (fderiv ℝ S.r_fn q).smulRight (S.gradR q)

lemma normalProjection_hasFDerivAt_section (S : HorizonShell4) {q : E4}
    (hq : q ∈ S.crossSection) :
    HasFDerivAt S.normalProjection (S.normalProjectionDerivative q) q := by
  have hr := (S.smooth_r.contDiffAt (S.isOpen_shell.mem_nhds hq.1)).differentiableAt
    (by simp)
  have hn := (S.gradR_contDiffOn.contDiffAt (S.isOpen_shell.mem_nhds hq.1)).differentiableAt
    (by simp)
  have h := hr.hasFDerivAt.smul hn.hasFDerivAt
  rw [hq.2, zero_smul, zero_add] at h
  exact (hasFDerivAt_id q).sub h

def normalCoordinatesDerivative (S : HorizonShell4) (q : E4) (j : I4) : E4 →L[ℝ] E4 :=
  ContinuousLinearMap.pi (Fin.cases (fderiv ℝ S.r_fn q)
    (fun a : Fin 3 => (ContinuousLinearMap.proj (j.succAbove a)).comp
      (S.normalProjectionDerivative q)))

@[simp] lemma normalCoordinatesDerivative_zero (S : HorizonShell4) (q : E4) (j : I4) (u : E4) :
    S.normalCoordinatesDerivative q j u 0 = fderiv ℝ S.r_fn q u := rfl

@[simp] lemma normalCoordinatesDerivative_succ (S : HorizonShell4) (q : E4) (j : I4)
    (u : E4) (a : Fin 3) :
    S.normalCoordinatesDerivative q j u a.succ =
      u (j.succAbove a) - fderiv ℝ S.r_fn q u * S.gradR q (j.succAbove a) := rfl

lemma normalCoordinates_hasFDerivAt_section (S : HorizonShell4) {q : E4}
    (hq : q ∈ S.crossSection) (j : I4) :
    HasFDerivAt (S.normalCoordinates j) (S.normalCoordinatesDerivative q j) q := by
  apply hasFDerivAt_pi.mpr
  intro a
  refine Fin.cases ?_ (fun b => ?_) a
  · exact ((S.smooth_r.contDiffAt (S.isOpen_shell.mem_nhds hq.1)).differentiableAt
      (by simp)).hasFDerivAt
  · exact (ContinuousLinearMap.proj (j.succAbove b)).hasFDerivAt.comp q
      (S.normalProjection_hasFDerivAt_section hq)

lemma normalCoordinatesDerivative_injective (S : HorizonShell4) {q : E4} {j : I4}
    (hj : S.gradR q j ≠ 0) :
    Function.Injective (S.normalCoordinatesDerivative q j) := by
  suffices hzero : ∀ u : E4, S.normalCoordinatesDerivative q j u = 0 → u = 0 by
    intro u v h
    apply sub_eq_zero.mp
    apply hzero
    rw [map_sub, h, sub_self]
  intro u hu
  have hd : fderiv ℝ S.r_fn q u = 0 := by
    simpa only [normalCoordinatesDerivative_zero, Pi.zero_apply] using congrFun hu 0
  have hother : ∀ a : I4, a ≠ j → u a = 0 := by
    intro a ha
    obtain ⟨b, rfl⟩ := Fin.exists_succAbove_eq ha
    simpa only [normalCoordinatesDerivative_succ, Pi.zero_apply, hd, zero_mul, sub_zero]
      using congrFun hu b.succ
  have hj0 : S.gradR q j * u j = 0 := by
    rw [S.gradR_fderiv_apply, dot4] at hd
    rw [← hd]
    exact (Finset.sum_eq_single (f := fun a : I4 => S.gradR q a * u a) j (fun a _ ha => by rw [hother a ha, mul_zero])
      (fun ha => (ha (Finset.mem_univ j)).elim)).symm
  funext a
  by_cases ha : a = j
  · subst a
    exact (mul_eq_zero.mp hj0).resolve_left hj
  · exact hother a ha

/-- Every point of the actual embedded section has a smooth local
coordinate chart given by the normal radius and retraction. -/
theorem exists_normalCoordinates (S : HorizonShell4) {q : E4} (hq : q ∈ S.crossSection) :
    ∃ j : I4, ∃ c : OpenPartialHomeomorph E4 E4,
      (c : E4 → E4) = S.normalCoordinates j ∧ q ∈ c.source ∧ c.source ⊆ S.U_shell ∧
      ContDiffOn ℝ ∞ (c : E4 → E4) c.source ∧
      ContDiffOn ℝ ∞ (c.symm : E4 → E4) c.target := by
  obtain ⟨j, hj⟩ := S.exists_gradR_component_ne_zero hq.1
  let L := S.normalCoordinatesDerivative q j
  have hi : Function.Injective L := S.normalCoordinatesDerivative_injective hj
  have hb : Function.Bijective L.toLinearMap :=
    ⟨hi, LinearMap.injective_iff_surjective.mp hi⟩
  let e : E4 ≃L[ℝ] E4 := (LinearEquiv.ofBijective L.toLinearMap hb).toContinuousLinearEquiv
  have he : (e : E4 →L[ℝ] E4) = L := by ext u a; rfl
  have hd : HasFDerivAt (S.normalCoordinates j) (e : E4 →L[ℝ] E4) q := by
    rw [he]
    exact S.normalCoordinates_hasFDerivAt_section hq j
  obtain ⟨c, hc, hq', hsub, hs, hsi⟩ :=
    TruthMines.Core.Geometry.Lorentzian.SpacelikeCollar.smoothInverseOn
      S.isOpen_shell (S.normalCoordinates_smooth j) hq.1 e hd
  exact ⟨j, c, hc, hq', hsub, hs, hsi⟩

lemma normalCoordinates_normalRay (S : HorizonShell4) (j : I4) {q : E4}
    (hq : q ∈ S.crossSection) {r : ℝ} (hr : |r| < S.r₀) :
    S.normalCoordinates j (S.normalRay r q) =
      Fin.cases r (fun a : Fin 3 => q (j.succAbove a)) := by
  funext a
  refine Fin.cases ?_ (fun b => ?_) a
  · exact S.normalRay_radius hq hr
  · exact congrFun (S.normalProjection_normalRay hq hr) (j.succAbove b)

/-- In the actual local normal chart the radial vector is the first
coordinate vector, including at the axis fixed points. -/
lemma normalCoordinates_fderiv_radial (S : HorizonShell4) (j : I4) {X : E4}
    (hX : X ∈ S.U_shell) :
    fderiv ℝ (S.normalCoordinates j) X (S.gradR X) = e4 0 := by
  let q := S.normalProjection X
  let r := S.r_fn X
  have hq : q ∈ S.crossSection := S.normalProjection_mem hX
  have hr : |r| < S.r₀ := S.r_bounds X hX
  have hX' : S.normalRay r q = X := S.normalProjection_ray hX
  have hn : S.gradR q = S.gradR X := S.gradR_normalProjection hX
  have hf : DifferentiableAt ℝ (S.normalCoordinates j) (S.normalRay r q) := by
    rw [hX']
    exact ((S.normalCoordinates_smooth j).contDiffAt (S.isOpen_shell.mem_nhds hX)).differentiableAt
      (by simp)
  have hc := hf.hasFDerivAt.comp_hasDerivAt r (S.normalRay_hasDerivAt q r)
  have hd' : HasDerivAt (fun t : ℝ =>
      Fin.cases t (fun a : Fin 3 => q (j.succAbove a))) (e4 0) r := by
    let b : E4 := Fin.cases 0 (fun a : Fin 3 => q (j.succAbove a))
    have he : (fun t : ℝ => (Fin.cases t (fun a : Fin 3 => q (j.succAbove a)) : E4)) =
        fun t : ℝ => b + t • e4 0 := by
      funext t a
      refine Fin.cases ?_ (fun d => ?_) a <;> simp [b, e4]
    rw [he]
    simpa only [id_eq, one_smul] using ((hasDerivAt_id r).smul_const (e4 0)).const_add b
  have he : (fun t => S.normalCoordinates j (S.normalRay t q)) =ᶠ[𝓝 r]
      (fun t => Fin.cases t (fun a : Fin 3 => q (j.succAbove a))) := by
    filter_upwards [isOpen_Ioo.mem_nhds (abs_lt.mp hr)] with t ht
    exact S.normalCoordinates_normalRay j hq (abs_lt.mpr ht)
  have h := hc.unique (hd'.congr_of_eventuallyEq he)
  simpa only [hX', hn] using h

end HorizonShell4
end TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
