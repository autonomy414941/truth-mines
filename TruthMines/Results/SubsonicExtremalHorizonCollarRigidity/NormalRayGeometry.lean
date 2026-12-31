/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.GaussianNullGeometry
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-!
# The actual smooth normal rays of the embedded horizon shell

The unit eikonal field in the specified physical shell is constant along
its actual normal rays. The normal-coordinate retraction is smooth and
has the required exact inverse formulas; no prescribed torus or spherical
angular chart is used.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open Filter Finset Set Matrix
open scoped ContDiff Topology

namespace TruthMines.Results.SubsonicExtremalHorizonCollarRigidity

lemma sum_e4 (u : E4) : (∑ a : I4, u a • e4 a) = u := by
  funext a
  simp [e4, Pi.single_apply, Finset.sum_apply]

namespace HorizonShell4

lemma gradR_fderiv_apply (S : HorizonShell4) (X u : E4) :
    fderiv ℝ S.r_fn X u = dot4 (S.gradR X) u := by
  calc
    fderiv ℝ S.r_fn X u =
        fderiv ℝ S.r_fn X (∑ a : I4, u a • e4 a) := by rw [sum_e4]
    _ = ∑ a : I4, u a * fderiv ℝ S.r_fn X (e4 a) := by
      simp only [map_sum, map_smul, smul_eq_mul]
    _ = dot4 (S.gradR X) u := by
      unfold dot4 gradR D4
      apply Finset.sum_congr rfl
      intro a _
      rw [Core.Geometry.Lorentzian.Coordinate.partialAlong]
      ring

lemma gradR_contDiffOn (S : HorizonShell4) :
    ContDiffOn ℝ ∞ S.gradR S.U_shell := by
  rw [contDiffOn_pi]
  intro a
  exact (S.smooth_r.fderiv_of_isOpen S.isOpen_shell (by simp)).clm_apply contDiffOn_const

/-- The physical normal ray starting at the level-zero section. -/
def normalRay (S : HorizonShell4) (r : ℝ) (q : E4) : E4 :=
  q + r • S.gradR q

lemma normalRay_mem (S : HorizonShell4) {q : E4} (hq : q ∈ S.crossSection)
    {r : ℝ} (hr : |r| < S.r₀) : S.normalRay r q ∈ S.U_shell :=
  S.ray_mem q hq.1 hq.2 r hr

lemma normalRay_radius (S : HorizonShell4) {q : E4} (hq : q ∈ S.crossSection)
    {r : ℝ} (hr : |r| < S.r₀) : S.r_fn (S.normalRay r q) = r :=
  S.ray_r_fn q hq.1 hq.2 r hr

lemma normalRay_hasDerivAt (S : HorizonShell4) (q : E4) (r : ℝ) :
    HasDerivAt (fun t : ℝ => S.normalRay t q) (S.gradR q) r := by
  simpa only [normalRay, id_eq, one_smul] using ((hasDerivAt_id r).smul_const (S.gradR q)).const_add q

/-- The normal is constant along the true eikonal ray. Both unit norm
identities and the mixed scalar product one come from the frozen
eikonal/ray equations. -/
theorem gradR_normalRay (S : HorizonShell4) {q : E4} (hq : q ∈ S.crossSection)
    {r : ℝ} (hr : |r| < S.r₀) : S.gradR (S.normalRay r q) = S.gradR q := by
  let γ := fun t : ℝ => S.normalRay t q
  have hy : γ r ∈ S.U_shell := S.normalRay_mem hq hr
  have hd : DifferentiableAt ℝ S.r_fn (γ r) :=
    (S.smooth_r.contDiffAt (S.isOpen_shell.mem_nhds hy)).differentiableAt (by simp)
  have hcomp := hd.hasFDerivAt.comp_hasDerivAt r (S.normalRay_hasDerivAt q r)
  have hev : (fun t => S.r_fn (γ t)) =ᶠ[𝓝 r] id := by
    have hrI : r ∈ Ioo (-S.r₀) S.r₀ := abs_lt.mp hr
    filter_upwards [isOpen_Ioo.mem_nhds hrI] with t ht
    exact S.normalRay_radius hq (abs_lt.mpr ht)
  have h1 : HasDerivAt (fun t => S.r_fn (γ t)) 1 r :=
    (hasDerivAt_id r).congr_of_eventuallyEq hev
  have hmixed := hcomp.unique h1
  change fderiv ℝ S.r_fn (γ r) (S.gradR q) = 1 at hmixed
  rw [S.gradR_fderiv_apply, dot4_eq_dotProduct] at hmixed
  have hu : (S.gradR (γ r)) ⬝ᵥ (S.gradR (γ r)) = 1 := S.eikonal _ hy
  have hv : (S.gradR q) ⬝ᵥ (S.gradR q) = 1 := S.eikonal _ hq.1
  have hmixed' : (S.gradR q) ⬝ᵥ (S.gradR (γ r)) = 1 :=
    (dotProduct_comm _ _).trans hmixed
  apply sub_eq_zero.mp
  apply dotProduct_self_eq_zero.mp
  change (S.gradR (γ r) - S.gradR q) ⬝ᵥ (S.gradR (γ r) - S.gradR q) = 0
  rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, hu, hv, hmixed, hmixed']
  norm_num

/-- The nearest normal-ray base point, using the literal eikonal retraction. -/
def normalProjection (S : HorizonShell4) (X : E4) : E4 :=
  X - S.r_fn X • S.gradR X

lemma normalProjection_mem (S : HorizonShell4) {X : E4} (hX : X ∈ S.U_shell) :
    S.normalProjection X ∈ S.crossSection := by
  exact ⟨(S.retract_eq X hX).1, (S.retract_eq X hX).2.1⟩

lemma normalProjection_ray (S : HorizonShell4) {X : E4} (hX : X ∈ S.U_shell) :
    S.normalRay (S.r_fn X) (S.normalProjection X) = X :=
  (S.retract_eq X hX).2.2

lemma normalProjection_smooth (S : HorizonShell4) :
    ContDiffOn ℝ ∞ S.normalProjection S.U_shell :=
  contDiffOn_id.sub (S.smooth_r.smul S.gradR_contDiffOn)

lemma gradR_normalProjection (S : HorizonShell4) {X : E4} (hX : X ∈ S.U_shell) :
    S.gradR (S.normalProjection X) = S.gradR X := by
  have h := S.gradR_normalRay (S.normalProjection_mem hX) (S.r_bounds X hX)
  rw [S.normalProjection_ray hX] at h
  exact h.symm

lemma normalProjection_normalRay (S : HorizonShell4) {q : E4} (hq : q ∈ S.crossSection)
    {r : ℝ} (hr : |r| < S.r₀) : S.normalProjection (S.normalRay r q) = q := by
  unfold normalProjection
  rw [S.normalRay_radius hq hr, S.gradR_normalRay hq hr]
  unfold normalRay
  abel

lemma normalProjection_section (S : HorizonShell4) {q : E4} (hq : q ∈ S.crossSection) :
    S.normalProjection q = q := by
  unfold normalProjection
  rw [hq.2, zero_smul, sub_zero]

/-- The actual directional radial derivative uses the coordinate basis
and equals the Fréchet derivative in the geometric radial direction. -/
lemma radialDeriv_eq_fderiv (S : HorizonShell4) (f : E → ℝ) (x : E) :
    S.radialDeriv f x = fderiv ℝ f x (S.radialDir x) := by
  have hsum : (∑ i : I, S.radialDir x i • e i) = S.radialDir x := by
    funext j; simp [e, Pi.single_apply, Finset.sum_apply]
  calc
    S.radialDeriv f x = ∑ i : I, S.radialDir x i * fderiv ℝ f x (e i) := rfl
    _ = fderiv ℝ f x (∑ i : I, S.radialDir x i • e i) := by
      simp only [map_sum, map_smul, smul_eq_mul]
    _ = _ := by rw [hsum]

/-- The radial field is smooth on the full specified open collar. -/
lemma radialDir_contDiffOn (S : HorizonShell4) (ε : ℝ) :
    ContDiffOn ℝ ∞ S.radialDir (S.collar ε) := by
  have h := S.gradR_contDiffOn.comp contDiff_proj4.contDiffOn
    (show MapsTo proj4 (S.collar ε) S.U_shell from fun _ hx => hx.1)
  exact contDiff_embed4.comp_contDiffOn (contDiffOn_const.prodMk h)

end HorizonShell4

end TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
