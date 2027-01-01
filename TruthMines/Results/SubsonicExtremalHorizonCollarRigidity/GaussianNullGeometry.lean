/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.ShellAndSymmetry
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Nondegeneracy and stationary radial geometry from Gaussian-null data

The section positivity and the genuine Gaussian-null metric identity in
the frozen specification imply nondegeneracy on the collar. In
particular the stationary action preserves the actual radial vector as
the unique metric dual of the time covector; this is not an additional
equivariance assumption on the ambient rotation.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open Filter Finset Set Matrix
open scoped ContDiff Topology

namespace TruthMines.Results.SubsonicExtremalHorizonCollarRigidity

lemma form_eq_dotProduct (m : Matrix I I ℝ) (u v : E) :
    form m u v = u ⬝ᵥ (m *ᵥ v) := by
  simp only [form, dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

lemma form_symm {m : Matrix I I ℝ} (hm : m.IsSymm) (u v : E) :
    form m u v = form m v u := by
  rw [form_eq_dotProduct, form_eq_dotProduct]
  exact hm.dotProduct_mulVec_comm

lemma form_add_left (m : Matrix I I ℝ) (u v w : E) :
    form m (u + v) w = form m u w + form m v w := by
  simp only [form_eq_dotProduct, add_dotProduct]

lemma form_sub_left (m : Matrix I I ℝ) (u v w : E) :
    form m (u - v) w = form m u w - form m v w := by
  simp only [form_eq_dotProduct, sub_dotProduct]

lemma form_smul_left (m : Matrix I I ℝ) (a : ℝ) (u v : E) :
    form m (a • u) v = a * form m u v := by
  simp only [form_eq_dotProduct, smul_dotProduct, smul_eq_mul]

@[simp] lemma embed4_zero_zero : embed4 0 (0 : E4) = 0 := by
  funext i; exact Fin.cases rfl (fun _ => rfl) i

lemma embed4_zero_add (u v : E4) : embed4 0 (u + v) = embed4 0 u + embed4 0 v := by
  funext i
  refine Fin.cases ?_ (fun a => ?_) i
  · simp
  · rfl

lemma embed4_zero_smul (a : ℝ) (u : E4) : embed4 0 (a • u) = a • embed4 0 u := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp
  · rfl

lemma dot4_eq_dotProduct (u v : E4) : dot4 u v = u ⬝ᵥ v := rfl

/-- The metric dual pairing has no kernel. A vector in its kernel has
zero time component by the Gaussian-null identity, and its spatial
orthogonal-to-normal part must vanish by section positivity. The
remaining radial component is detected by the time basis vector. -/
theorem collar_form_nondegenerate_base
    {S : HorizonShell4} {Ω : ℝ} {g : MetricField}
    (hg : GaussianNullVacuumData4 S Ω g) {x : E}
    (hx : x ∈ S.collar S.r₀) {u : E}
    (hu : ∀ v : E, form (g x) u v = 0) : u = 0 := by
  let n := S.gradR (proj4 x)
  let c := dot4 n (proj4 u)
  let w := proj4 u - c • n
  have hn : dot4 n n = 1 := S.eikonal _ hx.1
  have hu0 : u 0 = 0 := by
    rw [← hg.gaussian_null x hx u, form_symm (hg.symmetric x hx)]
    exact hu _
  have hw_orth : dot4 n w = 0 := by
    unfold w
    rw [dot4_eq_dotProduct, dotProduct_sub, dotProduct_smul, smul_eq_mul,
      ← dot4_eq_dotProduct, ← dot4_eq_dotProduct, hn, mul_one]
    exact sub_self c
  have hsum : c • n + w = proj4 u := by
    dsimp only [w]; abel
  have hdecomp : u = c • S.radialDir x + embed4 0 w := by
    change u = c • embed4 0 n + embed4 0 w
    rw [← embed4_zero_smul, ← embed4_zero_add, hsum, ← hu0, embed4_proj4]
  have hw_null : form (g x) (embed4 0 w) (embed4 0 w) = 0 := by
    have h := hu (embed4 0 w)
    rw [hdecomp, form_add_left, form_smul_left, hg.gaussian_null x hx,
      embed4_zero_coord, mul_zero, zero_add] at h
    exact h
  have hw : w = 0 := by
    by_contra hne
    exact (ne_of_gt (hg.section_spacelike x hx w hw_orth hne)) hw_null
  have hc : c = 0 := by
    have h := hu (e 0)
    rw [hdecomp, hw, embed4_zero_zero, add_zero, form_smul_left,
      hg.gaussian_null x hx] at h
    simpa [e] using h
  rw [hdecomp, hw, hc, embed4_zero_zero, zero_smul, zero_add]

theorem collar_det_ne_zero_base
    {S : HorizonShell4} {Ω : ℝ} {g : MetricField}
    (hg : GaussianNullVacuumData4 S Ω g) {x : E}
    (hx : x ∈ S.collar S.r₀) : (g x).det ≠ 0 := by
  rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det]
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro u v h
  have he : (g x) *ᵥ (u - v) = 0 := by
    rw [Matrix.mulVec_sub, h, sub_self]
  apply sub_eq_zero.mp
  apply collar_form_nondegenerate_base hg hx
  intro w
  rw [form_symm (hg.symmetric x hx), form_eq_dotProduct, he, dotProduct_zero]

namespace HorizonShell4

lemma stationaryFlow_zero (S : HorizonShell4) (Ω : ℝ) {x : E}
    (hx : proj4 x ∈ S.U_shell) : S.stationaryFlow Ω 0 x = x := by
  unfold stationaryFlow
  rw [zero_mul, S.rot_zero _ hx, add_zero, embed4_proj4]

lemma stationaryFlow_add (S : HorizonShell4) (Ω a b : ℝ) {x : E}
    (hx : proj4 x ∈ S.U_shell) :
    S.stationaryFlow Ω a (S.stationaryFlow Ω b x) = S.stationaryFlow Ω (a + b) x := by
  unfold stationaryFlow
  rw [embed4_zero_coord, proj4_embed4, ← S.rot_add _ _ _ hx, add_mul]
  congr 1
  ring

lemma stationaryFlow_fderiv_time (S : HorizonShell4) (Ω s ε : ℝ) {x : E}
    (hx : x ∈ S.collar ε) (u : E) :
    fderiv ℝ (S.stationaryFlow Ω s) x u 0 = u 0 := by
  let p : E →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  have hT : DifferentiableAt ℝ (S.stationaryFlow Ω s) x :=
    ((S.contDiffOn_stationaryFlow Ω s ε).contDiffAt
      ((S.collar_isOpen ε).mem_nhds hx)).differentiableAt (by simp)
  have h := (p.hasFDerivAt.comp x hT.hasFDerivAt).fderiv
  have he : (fun y : E => p (S.stationaryFlow Ω s y)) = fun y => p y + s := by
    funext y; rfl
  change fderiv ℝ (fun y => p (S.stationaryFlow Ω s y)) x =
    p.comp (fderiv ℝ (S.stationaryFlow Ω s) x) at h
  rw [he, (p.hasFDerivAt.add_const s).fderiv] at h
  exact (DFunLike.congr_fun h u).symm

/-- The differential of the actual stationary collar action is onto,
by differentiating its genuine inverse action. -/
lemma stationaryFlow_fderiv_surjective (S : HorizonShell4) (Ω s ε : ℝ)
    {x : E} (hx : x ∈ S.collar ε) :
    Function.Surjective (fderiv ℝ (S.stationaryFlow Ω s) x) := by
  let T := S.stationaryFlow Ω s
  let U := S.stationaryFlow Ω (-s)
  have hTx : T x ∈ S.collar ε := S.stationaryFlow_mapsTo Ω s ε hx
  have hfirst : U (T x) = x := by
    change S.stationaryFlow Ω (-s) (S.stationaryFlow Ω s x) = x
    rw [S.stationaryFlow_add Ω _ _ hx.1, neg_add_cancel, S.stationaryFlow_zero Ω hx.1]
  have hT : DifferentiableAt ℝ T x :=
    ((S.contDiffOn_stationaryFlow Ω s ε).contDiffAt
      ((S.collar_isOpen ε).mem_nhds hx)).differentiableAt (by simp)
  have hU : DifferentiableAt ℝ U (T x) :=
    ((S.contDiffOn_stationaryFlow Ω (-s) ε).contDiffAt
      ((S.collar_isOpen ε).mem_nhds hTx)).differentiableAt (by simp)
  have hT' : DifferentiableAt ℝ T (U (T x)) := by
    rw [hfirst]; exact hT
  have he : T ∘ U =ᶠ[𝓝 (T x)] id := by
    filter_upwards [(S.collar_isOpen ε).mem_nhds hTx] with y hy
    change S.stationaryFlow Ω s (S.stationaryFlow Ω (-s) y) = y
    rw [S.stationaryFlow_add Ω _ _ hy.1, add_neg_cancel, S.stationaryFlow_zero Ω hy.1]
  have h := (fderiv_comp (T x) hT' hU).symm.trans (he.fderiv_eq.trans (fderiv_id (𝕜 := ℝ)))
  rw [hfirst] at h
  intro w
  exact ⟨fderiv ℝ U (T x) w, DFunLike.congr_fun h w⟩

end HorizonShell4

/-- The stationary action sends the native Gaussian-null radial direction
to the radial direction at the image. This follows from its metric
isometry, time-covector preservation, and proved nondegeneracy. -/
theorem stationaryFlow_push_radial_base
    {S : HorizonShell4} {Ω : ℝ} {g : MetricField}
    (hg : GaussianNullVacuumData4 S Ω g) (s : ℝ)
    {x : E} (hx : x ∈ S.collar S.r₀) :
    fderiv ℝ (S.stationaryFlow Ω s) x (S.radialDir x) =
      S.radialDir (S.stationaryFlow Ω s x) := by
  let T := S.stationaryFlow Ω s
  have hTx : T x ∈ S.collar S.r₀ := S.stationaryFlow_mapsTo Ω s S.r₀ hx
  apply sub_eq_zero.mp
  apply collar_form_nondegenerate_base hg hTx
  intro v
  obtain ⟨u, rfl⟩ := S.stationaryFlow_fderiv_surjective Ω s S.r₀ hx v
  rw [form_sub_left, hg.stationary_isometry s x hx, hg.gaussian_null x hx,
    hg.gaussian_null (T x) hTx, S.stationaryFlow_fderiv_time Ω s S.r₀ hx u, sub_self]

theorem collar_form_nondegenerate
    {S : HorizonShell4} {Ω δ : ℝ} {g : MetricField} {Γ : E4 → ℝ} {k : E4 → E4}
    (hg : SubsonicExtremalCollarVacuum S Ω g Γ k δ) {x : E}
    (hx : x ∈ S.collar S.r₀) {u : E}
    (hu : ∀ v : E, form (g x) u v = 0) : u = 0 :=
  collar_form_nondegenerate_base hg.toGaussianNullVacuumData4 hx hu

theorem collar_det_ne_zero
    {S : HorizonShell4} {Ω δ : ℝ} {g : MetricField} {Γ : E4 → ℝ} {k : E4 → E4}
    (hg : SubsonicExtremalCollarVacuum S Ω g Γ k δ) {x : E}
    (hx : x ∈ S.collar S.r₀) : (g x).det ≠ 0 :=
  collar_det_ne_zero_base hg.toGaussianNullVacuumData4 hx

theorem stationaryFlow_push_radial
    {S : HorizonShell4} {Ω δ : ℝ} {g : MetricField} {Γ : E4 → ℝ} {k : E4 → E4}
    (hg : SubsonicExtremalCollarVacuum S Ω g Γ k δ) (s : ℝ)
    {x : E} (hx : x ∈ S.collar S.r₀) :
    fderiv ℝ (S.stationaryFlow Ω s) x (S.radialDir x) =
      S.radialDir (S.stationaryFlow Ω s x) :=
  stationaryFlow_push_radial_base hg.toGaussianNullVacuumData4 s hx

end TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
