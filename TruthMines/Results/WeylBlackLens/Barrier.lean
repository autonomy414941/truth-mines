module

public import TruthMines.Results.WeylBlackLens.Meridian
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A twice continuously differentiable convex cutoff for the comparison principle
-/

@[expose] public section

namespace TruthMines.Results.WeylBlackLens

noncomputable section

open Set Filter Topology
open scoped Matrix Matrix.Norms.Frobenius
open Matrix
open TruthMines.Results.VacuumLens

section

open TruthMines.Core.Geometry.Lorentzian.Ernst (directional directional_add_real
  directional_sub_real directional_mul_real directional_congr directional_contDiffAt
  weightedLaplacian weightedDivergence)
open TruthMines.Core.Geometry.Lorentzian.Ernst.Prolate

namespace Sphere

variable {p : Plane} {b : ℝ}

/-- Positive-part powers of degree at least two have no jump
in the derivative across the interface. -/
private theorem rate_pos_pow (n : ℕ) (x : ℝ) :
    HasDerivAt (fun t : ℝ => (max t 0)^(n+2))
      (((n:ℝ)+2) * (max x 0)^(n+1)) x := by
  have hr : HasDerivAt (fun t : ℝ => t^(n+2)) (((n:ℝ)+2)*x^(n+1)) x := by
    simpa [Nat.cast_add] using! (hasDerivAt_id' x).pow (n+2)
  rcases lt_trichotomy x 0 with hx|rfl|hx
  · rw [max_eq_right hx.le,zero_pow (by omega),mul_zero]
    refine (hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [gt_mem_nhds hx] with y hy
    rw [max_eq_right hy.le,zero_pow (by omega)]
  · have hl : HasDerivWithinAt (fun t : ℝ => (max t 0)^(n+2)) 0 (Iic 0) 0 := by
      apply (hasDerivAt_const (0:ℝ) (0:ℝ)).hasDerivWithinAt.congr
      · intro y hy
        rw [max_eq_right hy,zero_pow (by omega)]
      · simp
    have hh : HasDerivWithinAt (fun t : ℝ => (max t 0)^(n+2)) 0 (Ici 0) 0 := by
      rw [zero_pow (by omega : n+1 ≠ 0),mul_zero] at hr
      exact hr.hasDerivWithinAt.congr (fun y hy => by rw [max_eq_left hy]) (by simp)
    have hu := hl.union hh
    simpa only [Iic_union_Ici,hasDerivWithinAt_univ,max_self,zero_pow (by omega : n+1 ≠ 0),
      mul_zero] using hu
  · rw [max_eq_left hx.le]
    refine hr.congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds hx] with y hy
    rw [max_eq_left hy.le]

def cube (x : ℝ) := max x 0 ^ 3

def slopeCube (x : ℝ) := 3 * max x 0 ^ 2

theorem cube_rate (x : ℝ) : HasDerivAt cube (slopeCube x) x := by
  simpa [cube,slopeCube,show (1:ℝ)+2=3 by norm_num] using! rate_pos_pow 1 x

theorem slopeCube_rate (x : ℝ) : HasDerivAt slopeCube (6*max x 0) x := by
  convert! (rate_pos_pow 0 x).const_mul 3 using 1
  simp
  ring

theorem cube_C2 : ContDiff ℝ 2 cube := by
  refine (contDiff_succ_iff_deriv (n := 1)).mpr ⟨fun x => (cube_rate x).differentiableAt,
    by simp,?_⟩
  rw [show deriv cube = slopeCube from funext (fun x => (cube_rate x).deriv)]
  refine (contDiff_succ_iff_deriv (n := 0)).mpr
    ⟨fun x => (slopeCube_rate x).differentiableAt,by simp,?_⟩
  rw [show deriv slopeCube = (fun x => 6*max x 0) from funext (fun x => (slopeCube_rate x).deriv),
    contDiff_zero]
  fun_prop

private theorem chain {f : Plane → ℝ} {g : ℝ → ℝ} {x : ℝ}
    (hd : DifferentiableAt ℝ f p) (hg : HasDerivAt g x (f p)) (v : Plane) :
    directional v (g ∘ f) p = x * directional v f p := by
  rw [directional,(hg.comp_hasFDerivAt p hd.hasFDerivAt).fderiv]
  rfl

private theorem gain {f : Plane → ℝ} (hs : ContDiffAt ℝ 2 f p)
    (hp : p ∈ domain 0) (i : Fin 2) :
    slopeCube (f p) * directional (directions i)
      (fun q => weights 0 i q * directional (directions i) f q) p ≤
    directional (directions i) (fun q => weights 0 i q *
      directional (directions i) (cube ∘ f) q) p := by
  let v := directions i
  have he : (fun q => weights 0 i q * directional v (cube ∘ f) q) =ᶠ[𝓝 p]
      fun q => (slopeCube ∘ f) q * (weights 0 i q * directional v f q) := by
    filter_upwards [hs.eventually (by simp)] with q hq
    rw [chain (hq.differentiableAt (by simp)) (cube_rate _)]
    simp only [Function.comp_apply]
    ring
  have hw : 0 ≤ weights 0 i p := by
    fin_cases i
    · exact (radialWeight_pos le_rfl hp).le
    · exact (polarWeight_pos hp).le
  have hd := hs.differentiableAt (by simp)
  have h₁ := (slopeCube_rate (f p)).differentiableAt.comp p hd
  have h₂ := (directional_contDiffAt (n := 1) v hs).differentiableAt (by simp)
  rw [directional_congr v he,directional_mul_real v h₁ ((differentiableAt_weight 0 i p).fun_mul h₂),
    chain hd (slopeCube_rate _)]
  apply le_add_of_nonneg_left
  have ht := mul_nonneg (mul_nonneg (show 0 ≤ (6:ℝ) by norm_num) (le_max_right (f p) 0))
    (mul_nonneg hw (sq_nonneg (directional v f p)))
  convert ht using 1
  ring

theorem cube_laplacian {f : Plane → ℝ} (hs : ContDiffAt ℝ 2 f p)
    (hp : p ∈ domain 0) (h : 0 ≤ weightedLaplacian directions (weights 0) f p) :
    0 ≤ weightedLaplacian directions (weights 0) (cube ∘ f) p := by
  have hd : 0 ≤ slopeCube (f p) := mul_nonneg (by norm_num) (sq_nonneg _)
  refine (mul_nonneg hd h).trans ?_
  unfold weightedLaplacian weightedDivergence
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => gain hs hp i

end Sphere

end

/-! ## A harmonic comparison outside a neighborhood of the horizon -/

open TruthMines.Core.Geometry.Lorentzian.Ernst (directional directional_add_real
  directional_sub_real directional_mul_real directional_congr directional_contDiffAt
  weightedLaplacian weightedDivergence)
open TruthMines.Core.Geometry.Lorentzian.Ernst.Prolate

namespace Sphere

variable {p : Plane} {b : ℝ}

variable {a : ℝ} {f : Plane → ℝ}

def kernel (p : Plane) := (p.1)⁻¹

def excess (f : Plane → ℝ) (a : ℝ) (p : Plane) := f p + a/2 * kernel p + (-1)

def barrier (f : Plane → ℝ) (a : ℝ) (p : Plane) :=
  if a < p.1 then cube (excess f a p) else 0

theorem kernel_C2 (hp : p ∈ domain 0) : ContDiffAt ℝ 2 kernel p :=
  contDiffAt_fst.inv (ne_of_gt hp.1)

theorem kernel_rate (hp : p ∈ domain 0) (i : Fin 2) :
    weights 0 i p * directional (directions i) kernel p = if i = 0 then -1 else 0 := by
  have hr : 0 < p.1 := hp.1
  unfold kernel
  rw [directional,Weyl.inv_rate differentiableAt_fst hr.ne',fderiv_fst]
  by_cases hi : i = 0
  · simp [weights,hi,directions,radialWeight,radial]
    field_simp
  · simp [weights,hi,directions,polar]

theorem kernel_harmonic (hp : p ∈ domain 0) :
    weightedLaplacian directions (weights 0) kernel p = 0 := by
  unfold weightedLaplacian weightedDivergence
  refine Finset.sum_eq_zero fun i _ => ?_
  have he : (fun q => weights 0 i q • directional (directions i) kernel q) =ᶠ[𝓝 p]
      fun _ => if i = 0 then (-1:ℝ) else 0 :=
    ((isOpen_domain 0).eventually_mem hp).mono fun _ hq => kernel_rate hq i
  rw [directional_congr _ he]
  simp [directional]

private theorem laplace_congr {g : Plane → ℝ} (he : f =ᶠ[𝓝 p] g) :
    weightedLaplacian directions (weights 0) f p =
      weightedLaplacian directions (weights 0) g p := by
  unfold weightedLaplacian weightedDivergence
  refine Finset.sum_congr rfl fun i _ => directional_congr _ ?_
  filter_upwards [eventually_eventually_nhds.mpr he] with q hq
  rw [directional_congr _ hq]

theorem tail_bound (ha : 0 < a) (hq : a < p.1) : a/2 * kernel p ≤ 1/2 := by
  rw [kernel,← div_eq_mul_inv,div_le_iff₀ (ha.trans hq)]
  linarith

theorem barrier_regular (ha : 0 < a)
    (hsmall : ∀ q ∈ domain 0, q.1 < 2*a → f q ≤ 1/2)
    (hp : p ∈ domain 0) (hs : ContDiffAt ℝ 2 f p)
    (hsub : 0 ≤ weightedLaplacian directions (weights 0) f p) :
    ContDiffAt ℝ 2 (barrier f a) p ∧ 0 ≤ weightedLaplacian directions (weights 0) (barrier f a) p := by
  by_cases h : a < p.1
  · have he : barrier f a =ᶠ[𝓝 p] cube ∘ excess f a := by
      filter_upwards [continuous_fst.continuousAt.eventually (lt_mem_nhds h)] with q hq
      exact ite_eq_left hq
    have hd : ContDiffAt ℝ 2 (excess f a) p :=
      (hs.add (contDiffAt_const.mul (kernel_C2 hp))).add contDiffAt_const
    refine ⟨(cube_C2.contDiffAt.comp p hd).congr_of_eventuallyEq he,?_⟩
    rw [laplace_congr he]
    apply cube_laplacian hd hp
    unfold excess
    rw [weightedLaplacian_affine directions (weights 0) hs (kernel_C2 hp)
      (fun i => differentiableAt_weight 0 i p),kernel_harmonic hp,mul_zero,add_zero]
    exact hsub
  · have hr : p.1 < 2*a := by linarith
    have he : barrier f a =ᶠ[𝓝 p] fun _ => 0 := by
      filter_upwards [(isOpen_domain 0).eventually_mem hp,
        continuous_fst.continuousAt.eventually (gt_mem_nhds hr)] with q hq ht
      simp only [barrier]
      split
      · rename_i hn
        have hle : excess f a q ≤ 0 := by
          unfold excess
          linarith [hsmall q hq ht,tail_bound ha hn]
        simp [cube,max_eq_right hle]
      · rfl
    refine ⟨contDiffAt_const.congr_of_eventuallyEq he,?_⟩
    rw [laplace_congr he]
    simp [weightedLaplacian,weightedDivergence,directional]

end Sphere

end

end TruthMines.Results.WeylBlackLens
