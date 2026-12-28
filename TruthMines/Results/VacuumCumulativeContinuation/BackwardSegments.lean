module

public import TruthMines.Results.VacuumCumulativeContinuation.RayDescent
public import TruthMines.Results.VacuumCumulativeContinuation.Radial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Euclidean comparison segments inside the shrinking chart -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumSimilarityRigidity
open TruthMines.Results.VacuumCumulativeContinuation.Atlas
namespace TruthMines.Results.VacuumCumulativeContinuation

open TruthMines.VacuumShrinkingEndContinuation
open TruthMines.VacuumTrappedSurfaces
open TruthMines.Results.VacuumCumulativeContinuation.Polar
variable {M : Type*} [TopologicalSpace M] {dev : VacuumDevelopment4 M}
  {R Λ t : ℝ} {Φ : V → M} {g : Sym2Field4} {p : V}

abbrev disk := Metric.closedBall (0 : Vec3) 1

def flight (g : Sym2Field4) (j : ℕ) (t : ℝ) (x y : Vec3) (s : ℝ) :=
  curv g j (t-s) (x+s • y)

structure Reach (R t r : ℝ) : Prop where
  tip : t < 0
  radius : 0 < r
  start : -R ≤ t-r

variable {r s : ℝ} {x y : Vec3}

theorem Reach.time (h : Reach R t r) (hs : s ∈ Icc 0 r) : t-s ∈ times R :=
  ⟨h.start.trans (sub_le_sub_left hs.2 _), (sub_le_self _ hs.1).trans_lt h.tip⟩

theorem Reach.present (h : Reach R t r) : t ∈ times R :=
  ⟨h.start.trans (sub_le_self _ h.radius.le),h.tip⟩

theorem in_segment (hs : 0 ≤ s) (hx : x ∈ ballAt t) (hy : y ∈ disk) :
    x + s • y ∈ ballAt (t-s) := by
  have hx' : ‖x‖ ≤ -t := by simpa using hx
  have hy' : ‖y‖ ≤ 1 := by simpa using hy
  rw [Metric.mem_closedBall,dist_zero_right]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hs]
  linarith only [hx',mul_le_of_le_one_right hs hy']

theorem point_affine (t s : ℝ) (x y : Vec3) :
    point (t-s) (x+s • y) = point t x + s • point (-1) y := by
  ext i
  rw [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
  cases i using Fin.cases with
  | zero => change t-s = t+s*(-1);ring
  | succ i => change (x+s • y) i = x i + s*y i; rfl

theorem point_cont : Continuous (fun z : ℝ × Vec3 => point z.1 z.2) := by
  simp_rw [point,mkSpacetimePt4_eq_basis_sum]
  exact (continuous_fst.smul continuous_const).add (continuous_finsetSum _ fun i _ =>
    ((EuclideanSpace.proj i : Vec3 →L[ℝ] ℝ).continuous.comp continuous_snd).smul continuous_const)

theorem path_deriv {F : V → ℝ} (h : DifferentiableAt ℝ F (point (t-s) (x+s • y))) :
    HasDerivAt (fun u : ℝ => F (point (t-u) (x+u • y)))
      (∑ i, point (-1) y i * pderivE4 i F (point (t-s) (x+s • y))) s := by
  let v := point (-1) y
  have hp : HasDerivAt (fun u => point (t-u) (x+u • y)) v s := by
    simp_rw [point_affine]
    simpa using ((hasDerivAt_id' s).smul_const v).const_add (point t x)
  have he : v = ∑ i : Idx, v i • basisE4 i := by
    ext i
    simp [basisE4,EuclideanSpace.single,Pi.single_apply]
  have ha := h.hasFDerivAt.comp_hasDerivAt (f := fun u => point (t-u) (x+u • y)) s hp
  rw [he,map_sum] at ha
  simpa only [map_smul,smul_eq_mul,pderivE4,v] using! ha

theorem direction_norm (hy : y ∈ disk) : (∑ i, point (-1) y i ^ 2) ≤ 2 := by
  rw [Fin.sum_univ_succ]
  change (-1:ℝ)^2 + ∑ i : J, y i^2 ≤ 2
  have hy' : ‖y‖ ≤ 1 := by simpa using hy
  rw [vec_sq]
  linarith only [pow_le_pow_left₀ (norm_nonneg _) hy' 2]

end TruthMines.Results.VacuumCumulativeContinuation
