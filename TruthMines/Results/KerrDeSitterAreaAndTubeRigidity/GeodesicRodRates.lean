module

public import TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.GeodesicSmooth
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Tactic

/-! # Uniform initial-velocity estimates along the physical axis

When the normalized twist difference vanishes, the geodesic is vertical
and the initial logarithmic velocity is precisely the change of log height.
On compact ranges of the positive height ratio, both velocity corrections
are Lipschitz in the normalized twist difference, including equal heights.
-/
@[expose] public section
noncomputable section
open Filter Set Real
open scoped Topology ContDiff
namespace TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.Routhian.Radial

@[simp] theorem bb_zero (x : ℝ) : bb x 0 = 0 := by simp [bb,qb]

theorem rr_zero {x : ℝ} (hx : 0<x) : rr x 0 = log x := by
  let k := kk x 0; let r := rr x 0
  have e : r^2+(0:ℝ)^2=k := by simpa only [bb_zero] using frame_energy hx 0
  let V := pathU 0 k r
  have hr (t : ℝ) : HasDerivAt (deriv V) 0 t := by
    have o := (path_ode e 0 0 t).1
    rw [(pathY_deriv e 0 0 t).deriv] at o
    simpa using o
  have d0 : deriv V 0 = r := by
    simpa [V,denRate,den] using (pathU_deriv e 0 0).deriv
  have ds (t : ℝ) : deriv V t = r := by
    rw [← d0]
    exact is_const_of_deriv_eq_zero (fun s => (hr s).differentiableAt) (fun s => (hr s).deriv) t 0
  have zero : V 0 = 0 := by simp [V,pathU,den]
  have one : V 1 = log x := by
    change 0-log (den (kk x 0) (rr x 0) 1) = log x
    rw [(frame_ends hx 0).1,one_div,log_inv]; ring
  let G := fun t : ℝ => V t-t*r
  have g (s : ℝ) : HasDerivAt G 0 s := by
    have d := (pathU_deriv e 0 s).differentiableAt.hasDerivAt
    change HasDerivAt V (deriv V s) s at d
    have z := d.sub ((hasDerivAt_id s).mul_const r)
    change HasDerivAt (V - fun y : ℝ => id y*r) 0 s
    simpa [ds] using z
  have h := is_const_of_deriv_eq_zero (fun s => (g s).differentiableAt) (fun s => (g s).deriv) 1 0
  change V 1-1*r = V 0-0*r at h
  rw [one,zero] at h; linarith

theorem velocity_bounds {lo hi B : ℝ} (hlo : 0<lo) (hB : 0≤B) :
    ∃ L : ℝ, 0≤L ∧ ∀ x∈Icc lo hi, ∀ y : ℝ, |y|≤B →
      |rr x y - log x| ≤ L*|y| ∧ |bb x y| ≤ L*|y| := by
  let C := Icc lo hi ×ˢ Icc (-B) B
  let F := fun p : ℝ×ℝ => (rr p.1 p.2,bb p.1 p.2)
  have hF : ContDiffOn ℝ 1 F C := by
    intro p i
    have h := frame_smooth (n:=1) (p:=p) contDiffAt_fst contDiffAt_snd (hlo.trans_le i.1.1)
    exact (h.2.1.prodMk h.2.2).contDiffWithinAt
  obtain ⟨L,hL⟩ := hF.exists_lipschitzOnWith (by norm_num) ((convex_Icc lo hi).prod (convex_Icc _ _))
    (isCompact_Icc.prod isCompact_Icc)
  refine ⟨L,L.coe_nonneg,?_⟩
  intro x ix y iy
  have a : (x,y)∈C := ⟨ix,abs_le.mp iy⟩
  have b : (x,0)∈C := ⟨ix,⟨by linarith,hB⟩⟩
  have h := hL.dist_le_mul (x,y) a (x,0) b
  simp only [F,Prod.dist_eq,rr_zero (hlo.trans_le ix.1),bb_zero,Real.dist_eq,
    sub_zero,sub_self,abs_zero,max_eq_right (abs_nonneg y)] at h
  exact max_le_iff.mp h

end TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.Routhian.Radial
