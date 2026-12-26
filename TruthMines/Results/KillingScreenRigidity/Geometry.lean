module

public import TruthMines.Results.KillingScreenRigidity.Uniform
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

@[expose] public section

noncomputable section
open Filter Set Real
open scoped ContDiff Topology
open TruthMines.Results.SmoothExtremalKerrUniqueness

namespace TruthMines.Results.KillingScreenRigidity

open TruthMines.Results.StationaryPrehorizonClosure (along ex ey along_smooth along_comm along_eq along_zero)

/-! # Disk geometry in the original spacetime chart -/

def X (g : Sym2Field4) (T : VecField4) (d : Surface) (q : Plane) :=
  killingNorm4 T g (curve d q)

def L (g : Sym2Field4) (T : VecField4) (d : Surface) (q : Plane) :=
  pairing g T d q.1 q.2

def scale (g : Sym2Field4) (d : Surface) (q : Plane) := width g d q.1 q.2

def B (g : Sym2Field4) (T : VecField4) (d : Surface) (q : Plane) :=
  wedge (jacobian (flat g T) (curve d q)) (V d q) (W d q)

structure DiskPoint (g : Sym2Field4) (T : VecField4) (U : Set Vec4)
    (d : Surface) (q : Plane) : Prop extends Data g T U where
  smooth : ContDiffAt ℝ ∞ d (arg q)
  mem : curve d q ∈ U
  vv : quadForm4 (g (curve d q)) (V d q) = 1
  ww : 0 < quadForm4 (g (curve d q)) (W d q)
  vw : bilinForm4 (g (curve d q)) (V d q) (W d q) = 0
  tv : bilinForm4 (g (curve d q)) (T (curve d q)) (V d q) = 0

structure Centered (g : Sym2Field4) (T : VecField4) (U : Set Vec4)
    (d : Surface) : Prop extends Data g T U where
  nonzero : T (d 0) ≠ 0
  null : killingNorm4 T g (d 0) = 0
  screen : ScreenDisk g T U d

variable {g : Sym2Field4} {T : VecField4} {d : Surface} {U : Set Vec4} {q : Plane}

theorem smooth_pair {M : Plane → Mat} {u v : Surface}
    (hm : ∀ i j, ContDiffAt ℝ ∞ (fun x => M x i j) q)
    (hu : ContDiffAt ℝ ∞ u q) (hv : ContDiffAt ℝ ∞ v q) :
    ContDiffAt ℝ ∞ (fun x => bilinForm4 (M x) (u x) (v x)) q := by
  unfold bilinForm4
  exact ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ =>
    ((coord hu i).mul (hm i j)).mul (coord hv j)

namespace DiskPoint

variable (h : DiskPoint g T U d q)
include h

theorem smooth_T : ContDiffAt ℝ ∞ (T ∘ curve d) q :=
  (contDiffAt_pi.mpr (h.field h.mem)).comp q (smooth_curve h.smooth)

theorem smooth_g (i j : Idx) :
    ContDiffAt ℝ ∞ (fun x => g (curve d x) i j) q :=
  (h.metric h.mem i j).comp q (smooth_curve h.smooth)

theorem smooth_α : ContDiffAt ℝ ∞ (flat g T) (curve d q) :=
  contDiffAt_pi.mpr (h.smooth_flat h.mem)

theorem smooth_ξ : ContDiffAt ℝ ∞ (twist g T) (curve d q) :=
  contDiffAt_pi.mpr (h.smooth_twist h.mem)

theorem smooth_X : ContDiffAt ℝ ∞ (X g T d) q :=
  (h.smooth_norm h.mem).comp q (smooth_curve h.smooth)

theorem smooth_L : ContDiffAt ℝ ∞ (L g T d) q :=
  smooth_pair (M := g ∘ curve d) h.smooth_g h.smooth_T (smooth_W h.smooth)

theorem positive_scale : 0 < scale g d q := Real.sqrt_pos.mpr h.ww

theorem scale_sq : scale g d q ^ 2 = quadForm4 (g (curve d q)) (W d q) :=
  Real.sq_sqrt h.ww.le

theorem smooth_scale : ContDiffAt ℝ ∞ (scale g d) q :=
  (smooth_pair (M := g ∘ curve d) h.smooth_g (smooth_W h.smooth)
    (smooth_W h.smooth)).sqrt h.ww.ne'

theorem jac (i j : Idx) :
    ContDiffAt ℝ ∞ (fun x => jacobian (flat g T) (curve d x) i j) q :=
  (h.smooth_jac h.mem i j).comp q (smooth_curve h.smooth)

theorem smooth_wedge {u v : Surface} (hu : ContDiffAt ℝ ∞ u q) (hv : ContDiffAt ℝ ∞ v q) :
    ContDiffAt ℝ ∞ (fun x => wedge (jacobian (flat g T) (curve d x)) (u x) (v x)) q :=
  (smooth_pair (M := jacobian (flat g T) ∘ curve d) h.jac hu hv).sub
    (smooth_pair (M := jacobian (flat g T) ∘ curve d) h.jac hv hu)

theorem smooth_B : ContDiffAt ℝ ∞ (B g T d) q :=
  h.smooth_wedge (smooth_V h.smooth) (smooth_W h.smooth)

theorem flat_V : compV d (flat g T) q = 0 := by
  rw [compV, flat, eval_lower, sym_pair (h.sym h.mem), h.tv]

theorem flat_W : compW d (flat g T) q = L g T d q := by
  rw [compW, flat, eval_lower, sym_pair (h.sym h.mem)]
  rfl

theorem X_deriv : along ex (X g T d) q =
    wedge (jacobian (flat g T) (curve d q)) (V d q) (T (curve d q)) := by
  change fderiv ℝ (killingNorm4 T g ∘ curve d) q ex = _
  rw [fderiv_comp q ((h.smooth_norm h.mem).differentiableAt (by simp))
    ((smooth_curve h.smooth).differentiableAt (by simp)), ContinuousLinearMap.comp_apply,
    h.norm_deriv h.mem]
  exact congrArg (fun v => wedge _ v _) (dx_curve h.smooth)

omit h in
theorem B_eq (hn : ∀ᶠ y in 𝓝 q, DiskPoint g T U d y) (hr : 0 < q.1) :
    B g T d q = along ex (L g T d) q + L g T d q / q.1 := by
  have hp := hn.self_of_nhds
  have he := polar_curl (hn.mono fun _ h => h.smooth) hp.smooth_α
  have hw : (fun y => y.1 * compW d (flat g T) y) =ᶠ[𝓝 q]
      (fun y => y.1 * L g T d y) :=
    hn.mono fun _ h => congrArg (_ * ·) h.flat_W
  rw [along_eq hw, along_zero (hn.mono fun _ h => h.flat_V),
    sub_zero, radial_product hp.smooth_L] at he
  apply mul_left_cancel₀ hr.ne'
  rw [B, ← he, mul_add, mul_div_cancel₀ _ hr.ne', add_comm]

omit h in
theorem d_twist (hn : ∀ᶠ y in 𝓝 q, DiskPoint g T U d y) :
    along ex (fun y => y.1 * compW d (twist g T) y) q =
      along ey (compV d (twist g T)) q := by
  have hp := hn.self_of_nhds
  have he := polar_curl (hn.mono fun _ h => h.smooth) hp.smooth_ξ
  rw [hp.closed hp.mem, mul_zero] at he
  exact sub_eq_zero.mp he

end DiskPoint

namespace Centered

variable (h : Centered g T U d)
include h

theorem near : ∀ᶠ r in 𝓝 (0 : ℝ), ∀ θ, DiskPoint g T U d (r,θ) := by
  filter_upwards [arg_small h.screen.1, h.screen.2] with r hs hr θ
  obtain ⟨hm,hv,hw,hvw,ht⟩ := hr θ
  exact ⟨h.toData, hs θ, hm, hv, hw, hvw, ht⟩

theorem regular :
    ∀ᶠ r in 𝓝 (0 : ℝ), ∀ θ : ℝ, ∀ᶠ y in 𝓝 (r,θ), DiskPoint g T U d y := by
  filter_upwards [h.near.eventually_nhds] with r hr θ
  have hf : Tendsto Prod.fst (𝓝 ((r,θ) : Plane)) (𝓝 r) := continuousAt_fst
  exact (hf.eventually hr).mono fun y hy => hy y.2

theorem center (θ : ℝ) : DiskPoint g T U d (0,θ) := h.near.self_of_nhds θ

theorem mem : d 0 ∈ U := by simpa [curve,point] using (h.center 0).mem

theorem transverse : ∃ Z, 0 < bilinForm4 (g (d 0)) (T (d 0)) Z := by
  let Z := lower (g (d 0)) (T (d 0))
  have hz : Z ≠ 0 := by
    intro he
    apply h.nonzero
    apply Matrix.mulVec_injective_of_det_ne_zero (h.vacuum.lorentzian _ h.mem).det_neg.ne
    rw [Matrix.mulVec_zero]
    exact he
  refine ⟨Z, ?_⟩
  rw [sym_pair (h.sym h.mem), ← eval_lower]
  refine lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg (Z i)) ?_
  intro he
  apply hz
  funext i
  exact mul_self_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
    (fun j _ => mul_self_nonneg (Z j))).mp he.symm i (Finset.mem_univ _))

theorem initial (θ : ℝ) : L g T d (0,θ) = 0 ∧ X g T d (0,θ) = 0 := by
  constructor
  · simpa [curve,point,L,pairing,angular,V,radial,tangent_eq] using
      (h.center (θ + π / 2)).tv
  · simpa [X,curve,point] using h.null

theorem angular_smooth : SmoothNear (compW d (twist g T)) :=
  h.near.mono fun _ hr θ => smooth_compW (hr θ).smooth (hr θ).smooth_ξ

theorem twist_average :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), mean (compW d (twist g T)) r = 0 :=
  closed_mean h.angular_smooth
    (h.near.mono fun _ hr θ => smooth_compV (hr θ).smooth (hr θ).smooth_ξ)
    (seam d (twist g T)) (h.regular.mono fun _ hr θ => DiskPoint.d_twist (hr θ))

end Centered

end TruthMines.Results.KillingScreenRigidity
end
