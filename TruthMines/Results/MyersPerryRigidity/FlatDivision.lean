module
public import TruthMines.Results.MyersPerryRigidity.NormalRays
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Smooth division of flat fields by all natural powers of the
signed affine parameter. Integrate along the actual normal rays. -/

@[expose] public noncomputable section
open TruthMines.Results.FiveDimDegenerateHawkingRigidity
open TruthMines.Results.FiveDimDegenerateHawkingRigidity.IKFive
open scoped ContDiff
open Set
namespace TruthMines.Results.MyersPerryRigidity


open Matrix
open TruthMines.Core.Geometry.Lorentzian
open Filter Topology
open UnadaptedReslicing MeasureTheory
namespace Multiplier

namespace NormalRays

variable {V H : Set Vec5} {s u : Scalar} {L : VecField5} {m : Sym2Field5}

theorem flat_along (h : Patch m V) (hi : H ⊆ V) (hl : ContDiffOn ℝ ∞ L V)
    (hu : AmbientFlat5 V H u) : AmbientFlat5 V H (along L u) :=
  AmbientFlat5.sum h.ho hi Finset.univ
    (f := fun i x => L x i * pderiv5 i u x)
    fun i _ => AmbientFlat5.mul_left h.ho hi (smoothComponent5 hl i) (hu.pderiv h.ho i)

theorem initial_moment (P : NormalRays V H s L) (h : Patch m V)
    (hl : ContDiffOn ℝ ∞ L V) (hu : ContDiffOn ℝ ∞ u V)
    (hz : ∀ y ∈ H, u y = 0) {x : Vec5} (hx : x ∈ V) :
    u x = s x * P.moment 0 (along L u) x := by
  have hc : ContinuousOn (fun t => s x * along L u (P.path (x,t))) (uIcc (0:ℝ) 1) := by
    rw [uIcc_of_le zero_le_one]
    exact continuousOn_const.mul ((Transport.cd_along h hl hu).continuousOn.comp
      (P.continuous_path hx) (P.within hx))
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => u (P.path (x,t)))
    (fun t ht => P.along_path h hu hx (by simpa [uIcc_of_le zero_le_one] using ht))
    hc.intervalIntegrable
  simpa only [P.terminal x hx,hz _ (P.initial x hx),sub_zero,moment,pow_zero,one_mul,
    intervalIntegral.integral_const_mul] using he.symm

/-- Integrate the derivative of (1-t)^(n+1) u(P(x,t)). Both endpoint
terms vanish. There is no loss of tangential derivatives. -/
theorem next_moment (P : NormalRays V H s L) (h : Patch m V)
    (hl : ContDiffOn ℝ ∞ L V) (hu : AmbientFlat5 V H u) {x : Vec5} (hx : x ∈ V)
    (n : ℕ) :
    s x * P.moment (n+1) (along L u) x = ((n:ℝ)+1) * P.moment n u x := by
  let A := fun t : ℝ => (1-t)^(n+1) * along L u (P.path (x,t))
  let B := fun t : ℝ => (1-t)^n * u (P.path (x,t))
  have ha : ContinuousOn (fun t => s x * A t) (uIcc (0:ℝ) 1) := by
    rw [uIcc_of_le zero_le_one]
    exact continuousOn_const.mul (((continuousOn_const.sub continuousOn_id).pow _).mul
      ((Transport.cd_along h hl hu.1).continuousOn.comp (P.continuous_path hx) (P.within hx)))
  have hb : ContinuousOn (fun t => ((n:ℝ)+1) * B t) (uIcc (0:ℝ) 1) := by
    rw [uIcc_of_le zero_le_one]
    exact continuousOn_const.mul (((continuousOn_const.sub continuousOn_id).pow _).mul
      (hu.1.continuousOn.comp (P.continuous_path hx) (P.within hx)))
  have hd (t : ℝ) (ht : t ∈ uIcc (0:ℝ) 1) :
      HasDerivAt (fun t => (1-t)^(n+1) * u (P.path (x,t)))
        (s x * A t - ((n:ℝ)+1) * B t) t := by
    rw [uIcc_of_le zero_le_one] at ht
    have h₀ := (((hasDerivAt_id' t).const_sub (1:ℝ)).pow (n+1)).mul
      (P.along_path h hu.1 hx ht)
    apply h₀.congr_deriv
    simp only [A,B,Pi.pow_apply,Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel]
    ring
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (ha.sub hb).intervalIntegrable
  have hz : u (P.path (x,0)) = 0 := hu.2 _ (P.initial x hx) []
  rw [intervalIntegral.integral_sub ha.intervalIntegrable hb.intervalIntegrable,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,hz] at he
  simp only [sub_self,zero_pow (Nat.succ_ne_zero _),zero_mul,mul_zero,sub_zero] at he
  exact sub_eq_zero.mp he

theorem moment_divisible (P : NormalRays V H s L) (h : Patch m V) (hi : H ⊆ V)
    (hl : ContDiffOn ℝ ∞ L V) (hu : AmbientFlat5 V H u) (n j : ℕ) :
    ∃ q : Scalar, ContDiffOn ℝ ∞ q V ∧
      ∀ x ∈ V, P.moment n u x = s x ^ j * q x := by
  induction j generalizing u n with
  | zero => exact ⟨_,P.smooth_moment n hu.1,fun _ _ => by simp⟩
  | succ j ih =>
    obtain ⟨q,hq,he⟩ := ih (flat_along h hi hl hu) (n+1)
    refine ⟨_,hq.div_const ((n:ℝ)+1),fun x hx => ?_⟩
    have hd := P.next_moment h hl hu hx n
    rw [he x hx] at hd
    rw [pow_succ,← mul_div_assoc,eq_div_iff (by positivity)]
    linarith only [hd]

/-- Smooth signed quotient by every natural power. -/
theorem powers (P : NormalRays V H s L) (h : Patch m V) (hi : H ⊆ V)
    (hl : ContDiffOn ℝ ∞ L V) (hu : AmbientFlat5 V H u)
    (n : ℕ) : HasPower V V s n u := by
  cases n with
  | zero => simpa using (HasPower.smooth (U := V) (s := s) hu.1)
  | succ n =>
    obtain ⟨q,hq,he⟩ := P.moment_divisible h hi hl (flat_along h hi hl hu) 0 n
    refine ⟨q,hq,fun x hx => ?_⟩
    rw [P.initial_moment h hl hu.1 (fun y hy => hu.2 y hy []) hx,he x hx]
    dsimp only
    rw [zpow_natCast,pow_succ]
    ring

end NormalRays

end Multiplier

end TruthMines.Results.MyersPerryRigidity
