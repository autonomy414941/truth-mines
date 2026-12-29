module
public import TruthMines.Results.MyersPerryRigidity.RadialGeometry
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Exact desingularization of the principal form at the horizon in fixed coordinates. -/

@[expose] public noncomputable section
open TruthMines.Results.FiveDimDegenerateHawkingRigidity
open TruthMines.Results.FiveDimDegenerateHawkingRigidity.IKFive
open scoped ContDiff
open Set
namespace TruthMines.Results.MyersPerryRigidity


open Matrix
open TruthMines.Core.Geometry.Lorentzian
open Filter Topology
namespace Multiplier.Horizon

variable {m : Sym2Field5} {U : Set Vec5} {x : Vec5} {s f : Scalar}

abbrev Triple := Vec5 × ℝ × ℝ

/-- Y has zero time component, a is the null coefficient times √s,
and b is the derivative of s along the test vector divided by √s. -/
def scaled (m : Sym2Field5) (s f : Scalar) (x : Vec5) (u : Triple) :=
  (f x * u.2.1)^2 - 2*(f x * u.2.1)*u.2.2 + 4*u.2.2^2 -
    2*u.2.1^2 * pair m s f x +
    f x * quadForm5 (m x) u.1 - 4*Real.sqrt (s x)*u.2.1*fderiv ℝ f x u.1 -
    4*quadForm5 (of (Hess m s x)) u.1

def constraint (s f : Scalar) (x : Vec5) (u : Triple) : Prop :=
  u.1 0 = 0 ∧ fderiv ℝ s x u.1 = Real.sqrt (s x) * (u.2.2 - f x * u.2.1)

def rebuild (m : Sym2Field5) (s : Scalar) (x : Vec5) (u : Triple) : Vec5 :=
  u.2.1 • vector m s x + Real.sqrt (s x) • u.1

theorem quad_sub (M : Matrix I I ℝ) (hs : M.IsSymm) (X Y : Vec5) (A : ℝ) :
    quadForm5 M (X - A • Y) = quadForm5 M X - 2*A*bilinForm5 M X Y + A^2 * quadForm5 M Y := by
  change form M (coords (X - A • Y)) (coords (X - A • Y)) = _
  rw [map_sub,map_smul,Ref.form_sub M hs]
  rfl

theorem hess_eval (m : Sym2Field5) (s v w : Scalar) (x : Vec5) :
    bilinForm5 (of (Hess m s x)) (vector m v x) (vector m w x) = hessPair m s v w x := by
  unfold bilinForm5 hessPair
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [of_apply,mul_assoc,mul_comm]
  rfl

theorem mixed (h : Patch m U) (hx : x ∈ U)
    (hs : ContDiffOn ℝ ∞ s U) (hf : ContDiffOn ℝ ∞ f U)
    (he : EqOn (pair m s s) (fun z => s z * f z) U) (v : Scalar) :
    2*hessPair m s v s x = pair m s v x * f x + s x * pair m v f x := by
  rw [two_mul,← pair_pair h hx hs hs,pair_congr h.ho hx he,pair_mul h hx hs hf,pair_symm h hx v s]

def split (m : Sym2Field5) (s v : Scalar) (x : Vec5) (A : ℝ) : Triple :=
  (vector m v x - A • vector m s x, Real.sqrt (s x) * A, pair m s v x / Real.sqrt (s x))

private theorem algebra {t p B f C D M H K J : ℝ} (ht : 0 < t) (hp : t^2 = p)
    (hk : 2*K = B*f + p*C) (hj : 2*J = p*f*f + p*D) (A : ℝ) :
    (f*(t*A))^2 - 2*(f*(t*A))*(B/t) + 4*(B/t)^2 - 2*(t*A)^2*D +
      f*(M - 2*A*B + A^2*(p*f)) - 4*t*(t*A)*(C - A*D) - 4*(H - 2*A*K + A^2*J) =
      -4*H + f*M + 4/p * B^2 := by
  rw [show K = (B*f+p*C)/2 by linarith, show J = (p*f*f+p*D)/2 by linarith, ← hp]
  field_simp
  ring

theorem scaled_eq (h : Patch m U) (hx : x ∈ U)
    (hs : ContDiffOn ℝ ∞ s U) (hf : ContDiffOn ℝ ∞ f U)
    (he : EqOn (pair m s s) (fun z => s z * f z) U) (hp : 0 < s x)
    (v : Scalar) (A : ℝ) :
    scaled m s f x (split m s v x A) =
      -4*hessPair m s v v x + f x*pair m v v x + 4/s x*pair m s v x^2 := by
  have hk := mixed h hx hs hf he v
  have hj := mixed h hx hs hf he s
  rw [he hx] at hj
  simp only [scaled,split,quad_sub _ (h.hs x hx),quad_sub _ (Optics.symm_Hess h hx hs),
    square_vector h hx,recover h hx,pair_vector,map_sub,map_smul,smul_eq_mul]
  simp only [quadForm5,hess_eval,he hx]
  exact algebra (Real.sqrt_pos.mpr hp) (Real.sq_sqrt hp.le) hk hj A

theorem split_valid (h : Patch m U) (hu : x ∈ U) (hx : 0 < s x) (he : pair m s s x = s x * f x) (v : Scalar) (A : ℝ)
    (hA : (vector m v x) 0 = A * (vector m s x) 0) :
    constraint s f x (split m s v x A) := by
  have ht := Real.sqrt_pos.mpr hx
  simp only [constraint,split,PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul,hA,sub_self,true_and,
    map_sub,map_smul,pair_vector,he,pair_symm h hu v s]
  rw [mul_sub,mul_div_cancel₀ _ ht.ne']
  linear_combination A * f x * (Real.sq_sqrt hx.le)

theorem rebuild_split (m : Sym2Field5) (s v : Scalar) (x : Vec5) (A : ℝ) :
    rebuild m s x (split m s v x A) = Real.sqrt (s x) • vector m v x := by
  simp only [rebuild,split,smul_sub,smul_smul]
  abel

theorem scaled_smul (m : Sym2Field5) (s f : Scalar) (x : Vec5) (r : ℝ) (u : Triple) :
    scaled m s f x (r • u) = r^2 * scaled m s f x u := by
  simp only [scaled,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,map_smul,
    (Separation.metric_lines _).scale]
  ring

theorem rebuild_smul (m : Sym2Field5) (s : Scalar) (x : Vec5) (r : ℝ) (u : Triple) :
    rebuild m s x (r • u) = r • rebuild m s x u := by
  simp only [rebuild,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,smul_add,smul_smul]
  rw [mul_comm r (Real.sqrt _)]

theorem constraint_smul {u : Triple} (he : constraint s f x u) (r : ℝ) :
    constraint s f x (r • u) := by
  simp only [constraint,Prod.smul_fst,Prod.smul_snd,PiLp.smul_apply,smul_eq_mul,he.1,
    mul_zero,true_and,map_smul,he.2]
  ring

end Multiplier.Horizon

end TruthMines.Results.MyersPerryRigidity
