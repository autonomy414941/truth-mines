module

public import TruthMines.Results.TwistDivisors.Boundary.Measure
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Analysis.Real.Pi.Bounds

/-! # The complete space of normalized boundary logarithms -/

@[expose] public section
noncomputable section

namespace TruthMines.Results.TwistDivisors.Boundary

open TruthMines.Results.HybridDensity
open Complex Filter Set Topology
open scoped ComplexConjugate

open Arch MeasureTheory

def flip (x : Index) : Index := (dual x.1, -x.2)

@[simp] lemma flip_twice (x : Index) : flip (flip x) = x := by simp [flip]

/-- A single boundary value per twist, with conjugation built in. -/
def region : Set Values := {V | ∀ x, ‖V x‖ ≤ 2 ∧ V (flip x) = conj (V x)}

lemma region_closed : IsClosed region := by
  have app (x : Index) : Continuous (fun V : Values => V x) := by fun_prop
  rw [region, ofPred_forall]
  exact isClosed_iInter fun x =>
    (isClosed_le (app x).norm continuous_const).inter
      (isClosed_eq (app (flip x)) (continuous_star.comp (app x)))

abbrev Profile := ↥region

instance completeProfile : CompleteSpace Profile := region_closed.completeSpace_coe
instance hasProfile : Nonempty Profile := ⟨⟨0, by intro x; simp⟩⟩

def envelope (L : ℕ) (x : Index) : ℝ := E L x.1 x.2 * heightWeight L x

def amp (L : ℕ) (V : Profile) (x : Index) := (envelope L x : ℂ) * V.1 x

def κ : ℂ := (2 * (Real.pi : ℂ))⁻¹
lemma κ_real : conj κ = κ := by simp [κ, map_ofNat]
lemma κ_norm : ‖κ‖ ≤ 1 := by
  rw [κ, norm_inv, norm_mul, norm_ofNat, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
  exact inv_le_one_of_one_le₀ (by linarith [Real.pi_gt_three])

structure Base (L : ℕ) : Prop where
  weight : 2 ≤ (L : ℝ)
  high : 1 ≤ Real.log L

variable {L : ℕ} (b : Base L)

lemma Base.one (b : Base L) (i : Twist) (t : ℝ) : 1 ≤ ℓ L i t :=
  b.high.trans (ℓ_lower b.weight i t)

lemma Base.one' (b : Base L) (x : Index) : 1 ≤ heightWeight L x := b.one _ _

lemma Base.pos (b : Base L) (x : Index) : 0 < envelope L x :=
  mul_pos (Real.exp_pos _) (zero_lt_one.trans_le (b.one' x))

lemma envelope_flip (L : ℕ) (x : Index) : envelope L (flip x) = envelope L x := by
  simp [envelope, E, heightWeight, ℓ, flip, dual]

lemma amp_flip (L : ℕ) (V : Profile) (x : Index) :
    amp L V (flip x) = conj (amp L V x) := by
  rw [amp, amp, envelope_flip, map_mul, conj_ofReal, (V.2 x).2]

include b

lemma amp_cont (V : Profile) : Continuous (amp L V) := by
  have he : Continuous (envelope L) := by
    rw [continuous_prod_of_discrete_left]
    intro i
    have := ℓ_cont b.weight i
    unfold envelope E heightWeight
    dsimp only
    fun_prop
  exact (Complex.continuous_ofReal.comp he).mul V.1.continuous

lemma amp_norm (V : Profile) (x : Index) :
    ‖amp L V x‖ ≤ 2 * envelope L x := by
  rw [amp, norm_mul, Complex.norm_real, Real.norm_of_nonneg (b.pos x).le, mul_comm]
  exact mul_le_mul_of_nonneg_right (V.2 x).1 (b.pos _).le

lemma amp_dist (V W : Profile) (x : Index) :
    ‖amp L V x - amp L W x‖ ≤ dist V W * envelope L x := by
  rw [amp, amp, ← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg (b.pos x).le, mul_comm,
    ← dist_eq_norm_sub]
  exact mul_le_mul_of_nonneg_right (BoundedContinuousFunction.dist_coe_le_dist (f := V.1) (g := W.1) x) (b.pos x).le

end TruthMines.Results.TwistDivisors.Boundary
