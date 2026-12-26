module

public import TruthMines.Results.TwistDivisors.Boundary.Space

/-! # Pairing a boundary logarithm with a test function -/

@[expose] public section
noncomputable section

namespace TruthMines.Results.TwistDivisors.Boundary

open TruthMines.Results.HybridDensity
open Complex Filter Set Topology
open scoped ComplexConjugate

open Arch MeasureTheory
open TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis

structure Test (L : ℕ) (g : Index → ℂ) (B : ℝ) : Prop where
  cont : Continuous g
  bound : ∀ x, ‖g x‖ ≤ B * heightWeight L x

def pair (L : ℕ) (V : Profile) (g : Index → ℂ) :=
  κ * ∫ x, amp L V x * g x ∂μ

variable {L : ℕ} {g k : Index → ℂ} {B D : ℝ} (b : Base L)

lemma weight_id (L : ℕ) (x : Index) : envelope L x * heightWeight L x = major L x := by
  rw [envelope, mul_assoc, ← sq, major]

lemma folded {x : Index} {a u : ℂ}
    (ha : ‖a‖ ≤ D * envelope L x) (hu : ‖u‖ ≤ B * heightWeight L x) :
    ‖a * u‖ ≤ D * B * major L x := by
  rw [norm_mul, ← weight_id, mul_mul_mul_comm D B]
  exact mul_le_mul ha hu (norm_nonneg _) ((norm_nonneg _).trans ha)

include b

lemma Test.integrable (h : Test L g B) (V : Profile) :
    Integrable (fun x => amp L V x * g x) μ :=
  integrable_of b.weight ((amp_cont b V).mul h.cont)
    (fun x => folded (amp_norm b V x) (h.bound x))

lemma Test.est (h : Test L g B) (V : Profile) :
    ‖pair L V g‖ ≤ 2 * B * η L := by
  rw [pair, norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) κ_norm).trans
    (bound_integral b.weight fun x => folded (amp_norm b V x) (h.bound x))

lemma Test.lip (h : Test L g B) (V W : Profile) :
    ‖pair L V g - pair L W g‖ ≤ dist V W * B * η L := by
  rw [pair, pair, ← mul_sub, ← integral_sub (h.integrable b V) (h.integrable b W), norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) κ_norm).trans (bound_integral b.weight fun x => ?_)
  rw [← sub_mul]
  exact folded (amp_dist b V W x) (h.bound x)

lemma Test.conjugate (h : Test L g B) (h' : Test L k D)
    (eq : ∀ x, k (flip x) = conj (g x)) (V : Profile) :
    pair L V k = conj (pair L V g) := by
  rw [pair, pair, map_mul, κ_real, split_integral (h'.integrable b V),
    split_integral (h.integrable b V), conj_tsum,
    ← Equiv.tsum_eq reflectChar (fun i => ∫ t : ℝ, amp L V (i,t) * k (i,t))]
  congr 1
  exact tsum_congr fun j => by
    rw [← integral_conj, ← integral_neg_eq_self]
    exact integral_congr_ae (Eventually.of_forall fun t => by
      change amp L V (flip (j,t)) * k (flip (j,t)) = conj (amp L V (j,t) * g (j,t))
      rw [amp_flip, eq, map_mul])

lemma pair_diff {z : ℂ} {U : Set ℂ} (hz : U ∈ 𝓝 z)
    {F : ℂ → Index → ℂ} (h : ∀ w ∈ U, Test L (F w) B)
    (hd : ∀ x w, w ∈ U → DifferentiableAt ℂ (fun v => F v x) w)
    (V : Profile) : DifferentiableAt ℂ (fun w => pair L V (F w)) z := by
  apply DifferentiableAt.const_mul
  exact HolomorphicIntegral.differentiableAt_integral hz
    (fun w hw => ((h w hw).integrable b V).aestronglyMeasurable)
    ((major_integral b.weight).const_mul (2 * B))
    (Eventually.of_forall fun x w hw => ⟨(hd x w hw).const_mul _,
      folded (amp_norm b V x) ((h w hw).bound x)⟩)

end TruthMines.Results.TwistDivisors.Boundary
