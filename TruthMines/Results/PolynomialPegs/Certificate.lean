module

public import TruthMines.Results.PolynomialPegs.Sampling

@[expose] public noncomputable section

namespace TruthMines.PolynomialPegs
open Polynomial
open scoped ComplexConjugate
variable {d : ℕ}
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def baseFrame (d : ℕ) : Frame d := (1,0)

@[simp] theorem sample_base (z : ℂ) : sample z (baseFrame d) = 1 := by
  simp [sample,baseFrame]

theorem norm_clear (u : Frame d) {z : ℂ} (hz : ‖z‖ = 1) :
    (low u * high u).eval z = z^d * ((‖sample z u‖^2 : ℝ) : ℂ) := by
  rw [eval_mul, low_eval u hz, high_eval, mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq]

namespace Nodes

variable (s : Nodes d ι) (a : ι)

/-- Nonlinear measurements satisfy exactly the same eliminated equation
as the tangent measurements, by comparing two degree-2d certificates. -/
theorem annihilate (u : Frame d) :
    s.defect a (fun i => ‖sample (s.z i) u‖ ^ 2) = 0 := by
  let y (i : ι) := ‖sample (s.z i) u‖ ^ 2
  let v := s.decode a y
  have he : clearPol v - low u * high u = 0 := by
    refine s.vanish a _ ((natDegree_sub_le _ _).trans (max_le (clear_bound v)
      (natDegree_mul_le.trans ?_))) ?_
    · linarith [low_bound u, high_bound u]
    · intro i hi
      rw [eval_sub, clear_eval v (s.unit i),norm_clear u (s.unit i)]
      unfold v
      rw [s.read_decode a y i hi]
      exact sub_self _
  apply (s.defect_iff a y).mpr
  intro i
  have ht := congrArg (eval (s.z i)) (sub_eq_zero.mp he)
  rw [clear_eval v (s.unit i), norm_clear u (s.unit i)] at ht
  exact Complex.ofReal_injective
    (mul_left_cancel₀ (pow_ne_zero d (norm_ne_zero_iff.mp
      (show ‖s.z i‖ ≠ 0 by rw [s.unit i]; exact one_ne_zero))) ht)

theorem constant_zero : s.defect a (fun _ => 1) = 0 := by
  simpa using s.annihilate a (baseFrame d)

def weight (i : ι) : ℝ := s.defect a (Pi.single i 1)

theorem full_support (i : ι) : s.weight a i ≠ 0 := by
  intro e
  have h := (s.defect_iff a _).mp e
  have v := s.recover i (s.decode a (Pi.single i 1)) (fun j hj => by
    rw [h,Pi.single_eq_of_ne hj])
  have hi := h i
  simp [v] at hi

theorem decompose (y : ι → ℝ) :
    s.defect a y = ∑ i, s.weight a i * y i := by
  have h : y = ∑ i, (y i) • (Pi.single i 1 : ι → ℝ) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  calc
    _ = s.defect a (∑ i, (y i) • (Pi.single i 1 : ι → ℝ)) := congrArg _ h
    _ = _ := by simp [weight, map_sum, mul_comm]

theorem weight_sum : ∑ i, s.weight a i = 0 := by
  simpa using (s.decompose a (fun _ => 1)).symm.trans (s.constant_zero a)

end Nodes

end TruthMines.PolynomialPegs
