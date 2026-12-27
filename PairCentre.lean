module
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic

/-!
# Finding the centre for a Gaussian Wilson pair

The external inputs are row estimates for a transported stencil and
the nonlinear force. The contraction is on a closed ball, not on the
whole ambient space. A finite dimensionality argument permits the
preconditioner to be used without an extra invertibility hypothesis.
-/

@[expose] public section
namespace PairCentre
open scoped NNReal
open Function Metric Set
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {K A : E →ₗ[ℝ] E} {G : E → E}

def core (E : Type*) [NormedAddCommGroup E] : Set E :=
  closedBall 0 (0.005 : ℝ)

omit [NormedSpace ℝ E] in
theorem mem {x : E} : x ∈ core E ↔ ‖x‖ ≤ 0.005 := by
  simp [core]

def step (K : E →ₗ[ℝ] E) (G : E → E) (x : E) : E :=
  x - K (G x)

def err (x : ℝ) := 0.036 + (20*1.38+16*3.1)*x + 2*1.38*x^2
def score (x : ℝ) := 2.05*x + 5*3.1*x^2
def remSize (r : ℝ) := 32*r^2+2*r^3+3/32*r
def remLip (r : ℝ) := 64*r+4*r^2+3/32

structure Estimates (K A : E →ₗ[ℝ] E) (G : E → E) : Prop where
  row : ∀ x, ‖K x‖ ≤ 1.38 * ‖x‖
  defect : ∀ x, ‖x - K (A x)‖ ≤ err 0.001 * ‖x‖
  initial : ‖K (G 0)‖ ≤ score 0.001
  size : ∀ x ∈ core E, ‖G x - G 0 - A x‖ ≤ remSize 0.005
  lip : ∀ x ∈ core E, ∀ y ∈ core E, ‖G x - G y - A (x-y)‖ ≤ remLip 0.005 * ‖x-y‖

namespace Estimates

theorem maps (h : Estimates K A G) : MapsTo (step K G) (core E) (core E) := by
  intro x hx
  rw [mem]
  have d := (h.defect x).trans
    (mul_le_mul_of_nonneg_left (mem.mp hx) (by norm_num [err]))
  have u := (h.row _).trans (mul_le_mul_of_nonneg_left (h.size x hx) (by norm_num))
  have eq : step K G x = x - K (A x) - K (G 0) - K (G x - G 0 - A x) := by
    simp only [step, map_sub]
    abel
  rw [eq]
  refine (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
    (add_le_add d h.initial)) u |>.trans ?_)
  norm_num [err, score, remSize]

theorem contraction (h : Estimates K A G) {x y : E} (hx : x ∈ core E) (hy : y ∈ core E) :
    ‖step K G x - step K G y‖ ≤ 0.685 * ‖x-y‖ := by
  have u := (h.row _).trans (mul_le_mul_of_nonneg_left (h.lip x hx y hy) (by norm_num))
  have eq : step K G x - step K G y =
      x-y-K (A (x-y)) - K (G x - G y - A (x-y)) := by
    simp only [step, map_sub]
    abel
  rw [eq]
  refine (norm_sub_le _ _).trans ((add_le_add (h.defect (x-y)) u).trans ?_)
  rw [← mul_assoc, ← add_mul]
  exact mul_le_mul_of_nonneg_right (by norm_num [err, remLip]) (norm_nonneg _)

theorem injective [FiniteDimensional ℝ E] (h : Estimates K A G) :
    Injective K := by
  have ha : Injective A := by
    intro x y he
    have u := h.defect (x-y)
    rw [map_sub, he, sub_self, map_zero, sub_zero] at u
    rw [← sub_eq_zero, ← norm_eq_zero]
    norm_num [err] at u
    linarith [norm_nonneg (x-y)]
  have hs := LinearMap.injective_iff_surjective.mp ha
  intro x y
  obtain ⟨x, rfl⟩ := hs x
  obtain ⟨y, rfl⟩ := hs y
  intro he
  have u := h.defect (x-y)
  rw [map_sub, map_sub, he, sub_self, sub_zero] at u
  have eq : ‖x-y‖ = 0 := by
    norm_num [err] at u
    linarith [norm_nonneg (x-y)]
  rw [sub_eq_zero.mp (norm_eq_zero.mp eq)]

theorem iterates (h : Estimates K A G) {y : E} (hy : y ∈ core E) (hz : G y = 0)
    (n : ℕ) : ‖(step K G)^[n] 0 - y‖ ≤ 0.685^n * 0.005 := by
  have ho : (0 : E) ∈ core E := mem.mpr (by norm_num)
  have hf : step K G y = y := by simp [step, hz]
  induction n with
  | zero => simpa using mem.mp hy
  | succ n ih =>
    rw [iterate_succ_apply', pow_succ', mul_assoc]
    have u := h.contraction ((h.maps.iterate n) ho) hy
    rw [hf] at u
    exact u.trans (mul_le_mul_of_nonneg_left ih (by norm_num))

theorem unique [FiniteDimensional ℝ E] (h : Estimates K A G) :
    ∃! x, x ∈ core E ∧ G x = 0 := by
  have ho : (0 : E) ∈ core E := mem.mpr (by norm_num)
  have hc : ContractingWith (685/1000 : ℝ≥0)
      (h.maps.restrict (step K G) (core E) (core E)) := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    change dist (step K G x.val) (step K G y.val) ≤ _ * dist x.val y.val
    rw [dist_eq_norm, dist_eq_norm]
    convert h.contraction x.property y.property using 2
    norm_num
  have ht : IsComplete (core E) := isClosed_closedBall.isComplete
  obtain ⟨y, hy, hf, _⟩ := hc.exists_fixedPoint' ht h.maps ho (edist_ne_top _ _)
  have hfy : step K G y = y := hf
  refine ⟨y, ⟨hy,h.injective ?_⟩, ?_⟩
  · rw [map_zero]
    exact sub_eq_self.mp hfy
  · rintro z ⟨hz, hzg⟩
    have u := h.contraction hz hy
    have hfz : step K G z = z := by simp [step, hzg]
    rw [hfy, hfz] at u
    rw [← sub_eq_zero, ← norm_eq_zero]
    linarith [norm_nonneg (z-y)]

end Estimates
end
end PairCentre

