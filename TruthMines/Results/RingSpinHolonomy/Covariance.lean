module

public import TruthMines.Results.RingSpinHolonomy.Statement.Natural
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Abel

/-! Covariance of the full connection correction, including its covariant derivative. -/
@[expose] public noncomputable section
open Matrix Complex
open scoped Matrix.Norms.Operator
namespace TruthMines.Results.RingSpinHolonomy

variable {n : ℕ} {p q : Test n} {A : Law n} {m : Move}

/-- Tensor transformation for the spatial derivative of the inputs. -/
def Matching (m : Move) (p q : Test n) : Prop :=
  ∀ i j, m.sign i • column q (m.perm i) (m.perm j) = m.sign j • column p i j

lemma Transforms.value {b c : Base n} {z : Extra n} (h : Transforms A m b c z) (j : Ix) :
    m.lift * A (b,0) j = m.sign j • (A (c,0) (m.perm j) * m.lift) :=
  h 0 0 (fun _ => ⟨0, by simp⟩) (by simp) j

private lemma along (h : Natural A) (p : Test n) (i j : Ix) (s : ℝ) :
    HasDerivAt (fun t : ℝ => A (base p, (s * t) • column p i) j)
      (s • fderiv ℝ (fun z => A z j) (center p) (velocity p i)) 0 := by
  have hv := (((hasDerivAt_id' (0 : ℝ)).const_mul s).smul_const
    (velocity p i)).const_add (center p)
  have hh := ((h.smooth j).differentiable (by decide) _).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hv
  have ht : (fun t : ℝ => center p + (s * t) • velocity p i) =
      fun t : ℝ => (base p, (s * t) • column p i) := by
    funext t
    simp [center, velocity]
  simp only [Function.comp_def, mul_zero, zero_smul, add_zero, mul_one, map_smul, ht] at hh
  simpa [center, velocity] using! hh

lemma Transforms.derivative (h : Transforms A m (base p) (base q) p.2.2)
    (ha : Natural A) (hm : Matching m p q) (i j : Ix) :
    m.lift * fderiv ℝ (fun z => A z j) (center p) (velocity p i) =
      (m.sign i * m.sign j) •
        (fderiv ℝ (fun z => A z (m.perm j)) (center q) (velocity q (m.perm i)) * m.lift) := by
  have e : (fun t : ℝ => m.lift * A (base p, (1 * t) • column p i) j) =
      m.sign j • (fun t : ℝ => A (base q, (m.sign i * t) • column q (m.perm i))
        (m.perm j) * m.lift) := by
    funext t
    refine h _ _ ?_ (fun k => ?_) j
    · intro k
      by_cases hi : i = k
      · exact ⟨t, by simp [column, hi]⟩
      · exact ⟨0, by simp [column, hi]⟩
    simp only [Pi.smul_apply, one_mul, mul_comm (m.sign i) t, mul_smul, hm i k]
    exact smul_comm _ _ _
  have hi := (along ha p i j 1).const_mul m.lift
  rw [e] at hi
  have hv := hi.unique (((along ha q (m.perm i) (m.perm j) (m.sign i)).mul_const
    m.lift).const_smul (m.sign j))
  simpa only [one_smul, Matrix.smul_mul, smul_smul, mul_comm (m.sign j) (m.sign i)] using hv

lemma Transforms.conjugate (h : Transforms A m (base p) (base q) p.2.2)
    (ha : Natural A) (hm : Matching m p q) (i j : Ix) :
    m.lift * delta A p i j = (m.sign i * m.sign j) •
      (delta A q (m.perm i) (m.perm j) * m.lift) := by
  have hv : ∀ a b, m.lift * (A (center p) a * A (center p) b) =
      (m.sign a * m.sign b) •
      ((A (center q) (m.perm a) * A (center q) (m.perm b)) * m.lift) := by
    intro a b
    unfold center
    rw [← mul_assoc, h.value, Matrix.smul_mul, mul_assoc, h.value, Matrix.mul_smul,
      smul_smul, mul_assoc]
  unfold delta
  rw [mul_add, mul_sub, mul_sub, h.derivative ha hm, h.derivative ha hm, hv, hv,
    mul_comm (m.sign j), add_mul, sub_mul, sub_mul, smul_add, smul_sub, smul_sub]

lemma delta_skew (A : Law n) (p : Test n) (i j : Ix) :
    delta A p j i = -delta A p i j := by
  unfold delta
  abel

end TruthMines.Results.RingSpinHolonomy
