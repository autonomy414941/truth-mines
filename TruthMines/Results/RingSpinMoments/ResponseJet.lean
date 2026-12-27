module

public import TruthMines.Results.RingSpinMoments.Statement.Operators
public import TruthMines.Results.RingSpinMoments.Adapted
import Mathlib.Tactic.Ring

/-! The projected response to a differential monomial. No symmetry is
required for the coefficient tensor in this step. -/
@[expose] public noncomputable section
open Matrix PowerSeries
namespace TruthMines.Results.RingSpinMoments


namespace Kelvin


abbrev iterStep (d : ℕ) : Series →ₗ[ℂ] Series := step ^ d

lemma Null.iterated {n : Vec} (hn : Null n) {d : ℕ} (w : Word d) (f : FieldFn) :
    jet n (iterAct w f) = monomial n w • iterStep d (jet n f) := by
  induction d with
  | zero => simp [iterAct,monomial,iterStep]
  | succ d ih =>
    rw [iterAct, hn.jet_act, ih, map_smul, ← mul_smul]
    simp only [monomial, Fin.prod_univ_succ,iterStep, pow_succ',Module.End.mul_apply]

lemma focus_times (τ : Bool) (a b : ℂ) (f : FieldFn) (M : Mat) :
    focus τ a b (times f M) = project τ a b M • f := by
  apply value_ext
  intro p
  have h : atPoint p (times f M) = value p f • M := by
    apply Matrix.ext
    intro i j
    simp [atPoint_apply,times,mul_comm]
  rw [value_focus,h,map_smul,map_smul,smul_eq_mul,smul_eq_mul,mul_comm]

variable {d : ℕ} {τ : Bool} {a b : ℂ} {n z u : Vec}

lemma response_entry (hn : Null n)
    (halt : alternating (planeOne τ a b) (planeTwo τ a b) = alternating u z)
    (L : Operator d) (T : Tensor) (i : Axis) :
    jet n (focus τ a b (response L T i)) =
      ∑ p, ∑ q, ∑ w, ∑ j, ∑ k, (L w p q i j k * (u j*z k-z j*u k) *
        monomial n w) • iterStep d (jet n (T p q)) := by
  simp only [response,map_sum,focus_times,project_bivector,halt,map_smul,
    hn.iterated,← mul_smul]
  iterate 5 refine Finset.sum_congr rfl fun _ _ => ?_
  rw [alternating,mul_comm (_ - _)]

lemma response_jet (hn : Null n)
    (halt : alternating (planeOne τ a b) (planeTwo τ a b) = alternating u z)
    (L : Operator d) (T : Tensor) :
    jet n (focus τ a b (along (response L T) z)) =
      ∑ p, ∑ q, component L n z u z p q • iterStep d (jet n (T p q)) := by
  simp only [along,map_sum,map_smul,response_entry hn halt,Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Finset.sum_comm]
  simp only [component, Finset.mul_sum, Finset.sum_smul, ← mul_smul]
  iterate 4 refine Finset.sum_congr rfl fun _ _ => ?_
  congr 1
  ring

end Kelvin

end TruthMines.Results.RingSpinMoments
