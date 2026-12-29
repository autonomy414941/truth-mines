module

public import TruthMines.Results.VacuumHarmonicContinuation.Statement
public import TruthMines.Results.VacuumCumulativeContinuation.Exchange
public import TruthMines.Results.VacuumCumulativeContinuation.Skew
public import TruthMines.Results.VacuumCumulativeContinuation.Differential
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Infinitesimal frame changes on unrestricted covariant indices -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumSimilarityRigidity
open TruthMines.Results.VacuumCumulativeContinuation.Atlas
namespace TruthMines.Results.VacuumHarmonicContinuation

open TruthMines.VacuumShrinkingEndContinuation
open TruthMines.VacuumTrappedSurfaces
open TruthMines.Results.VacuumCumulativeContinuation
open TruthMines.Results.VacuumCumulativeContinuation.Polar
namespace Clock

variable {g : Sym2Field4} {U : Set V} {p : V} {r : ℕ} {d : Idx}

abbrev Arr := GenTensorVal4
abbrev Field := GenTensorField4

def skew (C : Axes) : Prop :=
  ∀ i j, sign i * C i j + sign j * C j i = 0

lemma skew_gamma (h : Region g U) (hp : p ∈ U) (d : Idx) :
    skew (gamma g p d) := by
  intro i j
  have hh : sign j * gamma g p d i j + sign i * gamma g p d j i = 0 := by
    unfold gamma
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun μ _ => ?_
    rw [mul_left_comm,mul_left_comm (sign i),← mul_add,h.omega_skew hp,mul_zero]
  unfold sign at *
  split_ifs at * <;> linarith

theorem skew.signed_sum {C : Axes} (hc : skew C) (F : Idx → Idx → ℝ) :
    (∑ a, sign a * ((∑ j, C a j * F j a) + ∑ j, C a j * F a j)) = 0 := by
  simp only [mul_add,Finset.sum_add_distrib,Finset.mul_sum]
  rw [Finset.sum_comm,← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [← mul_assoc,← mul_assoc,← add_mul,hc j i,zero_mul]

theorem slots_add (G : Axes) (A B : Arr r) (I : Fin r → Idx) :
    slots G (A+B) I = slots G A I + slots G B I := by
  simp only [slots,Pi.add_apply,mul_add,Finset.sum_add_distrib]

theorem slots_sub (G : Axes) (A B : Arr r) (I : Fin r → Idx) :
    slots G (A-B) I = slots G A I - slots G B I := by
  simp only [slots,Pi.sub_apply,mul_sub,Finset.sum_sub_distrib]

theorem slots_fin {ι : Type*} [Fintype ι] (G : Axes) (A : ι → Arr r) (c : ι → ℝ)
    (I : Fin r → Idx) :
    slots G (fun K => ∑ j, c j * A j K) I = ∑ j, c j * slots G (A j) I := by
  unfold slots
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm (f := fun j k =>
    ∑ i, c j * (G (I k) i * A j (Function.update I k i)))]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

def bracket (G B : Axes) : Axes :=
  fun i j => (∑ k, G i k * B k j) - ∑ k, B i k * G k j

theorem slots_twice (G B : Axes) (A : Arr (r+1)) (a : Idx) (I : Fin r → Idx) :
    slots G (slots B A) (Fin.cons a I) =
      (∑ j, (∑ k, G a k * B k j) * A (Fin.cons j I)) +
      (∑ j, G a j * slots B (row A j) I) +
      (∑ j, B a j * slots G (row A j) I) +
      slots G (slots B (row A a)) I := by
  have he : row (slots B A) a =
      (fun K => ∑ j, B a j * row A j K) + slots B (row A a) :=
    funext (slots_cons B A a)
  rw [slots_cons,he,slots_add,slots_fin G (row A) (B a)]
  simp_rw [slots_cons B A,mul_add,Finset.sum_add_distrib,Finset.mul_sum,Finset.sum_mul,
    mul_assoc]
  rw [Finset.sum_comm (f := fun j k => G a k * (B k j * A (Fin.cons j I)))]
  ring

theorem slots_bracket (G B : Axes) (A : Arr r) (I : Fin r → Idx) :
    slots G (slots B A) I - slots B (slots G A) I = slots (bracket G B) A I := by
  induction r with
  | zero => simp [slots]
  | succ r ih =>
    rw [← Fin.cons_self_tail I,slots_twice,slots_twice,slots_cons]
    simp only [bracket,sub_mul,Finset.sum_sub_distrib]
    linarith only [ih (row A (I 0)) (Fin.tail I)]

end Clock

end TruthMines.Results.VacuumHarmonicContinuation
