module

public import TruthMines.BiquadraticDicksonK3.Regular
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.FieldTheory.Separable
import Mathlib.Tactic.ComputeDegree

/-!
# Five simple intersections on the branch line

We compute the degree of the restriction to the line and prove
separability from the transverse first partial. This counts the nodes
of the reduced plane branch curve over an algebraically closed field.
-/

@[expose] public section
noncomputable section

namespace TruthMines.BiquadraticDicksonK3

open Polynomial

variable {K : Type*} [Field K]

def onLine (b c : K) := quintic (C b) (C c) X 0 1

theorem onLine_eval (b c x : K) : (onLine b c).eval x = quintic b c x 0 1 := by
  simp [onLine, quintic]

theorem onLine_derivative (b c x : K) : (derivative (onLine b c)).eval x = dxQ b c x 0 1 := by
  simp [onLine, dxQ]

theorem onLine_degree (b c : K) : (onLine b c).natDegree = 5 := by
  simp only [onLine, quintic, one_pow, mul_one,
    mul_zero, sub_zero]
  compute_degree!

variable [CharZero K] [IsAlgClosed K] {b c : K}

theorem Good.separable (h : Good b c) : (onLine b c).Separable := by
  classical
  apply EuclideanDomain.gcd_isUnit_iff.mp
  apply isUnit_iff_degree_eq_zero.mpr
  by_contra hh
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_root _ hh
  have h₁ : (onLine b c).eval x = 0 := hx.dvd (EuclideanDomain.gcd_dvd_left _ _)
  have h₂ : (derivative (onLine b c)).eval x = 0 :=
    hx.dvd (EuclideanDomain.gcd_dvd_right _ _)
  rw [onLine_eval] at h₁
  rw [onLine_derivative] at h₂
  exact h.transverse h₁ h₂

theorem Good.five (h : Good b c) : {x : K | quintic b c x 0 1 = 0}.ncard = 5 := by
  have hne : onLine b c ≠ 0 := by
    intro e
    have hd := onLine_degree b c
    simp [e] at hd
  have e : {x : K | quintic b c x 0 1 = 0} = (onLine b c).rootSet K := by
    ext x
    rw [Set.mem_ofPred_eq, mem_rootSet_of_ne hne]
    simp [onLine_eval]
  rw [e, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card,
      card_rootSet_eq_natDegree h.separable (IsAlgClosed.splits _), onLine_degree]


end TruthMines.BiquadraticDicksonK3
