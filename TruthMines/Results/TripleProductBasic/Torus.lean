/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.Complement
public import TruthMines.Results.TripleProductBasic.LocalOrder
public import TruthMines.Results.TripleProductBasic.ChartFormulas

/-!
# The actual GL₃ modulus and the inverse central character

The radial factor uses the intrinsic Casselman–Shalika formula.
No division by the value at the identity is necessary.
-/

noncomputable section

namespace TruthMines.Results.TripleProductBasic

open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.Whittaker.Spherical
open MeasureTheory

variable {K : Type} [Field K] [NumberField K] (v : FinPlace K)

public lemma root_order_three (m : B → ℤ) : positiveRootOrderSum m = 2 * (m 2 - m 0) := by
  have hp : positiveRootPairs 3 = {(0,1),(0,2),(1,2)} := by decide
  rw [positiveRootOrderSum,hp]
  simp
  ring

public lemma torusHalf_three (m : B → ℤ) : torusHalf v m = q v ^ (m 2 - m 0) := by
  rw [torusHalf,borelHalfModulus_eq_zpow,borel_diag_orders,root_order_three,Units.val_zpow_eq_zpow_val,
    zpow_mul,zpow_ofNat,residueCardSqrt_sq]
  rfl

namespace Base

variable {x : Base} {p : ℤ}

private lemma descending (hi : x.integral) (hd : x.dominant p) (i : B) :
    Antitone (x.orders p i) := by
  have h₁ := hi i
  have h₂ := hd i
  intro j k hjk
  fin_cases j <;> fin_cases k <;> first
    | exact le_rfl
    | contradiction
    | (simp [orders]; omega)

private lemma dual (hi : x.integral) (hd : x.dominant p) (i : B)
    (l : SchurPartition 3) (hl : x.highest p i = l.val) (α : B → ℂˣ) :
    centralMonomial α (-(x.T i : ℤ)) *
      integralSchur α (x.orders p i) (descending hi hd i) =
      MvPolynomial.eval (fun j => (α j : ℂ)⁻¹) (schurPolynomial l) := by
  have h₁ := hi i
  have h₂ := hd i
  let m := x.orders p i
  let t := ((x.T i : ℤ) - centralShift m).toNat
  have hc : centralShift m = (x.b i : ℤ) - p - x.κ i := rfl
  have ht : (t : ℤ) = (x.T i : ℤ) - centralShift m := by
    dsimp only [t]
    omega
  have h : ∀ j : B, (shiftedPartition m (descending hi hd i)).val j.rev + l.val j = t := by
    intro j
    rw [← hl]
    change (m j.rev - centralShift m).toNat + _ = _
    fin_cases j
    · change (m 2 - centralShift m).toNat + ((x.T i : ℤ) + p + x.κ i - x.b i).toNat = _
      have : m 2 = centralShift m := rfl
      omega
    · change ((x.a i : ℤ) - centralShift m).toNat + (x.T i - x.a i) = _
      omega
    · change ((x.T i : ℤ) - x.a i - x.b i - centralShift m).toNat + (x.a i + x.b i) = _
      omega
  rw [complement _ l t h (fun j => (α j : ℂ)) (fun j => (α j).ne_zero),
    integralSchur,← mul_assoc]
  congr 1
  rw [centralMonomial,centralMonomial,← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro j _
  rw [← zpow_add₀ (α j).ne_zero,inv_pow,← zpow_natCast,← zpow_neg,ht]
  congr 1
  change _ + centralShift m = _
  ring

end Base

public lemma radial_value {χ : Scale v} {α : Satake} {W : Functions v}
    (hw : unramified v χ α W) {x : Base} {p : ℤ} (hi : x.integral) (hd : x.dominant p)
    (i : B) (l : SchurPartition 3) (hl : x.highest p i = l.val) :
    radial v (α i) (W i) x p i =
      q v ^ (-(x.a i : ℤ) - 2 * x.b i) * W i 1 *
        MvPolynomial.eval (fun j => (α i j : ℂ)⁻¹) (schurPolynomial l) := by
  rw [radial,(hw i).1.casselmanShalika v
    (conductorScaledCharacter_isConductorZero v χ.val χ.property) _ (hw i).2,
    dite_eq_left (Base.descending hi hd i),torusHalf_three,← Base.dual hi hd i l hl]
  have he : -3 * ((x.a i : ℤ) + x.b i) + x.a i - x.b i + x.T i + p + x.κ i +
      (x.orders p i 2 - x.orders p i 0) = -(x.a i : ℤ) - 2 * x.b i := by
    simp [Base.orders]
    ring
  rw [← he,zpow_add₀ (q_ne_zero v) _ (x.orders p i 2 - x.orders p i 0)]
  ring

end TruthMines.Results.TripleProductBasic
