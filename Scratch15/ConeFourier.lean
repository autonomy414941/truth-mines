module

public import Scratch15.Quintic
public import Mathlib.Analysis.Fourier.ZMod
public import Mathlib.Algebra.BigOperators.Field

/-!
  Use all scalar multiples of the evaluation lines. The geometric
  normalization (1-p^(-1-u)) is outside the Fourier sum.
-/
@[expose] public section
set_option autoImplicit false
noncomputable section
open scoped Classical BigOperators
open WeierstrassCurve

namespace Projection.ConeFourier

variable {n : ℕ} [NeZero n] {I : Type} [Fintype I]

def level (f : I → ZMod n) : ℂ :=
  ∑ P, ∑ a : ZMod n, ZMod.stdAddChar (a * f P)

theorem level_eq (f : I → ZMod n) : level f =
    ((Finset.univ.filter (fun P => f P = 0)).card : ℂ) * n := by
  simp only [level, AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar n),
    ZMod.card, apply_ite Nat.cast, Nat.cast_zero, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]

theorem at_zero : level (fun _ : I => (0 : ZMod n)) = (Fintype.card I : ℂ) * n := by
  simp [level_eq]

/-- Evaluation in the five-section system, including infinity. -/
def evalFive {K : Type*} [Field K] (W : WeierstrassCurve K)
    (a b c d e : K) : Option (Quintic.Fib W) → K
  | none => e
  | some P => a + b * P.val.1 + c * P.val.2 + d * P.val.1^2 + e * (P.val.1 * P.val.2)

theorem at_zero_good {p : ℕ} [Fact p.Prime] (E : WeierstrassCurve (ZMod p)) [E.IsElliptic] :
    letI : Fintype (Option (Quintic.Fib E)) := Fintype.ofFinite _
    level (evalFive E 0 0 0 0 0) = (Nat.card E.toAffine.Point : ℂ) * p := by
  let : Fintype (Option (Quintic.Fib E)) := Fintype.ofFinite _
  have h : evalFive E 0 0 0 0 0 = fun _ => 0 := by
    funext t
    cases t <;> simp [evalFive]
  rw [h, at_zero, ← Nat.card_eq_fintype_card, Nat.card_congr (Affine.pointEquiv E)]
  rfl

variable {K : Type*} [Field K]

/-- The higher layers of one residue disc after the valuation has
been shifted by n. The first n terms count the full disc. -/
theorem one_root (q : K) (hq : 1-q ≠ 0) (n : ℕ) :
    (1-q) * ((∑ i ∈ Finset.range n, q^(i+1)) + q^(n+1)/(1-q)) = q := by
  have e : (1-q) * (∑ i ∈ Finset.range n, q^(i+1)) = q - q^(n+1) := by
    induction n with
    | zero => simp
    | succ n h =>
      rw [Finset.sum_range_succ,mul_add,h,pow_succ q (n+1)]
      ring
  rw [mul_add,e,mul_div_cancel₀ _ hq]
  ring

/-- Multiple roots may be in the same residue disc. Linearity of the
sum of valuations means that they still contribute separately. -/
theorem split_value (q : K) (hq : 1-q ≠ 0) (m : ℕ)
    (shift : Fin (m+1) → ℕ) :
    (1-q) * (1 + ∑ i : Fin (m+1),
      ((∑ j ∈ Finset.range (shift i), q^(j+1)) + q^(shift i+1)/(1-q))) =
      1 + m*q := by
  rw [mul_add,Finset.mul_sum]
  simp only [one_root q hq,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
  ring

def massNumerator (q c T : K) := (1-q*T)*(1+(c-1)*T)
def edgeNumerator (q c A T : K) := (1-T)*A + (1-q)*c*T

theorem mass_at_one (q c A : K) :
    edgeNumerator q c A 1 = massNumerator q c 1 := by
  unfold edgeNumerator massNumerator
  ring

theorem euler_gap (a q T : K) :
    massNumerator q (1+q-a) T - (1-a*T+q*T^2)*(1-q*T^2) =
      q*T^2*(T-1)*(q*T+q-a) := by
  unfold massNumerator
  ring

/-- Generating function for the valuations of a scalar multiple
of a split hyperplane in the Fourier residue. -/
theorem generating (A c q T : K) (k : ℕ) :
    (1-T)^2 * (∑ i ∈ Finset.range k, (A + (i:K)*(1-q)*c)*T^i) =
      edgeNumerator q c A T -
        T^k * edgeNumerator q c (A + (k:K)*(1-q)*c) T := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ,mul_add,ih,pow_succ,Nat.cast_succ]
    unfold edgeNumerator
    ring

end Projection.ConeFourier
