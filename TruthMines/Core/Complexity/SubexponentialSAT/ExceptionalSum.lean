module

public import TruthMines.Core.Complexity.SubexponentialSAT.ExceptionalMachine

/-! The constant coefficient of the shifted form: the local incidence
scan plus the finite exceptional-mode contribution. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT

open Finset Sparsification
open scoped BigOperators Polynomial Classical
open Polynomial

theorem ringGroupedShift_coeff_zero {V E I α S : Type} [Fintype V] [Fintype E] [Fintype I] [Fintype α]
    [LinearOrder α] [CommRing S] {Q b : ℕ} (F : ClauseIncidenceSystem V E I)
    (L : IncidenceLayout F.variableOf F.clauseOf Q b α) (R : ℕ) (t : Fin Q) (U : Finset V)
    (a : α) (x : GroupVariables (fun v => L.varSchedule v t) a→Bool)
    (y : α→GroupMeasurements α Q b R) (i : I) :
    (ringGroupedShift (S:=S) F L R t U a x y i).coeff 0 =
      ringLocalForm (S:=S) F L R t (extendGroup (fun v => L.varSchedule v t) a x) i+
      ∑ m ∈ (exceptionalModes α Q R).attach, (integerExceptionalCoefficient R (L.label i) m.val : S)*
        ∑ h : α,((y h (L.copy i,m)).val : S) := by
  unfold ringGroupedShift
  rw [coeff_add,coeff_C,ite_eq_left rfl,Polynomial.finsetSum_coeff]
  simp [ringCorrection_coeff_zero]

namespace ExceptionalMachine

open FiniteStackTM2.Structured BoundedLanguage.Expression RegisterBinary GroupLabel

variable {S A : Type} {Q g b p : ℕ} [Fact p.Prime]

def expr (r : Roles S A) (D E g : ℕ) : Expr S A :=
  modSum r.modulus (List.ofFn fun m : Fin E =>
    modSum r.modulus (List.ofFn fun a : Fin g => term r D E a.val m.val))

theorem expr_eval (hg : 0 < g) (r : Roles S A) (R : ℕ)
    (i : ArrayLabel (Fin Q) (Fin g)) (c : Fin b)
    (y : Fin g→GroupMeasurements (Fin g) Q b R) (M : Registers S A) (B : ℕ)
    (hM : BoundedLanguage.Bounded B M) (hL : M.scalar r.targetLabel=(labelPack hg i).val)
    (hC : M.scalar r.targetCopy=c.val) (hCopies : M.scalar r.copies=b) (hp : M.scalar r.modulus=p)
    (hMs : ArraySpec (MeasurementTable.value R y) (M.array r.measurements))
    (hMag : ArraySpec (fun j => (value (Q:=Q) hg R j).natAbs) (M.array r.magnitudes))
    (hSign : ArraySpec (fun j => negativeBit (value (Q:=Q) hg R j)) (M.array r.signs))
    (hB : 2*p≤B) (hPB : p*p≤B) (hD : (g*g)^Q≤B) (hgB : g≤B) :
    (expr r ((g*g)^Q) (exceptionalModes (Fin g) Q R).card g).Good B M ∧
    (expr r ((g*g)^Q) (exceptionalModes (Fin g) Q R).card g).eval M=
      (∑ m∈(exceptionalModes (Fin g) Q R).attach,(integerExceptionalCoefficient R i m.val : ZMod p)*
        ∑ a : Fin g,((y a (c,m)).val : ZMod p)).val := by
  let E := (exceptionalModes (Fin g) Q R).card
  let m (j : Fin E) := (MeasurementTable.modeEquiv (Q:=Q) (g:=g) R).symm j
  have hTerms (j : Fin E) (a : Fin g) :=
    term_eval hg r R i c a (m j) y M B hM hL hC hCopies hp hMs hMag hSign hB hPB hD hgB
  let F (j : Fin E) : Expr S A := modSum r.modulus (List.ofFn fun a : Fin g => term r ((g*g)^Q) E a.val j.val)
  let f (j : Fin E) : ZMod p := ∑ a : Fin g,(integerExceptionalCoefficient R i (m j).val : ZMod p)*(y a (c,m j)).val
  have hF (j : Fin E) : (F j).Good B M ∧ (F j).eval M=(f j).val := by
    apply modSum_ofFn_correct r.modulus _ _ M B hM hp hB
    intro a
    simpa [m] using hTerms j a
  have hSum := modSum_ofFn_correct r.modulus F f M B hM hp hB hF
  refine ⟨hSum.1,?_⟩
  change (modSum r.modulus (List.ofFn F)).eval M=_
  rw [hSum.2]
  congr 1
  simp only [f,← Finset.mul_sum]
  rw [show (∑ j : Fin E,(integerExceptionalCoefficient R i (m j).val : ZMod p)*∑ a : Fin g,
      ((y a (c,m j)).val : ZMod p))=
      ∑ m : ↥(exceptionalModes (Fin g) Q R),(integerExceptionalCoefficient R i m.val : ZMod p)*∑ a : Fin g,
      ((y a (c,m)).val : ZMod p) from
    Equiv.sum_comp (MeasurementTable.modeEquiv (Q:=Q) (g:=g) R).symm
      (fun m => (integerExceptionalCoefficient R i m.val : ZMod p)*∑ a : Fin g,((y a (c,m)).val : ZMod p))]
  simp

end ExceptionalMachine

end TruthMines.Core.Complexity.SubexponentialSAT
