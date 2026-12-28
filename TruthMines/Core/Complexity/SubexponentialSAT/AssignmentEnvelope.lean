module

public import TruthMines.Core.Complexity.SubexponentialSAT.CostPolynomial

/-! All work within a single separated assignment is polynomial:
linear scans, bounded modular arithmetic, polynomial convolution,
and fixed-length expression evaluation. Only the actual nested
enumeration counts are left outside this envelope. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT.LeafRegisters

open Finset FiniteStackTM2.Structured BoundedLanguage.Expression ModularPolynomial

theorem measurementModeCost_le (D E t j K b B : ℕ) (hK : K≤B) (hb : b≤B) :
    MeasurementMachine.modeCost agreementRoles D E t j K b≤MeasurementMachine.modeCost agreementRoles D E t j B B := by
  unfold MeasurementMachine.modeCost
  gcongr

theorem flagCost_le (D E t d K b B : ℕ) (hd : d≤B) (hK : K≤B) (hb : b≤B) :
    flagCost D E t d K b≤flagCost D E t B B B := by
  have hSup :
      (univ : Finset (Fin E)).sup (fun j => MeasurementMachine.modeCost agreementRoles D E t j.val K b)≤
      (univ : Finset (Fin E)).sup (fun j => MeasurementMachine.modeCost agreementRoles D E t j.val B B) := by
    apply Finset.sup_le
    intro j hj
    exact (measurementModeCost_le D E t j.val K b B hK hb).trans (le_sup (f:=fun j => MeasurementMachine.modeCost agreementRoles D E t j.val B B) hj)
  unfold flagCost
  gcongr

theorem groupCost_le (Q g R t E K FC J B : ℕ) (hK : K≤B) (hf : FC≤B) (hJ : J≤B) :
    groupCost Q g R t E K FC J≤groupCost Q g R t E B B B := by
  unfold groupCost groupStepCost clauseCost clauseStepCost literalCost productCost complementCost constantCost
    ShiftCoefficientMachine.coeffCost
  gcongr

theorem assignmentStepCost_le (Q g R t E K FC d b m J B : ℕ) (hK : K≤B) (hf : FC≤B)
    (hd : d≤B) (hb : b≤B) (hm : m≤B) (hJ : J≤B) :
    assignmentStepCost Q g R t E K FC d b m J≤assignmentStepCost Q g R t E B B B B B B := by
  have hFlag := flagCost_le ((g*g)^Q) E t d K b B hd hK hb
  have hGroup := groupCost_le Q g R t E K FC J B hK hf hJ
  unfold assignmentStepCost prefixCost sumCost
  gcongr

theorem assignmentStepCost_poly (Q g R t E : ℕ) :
    PolyBound (fun B => assignmentStepCost Q g R t E B B B B B B) := by
  unfold assignmentStepCost prefixCost flagCost MeasurementMachine.modeCost groupCost groupStepCost clauseCost
    clauseStepCost literalCost productCost complementCost constantCost ShiftCoefficientMachine.coeffCost sumCost
  poly_bound

noncomputable def assignmentEnvelope (Q g R E B : ℕ) : ℕ :=
  (range Q).sup fun t => assignmentStepCost Q g R t E B B B B B B

theorem assignmentEnvelope_poly (Q g R E : ℕ) : PolyBound (assignmentEnvelope Q g R E) := by
  unfold assignmentEnvelope
  apply PolyBound.sup
  intro i _
  exact assignmentStepCost_poly Q g R i E

theorem assignmentStep_le_envelope {Q g R t E K FC d b m J B : ℕ} (ht : t<Q)
    (hK : K≤B) (hf : FC≤B) (hd : d≤B) (hb : b≤B) (hm : m≤B) (hJ : J≤B) :
    assignmentStepCost Q g R t E K FC d b m J≤assignmentEnvelope Q g R E B :=
  (assignmentStepCost_le Q g R t E K FC d b m J B hK hf hd hb hm hJ).trans (le_sup (f:=fun t => assignmentStepCost Q g R t E B B B B B B) (mem_range.mpr ht))

end TruthMines.Core.Complexity.SubexponentialSAT.LeafRegisters
