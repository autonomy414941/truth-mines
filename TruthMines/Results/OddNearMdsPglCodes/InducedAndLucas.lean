module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.Data.Nat.Choose.Lucas
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Nat.Prime.Factorial
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.LinearAlgebra.Span.Basic
public import TruthMines.Results.OddNearMdsPglCodes.BasePClassification
public import TruthMines.Results.OddNearMdsPglCodes.Defs

/-!
# Induced `PGL(2, q)` Actions, Vandermonde Projections, and Base-`p` Weight Sets

This module proves:
1. **Induced-representation reduction (`exists_diagRescale_canonical_invariant`)**: Every monomial
   action of `PGL(2, F)` over an odd finite field `F` inducing the natural Möbius action on
   `PG(1, F)` is diagonally conjugate to a canonical twisted action `canonicalPglAction deg detPow`
   with `Even deg` and `deg < |F| - 1`.
2. **Vandermonde diagonal projection (`projOp`)** and **Lucas's theorem (`choose_cast_ne_zero_iff`)**.
3. **Exclusion of `deg = 0`** and **weight-set extraction** for `6`-dimensional invariant codes
   over odd finite fields of order `q ≥ 7`, concluding via `baseP_weightSet_classification` that
   `q = 9` and the code is diagonally rescaling-equivalent to `canonicalCode9 F`
   (`odd_pgl_invariant_dim_6_classification`).
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.OddNearMdsPglCodes

open scoped BigOperators MatrixGroups

section FiniteFieldFacts

variable {F : Type*} [Field F] [Fintype F]

lemma card_ge_3_of_odd (hodd : Odd (Fintype.card F)) : 3 ≤ Fintype.card F := by
  have h2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
  obtain ⟨half, hhalf⟩ := hodd
  omega

lemma ringChar_prime_and_card_pow :
    ∃ height : ℕ, (ringChar F).Prime ∧ 1 ≤ height ∧ Fintype.card F = (ringChar F) ^ height := by
  obtain ⟨height, hprime, hcard⟩ := FiniteField.card F (ringChar F)
  exact ⟨height.val, hprime, height.pos, by simpa [Nat.card_eq_fintype_card] using hcard⟩

lemma ringChar_odd_of_odd_card (hodd : Odd (Fintype.card F)) : Odd (ringChar F) := by
  obtain ⟨height, hprime, hpos, hcard⟩ := ringChar_prime_and_card_pow (F := F)
  rcases hprime.eq_two_or_odd' with h2 | hoddP
  · exfalso
    rw [h2] at hcard
    have heven : Even (Fintype.card F) := by
      rw [hcard]
      exact Even.pow_of_ne_zero even_two (by omega)
    exact (Nat.not_even_iff_odd.mpr hodd) heven
  · exact hoddP

lemma neg_one_ne_one_of_odd (hodd : Odd (Fintype.card F)) : (-1 : F) ≠ 1 := by
  intro heq
  have h2Zero : ((2 : ℕ) : F) = 0 := by
    have hadd : (1 : F) + 1 = 0 := by
      have := congr_arg (fun x : F => x + 1) heq
      simpa using this.symm
    simpa [Nat.cast_ofNat, one_add_one_eq_two] using hadd
  have hdvd : ringChar F ∣ 2 := (CharP.cast_eq_zero_iff F (ringChar F) 2).mp h2Zero
  have hoddChar : Odd (ringChar F) := ringChar_odd_of_odd_card hodd
  obtain ⟨_, hprime, _, _⟩ := ringChar_prime_and_card_pow (F := F)
  have hle : ringChar F ≤ 2 := Nat.le_of_dvd (by omega) hdvd
  obtain ⟨half, hhalf⟩ := hoddChar
  have h2Le := hprime.two_le
  omega

lemma card_cast_eq_zero : (Fintype.card F : F) = 0 := by
  obtain ⟨height, _, hpos, hcard⟩ := ringChar_prime_and_card_pow (F := F)
  rw [hcard, Nat.cast_pow, CharP.cast_eq_zero F (ringChar F), zero_pow (by omega)]

lemma card_units_cast : ((Fintype.card F - 1 : ℕ) : F) = -1 := by
  have hge : 1 ≤ Fintype.card F := Fintype.card_pos
  rw [Nat.cast_sub hge, Nat.cast_one, card_cast_eq_zero, zero_sub]

end FiniteFieldFacts

section InducedAction

variable {F : Type*} [Field F]

/-- The unique nonzero scalar factor of `action` at `(elem, pt)`. -/
noncomputable def actionFactor (action : PglMonomialAction F) (elem : PGL2 F) (pt : ProjLine F) :
    Fˣ :=
  Classical.choose (action.monomial elem pt)

lemma action_apply (action : PglMonomialAction F) (elem : PGL2 F) (vec : ProjLine F → F)
    (pt : ProjLine F) :
    action.act elem vec pt = (actionFactor action elem pt : F) * vec (pglMobiusAct elem⁻¹ pt) :=
  Classical.choose_spec (action.monomial elem pt) vec

lemma actionFactor_one (action : PglMonomialAction F) (pt : ProjLine F) :
    actionFactor action 1 pt = 1 := by
  apply Units.ext
  have hspec := action_apply action 1 (fun _ => 1) pt
  rw [map_one] at hspec
  change (1 : F) = (actionFactor action 1 pt : F) * 1 at hspec
  simpa using hspec.symm

lemma actionFactor_mul (action : PglMonomialAction F) (elemLeft elemRight : PGL2 F)
    (pt : ProjLine F) :
    actionFactor action (elemLeft * elemRight) pt =
      actionFactor action elemLeft pt *
        actionFactor action elemRight (pglMobiusAct elemLeft⁻¹ pt) := by
  apply Units.ext
  have hleft := action_apply action (elemLeft * elemRight) (fun _ => 1) pt
  have hrightA := action_apply action elemLeft (action.act elemRight (fun _ => 1)) pt
  have hrightB := action_apply action elemRight (fun _ => 1) (pglMobiusAct elemLeft⁻¹ pt)
  rw [map_mul, LinearEquiv.mul_apply, hrightA, hrightB] at hleft
  simpa using hleft.symm

variable [Fintype F]

lemma actionFactor_canonicalPglAction {deg detPow : ℕ}
    (hmod : 2 * detPow ≡ deg [MOD Fintype.card F - 1]) (mat : GL2 F) (pt : ProjLine F) :
    (actionFactor (canonicalPglAction deg detPow hmod) (Matrix.ProjGenLinGroup.mk mat) pt : F) =
      ((mat.det : F) ^ detPow) * (cocycleVal mat⁻¹ pt) ^ deg := by
  have hspec := action_apply (canonicalPglAction deg detPow hmod)
    (Matrix.ProjGenLinGroup.mk mat) (fun _ => 1) pt
  change twistedFun deg detPow mat (fun _ => 1) pt =
    (actionFactor (canonicalPglAction deg detPow hmod) (Matrix.ProjGenLinGroup.mk mat) pt : F) * 1
    at hspec
  simpa [twistedFun] using hspec.symm

lemma actionFactor_trans_none_eq_one (hodd : Odd (Fintype.card F))
    (action : PglMonomialAction F) (shift : F) :
    actionFactor action (Matrix.ProjGenLinGroup.mk (transMat shift)) none = 1 := by
  have hne : (-1 : F) - 1 ≠ 0 := sub_ne_zero.mpr (neg_one_ne_one_of_odd hodd)
  let negUnit : Fˣ := -1
  let preShift : F := shift / ((-1 : F) - 1)
  have hcomm := diagMat_transMat_commutator negUnit preShift
  have hval : ((negUnit : F) - 1) * preShift = shift := by
    simp [negUnit, preShift, mul_div_cancel₀ _ hne]
  rw [hval] at hcomm
  let dElem := Matrix.ProjGenLinGroup.mk (diagMat negUnit)
  let tElem := Matrix.ProjGenLinGroup.mk (transMat preShift)
  have hdFix : ∀ elem : PGL2 F, pglMobiusAct elem⁻¹ none = none →
      ∀ other : PGL2 F, pglMobiusAct other⁻¹ none = none →
        actionFactor action (elem * other) none =
          actionFactor action elem none * actionFactor action other none := by
    intro elem he other _
    rw [actionFactor_mul, he]
  have hdNone : pglMobiusAct dElem⁻¹ none = none := by
    rw [← map_inv, pglMobiusAct_mk, diagMat_inv, mobiusAct_diagMat_none]
  have hdInvNone : pglMobiusAct (dElem⁻¹)⁻¹ none = none := by
    rw [inv_inv, pglMobiusAct_mk, mobiusAct_diagMat_none]
  have htNone : pglMobiusAct tElem⁻¹ none = none := by
    rw [← map_inv, pglMobiusAct_mk, transMat_inv, mobiusAct_transMat_none]
  have htInvNone : pglMobiusAct (tElem⁻¹)⁻¹ none = none := by
    rw [inv_inv, pglMobiusAct_mk, mobiusAct_transMat_none]
  have hdtNone : pglMobiusAct (dElem * tElem)⁻¹ none = none := by
    rw [mul_inv_rev, pglMobiusAct_mul, hdNone, htNone]
  have hdtdNone : pglMobiusAct (dElem * tElem * dElem⁻¹)⁻¹ none = none := by
    rw [mul_inv_rev, pglMobiusAct_mul, hdtNone, hdInvNone]
  have hmkComm : Matrix.ProjGenLinGroup.mk (transMat shift) = dElem * tElem * dElem⁻¹ * tElem⁻¹ := by
    rw [← hcomm, map_mul, map_mul, map_mul, map_inv, map_inv]
  have hinvFactor : ∀ elem : PGL2 F, pglMobiusAct elem⁻¹ none = none →
      actionFactor action elem⁻¹ none = (actionFactor action elem none)⁻¹ := by
    intro elem he
    apply eq_inv_of_mul_eq_one_right
    have hmul := actionFactor_mul action elem elem⁻¹ none
    rw [mul_inv_cancel, actionFactor_one, he] at hmul
    exact hmul.symm
  rw [hmkComm, hdFix _ hdtdNone _ htInvNone, hdFix _ hdtNone _ hdInvNone, hdFix _ hdNone _ htNone,
    hinvFactor dElem hdNone, hinvFactor tElem htNone]
  rw [mul_right_comm (actionFactor action dElem none), mul_inv_cancel, one_mul, mul_inv_cancel]

lemma actionFactor_diag_pow (action : PglMonomialAction F) :
    ∃ expK : ℕ, ∀ alpha : Fˣ,
      actionFactor action (Matrix.ProjGenLinGroup.mk (diagMat alpha)) none = alpha ^ expK := by
  classical
  obtain ⟨gen, hgen⟩ := IsCyclic.exists_generator (α := Fˣ)
  have hhom : ∀ alpha beta : Fˣ,
      actionFactor action (Matrix.ProjGenLinGroup.mk (diagMat (alpha * beta))) none =
        actionFactor action (Matrix.ProjGenLinGroup.mk (diagMat alpha)) none *
          actionFactor action (Matrix.ProjGenLinGroup.mk (diagMat beta)) none := by
    intro alpha beta
    rw [diagMat_mul, map_mul, actionFactor_mul, ← map_inv, pglMobiusAct_mk, diagMat_inv,
      mobiusAct_diagMat_none]
  have hpowHom : ∀ (alpha : Fˣ) (exp : ℕ),
      actionFactor action (Matrix.ProjGenLinGroup.mk (diagMat (alpha ^ exp))) none =
        (actionFactor action (Matrix.ProjGenLinGroup.mk (diagMat alpha)) none) ^ exp := by
    intro alpha exp
    induction exp with
    | zero => simp [actionFactor_one]
    | succ prev ih => rw [pow_succ, hhom, ih, pow_succ]
  have hexistsNat : ∀ unit : Fˣ, ∃ exp : ℕ, gen ^ exp = unit := by
    intro unit
    obtain ⟨zExp, hz⟩ := hgen unit
    have hordPos : 0 < orderOf gen := orderOf_pos gen
    have hnat : gen ^ ((zExp % (orderOf gen : ℤ)).toNat) = unit := by
      rw [← hz, ← zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))]
      exact zpow_mod_orderOf gen zExp
    exact ⟨(zExp % (orderOf gen : ℤ)).toNat, hnat⟩
  obtain ⟨expK, hexpK⟩ := hexistsNat (actionFactor action (Matrix.ProjGenLinGroup.mk (diagMat gen)) none)
  refine ⟨expK, fun alpha => ?_⟩
  obtain ⟨rep, rfl⟩ := hexistsNat alpha
  rw [hpowHom, ← hexpK, ← pow_mul, ← pow_mul, mul_comm]

lemma unit_pow_eq_of_modEq {alpha : Fˣ} {expLeft expRight : ℕ}
    (hmod : expLeft ≡ expRight [MOD Fintype.card F - 1]) :
    alpha ^ expLeft = alpha ^ expRight := by
  classical
  have hcard : Fintype.card Fˣ = Fintype.card F - 1 := Fintype.card_units F
  rcases le_total expRight expLeft with hle | hle
  · obtain ⟨quot, hquot⟩ := (Nat.modEq_iff_dvd' hle).mp hmod.symm
    have heq : expLeft = expRight + Fintype.card Fˣ * quot := by rw [hcard]; omega
    rw [heq, pow_add, pow_mul alpha (Fintype.card Fˣ) quot, pow_card_eq_one, one_pow, mul_one]
  · obtain ⟨quot, hquot⟩ := (Nat.modEq_iff_dvd' hle).mp hmod
    have heq : expRight = expLeft + Fintype.card Fˣ * quot := by rw [hcard]; omega
    rw [heq, pow_add, pow_mul alpha (Fintype.card Fˣ) quot, pow_card_eq_one, one_pow, mul_one]

/-- **Lemma `lem:induced`**: Any `PGL(2, F)` monomial action over an odd finite field `F` is
diagonally conjugate to a canonical twisted action `canonicalPglAction deg detPow hmod` with
`Even deg` and `deg < |F| - 1`. -/
theorem exists_diagRescale_canonical_invariant
    (hodd : Odd (Fintype.card F)) (action : PglMonomialAction F)
    (code : Submodule F (ProjLine F → F)) (hinv : IsPglInvariant action code) :
    ∃ (deg detPow : ℕ) (hmod : 2 * detPow ≡ deg [MOD Fintype.card F - 1])
      (canonCode : Submodule F (ProjLine F → F)),
      Even deg ∧ deg < Fintype.card F - 1 ∧
        IsDiagRescaleEquiv code canonCode ∧
        IsPglInvariant (canonicalPglAction deg detPow hmod) canonCode := by
  classical
  have hcardGe : 3 ≤ Fintype.card F := card_ge_3_of_odd hodd
  have hmodPos : 0 < Fintype.card F - 1 := by omega
  obtain ⟨expK, hexpK⟩ := actionFactor_diag_pow action
  let detPow : ℕ := (Fintype.card F - 1) - expK % (Fintype.card F - 1)
  let deg : ℕ := (2 * detPow) % (Fintype.card F - 1)
  have hmod : 2 * detPow ≡ deg [MOD Fintype.card F - 1] := (Nat.mod_modEq _ _).symm
  have hdegLt : deg < Fintype.card F - 1 := Nat.mod_lt _ hmodPos
  have hdegEven : Even deg := by
    have hdvd : 2 ∣ Fintype.card F - 1 := by
      obtain ⟨half, hhalf⟩ := hodd
      exact ⟨half, by omega⟩
    rw [Nat.even_iff]
    change (2 * detPow % (Fintype.card F - 1)) % 2 = 0
    rw [Nat.mod_mod_of_dvd _ hdvd, Nat.mul_mod_right]
  let canon := canonicalPglAction deg detPow hmod
  have hborelEq : ∀ elem : PGL2 F, pglMobiusAct elem none = none →
      actionFactor action elem none = actionFactor canon elem none := by
    intro elem hfix
    induction elem using Matrix.ProjGenLinGroup.induction_on with
    | mk mat =>
        rw [pglMobiusAct_mk] at hfix
        have hcZero : mat.val 1 0 = 0 := by
          by_contra hne
          unfold mobiusAct vecOfProj projOfVec at hfix
          simp [Matrix.mulVec, dotProduct, hne] at hfix
        have hdet : mat.val 0 0 * mat.val 1 1 ≠ 0 := by
          have hd := mat.det_ne_zero
          rw [Matrix.det_fin_two, hcZero, mul_zero, sub_zero] at hd
          exact hd
        have ha : mat.val 0 0 ≠ 0 := left_ne_zero_of_mul hdet
        have hd : mat.val 1 1 ≠ 0 := right_ne_zero_of_mul hdet
        let unit : Fˣ := Units.mk0 (mat.val 1 1) hd
        let alpha : Fˣ := Units.mk0 (mat.val 0 0 / mat.val 1 1) (div_ne_zero ha hd)
        let shift : F := mat.val 0 1 / mat.val 0 0
        have hfac : mat = Matrix.GeneralLinearGroup.scalar (Fin 2) unit * diagMat alpha * transMat shift := by
          ext row col
          fin_cases row <;> fin_cases col
          · simp [unit, alpha, Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply,
              diagMat, transMat, Matrix.mul_apply, mul_div_cancel₀ _ hd]
          · simp [unit, alpha, shift, Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply,
              diagMat, transMat, Matrix.mul_apply, mul_div_cancel₀ _ hd, mul_div_cancel₀ _ ha]
          · simp [unit, alpha, Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply,
              diagMat, transMat, Matrix.mul_apply, hcZero]
          · simp [unit, alpha, Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply,
              diagMat, transMat, Matrix.mul_apply]
        have hmkEq : Matrix.ProjGenLinGroup.mk mat =
            Matrix.ProjGenLinGroup.mk (diagMat alpha) * Matrix.ProjGenLinGroup.mk (transMat shift) := by
          have hsc : Matrix.ProjGenLinGroup.mk (Matrix.GeneralLinearGroup.scalar (Fin 2) unit) = 1 := by
            rw [Matrix.ProjGenLinGroup.mk_eq_one, Matrix.GeneralLinearGroup.center_eq_range_scalar]
            exact ⟨unit, rfl⟩
          rw [hfac, map_mul, map_mul, hsc, one_mul]
        rw [hmkEq, actionFactor_mul, actionFactor_mul]
        have hdNone : pglMobiusAct (Matrix.ProjGenLinGroup.mk (diagMat alpha))⁻¹ none = none := by
          rw [← map_inv, pglMobiusAct_mk, diagMat_inv, mobiusAct_diagMat_none]
        rw [hdNone, actionFactor_trans_none_eq_one hodd action shift,
          actionFactor_trans_none_eq_one hodd canon shift, mul_one, mul_one, hexpK alpha]
        apply Units.ext
        rw [actionFactor_canonicalPglAction hmod (diagMat alpha) none, det_diagMat, diagMat_inv,
          cocycleVal_diagMat_none]
        have hpowEq : alpha ^ deg = alpha ^ (2 * detPow) := unit_pow_eq_of_modEq hmod.symm
        have hpowSum : alpha ^ (detPow + expK % (Fintype.card F - 1)) = 1 := by
          have hsumEq : detPow + expK % (Fintype.card F - 1) = Fintype.card Fˣ := by
            rw [Fintype.card_units F]
            have hremLt : expK % (Fintype.card F - 1) < Fintype.card F - 1 := Nat.mod_lt _ hmodPos
            omega
          rw [hsumEq, pow_card_eq_one]
        have hpowRem : alpha ^ expK = alpha ^ (expK % (Fintype.card F - 1)) :=
          unit_pow_eq_of_modEq (Nat.mod_modEq expK _).symm
        have hunitEq : alpha ^ expK = alpha ^ detPow * (alpha⁻¹) ^ deg := by
          rw [hpowRem, inv_pow, hpowEq, show 2 * detPow = detPow + detPow by omega, pow_add]
          have hinvDet : (alpha ^ detPow)⁻¹ = alpha ^ (expK % (Fintype.card F - 1)) := by
            apply inv_eq_of_mul_eq_one_right
            rw [← pow_add]
            exact hpowSum
          rw [mul_inv, ← mul_assoc, mul_inv_cancel, one_mul, hinvDet]
        simpa [Units.val_pow_eq_pow_val] using congr_arg Units.val hunitEq
  let pglPt : ProjLine F → PGL2 F := fun pt => Matrix.ProjGenLinGroup.mk (glToPoint pt)
  have hpglPt : ∀ pt : ProjLine F, pglMobiusAct (pglPt pt) none = pt := fun pt =>
    mobiusAct_glToPoint_none pt
  have hpglPtInv : ∀ pt : ProjLine F, pglMobiusAct (pglPt pt)⁻¹ pt = none := fun pt => by
    have h := pglMobiusAct_inv_mul (pglPt pt) none
    rwa [hpglPt pt] at h
  let scale : ProjLine F → Fˣ := fun pt =>
    actionFactor canon (pglPt pt) pt * (actionFactor action (pglPt pt) pt)⁻¹
  have hintertwine : ∀ (elem : PGL2 F) (vec : ProjLine F → F),
      diagRescaleMap scale (action.act elem vec) = canon.act elem (diagRescaleMap scale vec) := by
    intro elem vec
    ext pt
    change (scale pt : F) * action.act elem vec pt = canon.act elem (diagRescaleMap scale vec) pt
    rw [action_apply action, action_apply canon]
    set ptPrev := pglMobiusAct elem⁻¹ pt
    change (scale pt : F) * ((actionFactor action elem pt : F) * vec ptPrev) =
      (actionFactor canon elem pt : F) * ((scale ptPrev : F) * vec ptPrev)
    let borelElem : PGL2 F := (pglPt pt)⁻¹ * elem * pglPt ptPrev
    have hborelFix : pglMobiusAct borelElem none = none := by
      dsimp [borelElem]
      rw [pglMobiusAct_mul, pglMobiusAct_mul, hpglPt ptPrev, pglMobiusAct_mul_inv, hpglPtInv pt]
    have hprodEq : pglPt pt * borelElem = elem * pglPt ptPrev := by
      dsimp [borelElem]; group
    have hfacAct :
        actionFactor action (pglPt pt) pt * actionFactor action borelElem none =
          actionFactor action elem pt * actionFactor action (pglPt ptPrev) ptPrev := by
      have hL := actionFactor_mul action (pglPt pt) borelElem pt
      have hR := actionFactor_mul action elem (pglPt ptPrev) pt
      rw [hprodEq, hR, hpglPtInv pt] at hL
      exact hL.symm
    have hfacCan :
        actionFactor canon (pglPt pt) pt * actionFactor canon borelElem none =
          actionFactor canon elem pt * actionFactor canon (pglPt ptPrev) ptPrev := by
      have hL := actionFactor_mul canon (pglPt pt) borelElem pt
      have hR := actionFactor_mul canon elem (pglPt ptPrev) pt
      rw [hprodEq, hR, hpglPtInv pt] at hL
      exact hL.symm
    have hborelSame := hborelEq borelElem hborelFix
    have hunitMatch : scale pt * actionFactor action elem pt = actionFactor canon elem pt * scale ptPrev := by
      dsimp [scale]
      have hA : actionFactor action borelElem none =
          (actionFactor action (pglPt pt) pt)⁻¹ *
            (actionFactor action elem pt * actionFactor action (pglPt ptPrev) ptPrev) :=
        eq_inv_mul_of_mul_eq hfacAct
      have hC : actionFactor canon borelElem none =
          (actionFactor canon (pglPt pt) pt)⁻¹ *
            (actionFactor canon elem pt * actionFactor canon (pglPt ptPrev) ptPrev) :=
        eq_inv_mul_of_mul_eq hfacCan
      rw [hA, hC] at hborelSame
      calc
        actionFactor canon (pglPt pt) pt * (actionFactor action (pglPt pt) pt)⁻¹ *
            actionFactor action elem pt
            = actionFactor canon (pglPt pt) pt *
                ((actionFactor action (pglPt pt) pt)⁻¹ *
                  (actionFactor action elem pt * actionFactor action (pglPt ptPrev) ptPrev)) *
                (actionFactor action (pglPt ptPrev) ptPrev)⁻¹ := by group
        _ = actionFactor canon (pglPt pt) pt *
              ((actionFactor canon (pglPt pt) pt)⁻¹ *
                (actionFactor canon elem pt * actionFactor canon (pglPt ptPrev) ptPrev)) *
              (actionFactor action (pglPt ptPrev) ptPrev)⁻¹ := by rw [hborelSame]
        _ = actionFactor canon elem pt *
              (actionFactor canon (pglPt ptPrev) ptPrev *
                (actionFactor action (pglPt ptPrev) ptPrev)⁻¹) := by group
    have hcast := congr_arg Units.val hunitMatch
    simp only [Units.val_mul] at hcast
    calc
      (scale pt : F) * ((actionFactor action elem pt : F) * vec ptPrev)
          = ((scale pt : F) * (actionFactor action elem pt : F)) * vec ptPrev := by ring
      _ = ((actionFactor canon elem pt : F) * (scale ptPrev : F)) * vec ptPrev := by rw [hcast]
      _ = (actionFactor canon elem pt : F) * ((scale ptPrev : F) * vec ptPrev) := by ring
  let canonCode := Submodule.map (diagRescaleMap scale).toLinearMap code
  refine ⟨deg, detPow, hmod, canonCode, hdegEven, hdegLt, ⟨scale, rfl⟩, ?_⟩
  rintro elem _ ⟨vec, hvec, rfl⟩
  change canon.act elem (diagRescaleMap scale vec) ∈ canonCode
  rw [← hintertwine elem vec]
  exact ⟨action.act elem vec, hinv elem hvec, rfl⟩

end InducedAction

section VandermondeAndLucas

variable {F : Type*} [Field F] [Fintype F]

lemma sum_units_pow [DecidableEq F] (exp : ℕ) :
    ∑ alpha : Fˣ, (alpha : F) ^ exp = if (Fintype.card F - 1) ∣ exp then -1 else 0 := by
  have hcard : Fintype.card Fˣ = Fintype.card F - 1 := Fintype.card_units F
  split_ifs with hdvd
  · obtain ⟨quot, rfl⟩ := hdvd
    have hall : ∀ alpha : Fˣ, (alpha : F) ^ ((Fintype.card F - 1) * quot) = 1 := by
      intro alpha
      have hu : alpha ^ ((Fintype.card F - 1) * quot) = 1 := by
        rw [← hcard, pow_mul, pow_card_eq_one, one_pow]
      simpa [Units.val_pow_eq_pow_val] using congr_arg Units.val hu
    simp only [hall, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, hcard]
    exact card_units_cast
  · obtain ⟨gen, hgen⟩ := IsCyclic.exists_generator (α := Fˣ)
    have hgenPowNe : (gen : F) ^ exp ≠ 1 := by
      intro heq
      have hu : gen ^ exp = 1 := Units.ext (by simpa using heq)
      have hordDvd : orderOf gen ∣ exp := orderOf_dvd_of_pow_eq_one hu
      have hordEq : orderOf gen = Fintype.card F - 1 := by
        rw [← hcard, ← Nat.card_eq_fintype_card, orderOf_eq_card_of_forall_mem_zpowers hgen]
      exact hdvd (hordEq ▸ hordDvd)
    have hshift :
        (gen : F) ^ exp * ∑ alpha : Fˣ, (alpha : F) ^ exp = ∑ alpha : Fˣ, (alpha : F) ^ exp := by
      rw [Finset.mul_sum]
      refine Fintype.sum_equiv (Equiv.mulLeft gen) _ _ fun alpha => ?_
      simp [mul_pow]
    have hzero : ((gen : F) ^ exp - 1) * ∑ alpha : Fˣ, (alpha : F) ^ exp = 0 := by
      rw [sub_mul, one_mul, hshift, sub_self]
    exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hgenPowNe)

lemma sum_geom_units [DecidableEq F] (unit : Fˣ) :
    ∑ exp ∈ Finset.range (Fintype.card F - 1), (unit : F) ^ exp = if unit = 1 then -1 else 0 := by
  split_ifs with heq
  · subst heq
    simp only [Units.val_one, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    exact card_units_cast
  · have hne : (unit : F) - 1 ≠ 0 := sub_ne_zero.mpr (fun h => heq (Units.ext h))
    have hgeom :
        ((unit : F) - 1) * ∑ exp ∈ Finset.range (Fintype.card F - 1), (unit : F) ^ exp =
          (unit : F) ^ (Fintype.card F - 1) - 1 := by
      rw [mul_comm]
      exact geom_sum_mul (unit : F) (Fintype.card F - 1)
    have hpowOne : (unit : F) ^ (Fintype.card F - 1) = 1 := by
      have hu : unit ^ Fintype.card Fˣ = 1 := pow_card_eq_one
      rw [Fintype.card_units F] at hu
      simpa [Units.val_pow_eq_pow_val] using congr_arg Units.val hu
    rw [hpowOne, sub_self] at hgeom
    exact (mul_eq_zero.mp hgeom).resolve_left hne

/-- Indicator vector at `some 0` in `ProjLine F → F`. -/
noncomputable def deltaZero : ProjLine F → F := by
  classical
  exact Pi.single (some 0) 1

/-- Indicator vector at `none` (`∞`) in `ProjLine F → F`. -/
noncomputable def deltaInf : ProjLine F → F := by
  classical
  exact Pi.single none 1

/-- Vandermonde diagonal projection onto weight `exp` inside the twisted representation `M_deg`. -/
noncomputable def projOp (deg detPow exp : ℕ) (vec : ProjLine F → F) : ProjLine F → F := by
  classical
  exact - ∑ alpha : Fˣ,
    (((alpha⁻¹ : Fˣ) : F) ^ detPow * (alpha : F) ^ exp) •
      twistedFun deg detPow (diagMat alpha) vec

lemma projOp_add (deg detPow exp : ℕ) (vecLeft vecRight : ProjLine F → F) :
    projOp deg detPow exp (vecLeft + vecRight) =
      projOp deg detPow exp vecLeft + projOp deg detPow exp vecRight := by
  classical
  ext pt
  simp only [projOp, Pi.add_apply, Pi.neg_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    twistedFun, mul_add, Finset.sum_add_distrib, neg_add]

lemma projOp_sub (deg detPow exp : ℕ) (vecLeft vecRight : ProjLine F → F) :
    projOp deg detPow exp (vecLeft - vecRight) =
      projOp deg detPow exp vecLeft - projOp deg detPow exp vecRight := by
  classical
  ext pt
  simp only [projOp, Pi.sub_apply, Pi.neg_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    twistedFun, mul_sub, Finset.sum_sub_distrib, neg_sub]
  ring

lemma projOp_smul (deg detPow exp : ℕ) (scalar : F) (vec : ProjLine F → F) :
    projOp deg detPow exp (scalar • vec) = scalar • projOp deg detPow exp vec := by
  classical
  ext pt
  simp only [projOp, Pi.neg_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, twistedFun]
  rw [mul_neg, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun alpha _ => by ring

lemma projOp_sum {ι : Type*} (deg detPow exp : ℕ) (finset : Finset ι)
    (family : ι → ProjLine F → F) :
    projOp deg detPow exp (∑ idx ∈ finset, family idx) =
      ∑ idx ∈ finset, projOp deg detPow exp (family idx) := by
  classical
  induction finset using Finset.induction_on with
  | empty =>
      ext pt
      simp [projOp, twistedFun]
  | insert elem rest hnot ih =>
      rw [Finset.sum_insert hnot, projOp_add, ih, Finset.sum_insert hnot]

lemma projOp_mem_of_invariant {deg detPow : ℕ}
    (hmod : 2 * detPow ≡ deg [MOD Fintype.card F - 1])
    {code : Submodule F (ProjLine F → F)}
    (hinv : IsPglInvariant (canonicalPglAction deg detPow hmod) code)
    (exp : ℕ) {vec : ProjLine F → F} (hvec : vec ∈ code) :
    projOp deg detPow exp vec ∈ code := by
  classical
  unfold projOp
  apply Submodule.neg_mem
  apply Submodule.sum_mem
  intro alpha _
  apply Submodule.smul_mem
  exact hinv (Matrix.ProjGenLinGroup.mk (diagMat alpha)) hvec

lemma projOp_apply_some_zero {deg detPow exp : ℕ} (hexp : exp < Fintype.card F - 1)
    (vec : ProjLine F → F) :
    projOp deg detPow exp vec (some 0) = if exp = 0 then vec (some 0) else 0 := by
  classical
  simp only [projOp, Pi.neg_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    twistedFun, det_diagMat, diagMat_inv, cocycleVal_diagMat_some, mobiusAct_diagMat_some,
    one_pow, mul_one, mul_zero]
  have hterm : ∀ alpha : Fˣ,
      ((alpha⁻¹ : Fˣ) : F) ^ detPow * (alpha : F) ^ exp * ((alpha : F) ^ detPow * vec (some 0)) =
        (alpha : F) ^ exp * vec (some 0) := by
    intro alpha
    calc
      ((alpha⁻¹ : Fˣ) : F) ^ detPow * (alpha : F) ^ exp * ((alpha : F) ^ detPow * vec (some 0))
          = ((((alpha⁻¹ : Fˣ) : F) * (alpha : F)) ^ detPow) * ((alpha : F) ^ exp * vec (some 0)) := by
            rw [mul_pow]; ring
      _ = (alpha : F) ^ exp * vec (some 0) := by simp
  simp only [hterm, ← Finset.sum_mul, sum_units_pow]
  have hdvdIff : (Fintype.card F - 1) ∣ exp ↔ exp = 0 := by
    constructor
    · intro hdvd
      rcases Nat.eq_zero_or_pos exp with rfl | hpos
      · rfl
      · have hle := Nat.le_of_dvd hpos hdvd
        omega
    · rintro rfl; exact dvd_zero _
  by_cases he : exp = 0
  · rw [ite_eq_left (hdvdIff.mpr he), ite_eq_left he]; simp
  · rw [ite_eq_right (mt hdvdIff.mp he), ite_eq_right he]; simp

lemma projOp_apply_none {deg detPow exp : ℕ} (hdeg : deg < Fintype.card F - 1)
    (hexp : exp < Fintype.card F - 1) (vec : ProjLine F → F) :
    projOp deg detPow exp vec none = if exp = deg then vec none else 0 := by
  classical
  simp only [projOp, Pi.neg_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    twistedFun, det_diagMat, diagMat_inv, cocycleVal_diagMat_none, mobiusAct_diagMat_none]
  have hterm : ∀ alpha : Fˣ,
      ((alpha⁻¹ : Fˣ) : F) ^ detPow * (alpha : F) ^ exp *
          ((alpha : F) ^ detPow * ((alpha⁻¹ : Fˣ) : F) ^ deg * vec none) =
        (alpha : F) ^ (exp + (Fintype.card F - 1) - deg) * vec none := by
    intro alpha
    have hpowDeg : ((alpha⁻¹ : Fˣ) : F) ^ deg = (alpha : F) ^ ((Fintype.card F - 1) - deg) := by
      have hu : alpha ^ (Fintype.card F - 1) = 1 := by
        rw [← Fintype.card_units F]; exact pow_card_eq_one
      have hmul : alpha ^ deg * alpha ^ ((Fintype.card F - 1) - deg) = 1 := by
        rw [← pow_add, Nat.add_sub_of_le (le_of_lt hdeg), hu]
      have hinvEq : (alpha⁻¹) ^ deg = alpha ^ ((Fintype.card F - 1) - deg) := by
        rw [inv_pow]
        exact inv_eq_of_mul_eq_one_right hmul
      simpa [Units.val_pow_eq_pow_val] using congr_arg Units.val hinvEq
    have hexpAdd : exp + (Fintype.card F - 1) - deg = exp + ((Fintype.card F - 1) - deg) := by omega
    rw [hexpAdd, pow_add, ← hpowDeg]
    calc
      ((alpha⁻¹ : Fˣ) : F) ^ detPow * (alpha : F) ^ exp *
          ((alpha : F) ^ detPow * ((alpha⁻¹ : Fˣ) : F) ^ deg * vec none)
          = ((((alpha⁻¹ : Fˣ) : F) * (alpha : F)) ^ detPow) *
              ((alpha : F) ^ exp * ((alpha⁻¹ : Fˣ) : F) ^ deg * vec none) := by
            rw [mul_pow]; ring
      _ = (alpha : F) ^ exp * ((alpha⁻¹ : Fˣ) : F) ^ deg * vec none := by simp
  simp only [hterm, ← Finset.sum_mul, sum_units_pow]
  have hdvdIff : (Fintype.card F - 1) ∣ (exp + (Fintype.card F - 1) - deg) ↔ exp = deg := by
    constructor
    · rintro ⟨quot, hquot⟩
      have hlt : exp + (Fintype.card F - 1) - deg < 2 * (Fintype.card F - 1) := by omega
      have hpos : 0 < exp + (Fintype.card F - 1) - deg := by omega
      have hqOne : quot = 1 := by
        rcases Nat.eq_zero_or_pos quot with rfl | hqPos
        · omega
        · by_contra hne
          have hge2 : 2 ≤ quot := by omega
          have hmul : (Fintype.card F - 1) * 2 ≤ (Fintype.card F - 1) * quot :=
            Nat.mul_le_mul_left _ hge2
          omega
      rw [hqOne, mul_one] at hquot
      omega
    · rintro rfl
      have hsub : exp + (Fintype.card F - 1) - exp = Fintype.card F - 1 := by omega
      rw [hsub]
  by_cases he : exp = deg
  · rw [ite_eq_left (hdvdIff.mpr he), ite_eq_left he]; simp
  · rw [ite_eq_right (mt hdvdIff.mp he), ite_eq_right he]; simp

/-- Fourier coefficient of `vec` at weight `exp`. -/
noncomputable def fourierCoeff (exp : ℕ) (vec : ProjLine F → F) : F := by
  classical
  exact - ∑ beta : Fˣ, ((beta⁻¹ : Fˣ) : F) ^ exp * vec (some (beta : F))

lemma projOp_apply_some_ne_zero (deg detPow exp : ℕ) (vec : ProjLine F → F)
    {elem : F} (hne : elem ≠ 0) :
    projOp deg detPow exp vec (some elem) = fourierCoeff exp vec * elem ^ exp := by
  classical
  let uElem : Fˣ := Units.mk0 elem hne
  simp only [projOp, fourierCoeff, Pi.neg_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    twistedFun, det_diagMat, diagMat_inv, cocycleVal_diagMat_some, mobiusAct_diagMat_some,
    one_pow, mul_one]
  rw [neg_mul, Finset.sum_mul]
  congr 1
  have hterm : ∀ alpha : Fˣ,
      ((alpha⁻¹ : Fˣ) : F) ^ detPow * (alpha : F) ^ exp *
          ((alpha : F) ^ detPow * vec (some (((alpha⁻¹ : Fˣ) : F) * elem))) =
        (alpha : F) ^ exp * vec (some (((alpha⁻¹ : Fˣ) : F) * elem)) := by
    intro alpha
    calc
      ((alpha⁻¹ : Fˣ) : F) ^ detPow * (alpha : F) ^ exp *
          ((alpha : F) ^ detPow * vec (some (((alpha⁻¹ : Fˣ) : F) * elem)))
          = ((((alpha⁻¹ : Fˣ) : F) * (alpha : F)) ^ detPow) *
              ((alpha : F) ^ exp * vec (some (((alpha⁻¹ : Fˣ) : F) * elem))) := by
            rw [mul_pow]; ring
      _ = (alpha : F) ^ exp * vec (some (((alpha⁻¹ : Fˣ) : F) * elem)) := by simp
  simp only [hterm]
  let reindex : Fˣ ≃ Fˣ :=
    { toFun := fun alpha => alpha⁻¹ * uElem
      invFun := fun beta => uElem * beta⁻¹
      left_inv := fun alpha => by group
      right_inv := fun beta => by group }
  refine Fintype.sum_equiv reindex _ _ fun alpha => ?_
  have hval : (reindex alpha : F) = ((alpha⁻¹ : Fˣ) : F) * elem := by
    simp [reindex, uElem]
  have hinvPow : (((reindex alpha)⁻¹ : Fˣ) : F) ^ exp * elem ^ exp = (alpha : F) ^ exp := by
    have hu : (reindex alpha)⁻¹ * uElem = alpha := by
      dsimp [reindex]
      rw [mul_inv, inv_inv, mul_assoc, inv_mul_cancel, mul_one]
    have hcast : (((reindex alpha)⁻¹ : Fˣ) : F) * elem = (alpha : F) := by
      simpa [uElem] using congr_arg Units.val hu
    rw [← mul_pow, hcast]
  rw [hval]
  calc
    (alpha : F) ^ exp * vec (some (((alpha⁻¹ : Fˣ) : F) * elem))
        = ((((reindex alpha)⁻¹ : Fˣ) : F) ^ exp * elem ^ exp) *
            vec (some (((alpha⁻¹ : Fˣ) : F) * elem)) := by rw [hinvPow]
    _ = (((reindex alpha)⁻¹ : Fˣ) : F) ^ exp *
          vec (some (((alpha⁻¹ : Fˣ) : F) * elem)) * elem ^ exp := by ring

lemma projOp_eq_smul_monomEval_of_ne {deg detPow exp : ℕ}
    (hdeg : deg < Fintype.card F - 1) (hexp : exp < Fintype.card F - 1)
    (hneZero : exp ≠ 0) (hneDeg : exp ≠ deg) (vec : ProjLine F → F) :
    projOp deg detPow exp vec = fourierCoeff exp vec • monomEval deg exp := by
  ext pt
  cases pt with
  | none =>
      rw [projOp_apply_none hdeg hexp, Pi.smul_apply, smul_eq_mul]
      simp [monomEval, hneDeg]
  | some elem =>
      by_cases hz : elem = 0
      · subst hz
        rw [projOp_apply_some_zero hexp, Pi.smul_apply, smul_eq_mul]
        simp [monomEval, hneZero, zero_pow hneZero]
      · rw [projOp_apply_some_ne_zero deg detPow exp vec hz, Pi.smul_apply, smul_eq_mul]
        rfl

lemma projOp_zero_decomp {deg detPow : ℕ} (hdeg : deg < Fintype.card F - 1)
    (hdegPos : 0 < deg) (vec : ProjLine F → F) :
    projOp deg detPow 0 vec =
      fourierCoeff 0 vec • monomEval deg 0 + (vec (some 0) - fourierCoeff 0 vec) • deltaZero := by
  classical
  have hmodPos : 0 < Fintype.card F - 1 := by omega
  ext pt
  cases pt with
  | none =>
      rw [projOp_apply_none hdeg hmodPos]
      simp [monomEval, deltaZero, show 0 ≠ deg by omega]
  | some elem =>
      by_cases hz : elem = 0
      · subst hz
        rw [projOp_apply_some_zero hmodPos]
        simp [monomEval, deltaZero]
      · rw [projOp_apply_some_ne_zero deg detPow 0 vec hz]
        simp [monomEval, deltaZero, hz]

lemma projOp_deg_decomp {deg detPow : ℕ} (hdeg : deg < Fintype.card F - 1)
    (hdegPos : 0 < deg) (vec : ProjLine F → F) :
    projOp deg detPow deg vec =
      fourierCoeff deg vec • monomEval deg deg + (vec none - fourierCoeff deg vec) • deltaInf := by
  classical
  ext pt
  cases pt with
  | none =>
      rw [projOp_apply_none hdeg hdeg]
      simp [monomEval, deltaInf]
  | some elem =>
      by_cases hz : elem = 0
      · subst hz
        rw [projOp_apply_some_zero hdeg]
        simp [monomEval, deltaInf, show deg ≠ 0 by omega, zero_pow (show deg ≠ 0 by omega)]
      · rw [projOp_apply_some_ne_zero deg detPow deg vec hz]
        simp [monomEval, deltaInf]

lemma projOp_zero_deg_zero_decomp {detPow : ℕ} (hmodPos : 0 < Fintype.card F - 1)
    (vec : ProjLine F → F) :
    projOp 0 detPow 0 vec =
      fourierCoeff 0 vec • monomEval 0 0 +
        (vec (some 0) - fourierCoeff 0 vec) • deltaZero +
        (vec none - fourierCoeff 0 vec) • deltaInf := by
  classical
  ext pt
  cases pt with
  | none =>
      rw [projOp_apply_none hmodPos hmodPos]
      simp [monomEval, deltaZero, deltaInf]
  | some elem =>
      by_cases hz : elem = 0
      · subst hz
        rw [projOp_apply_some_zero hmodPos]
        simp [monomEval, deltaZero, deltaInf]
      · rw [projOp_apply_some_ne_zero 0 detPow 0 vec hz]
        simp [monomEval, deltaZero, deltaInf, hz]

lemma sum_projOp {deg detPow : ℕ} (hdeg : deg < Fintype.card F - 1) (vec : ProjLine F → F) :
    ∑ exp ∈ Finset.range (Fintype.card F - 1), projOp deg detPow exp vec = vec := by
  classical
  ext pt
  rw [Finset.sum_apply]
  cases pt with
  | none =>
      have hterm : ∀ exp ∈ Finset.range (Fintype.card F - 1),
          projOp deg detPow exp vec none = if exp = deg then vec none else 0 := fun exp hexp =>
        projOp_apply_none hdeg (Finset.mem_range.mp hexp) vec
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
      simp [hdeg]
  | some elem =>
      by_cases hz : elem = 0
      · subst hz
        have hterm : ∀ exp ∈ Finset.range (Fintype.card F - 1),
            projOp deg detPow exp vec (some 0) = if exp = 0 then vec (some 0) else 0 := fun exp hexp =>
          projOp_apply_some_zero (Finset.mem_range.mp hexp) vec
        rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
        have hpos : 0 < Fintype.card F - 1 := by omega
        simp [hpos]
      · let uElem : Fˣ := Units.mk0 elem hz
        have hterm : ∀ exp ∈ Finset.range (Fintype.card F - 1),
            projOp deg detPow exp vec (some elem) =
              - ∑ beta : Fˣ, ((uElem * beta⁻¹ : Fˣ) : F) ^ exp * vec (some (beta : F)) := by
          intro exp _
          rw [projOp_apply_some_ne_zero deg detPow exp vec hz]
          unfold fourierCoeff
          rw [neg_mul, Finset.sum_mul]
          congr 1
          refine Finset.sum_congr rfl fun beta _ => ?_
          simp only [Units.val_mul, mul_pow, uElem, Units.val_mk0]
          ring
        rw [Finset.sum_congr rfl hterm, Finset.sum_neg_distrib, Finset.sum_comm]
        have hinner : ∀ beta : Fˣ,
            ∑ exp ∈ Finset.range (Fintype.card F - 1),
                ((uElem * beta⁻¹ : Fˣ) : F) ^ exp * vec (some (beta : F)) =
              if beta = uElem then -vec (some elem) else 0 := by
          intro beta
          rw [← Finset.sum_mul, sum_geom_units (uElem * beta⁻¹)]
          have heqIff : uElem * beta⁻¹ = 1 ↔ beta = uElem := by
            constructor
            · intro h
              calc
                beta = (uElem * beta⁻¹) * beta := by rw [h, one_mul]
                _ = uElem := by group
            · rintro rfl; exact mul_inv_cancel uElem
          by_cases hb : beta = uElem
          · rw [ite_eq_left (heqIff.mpr hb), ite_eq_left hb, hb]; simp [uElem]
          · rw [ite_eq_right (mt heqIff.mp hb), ite_eq_right hb]; simp
        simp only [hinner, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, neg_neg]

lemma projOp_monomEval {deg detPow exp target : ℕ}
    (hdeg : deg < Fintype.card F - 1) (hexp : exp < Fintype.card F - 1)
    (htarget : target < Fintype.card F - 1) :
    projOp deg detPow target (monomEval (F := F) deg exp) =
      if exp = target then monomEval (F := F) deg target else 0 := by
  classical
  have h4 : fourierCoeff target (monomEval (F := F) deg exp) = if exp = target then 1 else 0 := by
    unfold fourierCoeff
    have hterm : ∀ beta : Fˣ,
        ((beta⁻¹ : Fˣ) : F) ^ target * monomEval deg exp (some (beta : F)) =
          (beta : F) ^ (exp + (Fintype.card F - 1) - target) := by
      intro beta
      have hpowT : ((beta⁻¹ : Fˣ) : F) ^ target = (beta : F) ^ ((Fintype.card F - 1) - target) := by
        have hu : beta ^ (Fintype.card F - 1) = 1 := by
          rw [← Fintype.card_units F]; exact pow_card_eq_one
        have hmul : beta ^ target * beta ^ ((Fintype.card F - 1) - target) = 1 := by
          rw [← pow_add, Nat.add_sub_of_le (le_of_lt htarget), hu]
        have hinvEq : (beta⁻¹) ^ target = beta ^ ((Fintype.card F - 1) - target) := by
          rw [inv_pow]; exact inv_eq_of_mul_eq_one_right hmul
        simpa [Units.val_pow_eq_pow_val] using congr_arg Units.val hinvEq
      have hexpAdd : exp + (Fintype.card F - 1) - target = exp + ((Fintype.card F - 1) - target) := by
        omega
      rw [hexpAdd, pow_add, ← hpowT]
      change ((beta⁻¹ : Fˣ) : F) ^ target * (beta : F) ^ exp = _
      ring
    simp only [hterm, sum_units_pow]
    have hdvdIff : (Fintype.card F - 1) ∣ (exp + (Fintype.card F - 1) - target) ↔ exp = target := by
      constructor
      · rintro ⟨quot, hquot⟩
        have hlt : exp + (Fintype.card F - 1) - target < 2 * (Fintype.card F - 1) := by omega
        have hpos : 0 < exp + (Fintype.card F - 1) - target := by omega
        have hqOne : quot = 1 := by
          rcases Nat.eq_zero_or_pos quot with rfl | hqPos
          · omega
          · by_contra hne
            have hge2 : 2 ≤ quot := by omega
            have hmul : (Fintype.card F - 1) * 2 ≤ (Fintype.card F - 1) * quot :=
              Nat.mul_le_mul_left _ hge2
            omega
        rw [hqOne, mul_one] at hquot
        omega
      · rintro rfl
        have hsub : exp + (Fintype.card F - 1) - exp = Fintype.card F - 1 := by omega
        rw [hsub]
    by_cases he : exp = target
    · rw [ite_eq_left (hdvdIff.mpr he), ite_eq_left he]; simp
    · rw [ite_eq_right (mt hdvdIff.mp he), ite_eq_right he]; simp
  ext pt
  cases pt with
  | none =>
      rw [projOp_apply_none hdeg htarget]
      by_cases het : exp = target
      · subst het; by_cases htd : exp = deg <;> simp [monomEval, htd]
      · by_cases htd : target = deg
        · subst htd; simp [monomEval, het]
        · simp [het, htd]
  | some elem =>
      by_cases hz : elem = 0
      · subst hz
        rw [projOp_apply_some_zero htarget]
        by_cases het : exp = target
        · subst het; by_cases htZero : exp = 0 <;> simp [monomEval, htZero, zero_pow]
        · by_cases htZero : target = 0
          · subst htZero; simp [monomEval, het, zero_pow het]
          · simp [het, htZero]
      · rw [projOp_apply_some_ne_zero deg detPow target _ hz, h4]
        split_ifs <;> simp [monomEval]

lemma projOp_deltaZero {deg detPow target : ℕ}
    (hdeg : deg < Fintype.card F - 1) (htarget : target < Fintype.card F - 1) :
    projOp deg detPow target (deltaZero (F := F)) = if target = 0 then deltaZero else 0 := by
  classical
  ext pt
  cases pt with
  | none =>
      rw [projOp_apply_none hdeg htarget]
      split_ifs <;> simp [deltaZero]
  | some elem =>
      by_cases hz : elem = 0
      · subst hz
        rw [projOp_apply_some_zero htarget]
        split_ifs <;> simp [deltaZero]
      · rw [projOp_apply_some_ne_zero deg detPow target _ hz]
        have h4 : fourierCoeff target (deltaZero (F := F)) = 0 := by
          unfold fourierCoeff deltaZero
          have hsum : ∑ beta : Fˣ, ((beta⁻¹ : Fˣ) : F) ^ target *
              Pi.single (M := fun _ => F) (some (0 : F)) (1 : F) (some (beta : F)) = 0 := by
            refine Finset.sum_eq_zero fun beta _ => ?_
            have hne : (some (beta : F) : ProjLine F) ≠ some 0 := by
              intro h; exact beta.ne_zero (Option.some.inj h)
            simp [hne]
          simp
        rw [h4, zero_mul]
        split_ifs <;> simp [deltaZero, hz]

lemma projOp_deltaInf {deg detPow target : ℕ}
    (hdeg : deg < Fintype.card F - 1) (htarget : target < Fintype.card F - 1) :
    projOp deg detPow target (deltaInf (F := F)) = if target = deg then deltaInf else 0 := by
  classical
  ext pt
  cases pt with
  | none =>
      rw [projOp_apply_none hdeg htarget]
      split_ifs <;> simp [deltaInf]
  | some elem =>
      by_cases hz : elem = 0
      · subst hz
        rw [projOp_apply_some_zero htarget]
        split_ifs <;> simp [deltaInf]
      · rw [projOp_apply_some_ne_zero deg detPow target _ hz]
        have h4 : fourierCoeff target (deltaInf (F := F)) = 0 := by
          unfold fourierCoeff deltaInf
          simp
        rw [h4, zero_mul]
        split_ifs <;> simp [deltaInf]

lemma linearIndependent_monomEval {deg : ℕ} (hdeg : deg < Fintype.card F - 1) :
    LinearIndependent F (fun idx : Fin (Fintype.card F - 1) => monomEval (F := F) deg idx.val) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro coeff hsum target
  have hproj := congr_arg (projOp deg 0 target.val) hsum
  rw [projOp_sum] at hproj
  have hzeroProj : projOp deg 0 target.val (0 : ProjLine F → F) = 0 := by
    ext pt; simp [projOp, twistedFun]
  rw [hzeroProj] at hproj
  have hterm : ∀ idx : Fin (Fintype.card F - 1),
      projOp deg 0 target.val (coeff idx • monomEval (F := F) deg idx.val) =
        if idx = target then coeff target • monomEval (F := F) deg target.val else 0 := by
    intro idx
    rw [projOp_smul, projOp_monomEval hdeg idx.isLt target.isLt]
    by_cases hfin : idx = target
    · subst hfin; simp
    · have hvalNe : idx.val ≠ target.val := fun h => hfin (Fin.ext h)
      simp [hfin, hvalNe]
  simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hproj
  have heval := congr_fun hproj (some 1)
  simpa [monomEval] using heval

/-- **Lucas's theorem** in divisibility form: `prime ∣ C(high, low) ↔ ¬ DigitLe prime low high`. -/
theorem prime_dvd_choose_iff_not_digitLe {prime high low : ℕ} (hprime : prime.Prime) :
    prime ∣ Nat.choose high low ↔ ¬ DigitLe prime low high := by
  have : Fact prime.Prime := ⟨hprime⟩
  induction hsum : high + low using Nat.strong_induction_on generalizing high low with
  | h total ih =>
      rcases Nat.eq_zero_or_pos high with rfl | hhighPos
      · cases low with
        | zero =>
            simp only [Nat.choose_zero_right]
            constructor
            · intro hdvd; exact absurd hdvd (Nat.Prime.not_dvd_one hprime)
            · intro hnot; exact absurd (fun _ => le_rfl) hnot
        | succ prev =>
            simp only [Nat.choose_zero_succ, dvd_zero, true_iff]
            intro hle
            have := digitLe_le hprime.one_lt hle
            omega
      · have hlucas := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := prime) (n := high) (k := low)
        have hdvdMod : prime ∣ Nat.choose high low ↔
            prime ∣ Nat.choose (high % prime) (low % prime) * Nat.choose (high / prime) (low / prime) := by
          rw [Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero]
          exact ⟨fun h => by rw [← hlucas, h], fun h => by rw [hlucas, h]⟩
        rw [hdvdMod, hprime.dvd_mul]
        have hremIff : prime ∣ Nat.choose (high % prime) (low % prime) ↔ ¬ (low % prime ≤ high % prime) := by
          by_cases hle : low % prime ≤ high % prime
          · simp only [hle, not_true_eq_false, iff_false]
            intro hdvd
            have hfac := Nat.choose_mul_factorial_mul_factorial hle
            have hdvdFac : prime ∣ (high % prime).factorial := by
              rw [← hfac]
              exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hdvd _) _
            have hge := (Nat.Prime.dvd_factorial hprime).mp hdvdFac
            have hlt := Nat.mod_lt high hprime.pos
            omega
          · simp only [hle, not_false_eq_true, iff_true]
            rw [Nat.choose_eq_zero_of_lt (by omega)]
            exact dvd_zero _
        have hdivLt : high / prime + low / prime < total := by
          have hltH : high / prime < high := Nat.div_lt_self hhighPos hprime.one_lt
          have hleL : low / prime ≤ low := Nat.div_le_self low prime
          omega
        have hdivIff : prime ∣ Nat.choose (high / prime) (low / prime) ↔
            ¬ DigitLe prime (low / prime) (high / prime) :=
          ih (high / prime + low / prime) hdivLt rfl
        rw [hremIff, hdivIff]
        have hsplit : DigitLe prime low high ↔
            low % prime ≤ high % prime ∧ DigitLe prime (low / prime) (high / prime) := by
          constructor
          · intro hle
            refine ⟨by simpa [DigitLe] using hle 0, fun idx => ?_⟩
            simpa [pow_succ', Nat.div_div_eq_div_mul] using hle (idx + 1)
          · rintro ⟨hrem, hdiv⟩ idx
            cases idx with
            | zero => simpa using hrem
            | succ prev => simpa [pow_succ', Nat.div_div_eq_div_mul] using hdiv prev
        rw [hsplit]
        tauto

lemma choose_cast_ne_zero_iff {high low : ℕ} :
    (Nat.choose high low : F) ≠ 0 ↔ DigitLe (ringChar F) low high := by
  obtain ⟨_, hprime, _, _⟩ := ringChar_prime_and_card_pow (F := F)
  rw [ne_eq, CharP.cast_eq_zero_iff F (ringChar F), prime_dvd_choose_iff_not_digitLe hprime, not_not]

lemma twistedFun_swapMat_monomEval {deg detPow exp : ℕ}
    (hdeg : deg < Fintype.card F - 1) (hexp : exp < Fintype.card F - 1) :
    twistedFun deg detPow (swapMat F) (monomEval deg exp) =
      ((-1 : F) ^ detPow) • monomEval deg ((deg + (Fintype.card F - 1) - exp) % (Fintype.card F - 1)) := by
  classical
  set target := (deg + (Fintype.card F - 1) - exp) % (Fintype.card F - 1)
  have hmodPos : 0 < Fintype.card F - 1 := by omega
  have htargetZero : target = 0 ↔ exp = deg := by
    dsimp [target]
    rw [← Nat.dvd_iff_mod_eq_zero]
    constructor
    · rintro ⟨quot, hquot⟩
      have hlt : deg + (Fintype.card F - 1) - exp < 2 * (Fintype.card F - 1) := by omega
      have hpos : 0 < deg + (Fintype.card F - 1) - exp := by omega
      have hqOne : quot = 1 := by
        rcases Nat.eq_zero_or_pos quot with rfl | hqPos
        · omega
        · by_contra hne
          have hge2 : 2 ≤ quot := by omega
          have hmul : (Fintype.card F - 1) * 2 ≤ (Fintype.card F - 1) * quot :=
            Nat.mul_le_mul_left _ hge2
          omega
      rw [hqOne, mul_one] at hquot
      omega
    · rintro rfl
      have hsub : exp + (Fintype.card F - 1) - exp = Fintype.card F - 1 := by omega
      rw [hsub]
  have htargetDeg : target = deg ↔ exp = 0 := by
    dsimp [target]
    constructor
    · intro hEq
      have hmodEq : deg + (Fintype.card F - 1) - exp ≡ deg [MOD Fintype.card F - 1] := by
        change (deg + (Fintype.card F - 1) - exp) % (Fintype.card F - 1) = deg % (Fintype.card F - 1)
        rw [hEq, Nat.mod_eq_of_lt hdeg]
      have hadd : (deg + (Fintype.card F - 1) - exp) + exp ≡ deg + exp [MOD Fintype.card F - 1] :=
        Nat.ModEq.add_right exp hmodEq
      have hcancel : deg + (Fintype.card F - 1) - exp + exp = deg + (Fintype.card F - 1) := by omega
      rw [hcancel] at hadd
      have hdegMod : deg + (Fintype.card F - 1) ≡ deg [MOD Fintype.card F - 1] := by
        change (deg + (Fintype.card F - 1)) % _ = deg % _
        rw [Nat.add_mod_right]
      have hexpMod : 0 ≡ exp [MOD Fintype.card F - 1] :=
        Nat.ModEq.add_left_cancel' deg (hdegMod.symm.trans hadd)
      change 0 % _ = exp % _ at hexpMod
      rw [Nat.zero_mod, Nat.mod_eq_of_lt hexp] at hexpMod
      exact hexpMod.symm
    · rintro rfl
      rw [Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt hdeg]
  ext pt
  cases pt with
  | none =>
      unfold twistedFun
      rw [det_swapMat, swapMat_inv, cocycleVal_swapMat_none, mobiusAct_swapMat_none]
      simp only [one_pow, mul_one, Pi.smul_apply, smul_eq_mul, monomEval]
      split_ifs with ht
      · have hexpZero : exp = 0 := htargetDeg.mp ht
        subst hexpZero; simp
      · have hexpNe : exp ≠ 0 := fun h => ht (htargetDeg.mpr h)
        simp [zero_pow hexpNe]
  | some elem =>
      by_cases hz : elem = 0
      · subst hz
        unfold twistedFun
        rw [det_swapMat, swapMat_inv, cocycleVal_swapMat_some_zero, mobiusAct_swapMat_some_zero]
        simp only [one_pow, mul_one, Pi.smul_apply, smul_eq_mul, monomEval]
        split_ifs with hed
        · have htZero : target = 0 := htargetZero.mpr hed
          rw [htZero]; simp
        · have htNe : target ≠ 0 := fun h => hed (htargetZero.mp h)
          simp [zero_pow htNe]
      · unfold twistedFun
        rw [det_swapMat, swapMat_inv, cocycleVal_swapMat_some_ne_zero hz,
          mobiusAct_swapMat_some_ne_zero hz]
        simp only [Pi.smul_apply, smul_eq_mul, monomEval]
        have hpowMatch : elem ^ deg * (elem⁻¹) ^ exp = elem ^ target := by
          let uElem : Fˣ := Units.mk0 elem hz
          have hu : uElem ^ (target + exp) = uElem ^ deg := by
            apply unit_pow_eq_of_modEq
            have hadd : target + exp ≡ (deg + (Fintype.card F - 1) - exp) + exp [MOD Fintype.card F - 1] :=
              Nat.ModEq.add_right exp (Nat.mod_modEq _ _)
            have hcancel : deg + (Fintype.card F - 1) - exp + exp = deg + (Fintype.card F - 1) := by omega
            rw [hcancel] at hadd
            refine hadd.trans ?_
            change (deg + (Fintype.card F - 1)) % _ = deg % _
            rw [Nat.add_mod_right]
          have hval : elem ^ target * elem ^ exp = elem ^ deg := by
            have := congr_arg Units.val hu
            simpa [uElem, pow_add] using this
          rw [← hval, inv_pow, mul_assoc, mul_inv_cancel₀ (pow_ne_zero exp hz), mul_one]
        rw [mul_assoc, hpowMatch]

omit [Fintype F] in
lemma twistedFun_swapMat_deltaZero (deg detPow : ℕ) :
    twistedFun deg detPow (swapMat F) (deltaZero (F := F)) =
      ((-1 : F) ^ detPow) • deltaInf := by
  classical
  ext pt
  unfold twistedFun
  rw [det_swapMat, swapMat_inv]
  cases pt with
  | none =>
      rw [cocycleVal_swapMat_none, mobiusAct_swapMat_none]
      simp [deltaZero, deltaInf]
  | some elem =>
      by_cases hz : elem = 0
      · subst hz
        rw [cocycleVal_swapMat_some_zero, mobiusAct_swapMat_some_zero]
        simp [deltaZero, deltaInf]
      · rw [cocycleVal_swapMat_some_ne_zero hz, mobiusAct_swapMat_some_ne_zero hz]
        have hne : (some elem⁻¹ : ProjLine F) ≠ some 0 := by
          intro h; exact inv_ne_zero hz (Option.some.inj h)
        simp [deltaZero, deltaInf, Pi.single_eq_of_ne hne]

omit [Fintype F] in
lemma twistedFun_swapMat_deltaInf (deg detPow : ℕ) :
    twistedFun deg detPow (swapMat F) (deltaInf (F := F)) =
      ((-1 : F) ^ detPow) • deltaZero := by
  classical
  ext pt
  unfold twistedFun
  rw [det_swapMat, swapMat_inv]
  cases pt with
  | none =>
      rw [cocycleVal_swapMat_none, mobiusAct_swapMat_none]
      simp [deltaZero, deltaInf]
  | some elem =>
      by_cases hz : elem = 0
      · subst hz
        rw [cocycleVal_swapMat_some_zero, mobiusAct_swapMat_some_zero]
        simp [deltaZero, deltaInf]
      · rw [cocycleVal_swapMat_some_ne_zero hz, mobiusAct_swapMat_some_ne_zero hz]
        simp [deltaZero, deltaInf, hz]

omit [Fintype F] in
lemma twistedFun_transMat_neg_one_monomEval_le {deg detPow exp : ℕ} (hle : exp ≤ deg) :
    twistedFun deg detPow (transMat (-1 : F)) (monomEval deg exp) =
      ∑ sub ∈ Finset.range (exp + 1), (Nat.choose exp sub : F) • monomEval deg sub := by
  ext pt
  cases pt with
  | none =>
      simp only [twistedFun, det_transMat, transMat_inv, neg_neg, cocycleVal_transMat_none,
        mobiusAct_transMat_none, Units.val_one, one_pow, mul_one, one_mul, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, monomEval]
      have hterm : ∀ sub ∈ Finset.range (exp + 1),
          (Nat.choose exp sub : F) * (if sub = deg then (1 : F) else 0) =
            if sub = deg then (Nat.choose exp deg : F) else 0 := by
        intro sub _; split_ifs with hs
        · subst hs; simp
        · simp
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
      by_cases heq : exp = deg
      · subst heq; simp
      · have hnot : deg ∉ Finset.range (exp + 1) := by simp; omega
        simp [heq, hnot]
  | some elem =>
      simp only [twistedFun, det_transMat, transMat_inv, neg_neg, cocycleVal_transMat_some,
        mobiusAct_transMat_some, Units.val_one, one_pow, mul_one, one_mul, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, monomEval]
      rw [add_pow]
      refine Finset.sum_congr rfl fun sub _ => by simp [mul_comm]

omit [Fintype F] in
lemma twistedFun_transMat_neg_one_monomEval_gt {deg detPow exp : ℕ} (hgt : deg < exp) :
    twistedFun deg detPow (transMat (-1 : F)) (monomEval deg exp) =
      (∑ sub ∈ Finset.range (exp + 1), (Nat.choose exp sub : F) • monomEval deg sub) -
        (Nat.choose exp deg : F) • deltaInf := by
  classical
  ext pt
  cases pt with
  | none =>
      simp only [twistedFun, det_transMat, transMat_inv, neg_neg, cocycleVal_transMat_none,
        mobiusAct_transMat_none, Units.val_one, one_pow, mul_one, one_mul, Pi.sub_apply,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul, monomEval, deltaInf, Pi.single_eq_same]
      have hterm : ∀ sub ∈ Finset.range (exp + 1),
          (Nat.choose exp sub : F) * (if sub = deg then (1 : F) else 0) =
            if sub = deg then (Nat.choose exp deg : F) else 0 := by
        intro sub _; split_ifs with hs
        · subst hs; simp
        · simp
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
      have hmem : deg ∈ Finset.range (exp + 1) := Finset.mem_range.mpr (by omega)
      simp [show exp ≠ deg by omega, hmem]
  | some elem =>
      simp only [twistedFun, det_transMat, transMat_inv, neg_neg, cocycleVal_transMat_some,
        mobiusAct_transMat_some, Units.val_one, one_pow, mul_one, one_mul, Pi.sub_apply,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul, monomEval, deltaInf]
      simp only [Pi.single_eq_of_ne (show (some elem : ProjLine F) ≠ none by simp),
        mul_zero, sub_zero]
      rw [add_pow]
      refine Finset.sum_congr rfl fun sub _ => by simp [mul_comm]

lemma projOp_transMat_neg_one_monomEval_ne_deg {deg detPow exp sub : ℕ}
    (hdeg : deg < Fintype.card F - 1) (hexp : exp < Fintype.card F - 1)
    (hle : sub ≤ exp) (hneDeg : sub ≠ deg) :
    projOp deg detPow sub (twistedFun deg detPow (transMat (-1 : F)) (monomEval deg exp)) =
      (Nat.choose exp sub : F) • monomEval deg sub := by
  have hsubLt : sub < Fintype.card F - 1 := by omega
  have hsumProj :
      projOp deg detPow sub
          (∑ idx ∈ Finset.range (exp + 1), (Nat.choose exp idx : F) • monomEval (F := F) deg idx) =
        (Nat.choose exp sub : F) • monomEval (F := F) deg sub := by
    rw [projOp_sum]
    have hterm : ∀ idx ∈ Finset.range (exp + 1),
        projOp deg detPow sub ((Nat.choose exp idx : F) • monomEval (F := F) deg idx) =
          if idx = sub then (Nat.choose exp sub : F) • monomEval (F := F) deg sub else 0 := by
      intro idx hidx
      have hidxLt : idx < Fintype.card F - 1 := by
        have := Finset.mem_range.mp hidx; omega
      rw [projOp_smul, projOp_monomEval hdeg hidxLt hsubLt]
      split_ifs with heq
      · subst heq; rfl
      · simp
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    have hmem : sub ∈ Finset.range (exp + 1) := Finset.mem_range.mpr (by omega)
    simp [hmem]
  rcases le_or_gt exp deg with hleD | hgtD
  · rw [twistedFun_transMat_neg_one_monomEval_le hleD, hsumProj]
  · rw [twistedFun_transMat_neg_one_monomEval_gt hgtD, projOp_sub, hsumProj, projOp_smul,
      projOp_deltaInf hdeg hsubLt, ite_eq_right hneDeg, smul_zero, sub_zero]

lemma projOp_transMat_neg_one_monomEval_eq_deg {deg detPow exp : ℕ}
    (hdeg : deg < Fintype.card F - 1) (hexp : exp < Fintype.card F - 1) (hgt : deg < exp) :
    projOp deg detPow deg (twistedFun deg detPow (transMat (-1 : F)) (monomEval deg exp)) =
      (Nat.choose exp deg : F) • (monomEval deg deg - deltaInf) := by
  rw [twistedFun_transMat_neg_one_monomEval_gt hgt, projOp_sub, projOp_sum, projOp_smul,
    projOp_deltaInf hdeg hdeg, ite_eq_left rfl]
  have hterm : ∀ idx ∈ Finset.range (exp + 1),
      projOp deg detPow deg ((Nat.choose exp idx : F) • monomEval (F := F) deg idx) =
        if idx = deg then (Nat.choose exp deg : F) • monomEval (F := F) deg deg else 0 := by
    intro idx hidx
    have hidxLt : idx < Fintype.card F - 1 := by
      have := Finset.mem_range.mp hidx; omega
    rw [projOp_smul, projOp_monomEval hdeg hidxLt hdeg]
    split_ifs with heq
    · subst heq; rfl
    · simp
  have hmem : deg ∈ Finset.range (exp + 1) := Finset.mem_range.mpr (by omega)
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq', ite_eq_left hmem, smul_sub]

end VandermondeAndLucas

section WeightExtraction

variable {F : Type*} [Field F] [Fintype F]

/-- Fast dimension bound for a submodule contained in the span of a `Fin k`-indexed family. -/
lemma finrank_le_of_le_span_range {k : ℕ} {code : Submodule F (ProjLine F → F)}
    (fam : Fin k → ProjLine F → F)
    (hle : code ≤ Submodule.span F (Set.range fam)) :
    Module.finrank F code ≤ k := by
  have hrange : LinearMap.range (Fintype.linearCombination F fam) = Submodule.span F (Set.range fam) :=
    Fintype.range_linearCombination F fam
  calc
    Module.finrank F code ≤ Module.finrank F (Submodule.span F (Set.range fam)) :=
      Submodule.finrank_mono hle
    _ = Module.finrank F (LinearMap.range (Fintype.linearCombination F fam)) := by rw [hrange]
    _ ≤ Module.finrank F (Fin k → F) := LinearMap.finrank_range_le _
    _ = k := by simp

lemma deltaInf_not_mem_of_finrank_lt {deg detPow : ℕ}
    (hmod : 2 * detPow ≡ deg [MOD Fintype.card F - 1])
    {code : Submodule F (ProjLine F → F)}
    (hinv : IsPglInvariant (canonicalPglAction deg detPow hmod) code)
    (hlt : Module.finrank F code < Fintype.card F + 1) :
    deltaInf (F := F) ∉ code := by
  classical
  intro hmemInf
  have hsingle : ∀ pt : ProjLine F, Pi.single pt (1 : F) ∈ code := by
    intro pt
    have himg : twistedFun deg detPow (glToPoint pt) deltaInf ∈ code :=
      hinv (Matrix.ProjGenLinGroup.mk (glToPoint pt)) hmemInf
    let coeff : F := ((glToPoint pt).det : F) ^ detPow * (cocycleVal (glToPoint pt)⁻¹ pt) ^ deg
    have hcoeffNe : coeff ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ (glToPoint pt).det.ne_zero)
        (pow_ne_zero _ (cocycleVal_ne_zero _ _))
    have heq : twistedFun deg detPow (glToPoint pt) deltaInf = coeff • Pi.single pt (1 : F) := by
      ext target
      simp only [twistedFun, Pi.smul_apply, smul_eq_mul, deltaInf]
      by_cases hpt : target = pt
      · subst hpt
        have hback : mobiusAct (glToPoint target)⁻¹ target = none := by
          have h := mobiusAct_mul (glToPoint target)⁻¹ (glToPoint target) none
          rw [inv_mul_cancel, mobiusAct_one, mobiusAct_glToPoint_none] at h
          exact h.symm
        simp [hback, coeff]
      · have hbackNe : mobiusAct (glToPoint pt)⁻¹ target ≠ none := by
          intro hzero
          apply hpt
          have := congr_arg (mobiusAct (glToPoint pt)) hzero
          rw [← mobiusAct_mul, mul_inv_cancel, mobiusAct_one, mobiusAct_glToPoint_none] at this
          exact this
        simp [Pi.single_eq_of_ne hbackNe, Pi.single_eq_of_ne hpt]
    rw [heq] at himg
    have hsmul := code.smul_mem coeff⁻¹ himg
    simpa [smul_smul, inv_mul_cancel₀ hcoeffNe] using hsmul
  have htop : code = ⊤ := by
    rw [eq_top_iff]
    intro vec _
    have hdecomp : vec = ∑ pt : ProjLine F, vec pt • Pi.single pt (1 : F) := by
      ext pt; simp [Finset.sum_apply, Pi.single_apply]
    rw [hdecomp]
    exact Submodule.sum_mem _ fun pt _ => code.smul_mem _ (hsingle pt)
  have hrank : Module.finrank F code = Fintype.card F + 1 := by
    rw [htop, finrank_top, Module.finrank_pi_fintype]
    simp [Module.finrank_self, Fintype.card_option]
  omega

lemma deltaZero_not_mem_of_finrank_lt {deg detPow : ℕ}
    (hmod : 2 * detPow ≡ deg [MOD Fintype.card F - 1])
    {code : Submodule F (ProjLine F → F)}
    (hinv : IsPglInvariant (canonicalPglAction deg detPow hmod) code)
    (hlt : Module.finrank F code < Fintype.card F + 1) :
    deltaZero (F := F) ∉ code := by
  intro hmemZero
  have himg : twistedFun deg detPow (swapMat F) deltaZero ∈ code :=
    hinv (Matrix.ProjGenLinGroup.mk (swapMat F)) hmemZero
  rw [twistedFun_swapMat_deltaZero] at himg
  have hne : ((-1 : F) ^ detPow) ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
  have hinf : deltaInf (F := F) ∈ code := by
    have := code.smul_mem (((-1 : F) ^ detPow)⁻¹) himg
    simpa [smul_smul, inv_mul_cancel₀ hne] using this
  exact deltaInf_not_mem_of_finrank_lt hmod hinv hlt hinf

lemma deg_ne_zero_of_dim_6 (hodd : Odd (Fintype.card F)) (hq : 7 ≤ Fintype.card F)
    {detPow : ℕ} (hmod : 2 * detPow ≡ 0 [MOD Fintype.card F - 1])
    {code : Submodule F (ProjLine F → F)}
    (hinv : IsPglInvariant (canonicalPglAction 0 detPow hmod) code)
    (hrank : Module.finrank F code = 6) : False := by
  classical
  have hmodPos : 0 < Fintype.card F - 1 := by omega
  have hexistsNz : ∃ exp : ℕ, 1 ≤ exp ∧ exp < Fintype.card F - 1 ∧
      monomEval (F := F) 0 exp ∈ code := by
    by_contra hnone
    push Not at hnone
    let triple : Fin 3 → ProjLine F → F := ![monomEval 0 0, deltaZero, deltaInf]
    have hleSpan : code ≤ Submodule.span F (Set.range triple) := by
      intro vec hvec
      rw [← sum_projOp (deg := 0) (detPow := detPow) hmodPos vec]
      apply Submodule.sum_mem
      intro exp hexp
      have hexpLt := Finset.mem_range.mp hexp
      rcases Nat.eq_zero_or_pos exp with rfl | hpos
      · rw [projOp_zero_deg_zero_decomp hmodPos vec]
        refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
        · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)
        · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)
        · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨2, rfl⟩)
      · have hprojEq := projOp_eq_smul_monomEval_of_ne (detPow := detPow) hmodPos hexpLt
          (by omega) (by omega) vec
        have hprojMem : projOp 0 detPow exp vec ∈ code := projOp_mem_of_invariant hmod hinv exp hvec
        rw [hprojEq] at hprojMem ⊢
        by_cases hc : fourierCoeff exp vec = 0
        · rw [hc, zero_smul]; exact Submodule.zero_mem _
        · exfalso
          have hmon : monomEval (F := F) 0 exp ∈ code := by
            have := code.smul_mem (fourierCoeff exp vec)⁻¹ hprojMem
            simpa [smul_smul, inv_mul_cancel₀ hc] using this
          exact hnone exp hpos hexpLt hmon
    have hrankLe : Module.finrank F code ≤ 3 := finrank_le_of_le_span_range triple hleSpan
    omega
  obtain ⟨exp, hexpPos, hexpLt, hexpMem⟩ := hexistsNz
  obtain ⟨height, hprime, hheightPos, hcardPow⟩ := ringChar_prime_and_card_pow (F := F)
  set prime := ringChar F
  have hoddPrime : Odd prime := ringChar_odd_of_odd_card hodd
  have hp3 : 3 ≤ prime := by
    have := hprime.two_le; obtain ⟨k, hk⟩ := hoddPrime; omega
  have hexPosDig : ∃ pos < height, 1 ≤ baseDigit prime pos exp := by
    by_contra hallZero
    push Not at hallZero
    have hexpZero : exp = 0 := by
      have hexpLtPow : exp < prime ^ height := by omega
      rw [← sum_baseDigit_mul_pow hprime.one_lt height exp hexpLtPow]
      refine Finset.sum_eq_zero fun idx hidx => ?_
      have := hallZero idx (Finset.mem_range.mp hidx)
      have hdz : baseDigit prime idx exp = 0 := by omega
      rw [hdz, zero_mul]
    omega
  obtain ⟨pos, hposLt, hposDig⟩ := hexPosDig
  have hpowLeExp : DigitLe prime (prime ^ pos) exp := by
    simpa [one_mul] using digitLe_mul_pow hprime.one_lt hprime.one_lt hposDig
  have hpowPos : 0 < prime ^ pos := pow_pos hprime.pos pos
  have hpowLe : prime ^ pos ≤ exp := digitLe_le hprime.one_lt hpowLeExp
  have hpowLt : prime ^ pos < Fintype.card F - 1 := by omega
  have hpowMem : monomEval (F := F) 0 (prime ^ pos) ∈ code := by
    have htransMem : twistedFun 0 detPow (transMat (-1 : F)) (monomEval 0 exp) ∈ code :=
      hinv (Matrix.ProjGenLinGroup.mk (transMat (-1))) hexpMem
    have hprojMem := projOp_mem_of_invariant hmod hinv (prime ^ pos) htransMem
    rw [projOp_transMat_neg_one_monomEval_ne_deg hmodPos hexpLt hpowLe (by omega)] at hprojMem
    have hchNe : (Nat.choose exp (prime ^ pos) : F) ≠ 0 := choose_cast_ne_zero_iff.mpr hpowLeExp
    have := code.smul_mem ((Nat.choose exp (prime ^ pos) : F)⁻¹) hprojMem
    simpa [smul_smul, inv_mul_cancel₀ hchNe] using this
  have hdiffInfMem : monomEval (F := F) 0 0 - deltaInf ∈ code := by
    have htransMem : twistedFun 0 detPow (transMat (-1 : F)) (monomEval 0 (prime ^ pos)) ∈ code :=
      hinv (Matrix.ProjGenLinGroup.mk (transMat (-1))) hpowMem
    have hprojMem := projOp_mem_of_invariant hmod hinv 0 htransMem
    rw [projOp_transMat_neg_one_monomEval_eq_deg hmodPos hpowLt hpowPos] at hprojMem
    simpa using hprojMem
  have hdiffZeroMem : monomEval (F := F) 0 0 - deltaZero ∈ code := by
    have hswapMem : twistedFun 0 detPow (swapMat F) (monomEval 0 0 - deltaInf) ∈ code :=
      hinv (Matrix.ProjGenLinGroup.mk (swapMat F)) hdiffInfMem
    have hswapEq : twistedFun 0 detPow (swapMat F) (monomEval 0 0 - deltaInf) =
        ((-1 : F) ^ detPow) • (monomEval 0 0 - deltaZero) := by
      have hlin : twistedFun 0 detPow (swapMat F) (monomEval 0 0 - deltaInf) =
          twistedFun 0 detPow (swapMat F) (monomEval 0 0) -
            twistedFun 0 detPow (swapMat F) deltaInf := by
        ext pt; simp [twistedFun, mul_sub]
      rw [hlin, twistedFun_swapMat_monomEval hmodPos hmodPos, twistedFun_swapMat_deltaInf]
      simp [smul_sub]
    rw [hswapEq] at hswapMem
    have hne : ((-1 : F) ^ detPow) ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
    have := code.smul_mem (((-1 : F) ^ detPow)⁻¹) hswapMem
    simpa [smul_smul, inv_mul_cancel₀ hne] using this
  set high := Fintype.card F - 1 - prime ^ pos
  have hhighLt : high < Fintype.card F - 1 := by omega
  have hhighMem : monomEval (F := F) 0 high ∈ code := by
    have hswapMem : twistedFun 0 detPow (swapMat F) (monomEval 0 (prime ^ pos)) ∈ code :=
      hinv (Matrix.ProjGenLinGroup.mk (swapMat F)) hpowMem
    rw [twistedFun_swapMat_monomEval hmodPos hpowLt] at hswapMem
    have hmodHigh : (0 + (Fintype.card F - 1) - prime ^ pos) % (Fintype.card F - 1) = high := by
      dsimp [high]
      rw [zero_add, Nat.mod_eq_of_lt (by omega)]
    rw [hmodHigh] at hswapMem
    have hne : ((-1 : F) ^ detPow) ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
    have := code.smul_mem (((-1 : F) ^ detPow)⁻¹) hswapMem
    simpa [smul_smul, inv_mul_cancel₀ hne] using this
  let downNz := (downsetFinset prime height high).erase 0
  have hdownSubMem : ∀ sub ∈ downNz, monomEval (F := F) 0 sub ∈ code := by
    intro sub hsub
    have hsubNe : sub ≠ 0 := (Finset.mem_erase.mp hsub).1
    have hleDig : DigitLe prime sub high := (mem_downsetFinset.mp (Finset.mem_erase.mp hsub).2).2
    have hleSub : sub ≤ high := digitLe_le hprime.one_lt hleDig
    have htransMem : twistedFun 0 detPow (transMat (-1 : F)) (monomEval 0 high) ∈ code :=
      hinv (Matrix.ProjGenLinGroup.mk (transMat (-1))) hhighMem
    have hprojMem := projOp_mem_of_invariant hmod hinv sub htransMem
    rw [projOp_transMat_neg_one_monomEval_ne_deg hmodPos hhighLt hleSub hsubNe] at hprojMem
    have hchNe : (Nat.choose high sub : F) ≠ 0 := choose_cast_ne_zero_iff.mpr hleDig
    have := code.smul_mem ((Nat.choose high sub : F)⁻¹) hprojMem
    simpa [smul_smul, inv_mul_cancel₀ hchNe] using this
  have hdownCardGe : 5 ≤ downNz.card := by
    let digs : ℕ → ℕ := fun idx => if idx = pos then prime - 2 else prime - 1
    have hhighSum : high = ∑ idx ∈ Finset.range height, digs idx * prime ^ idx := by
      have hmaxAll : prime ^ height - 1 = ∑ idx ∈ Finset.range height, (prime - 1) * prime ^ idx := by
        have hico : Finset.Ico 0 height = Finset.range height := by ext x; simp
        rw [← hico]
        simpa using (sum_max_digits hprime 0 height (Nat.zero_le height)).symm
      have hmemPos : pos ∈ Finset.range height := Finset.mem_range.mpr hposLt
      have hsplitA := Finset.add_sum_erase (Finset.range height) (fun idx => (prime - 1) * prime ^ idx) hmemPos
      have hsplitB := Finset.add_sum_erase (Finset.range height) (fun idx => digs idx * prime ^ idx) hmemPos
      have hrestEq :
          ∑ idx ∈ (Finset.range height).erase pos, digs idx * prime ^ idx =
            ∑ idx ∈ (Finset.range height).erase pos, (prime - 1) * prime ^ idx := by
        refine Finset.sum_congr rfl fun idx hidx => ?_
        have hne := (Finset.mem_erase.mp hidx).1
        simp [digs, hne]
      have hmulSub : (prime - 2) * prime ^ pos + prime ^ pos = (prime - 1) * prime ^ pos := by
        have : (prime - 2) + 1 = prime - 1 := by omega
        calc
          (prime - 2) * prime ^ pos + prime ^ pos = ((prime - 2) + 1) * prime ^ pos := by ring
          _ = (prime - 1) * prime ^ pos := by rw [this]
      have hhighEq : high + prime ^ pos = prime ^ height - 1 := by dsimp [high]; omega
      have hdigPos : digs pos = prime - 2 := by simp [digs]
      rw [← hsplitB, hdigPos, hrestEq]
      omega
    have hprodVal : (downsetFinset prime height high).card = (prime - 1) * prime ^ (height - 1) := by
      rw [card_downsetFinset hprime.one_lt]
      have hdigHigh : ∀ idx ∈ Finset.range height, baseDigit prime idx high = digs idx := by
        intro idx hidx
        rw [hhighSum, baseDigit_sum_lt hprime.one_lt height digs (fun j _ => by
          dsimp [digs]; split_ifs <;> omega) idx]
        simp [Finset.mem_range.mp hidx]
      have hmemPos : pos ∈ Finset.range height := Finset.mem_range.mpr hposLt
      rw [← Finset.mul_prod_erase _ _ hmemPos, hdigHigh pos hmemPos]
      have hposVal : digs pos + 1 = prime - 1 := by simp [digs]; omega
      rw [hposVal]
      congr 1
      have hconst : ∀ idx ∈ (Finset.range height).erase pos, baseDigit prime idx high + 1 = prime := by
        intro idx hidx
        have hne := (Finset.mem_erase.mp hidx).1
        rw [hdigHigh idx (Finset.mem_of_mem_erase hidx)]
        simp [digs, hne]
        omega
      rw [Finset.prod_congr rfl hconst, Finset.prod_const,
        Finset.card_erase_of_mem hmemPos, Finset.card_range]
    have hzeroMemDown : 0 ∈ downsetFinset prime height high := by
      rw [mem_downsetFinset]
      exact ⟨by omega, fun _ => by simp⟩
    have hcardErase : downNz.card + 1 = (prime - 1) * prime ^ (height - 1) := by
      rw [← hprodVal]
      exact Finset.card_erase_add_one hzeroMemDown
    have hge6 : 6 ≤ (prime - 1) * prime ^ (height - 1) := by
      rcases eq_or_lt_of_le hheightPos with rfl | hgtOne
      · rw [pow_one] at hcardPow
        simp only [Nat.sub_self, pow_zero, mul_one]
        omega
      · have hpowGe : 3 ≤ prime ^ (height - 1) := by
          calc
            3 ≤ prime := hp3
            _ = prime ^ 1 := (pow_one prime).symm
            _ ≤ prime ^ (height - 1) := Nat.pow_le_pow_right hprime.pos (by omega)
        have hmulGe : 2 * 3 ≤ (prime - 1) * prime ^ (height - 1) :=
          Nat.mul_le_mul (by omega) hpowGe
        omega
    omega
  let fam : Option (Option downNz) → code
    | none => ⟨monomEval 0 0 - deltaInf, hdiffInfMem⟩
    | some none => ⟨monomEval 0 0 - deltaZero, hdiffZeroMem⟩
    | some (some idx) => ⟨monomEval 0 idx.val, hdownSubMem idx.val idx.property⟩
  have hli : LinearIndependent F fam := by
    rw [Fintype.linearIndependent_iff]
    intro coeff hsum
    have hsumVal :
        coeff none • (monomEval (F := F) 0 0 - deltaInf) +
          coeff (some none) • (monomEval (F := F) 0 0 - deltaZero) +
          ∑ idx : downNz, coeff (some (some idx)) • monomEval (F := F) 0 idx.val = 0 := by
      have hval := congr_arg Subtype.val hsum
      simp only [Submodule.coe_zero, Fintype.sum_option] at hval
      simpa [fam, add_assoc] using hval
    have hcoeffNz : ∀ idx : downNz, coeff (some (some idx)) = 0 := by
      intro target
      have htargetNe : target.val ≠ 0 := (Finset.mem_erase.mp target.property).1
      have htargetLt : target.val < Fintype.card F - 1 := by
        have hle := digitLe_le hprime.one_lt (mem_downsetFinset.mp (Finset.mem_erase.mp target.property).2).2
        omega
      have hproj := congr_arg (projOp 0 detPow target.val) hsumVal
      have hzeroP : projOp 0 detPow target.val (0 : ProjLine F → F) = 0 := by
        ext pt; simp [projOp, twistedFun]
      rw [hzeroP, projOp_add, projOp_add, projOp_smul, projOp_smul, projOp_sub, projOp_sub,
        projOp_monomEval hmodPos hmodPos htargetLt, projOp_deltaInf hmodPos htargetLt,
        projOp_deltaZero hmodPos htargetLt, projOp_sum] at hproj
      simp only [ite_eq_right (Ne.symm htargetNe), ite_eq_right htargetNe, sub_zero, smul_zero, zero_add] at hproj
      have hterm : ∀ idx : downNz,
          projOp 0 detPow target.val (coeff (some (some idx)) • monomEval (F := F) 0 idx.val) =
            if idx = target then coeff (some (some target)) • monomEval (F := F) 0 target.val else 0 := by
        intro idx
        have hidxLt : idx.val < Fintype.card F - 1 := by
          have hle := digitLe_le hprime.one_lt (mem_downsetFinset.mp (Finset.mem_erase.mp idx.property).2).2
          omega
        rw [projOp_smul, projOp_monomEval hmodPos hidxLt htargetLt]
        by_cases hsub : idx = target
        · subst hsub; simp
        · have hvalNe : idx.val ≠ target.val := fun h => hsub (Subtype.ext h)
          simp [hsub, hvalNe]
      simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hproj
      have heval := congr_fun hproj (some 1)
      simpa [monomEval] using heval
    have hremZero :
        coeff none • (monomEval (F := F) 0 0 - deltaInf) +
          coeff (some none) • (monomEval (F := F) 0 0 - deltaZero) = 0 := by
      have hsumZero : ∑ idx : downNz, coeff (some (some idx)) • monomEval (F := F) 0 idx.val = 0 :=
        Finset.sum_eq_zero fun idx _ => by rw [hcoeffNz idx, zero_smul]
      rw [hsumZero, add_zero] at hsumVal
      exact hsumVal
    have hcoeffInf : coeff none = 0 := by
      have heval := congr_fun hremZero (some 0)
      simp [monomEval, deltaInf, deltaZero] at heval
      exact heval
    have hcoeffZero : coeff (some none) = 0 := by
      have heval := congr_fun hremZero none
      simp [monomEval, deltaInf, deltaZero] at heval
      exact heval
    intro idx
    rcases idx with _ | (_ | idx)
    · exact hcoeffInf
    · exact hcoeffZero
    · exact hcoeffNz idx
  have hcardLeRank : Fintype.card (Option (Option downNz)) ≤ Module.finrank F code :=
    hli.fintype_card_le_finrank
  simp only [Fintype.card_option, Fintype.card_coe] at hcardLeRank
  omega

/-- **Canonical classification for `q ≥ 7`**: Any `6`-dimensional subspace of `ProjLine F → F`
invariant under `canonicalPglAction deg detPow hmod` (`Even deg`, `deg < q - 1`, `Odd q`, `7 ≤ q`)
forces `q = 9`, `deg = 4`, and `code = canonicalCode9 F`. -/
theorem canonical_dim_6_classification
    (hodd : Odd (Fintype.card F)) (hq : 7 ≤ Fintype.card F)
    {deg detPow : ℕ} (hmod : 2 * detPow ≡ deg [MOD Fintype.card F - 1])
    (hdegEven : Even deg) (hdegLt : deg < Fintype.card F - 1)
    {code : Submodule F (ProjLine F → F)}
    (hinv : IsPglInvariant (canonicalPglAction deg detPow hmod) code)
    (hrank : Module.finrank F code = 6) :
    Fintype.card F = 9 ∧ deg = 4 ∧ code = canonicalCode9 F := by
  classical
  have hmodPos : 0 < Fintype.card F - 1 := by omega
  have hdegPos : 1 ≤ deg := by
    rcases Nat.eq_zero_or_pos deg with rfl | hpos
    · exact absurd (deg_ne_zero_of_dim_6 hodd hq hmod hinv hrank) False.elim
    · exact hpos
  have hltFull : Module.finrank F code < Fintype.card F + 1 := by omega
  have hnotInf : deltaInf (F := F) ∉ code := deltaInf_not_mem_of_finrank_lt hmod hinv hltFull
  have hnotZero : deltaZero (F := F) ∉ code := deltaZero_not_mem_of_finrank_lt hmod hinv hltFull
  have hexistsOther : ∃ exp < Fintype.card F - 1, exp ≠ 0 ∧ exp ≠ deg ∧
      monomEval (F := F) deg exp ∈ code := by
    by_contra hnone
    push Not at hnone
    let quad : Fin 4 → ProjLine F → F :=
      ![monomEval deg 0, deltaZero, monomEval deg deg, deltaInf]
    have hleSpan : code ≤ Submodule.span F (Set.range quad) := by
      intro vec hvec
      rw [← sum_projOp (deg := deg) (detPow := detPow) hdegLt vec]
      apply Submodule.sum_mem
      intro exp hexp
      have hexpLt := Finset.mem_range.mp hexp
      by_cases hzero : exp = 0
      · subst hzero
        rw [projOp_zero_decomp hdegLt hdegPos vec]
        exact Submodule.add_mem _
          (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
          (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
      · by_cases hdegEq : exp = deg
        · subst hdegEq
          rw [projOp_deg_decomp hdegLt hdegPos vec]
          exact Submodule.add_mem _
            (Submodule.smul_mem _ _ (Submodule.subset_span ⟨2, rfl⟩))
            (Submodule.smul_mem _ _ (Submodule.subset_span ⟨3, rfl⟩))
        · have hprojMem : projOp deg detPow exp vec ∈ code :=
            projOp_mem_of_invariant hmod hinv exp hvec
          rw [projOp_eq_smul_monomEval_of_ne (detPow := detPow) hdegLt hexpLt hzero hdegEq vec] at hprojMem ⊢
          by_cases hc : fourierCoeff exp vec = 0
          · rw [hc, zero_smul]; exact Submodule.zero_mem _
          · exfalso
            have hmon : monomEval (F := F) deg exp ∈ code := by
              have := code.smul_mem (fourierCoeff exp vec)⁻¹ hprojMem
              simpa [smul_smul, inv_mul_cancel₀ hc] using this
            exact hnone exp hexpLt hzero hdegEq hmon
    have hrankLe : Module.finrank F code ≤ 4 := finrank_le_of_le_span_range quad hleSpan
    omega
  obtain ⟨otherExp, hotherLt, hotherNeZero, hotherNeDeg, hotherMem⟩ := hexistsOther
  have hzeroMem : monomEval (F := F) deg 0 ∈ code := by
    have htransMem : twistedFun deg detPow (transMat (-1 : F)) (monomEval deg otherExp) ∈ code :=
      hinv (Matrix.ProjGenLinGroup.mk (transMat (-1))) hotherMem
    have hprojMem := projOp_mem_of_invariant hmod hinv 0 htransMem
    rw [projOp_transMat_neg_one_monomEval_ne_deg hdegLt hotherLt (Nat.zero_le _) (by omega)] at hprojMem
    simpa using hprojMem
  have hdegMem : monomEval (F := F) deg deg ∈ code := by
    have hswapMem : twistedFun deg detPow (swapMat F) (monomEval deg 0) ∈ code :=
      hinv (Matrix.ProjGenLinGroup.mk (swapMat F)) hzeroMem
    rw [twistedFun_swapMat_monomEval hdegLt hmodPos] at hswapMem
    have hmodDeg : (deg + (Fintype.card F - 1) - 0) % (Fintype.card F - 1) = deg := by
      rw [Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt hdegLt]
    rw [hmodDeg] at hswapMem
    have hne : ((-1 : F) ^ detPow) ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
    have := code.smul_mem (((-1 : F) ^ detPow)⁻¹) hswapMem
    simpa [smul_smul, inv_mul_cancel₀ hne] using this
  let weightSet : Finset ℕ :=
    (Finset.range (Fintype.card F - 1)).filter (fun exp => monomEval (F := F) deg exp ∈ code)
  have hcodeEqSpan : code = Submodule.span F (weightSet.image (monomEval (F := F) deg) : Set (ProjLine F → F)) := by
    apply le_antisymm
    · intro vec hvec
      rw [← sum_projOp (deg := deg) (detPow := detPow) hdegLt vec]
      apply Submodule.sum_mem
      intro exp hexp
      have hexpLt := Finset.mem_range.mp hexp
      have hprojMem : projOp deg detPow exp vec ∈ code :=
        projOp_mem_of_invariant hmod hinv exp hvec
      by_cases hzero : exp = 0
      · subst hzero
        rw [projOp_zero_decomp hdegLt hdegPos vec] at hprojMem ⊢
        have hdiffZero : vec (some 0) - fourierCoeff 0 vec = 0 := by
          by_contra hne
          have hdMem : (vec (some 0) - fourierCoeff 0 vec) • deltaZero ∈ code := by
            have hsub := code.sub_mem hprojMem (code.smul_mem (fourierCoeff 0 vec) hzeroMem)
            simpa using hsub
          have := code.smul_mem (vec (some 0) - fourierCoeff 0 vec)⁻¹ hdMem
          rw [smul_smul, inv_mul_cancel₀ hne, one_smul] at this
          exact hnotZero this
        rw [hdiffZero, zero_smul, add_zero]
        refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
        exact Finset.mem_coe.mpr (Finset.mem_image_of_mem _
          (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hmodPos, hzeroMem⟩))
      · by_cases hdegEq : exp = deg
        · subst exp
          rw [projOp_deg_decomp hdegLt hdegPos vec] at hprojMem ⊢
          have hdiffInf : vec none - fourierCoeff deg vec = 0 := by
            by_contra hne
            have hdMem : (vec none - fourierCoeff deg vec) • deltaInf ∈ code := by
              have hsub := code.sub_mem hprojMem (code.smul_mem (fourierCoeff deg vec) hdegMem)
              simpa using hsub
            have := code.smul_mem (vec none - fourierCoeff deg vec)⁻¹ hdMem
            rw [smul_smul, inv_mul_cancel₀ hne, one_smul] at this
            exact hnotInf this
          rw [hdiffInf, zero_smul, add_zero]
          refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
          exact Finset.mem_coe.mpr (Finset.mem_image_of_mem _
            (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hdegLt, hdegMem⟩))
        · rw [projOp_eq_smul_monomEval_of_ne (detPow := detPow) hdegLt hexpLt hzero hdegEq vec] at hprojMem ⊢
          by_cases hc : fourierCoeff exp vec = 0
          · rw [hc, zero_smul]; exact Submodule.zero_mem _
          · have hmonMem : monomEval (F := F) deg exp ∈ code := by
              have := code.smul_mem (fourierCoeff exp vec)⁻¹ hprojMem
              simpa [smul_smul, inv_mul_cancel₀ hc] using this
            refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
            exact Finset.mem_coe.mpr (Finset.mem_image_of_mem _
              (Finset.mem_filter.mpr ⟨hexp, hmonMem⟩))
    · rw [Submodule.span_le]
      intro vec hvec
      obtain ⟨exp, hexp, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hvec)
      exact (Finset.mem_filter.mp hexp).2
  obtain ⟨height, hprime, hheightPos, hcardPow⟩ := ringChar_prime_and_card_pow (F := F)
  set prime := ringChar F
  have hoddPrime : Odd prime := ringChar_odd_of_odd_card hodd
  have hSub : ∀ exp ∈ weightSet, exp < prime ^ height - 1 := fun exp hexp => by
    rw [← hcardPow]; exact Finset.mem_range.mp (Finset.mem_filter.mp hexp).1
  have hCard : weightSet.card = 6 := by
    have hliSub : LinearIndependent F (fun idx : weightSet => monomEval (F := F) deg idx.val) := by
      let emb : weightSet ↪ Fin (Fintype.card F - 1) :=
        ⟨fun idx => ⟨idx.val, Finset.mem_range.mp (Finset.mem_filter.mp idx.property).1⟩,
          fun idxA idxB heq => Subtype.ext (congr_arg Fin.val heq)⟩
      exact (linearIndependent_monomEval hdegLt).comp emb emb.injective
    have hrangeEq : Set.range (fun idx : weightSet => monomEval (F := F) deg idx.val) =
        (weightSet.image (monomEval (F := F) deg) : Set (ProjLine F → F)) := by
      ext vec
      simp [Set.mem_range]
    have hrankSpan := finrank_span_eq_card hliSub
    rw [hrangeEq, ← hcodeEqSpan, hrank, Fintype.card_coe] at hrankSpan
    exact hrankSpan.symm
  have hZero : 0 ∈ weightSet := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hmodPos, hzeroMem⟩
  have hDeg : deg ∈ weightSet := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hdegLt, hdegMem⟩
  have hDown : ∀ exp ∈ weightSet, ∀ sub, DigitLe prime sub exp → sub ∈ weightSet := by
    intro exp hexp sub hleDig
    by_cases hsubDeg : sub = deg
    · rwa [hsubDeg]
    · have hexpLt : exp < Fintype.card F - 1 := Finset.mem_range.mp (Finset.mem_filter.mp hexp).1
      have hexpMem : monomEval (F := F) deg exp ∈ code := (Finset.mem_filter.mp hexp).2
      have hleSub : sub ≤ exp := digitLe_le hprime.one_lt hleDig
      have htransMem : twistedFun deg detPow (transMat (-1 : F)) (monomEval deg exp) ∈ code :=
        hinv (Matrix.ProjGenLinGroup.mk (transMat (-1))) hexpMem
      have hprojMem := projOp_mem_of_invariant hmod hinv sub htransMem
      rw [projOp_transMat_neg_one_monomEval_ne_deg hdegLt hexpLt hleSub hsubDeg] at hprojMem
      have hchNe : (Nat.choose exp sub : F) ≠ 0 := choose_cast_ne_zero_iff.mpr hleDig
      have hsubMem : monomEval (F := F) deg sub ∈ code := by
        have := code.smul_mem ((Nat.choose exp sub : F)⁻¹) hprojMem
        simpa [smul_smul, inv_mul_cancel₀ hchNe] using this
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hsubMem⟩
  have hMax : ∀ exp ∈ weightSet, exp ≠ deg → ¬ DigitLe prime deg exp := by
    intro exp hexp hne hleDig
    have hexpLt : exp < Fintype.card F - 1 := Finset.mem_range.mp (Finset.mem_filter.mp hexp).1
    have hexpMem : monomEval (F := F) deg exp ∈ code := (Finset.mem_filter.mp hexp).2
    have hgt : deg < exp := by
      have hle := digitLe_le hprime.one_lt hleDig
      omega
    have htransMem : twistedFun deg detPow (transMat (-1 : F)) (monomEval deg exp) ∈ code :=
      hinv (Matrix.ProjGenLinGroup.mk (transMat (-1))) hexpMem
    have hprojMem := projOp_mem_of_invariant hmod hinv deg htransMem
    rw [projOp_transMat_neg_one_monomEval_eq_deg hdegLt hexpLt hgt] at hprojMem
    have hchNe : (Nat.choose exp deg : F) ≠ 0 := choose_cast_ne_zero_iff.mpr hleDig
    have hdiffMem : monomEval (F := F) deg deg - deltaInf ∈ code := by
      have := code.smul_mem ((Nat.choose exp deg : F)⁻¹) hprojMem
      simpa [smul_smul, inv_mul_cancel₀ hchNe] using this
    have hinfMem : deltaInf (F := F) ∈ code := by
      have := code.sub_mem hdegMem hdiffMem
      simpa using this
    exact hnotInf hinfMem
  have hInvSet : ∀ exp ∈ weightSet,
      (deg + (prime ^ height - 1) - exp) % (prime ^ height - 1) ∈ weightSet := by
    intro exp hexp
    have hexpLt : exp < Fintype.card F - 1 := Finset.mem_range.mp (Finset.mem_filter.mp hexp).1
    have hexpMem : monomEval (F := F) deg exp ∈ code := (Finset.mem_filter.mp hexp).2
    have hswapMem : twistedFun deg detPow (swapMat F) (monomEval deg exp) ∈ code :=
      hinv (Matrix.ProjGenLinGroup.mk (swapMat F)) hexpMem
    rw [twistedFun_swapMat_monomEval hdegLt hexpLt] at hswapMem
    have hne : ((-1 : F) ^ detPow) ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
    have himgMem : monomEval (F := F) deg
        ((deg + (Fintype.card F - 1) - exp) % (Fintype.card F - 1)) ∈ code := by
      have := code.smul_mem (((-1 : F) ^ detPow)⁻¹) hswapMem
      simpa [smul_smul, inv_mul_cancel₀ hne] using this
    rw [← hcardPow]
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hmodPos), himgMem⟩
  obtain ⟨hpEq, hhEq, hdegEq, hsetEq⟩ :=
    baseP_weightSet_classification hprime hoddPrime hheightPos (by omega)
      hdegEven hdegPos (by omega) hSub hCard hZero hDeg hDown hMax hInvSet
  have hcard9 : Fintype.card F = 9 := by rw [hcardPow, hpEq, hhEq] ; decide
  refine ⟨hcard9, hdegEq, ?_⟩
  rw [hcodeEqSpan, hdegEq, hsetEq]
  unfold canonicalCode9
  congr 1
  ext vec
  simp

/-- **Complete odd-characteristic classification for `q ≥ 7`**: Every `6`-dimensional linear code
on `PG(1, F)` (`|F| ≥ 7` odd) invariant under ANY monomial `PGL(2, F)`-action inducing the natural
Möbius action on `PG(1, F)` satisfies `|F| = 9` and is diagonally rescaling-equivalent to
`canonicalCode9 F`. -/
theorem odd_pgl_invariant_dim_6_classification
    (hodd : Odd (Fintype.card F)) (hq : 7 ≤ Fintype.card F)
    (action : PglMonomialAction F) (code : Submodule F (ProjLine F → F))
    (hinv : IsPglInvariant action code) (hrank : Module.finrank F code = 6) :
    Fintype.card F = 9 ∧ IsDiagRescaleEquiv code (canonicalCode9 F) := by
  obtain ⟨deg, detPow, hmod, canonCode, hdegEven, hdegLt, hequiv, hcanonInv⟩ :=
    exists_diagRescale_canonical_invariant hodd action code hinv
  have hcanonRank : Module.finrank F canonCode = 6 := by
    rw [← isDiagRescaleEquiv_finrank hequiv, hrank]
  obtain ⟨hcard9, _, hcanonEq⟩ :=
    canonical_dim_6_classification hodd hq hmod hdegEven hdegLt hcanonInv hcanonRank
  exact ⟨hcard9, hcanonEq ▸ hequiv⟩

end WeightExtraction

end TruthMines.Results.OddNearMdsPglCodes
