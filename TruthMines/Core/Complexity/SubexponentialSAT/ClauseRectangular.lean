module

public import TruthMines.Core.Complexity.SubexponentialSAT.RectangularFold
public import TruthMines.Core.Complexity.SubexponentialSAT.ResidueArithmetic
public import TruthMines.Core.Complexity.SubexponentialSAT.ModularPolynomialAffine

/-! Every clause factor is an ordinary product over the physical
rectangular slots, masking absent slots and slots of other clauses.
The deliberately rectangular scan costs polynomial overhead at
fixed width and needs no arbitrary incidence inverse at runtime. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT

open Finset Sparsification Polynomial
open scoped BigOperators Polynomial Classical

theorem rectSign_incidence {d k : ℕ} (hd : 0 < d) (G : ClauseFamily (Fin d×Bool))
    (hw : ∀ c∈G,c.card≤k) (i : LiteralIndex G) :
    (incidenceSlot (k:=k) hd G hw i).val.val%2=((familyIncidences G).positive i).toNat := by
  let c := factorCode G hw i.1
  let l := signedIndex d i.2.1
  change (c.val*(2*d)+l.val)%2=i.2.1.2.toNat
  have he : c.val*(2*d)=2*(c.val*d) := by ring
  rw [he,Nat.add_comm,Nat.add_mul_mod_self_left]
  change (2*i.2.1.1.val+i.2.1.2.toNat)%2=i.2.1.2.toNat
  rw [Nat.add_comm,Nat.add_mul_mod_self_left]
  cases i.2.1.2 <;> decide

noncomputable def rectIncidence {d k : ℕ} (hd : 0 < d) (G : ClauseFamily (Fin d×Bool))
    (hw : ∀ c∈G,c.card≤k) (w : Fin ((clauseBase (2*d))^k*(2*d))) (h : rectActive (k:=k) G w=true) :
    LiteralIndex G := (rectActiveEquiv (k:=k) hd G hw).symm ⟨w,h⟩

theorem rectIncidence_slot {d k : ℕ} (hd : 0 < d) (G : ClauseFamily (Fin d×Bool))
    (hw : ∀ c∈G,c.card≤k) (w : Fin ((clauseBase (2*d))^k*(2*d))) (h : rectActive (k:=k) G w=true) :
    (incidenceSlot (k:=k) hd G hw (rectIncidence hd G hw w h)).val=w :=
  congrArg Subtype.val (Equiv.apply_symm_apply (rectActiveEquiv hd G hw) ⟨w,h⟩)

theorem rectIncidence_inverse {d k : ℕ} (hd : 0 < d) (G : ClauseFamily (Fin d×Bool))
    (hw : ∀ c∈G,c.card≤k) (i : LiteralIndex G) :
    rectIncidence hd G hw (incidenceSlot (k:=k) hd G hw i).val (rectActiveEquiv (k:=k) hd G hw i).prop=i :=
  Equiv.symm_apply_apply (rectActiveEquiv hd G hw) i

def inClause {d k : ℕ} (hd : 0 < d) (G : ClauseFamily (Fin d×Bool))
    (c : Fin ((clauseBase (2*d))^k)) (w : Fin ((clauseBase (2*d))^k*(2*d))) : Prop :=
  rectActive (k:=k) G w=true ∧ rectFactor hd w=c

instance {d k : ℕ} (hd : 0 < d) (G : ClauseFamily (Fin d×Bool))
    (c : Fin ((clauseBase (2*d))^k)) (w : Fin ((clauseBase (2*d))^k*(2*d))) : Decidable (inClause hd G c w) := by
  unfold inClause
  infer_instance

noncomputable def rectLiteralFactor {d k : ℕ} (hd : 0 < d) (G : ClauseFamily (Fin d×Bool))
    (hw : ∀ c∈G,c.card≤k) {p : ℕ} (S : ZMod p) (u : LiteralIndex G→Polynomial (ZMod p))
    (c : Fin ((clauseBase (2*d))^k)) (w : Fin ((clauseBase (2*d))^k*(2*d))) : Polynomial (ZMod p) :=
  if h : rectActive (k:=k) G w=true ∧ rectFactor hd w=c then
    ModularPolynomial.Affine.polynomial (decide (w.val%2=1)) S (u (rectIncidence hd G hw w h.1))
  else 1

theorem rectLiteralFactor_prod {d k : ℕ} (hd : 0 < d) (G : ClauseFamily (Fin d×Bool))
    (hw : ∀ c∈G,c.card≤k) {p : ℕ} (S : ZMod p) (u : LiteralIndex G→Polynomial (ZMod p))
    (c : ClauseIndex G) :
    (∏ w,rectLiteralFactor hd G hw S u (factorCode G hw c) w)=
      ∏ i∈univ.filter (fun i : LiteralIndex G => (familyIncidences G).clauseOf i=c),
        if (familyIncidences G).positive i then C S-u i else u i := by
  let f (i : LiteralIndex G) : Polynomial (ZMod p) :=
    if (familyIncidences G).clauseOf i=c then
      if (familyIncidences G).positive i then C S-u i else u i
    else 1
  let q (w : Fin ((clauseBase (2*d))^k*(2*d))) := rectLiteralFactor hd G hw S u (factorCode G hw c) w
  have he : ∀ i,f i=q (incidenceSlot (k:=k) hd G hw i).val := by
    intro i
    have ha := (rectActiveEquiv (k:=k) hd G hw i).prop
    have hc : rectFactor hd (incidenceSlot (k:=k) hd G hw i).val=factorCode G hw c↔
        (familyIncidences G).clauseOf i=c := by
      rw [rectFactor_incidence hd G hw i]
      exact (factorCode G hw).injective.eq_iff
    by_cases hit : (familyIncidences G).clauseOf i=c
    · unfold q rectLiteralFactor
      rw [dite_eq_left ⟨ha,hc.mpr hit⟩,rectIncidence_inverse]
      have hSign : decide ((incidenceSlot (k:=k) hd G hw i).val.val%2=1)=(familyIncidences G).positive i := by
        rw [rectSign_incidence]
        cases (familyIncidences G).positive i <;> decide
      simp [f,hit,hSign,ModularPolynomial.Affine.polynomial]
    · unfold q rectLiteralFactor
      rw [dite_eq_right (fun hh => hit (hc.mp hh.2))]
      simp [f,hit]
  have hs : (∏ w,q w)=∏ j,f j := by
    rw [rectProd hd G hw f q he]
    apply prod_congr rfl
    intro w _
    by_cases ha : rectActive (k:=k) G w=true
    · simp [ha]
    · simp [ha,q,rectLiteralFactor]
  rw [Finset.prod_filter]
  exact hs

theorem rectClauseSize {d k : ℕ} (hd : 0 < d) (G : ClauseFamily (Fin d×Bool))
    (hw : ∀ c∈G,c.card≤k) (c : ClauseIndex G) :
    (univ.filter (fun w : Fin ((clauseBase (2*d))^k*(2*d)) =>
      inClause hd G (factorCode G hw c) w)).card=
      (univ.filter (fun i : LiteralIndex G => (familyIncidences G).clauseOf i=c)).card := by
  let f (i : LiteralIndex G) : ℕ := if (familyIncidences G).clauseOf i=c then 1 else 0
  let q (w : Fin ((clauseBase (2*d))^k*(2*d))) : ℕ := if rectFactor hd w=factorCode G hw c then 1 else 0
  have he : ∀ i,f i=q (incidenceSlot (k:=k) hd G hw i).val := by
    intro i
    unfold q f
    rw [rectFactor_incidence hd G hw i]
    have hh : factorCode G hw i.1=factorCode G hw c↔i.1=c := (factorCode G hw).injective.eq_iff
    change (if i.1=c then 1 else 0)=(if factorCode G hw i.1=factorCode G hw c then 1 else 0)
    simp only [hh]
  have hLeft : (univ.filter (fun w : Fin ((clauseBase (2*d))^k*(2*d)) =>
      inClause hd G (factorCode G hw c) w)).card=∑ w : Fin ((clauseBase (2*d))^k*(2*d)),
        if inClause hd G (factorCode G hw c) w then 1 else 0 := by
    rw [← Finset.sum_filter]
    simp
  have hRight : (univ.filter (fun i : LiteralIndex G => (familyIncidences G).clauseOf i=c)).card=∑ i,f i := by
    unfold f
    rw [← Finset.sum_filter]
    simp
  rw [hLeft,hRight,rectSum hd G hw f q he]
  apply sum_congr rfl
  intro w _
  by_cases ha : rectActive (k:=k) G w=true <;> simp [ha,q,inClause]

theorem scaledClauseFactor_rect {d k : ℕ} (hd : 0 < d) (G : ClauseFamily (Fin d×Bool))
    (hw : ∀ c∈G,c.card≤k) {p : ℕ} (S : ZMod p) (u : LiteralIndex G→Polynomial (ZMod p))
    (c : ClauseIndex G) :
    scaledClauseFactor (familyIncidences G) S u c=
      C (S^(univ.filter (fun w : Fin ((clauseBase (2*d))^k*(2*d)) => inClause hd G (factorCode G hw c) w)).card)-
        ∏ w,rectLiteralFactor hd G hw S u (factorCode G hw c) w := by
  unfold scaledClauseFactor
  rw [rectClauseSize hd G hw c,rectLiteralFactor_prod]
  rw [show (familyIncidences G).dummy c=false from rfl]
  simp only [Bool.false_eq_true,ite_false]
  congr 1
  · congr 3
    ext j
    simp
  · apply prod_congr (by ext j; simp)
    intro j _
    cases h : (familyIncidences G).positive j <;> simp

end TruthMines.Core.Complexity.SubexponentialSAT
