module

public import TruthMines.Core.Complexity.SubexponentialSAT.LocalFormLoop
public import TruthMines.Core.Complexity.SubexponentialSAT.RadixSupport

/-! Positive-degree coefficients of the shifted form are actual
bounded residue scans over the selected subsupport. The finite Taylor
table is indexed modulo its fixed length; the degree guard makes
larger coefficients identically zero. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT

open scoped BigOperators Polynomial Classical
open Finset Polynomial Sparsification

theorem integerDeformation_taylor_degree {Q g : ℕ} (R : ℕ) (a b : ArrayLabel (Fin Q) (Fin g))
    (t : Fin Q) :
    ((integerDeformation R a b).taylor ((t.val : ℤ)+1)).natDegree≤2*R := by
  rw [Polynomial.natDegree_taylor,← Polynomial.natDegree_map_eq_of_injective (f:=Int.castRingHom ℚ)
    (Int.cast_injective (α:=ℚ)),integerDeformation_map]
  refine Polynomial.natDegree_mul_le.trans ?_
  rw [Polynomial.natDegree_C,zero_add]
  exact deformationCoeff_natDegree R a b

namespace CorrectionMachine

open FiniteStackTM2.Structured BoundedLanguage.Expression RegisterBinary LabelExpression

variable {S A : Type}

structure Roles (S A : Type) where
  base : LocalFormMachine.Roles S A
  degree : S
  support : A
  magnitudes : A
  signs : A

def supportGuard (r : Roles S A) : Expr S A :=
  .binary .eq (.lookup r.support (varIndex r.base.addr)) (.constant 2)

def degreeGuard (r : Roles S A) (R : ℕ) : Expr S A :=
  .binary .le (.reg r.degree) (.constant (2*R))

def coefficient (r : Roles S A) (D R t : ℕ) : Expr S A :=
  signedLookup r.magnitudes r.signs
    (pairAddress (2*R+1)
      (CoefficientTable.address D (.constant t) (.reg r.base.targetLabel) (.lookup r.base.label (.reg r.base.addr.idx)))
      (.binary .mod (.reg r.degree) (.constant (2*R+1)))) r.base.modulus

def term (r : Roles S A) (D R t : ℕ) : Expr S A :=
  guardedTerm (coefficient r D R t)
    [LocalFormMachine.activeGuard r.base,LocalFormMachine.rankGuard r.base,supportGuard r,degreeGuard r R]

noncomputable def summand {d k Q g b p : ℕ} [Fact p.Prime] (hd : 0 < d) (hg : 0 < g)
    (G : ClauseFamily (Fin d×Bool)) (hw : ∀ c∈G,c.card≤k)
    (vs : Fin d→Fin Q→Fin g) (es : Fin ((clauseBase (2*d))^k)→Fin Q→Fin g)
    (hCounts : ∀ a,bucketPrefix (rectActive (k:=k) G) (rectLabel hd hg vs es) ((clauseBase (2*d))^k*(2*d)) a≤b)
    (t : Fin Q) (U : Finset (Fin d)) (i : LiteralIndex G) (R h : ℕ)
    (w : Fin ((clauseBase (2*d))^k*(2*d))) : ZMod p :=
  let L := scanIncidenceLayout hd hg G hw vs es hCounts
  if rectActive (k:=k) G w=true ∧
      bucketPrefix (rectActive (k:=k) G) (rectLabel hd hg vs es) w.val (rectLabel hd hg vs es w)=(L.copy i).val ∧
      rectVariable hd w∈U then
    (((integerDeformation R (L.label i) (fun s => (vs (rectVariable hd w) s,es (rectFactor hd w) s))).taylor
      ((t.val : ℤ)+1)).coeff (h+1) : ZMod p)
  else 0

theorem term_eval {d k Q g b p : ℕ} [Fact p.Prime] (hd : 0 < d) (hg : 0 < g) (r : Roles S A)
    (G : ClauseFamily (Fin d×Bool)) (hw : ∀ c∈G,c.card≤k)
    (vs : Fin d→Fin Q→Fin g) (es : Fin ((clauseBase (2*d))^k)→Fin Q→Fin g)
    (hCounts : ∀ a,bucketPrefix (rectActive (k:=k) G) (rectLabel hd hg vs es) ((clauseBase (2*d))^k*(2*d)) a≤b)
    (t : Fin Q) (a : Fin g) (x : GroupVariables (fun v => vs v t) a→Bool) (suffix : Fin d→Bool)
    (i : LiteralIndex G) (R h : ℕ) (M : Registers S A) (B : ℕ)
    (w : Fin ((clauseBase (2*d))^k*(2*d)))
    (hData : LocalFormMachine.Data (p:=p) hd hg r.base G hw vs es hCounts t a x suffix i R M B w)
    (H U : Finset (Fin d)) (hU : U⊆H)
    (hSupport : M.array r.support=supportPairWord H U) (hDegree : M.scalar r.degree=h+1)
    (hMags : ArraySpec (fun j => (CoefficientTable.taylorValue (Q:=Q) hg R j).natAbs) (M.array r.magnitudes))
    (hSigns : ArraySpec (fun j => negativeBit (CoefficientTable.taylorValue (Q:=Q) hg R j)) (M.array r.signs))
    (hQ : Q≤B) (hB : 2*p≤B) (hT : ((Q*((g*g)^Q))*((g*g)^Q))*(2*R+1)≤B) (hR : 2*R+1≤B) :
    (term r ((g*g)^Q) R t.val).Good B M ∧
      (term r ((g*g)^Q) R t.val).eval M=(summand (p:=p) hd hg G hw vs es hCounts t U i R h w).val := by
  let D := (g*g)^Q
  let L := scanIncidenceLayout hd hg G hw vs es hCounts
  let l := labelPack hg (L.label i)
  let s := rectLabel hd hg vs es w
  let v := rectVariable hd w
  have hm := hData.addresses.bounded
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hOne : 1≤B := by omega
  have hTwo : 2≤B := by omega
  obtain ⟨haG,haV⟩ := lookup_index M B r.base.active r.base.addr.idx hm hData.active w hData.addresses.idx
  obtain ⟨hlG,hlV⟩ := lookup_index M B r.base.label r.base.addr.idx hm hData.label w hData.addresses.idx
  have hrI : M.scalar r.base.addr.idx < (M.array r.base.ranks).length := by
    rw [hData.addresses.idx,hData.rankLength]; exact w.isLt
  have hrG : (Expr.lookup r.base.ranks (.reg r.base.addr.idx)).Good B M := ⟨hm.scalar _,hrI,by
    change (M.array r.base.ranks)[M.scalar r.base.addr.idx]?.getD 0≤B
    rw [List.getElem?_eq_getElem hrI,Option.getD_some]
    exact hm.cell _ _ (List.getElem_mem _)⟩
  have hv : (varIndex (A:=A) r.base.addr).eval M=v.val := by
    simp [varIndex,v,rectVariable,Expr.eval,Op.eval,hData.addresses.idx,hData.addresses.literals]
  have hmod : (Expr.binary .mod (.reg r.base.addr.idx) (.reg r.base.addr.literals) : Expr S A).Good B M :=
    ⟨hm.scalar _,hm.scalar _,(Nat.mod_le _ _).trans (hm.scalar _)⟩
  have hvG : (varIndex (A:=A) r.base.addr).Good B M := ⟨hmod,hTwo,by
    change (varIndex (A:=A) r.base.addr).eval M≤B
    rw [hv]
    exact v.isLt.le.trans (hData.addresses.vcount ▸ hm.scalar r.base.addr.vcount)⟩
  have hSp : ArraySpec (fun v : Fin d => if v∈H then if v∈U then 2 else 1 else 0) (M.array r.support) := by
    rw [hSupport]
    exact ArraySpec.ofFn _
  obtain ⟨hsG,hsV⟩ := lookup_expr M B r.support (varIndex r.base.addr) hm hSp v hv hvG
  have hSguard := eq_good (.lookup r.support (varIndex r.base.addr)) (.constant 2) M B hsG hTwo hOne
  have hsE : (supportGuard r).eval M=if v∈U then 1 else 0 := by
    change (if (Expr.lookup r.support (varIndex r.base.addr)).eval M=2 then 1 else 0)=_
    rw [hsV]
    by_cases h' : v∈U
    · simp [h',hU h']
    · by_cases hh : v∈H <;> simp [h',hh]
  have hK : (degreeGuard r R).eval M=if h+1≤2*R then 1 else 0 := by
    change (if M.scalar r.degree≤2*R then 1 else 0)=_
    rw [hDegree]
  have hKG : (degreeGuard r R).Good B M := ⟨hm.scalar _,by change 2*R≤B; omega,by
    change (degreeGuard r R).eval M≤B
    rw [hK]; split <;> omega⟩
  have hT' : (Q*D)*D≤B := (Nat.le_mul_of_pos_right _ (by omega : 0 < 2*R+1)).trans hT
  obtain ⟨hAd,hAdV⟩ := CoefficientTable.address_good hg (.constant t.val) (.reg r.base.targetLabel)
    (.lookup r.base.label (.reg r.base.addr.idx)) t l s M B (t.isLt.le.trans hQ) (hm.scalar _) hlG rfl hData.targetLabel hlV hT'
  let z : Fin (2*R+1) := ⟨(h+1)%(2*R+1),Nat.mod_lt _ (by omega)⟩
  let zExpr : Expr S A := .binary .mod (.reg r.degree) (.constant (2*R+1))
  have hzV : zExpr.eval M=z.val := by simp [zExpr,z,Expr.eval,Op.eval,hDegree]
  have hzG : zExpr.Good B M := ⟨hm.scalar _,hR,by
    change zExpr.eval M≤B
    rw [hzV]; exact z.isLt.le.trans hR⟩
  obtain ⟨hA,hAV⟩ := pairAddress_good (by omega : 0 < 2*R+1)
    (CoefficientTable.address D (.constant t.val) (.reg r.base.targetLabel) (.lookup r.base.label (.reg r.base.addr.idx)))
    zExpr (CoefficientTable.index t l s) z M B hAd hzG hAdV hzV hT
  let j := CoefficientTable.taylorIndex R t l s z
  have hCv := signedLookup_eval (p:=p) (CoefficientTable.taylorValue (Q:=Q) hg R) r.magnitudes r.signs _ r.base.modulus
    M j hAV hData.prime hMags.value hSigns.value
  have hCg := signedLookup_good (p:=p) (CoefficientTable.taylorValue (Q:=Q) hg R) r.magnitudes r.signs _ r.base.modulus
    M j B hB hm hA hAV hData.prime hMags hSigns
  change (coefficient r D R t.val).eval M=(CoefficientTable.taylorValue hg R j : ZMod p).val at hCv
  have hCLt : (coefficient r D R t.val).eval M<p := by rw [hCv]; exact ZMod.val_lt _
  have hAct : (LocalFormMachine.activeGuard r.base).eval M=(rectActive (k:=k) G w).toNat := haV
  have ha1 : (LocalFormMachine.activeGuard r.base).eval M≤1 := by rw [hAct]; cases rectActive (k:=k) G w <;> decide
  have hr1 : (LocalFormMachine.rankGuard r.base).eval M≤1 := by
    change (if (M.array r.base.ranks)[M.scalar r.base.addr.idx]?.getD 0=M.scalar r.base.targetCopy then 1 else 0)≤1
    by_cases hh : (M.array r.base.ranks)[M.scalar r.base.addr.idx]?.getD 0=M.scalar r.base.targetCopy <;> simp [hh]
  have hs1 : (supportGuard r).eval M≤1 := by rw [hsE]; split <;> omega
  have hk1 : (degreeGuard r R).eval M≤1 := by rw [hK]; split <;> omega
  have hrGuard := eq_good (.lookup r.base.ranks (.reg r.base.addr.idx)) (.reg r.base.targetCopy) M B hrG (hm.scalar _) hOne
  have hguards : ∀ e∈[LocalFormMachine.activeGuard r.base,LocalFormMachine.rankGuard r.base,supportGuard r,degreeGuard r R],
      e.Good B M ∧ e.eval M≤1 := by
    intro e he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl|rfl|rfl|rfl
    · exact ⟨haG,ha1⟩
    · exact ⟨hrGuard,hr1⟩
    · exact ⟨hSguard,hs1⟩
    · exact ⟨hKG,hk1⟩
  refine ⟨(guardedTerm_good _ _ M B p hCg hCLt (by omega) hguards).1,?_⟩
  by_cases ha : rectActive (k:=k) G w=true
  · have hRank : (LocalFormMachine.rankGuard r.base).eval M=
        if bucketPrefix (rectActive (k:=k) G) (rectLabel hd hg vs es) w.val (rectLabel hd hg vs es w)=(L.copy i).val then 1 else 0 := by
      change (if (M.array r.base.ranks)[M.scalar r.base.addr.idx]?.getD 0=M.scalar r.base.targetCopy then 1 else 0)=_
      rw [hData.addresses.idx,hData.rankValue w ha,hData.targetCopy]
    unfold term
    rw [guardedTerm_eval]
    simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,hAct,ha,Bool.toNat_true,hRank,hsE,hK,one_mul,mul_one,summand,true_and]
    rw [show (coefficient r ((g*g)^Q) R t.val).eval M=(CoefficientTable.taylorValue hg R j : ZMod p).val from hCv]
    have hC : CoefficientTable.taylorValue hg R j=
        ((integerDeformation R (L.label i) (fun u => (vs v u,es (rectFactor hd w) u))).taylor ((t.val : ℤ)+1)).coeff z.val :=
      CoefficientTable.taylorValue_index hg R t _ _ z
    rw [hC]
    by_cases hdeg : h+1≤2*R
    · have hz : z.val=h+1 := Nat.mod_eq_of_lt (by omega)
      rw [hz]
      by_cases hr : bucketPrefix (rectActive (k:=k) G) (rectLabel hd hg vs es) w.val (rectLabel hd hg vs es w)=(L.copy i).val <;>
        by_cases hu : v∈U <;> simp [L,v,hr,hu,hdeg]
    · have hzero : ((integerDeformation R (L.label i) (fun u => (vs v u,es (rectFactor hd w) u))).taylor
          ((t.val : ℤ)+1)).coeff (h+1)=0 :=
        coeff_eq_zero_of_natDegree_lt ((integerDeformation_taylor_degree R _ _ t).trans_lt (by omega))
      simp [hdeg,L,v,hzero]
  · have hAf : rectActive (k:=k) G w=false := by simpa using ha
    rw [show (term r D R t.val).eval M=0 from guardedTerm_zero _ _ M (LocalFormMachine.activeGuard r.base)
      (by simp) (by rw [hAct,hAf]; rfl)]
    simp [summand,ha]

end CorrectionMachine

end TruthMines.Core.Complexity.SubexponentialSAT
