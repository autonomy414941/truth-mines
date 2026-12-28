module

public import TruthMines.Core.Complexity.SubexponentialSAT.ModularPolynomial
public import TruthMines.Core.Complexity.SubexponentialSAT.ExpressionFillRange
public import TruthMines.Core.Complexity.SubexponentialSAT.ModularExpressionList

/-! Actual bounded coefficient-array copy or affine complement.
A positive literal uses C(scale)-u, a negative literal uses u;
at the end of a clause the same operation subtracts the
unsatisfied product from its constant scale power. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT.ModularPolynomial

open Polynomial FiniteStackTM2.Structured BoundedLanguage.Expression RegisterBinary ModularRegister

theorem Coeffs.arraySpec {p J : ℕ} [Fact p.Prime] {P : Polynomial (ZMod p)} {xs : List ℕ}
    (h : Coeffs J P xs) : ArraySpec (fun j : Fin J => (P.coeff j.val).val) xs :=
  ⟨h.length,fun j => h.coeff j.val j.isLt j.isLt⟩

theorem ArraySpec.coeffs {p J : ℕ} [Fact p.Prime] {P : Polynomial (ZMod p)} {xs : List ℕ}
    (h : ArraySpec (fun j : Fin J => (P.coeff j.val).val) xs) : Coeffs J P xs := by
  refine ⟨h.length,?_,fun i _ hi => h.value ⟨i,hi⟩⟩
  intro x hx
  obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp hx
  have hi' : i<J := by rwa [h.length] at hi
  have hv := h.value ⟨i,hi'⟩
  rw [List.getElem?_eq_getElem hi,Option.getD_some,he] at hv
  rw [hv]
  exact ZMod.val_lt _

namespace Affine

variable {S A : Type}

structure Roles (S : Type) where
  idx : S
  rem : S
  one : S
  modulus : S
  scale : S
  positive : S

def source (r : Roles S) (a : A) : Expr S A := .lookup a (.reg r.idx)

def constantCoeff (r : Roles S) : Expr S A :=
  .binary .mul (.reg r.scale) (.binary .eq (.reg r.idx) (.constant 0))
def complement (r : Roles S) (a : A) : Expr S A :=
  .binary .mod (.binary .sub (.binary .add (.reg r.modulus) (constantCoeff r)) (source r a)) (.reg r.modulus)
def expr (r : Roles S) (a : A) : Expr S A :=
  .binary .add (.binary .mul (.reg r.positive) (complement r a))
    (.binary .mul (.binary .sub (.constant 1) (.reg r.positive)) (source r a))

noncomputable def polynomial {p : ℕ} (positive : Bool) (c : ZMod p) (P : Polynomial (ZMod p)) :
    Polynomial (ZMod p) := if positive then C c-P else P

theorem expr_eval {p J : ℕ} [Fact p.Prime] (r : Roles S) (a : A) (c : ZMod p) (P : Polynomial (ZMod p))
    (positive : Bool) (M : Registers S A) (B : ℕ) (j : Fin J) (hm : BoundedLanguage.Bounded B M)
    (hB : 2*p≤B) (hI : M.scalar r.idx=j.val) (hp : M.scalar r.modulus=p)
    (hc : M.scalar r.scale=c.val) (hPos : M.scalar r.positive=positive.toNat)
    (hSrc : Coeffs J P (M.array a)) :
    (expr r a).Good B M ∧ (expr r a).eval M=((polynomial positive c P).coeff j.val).val := by
  obtain ⟨hsG,hsV⟩ := lookup_index M B a r.idx hm hSrc.arraySpec j hI
  change (source r a).eval M=(P.coeff j.val).val at hsV
  have hsLt : (source r a).eval M<p := by rw [hsV]; exact ZMod.val_lt _
  have hp' : 0 < p := (Fact.out : p.Prime).pos
  have hOne : 1≤B := by omega
  let e : Expr S A := .binary .eq (.reg r.idx) (.constant 0)
  have he : e.eval M=if j.val=0 then 1 else 0 := by change (if M.scalar r.idx=0 then 1 else 0)=_; rw [hI]
  have heG := eq_good (.reg r.idx) (.constant 0) M B (hm.scalar _) (Nat.zero_le _) hOne
  have hELt : e.eval M≤1 := by rw [he]; split <;> omega
  have hcLt : M.scalar r.scale<p := by rw [hc]; exact ZMod.val_lt _
  have hC : (constantCoeff (A:=A) r).eval M=((C c).coeff j.val).val := by
    change M.scalar r.scale*e.eval M=_
    rw [hc,he,coeff_C]
    by_cases hh : j.val=0 <;> simp [hh]
  have hCLt : (constantCoeff (A:=A) r).eval M<p := by rw [hC]; exact ZMod.val_lt _
  have hCG : (constantCoeff (A:=A) r).Good B M :=
    ⟨hm.scalar _,heG,hCLt.le.trans (by omega)⟩
  have hAdd : M.scalar r.modulus+(constantCoeff (A:=A) r).eval M≤B := by omega
  have hSub : M.scalar r.modulus+(constantCoeff (A:=A) r).eval M-(source r a).eval M≤B :=
    (Nat.sub_le _ _).trans hAdd
  have hCompG : (complement r a).Good B M :=
    ⟨⟨⟨hm.scalar _,hCG,hAdd⟩,hsG,hSub⟩,hm.scalar _,(Nat.mod_le _ _).trans hSub⟩
  have hCompV : (complement r a).eval M=((C c-P).coeff j.val).val := by
    change (M.scalar r.modulus+(constantCoeff (A:=A) r).eval M-(source r a).eval M)%M.scalar r.modulus=_
    rw [hp,hC,hsV,Nat.add_comm p,val_sub_mod,coeff_sub]
  have hCompLt : (complement r a).eval M<p := by rw [hCompV]; exact ZMod.val_lt _
  let flag := Expr.reg r.positive (A:=A)
  let notFlag := Expr.binary .sub (.constant 1) flag
  have hFlag : flag.eval M=positive.toNat := hPos
  have hFlag1 : flag.eval M≤1 := by rw [hFlag]; cases positive <;> decide
  have hNot : notFlag.eval M=1-positive.toNat := by change 1-flag.eval M=_; rw [hFlag]
  have hNot1 : notFlag.eval M≤1 := Nat.sub_le _ _
  have hNotG : notFlag.Good B M := ⟨hOne,hm.scalar _,hNot1.trans hOne⟩
  have hMul1 : flag.eval M*(complement r a).eval M≤p :=
    (Nat.mul_le_mul hFlag1 hCompLt.le).trans_eq (one_mul _)
  have hMul2 : notFlag.eval M*(source r a).eval M≤p :=
    (Nat.mul_le_mul hNot1 hsLt.le).trans_eq (one_mul _)
  refine ⟨⟨⟨hm.scalar _,hCompG,hMul1.trans (by omega)⟩,⟨hNotG,hsG,hMul2.trans (by omega)⟩,?_⟩,?_⟩
  · change flag.eval M*(complement r a).eval M+notFlag.eval M*(source r a).eval M≤B
    omega
  · change flag.eval M*(complement r a).eval M+notFlag.eval M*(source r a).eval M=_
    rw [hFlag,hNot,hCompV,hsV]
    cases positive <;> simp [polynomial]

variable [DecidableEq S] [DecidableEq A]

def loop (r : Roles S) (src dst : A) : Stmt S A :=
  fillRange r.idx r.rem r.one dst (expr r src)

theorem loop_run {p J : ℕ} [Fact p.Prime] (r : Roles S) (src dst : A) (c : ZMod p)
    (P : Polynomial (ZMod p)) (positive : Bool) (M : Registers S A) (B : ℕ)
    (hm : BoundedLanguage.Bounded B M) (hB : 2*p≤B) (hI : M.scalar r.idx=0) (hR : M.scalar r.rem=J)
    (ho : M.scalar r.one=1) (hp : M.scalar r.modulus=p) (hc : M.scalar r.scale=c.val)
    (hPos : M.scalar r.positive=positive.toNat) (hSrc : Coeffs J P (M.array src))
    (hLen : (M.array dst).length=J) (ha : src≠dst)
    (hir : r.idx≠r.rem) (hio : r.idx≠r.one) (hro : r.rem≠r.one)
    (hmr : r.modulus≠r.idx ∧ r.modulus≠r.rem) (hcr : r.scale≠r.idx ∧ r.scale≠r.rem)
    (hpr : r.positive≠r.idx ∧ r.positive≠r.rem) :
    ∃ N u,u≤((expr r src).slots+11)*J+1 ∧ Run B (loop r src dst) M N u ∧
      BoundedLanguage.Bounded B N ∧ FillFrame r.idx r.rem dst M N ∧ Coeffs J (polynomial positive c P) (N.array dst) := by
  obtain ⟨N,u,hu,hN,hNb,hF,hOut⟩ := fillRange_run r.idx r.rem r.one dst hir hio hro (expr r src) B
    (fun j : Fin J => ((polynomial positive c P).coeff j.val).val) M hm hI hR ho hLen (by
      intro j N hNb hF hI _ _
      exact expr_eval r src c P positive N B j hNb hB hI
        ((hF.scalar _ hmr.1 hmr.2).trans hp) ((hF.scalar _ hcr.1 hcr.2).trans hc)
        ((hF.scalar _ hpr.1 hpr.2).trans hPos) (by simpa [hF.array _ ha] using hSrc))
  exact ⟨N,u,hu,hN,hNb,hF,ArraySpec.coeffs hOut⟩

end Affine

end TruthMines.Core.Complexity.SubexponentialSAT.ModularPolynomial
