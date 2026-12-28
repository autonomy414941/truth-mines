module

public import TruthMines.Core.Complexity.SubexponentialSAT.ModularRegister
public import TruthMines.Core.Complexity.SubexponentialSAT.ExpressionArraySpec
public import TruthMines.Core.Complexity.SubexponentialSAT.FixedTable

/-! Signed fixed integer coefficients are stored as magnitude and sign
bits. Their residues at the input-dependent prime are computed by
bounded natural arithmetic, with no signed-big-integer operations. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT

open ModularRegister
open FiniteStackTM2.Structured BoundedLanguage.Expression RegisterBinary

def negativeBit (z : ℤ) : ℕ := if z < 0 then 1 else 0

def signedResidue (p : ℕ) (z : ℤ) : ℕ :=
  if z < 0 then (p-z.natAbs%p)%p else z.natAbs%p

theorem signedResidue_eq {p : ℕ} [NeZero p] (z : ℤ) :
    signedResidue p z=(z : ZMod p).val := by
  cases z with
  | ofNat n => simp [signedResidue,ZMod.val_natCast]
  | negSucc n =>
    have hneg : Int.negSucc n < 0 := by omega
    have he := val_sub_mod (0 : ZMod p) ((n+1 : ℕ) : ZMod p)
    have hcast : (Int.negSucc n : ZMod p) = -((n+1 : ℕ) : ZMod p) := by simp [Int.negSucc_eq]
    rw [signedResidue,ite_eq_left hneg,hcast]
    change (p-(n+1)%p)%p=_
    simpa only [ZMod.val_zero,zero_add,ZMod.val_natCast,zero_sub] using he

/-- Read the fixed table's magnitude/sign entries at an ordinary
bounded index, and form its residue by the actual expression code. -/
def signedLookup {S A : Type} (magnitudes signs : A) (i : Expr S A) (p : S) : Expr S A :=
  let a := Expr.binary .mod (.lookup magnitudes i) (.reg p)
  let s := Expr.lookup signs i
  .binary .mod (.binary .add (.binary .mul a (.binary .sub (.constant 1) s))
    (.binary .mul (.binary .sub (.reg p) a) s)) (.reg p)

variable {S A : Type}

theorem signedLookup_eval {p : ℕ} [NeZero p] {n : ℕ} (c : Fin n→ℤ)
    (magnitudes signs : A) (i : Expr S A) (modulus : S) (M : Registers S A) (j : Fin n)
    (hI : i.eval M=j.val) (hp : M.scalar modulus=p)
    (hMag : ∀ j : Fin n,(M.array magnitudes)[j.val]?.getD 0=(c j).natAbs)
    (hSign : ∀ j : Fin n,(M.array signs)[j.val]?.getD 0=negativeBit (c j)) :
    (signedLookup magnitudes signs i modulus).eval M=(c j : ZMod p).val := by
  rw [← signedResidue_eq]
  simp only [signedLookup,Expr.eval,Op.eval,hI,hMag,hSign,hp]
  unfold signedResidue negativeBit
  split <;> simp

theorem signedLookup_good {p : ℕ} [NeZero p] {n : ℕ} (c : Fin n→ℤ)
    (magnitudes signs : A) (i : Expr S A) (modulus : S) (M : Registers S A) (j : Fin n)
    (B : ℕ) (hB : 2*p≤B) (hM : BoundedLanguage.Bounded B M) (hGood : i.Good B M)
    (hI : i.eval M=j.val) (hp : M.scalar modulus=p)
    (hMag : ArraySpec (fun j => (c j).natAbs) (M.array magnitudes))
    (hSign : ArraySpec (fun j => negativeBit (c j)) (M.array signs)) :
    (signedLookup magnitudes signs i modulus).Good B M := by
  let a := Expr.binary .mod (.lookup magnitudes i) (.reg modulus)
  let s := Expr.lookup signs i
  let b := Expr.binary .sub (.constant 1) s
  let d := Expr.binary .sub (.reg modulus) a
  have ha : a.eval M=(c j).natAbs%p := by simp [a,Expr.eval,Op.eval,hI,hp,hMag.value j]
  have hs : s.eval M=negativeBit (c j) := by simp [s,Expr.eval,hI,hSign.value j]
  have hsa : s.eval M≤1 := by rw [hs]; unfold negativeBit; split <;> omega
  have hpa : a.eval M < p := by rw [ha]; exact Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne p))
  have hMagG : (Expr.lookup magnitudes i).Good B M := by
    refine ⟨hGood,?_,?_⟩
    · rw [hI,hMag.length]; exact j.isLt
    · have hj : j.val < (M.array magnitudes).length := by rw [hMag.length]; exact j.isLt
      change (M.array magnitudes)[i.eval M]?.getD 0≤B
      rw [hI,List.getElem?_eq_getElem hj,Option.getD_some]
      exact hM.cell _ _ (List.getElem_mem _)
  have haG : a.Good B M := by
    exact ⟨hMagG,hM.scalar _,by change a.eval M≤B; omega⟩
  have hone : 1≤B := by have := (Nat.pos_of_ne_zero (NeZero.ne p)); omega
  have hsG : s.Good B M := ⟨hGood,by rw [hI,hSign.length]; exact j.isLt,by change s.eval M≤B; exact hsa.trans hone⟩
  have hb : b.eval M≤1 := Nat.sub_le _ _
  have hd : d.eval M≤p := by
    change M.scalar modulus-a.eval M≤p
    rw [hp]
    exact Nat.sub_le _ _
  have hbG : b.Good B M := ⟨hone,hsG,by change b.eval M≤B; exact hb.trans hone⟩
  have hdG : d.Good B M := ⟨hM.scalar _,haG,by change d.eval M≤B; omega⟩
  have hab : a.eval M*b.eval M≤p := (Nat.mul_le_mul hpa.le hb).trans_eq (by simp)
  have hds : d.eval M*s.eval M≤p := (Nat.mul_le_mul hd hsa).trans_eq (by simp)
  refine ⟨⟨⟨haG,hbG,by change a.eval M*b.eval M≤B; omega⟩,⟨hdG,hsG,by change d.eval M*s.eval M≤B; omega⟩,?_⟩,hM.scalar _,?_⟩
  · change a.eval M*b.eval M+d.eval M*s.eval M≤B
    omega
  · change (a.eval M*b.eval M+d.eval M*s.eval M)%M.scalar modulus≤B
    exact (Nat.mod_le _ _).trans (by omega)

end TruthMines.Core.Complexity.SubexponentialSAT
