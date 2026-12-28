module

public import TruthMines.Core.Complexity.SubexponentialSAT.LocalFormLoop

/-! Preserve the mathematical input data while a separate polynomial
array or loop control changes. Only the listed source arrays and
scalars are required to agree. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT.LocalFormMachine

open Finset Sparsification FiniteStackTM2.Structured BoundedLanguage.Expression RegisterBinary LabelExpression
open scoped Classical

variable {S A : Type}

def staticArrays (r : Roles S A) : List A :=
  [r.active,r.label,r.ranks,r.vc,r.ec,r.groupRanks,r.digits,r.magnitudes,r.signs]

theorem Data.reframe {d k Q g b p : ℕ} (hd : 0 < d) (hg : 0 < g) (r : Roles S A)
    (G : ClauseFamily (Fin d×Bool)) (hw : ∀ c∈G,c.card≤k)
    (vs : Fin d→Fin Q→Fin g) (es : Fin ((clauseBase (2*d))^k)→Fin Q→Fin g)
    (hCounts : ∀ a,bucketPrefix (rectActive (k:=k) G) (rectLabel hd hg vs es) ((clauseBase (2*d))^k*(2*d)) a≤b)
    (t : Fin Q) (a : Fin g) (x : GroupVariables (fun v => vs v t) a→Bool) (suffix : Fin d→Bool)
    (i : LiteralIndex G) (R : ℕ) (M N : Registers S A) (B : ℕ)
    (w j : Fin ((clauseBase (2*d))^k*(2*d)))
    (h : Data (p:=p) hd hg r G hw vs es hCounts t a x suffix i R M B w)
    (hb : BoundedLanguage.Bounded B N) (hi : N.scalar r.addr.idx=j.val)
    (hs : ∀ s∈staticScalars r,N.scalar s=M.scalar s)
    (ha : ∀ a∈staticArrays r,N.array a=M.array a) :
    Data (p:=p) hd hg r G hw vs es hCounts t a x suffix i R N B j := by
  refine ⟨⟨hb,?_,?_,hi,?_,?_,?_⟩,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simpa [ha r.vc (by simp [staticArrays])] using h.addresses.vTable
  · simpa [ha r.ec (by simp [staticArrays])] using h.addresses.eTable
  · exact (hs _ (by simp [staticScalars])).trans h.addresses.literals
  · exact (hs _ (by simp [staticScalars])).trans h.addresses.vcount
  · exact (hs _ (by simp [staticScalars])).trans h.addresses.fcount
  · exact (hs _ (by simp [staticScalars])).trans h.targetLabel
  · exact (hs _ (by simp [staticScalars])).trans h.targetCopy
  · exact (hs _ (by simp [staticScalars])).trans h.targetColor
  · exact (hs _ (by simp [staticScalars])).trans h.group
  · exact (hs _ (by simp [staticScalars])).trans h.prime
  · simpa [ha r.active (by simp [staticArrays])] using h.active
  · simpa [ha r.label (by simp [staticArrays])] using h.label
  · simpa [ha r.ranks (by simp [staticArrays])] using h.rankLength
  · simpa [ha r.ranks (by simp [staticArrays])] using h.rankValue
  · simpa [ha r.groupRanks (by simp [staticArrays])] using h.groupRanks
  · simpa [ha r.digits (by simp [staticArrays])] using h.digits
  · simpa [ha r.magnitudes (by simp [staticArrays])] using h.magnitudes
  · simpa [ha r.signs (by simp [staticArrays])] using h.signs

end TruthMines.Core.Complexity.SubexponentialSAT.LocalFormMachine
