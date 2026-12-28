module

public import TruthMines.Core.Complexity.SubexponentialSAT.GroupedDecide

/-! Exact zero-variable case of the canonical clause-family language.
Only the empty clause can be present, so its actual stored bit decides
satisfiability, even at width zero. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT.LeafRegisters

open Finset Sparsification FiniteStackTM2.Structured BoundedLanguage.Expression RegisterBinary
open scoped Classical

def leafFound : Scalar := 253
def leafMode : Scalar := 252

def zeroLeafExpr (k : ℕ) : Expr Scalar Buffer :=
  .binary .sub (.constant 1) (.lookup family (.constant (clauseCode k (∅ : Finset (Fin (2*0))))))

def zeroLeaf (k : ℕ) : Stmt Scalar Buffer := .set leafFound (zeroLeafExpr k)

theorem zeroLeaf_decides {k B : ℕ} (G : ClauseFamily (Fin 0×Bool)) (M : Registers Scalar Buffer) (h : LeafSource (k:=k) G B M) :
    ∃ N,Run B (zeroLeaf k) M N ((zeroLeafExpr k).slots+1) ∧ LeafSource (k:=k) G B N ∧
      N.scalar leafFound=(if ∃ x : Fin 0→Bool,Covers G (trueLiterals x) then 1 else 0) := by
  have hAll (c : Finset (Fin 0×Bool)) : c=∅ := by ext i; exact Fin.elim0 i.1
  let code := clauseCode k (∅ : Finset (Fin (2*0)))
  have hCode : code<(clauseBase (2*0))^k := clauseCode_bound (by simp)
  have hMem : code∈familyCodes k (indexedFamily G) ↔ (∅ : Finset (Fin 0×Bool))∈G := by
    constructor
    · intro hc
      obtain ⟨c,hc,_⟩ := mem_image.mp hc
      obtain ⟨u,hu,_⟩ := mem_image.mp hc
      simpa only [hAll u] using hu
    · intro hu
      exact mem_image.mpr ⟨∅,mem_image.mpr ⟨∅,hu,by simp⟩,rfl⟩
  have hSat : (∃ x : Fin 0→Bool,Covers G (trueLiterals x)) ↔ (∅ : Finset (Fin 0×Bool))∉G := by
    constructor
    · rintro ⟨x,hx⟩ hG
      obtain ⟨l,hl,_⟩ := hx ∅ hG
      simp at hl
    · intro hG
      refine ⟨Fin.elim0,?_⟩
      intro c hc
      exact False.elim (hG (hAll c ▸ hc))
  have hLen : code<(M.array family).length := by rw [h.family'.length]; exact hCode
  have hLookup : (M.array family)[code]?.getD 0=(if (∅ : Finset (Fin 0×Bool))∈G then 1 else 0) := by
    simpa [hMem] using h.family'.value code hLen
  have h1 : 1≤B := h.one' ▸ h.bounded.scalar one
  have hCodeB : code≤B := hLen.le.trans (h.bounded.length family)
  have hLookupB : (M.array family)[code]?.getD 0≤B := by rw [hLookup]; split <;> omega
  have hG : (zeroLeafExpr k).Good B M := by
    refine ⟨h1,⟨hCodeB,hLen,hLookupB⟩,?_⟩
    change 1-(M.array family)[code]?.getD 0≤B
    exact (Nat.sub_le _ _).trans h1
  have hVal : (zeroLeafExpr k).eval M=(if ∃ x : Fin 0→Bool,Covers G (trueLiterals x) then 1 else 0) := by
    change 1-(M.array family)[code]?.getD 0=_
    rw [hLookup]
    simp only [hSat]
    by_cases hG : (∅ : Finset (Fin 0×Bool))∈G <;> simp [hG]
  let N := M.setScalar leafFound ((zeroLeafExpr k).eval M)
  have hN : Run B (zeroLeaf k) M N ((zeroLeafExpr k).slots+1) := Run.set _ _ _ hG
  exact ⟨N,hN,h.reframe (hN.bounded h.bounded) (LeafFrame.set _ (by decide)),by simp [N,hVal]⟩

end TruthMines.Core.Complexity.SubexponentialSAT.LeafRegisters
