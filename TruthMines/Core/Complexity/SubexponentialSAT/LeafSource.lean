module

public import TruthMines.Core.Complexity.SubexponentialSAT.CoefficientCompute

/-! A leaf's original bounded family representation and the exact
incidence scan shared by both the direct and separated evaluators. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT.LeafRegisters

open Finset Sparsification FiniteStackTM2.Structured BoundedLanguage.Expression

structure LeafSource {d k : ℕ} (G : ClauseFamily (Fin d×Bool)) (B : ℕ) (M : Registers Scalar Buffer) : Prop where
  bounded : BoundedLanguage.Bounded B M
  variables' : M.scalar variableCount=d
  literals : M.scalar literalCount=2*d
  factors : M.scalar factorCount=(clauseBase (2*d))^k
  span : M.scalar slotCount=(clauseBase (2*d))^k*(2*d)
  one' : M.scalar one=1
  family' : FamilyBits k (indexedFamily G) (M.array family)

def leafScalars : List Scalar := [variableCount,literalCount,factorCount,slotCount,one]

structure LeafFrame (M N : Registers Scalar Buffer) : Prop where
  scalar : ∀ x∈leafScalars,N.scalar x=M.scalar x
  family' : N.array family=M.array family

theorem LeafSource.reframe {d k B : ℕ} {G : ClauseFamily (Fin d×Bool)} {M N : Registers Scalar Buffer}
    (h : LeafSource (k:=k) G B M) (hb : BoundedLanguage.Bounded B N) (hf : LeafFrame M N) :
    LeafSource (k:=k) G B N :=
  ⟨hb,(hf.scalar _ (by decide)).trans h.variables',(hf.scalar _ (by decide)).trans h.literals,
    (hf.scalar _ (by decide)).trans h.factors,(hf.scalar _ (by decide)).trans h.span,
    (hf.scalar _ (by decide)).trans h.one',by rw [hf.family']; exact h.family'⟩

theorem LeafFrame.trans {M N P : Registers Scalar Buffer} (h : LeafFrame M N) (h' : LeafFrame N P) : LeafFrame M P :=
  ⟨fun x hx => (h'.scalar x hx).trans (h.scalar x hx),h'.family'.trans h.family'⟩

theorem LeafFrame.set {M : Registers Scalar Buffer} {x : Scalar} (v : ℕ) (hx : x∉leafScalars) :
    LeafFrame M (M.setScalar x v) := by
  refine ⟨?_,rfl⟩
  intro y hy
  have hn : y≠x := by intro he; subst y; exact hx hy
  exact Registers.scalar_set_ne _ hn _

structure BitmapSource {d k : ℕ} (G : ClauseFamily (Fin d×Bool)) (B : ℕ) (M : Registers Scalar Buffer) : Prop where
  leaf : LeafSource (k:=k) G B M
  count : M.scalar incidenceCount=Fintype.card (LiteralIndex G)
  active : ArraySpec (fun j => (rectActive (k:=k) G j).toNat) (M.array bitmap)

theorem BitmapSource.reframe {d k B : ℕ} {G : ClauseFamily (Fin d×Bool)} {M N : Registers Scalar Buffer}
    (h : BitmapSource (k:=k) G B M) (hb : BoundedLanguage.Bounded B N) (hf : LeafFrame M N)
    (hc : N.scalar incidenceCount=M.scalar incidenceCount) (ha : N.array bitmap=M.array bitmap) :
    BitmapSource (k:=k) G B N :=
  ⟨h.leaf.reframe hb hf,hc.trans h.count,by rw [ha]; exact h.active⟩

theorem bitmapSource_run {d k B : ℕ} {G : ClauseFamily (Fin d×Bool)} (hd : 0<d) (hw : ∀ c∈G,c.card≤k)
    (M : Registers Scalar Buffer) (h : LeafSource (k:=k) G B M) (hbase : 2*d+2≤B) :
    ∃ N u,u≤bitmapComputeCost k ((clauseBase (2*d))^k*(2*d)) ∧ Run B (bitmapCompute k) M N u ∧
      BitmapSource (k:=k) G B N ∧ BitmapFrame M N := by
  obtain ⟨N,u,hu,hN,hNb,hNF,hNA,hNC⟩ := bitmapCompute_run hd G hw M h.bounded h.one' h.literals h.span hbase h.family'
  have hF : LeafFrame M N := by
    refine ⟨?_,hNF.array _ (by decide)⟩
    intro x hx
    simp only [leafScalars,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl <;> exact hNF.scalar _ (by decide) (by decide) (by decide) (by decide) (by decide)
  exact ⟨N,u,hu,hN,⟨h.reframe hNb hF,hNC,hNA⟩,hNF⟩

end TruthMines.Core.Complexity.SubexponentialSAT.LeafRegisters
