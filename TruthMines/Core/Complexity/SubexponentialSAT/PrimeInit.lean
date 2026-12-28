module

public import TruthMines.Core.Complexity.SubexponentialSAT.RawLeafData

/-! Initialize precisely the buffers used by each modular leaf evaluation.
The prepared schedules are reused, and all allocated arrays have runtime
length rather than an input-dependent finite control. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT.LeafRegisters

open Finset Sparsification FiniteStackTM2.Structured BoundedLanguage.Expression ModularPolynomial RegisterBinary
open scoped Polynomial Classical

def primeScaleExpr (D : ℕ) : Expr Scalar Buffer := .binary .mod (.constant D) (.reg modulus)
def jetsLenExpr (Q : ℕ) : Expr Scalar Buffer := .binary .mul (.constant Q) (.reg polyLength)
def primeWork : List Buffer := supportWork++interpWork

def primeInit (Q D : ℕ) : Stmt Scalar Buffer :=
  .seq (.set scale (primeScaleExpr D)) (.seq (allocBuffer assignment (.reg variableCount))
    (.seq (allocBuffer jets (jetsLenExpr Q)) (allocList polyLength primeWork)))

def primeInitCost (Q D d J : ℕ) : ℕ :=
  (primeScaleExpr D).slots+1+allocCost (.reg variableCount) d+allocCost (jetsLenExpr Q) (Q*J)+allocListCost polyLength J primeWork.length

structure PrimeInitData {d k Q g b : ℕ} (C : Context d k Q g b) (R p J B : ℕ)
    (M : Registers Scalar Buffer) : Prop where
  raw : RawLeafData C R J B M
  jet : JetInput C R p J B M
  jetLength : (M.array jets).length=Q*J
  interp : ∀ a∈interpWork,ReadyBuffer p J M a

theorem raw_scalar_alloc (s : Scalar) (hs : s∈rawScalars) :
    s≠allocRem ∧ s≠allocZero ∧ s≠scale := by
  simp only [rawScalars,List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem raw_array_alloc (a : Buffer) (ha : a∈rawArrays) :
    a≠assignment ∧ a≠jets ∧ a∉primeWork := by
  simp only [rawArrays,baseArrays,List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem primeInit_run {d k Q g b R p J B : ℕ} [Fact p.Prime] (C : Context d k Q g b)
    (M : Registers Scalar Buffer) (h : RawLeafData C R J B M) (hp : M.scalar modulus=p)
    (hB : (p+1)^2≤B) :
    let D := localScale (α:=Fin g) (Q:=Q) R
    ∃ N u,u≤primeInitCost Q D d J ∧ Run B (primeInit Q D) M N u ∧
      PrimeInitData C R p J B N ∧ RawLeafFrame M N ∧
      (∀ s,135<s.val→N.scalar s=M.scalar s) := by
  let D := localScale (α:=Fin g) (Q:=Q) R
  have hSD : (primeScaleExpr D).eval M=(D : ZMod p).val := by simp [primeScaleExpr,Expr.eval,Op.eval,hp,ZMod.val_natCast]
  have hSG : (primeScaleExpr D).Good B M := by
    exact ⟨h.boundScale,h.bounded.scalar _,by change (primeScaleExpr D).eval M≤B; rw [hSD]; exact (ZMod.val_lt _).le.trans (by nlinarith)⟩
  let V := M.setScalar scale (D : ZMod p).val
  have hV : Run B (.set scale (primeScaleExpr D)) M V ((primeScaleExpr D).slots+1) :=
    by simpa only [V,hSD] using Run.set M scale (primeScaleExpr D) hSG
  have hVR := h.reframe (hV.bounded h.bounded) (rawSet _ (by decide))
  have hVP : V.scalar modulus=p := (Registers.scalar_set_ne _ (by decide : modulus≠scale) _).trans hp
  obtain ⟨W,t,ht,hW,hWb,hWF,hWA⟩ := allocBuffer_run assignment (.reg variableCount) B d V hVR.bounded
    (hVR.bounded.scalar _) hVR.variables' hVR.one'
  have hWF' : RawLeafFrame V W :=
    ⟨fun s hs => hWF.scalar s (raw_scalar_alloc s hs).1 (raw_scalar_alloc s hs).2.1,
      fun a ha => hWF.array a (raw_array_alloc a ha).1⟩
  have hWR := hVR.reframe hWb hWF'
  have hLen : (jetsLenExpr Q).eval W=Q*J := by simp [jetsLenExpr,Expr.eval,Op.eval,hWR.length]
  have hGood : (jetsLenExpr Q).Good B W := ⟨hWR.boundQ,hWR.bounded.scalar _,by change (jetsLenExpr Q).eval W≤B; rw [hLen]; exact hWR.boundJets⟩
  obtain ⟨X,v,hv,hX,hXb,hXF,hXT⟩ := allocBuffer_run jets (jetsLenExpr Q) B (Q*J) W hWR.bounded hGood hLen hWR.one'
  have hXF' : RawLeafFrame W X :=
    ⟨fun s hs => hXF.scalar s (raw_scalar_alloc s hs).1 (raw_scalar_alloc s hs).2.1,
      fun a ha => hXF.array a (raw_array_alloc a ha).2.1⟩
  have hXR := hWR.reframe hXb hXF'
  obtain ⟨N,u,hu,hN,hNb,hNF,hNA⟩ := allocList_run polyLength B J primeWork X hXR.bounded hXR.length hXR.one' (by decide) (by decide)
  have hNF' : RawLeafFrame X N :=
    ⟨fun s hs => hNF.scalar s (raw_scalar_alloc s hs).1 (raw_scalar_alloc s hs).2.1,
      fun a ha => hNF.array a (raw_array_alloc a ha).2.2⟩
  have hNR := hXR.reframe hNb hNF'
  have hNP : N.scalar modulus=p := by
    rw [hNF.scalar _ (by decide) (by decide),hXF.scalar _ (by decide) (by decide),hWF.scalar _ (by decide) (by decide),hVP]
  have hNS : N.scalar scale=(D : ZMod p).val := by
    rw [hNF.scalar _ (by decide) (by decide),hXF.scalar _ (by decide) (by decide),hWF.scalar _ (by decide) (by decide)]
    simp [V]
  have hAS : N.array assignment=List.replicate d 0 := by
    rw [hNF.array _ (by decide),hXF.array _ (by decide),hWA]
  have hJS : N.array jets=List.replicate (Q*J) 0 := by
    rw [hNF.array _ (by decide),hXT]
  have hWork (a : Buffer) (ha : a∈primeWork) : ReadyBuffer p J N a :=
    readyBuffer_ofZeros (hNA a ha)
  refine ⟨N,(primeScaleExpr D).slots+1+(t+(v+u)),?_,Run.seq hV (Run.seq hW (Run.seq hX hN)),?_,?_,?_⟩
  · unfold primeInitCost
    dsimp only [D]
    omega
  · refine ⟨hNR,⟨hNR.toBase hNP hNS hB,hNR.counts,by simp [hAS],?_,?_,hNR.boundCopies,hNR.boundModes,hNR.boundWord⟩,
      by simp [hJS],?_⟩
    · intro z hz
      rw [hAS] at hz
      have he : z=0 := List.eq_of_mem_replicate hz
      omega
    · intro a ha
      exact hWork a (List.mem_append_left _ ha)
    · intro a ha
      exact hWork a (List.mem_append_right _ ha)
  · exact ((rawSet _ (by decide : scale∉rawScalars)).trans hWF').trans (hXF'.trans hNF')
  · intro s hs
    have hn (a : Scalar) (ha : a.val≤135) : s≠a := fun he => by rw [he] at hs; omega
    rw [hNF.scalar s (hn _ (by decide)) (hn _ (by decide)),
      hXF.scalar s (hn _ (by decide)) (hn _ (by decide)),hWF.scalar s (hn _ (by decide)) (hn _ (by decide))]
    exact Registers.scalar_set_ne _ (hn _ (by decide)) _

end TruthMines.Core.Complexity.SubexponentialSAT.LeafRegisters
