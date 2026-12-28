module

public import TruthMines.Core.Complexity.SubexponentialSAT.PrimeValue
public import TruthMines.Core.Complexity.SubexponentialSAT.TrialPrime

/-! Trial division of the current prime candidate in the same fixed
register language as the separated counting routine. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT.LeafRegisters

open Sparsification FiniteStackTM2.Structured BoundedLanguage.Expression RegisterBinary

def primeRemaining : Scalar := 136
def primeFound : Scalar := 137
def trialRoles : TrialPrime.Roles Scalar where
  toFun := ![138,139,one,modulus,140,141,142,143]
  inj' := by decide

def trialSetup : List (Scalar×Expr Scalar Buffer) :=
  [(trialRoles 0,.constant 0),(trialRoles 1,.binary .sub (.reg modulus) (.constant 2)),
    (trialRoles 4,.constant 2),(trialRoles 7,.constant 1)]

def trialCompute : Stmt Scalar Buffer :=
  .seq (setMany trialSetup) (.primitive (TrialPrime.loop trialRoles))

def trialCost (p : ℕ) : ℕ := setManyCost trialSetup+7*(p-2)+1

def trialWrites : List Scalar := [trialRoles 0,trialRoles 1,trialRoles 4,trialRoles 5,trialRoles 6,trialRoles 7]

structure TrialFrame (M N : Registers Scalar Buffer) : Prop where
  scalar : ∀ s,s∉trialWrites→N.scalar s=M.scalar s
  array : N.array=M.array

theorem trialCompute_run {B p : ℕ} (M : Registers Scalar Buffer) (h : BoundedLanguage.Bounded B M)
    (hp : M.scalar modulus=p) (ho : M.scalar one=1) (h2 : 2≤p) :
    ∃ N u,u≤trialCost p ∧ Run B trialCompute M N u ∧ BoundedLanguage.Bounded B N ∧
      TrialFrame M N ∧ N.scalar (trialRoles 7)=(if p.Prime then 1 else 0) := by
  let V := (((M.setScalar (trialRoles 0) 0).setScalar (trialRoles 1) (p-2)).setScalar (trialRoles 4) 2).setScalar (trialRoles 7) 1
  have hpB : p≤B := hp ▸ h.scalar modulus
  have hG : setManyGood B trialSetup M := by
    change 0≤B ∧ ((M.setScalar (trialRoles 0) 0).scalar modulus≤B ∧ 2≤B ∧
      ((M.setScalar (trialRoles 0) 0).scalar modulus-2)≤B) ∧ 2≤B ∧ 1≤B ∧ True
    rw [Registers.scalar_set_ne _ (by decide : modulus≠trialRoles 0),hp]
    exact ⟨Nat.zero_le _,⟨hpB,by omega,by omega⟩,by omega,by omega,trivial⟩
  have hV : Run B (setMany trialSetup) M V (setManyCost trialSetup) := by
    simpa only [V,trialSetup,setManyState,Expr.eval,Op.eval,Registers.scalar_set_ne _ (by decide : modulus≠trialRoles 0),hp] using
      setMany_run trialSetup M B hG
  have hVb := hV.bounded h
  have hVS (s : Scalar) (hs : s∉trialWrites) : V.scalar s=M.scalar s := by
    have hn (a : Scalar) (ha : a∈trialWrites) : s≠a := fun he => hs (he.symm ▸ ha)
    simp [V,Registers.scalar_set_ne _ (hn _ (by decide : trialRoles 0∈trialWrites)),
      Registers.scalar_set_ne _ (hn _ (by decide : trialRoles 1∈trialWrites)),
      Registers.scalar_set_ne _ (hn _ (by decide : trialRoles 4∈trialWrites)),
      Registers.scalar_set_ne _ (hn _ (by decide : trialRoles 7∈trialWrites))]
  have hVI : V.scalar (trialRoles 0)=0 := by
    simp [V,Registers.scalar_set_ne _ (by decide : trialRoles 0≠trialRoles 1),
      Registers.scalar_set_ne _ (by decide : trialRoles 0≠trialRoles 4),
      Registers.scalar_set_ne _ (by decide : trialRoles 0≠trialRoles 7)]
  have hVR : V.scalar (trialRoles 1)=p-2 := by
    simp [V,Registers.scalar_set_ne _ (by decide : trialRoles 1≠trialRoles 4),Registers.scalar_set_ne _ (by decide : trialRoles 1≠trialRoles 7)]
  have hV2 : V.scalar (trialRoles 4)=2 := by
    simp [V,Registers.scalar_set_ne _ (by decide : trialRoles 4≠trialRoles 7)]
  have hV7 : V.scalar (trialRoles 7)=1 := by simp [V]
  have hVD : TrialPrime.Data trialRoles V B p 0 := by
    refine ⟨hVb,?_,?_,hV2,by simp [hV7,TrialPrime.noDivisor_zero]⟩
    · exact (hVS modulus (by decide)).trans hp
    · exact (hVS one (by decide)).trans ho
  obtain ⟨N,t,ht,hN,hND,hPrime⟩ := TrialPrime.loop_exec trialRoles V B p hVI hVR hVD h2
  refine ⟨N,setManyCost trialSetup+t,by unfold trialCost; omega,Run.seq hV (Run.primitive hN hND.bounded),hND.bounded,?_,hPrime⟩
  refine ⟨?_,?_⟩
  · intro s hs
    have hn (a : Scalar) (ha : a∈trialWrites) : a≠s := fun he => hs (he ▸ ha)
    have hNo : ¬(TrialPrime.loop (A:=Buffer) trialRoles).writesScalar s := by
      simp [TrialPrime.loop,BoundedLanguage.forRange,BoundedLanguage.Cmd.writesScalar,
        TrialPrime.step_writesScalar trialRoles s (hn _ (by decide)) (hn _ (by decide)) (hn _ (by decide)),
        hn _ (by decide : trialRoles 0∈trialWrites),hn _ (by decide : trialRoles 1∈trialWrites)]
    exact (hN.scalar_preserved s hNo).trans (hVS s hs)
  · funext a
    exact hN.array_preserved a (by simp [TrialPrime.loop,BoundedLanguage.forRange,BoundedLanguage.Cmd.writesArray,
      TrialPrime.step_writesArray trialRoles a])

theorem TrialFrame.raw {M N : Registers Scalar Buffer} (h : TrialFrame M N) : RawLeafFrame M N := by
  refine ⟨?_,fun a _ => congrFun h.array a⟩
  intro s hs
  apply h.scalar
  simp only [rawScalars,List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

end TruthMines.Core.Complexity.SubexponentialSAT.LeafRegisters
