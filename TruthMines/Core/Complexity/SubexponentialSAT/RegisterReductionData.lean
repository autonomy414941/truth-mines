module

public import TruthMines.Core.Complexity.SubexponentialSAT.RegisterFlowerChosen
public import TruthMines.Core.Complexity.SubexponentialSAT.RegisterFamilyCopy
public import TruthMines.Core.Complexity.SubexponentialSAT.RegisterReductionQuery

/-! Disjoint scalar roles for the actual IPZ reduction machine. The
phase interface records only real register bounds and immutable
constants, with exact frame preservation across phase calls. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT.RegisterReduction

open FiniteStackTM2.Structured Sparsification Finset RegisterFlower

variable {S A : Type} [DecidableEq S] [DecidableEq A]

inductive Reg
  | flower (i : Fin 37)
  | copy (i : Fin 4)
  | petals (i : Fin 48)
  | heart (i : Fin 22)
  | prune (i : Fin 31)
  deriving DecidableEq, Fintype

abbrev Roles (S : Type) := Reg ↪ S

def flowerEmb : Fin 37 ↪ Reg := ⟨Reg.flower,fun _ _ h => Reg.flower.inj h⟩
def copyEmb : Fin 4 ↪ Reg := ⟨Reg.copy,fun _ _ h => Reg.copy.inj h⟩
def petalEmb : Fin 48 ↪ Reg := ⟨Reg.petals,fun _ _ h => Reg.petals.inj h⟩
def heartEmb : Fin 22 ↪ Reg := ⟨Reg.heart,fun _ _ h => Reg.heart.inj h⟩
def pruneEmb : Fin 31 ↪ Reg := ⟨Reg.prune,fun _ _ h => Reg.prune.inj h⟩

def flowerRoles (r : Roles S) : RegisterFlower.Roles S := flowerEmb.trans r

def copyRoles (r : Roles S) : RegisterFamilyCopy.Roles S :=
  copyEmb.trans r

def petalRoles (r : Roles S) : RegisterPetalAddition.Roles S :=
  petalEmb.trans r

def heartRoles (r : Roles S) : RegisterAddDifference.Roles S :=
  heartEmb.trans r

def pruneRoles (r : Roles S) : RegisterPrune.Roles S :=
  pruneEmb.trans r

omit [DecidableEq S] in
theorem ne (r : Roles S) {x y : Reg} (h : x≠y) : r x≠r y := fun he => h (r.injective he)

omit [DecidableEq S] in
@[simp] theorem flowerRoles_apply (r : Roles S) (i : Fin 37) : flowerRoles r i=r (.flower i) := rfl
omit [DecidableEq S] in
@[simp] theorem copyRoles_apply (r : Roles S) (i : Fin 4) : copyRoles r i=r (.copy i) := rfl
omit [DecidableEq S] in
@[simp] theorem petalRoles_apply (r : Roles S) (i : Fin 48) : petalRoles r i=r (.petals i) := rfl
omit [DecidableEq S] in
@[simp] theorem heartRoles_apply (r : Roles S) (i : Fin 22) : heartRoles r i=r (.heart i) := rfl
omit [DecidableEq S] in
@[simp] theorem pruneRoles_apply (r : Roles S) (i : Fin 31) : pruneRoles r i=r (.prune i) := rfl

/-- The only values reserved across phases. All other roles may be
used as bounded scratch. -/
def fixedValue (m k : ℕ) : Reg → Option ℕ
  | .flower i => if i=18 then some m else if i=10 then some (clauseBase m) else
      if i=26 then some ((clauseBase m)^k) else none
  | .copy i => if i=3 then some ((clauseBase m)^k) else none
  | .petals i => if i=18 ∨ i=41 then some m else if i=10 ∨ i=31 then some (clauseBase m) else
      if i=46 then some 0 else if i=47 then some ((clauseBase m)^k) else none
  | .heart i => if i=20 then some m else if i=10 then some (clauseBase m) else none
  | .prune i => if i=18 then some m else if i=10 then some (clauseBase m) else
      if i=23 then some 0 else if i=26 then some ((clauseBase m)^k) else none

structure Data (r : Roles S) (M : Registers S A) (B m k : ℕ) : Prop where
  bound : ∀ i : Reg, M.scalar (r i)≤B
  fixed : ∀ i v, fixedValue m k i=some v → M.scalar (r i)=v

omit [DecidableEq S] [DecidableEq A] in
theorem Data.flower {r : Roles S} {M : Registers S A} {B m k : ℕ} (h : Data r M B m k) :
    CommonData (flowerRoles r) M B m k := ⟨fun i => h.bound (.flower i),
      h.fixed (.flower 18) _ rfl,h.fixed (.flower 10) _ rfl,h.fixed (.flower 26) _ rfl⟩

omit [DecidableEq S] [DecidableEq A] in
theorem Data.prune {r : Roles S} {M : Registers S A} {B m k : ℕ} (h : Data r M B m k) :
    RegisterPrune.Data (pruneRoles r) M B m k := ⟨fun i => h.bound (.prune i),
      h.fixed (.prune 18) _ rfl,h.fixed (.prune 10) _ rfl,h.fixed (.prune 23) _ rfl,h.fixed (.prune 26) _ rfl⟩

omit [DecidableEq S] [DecidableEq A] in
theorem Data.petals {r : Roles S} {M : Registers S A} {B m k : ℕ} (h : Data r M B m k)
    {j z : ℕ} (hj : M.scalar (r (.petals 44))=j) (hz : M.scalar (r (.petals 9))=z) :
    RegisterPetalAddition.Data (petalRoles r) M B m k j z :=
  ⟨fun i => h.bound (.petals i),h.fixed (.petals 18) _ rfl,h.fixed (.petals 10) _ rfl,
    h.fixed (.petals 41) _ rfl,h.fixed (.petals 31) _ rfl,hz,hj,h.fixed (.petals 46) _ rfl,
    h.fixed (.petals 47) _ rfl⟩

/-- A phase call supplies bounds and immutable constants on its own
roles. Outside them the actual register frame rule suffices. -/
theorem Data.afterPhase {P : Type} {r : Roles S} {M N : Registers S A} {B m k t : ℕ}
    {cmd : RegCmd S A} (h : Data r M B m k) (e : P ↪ Reg) (he : RegExec cmd M N t)
    (hframe : ∀ x, (∀ i, r (e i)≠x) → ¬cmd.writesScalar x)
    (hb : ∀ i, N.scalar (r (e i))≤B)
    (hv : ∀ i v, fixedValue m k (e i)=some v → N.scalar (r (e i))=v) :
    Data r N B m k := by
  constructor
  · intro l
    by_cases hl : ∃ i, e i=l
    · obtain ⟨i,rfl⟩ := hl
      exact hb i
    · rw [he.scalar_preserved _ (hframe _ (fun i hei => hl ⟨i,r.injective hei⟩))]
      exact h.bound l
  · intro l v hl
    by_cases he' : ∃ i, e i=l
    · obtain ⟨i,rfl⟩ := he'
      exact hv i v hl
    · rw [he.scalar_preserved _ (hframe _ (fun i hei => he' ⟨i,r.injective hei⟩))]
      exact h.fixed l v hl

omit [DecidableEq A] in
theorem Data.setFree {r : Roles S} {M : Registers S A} {B m k : ℕ} (h : Data r M B m k)
    (i : Reg) (v : ℕ) (hi : fixedValue m k i=none) (hv : v≤B) :
    Data r (M.setScalar (r i) v) B m k := by
  constructor
  · intro j
    by_cases hj : j=i
    · subst j; simpa using hv
    · rw [Registers.scalar_set_ne _ (ne r hj)]
      exact h.bound j
  · intro j w hj
    have hne : j≠i := fun he => by rw [he,hi] at hj; contradiction
    rw [Registers.scalar_set_ne _ (ne r hne)]
    exact h.fixed j w hj

end TruthMines.Core.Complexity.SubexponentialSAT.RegisterReduction
