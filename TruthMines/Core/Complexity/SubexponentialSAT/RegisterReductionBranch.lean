module

public import TruthMines.Core.Complexity.SubexponentialSAT.RegisterReductionFind

/-! Exact actual heart/petal branch construction followed by full
pruning. The original family is copied to a scratch bitset, the new
clauses are inserted there, and pruning overwrites the current
bitset without affecting the root copy. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT.RegisterReduction

open FiniteStackTM2.Structured Sparsification Finset RegisterFlower

variable {S A : Type} [DecidableEq S] [DecidableEq A]

structure Buffer (m k : ℕ) (xs : List ℕ) : Prop where
  length : xs.length=(clauseBase m)^k
  bound : ∀ x∈xs, x≤1

theorem buffer_of_family {m k : ℕ} {F : ClauseFamily (Fin m)} {xs : List ℕ} (h : FamilyBits k F xs) :
    Buffer m k xs := ⟨h.length,h.all_le⟩

theorem Buffer.prefix {m k : ℕ} {xs : List ℕ} (h : Buffer m k xs) (F : ClauseFamily (Fin m)) :
    BitsPrefix k F 0 xs := BitsPrefix.zero F xs h.length h.bound

def branchAdd (r : Roles S) (cur scratch : A) (k : ℕ) : FlowerBranch → RegCmd S A
  | .heart =>
      .seq (.copy (r (.flower 35)) (r (.heart 9)) (ne r (by decide)))
        (.seq (.clear (r (.heart 12))) (RegisterAddDifference.add (heartRoles r) scratch k))
  | .petals =>
      .seq (.copy (r (.flower 35)) (r (.petals 9)) (ne r (by decide)))
        (.seq (.copy (r (.flower 23)) (r (.petals 44)) (ne r (by decide)))
          (RegisterPetalAddition.query (petalRoles r) cur scratch k))

def child (r : Roles S) (cur scratch : A) (k : ℕ) (b : FlowerBranch) : RegCmd S A :=
  .seq (RegisterFamilyCopy.copy (copyRoles r) cur scratch)
    (.seq (branchAdd r cur scratch k b) (RegisterPrune.query (pruneRoles r) scratch cur k))

def branchAddCost (B m k : ℕ) : ℕ :=
  RegisterAddDifference.addCost B m k+RegisterPetalAddition.queryCost B m k+30*(B+3)

def childCost (B m k : ℕ) : ℕ :=
  20*(B+3)+(60*(B+3)+3)*B+1+branchAddCost B m k+RegisterPrune.queryCost B m k

omit [DecidableEq S] [DecidableEq A] in
theorem branchAdd_writesScalar (r : Roles S) (cur scratch : A) (k : ℕ) (b : FlowerBranch) (x : S)
    (h : ∀ i : Reg, r i≠x) : ¬ (branchAdd r cur scratch k b : RegCmd S A).writesScalar x := by
  cases b
  · have ha := RegisterAddDifference.add_writesScalar (heartRoles r) scratch k x
      (fun i _ _ _ _ => h (.heart i)) (h (.heart 21))
    simp [branchAdd,RegCmd.writesScalar,ha,h (.heart 9),h (.heart 12)]
  · have ha := RegisterPetalAddition.query_writesScalar (petalRoles r) cur scratch k x (fun i => h (.petals i))
    simp [branchAdd,RegCmd.writesScalar,ha,h (.petals 9),h (.petals 44)]

omit [DecidableEq S] [DecidableEq A] in
theorem branchAdd_writesArray (r : Roles S) (cur scratch : A) (k : ℕ) (b : FlowerBranch) (x : A)
    (hx : scratch≠x) : ¬ (branchAdd r cur scratch k b : RegCmd S A).writesArray x := by
  cases b <;> simp [branchAdd,RegCmd.writesArray,RegisterPetalAddition.query_writesArray,
    RegisterAddDifference.add_writesArray,hx]

omit [DecidableEq S] [DecidableEq A] in
theorem child_writesScalar (r : Roles S) (cur scratch : A) (k : ℕ) (b : FlowerBranch) (x : S)
    (h : ∀ i : Reg, r i≠x) : ¬ (child r cur scratch k b : RegCmd S A).writesScalar x := by
  have hc := RegisterFamilyCopy.copy_writesScalar (copyRoles r) cur scratch x
    (h (.copy 0)) (h (.copy 1)) (h (.copy 2))
  have hp := RegisterPrune.query_writesScalar (pruneRoles r) scratch cur k x (fun i => h (.prune i))
  simp [child,RegCmd.writesScalar,hc,hp,branchAdd_writesScalar r cur scratch k b x h]

omit [DecidableEq S] [DecidableEq A] in
theorem child_writesArray (r : Roles S) (cur scratch : A) (k : ℕ) (b : FlowerBranch) (x : A)
    (hc : cur≠x) (hs : scratch≠x) : ¬ (child r cur scratch k b : RegCmd S A).writesArray x := by
  simp [child,RegCmd.writesArray,RegisterFamilyCopy.copy_writesArray,RegisterPrune.query_writesArray,
    branchAdd_writesArray,hc,hs]

/-- Add precisely the heart or all the petals of the canonical
selected flower to the separate copy of the current family. -/
theorem branchAdd_exec (r : Roles S) (cur scratch : A) (hne : cur≠scratch) (k B m : ℕ)
    (F : ClauseFamily (Fin m)) (hw : ∀ D∈F, D.card≤k) (threshold : ℕ→ℕ)
    (M : Registers S A) (hF : FamilyBits k F (M.array cur)) (hD : FamilyBits k F (M.array scratch))
    (hB : (clauseBase m)^k≤B) (hmB : m+2≤B) (h : Data r M B m k)
    (j p z : ℕ) (hj : M.scalar (r (.flower 23))=j) (hz : M.scalar (r (.flower 35))=z)
    (hchosen : EncodedChosen k F threshold j p z) (b : FlowerBranch) :
    let w := flowerOfCode k F threshold j p z hchosen.pair hchosen.valid
    ∃ N t, t≤branchAddCost B m k ∧ RegExec (branchAdd r cur scratch k b) M N t ∧ Data r N B m k ∧
      FamilyBits k F (N.array cur) ∧ FamilyBits k (F∪w.added b) (N.array scratch) := by
  dsimp
  let w := flowerOfCode k F threshold j p z hchosen.pair hchosen.valid
  cases b
  · let P := M.setScalar (r (.heart 9)) z
    let Q := P.setScalar (r (.heart 12)) 0
    have hbz : z≤B := hz ▸ h.bound (.flower 35)
    have hP : Data r P B m k := h.setFree (.heart 9) z rfl hbz
    have hQ : Data r Q B m k := hP.setFree (.heart 12) 0 rfl (by omega)
    have h₁ : RegExec (.copy (r (.flower 35)) (r (.heart 9)) (ne r (by decide))) M P
        ((2*M.scalar (r (.heart 9))+1)+(5*z+2)) := by simpa [P,hz] using RegExec.copy M (r (.flower 35)) (r (.heart 9)) (ne r (by decide))
    have h₂ := RegExec.clear P (r (.heart 12))
    obtain ⟨N,t,ht,h₃,hN,hND⟩ := addHeart_exec r scratch k B m z F Q hD hB hmB hQ
      (by simp [Q,P,Registers.scalar_set_ne _ (ne r (by decide : Reg.heart 9≠Reg.heart 12))]) (by simp [Q])
    have hh : RegExec (branchAdd r cur scratch k .heart) M N
        (((2*M.scalar (r (.heart 9))+1)+(5*z+2))+(2*P.scalar (r (.heart 12))+1+t)) :=
      RegExec.seq h₁ (RegExec.seq h₂ h₃)
    refine ⟨N,_,?_,hh,hN,?_,?_⟩
    · have h9 := h.bound (.heart 9); have h12 := hP.bound (.heart 12)
      unfold branchAddCost; omega
    · rwa [hh.array_preserved cur (branchAdd_writesArray r cur scratch k .heart cur hne.symm)]
    · simpa [Flower.added,flowerOfCode,union_comm] using hND
  · let P := M.setScalar (r (.petals 9)) z
    let Q := P.setScalar (r (.petals 44)) j
    have hbz : z≤B := hz ▸ h.bound (.flower 35)
    have hbj : j≤B := hj ▸ h.bound (.flower 23)
    have hP : Data r P B m k := h.setFree (.petals 9) z rfl hbz
    have hQ : Data r Q B m k := hP.setFree (.petals 44) j rfl hbj
    have h₁ : RegExec (.copy (r (.flower 35)) (r (.petals 9)) (ne r (by decide))) M P
        ((2*M.scalar (r (.petals 9))+1)+(5*z+2)) := by simpa [P,hz] using RegExec.copy M (r (.flower 35)) (r (.petals 9)) (ne r (by decide))
    have h₂ : RegExec (.copy (r (.flower 23)) (r (.petals 44)) (ne r (by decide))) P Q
        ((2*M.scalar (r (.petals 44))+1)+(5*j+2)) := by
      simpa [P,Q,hj,Registers.scalar_set_ne _ (ne r (by decide : Reg.flower 23≠Reg.petals 9)),
        Registers.scalar_set_ne _ (ne r (by decide : Reg.petals 44≠Reg.petals 9))] using
        RegExec.copy P (r (.flower 23)) (r (.petals 44)) (ne r (by decide))
    obtain ⟨N,t,ht,h₃,hN,hNF,hND⟩ := addPetals_exec r cur scratch hne k B m j z F hw Q hF hD hB hmB hQ
      (by simp [Q]) (by simp [Q,P,Registers.scalar_set_ne _ (ne r (by decide : Reg.petals 9≠Reg.petals 44))])
    refine ⟨N,_,?_,RegExec.seq h₁ (RegExec.seq h₂ h₃),hN,hNF,?_⟩
    · have h9 := h.bound (.petals 9); have h44 := h.bound (.petals 44)
      unfold branchAddCost; omega
    · have he : addedPrefix k F j z ((clauseBase m)^k)=F∪w.petals := addedPrefix_full hw w z rfl
      rw [he] at hND
      exact hND

/-- Exact complete child family, using only the actual branch
insertion and pruning routines. Both bitsets remain bounded and
reusable. -/
theorem child_exec (r : Roles S) (cur scratch : A) (hne : cur≠scratch) (k B m : ℕ)
    (F : ClauseFamily (Fin m)) (hw : ∀ D∈F, D.card≤k) (threshold : ℕ→ℕ) (hpos : ∀ i, 0<threshold i)
    (M : Registers S A) (hF : FamilyBits k F (M.array cur)) (hD : Buffer m k (M.array scratch))
    (hB : (clauseBase m)^k≤B) (hmB : m+2≤B) (h : Data r M B m k)
    (j p z : ℕ) (hj : M.scalar (r (.flower 23))=j) (hz : M.scalar (r (.flower 35))=z)
    (hchosen : EncodedChosen k F threshold j p z) (b : FlowerBranch) :
    let w := flowerOfCode k F threshold j p z hchosen.pair hchosen.valid
    ∃ N t, t≤childCost B m k ∧ RegExec (child r cur scratch k b) M N t ∧ Data r N B m k ∧
      FamilyBits k (w.child b) (N.array cur) ∧ Buffer m k (N.array scratch) := by
  dsimp
  let w := flowerOfCode k F threshold j p z hchosen.pair hchosen.valid
  obtain ⟨P,t,ht,h₁,hPD,hPF,hPC⟩ := copyFamily_exec r cur scratch hne k B m F M hF (hD.prefix F) hB hmB h
  have hPFj : P.scalar (r (.flower 23))=j :=
    (h₁.scalar_preserved _ (RegisterFamilyCopy.copy_writesScalar _ cur scratch _ (ne r (by decide)) (ne r (by decide)) (ne r (by decide)))).trans hj
  have hPFz : P.scalar (r (.flower 35))=z :=
    (h₁.scalar_preserved _ (RegisterFamilyCopy.copy_writesScalar _ cur scratch _ (ne r (by decide)) (ne r (by decide)) (ne r (by decide)))).trans hz
  obtain ⟨Q,u,hu,h₂,hQD,hQF,hQG⟩ := branchAdd_exec r cur scratch hne k B m F hw threshold P hPF hPC hB hmB hPD
    j p z hPFj hPFz hchosen b
  let G := F∪w.added b
  have hGw : ∀ D∈G, D.card≤k := by
    intro D hD
    rcases mem_union.mp hD with hD|hD
    · exact hw D hD
    · obtain ⟨D',hD',hsub⟩ := w.added_proper_source (hpos p) b hD
      exact (card_le_card hsub.le).trans (hw D' hD')
  obtain ⟨N,v,hv,h₃,hN,hNG,hNC⟩ := pruneFamily_exec r scratch cur hne.symm k B m G hGw Q hQG
    ((buffer_of_family hQF).prefix (prune G)) hB hmB hQD
  refine ⟨N,t+(u+v),?_,RegExec.seq h₁ (RegExec.seq h₂ h₃),hN,hNC,buffer_of_family hNG⟩
  have ht' : t≤20*(B+3)+(60*(B+3)+3)*B+1 := ht.trans (by
    have hw' := Nat.mul_le_mul_left (60*(B+3)+3) hB
    omega)
  unfold childCost; omega

end TruthMines.Core.Complexity.SubexponentialSAT.RegisterReduction
