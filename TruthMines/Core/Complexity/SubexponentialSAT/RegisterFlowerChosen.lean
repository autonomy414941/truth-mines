module

public import TruthMines.Core.Complexity.SubexponentialSAT.RegisterFlowerPairs

/-! The first-code selection is the genuine minimum-priority IPZ
flower. Exact tie-breaking makes replay independent of other
register contents or the enumerated branch mask. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT.RegisterFlower

open FiniteStackTM2.Structured Sparsification Finset

variable {S A : Type} [DecidableEq S] [DecidableEq A]

structure EncodedChosen {m : ℕ} (k : ℕ) (F : ClauseFamily (Fin m)) (threshold : ℕ→ℕ)
    (j p z : ℕ) : Prop where
  pair : (j,p)∈pairList k
  codeBound : z<(clauseBase m)^k
  valid : validCode k F (threshold p) j p z
  priority : ∀ j' p' z', (j',p')∈pairList k → z'<(clauseBase m)^k →
    validCode k F (threshold p') j' p' z' → pairPriority k (j,p)≤pairPriority k (j',p')
  least : ∀ z'<z, ¬validCode k F (threshold p) j p z'

def flowerOfCode {m : ℕ} (k : ℕ) (F : ClauseFamily (Fin m)) (threshold : ℕ→ℕ)
    (j p z : ℕ) (hp : (j,p)∈pairList k) (hv : validCode k F (threshold p) j p z) : Flower F threshold where
  heart := decodeClause m k z
  j := j
  i := p
  heart_nonempty := card_pos.mp (by
    have h := (pairList_mem k j p).mp hp
    rw [hv.1]; omega)
  petal_pos := ((pairList_mem k j p).mp hp).2.1
  size_eq := by
    have h := (pairList_mem k j p).mp hp
    rw [hv.1]; omega
  many := hv.2

theorem flower_code {m k : ℕ} {F : ClauseFamily (Fin m)} {threshold : ℕ→ℕ}
    (hw : ∀ c∈F, c.card≤k) (hpos : ∀ i, 0<threshold i) (w : Flower F threshold) :
    (w.j,w.i)∈pairList k ∧ clauseCode k w.heart<(clauseBase m)^k ∧
      validCode k F (threshold w.i) w.j w.i (clauseCode k w.heart) := by
  obtain ⟨c,hc,hlt⟩ := w.heart_source (hpos _)
  have hh := (card_le_card hlt.le).trans (hw c hc)
  have hcard : 0<w.heart.card := card_pos.mpr w.heart_nonempty
  have hsize := w.size_eq
  obtain ⟨d,hd⟩ := card_pos.mp ((hpos w.i).trans_le w.many)
  have hj : w.j≤k := (mem_filter.mp hd).2.1 ▸ hw d (mem_filter.mp hd).1
  refine ⟨(pairList_mem k _ _).mpr ⟨hj,w.petal_pos,by omega⟩,clauseCode_bound hh,?_⟩
  unfold validCode
  rw [decodeClause_clauseCode hh]
  exact ⟨by omega,w.many⟩

theorem EncodedChosen.isChosen {m k : ℕ} {F : ClauseFamily (Fin m)} {threshold : ℕ→ℕ}
    {j p z : ℕ} (h : EncodedChosen k F threshold j p z)
    (hw : ∀ c∈F, c.card≤k) (hpos : ∀ i, 0<threshold i) :
    (flowerOfCode k F threshold j p z h.pair h.valid).IsChosen := by
  intro w
  obtain ⟨hp,hz,hvalid⟩ := flower_code hw hpos w
  have hpri := h.priority w.j w.i _ hp hz hvalid
  have h1 := (pairList_mem k j p).mp h.pair
  have h2 := (pairList_mem k w.j w.i).mp hp
  exact (candidatePriority_le_iff (X := Fin m) k (j,p,decodeClause m k z) (w.j,w.i,w.heart)
    (by change p≤k; omega) (by change w.i≤k; omega)).mp hpri

theorem EncodedChosen.unique {m k : ℕ} {F : ClauseFamily (Fin m)} {threshold : ℕ→ℕ}
    {j p z j' p' z' : ℕ} (h : EncodedChosen k F threshold j p z)
    (h' : EncodedChosen k F threshold j' p' z') : j=j' ∧ p=p' ∧ z=z' := by
  have hpri := le_antisymm (h.priority _ _ _ h'.pair h'.codeBound h'.valid)
    (h'.priority _ _ _ h.pair h.codeBound h.valid)
  have hp : p≤k := by have := (pairList_mem k j p).mp h.pair; omega
  have hp' : p'≤k := by have := (pairList_mem k j' p').mp h'.pair; omega
  have hle := (candidatePriority_le_iff (X := Fin m) k (j,p,∅) (j',p',∅) hp hp').mp hpri.le
  have hge := (candidatePriority_le_iff (X := Fin m) k (j',p',∅) (j,p,∅) hp' hp).mp hpri.ge
  have hj : j=j' := le_antisymm hle.1 hge.1
  have hpEq : p=p' := le_antisymm (hle.2 hj) (hge.2 hj.symm)
  subst j'; subst p'
  refine ⟨rfl,rfl,le_antisymm ?_ ?_⟩
  · by_contra! hlt
    exact h.least z' hlt h'.valid
  · by_contra! hlt
    exact h'.least z hlt h.valid

theorem PairSelection.chosen {m k : ℕ} {F : ClauseFamily (Fin m)} {threshold : ℕ→ℕ}
    {f j p z : ℕ} (hs : PairSelection k F threshold (pairList k) f j p z)
    (hw : ∀ c∈F, c.card≤k) (hpos : ∀ i, 0<threshold i) :
    (f=0 ∧ ¬Nonempty (Flower F threshold)) ∨ (f=1 ∧ EncodedChosen k F threshold j p z) := by
  rcases hs with ⟨hf,hno⟩|⟨hf,pre,post,he,hprev,hz,hvalid,hmin⟩
  · refine Or.inl ⟨hf,?_⟩
    rintro ⟨w⟩
    obtain ⟨hp,hz,hv⟩ := flower_code hw hpos w
    exact hno _ hp _ hz hv
  · have hp : (j,p)∈pairList k := by rw [he]; exact List.mem_append.mpr (Or.inr List.mem_cons_self)
    refine Or.inr ⟨hf,hp,hz,hvalid,?_,hmin⟩
    intro j' p' z' hp' hz' hv'
    rw [he] at hp'
    rcases List.mem_append.mp hp' with hpre|hpost
    · exact False.elim (hprev _ hpre _ hz' hv')
    · rcases List.mem_cons.mp hpost with heq|hpost
      · rw [heq]
      · have hsorted := pairList_ordered k
        rw [he,List.pairwise_append,List.pairwise_cons] at hsorted
        exact (hsorted.2.1.1 _ hpost).le

theorem exists_encodedChosen {m k : ℕ} (F : ClauseFamily (Fin m)) (threshold : ℕ→ℕ)
    (hw : ∀ c∈F, c.card≤k) (hpos : ∀ i, 0<threshold i)
    (h : Nonempty (Flower F threshold)) : ∃ j p z, EncodedChosen k F threshold j p z := by
  classical
  obtain ⟨a,ha,hchosen⟩ := exists_chosen_candidate F threshold k hw hpos h
  let w := flowerOfCandidate F threshold a (mem_filter.mp ha).2
  obtain ⟨hp,hz,hv⟩ := flower_code hw hpos w
  have hex : ∃ z<(clauseBase m)^k, validCode k F (threshold w.i) w.j w.i z := ⟨_,hz,hv⟩
  let z := Nat.find hex
  have hspec := Nat.find_spec hex
  refine ⟨w.j,w.i,z,hp,hspec.1,hspec.2,?_,?_⟩
  · intro j' p' z' hp' hz' hv'
    let w' := flowerOfCode k F threshold j' p' z' hp' hv'
    have hpri := hchosen w'
    have hp1 := (pairList_mem k w.j w.i).mp hp
    have hp2 := (pairList_mem k j' p').mp hp'
    exact (candidatePriority_le_iff (X := Fin m) k (w.j,w.i,w.heart) (j',p',w'.heart)
      (by change w.i≤k; omega) (by change p'≤k; omega)).mpr hpri
  · intro z' hz' hv'
    exact Nat.find_min hex hz' ⟨hz'.trans hspec.1,hv'⟩

/-- Selection by the actual ordered program is exactly the canonical
minimum-priority, least-code flower selection. -/
theorem find_exec (r : Roles S) (a : A) (k B m : ℕ) (threshold : ℕ→ℕ)
    (F : ClauseFamily (Fin m)) (hw : ∀ c∈F, c.card≤k) (hpos : ∀ i, 0<threshold i)
    (hTB : ∀ i≤k, threshold i≤B) (hkB : k≤B)
    (M : Registers S A) (hF : FamilyBits k F (M.array a)) (hB : (clauseBase m)^k≤B) (hmB : m+2≤B)
    (h : CommonData r M B m k) (hf : M.scalar (r 34)=0) :
    ∃ N t, t≤(pairCost B m k+2)*(pairList k).length+1 ∧
      RegExec (runPairs r a k threshold (pairList k)) M N t ∧ CommonData r N B m k ∧
      FamilyBits k F (N.array a) ∧
      ((N.scalar (r 34)=0 ∧ ¬Nonempty (Flower F threshold)) ∨
      (N.scalar (r 34)=1 ∧ EncodedChosen k F threshold (N.scalar (r 23)) (N.scalar (r 36)) (N.scalar (r 35)))) := by
  have hpairs (a : ℕ×ℕ) (ha : a∈pairList k) : a.1≤B ∧ a.2≤B ∧ threshold a.2≤B := by
    have hh := (pairList_mem k a.1 a.2).mp ha
    exact ⟨hh.1.trans hkB,by omega,hTB _ (by omega)⟩
  obtain ⟨N,t,ht,hN,hD,hFN,hs⟩ := runPairs_exec r a k B m threshold F hw _ hpairs M hF hB hmB h hf
  exact ⟨N,t,ht,hN,hD,hFN,hs.chosen hw hpos⟩

end TruthMines.Core.Complexity.SubexponentialSAT.RegisterFlower
