module

public import TruthMines.Core.Complexity.SubexponentialSAT.RegisterFlowerPair

/-! Finite priority ordering of every eligible size pair, and the
actual first successful pair search. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT.RegisterFlower

open FiniteStackTM2.Structured Sparsification Finset

variable {S A : Type} [DecidableEq S] [DecidableEq A]

def pairPriority (k : ℕ) (a : ℕ×ℕ) : ℕ := a.1*(k+1)+a.2
def decodePair (k t : ℕ) : ℕ×ℕ := (t/(k+1),t%(k+1))

def pairList (k : ℕ) : List (ℕ×ℕ) :=
  (((List.range ((k+1)*(k+1))).filter
    (fun t => decide (0<(decodePair k t).2 ∧ (decodePair k t).2<(decodePair k t).1)))).map (decodePair k)

@[simp] theorem decodePair_priority (k t : ℕ) : pairPriority k (decodePair k t)=t := by
  unfold pairPriority decodePair
  simpa [Nat.mul_comm,Nat.add_comm] using Nat.mod_add_div t (k+1)

theorem pairList_mem (k j p : ℕ) :
    (j,p)∈pairList k ↔ j≤k ∧ 0<p ∧ p<j := by
  unfold pairList
  simp only [List.mem_map,List.mem_filter,List.mem_range,decide_eq_true_eq]
  constructor
  · rintro ⟨t,⟨ht,hp,hl⟩,he⟩
    have hdiv : t/(k+1)<k+1 := (Nat.div_lt_iff_lt_mul (by omega)).mpr ht
    have h1 : t/(k+1)=j := congrArg Prod.fst he
    have h2 : t%(k+1)=p := congrArg Prod.snd he
    dsimp [decodePair] at hp hl
    omega
  · rintro ⟨hj,hp,hpj⟩
    let t := j*(k+1)+p
    have hmod : t%(k+1)=p := by
      dsimp [t]
      rw [show j*(k+1)+p=p+(k+1)*j by ring,Nat.add_mul_mod_self_left]
      exact Nat.mod_eq_of_lt (by omega)
    have hdiv : t/(k+1)=j := by
      dsimp [t]
      rw [show j*(k+1)+p=p+(k+1)*j by ring,Nat.add_mul_div_left _ _ (by omega),Nat.div_eq_of_lt (by omega : p<k+1),zero_add]
    have ht : t < (k+1)*(k+1) := by
      have hmul := Nat.mul_le_mul_right (k+1) hj
      rw [show (k+1)*(k+1)=k*(k+1)+(k+1) by ring]
      dsimp [t]; omega
    exact ⟨t,⟨ht,by simp [decodePair,hdiv,hmod,hp,hpj]⟩,by simp [decodePair,hdiv,hmod]⟩

theorem pairList_ordered (k : ℕ) : (pairList k).Pairwise (fun a b => pairPriority k a<pairPriority k b) := by
  unfold pairList
  rw [List.pairwise_map]
  exact (List.pairwise_lt_range.sublist List.filter_sublist).imp (fun h => by simpa using h)

/-- If no pair succeeds, every possible code was checked. Otherwise
a first pair and its first successful code are certified. -/
def PairSelection {m : ℕ} (k : ℕ) (F : ClauseFamily (Fin m)) (threshold : ℕ→ℕ)
    (pairs : List (ℕ×ℕ)) (f j p z : ℕ) : Prop :=
  (f=0 ∧ ∀ a∈pairs, ∀ c<(clauseBase m)^k, ¬validCode k F (threshold a.2) a.1 a.2 c) ∨
  (f=1 ∧ ∃ pre post, pairs=pre++(j,p)::post ∧
    (∀ a∈pre, ∀ c<(clauseBase m)^k, ¬validCode k F (threshold a.2) a.1 a.2 c) ∧
    z<(clauseBase m)^k ∧ validCode k F (threshold p) j p z ∧
    ∀ c<z, ¬validCode k F (threshold p) j p c)

def runPairs (r : Roles S) (a : A) (k : ℕ) (threshold : ℕ→ℕ) : List (ℕ×ℕ) → RegCmd S A
  | [] => .skip
  | (j,p)::ps => .seq (scanPair r a k (threshold p) j p)
      (.ifNonzero (r 34) .skip (runPairs r a k threshold ps))

/-- Actual complete first-pair selection. The finite list of size
pairs depends only on the fixed width, not on the input. -/
theorem runPairs_exec (r : Roles S) (a : A) (k B m : ℕ) (threshold : ℕ→ℕ)
    (F : ClauseFamily (Fin m)) (hw : ∀ D∈F, D.card≤k) (pairs : List (ℕ×ℕ))
    (hpairs : ∀ a∈pairs, a.1≤B ∧ a.2≤B ∧ threshold a.2≤B)
    (M : Registers S A) (hF : FamilyBits k F (M.array a)) (hB : (clauseBase m)^k≤B) (hmB : m+2≤B)
    (h : CommonData r M B m k) (hf : M.scalar (r 34)=0) :
    ∃ N t, t≤(pairCost B m k+2)*pairs.length+1 ∧ RegExec (runPairs r a k threshold pairs) M N t ∧
      CommonData r N B m k ∧ FamilyBits k F (N.array a) ∧
      PairSelection k F threshold pairs (N.scalar (r 34)) (N.scalar (r 23)) (N.scalar (r 36)) (N.scalar (r 35)) := by
  induction pairs generalizing M with
  | nil =>
    exact ⟨M,1,by simp,RegExec.skip M,h,hF,Or.inl ⟨hf,by simp⟩⟩
  | cons a' pairs ih =>
    rcases a' with ⟨j,p⟩
    have hpair := hpairs (j,p) List.mem_cons_self
    obtain ⟨P,t,ht,h₁,hP,hFP,hPj,hPp,hsel⟩ := scanPair_exec r a k B m (threshold p) j p F hw M hF hB hmB h
      hpair.1 hpair.2.1 hpair.2.2 hf
    rcases hsel with ⟨hzero,hno⟩|⟨hone,hz,hvalid,hmin⟩
    · obtain ⟨N,u,hu,h₂,hN,hFN,hpair⟩ := ih (fun z hz => hpairs z (List.mem_cons_of_mem _ hz)) P hFP hP hzero
      refine ⟨N,t+(1+u),?_,RegExec.seq h₁ (RegExec.ifFalse hzero h₂),hN,hFN,?_⟩
      · simp only [List.length_cons,Nat.mul_succ]; omega
      rcases hpair with ⟨hf,hno'⟩|⟨hf,pre,post,he,hprev,hz,hvalid,hmin⟩
      · exact Or.inl ⟨hf,fun x hx => by
          rcases List.mem_cons.mp hx with rfl|hx
          · exact hno
          · exact hno' x hx⟩
      · refine Or.inr ⟨hf,(j,p)::pre,post,by rw [he]; rfl,?_,hz,hvalid,hmin⟩
        intro x hx
        rcases List.mem_cons.mp hx with rfl|hx
        · exact hno
        · exact hprev x hx
    · refine ⟨P,t+2,?_,RegExec.seq h₁ (RegExec.ifTrue (by omega) (RegExec.skip P)),hP,hFP,?_⟩
      · simp only [List.length_cons,Nat.mul_succ]; omega
      rw [hPj,hPp]
      exact Or.inr ⟨hone,[],pairs,rfl,by simp,hz,hvalid,hmin⟩

end TruthMines.Core.Complexity.SubexponentialSAT.RegisterFlower
