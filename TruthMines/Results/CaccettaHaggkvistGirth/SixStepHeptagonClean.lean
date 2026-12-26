module

public import TruthMines.Results.CaccettaHaggkvistGirth.SixStepHeptagonTargets
public import TruthMines.Results.CaccettaHaggkvistGirth.SixStepHeptagon
public import TruthMines.Results.CaccettaHaggkvistGirth.SixStepMaskEncoding

/-!
# The heptagon's graph-derived codes and three clean rows
-/

@[expose] public section

namespace TruthMines.Results.CaccettaHaggkvistGirth.Digraph.SixStep.Heptagon

variable {V : Type*} [Fintype V] {D : Digraph V} {v : V}

def atPos (b : Index) (n : ℕ) : Index := b+n

private theorem at_add (b : Index) (n k : ℕ) : atPos b (n+k)=atPos b n+(k:Index) := by
  simp [atPos,add_assoc]

private theorem at_six (b : Index) (n : ℕ) : atPos b (n+6)=atPos b n-1 := by
  rw [at_add]
  have six : (6:Index)= -1 := by decide
  change atPos b n+6=_
  rw [six]; ring

private theorem notbit (x : Bool) : (!x)=true ↔ ¬ x=true := by cases x <;> decide

namespace LayerFrame

variable (G : LayerFrame D v)

/-- A chosen marked origin becomes zero, so its predecessor and itself are not
targets. All other membership bits are read from the actual graph. -/
private theorem codes (free : ¬ D.HasCycleAtMost 6) (b : Index) (marked : G.origin b) :
    ∃ t<32, ∃ j<64, (∀ n,bit (2*t) n=true ↔ G.target (atPos b n)) ∧
      ∀ n,bit (2*j+1) n=true ↔ G.origin (atPos b n) := by
  classical
  let P := fun n : ℕ => decide (G.target (atPos b (n+1)))
  let Q := fun n : ℕ => decide (G.origin (atPos b (n+1)))
  let t := BinaryMask.encode 5 P
  let j := BinaryMask.encode 6 Q
  have ts : t<32 := BinaryMask.encode_small 5 P
  have js : j<64 := BinaryMask.encode_small 6 Q
  have zero : ¬ G.target b := fun hit => (G.target_range free marked hit).1 rfl
  have last : ¬ G.target (atPos b 6) := by
    intro hit
    exact (G.target_range free marked hit).2 (by have eq := at_six b 0; simpa [atPos] using eq)
  have even : Nat.bit false t=2*t := congrFun Nat.bit_false t
  have odd : Nat.bit true j=2*j+1 := congrFun Nat.bit_true j
  have readT (k : ℕ) (hk : k<7) : (2*t).testBit k=true ↔ G.target (atPos b k) := by
    cases k with
    | zero => rw [← even,Nat.testBit_bit_zero]; simp [atPos,zero]
    | succ k =>
      rw [← even,Nat.testBit_bit_succ]
      by_cases mid : k<5
      · rw [show t.testBit k=P k from BinaryMask.bit_encode 5 P k mid]
        simp [P]
      · have eq : k=5 := by omega
        subst k
        rw [Nat.testBit_lt_two_pow ts]
        simp [last]
  have readJ (k : ℕ) (hk : k<7) : (2*j+1).testBit k=true ↔ G.origin (atPos b k) := by
    cases k with
    | zero => rw [← odd,Nat.testBit_bit_zero]; simp [atPos,marked]
    | succ k =>
      rw [← odd,Nat.testBit_bit_succ,show j.testBit k=Q k from BinaryMask.bit_encode 6 Q k (by omega)]
      simp [Q]
  have periodic (n : ℕ) : atPos b (n%7)=atPos b n := by simp [atPos,ZMod.natCast_mod]
  exact ⟨t,ts,j,js,fun n => (readT (n%7) (Nat.mod_lt _ (by decide))).trans (by rw [periodic]),
    fun n => (readJ (n%7) (Nat.mod_lt _ (by decide))).trans (by rw [periodic])⟩

/-- The table's quantifiers and the rotation are interpreted on the actual graph. -/
theorem clean_three [DecidableEq V] [DecidableRel D.Adj] (free : ¬ D.HasCycleAtMost 6)
    (anti : RowAntichain D) (w : V → ℕ) (pos : ∀ x,0<w x) {d : ℕ}
    (row : ∀ x,∑ y∈D.outNeighbors x,w y=d) (total : ∑ x,w x≤6*d) (child : ∃ s,D.Adj v s) :
    ∃ i : Index, (¬ G.origin i ∧ ¬ G.admissibleOrigin i) ∧
      (¬ G.origin (i+1) ∧ ¬ G.admissibleOrigin (i+1)) ∧ (¬ G.origin (i+2) ∧ ¬ G.admissibleOrigin (i+2)) := by
  classical
  obtain ⟨b,b',jb,jb',diff⟩ := G.two_origins free anti w pos row total
  obtain ⟨t,ht,j,hj,bt,bj⟩ := G.codes free b jb
  have aligned (q : Index) : atPos b (q-b).val=q := by simp [atPos]
  have nt : t≠0 := by
    obtain ⟨q,hq⟩ := G.target_nonempty free anti child
    have hit := (bt (q-b).val).2 (by simpa only [aligned] using hq)
    rintro rfl
    simp [bit] at hit
  have nj : j≠0 := by
    let n := (b'-b).val
    have hit := (bj n).2 (by simpa only [n,aligned] using jb')
    rintro rfl
    have n7 : n%7=n := Nat.mod_eq_of_lt (ZMod.val_lt (b'-b))
    have one : (1:ℕ).testBit n=true := by simpa only [bit,n7,Nat.mul_zero,Nat.zero_add] using hit
    have n0 : 0=n := (Nine.bit_one 0 n).1 one
    have eq := aligned b'
    change atPos b n=b' at eq
    rw [← n0] at eq
    exact diff (by simpa [atPos] using eq)
  have triangles (all : G.hitsTriples) : hitsStable (2*t)=true := by
    simp only [hitsStable,List.all_eq_true,Bool.or_eq_true,bt,at_add,Nat.cast_ofNat]
    intro n _
    obtain ⟨a,h⟩ := all (atPos b n)
    fin_cases a
    · exact Or.inl (Or.inl (by simpa using h))
    · exact Or.inl (Or.inr (by simpa using h))
    · exact Or.inr (by simpa [show (2:Index)*2=4 by decide] using h)
  have good : admissible (2*t) (2*j+1)=true := by
    simp only [admissible,Bool.and_eq_true,List.all_eq_true,Bool.or_eq_true,notbit,bt,bj,
      at_six,at_add,Nat.cast_one,or_assoc]
    constructor
    · intro n _
      by_cases origin : G.origin (atPos b n)
      · right
        exact ⟨fun e => (G.target_range free origin e).1 rfl,fun e => (G.target_range free origin e).2 rfl⟩
      · exact Or.inl origin
    · intro n _
      by_cases yes : G.target (atPos b n)
      · right
        exact (G.target_reason free yes).imp_right (fun h => h.imp_right (fun hh => hh.imp_right triangles))
      · exact Or.inl yes
  have realOrigin (n : ℕ) : outOrigin (2*t) (2*j+1) n=true ↔ G.admissibleOrigin (atPos b n) := by
    simp only [outOrigin,admissibleOrigin,Bool.or_eq_true,Bool.and_eq_true,notbit,bt,bj,at_add,Nat.cast_one,Nat.cast_ofNat,or_assoc]
  have readClean (n : ℕ) (cleaned : clean (2*t) (2*j+1) n=true) :
      ¬ G.origin (atPos b n) ∧ ¬ G.admissibleOrigin (atPos b n) := by
    simpa only [clean,Bool.and_eq_true,notbit,bj,realOrigin] using cleaned
  obtain ⟨n,_,a,c,e⟩ := exists_three_clean ht hj nt nj good
  exact ⟨atPos b n,readClean n a,by simpa only [at_add,Nat.cast_one] using readClean (n+1) c,
    by simpa only [at_add,Nat.cast_ofNat] using readClean (n+2) e⟩

end LayerFrame
end TruthMines.Results.CaccettaHaggkvistGirth.Digraph.SixStep.Heptagon
