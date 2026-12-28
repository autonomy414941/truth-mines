module

public import TruthMines.Results.CaccettaHaggkvistGirth.SixStepMaskEncoding
public import TruthMines.Results.CaccettaHaggkvistGirth.SixStepNineFrame
public import TruthMines.Results.CaccettaHaggkvistGirth.SixStepNine
public import TruthMines.Results.CaccettaHaggkvistGirth.SixStepFourteenGraph

/-!
# From actual row overlaps to the six exceptional masks

A nine-bit integer is constructed from the marked starts of the actual graph.
Its cyclic shifts are interpreted on relabeled frames. In the nonexceptional
alternative, six whole disjoint rows omit an anchor of positive mass.
-/

@[expose] public section

namespace TruthMines.Results.CaccettaHaggkvistGirth.Digraph.SixStep.Nine

variable {V : Type*} {D : Digraph V}

open BinaryMask

set_option maxRecDepth 7000 in
set_option maxHeartbeats 6000000 in
private theorem consistent_read : ∀ h : Fin 512,
    (∀ i : Index, ¬ (bit h.val i.val=true ∧ bit h.val (i+3).val=true ∧ bit h.val (i+6).val=true)) →
    consistent h.val=true := by decide

theorem rotation_read (h : Fin 512) (k : Index) : rotate9 h.val k.val<512 ∧
    ∀ i : Index, bit (rotate9 h.val k.val) i.val = bit h.val (i-k).val := by
  constructor
  · exact Nat.and_lt_two_pow (n:=9) _ (by decide)
  · intro i
    have kval : k.val%9=k.val := Nat.mod_eq_of_lt (ZMod.val_lt k)
    have ones : (511:ℕ).testBit i.val=true := by
      exact (show ∀ i : Index, (511:ℕ).testBit i.val=true by decide) i
    have sub : ∀ i k : Index, k.val ≤ i.val → (i-k).val=i.val-k.val := by decide
    have wrap : ∀ i k : Index, i.val<k.val → (i-k).val=9-k.val+i.val := by decide
    simp only [bit,rotate9,kval,Nat.testBit_and,Nat.testBit_or,Nat.testBit_shiftLeft,Nat.testBit_shiftRight,ones,Bool.and_true]
    by_cases le : k.val ≤ i.val
    · have ix : 9≤9-k.val+i.val := by have := ZMod.val_lt k; omega
      have hi : h.val<2^(9-k.val+i.val) := h.isLt.trans_le (Nat.pow_le_pow_right (by decide : 0<2) ix)
      simp [le,sub i k le,Nat.testBit_lt_two_pow hi]
    · simp [le,wrap i k (Nat.lt_of_not_ge le)]

def selected (s : ℕ) : Finset Index := Finset.univ.filter fun i => bit s i.val=true

def SafeRead (h s : ℕ) : Prop := (selected s).card=6 ∧
  ∀ i : Index, i∈selected s → i+1∈selected s → bit h i.val=false

private theorem safe_read {h s : ℕ} (card : (selected s).card=6)
    (check : safeSix h s=true) : SafeRead h s := by
  have parts : (s<512 ∧ weight9 s=6) ∧ (s &&& rotate9 s 8 &&& h)=0 := by
    simpa only [safeSix,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] using check
  refine ⟨card,?_⟩
  intro i hi hj
  have av : s.testBit i.val=true := (Finset.mem_filter.mp hi).2
  have bv : bit s (i+1).val=true := (Finset.mem_filter.mp hj).2
  have rr := (rotation_read ⟨s,parts.1.1⟩ (8:Index)).2 i
  have eq : ∀ i : Index, i-8=i+1 := by decide
  have eight : (8:Index).val=8 := by decide
  rw [eight,eq i] at rr
  have hv : (rotate9 s 8).testBit i.val=true := rr.trans bv
  have z := congrArg (fun n : ℕ => n.testBit i.val) parts.2
  simpa only [Nat.testBit_and,av,hv,Bool.true_and,Nat.zero_testBit,bit] using z

namespace Frame

variable (F : Frame D)

def shift (k : Index) : Frame D where
  f i := F.f (i-k)
  inj := fun _ _ eq => by simpa using F.inj eq
  arcs i j := by
    rw [F.arcs]
    constructor
    · intro h; calc j=(j-k)+k := by ring
                    _ = i+1 := by rw [h]; ring
    · rintro rfl; ring
  force i y h := by
    have eq : (i+2)-k=(i-k)+2 := by ring
    simpa [eq] using F.force (i-k) y h
  near i j y hi hj := by
    rcases F.near (i-k) (j-k) y hi hj with e|e|e
    · exact Or.inl (by simpa using e)
    · exact Or.inr (Or.inl (by calc j=(j-k)+k := by ring
                                     _ = i+1 := by rw [e]; ring))
    · exact Or.inr (Or.inr (by calc j=(j-k)+k := by ring
                                     _ = i-1 := by rw [e]; ring))

theorem shifted_mark (k i : Index) : (F.shift k).marked i ↔ F.marked (i-k) := by
  have eq : (i+1)-k=(i-k)+1 := by ring
  simp only [marked,double,shift,eq]

/-- A safe set of six actual anchor rows violates the total mass bound. -/
theorem excludes_safe [Fintype V] [DecidableEq V] [DecidableRel D.Adj]
    (T : Finset Index) (num : T.card=6) (safe : ∀ i∈T,i+1∈T → ¬ F.marked i)
    (w : V → ℕ) (pos : ∀ y,0<w y) {d : ℕ}
    (row : ∀ v,d≤∑ a∈D.outNeighbors v,w a) (total : ∑ y,w y≤6*d) : False := by
  classical
  have ne : T≠Finset.univ := by intro eq; simp [eq,ZMod.card] at num
  have omitted : ∃ k,k∉T := by by_contra! all; exact ne (Finset.eq_univ_of_forall all)
  obtain ⟨k,hk⟩ := omitted
  let source := fun i : T => D.outNeighbors (F.f i.val)
  have dis (a b : T) (y : V) (ha : y∈source a) (hb : y∈source b) : a=b := by
    have ay := mem_outNeighbors.mp ha
    have by' := mem_outNeighbors.mp hb
    rcases F.near a b y ay by' with eq|eq|eq
    · exact Subtype.ext eq.symm
    · exact (safe a a.property (eq ▸ b.property) ⟨y,ay,eq ▸ by'⟩).elim
    · have eq' : (a : Index)=(b : Index)+1 := by rw [eq]; ring
      exact (safe b b.property (eq' ▸ a.property) ⟨y,by',eq' ▸ ay⟩).elim
  have miss (i : T) : F.f (k+1)∉source i := by
    intro h
    have eq := (F.arcs _ _).1 (mem_outNeighbors.mp h)
    exact hk ((show k=(i : Index) by simpa using eq).symm ▸ i.property)
  have count := strict_mass_of_disjoint_rows source w (fun i => row (F.f i.val)) dis
    (F.f (k+1)) miss (pos _)
  simpa [Fintype.card_coe,num,not_lt_of_ge total] using count

/-- Under the actual weighted graph assumptions a cyclic relabeling of the
anchor frame has exactly one of the six previously certified hard overlap masks. -/
theorem exceptional_mask [Fintype V] [DecidableEq V] [DecidableRel D.Adj]
    (free : ¬ D.HasCycleAtMost 6) (w : V → ℕ) (pos : ∀ y,0<w y) {d : ℕ}
    (row : ∀ v,d≤∑ a∈D.outNeighbors v,w a) (total : ∑ y,w y≤6*d) :
    ∃ (k : Index) (h : ℕ), h∈hardMasks ∧
      ∀ i : Index, (F.shift k).marked i ↔ bit h i.val=true := by
  classical
  let P := fun n : ℕ => decide (F.marked (n : Index))
  let h : Fin 512 := ⟨encode 9 P,encode_small 9 P⟩
  have bits (i : Index) : bit h.val i.val=true ↔ F.marked i := by
    have e := bit_encode 9 P i.val (ZMod.val_lt i)
    change (encode 9 P).testBit i.val=true ↔ F.marked i
    rw [e]; simp [P]
  have con := consistent_read h (by
    intro i hi
    exact F.no_three_marks free i ((bits i).1 hi.1) ((bits (i+3)).1 hi.2.1) ((bits (i+6)).1 hi.2.2))
  obtain ⟨n,hn,alt⟩ := mask_dichotomy h.isLt con
  let k : Index := n
  have kval : k.val=n := ZMod.val_natCast_of_lt hn
  have rr := rotation_read h k
  rw [kval] at rr
  let H : Fin 512 := ⟨rotate9 h.val n,rr.1⟩
  have align (i : Index) : (F.shift k).marked i ↔ bit H.val i.val=true := by
    rw [F.shifted_mark]
    exact (bits (i-k)).symm.trans (by rw [rr.2 i])
  rcases alt with hard|⟨s,hs,ss⟩
  · exact ⟨k,H,hard,align⟩
  · have ok : SafeRead H.val s := by
      simp only [sixCandidates,List.mem_cons,List.not_mem_nil,or_false] at hs
      rcases hs with rfl|rfl|rfl
      · exact safe_read (by decide) ss
      · exact safe_read (by decide) ss
      · exact safe_read (by decide) ss
    exact ((F.shift k).excludes_safe (selected s) ok.1 (by
      intro i hi hj mark
      have no := ok.2 i hi hj
      have yes := (align i).1 mark
      simp [no] at yes) w pos row total).elim

end Frame
end TruthMines.Results.CaccettaHaggkvistGirth.Digraph.SixStep.Nine
