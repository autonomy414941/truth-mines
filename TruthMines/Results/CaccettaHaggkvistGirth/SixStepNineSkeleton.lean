module

public import TruthMines.Results.CaccettaHaggkvistGirth.SixStepNineMasks

/-!
# Soundness of nine-orbit terminal skeletons in an ambient digraph

The certificate's integer labels are mapped to actual vertices. Every set
bit in a computed predecessor ball then has an actual short directed walk
as witness. The skeleton positions need not be exhaustive in the graph.
-/

@[expose] public section

namespace TruthMines.Results.CaccettaHaggkvistGirth.Digraph.SixStep.Nine

variable {V : Type*} {D : Digraph V}

theorem bit_one (i j : ℕ) : bit (1 <<< i) j=true ↔ i=j := by
  simp [bit,Nat.shiftLeft_eq,Nat.testBit_two_pow]

theorem bit_mask (xs : List ℕ) (i : ℕ) : bit (mask xs) i=true ↔ i∈xs := by
  have fold (s : List ℕ) (acc : ℕ) :
      bit (s.foldl (fun a k => a ||| (1 <<< k)) acc) i=true ↔ bit acc i=true ∨ i∈s := by
    induction s generalizing acc with
    | nil => simp
    | cons h t ih =>
      rw [List.foldl_cons,ih]
      change ((acc ||| (1 <<< h)).testBit i=true ∨ i∈t) ↔ acc.testBit i=true ∨ i∈h::t
      rw [Nat.testBit_or,Bool.or_eq_true,List.mem_cons]
      have one : (1 <<< h : ℕ).testBit i=true ↔ h=i := bit_one h i
      rw [one]
      tauto
  simpa [mask,bit] using fold xs 0

theorem submask_bits (s t : ℕ) : submask s t=true ↔ ∀ i,bit s i=true → bit t i=true := by
  simp only [submask,beq_iff_eq]
  constructor
  · intro eq i hi
    have h := congrArg (fun z : ℕ => z.testBit i) eq
    change s.testBit i=true at hi
    simpa [bit,Nat.testBit_and,hi] using h
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hs : bit s i=true
    · have ht := h i hs
      simp [bit] at hs ht
      simp [Nat.testBit_and,hs,ht]
    · have no : s.testBit i=false := Bool.eq_false_iff.mpr hs
      simp [Nat.testBit_and,no]

theorem terminal_label (h : ℕ) {k i : ℕ} (mem : (k,i)∈terminals h) :
    9≤k ∧ i<9 ∧ bit h i=true ∧ (starts h)[k-9]?=some i := by
  obtain ⟨⟨a,n⟩,ha,eq⟩ := List.mem_map.mp mem
  change (n+9,a)=(k,i) at eq
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
  have idx := List.mk_mem_zipIdx_iff_getElem?.mp ha
  have hm := List.mem_filter.mp (List.mem_of_getElem? idx)
  exact ⟨by omega,List.mem_range.mp hm.1,hm.2,by simpa using idx⟩

/-- The complete geometry relevant to each real terminal is retained along
with its numerical label. -/
structure Realization (F : Frame D) (h : ℕ) where
  node : ℕ → V
  anchor : ∀ i, i<9 → node i=F.f (i:Index)
  term : ∀ k i, (k,i)∈terminals h → F.double i (node k) ∧
    D.Adj (node k) (F.f ((i:Index)+2)) ∧ D.Adj (node k) (F.f ((i:Index)+3)) ∧
    ∀ y,F.double i y → ¬ D.Adj (node k) y

theorem realized [Fintype V] (F : Frame D) (free : ¬ D.HasCycleAtMost 6)
    (ind : D.independenceAtMostFour) {h : ℕ} (aligned : ∀ i : Index,F.marked i ↔ bit h i.val=true) :
    Nonempty (Realization F h) := by
  classical
  let t := fun i : Index => if hm : F.marked i then
      Classical.choose (F.terminal_of_mark free ind i hm) else F.f 0
  let node := fun n : ℕ => if n<9 then F.f n else t ((starts h)[n-9]?.getD 0)
  refine ⟨⟨node,fun i hi => by simp [node,hi],?_⟩⟩
  intro k i mem
  obtain ⟨k9,i9,hi,lookup⟩ := terminal_label h mem
  have mark := (aligned (i:Index)).2 (by simpa [ZMod.val_natCast_of_lt i9] using hi)
  have which : node k = Classical.choose (F.terminal_of_mark free ind (i:Index) mark) := by
    simp [node,Nat.not_lt.mpr k9,lookup,t,mark]
  rw [which]
  exact Classical.choose_spec (F.terminal_of_mark free ind (i:Index) mark)

namespace Realization

variable {F : Frame D} {h : ℕ} (A : Realization F h)

/-- Every mandatory edge of the computed skeleton is an edge between the
corresponding actual vertices. -/
theorem skeleton_sound (v y : ℕ) (edge : bit (skeleton h v) y=true) : D.Adj (A.node v) (A.node y) := by
  have modadd (i n : ℕ) : (((i+n)%9 : ℕ):Index)=(i:Index)+(n:Index) := by
    rw [ZMod.natCast_mod,Nat.cast_add]
  unfold skeleton bit at edge
  rw [Nat.testBit_or,Bool.or_eq_true] at edge
  rcases edge with base|extra
  · by_cases hv : v<9
    · simp only [if_pos hv] at base
      have eq := (bit_one ((v+1)%9) y).1 base
      subst y
      rw [A.anchor v hv,A.anchor _ (Nat.mod_lt _ (by decide))]
      exact (F.arcs _ _).2 (by simpa using modadd v 1)
    · simp [hv] at base
  · obtain ⟨⟨k,i⟩,mem,hit⟩ := List.mem_flatMap.mp ((bit_mask _ _).1 extra)
    obtain ⟨_,hi,_,_⟩ := terminal_label h mem
    obtain ⟨bi,out2,out3,_⟩ := A.term k i mem
    rcases List.mem_append.mp hit with hit|hit
    · by_cases hv : v=i ∨ v=(i+1)%9
      · have eq : y=k := by simpa [hv] using hit
        subst y
        rcases hv with rfl|rfl
        · rw [A.anchor _ hi]; exact bi.1
        · rw [A.anchor _ (Nat.mod_lt _ (by decide)),modadd]; exact bi.2
      · simp [hv] at hit
    · by_cases hv : v=k
      · have eq : y=(i+2)%9 ∨ y=(i+3)%9 := by simpa [hv] using hit
        subst v
        rcases eq with rfl|rfl
        · rw [A.anchor _ (Nat.mod_lt _ (by decide)),modadd]; exact out2
        · rw [A.anchor _ (Nat.mod_lt _ (by decide)),modadd]; exact out3
      · simp [hv] at hit

private theorem spread {r y : ℕ} (xs : List (ℕ × ℕ)) (acc : ℕ) :
    bit (xs.foldl (fun a (z,k) => if bit r k then a ||| z else a) acc) y=true →
    bit acc y=true ∨ ∃ z k,(z,k)∈xs ∧ bit r k=true ∧ bit z y=true := by
  induction xs generalizing acc with
  | nil => exact fun h => Or.inl h
  | cons v xs ih =>
    obtain ⟨z,k⟩ := v
    intro hit
    obtain old|⟨w,i,mem,hi,hw⟩ := ih _ hit
    · change (if bit r k=true then acc ||| z else acc).testBit y=true at old
      by_cases yes : bit r k=true
      · rw [if_pos yes,Nat.testBit_or,Bool.or_eq_true] at old
        exact old.elim Or.inl (fun hz => Or.inr ⟨z,k,by simp,yes,hz⟩)
      · rw [if_neg yes] at old
        exact Or.inl old
    · exact Or.inr ⟨w,i,List.mem_cons_of_mem _ mem,hi,hw⟩

/-- Every bit in every iterated reach ball gives an ambient walk; the
predecessor computation uses only the mandatory edges, never all graph arcs. -/
theorem ball_sound (start n y : ℕ)
    (hit : bit (ball ((List.range (ambientSize h)).map (skeleton h)) start n) y=true) :
    ∃ l, l.length≤n ∧ D.IsWalk (A.node start) (A.node y) l := by
  let rows := (List.range (ambientSize h)).map (skeleton h)
  induction n generalizing y with
  | zero =>
    have eq := (bit_one start y).1 hit
    subst y
    exact ⟨[],by simp,rfl⟩
  | succ n ih =>
    obtain old|⟨z,k,mem,hk,hky⟩ := spread rows.zipIdx (ball rows start n) hit
    · obtain ⟨l,hl,hw⟩ := ih _ old
      exact ⟨l,by omega,hw⟩
    · have label := List.mk_mem_zipIdx_iff_getElem?.mp mem
      have eq : z=skeleton h k := by
        change ((List.range (ambientSize h)).map (skeleton h))[k]?=some z at label
        obtain ⟨kl,eq⟩ := List.getElem?_eq_some_iff.mp label
        simpa using eq.symm
      obtain ⟨l,hl,hw⟩ := ih k hk
      have e := A.skeleton_sound k y (eq ▸ hky)
      exact ⟨l++[A.node y],by simp; omega,hw.append (show D.IsWalk _ _ [A.node y] from ⟨e,rfl⟩)⟩

/-- The four-step predecessor bits printed in a successful certificate are
sound in an arbitrary realizing graph. -/
theorem ball4_sound {c : TerminalData} (hc : c.h=h) (checked : ballsOK c=true)
    (q : Index) {y : ℕ} (hit : bit (c.ball4[q.val]?.getD 0) y=true) :
    ∃ l, l.length≤4 ∧ D.IsWalk (F.f q) (A.node y) l := by
  have both := List.all_eq_true.mp checked q.val (List.mem_range.mpr (ZMod.val_lt q))
  have bounds : c.ball4[q.val]?=some (ball ((List.range (ambientSize c.h)).map (skeleton c.h)) q.val 4) ∧
      c.ball5[q.val]?=some (ball ((List.range (ambientSize c.h)).map (skeleton c.h)) q.val 5) := by
    simpa only [Bool.and_eq_true,beq_iff_eq] using both
  have beq := bounds.1
  rw [beq] at hit
  simp only [Option.getD_some,hc] at hit
  have path := A.ball_sound q.val 4 y hit
  rw [A.anchor _ (ZMod.val_lt q),ZMod.natCast_zmod_val] at path
  exact path

/-- The analogous five-step bound for a target that is itself an anchor. -/
theorem ball5_sound {c : TerminalData} (hc : c.h=h) (checked : ballsOK c=true)
    (q : Index) {y : ℕ} (hit : bit (c.ball5[q.val]?.getD 0) y=true) :
    ∃ l, l.length≤5 ∧ D.IsWalk (F.f q) (A.node y) l := by
  have both := List.all_eq_true.mp checked q.val (List.mem_range.mpr (ZMod.val_lt q))
  have bounds : c.ball4[q.val]?=some (ball ((List.range (ambientSize c.h)).map (skeleton c.h)) q.val 4) ∧
      c.ball5[q.val]?=some (ball ((List.range (ambientSize c.h)).map (skeleton c.h)) q.val 5) := by
    simpa only [Bool.and_eq_true,beq_iff_eq] using both
  have beq := bounds.2
  rw [beq] at hit
  simp only [Option.getD_some,hc] at hit
  have path := A.ball_sound q.val 5 y hit
  rw [A.anchor _ (ZMod.val_lt q),ZMod.natCast_zmod_val] at path
  exact path

end Realization
end TruthMines.Results.CaccettaHaggkvistGirth.Digraph.SixStep.Nine
