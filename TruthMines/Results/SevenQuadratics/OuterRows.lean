module

public import TruthMines.Results.SevenQuadratics.Lift
public import TruthMines.Results.SevenQuadratics.Bins

/-! Integer linear forms, the pivot identity, and propagation of bin errors. -/

@[expose] public section

open Finset
open scoped Classical
noncomputable section

namespace TruthMines.Results.SevenQuadratics

def spanBox (X : ℕ) := Icc (-(X:ℤ)) X

lemma mem_span {X : ℕ} {u : ℤ} : u ∈ spanBox X ↔ |u| ≤ X :=
  mem_Icc.trans abs_le.symm

def rowSize (l : V ℤ) := ∑ i, (l i).natAbs

lemma row_size {X : ℕ} {d : V ℤ} (hd : d ∈ cube (spanBox X)) (l : V ℤ) :
    |row l d| ≤ rowSize l * (X:ℤ) := by
  rw [row,rowSize,Nat.cast_sum,sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro i _
  rw [abs_mul,Int.cast_id,Int.natCast_natAbs]
  exact mul_le_mul_of_nonneg_left (mem_span.mp (mem_cube.mp hd i)) (abs_nonneg _)

variable {M X A B : ℕ} {k : Sample M X} {v w c b : ℤ}

lemma Near.sub (hv : Near k v c A) (hw : Near k w b B) :
    Near k (v-w) (c-b) (A+B) := by
  obtain ⟨e,he,hv⟩ := hv
  obtain ⟨f,hf,hw⟩ := hw
  refine ⟨e-f,?_,?_⟩
  · rw [Nat.cast_add,add_mul,add_mul]
    exact (abs_sub _ _).trans (add_le_add he hf)
  · rw [Int.cast_sub,mul_sub,hv,hw,← Int.cast_sub]
    congr 1
    ring

lemma Near.scale (hv : Near k v c 1) (a : ℤ) :
    Near k (a*v) (a*c) a.natAbs := by
  obtain ⟨e,he,hv⟩ := hv
  refine ⟨a*e,?_,?_⟩
  · rw [abs_mul,Int.natCast_natAbs,mul_assoc]
    simpa only [Nat.cast_one,one_mul] using mul_le_mul_of_nonneg_left he (abs_nonneg a)
  · rw [Int.cast_mul,mul_left_comm k,hv,← Int.cast_mul,mul_add]

variable (Q : Form) (i j : I)

def Form.pivotSize := (Q.pc i j 0).natAbs + (Q.pc i j 1).natAbs

def Form.pivotError := (Q.pair i j).det.natAbs + (Q.pc i j 2).natAbs +
  (Q.pc i j 3).natAbs + (Q.pc i j 4).natAbs

def Form.pivotCenter (M X : ℕ) (z w : ZMod X) : ℤ :=
  (Q.pair i j).det * center M X w - Q.pc i j 2 * center M X z -
    Q.pc i j 3 * 0 - Q.pc i j 4 * 0

lemma pivot_size {u v : ℤ} (hu : u ∈ spanBox X) (hv : v ∈ spanBox X) :
    |Q.pivot i j u v| ≤ Q.pivotSize i j * (X:ℤ) := by
  simp only [Form.pivot,Form.pivotSize,Int.cast_id,Nat.cast_add,Int.natCast_natAbs,add_mul]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (mem_span.mp hu) (abs_nonneg _))
    (mul_le_mul_of_nonneg_left (mem_span.mp hv) (abs_nonneg _))

variable [NeZero M] [NeZero X]

abbrev Shift (M X : ℕ) := Sample M X × V ℤ

def tested (Q : Form) (s : Shift M X) : Prop :=
  s.2 ∈ testDiff Q (spanBox X) (central s.1)

def slot (Q : Form) (i : I) (s : Shift M X) : ZMod X :=
  bin s.1 (row (Q.N i) s.2)

omit [NeZero M] [NeZero X] in
lemma tested_data {s : Shift M X} (hs : tested Q s) :
    s.2 ∈ cube (spanBox X) ∧ Near s.1 (row Q.a s.2) 0 1 ∧ Near s.1 (row Q.b s.2) 0 1 :=
  mem_filter.mp hs

lemma slot_near (s : Shift M X) :
    Near s.1 (row (Q.N i) s.2) (center M X (slot Q i s)) 1 :=
  bin_near _ _

lemma pivot_near {s : Shift M X} (hs : tested Q s) :
    Near s.1 (Q.pivot i j (s.2 i) (s.2 j))
      (Q.pivotCenter i j M X (slot Q i s) (slot Q j s)) (Q.pivotError i j) := by
  obtain ⟨_,ha,hb⟩ := tested_data Q hs
  have he : Q.pivot i j (s.2 i) (s.2 j) =
      (Q.pair i j).det * row (Q.N j) s.2 - Q.pc i j 2 * row (Q.N i) s.2 -
        Q.pc i j 3 * row Q.a s.2 - Q.pc i j 4 * row Q.b s.2 := by
    have h := pivot_identity Q i j s.2
    simp only [Int.cast_id] at h
    linarith
  rw [he]
  exact ((((slot_near Q j s).scale _).sub ((slot_near Q i s).scale _)).sub
    (ha.scale _)).sub (hb.scale _)

end TruthMines.Results.SevenQuadratics
