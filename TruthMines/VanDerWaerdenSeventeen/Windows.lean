module

public import TruthMines.VanDerWaerdenSeventeen.Gather

/-!
# Simultaneous checks for cyclic windows

The bits of `w c` are the positions carrying label `c`. Position zero is left
unlabelled. A window may ask for a different label at each offset, in an
arithmetic progression of slope `t` modulo `h`.
-/

@[expose] public section

namespace TruthMines.VanDerWaerdenSeventeen

def allBelow (f : Nat → Bool) : Nat → Bool
  | 0 => true
  | n+1 => allBelow f n && f n

theorem allBelow_spec {f : Nat → Bool} {n i : Nat}
    (h : allBelow f n = true) (hi : i < n) : f i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [allBelow, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | lt
    · exact h.2
    · exact ih h.1 lt

/-- The first `p` bits, repeated in adjacent blocks. -/
def copies (p v : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => (v &&& low p) ||| (copies p v n <<< p)

theorem bit_copies {p i n : Nat} (v : Nat) (hi : i < n*p) :
    (copies p v n).testBit i = v.testBit (i % p) := by
  induction n generalizing i with
  | zero => simp at hi
  | succ n ih =>
    rw [copies, Nat.testBit_or, Nat.testBit_and, bit_low, Nat.testBit_shiftLeft]
    by_cases h : i < p
    · simp [h, Nat.not_le_of_lt h, Nat.mod_eq_of_lt h]
    · rw [Nat.succ_mul] at hi
      simp only [decide_eq_false h, Bool.and_false, Bool.false_or,
        decide_eq_true (Nat.le_of_not_gt h), Bool.true_and]
      rw [ih (by omega), ← Nat.mod_eq_sub_mod (Nat.le_of_not_gt h)]

def twice (p v : Nat) := copies p v 2

theorem bit_twice {p i : Nat} (v : Nat) (hi : i < 2*p) :
    (twice p v).testBit i = v.testBit (i % p) := bit_copies v hi

/-- Pull a set of residues back along multiplication by `g`. -/
def pullback (p g n v : Nat) :=
  gatherStride (copies p v g) (g-1) n ((g-1).log2+1)

theorem bit_pullback {p g n i : Nat} (v : Nat) (hg : 0 < g) (hi : i < p) (hn : p ≤ 2^n) :
    (pullback p g n v).testBit i = v.testBit ((g*i)%p) := by
  rw [pullback, bit_gatherStride _ _ _ _ _ (by omega) Nat.lt_log2_self,
    Nat.sub_add_cancel hg, bit_copies _ (Nat.mul_lt_mul_of_pos_left hi hg)]

/-- The mask of starting points that hit row `f i` at some offset `i*d`.
Reducing offsets modulo `p` ensures that two copies always suffice. -/
def stepHits (p d : Nat) (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k+1 => stepHits p d f k ||| (twice p (f k) >>> ((k*d)%p))

theorem stepHits_spec {p d k x : Nat} {f : Nat → Nat} (hx : x < p)
    (h : (stepHits p d f k).testBit x = true) :
    ∃ i < k, (f i).testBit ((x+i*d)%p) = true := by
  induction k with
  | zero => simp [stepHits] at h
  | succ k ih =>
    have lt := Nat.mod_lt (k*d) (by omega : 0 < p)
    rw [stepHits, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftRight,
      bit_twice _ (by omega : (k*d)%p+x < 2*p), Nat.add_comm _ x, Nat.add_mod_mod] at h
    rcases h with h | h
    · obtain ⟨i, hi, hit⟩ := ih h
      exact ⟨i, by omega, hit⟩
    · exact ⟨k, Nat.lt_succ_self k, h⟩

def hits (p : Nat) (f : Nat → Nat) := stepHits p 1 f

theorem unique_of_disjoint {w : Nat → Nat} {h : Nat}
    (rows : ∀ c < h, allBelow (fun j => (w c &&& w j) == 0) c = true) :
    ∀ c < h, ∀ j < h, ∀ x, (w c).testBit x → (w j).testBit x → c = j := by
  have disjoint (c j x : Nat) (hc : c < h) (hj : j < c)
      (u : (w c).testBit x) (v : (w j).testBit x) : False := by
    have e := allBelow_spec (rows c hc) hj
    rw [beq_iff_eq] at e
    have e' := congrArg (fun a : Nat => a.testBit x) e
    simp [u, v] at e'
  intro c hc j hj x u v
  rcases Nat.lt_trichotomy c j with lt | eq | gt
  · exact (disjoint j c x hj lt v u).elim
  · exact eq
  · exact (disjoint c j x hc gt u v).elim

/-- The kernel evaluates this test by word operations. The first group of
checks gives disjointness away from the unused position zero. The second
tests dilation by the chosen generator. The last tests all window starts in parallel. -/
def check (p h b n : Nat) (w : Nat → Nat) (k : Nat := 17) (g : Nat := 2) : Bool :=
  decide (0 < g) && allBelow (fun c =>
    (!(w c).testBit 0 &&
      allBelow (fun j => (w c &&& w j) == 0) c) &&
    ((pullback p g n (w ((c+1)%h)) &&& low p) == w c) &&
    allBelow (fun t =>
      (hits p (fun i => w ((c+i*t)%h)) k &&& low p) == low p) b) h

/-- The properties of the packed arrays used in the mathematical argument. -/
structure Windows (p h b : Nat) (w : Nat → Nat) (k : Nat := 17) (g : Nat := 2) : Prop where
  unused : ∀ c < h, (w c).testBit 0 = false
  unique : ∀ c < h, ∀ j < h, ∀ x, (w c).testBit x → (w j).testBit x → c = j
  dilate : ∀ c < h, ∀ x < p, (w c).testBit x → (w ((c+1)%h)).testBit ((g*x)%p)
  cover : ∀ c < h, ∀ t < b, ∀ x < p, ∃ i < k, (w ((c+i*t)%h)).testBit ((x+i)%p)

theorem check_sound {p h b n k g : Nat} {w : Nat → Nat} (hn : p ≤ 2^n)
    (ok : check p h b n w k g = true) : Windows p h b w k g := by
  rw [check, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨hg, ok⟩ := ok
  have row := fun c (hc : c < h) => allBelow_spec ok hc
  simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at row
  refine ⟨fun c hc => (row c hc).1.1.1,
    unique_of_disjoint (fun c hc => (row c hc).1.1.2), ?_, ?_⟩
  · intro c hc x hx u
    have e := congrArg (fun a : Nat => a.testBit x) (row c hc).1.2
    simpa only [Nat.testBit_and, bit_pullback _ hg hx hn, bit_low, decide_eq_true hx,
      Bool.and_true, u] using e
  · intro c hc t ht x hx
    suffices e : (hits p (fun i => w ((c+i*t)%h)) k).testBit x = true by
      simpa only [Nat.mul_one] using stepHits_spec hx e
    have hit := allBelow_spec (row c hc).2 ht
    rw [beq_iff_eq] at hit
    have e := congrArg (fun a : Nat => a.testBit x) hit
    simpa only [Nat.testBit_and, bit_low, decide_eq_true hx, Bool.and_true] using e

end TruthMines.VanDerWaerdenSeventeen
