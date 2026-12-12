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

private theorem allBelow_spec {f : Nat → Bool} {n i : Nat}
    (h : allBelow f n = true) (hi : i < n) : f i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [allBelow, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | lt
    · exact h.2
    · exact ih h.1 lt

/-- Two copies suffice for a step of two and for windows of length at most `p`. -/
def twice (p v : Nat) := (v &&& low p) ||| ((v &&& low p) <<< p)

theorem bit_twice {p i : Nat} (v : Nat) (hi : i < 2*p) :
    (twice p v).testBit i = v.testBit (i % p) := by
  rw [twice, Nat.testBit_or, Nat.testBit_and, bit_low, Nat.testBit_shiftLeft,
    Nat.testBit_and, bit_low]
  by_cases h : i < p
  · simp [h, Nat.not_le_of_lt h, Nat.mod_eq_of_lt h]
  · have e := Nat.mod_eq_sub_mod (Nat.le_of_not_gt h)
    have lt : i - p < p := by omega
    simp [h, Nat.le_of_not_gt h, lt, e, Nat.mod_eq_of_lt lt]

def hits (p : Nat) (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k+1 => hits p f k ||| (twice p (f k) >>> k)

private theorem hits_spec {p k x : Nat} {f : Nat → Nat} (hk : k ≤ p) (hx : x < p)
    (h : (hits p f k).testBit x = true) :
    ∃ i < k, (f i).testBit ((x+i)%p) = true := by
  induction k with
  | zero => simp [hits] at h
  | succ k ih =>
    rw [hits, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftRight,
      bit_twice _ (by omega : k+x < 2*p), Nat.add_comm k x] at h
    rcases h with h | h
    · obtain ⟨i, hi, hit⟩ := ih (by omega) h
      exact ⟨i, by omega, hit⟩
    · exact ⟨k, Nat.lt_succ_self k, h⟩

/-- The kernel evaluates this test by word operations. The first group of
checks gives disjointness away from the unused position zero. The second
tests doubling. The last tests all window starts in parallel. -/
def check (p h b n : Nat) (w : Nat → Nat) : Bool :=
  allBelow (fun c =>
    (!(w c).testBit 0 &&
      allBelow (fun j => (w c &&& w j) == 0) c) &&
    ((gather (twice p (w ((c+1)%h))) n 1 &&& low p) == w c) &&
    allBelow (fun t =>
      (hits p (fun i => w ((c+i*t)%h)) 17 &&& low p) == low p) b) h

/-- The properties of the packed arrays used in the mathematical argument. -/
structure Windows (p h b : Nat) (w : Nat → Nat) : Prop where
  unused : ∀ c < h, (w c).testBit 0 = false
  unique : ∀ c < h, ∀ j < h, ∀ x, (w c).testBit x → (w j).testBit x → c = j
  double : ∀ c < h, ∀ x < p, (w c).testBit x → (w ((c+1)%h)).testBit ((2*x)%p)
  cover : ∀ c < h, ∀ t < b, ∀ x < p, ∃ i < 17, (w ((c+i*t)%h)).testBit ((x+i)%p)

theorem check_sound {p h b n : Nat} {w : Nat → Nat} (hp : 17 ≤ p) (hn : p ≤ 2^n)
    (ok : check p h b n w = true) : Windows p h b w := by
  unfold check at ok
  have row := fun c (hc : c < h) => allBelow_spec ok hc
  simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at row
  have disjoint (c j x : Nat) (hc : c < h) (hj : j < c)
      (u : (w c).testBit x) (v : (w j).testBit x) : False := by
    have e := allBelow_spec (row c hc).1.1.2 hj
    rw [beq_iff_eq] at e
    have e' := congrArg (fun a : Nat => a.testBit x) e
    simp [u, v] at e'
  refine ⟨fun c hc => (row c hc).1.1.1, ?_, ?_, ?_⟩
  · intro c hc j hj x u v
    rcases Nat.lt_trichotomy c j with lt | eq | gt
    · exact (disjoint j c x hj lt v u).elim
    · exact eq
    · exact (disjoint c j x hc gt u v).elim
  · intro c hc x hx u
    have e := congrArg (fun a : Nat => a.testBit x) (row c hc).1.2
    simpa only [Nat.testBit_and, bit_gather _ n x (by omega), bit_twice _ (by omega :
      2*x < 2*p), bit_low, decide_eq_true hx, Bool.and_true, u] using e
  · intro c hc t ht x hx
    apply hits_spec hp hx (f := fun i => w ((c+i*t)%h))
    have hit := allBelow_spec (row c hc).2 ht
    rw [beq_iff_eq] at hit
    have e := congrArg (fun a : Nat => a.testBit x) hit
    simpa only [Nat.testBit_and, bit_low, decide_eq_true hx, Bool.and_true] using e

end TruthMines.VanDerWaerdenSeventeen
