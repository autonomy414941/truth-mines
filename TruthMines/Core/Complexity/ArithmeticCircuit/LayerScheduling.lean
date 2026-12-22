module

public import TruthMines.Core.Complexity.ArithmeticCircuit.ProcessorSchedule
public import Mathlib.Data.Finset.Sort
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Scheduling arithmetic layers on finitely many processors

This is the scheduling argument used by Brent: partition each clock layer into
consecutive batches of at most `p` gates, then concatenate the batches. Labels
that were strictly ordered remain so, and quotient and remainder give the real
clock and processor within a batch. Gates, not output occurrences, are counted.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.Complexity.DivisionFree

variable {K V : Type*} {m : ℕ}

private theorem WireRef.ready_iff (w : WireRef K V m) (a : Fin m → ℕ) (s : ℕ) :
    w.readyAt a ≤ s ↔ ∀ i, w = .inr (.inr i) → a i < s := by
  rcases w with v | (k | i) <;> simp [WireRef.readyAt, Nat.succ_le_iff]

private theorem CircuitDag.retime (d : CircuitDag K V m) : ∀ (a b : Fin m → ℕ),
    d.RespectsWires a → (∀ i j, a i < a j → b i < b j) → d.RespectsWires b := by
  induction d with
  | nil => intros; trivial
  | @snoc m prev op l r ih =>
    intro a b h hab
    rcases h with ⟨hprev, hl, hr⟩
    refine ⟨ih _ _ hprev (fun i j => hab i.castSucc j.castSucc), ?_, ?_⟩
    · apply (l.ready_iff _ _).2
      intro i hi
      exact hab i.castSucc (Fin.last m) ((l.ready_iff _ _).1 hl i hi)
    · apply (r.ready_iff _ _).2
      intro i hi
      exact hab i.castSucc (Fin.last m) ((r.ready_iff _ _).1 hr i hi)

namespace LayerTiming

private def gates (a : Fin m → ℕ) (s : ℕ) : Finset (Fin m) :=
  Finset.univ.filter fun i => a i = s

private def rankAt (a : Fin m → ℕ) (s : ℕ) (i : Fin m) (hi : a i = s) :
    Fin (gates a s).card :=
  ((gates a s).orderIsoOfFin rfl).symm ⟨i, by simp [gates, hi]⟩

private def rank (a : Fin m → ℕ) (i : Fin m) : ℕ := rankAt a (a i) i rfl

private theorem rank_inj (a : Fin m → ℕ) {i j : Fin m} (hij : a i = a j)
    (hr : rank a i = rank a j) : i = j := by
  have aux (k : Fin m) (s : ℕ) (hs : a k = s) :
      rank a k = (rankAt a s k hs).val := by subst s; rfl
  rw [aux i (a j) hij, aux j (a j) rfl] at hr
  exact congrArg Subtype.val (((gates a (a j)).orderIsoOfFin rfl).symm.injective (Fin.ext hr))

private theorem rank_lt (a : Fin m → ℕ) (i : Fin m) : rank a i < (gates a (a i)).card :=
  (rankAt a (a i) i rfl).isLt

private def width (p k : ℕ) : ℕ := (k + (p - 1)) / p

private theorem rank_div_lt {p k r : ℕ} (hp : 0 < p) (h : r < k) :
    r / p < width p k := by
  apply (Nat.le_div_iff_mul_le hp).2
  rw [Nat.succ_mul]
  have := Nat.div_mul_le_self r p
  omega

private def offset (a : Fin m → ℕ) (p s : ℕ) : ℕ :=
  ∑ u ∈ Finset.range s, width p (gates a u).card

private theorem offset_succ (a : Fin m → ℕ) (p s : ℕ) :
    offset a p (s + 1) = offset a p s + width p (gates a s).card :=
  Finset.sum_range_succ _ _

private theorem offset_mono (a : Fin m → ℕ) (p : ℕ) : Monotone (offset a p) := by
  apply monotone_nat_of_le_succ
  intro s
  rw [offset_succ]
  omega

private def tick (a : Fin m → ℕ) (p : ℕ) (i : Fin m) :=
  offset a p (a i) + rank a i / p

private theorem tick_lt_next (a : Fin m → ℕ) {p : ℕ} (hp : 0 < p) (i : Fin m) :
    tick a p i < offset a p (a i + 1) := by
  rw [offset_succ]
  exact Nat.add_lt_add_left (rank_div_lt hp (rank_lt a i)) _

private theorem preserves_lt (a : Fin m → ℕ) {p : ℕ} (hp : 0 < p) (i j : Fin m)
    (h : a i < a j) : tick a p i < tick a p j :=
  (tick_lt_next a hp i).trans_le ((offset_mono a p h).trans (Nat.le_add_right _ _))

private theorem ticks_exclusive (a : Fin m → ℕ) {p : ℕ} (hp : 0 < p) :
    Function.Injective fun i => (tick a p i, (⟨rank a i % p, Nat.mod_lt _ hp⟩ : Fin p)) := by
  intro i j h
  have ht : tick a p i = tick a p j := congrArg (fun z : ℕ × Fin p => z.1) h
  have hm : rank a i % p = rank a j % p := congrArg (fun z : ℕ × Fin p => z.2.val) h
  have hlevel : a i = a j := by
    rcases lt_trichotomy (a i) (a j) with l | e | r
    · exact False.elim ((preserves_lt a hp i j l).ne ht)
    · exact e
    · exact False.elim ((preserves_lt a hp j i r).ne ht.symm)
  apply rank_inj a hlevel
  unfold tick at ht
  rw [hlevel] at ht
  have hq := Nat.add_left_cancel ht
  calc
    rank a i = rank a i % p + p * (rank a i / p) := (Nat.mod_add_div _ _).symm
    _ = rank a j % p + p * (rank a j / p) := by rw [hm, hq]
    _ = rank a j := Nat.mod_add_div _ _

private theorem count (a : Fin m → ℕ) (t : ℕ) (ht : ∀ i, a i < t) :
    ∑ s ∈ Finset.range t, (gates a s).card = m := by
  have hm : ((Finset.univ : Finset (Fin m)) : Set (Fin m)).MapsTo a (Finset.range t) :=
    fun i _ => Finset.mem_range.mpr (ht i)
  simpa only [gates, Finset.card_univ, Fintype.card_fin] using
    (Finset.card_eq_sum_card_fiberwise hm).symm

private theorem offset_cost (a : Fin m → ℕ) (p t : ℕ) (ht : ∀ i, a i < t) :
    offset a p t * p ≤ m + t * (p - 1) := by
  unfold offset
  rw [Finset.sum_mul]
  calc
    _ ≤ ∑ s ∈ Finset.range t, ((gates a s).card + (p - 1)) :=
      Finset.sum_le_sum fun i _ => Nat.div_mul_le_self _ _
    _ = _ := by rw [Finset.sum_add_distrib, count a t ht]; simp

end LayerTiming

/-- Brent's scheduling lemma on the real shared gate DAG. Given `t` valid
unlimited-processor layers for `m` arithmetic gates, every positive processor count
`p` supplies a legal execution in `u` ticks with `u*p ≤ m+(p−1)*t`. -/
theorem CircuitDag.finiteProcessorSchedule (d : CircuitDag K V m) (a : Fin m → ℕ)
    (hdr : d.RespectsWires a) (t : ℕ) (ht : ∀ i, a i < t) (p : ℕ) (hp : 0 < p) :
    ∃ u : ℕ, Nonempty (d.ProcessorSchedule p u) ∧ u * p ≤ m + t * (p - 1) := by
  refine ⟨LayerTiming.offset a p t, ⟨?_⟩, LayerTiming.offset_cost a p t ht⟩
  exact {
    start := LayerTiming.tick a p
    processor := fun i => ⟨LayerTiming.rank a i % p, Nat.mod_lt _ hp⟩
    respects := d.retime _ _ hdr (LayerTiming.preserves_lt a hp)
    inBounds := fun i => (LayerTiming.tick_lt_next a hp i).trans_le (LayerTiming.offset_mono a p (ht i))
    exclusive := LayerTiming.ticks_exclusive a hp }

end TruthMines.Core.Complexity.DivisionFree
