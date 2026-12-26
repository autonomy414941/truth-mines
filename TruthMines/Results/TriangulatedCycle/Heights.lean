module

public import TruthMines.Results.TriangulatedCycle.Model
import Mathlib.Tactic.Linarith

/-!
# Compressing the rim and extending six distance coordinates

Round the scaled positions down. The directed arc lengths then
increase by strictly less than one over their scaled values. Walk
lengths are integral, so no additive error is needed.
-/

@[expose] public noncomputable section

open Finset SimpleGraph
open scoped Classical

namespace TruthMines.Results.TriangulatedCycle

variable {V F : Type*} [Fintype F] {m k : ℕ}

def Short (G : SimpleGraph V) (d : ℤ) (h : V → ℤ) : Prop :=
  ∀ ⦃x y⦄, G.Adj x y → h x ≤ h y + d

def pos (m k i : ℕ) : ℕ := 12*k*i/m

theorem pos_last (hm : 0 < m) (k : ℕ) : pos m k m = 12*k :=
  Nat.mul_div_cancel _ hm

theorem pos_step (hm : 0 < m) (hk : 12*k ≤ m) (i : ℕ) :
    pos m k (i+1) = pos m k i ∨ pos m k (i+1) = pos m k i + 1 := by
  have hlo : pos m k i ≤ pos m k (i+1) :=
    Nat.div_le_div_right (Nat.mul_le_mul_left _ (Nat.le_succ _))
  have hhi : pos m k (i+1) < pos m k i + 2 := by
    apply (Nat.div_lt_iff_lt_mul hm).2
    unfold pos
    nlinarith only [hk, Nat.lt_div_mul_add (a := 12*k*i) hm]
  omega

theorem pos_le (hm : 0 < m) {i : ℕ} (hi : i ≤ m) : pos m k i ≤ 12*k :=
  (Nat.div_le_div_right (Nat.mul_le_mul_left (12*k) hi)).trans (pos_last hm k).le

private theorem compression (hm : 0 < m) {i j l : ℕ} (hij : i ≤ j) (hj : j ≤ m)
    (h : 12*k * min (j-i) (m-(j-i)) ≤ m*l) :
    min (pos m k j - pos m k i) (12*k - (pos m k j - pos m k i)) ≤ l := by
  by_contra! hbad
  have ha := Nat.mul_le_mul_right m (show pos m k i + l + 1 ≤ pos m k j by omega)
  have hb := Nat.mul_le_mul_right m (show pos m k j + l + 1 ≤ 12*k + pos m k i by
    have : pos m k i ≤ pos m k j := Nat.div_le_div_right (Nat.mul_le_mul_left _ hij)
    omega)
  have hd := Nat.sub_add_cancel hij
  have he := Nat.sub_add_cancel (show j-i ≤ m by omega)
  unfold pos at ha hb
  rcases le_total (j-i) (m-(j-i)) with hh | hh
  · rw [min_eq_left hh] at h
    nlinarith only [ha, h, congrArg (12*k * ·) hd,
      Nat.div_mul_le_self (12*k*j) m, Nat.lt_div_mul_add (a := 12*k*i) hm]
  · rw [min_eq_right hh] at h
    nlinarith only [hb, h, congrArg (12*k * ·) hd, congrArg (12*k * ·) he,
      Nat.div_mul_le_self (12*k*i) m, Nat.lt_div_mul_add (a := 12*k*j) hm]

/-- Distance from zero for arguments in the range [−12k,12k]. -/
def wave (k : ℕ) (u : ℤ) : ℤ := min (max u (-u)) (12*k - max u (-u))

theorem wave_bounds {u : ℤ} (h : -12*(k : ℤ) ≤ u) (h' : u ≤ 12*k) :
    0 ≤ wave k u ∧ wave k u ≤ 6*k := by
  unfold wave
  omega

private theorem wave_short {x y t l : ℕ} (ht : t ≤ 6*k)
    (hxy : x ≤ y) (hy : y ≤ 12*k) (h : min (y-x) (12*k-(y-x)) ≤ l) :
    let a := wave k (x-t : ℤ)
    let b := wave k (y-t : ℤ)
    a ≤ b + l ∧ b ≤ a + l := by
  unfold wave
  omega

/-- An integer height function with specified values on the compressed rim. -/
structure Trace (K : Filling V F m) (k : ℕ) (d : ℤ) (h : V → ℤ) (r : ℤ → ℤ) : Prop where
  short : Short K.graph d h
  rim : ∀ i ≤ m, h (K.rim i) = r (pos m k i)

def tooth (k t : ℕ) (x : ℤ) : ℤ := wave k (x-t)

private theorem rim_short {K : Filling V F m} (hm : 0 < m) (hK : K.NoShortcut k)
    {t : ℕ} (ht : t ≤ 6*k) {i j : ℕ} (hi : i ≤ m) (hj : j ≤ m)
    (p : K.graph.Walk (K.rim i) (K.rim j)) :
    tooth k t (pos m k i) ≤ tooth k t (pos m k j) + p.length := by
  rcases le_total i j with hij | hij
  · exact (wave_short ht (Nat.div_le_div_right (Nat.mul_le_mul_left _ hij))
      (pos_le hm hj) (compression hm hij hj (hK i j hij hj p))).1
  · have hh := hK j i hij hi p.reverse
    rw [Walk.length_reverse] at hh
    exact (wave_short ht (Nat.div_le_div_right (Nat.mul_le_mul_left _ hij))
      (pos_le hm hi) (compression hm hij hi hh)).2

/-- Extend distance from an anchor by taking the smallest cost of
reaching the rim and paying the prescribed value there. The additional
candidate 6k covers components disjoint from the rim. -/
theorem Filling.height (K : Filling V F m) (hm : 0 < m) (hK : K.NoShortcut k)
    {t : ℕ} (ht : t ≤ 6*k) : ∃ h, Trace K k 1 h (tooth k t) := by
  let r (i : ℕ) := tooth k t (pos m k i)
  let cost (v : V) (n : ℕ) := n = 6*k ∨
    ∃ i ≤ m, ∃ p : K.graph.Walk v (K.rim i), n = (r i).toNat + p.length
  have ex (v : V) : ∃ n, cost v n := ⟨_, .inl rfl⟩
  let h (v : V) : ℤ := Nat.find (ex v)
  have bounds (i : ℕ) (hi : i ≤ m) : 0 ≤ r i ∧ r i ≤ 6*k :=
    wave_bounds (by omega) (by have := pos_le (k := k) hm hi; omega)
  refine ⟨h, ?_, ?_⟩
  · intro x y hxy
    have : Nat.find (ex x) ≤ Nat.find (ex y) + 1 := by
      rcases Nat.find_spec (ex y) with hd | ⟨i,hi,p,hp⟩
      · exact le_trans (Nat.find_min' (ex x) (m := 6*k) (.inl rfl)) (by omega)
      · exact Nat.find_min' (ex x)
          (.inr ⟨i,hi,Walk.cons hxy p, by rw [Walk.length_cons, hp, add_assoc]⟩)
    unfold h
    exact_mod_cast this
  · intro i hi
    have hle := Nat.find_min' (ex (K.rim i)) (m := (r i).toNat)
      (.inr ⟨i,hi,Walk.nil,by simp⟩)
    change (Nat.find (ex (K.rim i)) : ℤ) = r i
    have := bounds i hi
    rcases Nat.find_spec (ex (K.rim i)) with hd | ⟨j,hj,p,hp⟩
    · omega
    · have hri : r i ≤ r j + p.length := rim_short hm hK ht hi hj p
      omega

/-- Summing over the original rim gives the same answer as summing on
the smaller circle, provided stationary steps have weight zero. -/
theorem compressed_sum (hm : 0 < m) (hk : 12*k ≤ m) (f : ℕ → ℕ → ℕ)
    (hz : ∀ i, f i i = 0) :
    (∑ i ∈ range m, f (pos m k i) (pos m k (i+1))) =
    ∑ i ∈ range (12*k), f i (i+1) := by
  suffices ∀ j, (∑ i ∈ range j, f (pos m k i) (pos m k (i+1))) =
      ∑ i ∈ range (pos m k j), f i (i+1) by
    simpa only [pos_last hm] using this m
  intro j
  induction j with
  | zero => simp [pos]
  | succ j ih =>
    rw [sum_range_succ, ih]
    rcases pos_step hm hk j with e | e
    · rw [e, hz, add_zero]
    · rw [e, sum_range_succ]

end TruthMines.Results.TriangulatedCycle
