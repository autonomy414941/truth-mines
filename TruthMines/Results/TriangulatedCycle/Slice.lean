module

public import TruthMines.Results.TriangulatedCycle.Heights

/-!
# Horizontal slices of the filling

For every intermediate level, on either side of that level, and for
every threshold separating its two boundary points, parity forces a
triangle with its base on the level straddling the threshold and its
third vertex one step to the specified side.
-/

@[expose] public noncomputable section

open Finset SimpleGraph
open scoped Classical

namespace TruthMines.Results.TriangulatedCycle

open Color

variable {V F : Type*} [Fintype F] {m k t s : ℕ}

def front (t s : ℕ) : ℤ := t + (s : ℤ)

def back (k t s : ℕ) : ℤ := if s ≤ t then (t : ℤ)-s else (t : ℤ)-s+12*k

def jump (up : Bool) : ℤ := if up then 1 else -1

def Beyond (s : ℕ) (up : Bool) (x : ℤ) : Prop :=
  if up then (s : ℤ) < x else x < s

def paint (s : ℕ) (up : Bool) (q x w : ℤ) : Color :=
  if Beyond s up x then tip else if w ≤ q then low else high

private theorem mark_iff {up : Bool} {q a b c d : ℤ} :
    mark (paint s up q a b) (paint s up q c d) = 1 ↔
      ¬Beyond s up a ∧ Beyond s up c ∧ q < b := by
  by_cases ha : Beyond s up a <;> by_cases hc : Beyond s up c <;> by_cases hb : b ≤ q <;>
    by_cases hd : d ≤ q <;> simp [paint, mark, ha, hc, hb, hd] <;> omega

/-- Characterize a directed crossing of the cut on the model circle. -/
private theorem rim_cross {x y : ℤ} (hx : 0 ≤ x) (hx' : x ≤ 12*k)
    (hy : 0 ≤ y) (hy' : y ≤ 12*k) (hxy : y = x+1 ∨ y = x-1)
    (ht : t ≤ 6*k) (hs : 0 < s) (hs' : s < 6*k) (up : Bool) :
    (¬Beyond s up (tooth k t x) ∧ Beyond s up (tooth k t y)) ↔
    (x = front t s ∧ y = x + jump up) ∨
    ((x = (t : ℤ)-s ∨ x = (t : ℤ)-s+12*k) ∧ y = x - jump up) := by
  cases up <;> simp only [Beyond, tooth, wave, jump, front, Bool.false_eq_true, ite_false, ite_true]
    <;> omega

private theorem back_value {w : ℤ → ℤ} (hw : w 0 = w (12*k)) (x : ℤ)
    (hx : 0 ≤ x) (hx' : x ≤ 12*k) (he : x = (t : ℤ)-s ∨ x = (t : ℤ)-s+12*k) :
    w x = w (back k t s) := by
  unfold back
  split
  · rcases show x = (t : ℤ)-s ∨ (x = 12*k ∧ (t : ℤ)-s = 0) by omega with h | ⟨h,g⟩
    · rw [h]
    · rw [h, g, hw]
  · congr 1
    omega

private def markedAt (k t s : ℕ) (up : Bool) : ℕ :=
  if up then (if s < t then t-s-1 else t+12*k-s-1) else
    (if s ≤ t then t-s else t+12*k-s)

private theorem model_edge {w : ℤ → ℤ} (hw : w 0 = w (12*k))
    {q : ℤ} (hf : w (front t s) ≤ q) (hb : q < w (back k t s))
    (ht : t ≤ 6*k) (hs : 0 < s) (hs' : s < 6*k) (up : Bool) (j : ℕ) (hj : j < 12*k) :
    let c (x : ℤ) := paint s up q (tooth k t x) (w x)
    edge mark (c j) (c (j+1)) = if j = markedAt k t s up then 1 else 0 := by
  let c (x : ℤ) := paint s up q (tooth k t x) (w x)
  have he (x y : ℤ) (hx : 0 ≤ x) (hx' : x ≤ 12*k)
      (hy : 0 ≤ y) (hy' : y ≤ 12*k) (hxy : y = x+1 ∨ y = x-1) :
      mark (c x) (c y) = 1 ↔
        (x = (t : ℤ)-s ∨ x = (t : ℤ)-s+12*k) ∧ y = x - jump up := by
    rw [mark_iff, ← and_assoc, rim_cross hx hx' hy hy' hxy ht hs hs' up]
    constructor
    · rintro ⟨h|h,hi⟩
      · rw [h.1] at hi
        omega
      · exact h
    · intro h
      exact ⟨Or.inr h, by rw [back_value hw x hx hx' h.1]; exact hb⟩
  have ha := he j (j+1) (by omega) (by omega) (by omega) (by omega) (by omega)
  have hd := he (j+1) j (by omega) (by omega) (by omega) (by omega) (by omega)
  have hmark (a b : Color) : mark a b ≤ 1 := by unfold mark; split <;> omega
  have hu := hmark (c j) (c (j+1))
  have hv := hmark (c (j+1)) (c j)
  change mark (c j) (c (j+1)) + mark (c (j+1)) (c j) = _
  cases up <;> simp only [jump, markedAt, Bool.false_eq_true, ite_false, ite_true] at ha hd ⊢
    <;> split_ifs <;> omega

private theorem one_mark {K : Filling V F m} (hm : 0 < m) (hk : 12*k ≤ m)
    {H W : V → ℤ} {w : ℤ → ℤ} {d : ℤ}
    (hH : Trace K k 1 H (tooth k t)) (hW : Trace K k d W w)
    {q : ℤ} (hf : w (front t s) ≤ q) (hb : q < w (back k t s))
    (ht : t ≤ 6*k) (hs : 0 < s) (hs' : s < 6*k) (up : Bool) :
    let c (x : V) := paint s up q (H x) (W x)
    rimSum K.rim m (fun x y ↦ mark (c x) (c y)) = 1 := by
  have hw : w 0 = w (12*k) := by
    have h₀ := hW.rim 0 (Nat.zero_le _)
    have h₁ := hW.rim m (le_refl _)
    rw [pos_last hm, K.closed, h₀] at h₁
    simpa [pos] using h₁
  let c (x : ℤ) := paint s up q (tooth k t x) (w x)
  let f (i j : ℕ) := edge mark (c i) (c j)
  have hz (i : ℕ) : f i i = 0 := by
    change edge mark (c i) (c i) = 0
    cases c i <;> rfl
  have hmem : markedAt k t s up ∈ range (12*k) := by
    rw [mem_range]
    unfold markedAt
    split_ifs <;> omega
  calc
    _ = ∑ i ∈ range m, f (pos m k i) (pos m k (i+1)) := by
      apply sum_congr rfl
      intro i hi
      rw [mem_range] at hi
      simp only [edge, hH.rim i hi.le, hW.rim i hi.le, hH.rim (i+1) hi, hW.rim (i+1) hi]
      rfl
    _ = ∑ i ∈ range (12*k), f i (i+1) := compressed_sum hm hk f hz
    _ = ∑ i ∈ range (12*k), if i = markedAt k t s up then 1 else 0 := by
      apply sum_congr rfl
      intro i hi
      simpa only [f, c, Nat.cast_add, Nat.cast_one] using
        model_edge hw hf hb ht hs hs' up i (mem_range.mp hi)
    _ = 1 := by simp [hmem]


def Triangle.rotate (r : Triangle V) : Triangle V := ⟨r.b,r.c,r.a⟩

/-- Rotate to put a horizontal edge first. A nonconstant integer
1-Lipschitz triangle has just one such edge. -/
def base (H : V → ℤ) (r : Triangle V) : Triangle V :=
  if H r.a = H r.b then r else if H r.b = H r.c then r.rotate else r.rotate.rotate

def Hit (H W : V → ℤ) (s : ℕ) (up : Bool) (q : ℤ) (r : Triangle V) : Prop :=
  H r.a = s ∧ H r.b = s ∧ H r.c = s + jump up ∧
  min (W r.a) (W r.b) ≤ q ∧ q < max (W r.a) (W r.b)

private theorem paint_base {s : ℕ} {up : Bool} {q a b c x y z : ℤ}
    (hac : a ≤ c + 1) (hca : c ≤ a + 1) (hbc : b ≤ c + 1) (hcb : c ≤ b + 1)
    (h : Rainbow (paint s up q a x) (paint s up q b y) (paint s up q c z)) :
    a = s ∧ b = s ∧ c = s + jump up ∧ min x y ≤ q ∧ q < max x y := by
  have ha : ¬Beyond s up a ∧ ¬Beyond s up b ∧ Beyond s up c ∧
      min x y ≤ q ∧ q < max x y := by
    unfold Rainbow paint at h
    split_ifs at h <;> simp_all
  cases up <;> simp only [Beyond, jump, Bool.false_eq_true, ite_false, ite_true] at ha ⊢
    <;> omega

theorem base_edges {K : Filling V F m} (H : V → ℤ) (f : F) :
    let r := base H (K.face f)
    K.graph.Adj r.a r.b ∧ K.graph.Adj r.b r.c ∧ K.graph.Adj r.c r.a := by
  obtain ⟨ha,hb,hc⟩ := K.sides f
  simp only [base]
  split_ifs
  · exact ⟨ha,hb,hc⟩
  · exact ⟨hb,hc,ha⟩
  · exact ⟨hc,ha,hb⟩

theorem Filling.slice [Fintype V] {K : Filling V F m} (hm : 0 < m) (hk : 12*k ≤ m)
    {H W : V → ℤ} {w : ℤ → ℤ} {d : ℤ}
    (hH : Trace K k 1 H (tooth k t)) (hW : Trace K k d W w)
    {q : ℤ} (hf : w (front t s) ≤ q) (hb : q < w (back k t s))
    (ht : t ≤ 6*k) (hs : 0 < s) (hs' : s < 6*k) (up : Bool) :
    ∃ f, Hit H W s up q (base H (K.face f)) := by
  let c (x : V) := paint s up q (H x) (W x)
  obtain ⟨f,hr⟩ := K.rainbow c (one_mark hm hk hH hW hf hb ht hs hs' up)
  obtain ⟨ha,hb,hc⟩ := K.sides f
  have hne : jump up ≠ 0 := by cases up <;> decide
  refine ⟨f, ?_⟩
  rcases hr with h | h | h
  · have hh := paint_base (hH.short hc.symm) (hH.short hc)
      (hH.short hb) (hH.short hb.symm) h
    rw [base, ite_eq_left (hh.1.trans hh.2.1.symm)]
    exact hh
  · have hh := paint_base (hH.short ha.symm) (hH.short ha)
      (hH.short hc) (hH.short hc.symm) h
    rw [base, ite_eq_right (by omega), ite_eq_left (hh.1.trans hh.2.1.symm)]
    exact hh
  · have hh := paint_base (hH.short hb.symm) (hH.short hb)
      (hH.short ha) (hH.short ha.symm) h
    rw [base, ite_eq_right (by omega), ite_eq_right (by omega)]
    exact hh

end TruthMines.Results.TriangulatedCycle
