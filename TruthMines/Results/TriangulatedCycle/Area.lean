module

public import TruthMines.Results.TriangulatedCycle.Slice
public import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Ring

/-!
# From horizontal slices to projected area

Count both sides of each slice. Charge selected faces their absolute
determinant, which pays for all thresholds they can cover. On all other
faces we charge the thresholds to exceptional vertices. The latter
charge is bounded independently of the vertex degree.
-/

@[expose] public noncomputable section

open Finset SimpleGraph
open scoped Classical

namespace TruthMines.Results.TriangulatedCycle

variable {V F : Type*} [Fintype F] {m k t s : ℕ}

def ribbon (k t : ℕ) (w : ℤ → ℤ) (s : ℕ) : Finset ℤ :=
  Ico (w (front t s)) (w (back k t s))

def sweep (k t : ℕ) (w : ℤ → ℤ) : ℕ :=
  ∑ s ∈ range (6*k), #(ribbon k t w s)

def jac (H W : V → ℤ) (r : Triangle V) : ℤ :=
  (H r.b - H r.a)*(W r.c - W r.a) - (H r.c - H r.a)*(W r.b - W r.a)

theorem jac_base (H W : V → ℤ) (r : Triangle V) :
    jac H W (base H r) = jac H W r := by
  have rot (a : Triangle V) : jac H W a.rotate = jac H W a := by
    simp only [jac, Triangle.rotate]
    ring
  unfold base
  split_ifs <;> simp only [rot]

def projection (K : Filling V F m) (G : Finset F) (H W : V → ℤ) : ℕ :=
  ∑ f ∈ G, (jac H W (K.face f)).natAbs

/-- All faces not charged by determinant have an exceptional vertex
on every possible base edge. -/
def Covers (K : Filling V F m) (G : Finset F) (B : Finset V) : Prop :=
  ∀ f, f ∉ G → ∀ H : V → ℤ, let r := base H (K.face f)
                           r.a ∈ B ∨ r.b ∈ B

private def levels (H W : V → ℤ) (s : ℕ) (up : Bool) (r : Triangle V) : Finset ℤ :=
  if H r.a = s ∧ H r.b = s ∧ H r.c = s + jump up then
    Ico (min (W r.a) (W r.b)) (max (W r.a) (W r.b)) else ∅

private def band (H W : V → ℤ) (s : ℕ) (v : V) : Finset ℤ :=
  if H v = s then Ico (W v - 13) (W v + 13) else ∅

private theorem levels_card (H W : V → ℤ) (r : Triangle V) (s : ℕ) :
    #(levels H W s true r) + #(levels H W s false r) ≤
      if s = (H r.a).toNat then (jac H W r).natAbs else 0 := by
  simp only [levels, jump, Bool.false_eq_true, ite_true, ite_false, jac]
  split_ifs with ha hb hc
  all_goals simp only [card_empty, Int.card_Ico]
  all_goals try omega
  all_goals
    obtain ⟨hl,hr,ht⟩ : H r.a = s ∧ H r.b = s ∧
        (H r.c = s + (1:ℤ) ∨ H r.c = s + (-1:ℤ)) := by omega
    rw [hl,hr]
    rcases ht with h | h <;> rw [h] <;> simp <;> omega

private theorem levels_total (H W : V → ℤ) (k : ℕ) (r : Triangle V) :
    (∑ s ∈ range (6*k), (#(levels H W s true r) + #(levels H W s false r))) ≤
      (jac H W r).natAbs := by
  apply le_trans (sum_le_sum (s := range (6*k)) fun s _ ↦ levels_card H W r s)
  rw [sum_ite_eq']
  split <;> omega

private theorem band_total (H W : V → ℤ) (k : ℕ) (v : V) :
    (∑ s ∈ range (6*k), #(band H W s v)) ≤ 26 := by
  calc
    _ ≤ ∑ s ∈ range (6*k), if s = (H v).toNat then 26 else 0 := by
      apply sum_le_sum
      intro s _
      unfold band
      split_ifs <;> simp only [card_empty, Int.card_Ico] <;> omega
    _ ≤ 26 := by rw [sum_ite_eq']; split <;> omega

theorem ribbon_pos {w : ℤ → ℤ} {q : ℤ} (hq : q ∈ ribbon k t w s) : 0 < s := by
  by_contra! h
  have : s = 0 := by omega
  simp [this, ribbon, front, back] at hq

variable [Fintype V] {K : Filling V F m} {G : Finset F} {B : Finset V}
  {H W : V → ℤ} {w : ℤ → ℤ}

private theorem layer_le (hm : 0 < m) (hk : 12*k ≤ m) (ht : t ≤ 6*k)
    (hH : Trace K k 1 H (tooth k t)) (hW : Trace K k 13 W w)
    (hG : Covers K G B) (hs : s < 6*k) (up : Bool) :
    #(ribbon k t w s) ≤ (∑ f ∈ G, #(levels H W s up (base H (K.face f)))) +
      ∑ v ∈ B, #(band H W s v) := by
  apply le_trans _ (Nat.add_le_add card_biUnion_le card_biUnion_le)
  apply le_trans _ (card_union_le _ _)
  apply card_le_card
  intro q hq
  have h := mem_Ico.mp hq
  obtain ⟨f, hf⟩ := Filling.slice hm hk hH hW h.1 h.2 ht (ribbon_pos hq) hs up
  rcases hf with ⟨ha,hb,hc,hl,hr⟩
  by_cases hg : f ∈ G
  · apply mem_union_left
    exact mem_biUnion.mpr ⟨f, hg, by
      rw [levels, ite_eq_left ⟨ha,hb,hc⟩]
      exact mem_Ico.mpr ⟨hl,hr⟩⟩
  · apply mem_union_right
    have hab := (base_edges (K := K) H f).1
    have hw := hW.short hab
    have hw' := hW.short hab.symm
    rcases hG f hg H with hx | hx
    · exact mem_biUnion.mpr ⟨_, hx, by
        rw [band, ite_eq_left ha, mem_Ico]
        omega⟩
    · exact mem_biUnion.mpr ⟨_, hx, by
        rw [band, ite_eq_left hb, mem_Ico]
        omega⟩

/-- Simultaneous accounting over both sides of all levels. -/
theorem area_transfer (hm : 0 < m) (hk : 12*k ≤ m) (ht : t ≤ 6*k)
    (hH : Trace K k 1 H (tooth k t)) (hW : Trace K k 13 W w)
    (hG : Covers K G B) :
    2 * sweep k t w ≤ projection K G H W + 52 * #B := by
  let L (s : ℕ) (u : Bool) (f : F) := #(levels H W s u (base H (K.face f)))
  let b (s : ℕ) (v : V) := #(band H W s v)
  have hc : ∀ s ∈ range (6*k), 2 * #(ribbon k t w s) ≤
      (∑ f ∈ G, (L s true f + L s false f)) + 2 * ∑ v ∈ B, b s v := by
    intro s hs
    have hu := layer_le hm hk ht hH hW hG (mem_range.mp hs) true
    have hd := layer_le hm hk ht hH hW hG (mem_range.mp hs) false
    rw [sum_add_distrib]
    dsimp only [L, b]
    omega
  have hsum := sum_le_sum hc
  rw [← mul_sum, sum_add_distrib, ← mul_sum, sum_comm, sum_comm (t := B)] at hsum
  apply hsum.trans
  apply Nat.add_le_add
  · apply sum_le_sum
    intro f _
    have hl := levels_total H W k (base H (K.face f))
    rw [jac_base] at hl
    exact hl
  · have hb := sum_le_sum (s := B) fun v _ ↦ band_total H W k v
    rw [sum_const, smul_eq_mul] at hb
    dsimp only [b]
    omega

end TruthMines.Results.TriangulatedCycle
