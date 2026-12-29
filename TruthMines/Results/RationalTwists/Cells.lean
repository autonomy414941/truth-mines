module

public import TruthMines.Results.RationalTwists.Grid
public import TruthMines.Results.RationalTwists.Realize
public import TruthMines.Results.IntegralTwists.Strips

/-!
# Separated points on rational cones

Record b and the two grid intervals of side L containing a and c.
At each b the curve bound costs O(H/L) possible pairs of intervals.
-/

@[expose] public section

open Filter Polynomial Real Finset TruthMines.Core.NumberTheory.PowerFree
open scoped Classical Topology

noncomputable section

namespace RationalTwists

open IntegralTwists (box mem_box card_box)

def square (H : ℝ) := box H ×ˢ box H

lemma mem_square {H : ℝ} {p : Point} : p ∈ square H ↔ ht p ≤ H := by
  rw [square,mem_product,mem_box,mem_box,ht,max_le_iff]

lemma box_bound {H : ℝ} (h : 1 ≤ H) : (#(box H) : ℝ) ≤ 3*H := by
  linarith [card_box (by linarith : 0 ≤ H)]

lemma square_bound {H : ℝ} (h : 1 ≤ H) : (#(square H) : ℝ) ≤ 9 * H^2 := by
  rw [square,card_product,Nat.cast_mul]
  have hb := box_bound h
  exact (mul_le_mul hb hb (by positivity) (by linarith)).trans_eq (by ring)

def bucket (L : ℝ) (a : ℤ) := ⌊(a : ℝ)/L⌋

def code (L : ℝ) (c : Point → ℤ) (p : Point) : ℤ × Point :=
  (p.2,bucket L p.1,bucket L (c p))

lemma same_bucket {u v : ℤ} {L : ℝ} (hl : 0 < L) (h : bucket L v = bucket L u) :
    v-u ∈ box L := by
  have hh : (v : ℝ) ∈ slot L (bucket L u) := by rw [← h]; exact slot_floor hl
  rw [mem_box,Int.cast_sub]
  exact slot_diff hh (slot_floor hl)

lemma mem_bucket {a : ℤ} {L H : ℝ} (hl : 0 < L) (ha : |(a : ℝ)| ≤ H) :
    bucket L a ∈ box (H/L+1) := by
  have h := (div_le_div_of_nonneg_right ha hl.le)
  rw [← abs_of_pos hl,← abs_div,abs_of_pos hl] at h
  rw [bucket,mem_box,abs_le]
  have ht := abs_le.mp h
  constructor <;> linarith [Int.floor_le ((a : ℝ)/L),Int.lt_floor_add_one ((a : ℝ)/L)]

private lemma rescaled {a b : ℤ} {L : ℝ} (hl : 0 < L) (hb : 0 < b) :
    (a : ℝ) / b ∈ slot (L / b) (bucket L a) := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have he : (a : ℝ)/b / (L/b) = (a : ℝ) / L := by field_simp
  have hx := slot_floor (x := (a : ℝ)/b) (show 0 < L/b by positivity)
  rwa [he] at hx

lemma code_count (P : Plane) (hP : P ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ H L : ℝ, 1 ≤ L → L ≤ H →
      ∀ (c : Point → ℤ) (s : Finset Point),
      (∀ p ∈ s, 0 < p.2 ∧ ht p ≤ H ∧ |(c p : ℝ)| ≤ H ∧ onCurve P p (c p)) →
      (#(s.image (code L c)) : ℝ) ≤ C * H^2 / L := by
  obtain ⟨K,hK⟩ := grid_bound _ (realCurve_ne hP)
  refine ⟨18*((K : ℝ)+1),by positivity,?_⟩
  intro H L hL hh c s hs
  have hl := zero_lt_one.trans_le hL
  have hp := hl.trans_le hh
  have h1 := (one_le_div hl).mpr hh
  let r := box (H/L+1)
  let pool (b : ℤ) := if 0 < b then touched (realCurve P) r (L/b) else ∅
  have hi : s.image (code L c) ⊆ (box H).biUnion fun b => {b} ×ˢ pool b := by
    intro w hw
    obtain ⟨p,hp',rfl⟩ := mem_image.mp hw
    obtain ⟨hb,hht,hc,hz⟩ := hs p hp'
    have hb' : (0 : ℝ) < p.2 := by exact_mod_cast hb
    obtain ⟨ha,hb''⟩ := max_le_iff.mp hht
    refine mem_biUnion.mpr ⟨p.2,mem_box.mpr hb'',mem_product.mpr ⟨mem_singleton_self _,?_⟩⟩
    rw [show pool p.2 = _ from ite_eq_left hb]
    have he := real_eval P (ratio p) (normCoord p (c p))
    rw [hz,Rat.cast_zero,ratio,normCoord,Rat.cast_div,Rat.cast_div,
      Rat.cast_intCast,Rat.cast_intCast,Rat.cast_intCast] at he
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_bucket hl ha,mem_bucket hl hc⟩,
      (p.1 : ℝ)/p.2,rescaled hl hb,(c p : ℝ)/p.2,rescaled hl hb,he⟩
  have ht : #(s.image (code L c)) ≤ #(box H) * (K * #r) := by
    apply (card_le_card hi).trans
    apply card_biUnion_le.trans
    rw [← smul_eq_mul,← sum_const]
    apply sum_le_sum
    intro b _
    rw [card_product,card_singleton,one_mul]
    unfold pool
    split
    · exact hK _ _ (by positivity)
    · simp
  have hr : (#r : ℝ) ≤ 6*(H/L) := by
    have hu := box_bound (by linarith : 1 ≤ H/L+1)
    unfold r
    linarith
  apply (Nat.cast_le (α := ℝ) |>.mpr ht).trans
  rw [Nat.cast_mul,Nat.cast_mul]
  have hu : (K : ℝ) ≤ K+1 := by linarith
  apply (mul_le_mul (box_bound (hL.trans hh)) (mul_le_mul hu hr (by positivity)
    (by positivity)) (by positivity) (by positivity)).trans_eq
  ring

end RationalTwists
