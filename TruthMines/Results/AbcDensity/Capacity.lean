module

public import TruthMines.Results.AbcDensity.Selection

/-!
# Size conditions for the three moduli

The loss in lattice density is bounded by the product of the three
radicals with a fixed factor for the three auxiliary primes.
-/

@[expose] public section

open Filter Real Finset TruthMines.Core.NumberTheory.AbcCounting TruthMines.Core.NumberTheory

noncomputable section

namespace TruthMines.Results.AbcDensity

variable {P : Finset ℕ} {a b c X W Z C ε : ℝ} {w v u d e f : ℕ}

def factor : ℝ := 107^6

lemma factor_pos : 0 < factor := by unfold factor; positivity

def mainTerm (a b c X : ℝ) := X^(a+b+c-1) / (1280 * factor)

lemma mainTerm_pos (a b c : ℝ) {X : ℝ} (hx : 0 < X) : 0 < mainTerm a b c X := by
  have := factor_pos
  unfold mainTerm
  positivity

structure Capacity (a b c X W Z ε C : ℝ) : Prop where
  x : 1 ≤ X
  z : 1 ≤ Z
  w : 0 < W
  pos : 0 < C
  lower : Lower ε C
  first : 16 * Z * (107^2 * X^(1-a) * W) ≤ X
  second : 16 * Z * (107^2 * X^(1-b) * W) ≤ X
  third : 16 * Z * (107^2 * X^(1-c) * W) ≤ X
  area : 8 * (factor * X^(3-(a+b+c)) * W^3) ≤ X^2
  cost : 1024 * C * Z^2 * X^ε * (107^3 * W^3) * (factor * X^(3-(a+b+c)) * W^3) ≤ X^2

lemma Prescription.cap {q : ℕ} (h : Prescription P q w (X^(1-a)) d) (hx : 0 < X)
    (hq : q ≤ 107) : (d:ℝ) ≤ 107^2 * X^(1-a) * ABC.radical w := by
  apply h.upper.trans
  have : (q:ℝ) ≤ 107 := by exact_mod_cast hq
  gcongr

lemma Prescription.entry {q : ℕ} (h : Prescription P q w (X^(1-a)) d) (hx : 0 < X)
    (hq : q ≤ 107) (hw : (ABC.radical w:ℝ) ≤ W) (hz : 0 ≤ Z)
    (hc : 16 * Z * (107^2 * X^(1-a) * W) ≤ X) : 16 * Z * d ≤ X := by
  apply le_trans _ hc
  exact mul_le_mul_of_nonneg_left
    ((h.cap hx hq).trans (mul_le_mul_of_nonneg_left hw (by positivity))) (by positivity)

variable {M : Level}

structure Prepared (M : Level) (P : Finset ℕ) (a b c X : ℝ) (w v u : ℕ) : Prop where
  left : Prescription P 101 w (X^(1-a)) M.a
  middle : Prescription P 103 v (X^(1-b)) M.b
  right : Prescription P 107 u (X^(1-c)) M.c

lemma Prepared.index_bound (h : Prepared M P a b c X w v u) (hx : 0 < X) :
    (M.index:ℝ) ≤ factor * X^(3-(a+b+c)) *
      ((ABC.radical w:ℝ)*ABC.radical v*ABC.radical u) := by
  have hd := h.left.cap hx (by decide)
  have he := h.middle.cap hx (by decide)
  have hf := h.right.cap hx le_rfl
  rw [Level.index,Nat.cast_mul,Nat.cast_mul]
  refine (mul_le_mul (mul_le_mul hd he (by positivity) (by positivity)) hf
    (by positivity) (by positivity)).trans_eq ?_
  rw [show (3:ℝ)-(a+b+c) = (1-a)+(1-b)+(1-c) by ring,rpow_add hx,rpow_add hx]
  unfold factor
  ring

lemma Prepared.main (h : Prepared M P a b c X w v u) (hx : 0 < X)
    {s : Finset Signed} (hs : X^2 ≤ 1280 * (M.index:ℝ) * s.card) :
    mainTerm a b c X ≤ (ABC.radical w:ℝ)*ABC.radical v*ABC.radical u * #s := by
  have := factor_pos
  unfold mainTerm
  rw [div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (rpow_pos_of_pos hx (3-(a+b+c)))
  rw [← rpow_add hx,show (3:ℝ)-(a+b+c)+(a+b+c-1) = 2 by ring,rpow_two]
  exact hs.trans ((mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (h.index_bound hx) (by norm_num : (0:ℝ) ≤ 1280))
    (Nat.cast_nonneg _)).trans_eq (by ring))

lemma Prepared.room (h : Prepared M P a b c X w v u) (hc : Capacity a b c X W Z ε C)
    (hw : (ABC.radical w:ℝ) ≤ W) (hv : (ABC.radical v:ℝ) ≤ W)
    (hu : (ABC.radical u:ℝ) ≤ W) : M.Room X Z ε C := by
  have hx := zero_lt_one.trans_le hc.x
  have hz := zero_le_one.trans hc.z
  have hp := factor_pos
  have hW := hc.w
  have hC := hc.pos
  have hi : (M.index:ℝ) ≤ factor * X^(3-(a+b+c)) * W^3 := by
    refine (h.index_bound hx).trans ?_
    rw [pow_succ,sq]
    gcongr
  have hr : (M.radical:ℝ) ≤ 107^3 * W^3 := by
    simp only [Level.radical,h.left.radical,h.middle.radical,h.right.radical,
      Nat.cast_mul,Nat.cast_ofNat]
    calc
      _ ≤ 107 * W * (107 * W) * (107 * W) := by gcongr <;> norm_num
      _ = _ := by ring
  exact ⟨h.left.entry hx (by decide) hw hz hc.first,
    h.middle.entry hx (by decide) hv hz hc.second,
    h.right.entry hx le_rfl hu hz hc.third,le_trans (by gcongr) hc.area,
    le_trans (by gcongr) hc.cost⟩

end TruthMines.Results.AbcDensity
