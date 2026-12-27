module

public import TruthMines.Core.MeasureTheory.GaugeTheory.ThermalAxisBound
public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonThermal.Transfer

/-!
# Propagating one box of spatial side twice the time

Each spatial step uses two different choices of time. It rotates the
enlarged side to the last slot for the following step. The input and
output bounds concern ordinary periodic Wilson integrals.

The elementary coordinate convention follows the physical-pressure
argument for spatial side four times the time.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.MeasureTheory.GaugeTheory.WilsonShapeTwo

open WilsonTransfer WilsonThermal
open TruthMines.Core.OperatorTheory.OsterwalderSchrader
open ThermalTransfer

/-- Ordered spatial periods. -/
def axes (a b c : ℕ) : Fin 3 → ℕ := Fin.cons a (Fin.cons b (fun _ : Fin 1 => c))

scoped instance axes_pos (a b c : ℕ) [NeZero a] [NeZero b] [NeZero c] (i : Fin 3) :
    NeZero (axes a b c i) := by
  fin_cases i
  · exact ‹NeZero a›
  · exact ‹NeZero b›
  · exact ‹NeZero c›

section Box

variable (N : ℕ) (β : ℝ) (n a b c : ℕ) [NeZero n] [NeZero a] [NeZero b] [NeZero c]

/-- Rectangular partition function, with time first. -/
def box : ℝ := partitionFunction N (Fin.cons n (axes a b c)) β

/-- The reciprocal purity, without subtracting one. -/
def ratio : ℝ := box N β n a b c ^ 2 / box N β (2*n) a b c

theorem box_pos : 0 < box N β n a b c := partitionFunction_pos _ _ _

theorem ratio_pos : 0 < ratio N β n a b c :=
  div_pos (pow_pos (box_pos _ _ _ _ _ _) 2) (box_pos _ _ _ _ _ _)

theorem to_box {β : ℝ} (hβ : 0 ≤ β) :
    (transfer N (axes a b c) hβ).Z n = box N β n a b c :=
  Z_eq N (axes a b c) hβ n

theorem to_ratio {β : ℝ} (hβ : 0 ≤ β) :
    (transfer N (axes a b c) hβ).defect n = ratio N β n a b c - 1 :=
  defect_eq N (axes a b c) hβ n

theorem switch : box N β a n b c = box N β n a b c := by
  let σ : Equiv.Perm (Fin 4) := Equiv.swap 0 1
  have h : Fin.cons a (axes n b c) = (Fin.cons n (axes a b c)) ∘ σ := by
    funext i
    fin_cases i <;> rfl
  let := instNeZeroCompPerm (Fin.cons n (axes a b c)) σ
  exact (partitionFunction_congr h β).trans (partitionFunction_comp_perm N σ _ β)

theorem cycle : box N β n b c a = box N β n a b c := by
  let σ : Equiv.Perm (Fin 4) := (Equiv.swap 2 3).trans (Equiv.swap 1 2)
  have h : Fin.cons n (axes b c a) = (Fin.cons n (axes a b c)) ∘ σ := by
    funext i
    fin_cases i <;> rfl
  let := instNeZeroCompPerm (Fin.cons n (axes a b c)) σ
  exact (partitionFunction_congr h β).trans (partitionFunction_comp_perm N σ _ β)

end Box

/-- A bound on the whole complement of one undetermined mode. -/
def Dominated (N : ℕ) {β : ℝ} (hβ : 0 ≤ β) (n a b c : ℕ)
    [NeZero a] [NeZero b] [NeZero c] (x : ℝ) : Prop :=
  let T := transfer N (axes a b c) hβ
  ∃ i, 0 < T.value i ∧ T.excitation i n ≤ x

/-- A spatial estimate using a lower bound z for the relative weight
after time growth. All comparisons are polynomial after clearing
the positive denominator of the two-mode bound. -/
def Side (k l : ℕ) (x z y : ℝ) : Prop :=
  0 ≤ y ∧ 0 ≤ z ∧ z^k ≤ x^l ∧ (1+x)^(2*l) ≤ ((1+twoMode y)*(1+z^2))^k

variable {N : ℕ} {β : ℝ} {hβ : 0 ≤ β} {x y z : ℝ}
variable {n a b c m s k l : ℕ} [NeZero n] [NeZero a] [NeZero b] [NeZero c]
  [NeZero m] [NeZero s]

theorem select (hβ : 0 ≤ β) (hx : x < 1)
    (h : ratio N β n a b c ≤ 1+twoMode x) : Dominated N hβ n a b c x := by
  apply (transfer N (axes a b c) hβ).excitation_of_defect (NeZero.pos n) hx
  rw [to_ratio]
  linarith only [h]

omit [NeZero n] in
theorem Dominated.mono (h : Dominated N hβ n a b c x) (hle : x ≤ y) :
    Dominated N hβ n a b c y := by
  obtain ⟨i, hi, hm⟩ := h
  exact ⟨i, hi, hm.trans hle⟩

theorem Dominated.time (h : Dominated N hβ n a b c x) (hk : 0 < k) (hkl : k ≤ l)
    (he : m*k = n*l) (hy : 0 ≤ y) (hu : x^l ≤ y^k) :
    Dominated N hβ m a b c y := by
  let T := transfer N (axes a b c) hβ
  obtain ⟨i, hi, hm⟩ := h
  refine ⟨i, hi, ?_⟩
  apply (pow_le_pow_iff_left₀ (T.excitation_nonneg hi (NeZero.pos m)) hy hk.ne').mp
  exact (T.moment_excitation hi (NeZero.pos n) (NeZero.pos m) hk hkl he).trans
    ((pow_le_pow_left₀ (T.excitation_nonneg hi (NeZero.pos n)) hm l).trans hu)

theorem time (hβ : 0 ≤ β) (hk : 0 < k) (hkl : k ≤ l) (he : m*k = n*l)
    (hx : 0 < x) (hx' : x ≤ 1/4) (hy : 0 ≤ y) (hy' : y ≤ 1) (hu : x^l ≤ y^k)
    (h : ratio N β n a b c ≤ 1+twoMode x) : ratio N β m a b c ≤ 1+twoMode y := by
  let T := transfer N (axes a b c) hβ
  have hd : T.defect n ≤ twoMode x := by
    rw [to_ratio]
    linarith only [h]
  obtain ⟨r, hr, heq, ht, _⟩ := T.axis_bound (NeZero.pos n) (NeZero.pos m) hk hkl he hx hx' hd
  have hr' := (pow_le_pow_iff_left₀ hr hy hk.ne').mp (heq.trans_le hu)
  have h' := ht.trans (twoMode_mono hr hr' hy')
  rw [to_ratio] at h'
  linarith only [h']

/-- The spatial numerator is compared along its varying axis. The
denominator becomes a moment for the old transfer with spatial side 2n. -/
theorem rotate_bound (N : ℕ) (hβ : 0 ≤ β) (b c : ℕ) [NeZero b] [NeZero c]
    (hk : 0 < k) (hkl : k ≤ l) (he : s*k = 2*n*l) :
    ratio N β n b c s ^ k ≤ (transfer N (axes (2*n) b c) hβ).Z n ^ (2*l) /
      (transfer N (axes (2*n) b c) hβ).Z s ^ k := by
  have ht := (transfer N (axes n b c) hβ).moment_Z
    (NeZero.pos (2*n)) (NeZero.pos s) hk hkl he
  rw [to_box, to_box, switch N β n s, switch N β n (2*n)] at ht
  rw [ratio, cycle N β n s, cycle N β (2*n) s, ← switch N β (2*n) s, to_box, to_box,
    div_pow, div_le_div_iff_of_pos_right (pow_pos (box_pos _ _ _ _ _ _) k)]
  simpa only [← pow_mul, Nat.mul_comm k 2, Nat.mul_comm l 2] using
    pow_le_pow_left₀ (pow_pos (box_pos N β n s b c) k).le ht 2

theorem side (hβ : 0 ≤ β) (hk : 0 < k) (hkl : k ≤ l) (he : m*k = n*l)
    (hx : 0 < x) (hx' : x ≤ 1/4) (hs : Side k l x z y)
    (h : ratio N β n (2*n) b c ≤ 1+twoMode x) :
    ratio N β n b c (2*m) ≤ 1+twoMode y := by
  let T := transfer N (axes (2*n) b c) hβ
  have hd : T.defect n ≤ twoMode x := by
    rw [to_ratio]
    linarith only [h]
  obtain ⟨r, hr, heq, _, ht⟩ := T.axis_bound (NeZero.pos n) (NeZero.pos m) hk hkl he hx hx' hd
  obtain ⟨hy, hz, hz', hs⟩ := hs
  have hzr := (pow_le_pow_iff_left₀ hz hr hk.ne').mp (hz'.trans_eq heq.symm)
  have hrk := pow_le_pow_left₀ (show 0 ≤ 1+z^2 by positivity)
    (add_le_add (le_refl 1) (pow_le_pow_left₀ hz hzr 2)) k
  have hp := add_nonneg zero_le_one (twoMode_nonneg hy)
  rw [mul_pow] at hs
  apply (pow_le_pow_iff_left₀ (ratio_pos _ _ _ _ _ _).le hp hk.ne').mp
  refine (rotate_bound N hβ b c hk hkl (by rw [Nat.mul_assoc, he, Nat.mul_assoc])).trans ?_
  rw [div_le_iff₀ (pow_pos (T.pos (2*m) (NeZero.pos _)) _)]
  apply le_of_mul_le_mul_right _ (show 0 < (1+r^2)^k by positivity)
  refine ht.trans ?_
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right (hs.trans (mul_le_mul_of_nonneg_left hrk (pow_nonneg hp _)))
    (pow_pos (T.pos _ (NeZero.pos _)) _).le

end TruthMines.Core.MeasureTheory.GaugeTheory.WilsonShapeTwo
