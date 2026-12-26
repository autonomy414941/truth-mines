module

public import TruthMines.Results.MahlerExponent.Decode
public import TruthMines.Results.MahlerExponent.Partitions

/-!
# Counting polynomials from a single quadratic loss bound
-/

@[expose] public section

noncomputable section
namespace TruthMines.Results.MahlerExponent
open scoped Classical ComplexConjugate
open Finset PowerSeries Core.NumberTheory.MahlerMeasure.SeriesFilter


open Real

variable {T L : ℝ} {d : ℕ} {p : Polynomial ℤ}

def records (d : ℕ) (T L : ℝ) : Finset (Record d) :=
  let B := parts d (144*T^6*L)
  Icc (-(⌊T⌋₊:ℤ)) (⌊T⌋₊:ℤ) ×ˢ (B ×ˢ B)

theorem record_mem (P : RootData d T p) (hT : 1 ≤ T) (hL : 1 ≤ L) (hd : (d:ℝ) ≤ L)
    (hu : best L d (powers P.z) ≤ 2*T^2*L) :
    record L P ∈ records d T L := by
  have hw := weight_bound hT hL hd hu
  refine mem_product.mpr ⟨mem_Icc.mpr ?_, mem_product.mpr
    ⟨mem_parts.mpr hw, mem_parts.mpr ((weight_mono fun i => residue_le _ _).trans hw)⟩⟩
  have hh : p.leadingCoeff.natAbs ≤ ⌊T⌋₊ := by
    apply Nat.le_floor
    have := P.bounded
    rwa [Complex.norm_intCast, ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast] at this
  change -(⌊T⌋₊:ℤ) ≤ p.leadingCoeff ∧ p.leadingCoeff ≤ (⌊T⌋₊:ℤ)
  omega

theorem records_bound (hT : 1 ≤ T) (hL : 1 ≤ L) (d : ℕ) :
    ((records d T L).card:ℝ) ≤ exp (74*T^3*√L) := by
  let r := T^3*√L
  have ht := zero_lt_one.trans_le hT
  have hl := zero_lt_one.trans_le hL
  have hr : 0 < r := by unfold r; positivity
  have hc : T ≤ r := (le_self_pow₀ hT (by decide : 3 ≠ 0)).trans
    (le_mul_of_one_le_right (by positivity) (one_le_sqrt.mpr hL))
  have hb : ((Icc (-(⌊T⌋₊:ℤ)) (⌊T⌋₊:ℤ)).card:ℝ) ≤ exp (2*r) := by
    have he : (Icc (-(⌊T⌋₊:ℤ)) (⌊T⌋₊:ℤ)).card = 2*⌊T⌋₊+1 := by rw [Int.card_Icc]; omega
    rw [he]
    push_cast
    linarith [Nat.floor_le ht.le, add_one_le_exp (2*r)]
  have he : 144*T^6*L ≤ 144*r^2 := by
    unfold r
    rw [mul_pow, sq_sqrt hl.le]
    ring_nf
    exact le_rfl
  have hp := parts_square hr he d
  simp only [records, card_product, Nat.cast_mul]
  refine (mul_le_mul hb (mul_le_mul hp hp (by positivity) (by positivity))
    (by positivity) (by positivity)).trans_eq ?_
  rw [← exp_add, ← exp_add]
  unfold r
  congr 1; ring

/-- Only the minimum loss for the complete trace is needed to count the family. -/
theorem count_budget (hT : 1 ≤ T) (hL : 1 ≤ L) (hd : (d:ℝ) ≤ L)
    (s : Set (Polynomial ℤ)) (hs : ∀ p ∈ s,
      ∃ P : RootData d T p, best L d (powers P.z) ≤ 2*T^2*L) :
    s.Finite ∧ (s.ncard:ℝ) ≤ exp (74*T^3*√L) := by
  choose P hP using hs
  let f (p : Polynomial ℤ) := if hp : p ∈ s then record L (P p hp) else (0,0,0)
  have hm : Set.MapsTo f s (↑(records d T L)) := by
    intro p hp
    simp only [f, dite_eq_left hp, mem_coe]
    exact record_mem _ hT hL hd (hP p hp)
  have hi : Set.InjOn f s := by
    intro p hp q hq h
    simp only [f, dite_eq_left hp, dite_eq_left hq] at h
    exact recover _ _ hT hL (hP p hp) h
  have hf := (records d T L).finite_toSet
  have hc := Set.ncard_le_ncard_of_injOn f (fun _ hx => hm hx) hi hf
  rw [Set.ncard_coe_finset] at hc
  exact ⟨Set.Finite.of_injOn hm hi hf, (Nat.cast_le.mpr hc).trans (records_bound hT hL d)⟩

end TruthMines.Results.MahlerExponent
