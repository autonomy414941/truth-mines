module

public import TruthMines.Results.IntegralTwists.Distribution
public import TruthMines.Core.NumberTheory.PowerFree.BelyiDivisors

/-!
# Size and positivity of the distribution of extraction factors

There is no local obstruction to having a positive leading constant.
If every fixed extraction had density zero, the total discrepancy
would have to account for every nonzero value of F.
-/

@[expose] public section

open Filter Polynomial Real Finset TruthMines.Core.NumberTheory.PowerFree
open scoped Classical Topology

noncomputable section

namespace IntegralTwists

variable {F : ℤ[X]} {k y : ℕ}

lemma extracted_le_actual (F : ℤ[X]) (k N y : ℕ) :
    (extracted F k N y : ℝ) ≤ actual F k N y := by
  rw [extracted, ← sum_boole]
  apply sum_le_sum
  intro i _
  split
  · rename_i h
    rw [hit, ite_eq_left (And.intro h.1 h.2.1)]
  · exact hit_nonneg ..

private lemma sublinear (hk : 2 ≤ k) {a b c : ℝ} (hb : 0 ≤ b)
    (h : ∀ N : ℕ, 1 ≤ N → N*a ≤ b + c*(N : ℝ)^(1/(k : ℝ)+1/4)) : a ≤ 0 := by
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  let t := 1/(k : ℝ)+1/4
  have ht : 0 ≤ t := by unfold t; positivity
  have ht' : 0 < 1-t := by
    have := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hk'
    unfold t; linarith
  have hu := ((tendsto_rpow_neg_atTop ht').comp tendsto_natCast_atTop_atTop).const_mul (b+c)
  rw [mul_zero] at hu
  apply ge_of_tendsto hu
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hp : (1 : ℝ) ≤ N := by exact_mod_cast hN
  change a ≤ (b+c)*(N : ℝ)^(-(1-t))
  rw [neg_sub, rpow_sub (zero_lt_one.trans_le hp), rpow_one, ← mul_div_assoc,
    le_div_iff₀ (zero_lt_one.trans_le hp), mul_comm a, add_mul]
  exact (h N hN).trans (add_le_add (le_mul_of_one_le_right hb (one_le_rpow hp ht)) le_rfl)

lemma mass_bounds (hF : Simple F) (hk : 2 ≤ k) (hy : 0 < y) :
    0 ≤ mass F k y ∧ mass F k y ≤ frequency F k y := by
  obtain ⟨C,_,hb⟩ := extraction_error hF.ne_zero (power_divisors hF) hk
    (by norm_num : (0 : ℝ) < 1/4)
  have he (N : ℕ) (hN : 1 ≤ N) :
      |(extracted F k N y : ℝ) - N * mass F k y| ≤ C * (N : ℝ)^(1/(k : ℝ)+1/4) := by
    simpa using hb N hN {y} (by simpa) (fun _ => N) (fun _ _ => le_rfl)
  constructor
  · apply neg_nonpos.mp
    apply sublinear hk (a := -mass F k y) (c := C) (le_refl 0)
    intro N hN
    linarith [(abs_sub_le_iff.mp (he N hN)).1, Nat.cast_nonneg (α := ℝ) (extracted F k N y)]
  · apply sub_nonpos.mp
    apply sublinear hk (b := rho F (y^k) + F.natDegree) (c := C)
      (add_nonneg (rho_nonneg ..) (by positivity))
    intro N hN
    have ha := (abs_sub_le_iff.mp (small_error hF.ne_zero k N hy)).1
    linarith [extracted_le_actual F k N y, (abs_sub_le_iff.mp (he N hN)).2]

lemma mass_le_one (hF : Simple F) (hk : 2 ≤ k) (hy : 0 < y) : mass F k y ≤ 1 := by
  apply (mass_bounds hF hk hy).2.trans
  rw [frequency, div_le_one (by positivity), rho_eq_card, ← Nat.cast_pow]
  exact Nat.cast_le.mpr ((card_filter_le ..).trans_eq (card_range _))

private lemma cover (F : ℤ[X]) (hk : 2 ≤ k) (N : ℕ) :
    ∃ Y : Finset ℕ, (∀ y ∈ Y, 0 < y) ∧ actual F k N 1 ≤ ∑ y ∈ Y, (extracted F k N y : ℝ) := by
  let Y := (range N).biUnion fun i => Icc 1 (value F i)
  refine ⟨Y,fun y h => ?_,?_⟩
  · obtain ⟨_,_,h⟩ := mem_biUnion.mp h
    exact (mem_Icc.mp h).1
  simp only [extracted, ← sum_boole]
  rw [sum_comm]
  apply sum_le_sum
  intro i hi
  by_cases hv : value F i = 0
  · simp [hit, hv, Exact]
  obtain ⟨y,hy,h⟩ := exists_exact hv (show k ≠ 0 by omega)
  have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hv)
    ((dvd_pow_self _ (show k ≠ 0 by omega)).trans h.2.1)
  have hm : y ∈ Y := mem_biUnion.mpr ⟨i,hi,mem_Icc.mpr ⟨hy,hle⟩⟩
  apply le_trans _ (single_le_sum (f := fun m => if Exact k m (value F i) then (1:ℝ) else 0)
    (fun _ _ => by split <;> norm_num) hm)
  simp [hit,h,hv]

theorem some_mass_pos (hF : Simple F) (hk : 2 ≤ k) : ∃ y : ℕ, 0 < y ∧ 0 < mass F k y := by
  by_contra! h
  obtain ⟨C,_,hb⟩ := extraction_error hF.ne_zero (power_divisors hF) hk
    (by norm_num : (0 : ℝ) < 1/4)
  apply not_le_of_gt (one_pos (α := ℝ))
  apply sublinear hk (b := rho F (1^k) + F.natDegree) (c := C)
    (add_nonneg (rho_nonneg ..) (by positivity))
  intro N hN
  obtain ⟨Y,hy,hu⟩ := cover F hk N
  have ha := (abs_sub_le_iff.mp (small_error hF.ne_zero k N (show 0 < 1 by decide))).2
  rw [frequency_one] at ha
  have he := hb N hN Y hy (fun _ => N) (fun _ _ => le_rfl)
  have hc : actual F k N 1 ≤ C * (N : ℝ)^(1/(k : ℝ)+1/4) := by
    apply hu.trans
    apply le_trans _ he
    apply sum_le_sum
    intro y h'
    apply le_trans _ (le_abs_self _)
    linarith [mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℝ) N) (h y (hy y h'))]
  linarith

lemma mass_zero (F : ℤ[X]) (hk : 2 ≤ k) : mass F k 0 = 0 := by
  have h0 : k ≠ 0 := by omega
  simp [mass,frequency,zero_pow h0]

/-- Every moment strictly below k−1 is finite. -/
theorem mass_moment (hF : Simple F) (hk : 2 ≤ k) {t : ℝ} (ht : t < (k : ℝ)-1) :
    Summable (fun y : ℕ => (y : ℝ)^t * mass F k y) := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
  have hd : 0 < (l : ℝ)-t := by push_cast at ht; linarith
  have hs := summable_residues hF.ne_zero (power_divisors hF)
    (show 1 ≤ l by omega) hd
  apply Summable.of_nonneg_of_le _ _ hs
  · intro y
    rcases Nat.eq_zero_or_pos y with rfl | hy
    · simp [mass_zero F hk]
    exact mul_nonneg (by positivity) (mass_bounds hF hk hy).1
  intro y
  rcases Nat.eq_zero_or_pos y with rfl | hy
  · rw [mass_zero F hk, mul_zero]; exact mul_nonneg (rho_nonneg ..) (by positivity)
  have hp := Nat.cast_pos (α := ℝ) |>.mpr hy
  apply (mul_le_mul_of_nonneg_left (mass_bounds hF hk hy).2 (by positivity : 0 ≤ (y : ℝ)^t)).trans_eq
  rw [frequency, div_eq_mul_inv, ← rpow_natCast, ← rpow_neg hp.le,
    show -(1+((l : ℝ)-t)) = t + -(((l+1 : ℕ) : ℝ)) by push_cast; ring, rpow_add hp]
  ring

end IntegralTwists
