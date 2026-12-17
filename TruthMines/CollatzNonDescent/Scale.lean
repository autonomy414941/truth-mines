module

public import TruthMines.CollatzNonDescent.Bounds

/-!
# Choosing the second window

For k = 2000n the first split is after 1014n steps.
Once slices with at least 0.64k odd steps have been counted directly,
the second window can be chosen as a function of the odd count alone.
Its length is at most 1015n.
-/

@[expose] public section

noncomputable section

namespace TruthMines.CollatzNonDescent

open Finset Real Filter

theorem small_log (ε D : ℝ) (he : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, log (2*(k:ℝ)) + D ≤ ε*k := by
  have ht : Tendsto (fun n : ℕ ↦ (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 1,
    ht.eventually (isLittleO_log_id_atTop.bound (half_pos he)),
    ht.eventually (eventually_ge_atTop ((log 2+D)/(ε/2)))] with k hk h₀ h₁
  have hp : (0:ℝ) < k := by exact_mod_cast hk
  rw [Real.norm_eq_abs,Real.norm_eq_abs,id,abs_of_pos hp] at h₀
  rw [log_mul (by norm_num) hp.ne']
  linarith only [(div_le_iff₀ (half_pos he)).mp h₁, (le_abs_self _).trans h₀]

private theorem room {r b c a j : ℕ}
    (hu : 1.58497*((a:ℝ)+j) - r + 0.00003*((r:ℝ)+b) ≤ (c:ℝ)) :
    ((a:ℝ)+j)*log 3 + 0.00002*((r:ℝ)+b) ≤ ((r:ℝ)+c)*log 2 := by
  have hx : log 3 ≤ 1.58497*log 2 := by linarith [log_two_gt_d9,log_three_lt_d9]
  have hy : 0.00002 ≤ 0.00003*log 2 := by linarith [log_two_gt_d9]
  linarith only [mul_le_mul_of_nonneg_left hx (show 0 ≤ (a:ℝ)+j by positivity),
    mul_le_mul_of_nonneg_left hy (show 0 ≤ (r:ℝ)+b by positivity),
    mul_le_mul_of_nonneg_right hu (log_nonneg (by norm_num : (1:ℝ) ≤ 2))]

private theorem choose_length {r b m a j : ℕ}
    (hsize : 100000 ≤ r+b) (hratio : 1000*r = 507*(r+b)) (hm : 2000*m = 1015*(r+b))
    (hl : 0.63092*((r:ℝ)+b) - 1 ≤ (a:ℝ)+j)
    (hu : (a:ℝ)+j ≤ 0.64*((r:ℝ)+b)) :
    ∃ c : ℕ, 2 ≤ c ∧ c ≤ m ∧
      ((a:ℝ)+j)*log 3 + 0.00002*((r:ℝ)+b) ≤ ((r:ℝ)+c)*log 2 ∧
      (c:ℝ) ≤ 1.58497*((a:ℝ)+j) - r + 0.00003*((r:ℝ)+b) + 1 := by
  have h₀ : (100000:ℝ) ≤ (r:ℝ)+b := by exact_mod_cast hsize
  have h₁ : (1000:ℝ)*r = 507*((r:ℝ)+b) := by exact_mod_cast hratio
  have h₂ : (2000:ℝ)*m = 1015*((r:ℝ)+b) := by exact_mod_cast hm
  let L := 1.58497*((a:ℝ)+j) - r + 0.00003*((r:ℝ)+b)
  have hlo : 2 ≤ L := by unfold L; linarith
  have hhi : L ≤ (m:ℝ) := by unfold L; linarith
  exact ⟨⌈L⌉₊,by exact_mod_cast hlo.trans (Nat.le_ceil L),Nat.ceil_le.mpr hhi,
    room (Nat.le_ceil L),(Nat.ceil_lt_add_one (by linarith : 0 ≤ L)).le⟩

private theorem scale_constraints (D : ℝ) :
    ∀ᶠ n : ℕ in atTop,
      100000 ≤ 1014*n+986*n ∧
      2*(1014*n+986*n) < 2^(1014*n) ∧
      log (3*((1014:ℝ)*n+1)) ≤ 0.00002*(2000*n) ∧
      2*log (2*((2000:ℝ)*n)) + D ≤ 0.00001*(2000*n) := by
  have ht : Tendsto (fun n : ℕ ↦ 2000*n) atTop atTop :=
    tendsto_atTop_mono (f := id) (fun n ↦ by change n ≤ 2000*n; omega) tendsto_id
  filter_upwards [eventually_ge_atTop 100,
    ht.eventually (small_log 0.000005 (|D|+log 3) (by norm_num))] with n hn h
  have hn' : 100 ≤ (n:ℝ) := by exact_mod_cast hn
  change log (2*((2000*n:ℕ):ℝ)) + (|D|+log 3) ≤ 0.000005*((2000*n:ℕ):ℝ) at h
  push_cast at h
  refine ⟨by omega,?_,?_,?_⟩
  · have hh : log (2*((2000:ℝ)*n)) < log ((2:ℝ)^(1014*n)) := by
      rw [log_pow]
      push_cast
      linarith [abs_nonneg D,log_three_gt_d9,
        mul_le_mul_of_nonneg_left log_two_gt_d9.le (Nat.cast_nonneg (α := ℝ) n)]
    have he := (log_lt_log_iff (by positivity) (by positivity)).mp hh
    rw [show 1014*n+986*n = 2000*n by omega]
    exact_mod_cast he
  · have hh : 3*((1014:ℝ)*n+1) ≤ 3*(2*(2000*n)) := by linarith
    have hu := log_le_log (by positivity) hh
    rw [log_mul (y := 2*(2000*(n:ℝ))) (by norm_num : (3:ℝ) ≠ 0) (by positivity)] at hu
    linarith [abs_nonneg D]
  · linarith [le_abs_self D,abs_nonneg D,log_three_gt_d9]

/-- Every pair of odd counts obeys the bound, uniformly in the choice
of the set of starts realizing those counts. -/
theorem slices :
    ∀ᶠ n : ℕ in atTop, ∀ a j : ℕ, ∀ S : Finset ℕ,
      Slice (1014*n) (986*n) (1015*n) a j S →
        (S.card : ℝ) ≤ exp (0.6536*(2000*n)) := by
  obtain ⟨D,hD⟩ := rigid_windows
  filter_upwards [scale_constraints D] with n hn
  obtain ⟨hsize,hsep,hlog,hslack⟩ := hn
  intro a j S s
  rcases S.eq_empty_or_nonempty with rfl|hs
  · simpa using (exp_pos (0.6536*((2000:ℝ)*n))).le
  apply (log_le_iff_le_exp (Nat.cast_pos.mpr (card_pos.mpr hs))).mp
  have he : ((1014*n:ℕ):ℝ)+((986*n:ℕ):ℝ) = 2000*n := by push_cast; ring
  have he' : ((1014*n:ℕ):ℝ) = 1014*n := by push_cast; rfl
  rw [← he] at hlog hslack ⊢
  rw [← he'] at hlog
  rcases le_total (0.64*(((1014*n:ℕ):ℝ)+((986*n:ℕ):ℝ))) ((a:ℝ)+j) with ht|ht
  · linarith only [s.single hs,ht,Nat.cast_nonneg (α := ℝ) (1014*n),
      Nat.cast_nonneg (α := ℝ) (986*n)]
  have hp : 0 < 1014*n+986*n := by omega
  obtain ⟨c,hc,hc',hv,hu⟩ := choose_length (m := 1015*n) hsize (by omega) (by omega)
    (s.growth hs hp) ht
  have hg : ((a:ℝ)+j)*log 3 ≤ (((1014*n:ℕ):ℝ)+c)*log 2 :=
    (le_add_of_nonneg_right (by positivity)).trans hv
  refine (s.shorter hc').estimate hs hsize (by omega) hlog hg hu
    (hD _ _ _ _ hp hsep hc ?_ ?_)
  · obtain ⟨x,hx⟩ := hs
    rw [← s.total hx]
    exact count_le _ _
  · rw [Nat.cast_add]
    linarith only [hv,hslack]

end TruthMines.CollatzNonDescent
