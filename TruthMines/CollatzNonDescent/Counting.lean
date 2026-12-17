module

public import TruthMines.CollatzNonDescent.Scale
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Counting starts with long stopping times

Group starts by their binary length (in blocks of 2000) and the two
odd counts. The horizon in the statement belongs to each individual
start. The number of groups grows only polynomially in log X.
-/

@[expose] public section

noncomputable section

namespace TruthMines.CollatzNonDescent

open Finset Real Filter
open scoped Classical

/-- Positive starts through X which never fall below themselves in the
first ⌊377 ⌊log₂ x⌋ / 250⌋ shortcut steps. -/
def longStarts (X : ℕ) : Finset ℕ :=
  (Icc 1 X).filter fun x ↦ ∀ i : ℕ, 250*i ≤ 377*Nat.log 2 x → x ≤ T^[i] x

private def level (x : ℕ) := Nat.log 2 x / 2000 + 1

private def width (X : ℕ) := 2000 * level X

private def tag (x : ℕ) :=
  (level x, count (1014*level x) x, count (986*level x) (T^[1014*level x] x))

private theorem width_limit : Tendsto width atTop atTop := by
  apply tendsto_atTop.mpr
  intro b
  filter_upwards [eventually_ge_atTop (2^b)] with X hX
  have hh := Nat.log_mono_right (b := 2) hX
  rw [Nat.log_pow (by decide : 1 < 2)] at hh
  unfold width level
  omega

private theorem level_upper (x : ℕ) : x < 2^(2000*level x) := by
  exact (Nat.lt_pow_succ_log_self (by decide : 1 < 2) x).trans_le
    (Nat.pow_le_pow_right (by decide) (by unfold level; omega))

private theorem level_lower {x n : ℕ} (hx : 0 < x) (hl : level x = n) (hn : 4000 ≤ n) :
    1014*n+986*n+1015*n ≤ x := by
  have he : 2000*n - 2000 ≤ Nat.log 2 x := by unfold level at hl; omega
  have ha := Nat.lt_two_pow_self (n := 2000*n-2002)
  calc
    _ ≤ 4*(2000*n-2002) := by omega
    _ ≤ 4*2^(2000*n-2002) := Nat.mul_le_mul_left 4 ha.le
    _ ≤ 2^Nat.log 2 x := by
      rw [show (4:ℕ) = 2^2 by decide,← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ x := Nat.pow_log_le_self _ hx.ne'

private theorem tag_slice {X n a j : ℕ} (hn : 4000 ≤ n) :
    Slice (1014*n) (986*n) (1015*n) a j ((longStarts X).filter fun x ↦ tag x = (n,a,j)) := by
  let S := (longStarts X).filter fun x ↦ tag x = (n,a,j)
  have he (x : ℕ) (hx : x ∈ S) :
      level x = n ∧ count (1014*n) x = a ∧ count (986*n) (T^[1014*n] x) = j := by
    have hh := (mem_filter.mp hx).2
    simp only [tag,Prod.mk.injEq] at hh
    exact ⟨hh.1,by simpa only [hh.1] using hh.2⟩
  refine ⟨?_,?_,?_,fun x hx ↦ (he x hx).2.1,fun x hx ↦ (he x hx).2.2⟩
  · intro x hx
    rw [show 1014*n+986*n = 2000*n by omega,← (he x hx).1]
    exact level_upper x
  · intro x hx
    have hp := (mem_Icc.mp (mem_filter.mp (mem_filter.mp hx).1).1).1
    exact level_lower hp (he x hx).1 hn
  · intro x hx i hi
    have hl := (he x hx).1
    unfold level at hl
    exact (mem_filter.mp (mem_filter.mp hx).1).2 i (by omega)

private theorem fiber_bound :
    ∀ᶠ X : ℕ in atTop, ∀ p : ℕ × ℕ × ℕ,
      (((longStarts X).filter fun x ↦ tag x = p).card : ℝ) ≤ exp (0.6536*width X) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp slices
  let L := max N 4000
  filter_upwards [width_limit.eventually (eventually_ge_atTop (4000*L))] with X hw
  rintro ⟨n,a,j⟩
  let S := (longStarts X).filter fun x ↦ tag x = (n,a,j)
  change (S.card : ℝ) ≤ _
  rcases S.eq_empty_or_nonempty with h|h
  · rw [h,card_empty,Nat.cast_zero]; exact (exp_pos _).le
  have ht (x : ℕ) (hx : x ∈ S) : level x = n :=
    congrArg Prod.fst (mem_filter.mp hx).2
  rcases le_total L n with hn|hn
  · obtain ⟨x,hx⟩ := h
    have hx' := (mem_Icc.mp (mem_filter.mp (mem_filter.mp hx).1).1).2
    have hm := Nat.log_mono_right (b := 2) hx'
    have hxn := ht x hx
    have hk : 2000*n ≤ width X := by unfold width level; unfold level at hxn; omega
    have hk' : (2000:ℝ)*n ≤ width X := by exact_mod_cast hk
    exact (hN n ((le_max_left ..).trans hn) a j S
      (tag_slice ((le_max_right ..).trans hn))).trans (exp_le_exp.mpr (by gcongr))
  · have hs : S ⊆ range (2^(2000*L)) := by
      intro x hx
      apply mem_range.mpr
      refine (level_upper x).trans_le (Nat.pow_le_pow_right (by decide) ?_)
      rw [ht x hx]
      omega
    have hc : S.card ≤ 2^(2000*L) := (card_le_card hs).trans_eq (card_range _)
    have hw' : 4000*(L:ℝ) ≤ width X := by exact_mod_cast hw
    refine le_trans (show (S.card : ℝ) ≤ 2^(2000*L) by exact_mod_cast hc)
      ((log_le_iff_le_exp (by positivity)).mp ?_)
    rw [log_pow]
    push_cast
    linarith only [hw',Nat.cast_nonneg (α := ℝ) L,
      mul_le_mul_of_nonneg_left log_two_lt_d9.le (Nat.cast_nonneg (α := ℝ) L)]

private theorem count_bound :
    ∀ᶠ X : ℕ in atTop, ((longStarts X).card : ℝ) ≤
      ((width X:ℝ)+1)^3 * exp (0.6536*width X) := by
  filter_upwards [fiber_bound] with X h
  let P := range (width X+1)
  have ht : Set.MapsTo tag (longStarts X) (↑(P ×ˢ P ×ˢ P : Finset (ℕ × ℕ × ℕ))) := by
    intro x hx
    have hm := Nat.log_mono_right (b := 2) (mem_Icc.mp (mem_filter.mp hx).1).2
    have h₀ : level x ≤ level X := by unfold level; omega
    have h₁ := count_le (1014*level x) x
    have h₂ := count_le (986*level x) (T^[1014*level x] x)
    simp only [tag,mem_coe,mem_product,P,mem_range,width]
    omega
  rw [card_eq_sum_card_fiberwise ht,Nat.cast_sum]
  refine (sum_le_card_nsmul _ _ _ (fun p _ ↦ h p)).trans_eq ?_
  simp only [P,nsmul_eq_mul,card_product,card_range,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  ring

private theorem absorb :
    ∀ᶠ X : ℕ in atTop, ((width X:ℝ)+1)^3 * exp (0.6536*width X) ≤
      (X:ℝ)^(0.943:ℝ) := by
  filter_upwards [eventually_ge_atTop 1,
    width_limit.eventually (small_log 0.00001 1000 (by norm_num))] with X hX h
  have hw : 1 ≤ width X := by unfold width level; omega
  have hw' : 1 ≤ (width X:ℝ) := by exact_mod_cast hw
  have hL : width X ≤ Nat.log 2 X + 2000 := by unfold width level; omega
  have hL' : (width X:ℝ) ≤ (Nat.log 2 X:ℝ) + 2000 := by exact_mod_cast hL
  have hp : (0:ℝ) < X := by exact_mod_cast hX
  have hl := log_le_log (by positivity : 0 < (2:ℝ)^(Nat.log 2 X))
    (show (2:ℝ)^(Nat.log 2 X) ≤ X by exact_mod_cast Nat.pow_log_le_self 2 (by omega : X ≠ 0))
  rw [log_pow] at hl
  have hg := log_le_log (by positivity : 0 < (width X:ℝ)+1)
    (show (width X:ℝ)+1 ≤ 2*(width X:ℝ) by linarith)
  rw [rpow_def_of_pos hp,← log_le_iff_le_exp (by positivity),
    log_mul (by positivity) (exp_pos _).ne',log_pow,log_exp]
  push_cast
  linarith only [h,hg,hw',hL',hl,mul_le_mul_of_nonneg_left log_two_gt_d9.le
    (Nat.cast_nonneg (α := ℝ) (Nat.log 2 X))]

/-- At most X^0.943 starts through X avoid descent through their own
logarithmic horizon, for all sufficiently large X. -/
theorem long_stopping_times :
    ∀ᶠ X : ℕ in atTop, ((longStarts X).card : ℝ) ≤ (X:ℝ)^(0.943:ℝ) := by
  filter_upwards [count_bound,absorb] with X hc ha using hc.trans ha

/-- The non-descent bound for the classical shortcut map, with no
hypotheses on the orbit or on any Diophantine estimate. -/
theorem infinite_stopping_times :
    ∀ᶠ X : ℕ in atTop, (((Icc 1 X).filter fun x ↦ ∀ i : ℕ, x ≤ T^[i] x).card : ℝ) ≤
      (X:ℝ)^(0.943:ℝ) := by
  filter_upwards [long_stopping_times] with X h
  refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) h
  intro x hx
  obtain ⟨hx,h⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨hx,fun i _ ↦ h i⟩

end TruthMines.CollatzNonDescent
