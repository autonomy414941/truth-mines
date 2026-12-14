module

public import TruthMines.DigitFields.Denominators

/-!
# Splitting power shifts at the leading real rate

After division by the cutoff power, shifts of larger real rate
are eventually integral. Keep all other shifts on the original table.
-/

@[expose] public section
noncomputable section

namespace TruthMines.DigitFields

open Core.NumberTheory Arith Transcendence IndependentBases DigitIndependence LowComplexityNumbers MahlerPeriods Cobham PadicDynamics Filter Real Topology
open scoped Classical

open MahlerPeriods.Digits BetaExpansions

variable [Sampling] {A : Type} [Fintype A] {s : A → ℕ → ℚ} {q t : ℕ → ℚ}
  {a p : ℕ} {D : ℝ}

theorem cutoff_level (ha : 1 < a) (hD : 0 < D) : Level (-D) (value (firstPower a D)) := by
  have h := (firstPower_mem ha hD).1
  have hl := level_value h.1 (shift_ne h)
  have he : rate realPlace (firstPower a D) = -D := by
    refine le_antisymm (le_of_not_gt fun hu => hl.not_small ?_) ?_
    · exact (firstPower_ray (p := 2) ha hD).small fun _ _ ht => ht.1.trans_lt hu
    apply ge_of_tendsto (rate_limit realPlace h.1)
    filter_upwards [scale_tendsto.eventually (eventually_gt_atTop 0)] with n hn
    change -D ≤ log (realPlace.abv (firstPower a D n)) / n
    rw [firstPower,map_pow,map_inv₀,real_nat,log_pow,log_inv,le_div_iff₀ hn]
    have hh := log_base ha
    have hu := (le_div_iff₀ hh).mp (Nat.floor_le (show 0 ≤ D * n / log a by positivity))
    unfold start
    linarith
  exact he ▸ hl

private theorem early (ha : 1 < a) (ht : t ∈ powers (a:ℚ)⁻¹)
    (hu : -D < rate realPlace t) (i : A) :
    Initial s (s i * t * (firstPower a D)⁻¹) := by
  refine ⟨1,one_pos,?_⟩
  filter_upwards [(rate_limit realPlace ht.1.1).eventually (lt_mem_nhds hu),
    scale_tendsto.eventually (eventually_gt_atTop 0)] with n hn hp
  obtain ⟨k,hk⟩ := ht.2 n
  change -D < log (realPlace.abv (t n)) / n at hn
  rw [hk,map_pow,map_inv₀,real_nat,log_pow,log_inv,lt_div_iff₀ hp] at hn
  have he : k ≤ start a D n :=
    Nat.le_floor ((le_div_iff₀ (log_base ha)).mpr (by linarith))
  rw [Pi.mul_apply,Pi.mul_apply,Pi.inv_apply,hk,firstPower,inv_pow,inv_pow,inv_inv,
    mul_assoc,mul_comm _ ((a:ℚ)^_),← pow_sub₀ _ (by positivity) he,one_mul]
  refine (Rat.mul_den_dvd ..).trans ?_
  rw [Rat.den_pow,Rat.den_natCast,one_pow,mul_one]
  exact Finset.dvd_prod_of_mem (fun j => (s j n).den) (Finset.mem_univ _)

theorem split_table [Fact p.Prime] (ha : 1 < a) (hD : 0 < D) (hs : ∀ i, Moderate (s i))
    (hq : q ∈ shiftedBy (powers (a:ℚ)⁻¹) s) :
    Moderate q ∧ ∃ r, Initial s r ∧ Moderate r ∧
      Printed s (primePlace p) (ray (direction p a) D)
        (value q - value r * value (firstPower a D)) := by
  let V := ray (direction p a) D
  let w := primePlace p
  have hz : Printed s w V 0 := ⟨0,fun _ => InBand.zero,by simp⟩
  have hf := (firstPower_mem ha hD).1
  have hm := moderate_inv hf.1
  induction hq using Submodule.span_induction with
  | zero =>
    exact ⟨Moderate.const 0,0,Initial.zero,Moderate.const 0,by simpa using hz⟩
  | mem _ h =>
    obtain ⟨i,t,ht,rfl⟩ := h
    have hq := (hs i).mul ht.1.1
    refine ⟨hq,?_⟩
    rcases le_or_gt (rate realPlace t) (-D) with hu|hu
    · refine ⟨0,Initial.zero,Moderate.const 0,?_⟩
      have ht' : InBand w V (value t) :=
        ⟨_,Submodule.subset_span ⟨ht.1,hu,inv_power_rate ha ht⟩,rfl⟩
      rw [value_zero,zero_mul,sub_zero,value_mul (hs _) ht.1.1]
      exact Written.entry _ i ht'
    refine ⟨_,early ha ht hu i,hq.mul hm,?_⟩
    rw [value_mul hq hm,value_inv hf.1,inv_mul_cancel_right₀ (cutoff_level ha hD).ne,sub_self]
    exact hz
  | add _ _ _ _ ih ih' =>
    obtain ⟨hu,r,hr,hmr,he⟩ := ih
    obtain ⟨hv,t,ht,hmt,he'⟩ := ih'
    refine ⟨hu.add hv,r+t,hr.add ht,hmr.add hmt,?_⟩
    rw [value_add hu hv,value_add hmr hmt,add_mul,add_sub_add_comm]
    exact Written.add he he'
  | smul c u _ ih =>
    obtain ⟨hu,r,hr,hmr,he⟩ := ih
    refine ⟨(Moderate.const c).mul hu,c • r,hr.smul _,(Moderate.const c).mul hmr,?_⟩
    rw [value_smul hu,value_smul hmr,Rat.smul_def,Rat.smul_def,mul_assoc,
      ← mul_sub,mul_comm (c:Limit)]
    exact Written.mul he (InBand.rat (P := fun u v => u = 0 ∧ v = 0) ⟨rfl,rfl⟩ c)
      (by rintro _ _ _ _ h ⟨rfl,rfl⟩; simpa using h)

end TruthMines.DigitFields
