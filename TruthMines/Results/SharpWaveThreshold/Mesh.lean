/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SharpWaveThreshold.Statement
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp

@[expose] public section
noncomputable section
open Set Filter Topology Real
open scoped ContDiff
namespace TruthMines.Results.SharpWaveThreshold

/-- A summable mesh just beyond the borderline harmonic mesh. The factor
s d³ governs the minimum frequency required by one switch. -/
structure Mesh (β : ℝ) where
  s : ℕ → ℝ
  d : ℕ → ℝ
  c : ℝ
  pos : 0 < c
  width : ∀ j, 0 < d j
  small : ∀ j, s j ≤ 1
  thin : ∀ j, 100*d j ≤ s j
  step : ∀ j, s (j+1) = s j - d j
  comparable : ∀ j, d (j+1) ≤ d j ∧ d j ≤ 2*d (j+1)
  limit : Tendsto s atTop (𝓝 0)
  scale : ∀ j : ℕ, 1 ≤ c^2 * (((j:ℝ)+1)^β)^2 * (s j * d j^3)

private theorem tail_lower {p : ℝ} (hp : 1 < p) (hp' : p ≤ 2)
    {m : ℕ} (hm : (1:ℝ) ≤ m) :
    (m:ℝ) * (1/(m:ℝ)^p)/4 ≤ ∑' i : ℕ, 1 / ((i+m:ℕ):ℝ)^p := by
  have hm0 : 0 < (m:ℝ) := by linarith
  have hp0 : 0 < p := by linarith
  have hs := (summable_nat_add_iff m).mpr (summable_one_div_nat_rpow.mpr hp)
  apply le_trans _ (hs.sum_le_tsum (Finset.range m) (fun _ _ => by positivity))
  rw [show (m:ℝ) * (1/(m:ℝ)^p)/4 = ∑ _i ∈ Finset.range m, (1/(m:ℝ)^p)/4 by
    simp [mul_div_assoc]]
  refine Finset.sum_le_sum fun i hi => ?_
  have hi' : (i:ℝ) < m := by exact_mod_cast Finset.mem_range.mp hi
  have hi0 : 0 < ((i+m:ℕ):ℝ) := by push_cast; positivity
  have h1 : (((i+m:ℕ):ℝ))^p ≤ 4 * (m:ℝ)^p := by
    calc
      _ ≤ (2*(m:ℝ))^p := by gcongr; push_cast; linarith
      _ = (2:ℝ)^p * (m:ℝ)^p := mul_rpow (by norm_num) hm0.le
      _ ≤ _ := by
        have ht := rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hp'
        rw [rpow_two] at ht
        gcongr
        linarith
  field_simp
  linarith

private theorem ratio {p x : ℝ} (hp : 1 < p) (hp' : p ≤ 2) (hx : 400 ≤ x) :
    1/(x+1)^p ≤ 1/x^p ∧ 1/x^p ≤ 2*(1/(x+1)^p) := by
  have hx0 : 0 < x := by linarith
  have hp0 : 0 < p := by linarith
  constructor
  · gcongr; linarith
  have h : (x+1)^p ≤ 2*x^p := by
    calc
      _ ≤ (4/3*x)^p := by gcongr; linarith
      _ = (4/3:ℝ)^p*x^p := mul_rpow (by norm_num) hx0.le
      _ ≤ _ := by
        have ht := rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 4/3) hp'
        rw [rpow_two] at ht
        gcongr
        linarith
  field_simp
  linarith

private theorem scale_at {β p m J j s : ℝ} (hp : 1 < p) (hb : 3/2 < β) (hpβ : 4*p ≤ 1+2*β)
    (hm : 1 ≤ m) (hJ : 1 ≤ J) (hj : 1 ≤ j) (he : m ≤ J*j)
    (hs : m*(1/m^p)/4 ≤ s) :
    1 ≤ (2*J^β)^2 * (j^β)^2 * (s * (1/m^p)^3) := by
  have hm0 : 0 < m := by linarith
  have hj0 : 0 < j := by linarith
  have hJ0 : 0 < J := by linarith
  have hb0 : 0 < β := by linarith
  have h1 : (m^p)^4 ≤ m * (J^β * j^β)^2 := by
    calc
      _ = m^(4*p) := by rw [show 4*p = p*(↑(4:ℕ):ℝ) by norm_num; ring,
        rpow_mul_natCast hm0.le]
      _ ≤ m^(1+2*β) := rpow_le_rpow_of_exponent_le hm hpβ
      _ = m*(m^β)^2 := by
        rw [rpow_add hm0, rpow_one, show 2*β = β*(↑(2:ℕ):ℝ) by norm_num; ring,
          rpow_mul_natCast hm0.le]
      _ ≤ _ := by rw [← mul_rpow hJ0.le hj0.le]; gcongr
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ (1/m^p)^3))
    (by positivity : 0 ≤ (2*J^β)^2*(j^β)^2))
  field_simp
  linarith only [h1]

theorem mesh_exists {β : ℝ} (hb : 3/2 < β) : Nonempty (Mesh β) := by
  let p := min 2 ((1+2*β)/4)
  have hp : 1 < p := lt_min (by norm_num) (by linarith)
  have hp' : p ≤ 2 := min_le_left _ _
  have hpβ : 4*p ≤ 1+2*β := by linarith [show p ≤ (1+2*β)/4 from min_le_right _ _]
  let f (m : ℕ) := 1 / (m:ℝ)^p
  have hf : Summable f := summable_one_div_nat_rpow.mpr hp
  have ht := tendsto_sum_nat_add f
  obtain ⟨K,hK⟩ := eventually_atTop.mp (ht.eventually (gt_mem_nhds zero_lt_one))
  let J := K+400
  have hJ : (400:ℝ) ≤ J := by unfold J; push_cast; linarith [(Nat.cast_nonneg (α := ℝ) K)]
  have hm (j : ℕ) : (400:ℝ) ≤ ((j+J:ℕ):ℝ) := by
    push_cast; linarith [Nat.cast_nonneg (α := ℝ) j]
  refine ⟨⟨fun j => ∑' i, f (i+(j+J)),fun j => f (j+J),2*(J:ℝ)^β,?_,
    ?_,?_,?_,?_,?_,?_,?_⟩⟩
  · have : 0 < (J:ℝ) := by linarith
    positivity
  · intro j
    have : 0 < ((j+J:ℕ):ℝ) := by linarith [hm j]
    unfold f
    positivity
  · intro j
    exact (hK (j+J) (by unfold J; omega)).le
  · intro j
    have h := tail_lower hp hp' (show (1:ℝ) ≤ ((j+J:ℕ):ℝ) by linarith [hm j])
    apply le_trans _ h
    unfold f
    linarith only [mul_le_mul_of_nonneg_right (hm j) (by positivity : 0 ≤ 1/((j+J:ℕ):ℝ)^p)]
  · intro j
    have he := ((summable_nat_add_iff (j+J)).mpr hf).tsum_eq_zero_add
    simpa only [zero_add, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
      eq_sub_of_add_eq' he.symm
  · intro j
    simpa only [f,show j+1+J = j+J+1 by omega, Nat.cast_add, Nat.cast_one] using
      ratio hp hp' (hm j)
  · exact ht.comp (tendsto_add_atTop_nat J)
  · intro j
    have h0 : (1:ℝ) ≤ ((j+J:ℕ):ℝ) := by linarith [hm j]
    apply scale_at hp hb hpβ h0 (by linarith) (by linarith [Nat.cast_nonneg (α := ℝ) j]) _
      (tail_lower hp hp' h0)
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) j]

end TruthMines.Results.SharpWaveThreshold
