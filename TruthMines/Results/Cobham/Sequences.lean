module

public import TruthMines.Results.LacunarySeries.Subspace
public import TruthMines.Core.NumberTheory.Transcendence.ExponentialApproximation
public import Mathlib.Order.Filter.Germ.Basic

/-!
# Sequences over a number field

A shift is a sequence of S-units with logarithmic height at most linear
in the scale. The finite set of places may depend on the sequence.
Linear independence of germs makes all fixed exceptional subspaces
irrelevant along the chosen ultrafilter.
-/

@[expose] public section
noncomputable section

namespace TruthMines.Cobham

open Core.NumberTheory Arith Transcendence.CurvePeriods
open LacunarySeries Filter
open TruthMines.Core.Combinatorics.Words (Sampling standardSampling along along_le sampling_of_frequently)
open scoped Classical

variable {K I : Type} [Field K] [Sampling]

def atScale : (ℕ → K) →+* Germ along K := Germ.coeRingHom along

@[simp] theorem atScale_smul (c : K) (x : ℕ → K) :
    atScale (c • x) = c • atScale x := rfl

theorem atScale_eq {x y : ℕ → K} : atScale x = atScale y ↔ x =ᶠ[along] y :=
  Germ.coe_eq

theorem escapes [Fintype I] {x : I → ℕ → K} (hx : LinearIndependent K (atScale ∘ x)) :
    Escapes K (fun n i => x i n) along := by
  intro W hW
  apply (Ultrafilter.eventually_not (f := TruthMines.Core.Combinatorics.Words.Sampling.filter)).mpr
  intro h
  obtain ⟨f, hf, hker⟩ := W.exists_le_ker_of_lt_top (lt_top_iff_ne_top.mpr hW)
  let e := Pi.basisFun K I
  have he (v : I → K) : ∑ i, f (e i) * v i = f v := by
    conv_rhs => rw [← e.sum_repr v, map_sum]
    simp only [map_smul, e, Pi.basisFun_repr, smul_eq_mul, mul_comm]
  have hz : atScale (∑ i, f (e i) • x i) = atScale 0 := by
    apply atScale_eq.mpr
    filter_upwards [h] with n hn
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    exact (he (fun i => x i n)).trans (LinearMap.mem_ker.mp (hker hn))
  simp only [map_sum, atScale_smul, map_zero] at hz
  have hzero := Fintype.linearIndependent_iff.mp hx (fun i => f (e i)) hz
  apply hf
  apply LinearMap.ext
  intro v
  rw [← he]
  simp [hzero]

theorem scale_tendsto : Tendsto (fun n : ℕ => (n : ℝ)) along atTop :=
  tendsto_natCast_atTop_atTop.mono_left along_le

variable [NumberField K] {x y : ℕ → K}

/-- Linear logarithmic height along the sampling scales. -/
def Moderate (x : ℕ → K) : Prop :=
  ∃ B : ℝ, 0 < B ∧ ∀ᶠ n in along, height (x n) ≤ B * n

theorem Moderate.mul (hx : Moderate x) (hy : Moderate y) : Moderate (x * y) := by
  obtain ⟨B,hB,hx⟩ := hx
  obtain ⟨C,hC,hy⟩ := hy
  refine ⟨B+C, add_pos hB hC, ?_⟩
  filter_upwards [hx,hy] with n hn hm
  rw [Pi.mul_apply, add_mul]
  exact (height_mul_le ..).trans (add_le_add hn hm)

theorem Moderate.const (x : K) : Moderate (fun _ => x) := by
  refine ⟨1,zero_lt_one,?_⟩
  simpa only [one_mul] using scale_tendsto.eventually (eventually_ge_atTop (height x))

theorem height_sum [Fintype I] {x : I → ℕ → K} (h : ∀ i, Moderate (x i)) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ n in along, (∑ i, height (x i n)) ≤ B * n := by
  choose B hB hb using h
  have hp := Finset.sum_nonneg (s := Finset.univ) fun i _ => (hB i).le
  refine ⟨(∑ i, B i) + 1,add_pos_of_nonneg_of_pos hp zero_lt_one, ?_⟩
  filter_upwards [eventually_all.mpr hb] with n hn
  rw [add_mul, Finset.sum_mul, one_mul]
  exact le_add_of_le_of_nonneg (Finset.sum_le_sum fun i _ => hn i) (Nat.cast_nonneg _)

/-- Sequences of S-units of moderate height, closed under multiplication. -/
def shifts (K : Type) [Field K] [NumberField K] : Submonoid (ℕ → K) where
  carrier := {u | Moderate u ∧ (∀ n, u n ≠ 0) ∧
    ∀ᶠ v : Place K in cofinite, ∀ n, v.abv (u n) = 1}
  one_mem' := ⟨Moderate.const 1,fun _ => one_ne_zero, by simp⟩
  mul_mem' := by
    rintro u v ⟨hu,hu',hu''⟩ ⟨hv,hv',hv''⟩
    refine ⟨hu.mul hv, fun n => mul_ne_zero (hu' n) (hv' n), ?_⟩
    filter_upwards [hu'',hv''] with w hw hw' n
    rw [Pi.mul_apply, map_mul, hw, hw', one_mul]

theorem common_marks [Finite I] {u : I → ℕ → K} (hu : ∀ i, u i ∈ shifts K) :
    ∃ S : Marks K, ∀ i n, Supported S (u i n) := by
  have h : ∀ᶠ v : FinPlace K in cofinite, ∀ i n, (Place.fin v).abv (u i n) = 1 :=
    eventually_all.mpr fun i => Place.eventually_iff_fin.mp (hu i).2.2
  have hf := eventually_cofinite.mp h
  refine ⟨⟨hf.toFinset⟩,fun i n => ⟨(hu i).2.1 n,fun v hv => ?_⟩⟩
  cases v with
  | inf w => exact (hv trivial).elim
  | fin w =>
    have h' : w ∉ hf.toFinset := hv
    exact (not_not.mp (mt hf.mem_toFinset.mpr h')) i n

end TruthMines.Cobham
