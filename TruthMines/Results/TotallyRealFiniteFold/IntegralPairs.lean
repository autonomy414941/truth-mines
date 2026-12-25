module

public import Mathlib.NumberTheory.NumberField.ClassNumber
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm

/-!
# Integral coordinates with bounded common ideal

A single nonzero algebraic integer can be put in the coordinate ideal of
every point of the projective line by scaling its coordinates. This works
also in nonprincipal rings of integers.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.TotallyRealFiniteFold

open NumberField Ideal
open scoped nonZeroDivisors

variable {R : Type*} [CommRing R]

lemma principal_ne_zero {d : R} (hd : d ≠ 0) : span ({d} : Set R) ≠ 0 :=
  mt span_singleton_eq_bot.mp hd

lemma pair_ne_zero {a b : R} (hb : b ≠ 0) : span ({a, b} : Set R) ≠ 0 := by
  intro h
  have hm : b ∈ span ({a, b} : Set R) := subset_span (by simp)
  rw [h] at hm
  exact hb hm

lemma scale_span (r a b : R) :
    span {r} * span {a, b} = span {r * a, r * b} := by
  rw [span_insert, Ideal.mul_sup, span_singleton_mul_span_singleton,
    span_singleton_mul_span_singleton, ← span_insert]

variable (K : Type*) [Field K] [NumberField K]

private lemma classes_common_multiple :
    ∃ d : 𝓞 K, d ≠ 0 ∧ ∀ I : (Ideal (𝓞 K))⁰, ∃ J : (Ideal (𝓞 K))⁰,
      d ∈ (J : Ideal (𝓞 K)) ∧ ClassGroup.mk0 I = ClassGroup.mk0 J := by
  classical
  choose L hL using (ClassGroup.mk0_surjective (R := 𝓞 K))
  have hex (c : ClassGroup (𝓞 K)) :
      ∃ x : 𝓞 K, x ∈ (L c : Ideal (𝓞 K)) ∧ x ≠ 0 :=
    Submodule.exists_mem_ne_zero_of_ne_bot (mem_nonZeroDivisors_iff_ne_zero.mp (L c).2)
  choose x hx hx0 using hex
  refine ⟨∏ c, x c, Finset.prod_ne_zero_iff.mpr (fun c _ => hx0 c), ?_⟩
  intro I
  let c := ClassGroup.mk0 I
  refine ⟨L c, ?_, (hL c).symm⟩
  exact Ideal.mem_of_dvd _ (Finset.dvd_prod_of_mem x (Finset.mem_univ c)) (hx c)

theorem common_multiple :
    ∃ d : 𝓞 K, d ≠ 0 ∧ ∀ x : K, ∃ a b : 𝓞 K, b ≠ 0 ∧
      (a : K) = x * b ∧ d ∈ span ({a, b} : Set (𝓞 K)) := by
  obtain ⟨d, hd, hc⟩ := classes_common_multiple K
  refine ⟨d, hd, ?_⟩
  intro x
  obtain ⟨u, v, hv, he⟩ := IsFractionRing.div_surjective (𝓞 K) x
  have hv0 := mem_nonZeroDivisors_iff_ne_zero.mp hv
  have hx : algebraMap (𝓞 K) K u = x * algebraMap (𝓞 K) K v := (div_eq_iff (mt RingOfIntegers.coe_eq_zero_iff.mp hv0)).mp he
  let I : (Ideal (𝓞 K))⁰ :=
    ⟨span {u, v}, mem_nonZeroDivisors_iff_ne_zero.mpr (pair_ne_zero hv0)⟩
  obtain ⟨J, hj, hi⟩ := hc I
  obtain ⟨r, s, hr, hs, h⟩ := ClassGroup.mk0_eq_mk0_iff.mp hi
  change span {r} * span {u, v} = span {s} * (J : Ideal (𝓞 K)) at h
  rw [scale_span] at h
  have hm : r * u ∈ span {s} * (J : Ideal (𝓞 K)) := by rw [← h]; exact subset_span (by simp)
  have hn : r * v ∈ span {s} * (J : Ideal (𝓞 K)) := by rw [← h]; exact subset_span (by simp)
  obtain ⟨a, _, ha⟩ := mem_span_singleton_mul.mp hm
  obtain ⟨b, _, hb⟩ := mem_span_singleton_mul.mp hn
  have hb0 : b ≠ 0 := by
    intro hz
    exact mul_ne_zero hr hv0 (by rw [← hb, hz, mul_zero])
  refine ⟨a, b, hb0, ?_, ?_⟩
  · apply mul_left_cancel₀ (mt RingOfIntegers.coe_eq_zero_iff.mp hs)
    rw [mul_left_comm _ x, ← map_mul, ← map_mul, ha, hb, map_mul, map_mul, hx, mul_left_comm]
  · have hh : span {a, b} = (J : Ideal (𝓞 K)) := by
      apply mul_left_cancel₀ (principal_ne_zero hs)
      rw [scale_span, ha, hb, h]
    rwa [hh]

theorem finite_ideals {d : 𝓞 K} (hd : d ≠ 0) : {I : Ideal (𝓞 K) | d ∈ I}.Finite := by
  apply (finite_setOfPred_absNorm_le (absNorm (span ({d} : Set (𝓞 K))))).subset
  intro I hi
  exact Nat.le_of_dvd (absNorm_pos_iff_mem_nonZeroDivisors.mpr
    (mem_nonZeroDivisors_iff_ne_zero.mpr (principal_ne_zero hd)))
    (absNorm_dvd_absNorm_of_le (by rw [span_singleton_le_iff_mem]; exact hi))

end TruthMines.Results.TotallyRealFiniteFold
