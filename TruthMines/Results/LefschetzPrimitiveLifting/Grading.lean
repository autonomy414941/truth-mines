module

public import TruthMines.Results.LefschetzPrimitiveLifting.Statement
public import TruthMines.Results.LefschetzPrimitiveLifting.Spectrum

/-!
# Integral weights, homogeneous components and rational traces

The weight cuts preserve rational correspondences. An idempotent
commuting with the grading contributes an integral trace on each weight.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.LefschetzPrimitiveLifting
noncomputable section

open LinearMap Module

variable {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
  [Module ℚ V] [IsScalarTower ℚ K V] [FiniteDimensional K V]
  {R : Subalgebra ℚ (End K V)} {h x : End K V}

omit [FiniteDimensional K V] in
theorem diagonal_blocks {I : Finset ℤ} {p : ℤ → End K V}
    (hs : ∑ i ∈ I, p i = 1)
    (hp : ∀ i ∈ I, p i ∈ R ∧ h * p i = (i : K) • p i ∧ p i * h = (i : K) • p i)
    (hx : h*x = x*h) (i : ℤ) (hi : i ∈ I) :
    p i * x = p i * x * p i ∧ x * p i = p i * x * p i := by
  have off (j : ℤ) (hj : j ∈ I) (k : ℤ) (hk : k ∈ I) (hne : j ≠ k) :
      p j * x * p k = 0 := by
    have hu : ((j : K) - (k : K)) • (p j * x * p k) = 0 := by
      rw [sub_smul, ← smul_mul_assoc, ← smul_mul_assoc, ← (hp j hj).2.2,
        ← mul_smul_comm, ← (hp k hk).2.1, mul_assoc (p j) h, hx, mul_assoc,
        mul_assoc, mul_assoc, sub_self]
    exact (smul_eq_zero.mp hu).resolve_left (sub_ne_zero.mpr (Int.cast_injective.ne hne))
  constructor
  · calc
      _ = p i * x * (∑ j ∈ I, p j) := by rw [hs, mul_one]
      _ = _ := by
        rw [Finset.mul_sum, Finset.sum_eq_single_of_mem i hi]
        exact fun j hj hne => off i hi j hj hne.symm
  · calc
      _ = (∑ j ∈ I, p j) * x * p i := by rw [hs, one_mul]
      _ = _ := by
        rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_eq_single_of_mem i hi]
        exact fun j hj hne => off j hj i hi hne

omit [FiniteDimensional K V] in
theorem grading_cut (hg : rationalGrading R h) (c : K) :
    ∃ F : End K (End K V),
      (∀ x ∈ R, F x ∈ R) ∧ (∀ x, h * F x - F x * h = c • F x) ∧
      (∀ x, h * x - x * h = c • x → F x = x) := by
  classical
  obtain ⟨I, p, hs, hp⟩ := hg
  let S (i : ℤ) := I.filter fun (j : ℤ) => (i : K) - j = c
  let F := ∑ i ∈ I, ∑ j ∈ S i, mulRight K (p j) ∘ₗ mulLeft K (p i)
  have he (y : End K V) : F y = ∑ i ∈ I, ∑ j ∈ S i, p i * y * p j := by
    simp only [F, LinearMap.sum_apply, LinearMap.comp_apply, mulRight_apply, mulLeft_apply]
  refine ⟨F, ?_, ?_, ?_⟩
  · intro y hy
    rw [he]
    refine R.sum_mem fun i hi => R.sum_mem fun j hj => ?_
    exact R.mul_mem (R.mul_mem (hp i hi).1 hy) (hp j (Finset.mem_filter.mp hj).1).1
  · intro y
    rw [he, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    obtain ⟨hj, hij⟩ := Finset.mem_filter.mp hj
    rw [← mul_assoc, ← mul_assoc, (hp i hi).2.1, mul_assoc (p i * y), (hp j hj).2.2,
      smul_mul_assoc, smul_mul_assoc, mul_smul_comm, ← sub_smul, hij]
  · intro y hy
    rw [he]
    calc
      _ = ∑ i ∈ I, ∑ j ∈ I, p i * y * p j := by
        apply Finset.sum_congr rfl
        intro i hi
        apply Finset.sum_subset (Finset.filter_subset _ _)
        intro j hj hne
        have hn : (i : K) - j ≠ c := fun he => hne (Finset.mem_filter.mpr ⟨hj, he⟩)
        have hz : ((i : K)-j-c) • (p i*y*p j) = 0 := by
          rw [sub_smul, sub_smul, ← smul_mul_assoc, ← smul_mul_assoc, ← (hp i hi).2.2,
            ← mul_smul_comm, ← (hp j hj).2.1, ← smul_mul_assoc, ← mul_smul_comm, ← hy,
            mul_sub, sub_mul, mul_assoc (p i) h, mul_assoc (p i) y, mul_assoc (p i) (y*h), mul_assoc y, sub_self]
        exact (smul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hn)
      _ = y := by simp only [← Finset.mul_sum, hs, mul_one, ← Finset.sum_mul, one_mul]

theorem grading_projection_trace (hg : rationalGrading R h)
    (hx : h*x = x*h) (hi : IsIdempotentElem x) : ∃ q : ℚ, trace K V (h*x) = (q : K) := by
  obtain ⟨I, p, hs, hp⟩ := hg
  have hh : h*x = ∑ i ∈ I, (i : K) • (p i * x) := by
    calc
      _ = h * (∑ i ∈ I, p i) * x := by rw [hs, mul_one]
      _ = _ := by
        rw [Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun i hi => by rw [(hp i hi).2.1, smul_mul_assoc]
  refine ⟨∑ i ∈ I, (i : ℚ) * finrank K (p i * x).range, ?_⟩
  rw [hh, map_sum, Rat.cast_sum]
  apply Finset.sum_congr rfl
  intro i hmem
  have a := diagonal_blocks hs hp hx i hmem
  have hc : Commute (p i) x := a.1.trans a.2.symm
  have hip : IsIdempotentElem (p i) := by
    have hi1 := (diagonal_blocks hs hp (show h*1 = 1*h by simp) i hmem).1
    rw [mul_one] at hi1
    exact hi1.symm
  rw [map_smul, smul_eq_mul, trace_projection (IsIdempotentElem.mul_of_commute hc hip hi),
    Rat.cast_mul, Rat.cast_intCast, Rat.cast_natCast]

end
end TruthMines.Results.LefschetzPrimitiveLifting
