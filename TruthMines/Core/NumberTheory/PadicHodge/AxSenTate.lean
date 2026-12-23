module

public import Mathlib.Analysis.Normed.Field.Instances
public import TruthMines.Core.NumberTheory.Arith.Local.Action
public import TruthMines.Core.NumberTheory.PadicHodge.AxApproximation

/-!
# The Ax–Sen–Tate theorem

Let `K` be a complete nonarchimedean field of characteristic `0` and residue characteristic `p`,
and let `C` be the completion of an algebraic closure `K̄`. The elements of `C` fixed by
`Gal(K̄/K)` are those of `K` (`forall_smul_eq_iff_mem_range_algebraMap`).

For `C = ℂ_p` and an arbitrary intermediate field `K` of `ℚ̄_p / ℚ_p`, the elements fixed by
`Gal(ℚ̄_p/K)` are those of the completion of `K` (`mem_completed_iff`), which is `K` itself if `K`
is finite over `ℚ_p` (`mem_range_algebraMap_iff`). Equivalently, the elements fixed by a closed
subgroup `H` are the completion of the subfield of `ℚ̄_p` fixed by `H`
(`mem_completed_fixedField_iff`).

An element `x` of `C` fixed by the Galois group is approximated by elements `y` of `K̄`, whose
conjugates are as close to `x` as `y` is. By Ax's theorem `y`, and hence `x`, is approximated by
an element of `K`.

## References

* J. Tate, *p-divisible groups*, Proc. Conf. Local Fields (Driebergen, 1966), 158–183, §3.3.
* S. Sen, *On automorphisms of local fields*, Ann. of Math. 90 (1969), 33–46.
* J. Ax, *Zeros of polynomials over local fields — the Galois action*, J. Algebra 15 (1970),
  417–428.
-/

@[expose] public section

namespace TruthMines.Core.NumberTheory.PadicHodge

open TruthMines.Core.NumberTheory.Arith.Local
open scoped TruthMines.Core.NumberTheory.Arith.Local
open UniformSpace

section General

variable {K L : Type*} [Field K] [NormedField L] [IsUltrametricDist L] [Algebra K L]
  [Algebra.IsAlgebraic K L] [IsAlgClosed L] [CharZero L] {p : ℕ} [hp : Fact p.Prime]

/-- Let `C` be a normed extension of `L = K̄` in which `L` is dense, and let `x ∈ C` be such that
every `y ∈ L` is as far from `x` as its conjugates over `K`. Then `x` is in the closure of `K`. -/
theorem mem_closure_range_of_forall_norm_sub_eq {C : Type*} [NormedField C] [IsUltrametricDist C]
    [NormedAlgebra L C] (hd : DenseRange (algebraMap L C))
    (hG : ∀ (σ : Gal(L/K)) (y : L), ‖σ y‖ = ‖y‖) (hp1 : ‖(p : L)‖ < 1) {x : C}
    (hx : ∀ (σ : Gal(L/K)) (y : L), ‖algebraMap L C (σ y) - x‖ = ‖algebraMap L C y - x‖) :
    x ∈ closure (Set.range fun a : K => algebraMap L C (algebraMap K L a)) := by
  set c := ‖(p : L)‖ ^ (-((p : ℝ) / (p - 1) ^ 2)) with hc
  have hp0 : 0 < ‖(p : L)‖ := norm_pos_iff.2 (by exact_mod_cast hp.1.ne_zero)
  have hc1 : 1 ≤ c := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hp0 hp1.le
    (neg_nonpos.2 (by positivity))
  refine Metric.mem_closure_iff.2 fun ε hε => ?_
  obtain ⟨y, hy⟩ := hd.exists_dist_lt x (ε := ε / c) (by positivity)
  rw [dist_eq_norm, norm_sub_rev] at hy
  have hΔ (σ : Gal(L/K)) : ‖σ y - y‖ ≤ ‖algebraMap L C y - x‖ := by
    rw [← norm_algebraMap' C, map_sub]
    have h1 : algebraMap L C (σ y) - algebraMap L C y =
        (algebraMap L C (σ y) - x) - (algebraMap L C y - x) := by ring
    rw [h1, sub_eq_add_neg]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hx σ y).le ?_)
    rw [norm_neg]
  obtain ⟨a, ha⟩ := exists_norm_sub_algebraMap_le hG hp1 hΔ
  refine ⟨_, ⟨a, rfl⟩, ?_⟩
  have h2 : x - algebraMap L C (algebraMap K L a) =
      algebraMap L C (y - algebraMap K L a) + -(algebraMap L C y - x) := by rw [map_sub]; ring
  rw [dist_eq_norm, h2]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ ?_)
  · rw [norm_algebraMap']
    refine ha.trans_lt ?_
    rw [← hc, mul_comm]
    exact (lt_div_iff₀ (by positivity)).1 hy
  · rw [norm_neg]
    exact hy.trans_le (div_le_self hε.le hc1)

end General

section Complete

variable {K L : Type*} [NontriviallyNormedField K] [CompleteSpace K] [IsUltrametricDist K]
  [NormedField L] [NormedAlgebra K L] [Algebra.IsAlgebraic K L] [IsAlgClosed L] [CharZero L]
  {p : ℕ} [hp : Fact p.Prime]

/-- **The Ax–Sen–Tate theorem.** Let `K` be a complete nonarchimedean field of characteristic `0`
and residue characteristic `p`, and let `L` be an algebraic closure of `K`. An element of the
completion of `L` is fixed by `Gal(L/K)` if and only if it is in `K`. -/
theorem forall_smul_eq_iff_mem_range_algebraMap (hp1 : ‖(p : L)‖ < 1) {x : Completion L} :
    (∀ σ : Gal(L/K), σ • x = x) ↔ x ∈ Set.range (algebraMap K (Completion L)) := by
  have : IsUltrametricDist L := IsUltrametricDist.of_normedAlgebra K
  have : IsUltrametricDist (Completion L) := IsUltrametricDist.of_normedAlgebra K
  constructor
  · intro hx
    have hK : IsClosed (Set.range (algebraMap K (Completion L))) :=
      (algebraMap_isometry K (Completion L)).isClosedEmbedding.isClosed_range
    rw [← hK.closure_eq]
    refine mem_closure_range_of_forall_norm_sub_eq (K := K) (L := L) (p := p) (C := Completion L)
      (Completion.denseRange_coe : DenseRange ((↑) : L → Completion L)) (norm_gal_apply K L) hp1
      fun σ y => ?_
    have h1 : algebraMap L (Completion L) (σ y) - x =
        σ • (algebraMap L (Completion L) y - x) := by
      rw [smul_sub, hx]
      exact congrArg (· - x) (Completion.coe_smul σ y)
    rw [h1]
    exact (isometry_smul (Completion L) σ).norm_map_of_map_zero (smul_zero σ) _
  · rintro ⟨a, rfl⟩ σ
    change σ • ((algebraMap K L a : L) : Completion L) = ((algebraMap K L a : L) : Completion L)
    rw [← Completion.coe_smul]
    exact congrArg _ (σ.commutes a)

end Complete

section PadicComplex

variable {p : ℕ} [Fact p.Prime] (K : IntermediateField ℚ_[p] (Qpbar p))

/-- **The Ax–Sen–Tate theorem** for `ℂ_p`. Let `K` be an intermediate field of `ℚ̄_p / ℚ_p`. The
elements of `ℂ_p` fixed by `Gal(ℚ̄_p/K)` are those of the completion of `K`. -/
theorem mem_completed_iff {x : ℂ_[p]} :
    x ∈ completed K ↔ ∀ g ∈ K.fixingSubgroup, g • x = x := by
  constructor
  · intro hx g hg
    have h1 : IsClosed {y : ℂ_[p] | g • y = y} :=
      isClosed_eq (continuous_const_smul g) continuous_id
    refine closure_minimal ?_ h1 (by rwa [← SetLike.mem_coe, coe_completed] at hx)
    rintro _ ⟨a, rfl⟩
    change g • algebraMap (Qpbar p) ℂ_[p] a = algebraMap (Qpbar p) ℂ_[p] a
    rw [← algebraMap_gqp_apply]
    exact congrArg _ (hg a)
  · intro hx
    rw [← SetLike.mem_coe, coe_completed]
    refine mem_closure_range_of_forall_norm_sub_eq (K := K) (L := Qpbar p) (p := p) (C := ℂ_[p])
      Completion.denseRange_coe ?_ ?_ ?_
    · intro σ y
      exact norm_gqp_apply (σ.restrictScalars ℚ_[p]) y
    · exact norm_p_lt_one p (Qpbar p)
    · intro σ y
      have hσ : σ.restrictScalars ℚ_[p] ∈ K.fixingSubgroup := fun a => σ.commutes a
      have h1 : algebraMap (Qpbar p) ℂ_[p] (σ y) - x =
          σ.restrictScalars ℚ_[p] • (algebraMap (Qpbar p) ℂ_[p] y - x) := by
        rw [smul_sub, hx _ hσ, ← algebraMap_gqp_apply]
        rfl
      rw [h1, norm_smul_cp]

/-- The elements of `ℂ_p` fixed by a closed subgroup `H` of the absolute Galois group of `ℚ_p` are
the completion of the subfield of `ℚ̄_p` fixed by `H`. -/
theorem mem_completed_fixedField_iff {H : Subgroup (GQp p)} (hH : IsClosed (H : Set (GQp p)))
    {x : ℂ_[p]} : x ∈ completed (IntermediateField.fixedField H) ↔ ∀ g ∈ H, g • x = x := by
  rw [mem_completed_iff, InfiniteGalois.fixingSubgroup_fixedField ⟨H, hH⟩]

/-- If `K` is finite over `ℚ_p`, the elements of `ℂ_p` fixed by `Gal(ℚ̄_p/K)` are those of `K`. -/
theorem mem_range_algebraMap_iff [FiniteDimensional ℚ_[p] K] {x : ℂ_[p]} :
    x ∈ Set.range (algebraMap K ℂ_[p]) ↔ ∀ g ∈ K.fixingSubgroup, g • x = x := by
  have hK : IsClosed (Set.range (algebraMap K ℂ_[p])) :=
    (algebraMap_isometry K ℂ_[p]).isClosedEmbedding.isClosed_range
  rw [← mem_completed_iff, ← SetLike.mem_coe, coe_completed, hK.closure_eq]

end PadicComplex

end TruthMines.Core.NumberTheory.PadicHodge
