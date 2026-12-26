module

public import TruthMines.Results.ExponentialSubspace.Wronskian
public import TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.Geometry.Greedy

/-! # Weighted rational constraints and descent to a minimal stable space -/

@[expose] public section
noncomputable section

namespace TruthMines.ExponentialSubspace

open Module Finset
open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods

variable {V J : Type} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V] [Fintype J]

@[implicit_reducible]
def tests (f : J → Dual ℚ V) (b : J → ℕ) : Tests ℚ ℚ V where
  ι := J
  row := f
  wt i := b i

def cost (T : Tests ℚ ℚ V) : ℕ := ⌊T.cost⌋₊

variable {f : J → Dual ℚ V} {b : J → ℕ} {u : Fin (finrank ℚ V) → J}

omit [FiniteDimensional ℚ V] in
lemma weight_sum (hu : (tests f b).Optimal u) : ∑ i, b (u i) = cost (tests f b) := by
  rw [cost, ← hu.sum_eq]
  change _ = ⌊∑ i, (b (u i) : ℝ)⌋₊
  rw [← Nat.cast_sum, Nat.floor_natCast]

lemma cost_le_sum (hs : (tests f b).Spans) : cost (tests f b) ≤ ∑ j, b j := by
  classical
  obtain ⟨r, hr⟩ := hs.exists_optimal
  rw [← weight_sum hr, ← sum_image (f := b) (g := r) hr.isBasis.injective.injOn]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)

lemma greedy_zero (hu : (tests f b).Optimal u) {v : V} {R k : ℕ}
    (h : ∀ i, k < R * b (u i) → f (u i) v = 0) :
    ∀ j, k < R * b j → f j v = 0 := by
  intro j hj
  rw [← eval_repr hu.isBasis.basis]
  apply sum_eq_zero
  intro i _
  rw [hu.isBasis.basis_apply]
  by_cases hi : b j ≤ b (u i)
  · change _ * f (u i) v = _
    rw [h i (hj.trans_le (Nat.mul_le_mul_left _ hi)), mul_zero]
  · have hl : (tests f b).wt (u i) < (tests f b).wt j := Nat.cast_lt.mpr (lt_of_not_ge hi)
    have hz := hu.repr_eq_zero ((tests f b).row_mem_flag j) hl
    exact mul_eq_zero_of_left hz _

/-- No smaller nonzero stable space has cost per dimension below B. -/
structure Minimal (A : End ℚ V) (T : Tests ℚ ℚ V) (B : ℕ) : Prop where
  low : cost T < B * finrank ℚ V
  high : ∀ U : Submodule ℚ V, (∀ v ∈ U, A v ∈ U) → finrank ℚ U < finrank ℚ V →
    B * finrank ℚ U ≤ cost (T.restrict U)

lemma exists_minimal (A : End ℚ V) {T : Tests ℚ ℚ V} {B : ℕ} (hs : T.Spans)
    (hl : cost T < B * finrank ℚ V) :
    ∃ (U : Submodule ℚ V) (hU : ∀ v ∈ U, A v ∈ U),
      Minimal (A.restrict hU) (T.restrict U) B := by
  classical
  let P (n : ℕ) := ∃ U : Submodule ℚ V, (∀ v ∈ U, A v ∈ U) ∧ finrank ℚ U = n ∧
    cost (T.restrict U) < B*n
  have hex : ∃ n, P n := by
    refine ⟨finrank ℚ V, ⊤, fun _ _ => Submodule.mem_top, finrank_top _ _, ?_⟩
    rwa [cost, hs.cost_top]
  obtain ⟨U, hU, hdim, hc⟩ := Nat.find_spec hex
  refine ⟨U, hU, ⟨by rwa [hdim], ?_⟩⟩
  intro W hW hw
  let Z := W.map U.subtype
  let e : W ≃ₗ[ℚ] Z := Submodule.equivMapOfInjective U.subtype U.subtype_injective W
  have hz : ∀ v ∈ Z, A v ∈ Z := by
    rintro _ ⟨v, hv, rfl⟩
    exact ⟨_, hW v hv, rfl⟩
  have he : cost ((T.restrict U).restrict W) = cost (T.restrict Z) :=
    congrArg (fun x : ℝ => ⌊x⌋₊) ((hs.restrict Z).cost_equiv e)
  rw [he]
  by_contra! h
  exact Nat.find_min hex (hw.trans_eq hdim) ⟨Z, hz, e.finrank_eq.symm, h⟩

end TruthMines.ExponentialSubspace
