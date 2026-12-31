module

public import TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables.RadixActions.Pencil
public import TruthMines.Core.NumberTheory.Transcendence.Shared.GaloisOrbit

/-!
# Rank loss over a field without algebraic constants

Rational bases of the source spaces need not remain independent over the
algebraic numbers. Nonetheless a kernel vector of the multiplication
pencil over the algebraic numbers gives a relation for *each conjugate*
of that vector. Normalizing one coordinate to one and summing the orbit
then contradicts rational independence.
-/

public section
noncomputable section

namespace TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables.RadixActions

open Module Core.NumberTheory.Transcendence

variable {ι J K V : Type} [Fintype ι] [Fintype J] [Fintype K]
  [AddCommGroup V] [Module ℚ V] [Module ℂ V]


private theorem conjugate_relations {u : J → V} (hu : LinearIndependent ℚ u) {b : J → qbar}
    (hb : ∀ σ : GQ, ∑ j, σ (b j) • u j = 0) : ∀ j, b j = 0 := by
  classical
  intro j
  by_contra hj
  let d : J → qbar := fun k => (b j)⁻¹ * b k
  let S := Set.range fun σ : GQ => σ ∘ d
  have hs : S.Finite := by
    obtain ⟨g, hg⟩ := Shared.exists_galois_list d _ le_rfl
    refine (Set.finite_range fun l => g l ∘ d).subset ?_
    rintro _ ⟨σ, rfl⟩
    obtain ⟨l, hl⟩ := hg σ
    exact ⟨l, funext fun k => (hl k).symm⟩
  let T := hs.toFinset
  have mem (x) : x ∈ T ↔ ∃ σ : GQ, σ ∘ d = x := hs.mem_toFinset
  have stable (σ : GQ) (x) (hx : x ∈ T) : σ ∘ x ∈ T := by
    obtain ⟨τ, rfl⟩ := (mem x).mp hx
    exact (mem _).mpr ⟨σ * τ, rfl⟩
  have he (k : J) : ∃ q : ℚ, algebraMap ℚ qbar q = ∑ x ∈ T, x k := by
    apply (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr
    intro σ
    rw [map_sum]
    exact Finset.sum_bij' (fun x _ => σ ∘ x) (fun x _ => σ.symm ∘ x)
      (stable _) (stable _) (fun x _ => funext fun i => σ.symm_apply_apply (x i))
      (fun x _ => funext fun i => σ.apply_symm_apply (x i)) (fun _ _ => rfl)
  choose q hq using he
  have hzero : ∑ k, q k • u k = 0 := by
    have e (k) : q k • u k = ∑ x ∈ T, (x k) • u k := by
      rw [← IsScalarTower.algebraMap_smul qbar (q k), hq, Finset.sum_smul]
    simp_rw [e]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun x hx => ?_
    obtain ⟨σ, rfl⟩ := (mem x).mp hx
    simp only [Function.comp_apply, d, map_mul, mul_smul, ← Finset.smul_sum, hb, smul_zero]
  have h1 : ∀ x ∈ T, x j = 1 := by
    intro x hx
    obtain ⟨σ, rfl⟩ := (mem x).mp hx
    simp [d, hj]
  have hcard : 0 < T.card := Finset.card_pos.mpr ⟨d, (mem _).mpr ⟨1, rfl⟩⟩
  have h := hq j
  rw [Fintype.linearIndependent_iff.mp hu q hzero j, map_zero,
    Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one] at h
  exact (Nat.cast_ne_zero.mpr hcard.ne') h.symm

variable {y : ι → ℂ}

private theorem rational_pencil (hy : LinearIndependent qbar y)
    (u : J → V) (w : K → V) (a : ι → J → K → ℚ) (hu : LinearIndependent ℚ u)
    (ha : ∀ j i, ∑ k, a i j k • w k = y i • u j) (x : ι → qbar) (hx : x ≠ 0) :
    LinearIndependent qbar (fun j k => ∑ i, x i * algebraMap ℚ qbar (a i j k)) := by
  refine Fintype.linearIndependent_iff.mpr fun b hb => conjugate_relations hu ?_
  intro σ
  have hs : ∑ j, (σ (b j)) • (fun k => ∑ i, σ (x i) * algebraMap ℚ qbar (a i j k)) = 0 := by
    funext k
    simpa [Finset.sum_apply] using congrArg σ (congrFun hb k)
  have hne : ∑ i, σ (x i) • y i ≠ 0 := by
    intro h
    apply hx
    exact funext fun i => (map_eq_zero_iff σ σ.injective).mp
      (Fintype.linearIndependent_iff.mp hy (fun i => σ (x i)) h i)
  have he := congrArg (Fintype.linearCombination qbar w) hs
  rw [map_sum, map_zero] at he
  have he' (j) : Fintype.linearCombination qbar w
      (fun k => ∑ i, σ (x i) * algebraMap ℚ qbar (a i j k)) =
        (∑ i, σ (x i) • y i) • u j := synthesize_columns (ha j) (fun i => σ (x i))
  simp_rw [map_smul, he', smul_comm (σ _) (∑ i, σ (x i) • y i), ← Finset.smul_sum] at he
  exact (smul_eq_zero.mp he).resolve_left hne

/-- The same rank loss as over the algebraic closure, measured on the
rational spaces. The coefficient field need only contain the rationals. -/
theorem rational_rank_increment {L : Type} [Field L] [Algebra ℚ L] [Algebra L ℂ]
    [Module L V] [IsScalarTower L ℂ V] [IsScalarTower ℚ L V]
    (hy : LinearIndependent qbar y) {c : ι → L} (hc : c ≠ 0) (hcy : ∑ i, c i • y i = 0)
    (U W : Submodule ℚ V) [Module.Finite ℚ U] [Module.Finite ℚ W]
    (h : ∀ i, ∀ u ∈ U, y i • u ∈ W) :
    finrank L (Submodule.span L (W : Set V)) + finrank ℚ U ≤ finrank ℚ W := by
  apply rank_increment_of_columns hcy U W h
  intro J K _ _ u w a hu ha
  have hn : (fun i => algebraMap L ℂ (c i)) ≠ 0 := by
    intro hz
    exact hc (funext fun i => (map_eq_zero_iff _ (algebraMap L ℂ).injective).mp (congrFun hz i))
  have hp := pencil_independent (fun i j k => algebraMap ℚ qbar (a i j k))
    (rational_pencil hy u w a hu ha) hn
  refine Fintype.linearIndependent_iff.mpr fun b hb j => ?_
  apply (map_eq_zero_iff _ (algebraMap L ℂ).injective).mp
  refine Fintype.linearIndependent_iff.mp hp (fun j => algebraMap L ℂ (b j)) ?_ j
  funext k
  simpa [Finset.sum_apply, Algebra.smul_def] using congrArg (algebraMap L ℂ) (congrFun hb k)

end TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables.RadixActions
