import TruthMines.ClassGroupsMalleFieldCounting.HierarchyAndTowerReductions
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Basis
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Fin.VecNotation

/-!
# Galois Cycle-Index Bounds, High-Index Empty Loci, and Unconditional Small-Degree Proofs (`d = 1, 2`) for `ClassGroupsAndFields`

This module analyzes the permutation cycle-index invariant `CountingFields.index` and establishes
unconditional special cases and empty-locus theorems for `ClassGroupsAndFields.lean`:

1. **Cycle-Orbit Algebra of `index K σ` and High-Index Empty-Locus Theorem**
   (`permCycleIndex_add_card_cycleType_eq_support`,
    `permCycleIndex_eq_zero_iff`,
    `permCycleIndex_le_card_sub_one`,
    `index_le_finrank_sub_one`,
    `exists_aut_index_pos_of_two_le_finrank`,
    `malle_set_empty_of_two_le_finrank_le_a`,
    `minkowski_exponential_empty_locus`):
   - For any permutation `π` of a finite `d`-element set, `∑_{c ∈ cycleType} (c - 1)` equals
     `π.support.card - π.cycleType.card`, vanishes iff `π = 1`, equals `1` iff `π.cycleType = {2}`
     (a single transposition), and never exceeds `d - 1`.
   - On `K : Subfields` with `2 ≤ finrank ℚ K.1 = d`, `InfiniteGalois.mem_bot_iff_fixed` produces
     `σ : Gal(ℚ̄ / ℚ)` moving `K.1 ↪ ℚ̄`, so `1 ≤ index K σ ≤ d - 1`. Consequently, whenever
     `2 ≤ d ≤ a`, the Malle locus `{K | finrank ℚ K.1 = d ∧ |(discr K.1 : ℝ)| ≤ X ∧ ∀ σ, index K σ = 0 ∨ a ≤ index K σ}`
     is **empty (`= ∅`)**, settling `MalleUpperWith` unconditionally (with bound `0`) for all
     `2 ≤ d ≤ a`.
   - By Minkowski's exponential lower bound (`NumberField.abs_discr_ge`), the degree-`d`
     discriminant locus `{K | finrank ℚ K.1 = d ∧ |(discr K.1 : ℝ)| ≤ X}` is also **empty (`= ∅`)**
     whenever `2 ≤ d` and `X < (4 / 9) * (3 * π / 4) ^ d`.

2. **Unconditional Proof of All Five `ClassGroupsAndFields` Statements at Degree `d = 1`**
   (`degree_one_subfields_eq_singleton_bot`,
    `degree_one_discr_and_classNumber_eq_one`,
    `degree_one_all_five_bounds_sharp`):
   proves `{K : Subfields | finrank ℚ K.1 = 1} = {⟨⊥, inferInstance⟩}` (exact cardinality `1`) and
   `discr K = 1 ∧ Nat.card (ClassGroup (𝓞 K)) = 1` for every number field `K` of degree `1`,
   settling all five bounds `(a)–(e)` at `d = 1` unconditionally with sharp constant `1`.

3. **Unconditional Proof of All Four Field-Counting Conjectures `(a)–(d)` at Degree `d = 2`
   (Quadratic Number Fields)**
   (`quadratic_subfield_eq_adjoin_sqrt_discr`,
    `quadratic_signed_discr_unique`,
    `quadratic_discriminant_multiplicity_le_two`,
    `quadratic_unramified_outside_le_two_pow`,
    `quadratic_all_four_counts_fiveExponentials`):
   - Proves from pure linear algebra on `NumberField.integralBasis K.1` that every quadratic
     subfield `K : Subfields` (`finrank ℚ K.1 = 2`) contains `z ∈ K.1` with `z ≠ 0`,
     `z ^ 2 = (discr K.1 : AlgebraicClosure ℚ)`, and `K.1 = IntermediateField.adjoin ℚ {z}`.
   - Deduces signed quadratic discriminant uniqueness (`≤ 1` subfield per `Δ ∈ ℤ`), sharp unsigned
     multiplicity (`≤ 2` subfields per `D = |Δ_K| ≥ 1`), linear count `≤ 2 * X`, and the exact
     unramified-outside count `≤ 2 ^ (m.primeFactors.card + 1) ≤ 2 ^ (2 ^ (g + 1) + 1) * m ^ (1 / (g + 1))`,
     settling `(a)`, `(b)`, `(c)`, and `(d)` of `CountsFiveExponentials` unconditionally at `d = 2`
     across all `g : ℕ`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.ClassGroupsMalleFieldCounting

open NumberField Module
open scoped BigOperators Classical IntermediateField Matrix

noncomputable section

section MalleCycleIndexTheory

/-- Cycle-index functional `∑_{c ∈ π.cycleType} (c - 1)` for a permutation `π` of a finite type `α`. -/
def permCycleIndex {α : Type*} [Fintype α] [DecidableEq α] (π : Equiv.Perm α) : ℕ :=
  (Multiset.map (· - 1) π.cycleType).sum

private lemma multiset_sum_sub_one_add_card :
    ∀ (M : Multiset ℕ), (∀ c ∈ M, 1 ≤ c) → (M.map (· - 1)).sum + M.card = M.sum := by
  intro M
  induction M using Multiset.induction_on with
  | empty =>
    intro _
    simp
  | cons a M' ih =>
    intro h1
    have ha1 : 1 ≤ a := h1 a (Multiset.mem_cons_self a M')
    have hM1 : ∀ c ∈ M', 1 ≤ c := fun c hc => h1 c (Multiset.mem_cons_of_mem hc)
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons]
    have hstep := ih hM1
    omega

/-- **Exact Cycle-Orbit Identity**:
`permCycleIndex π + π.cycleType.card = π.support.card`. -/
theorem permCycleIndex_add_card_cycleType_eq_support {α : Type*} [Fintype α] [DecidableEq α]
    (π : Equiv.Perm α) :
    permCycleIndex π + π.cycleType.card = π.support.card := by
  unfold permCycleIndex
  rw [multiset_sum_sub_one_add_card π.cycleType
    (fun c hc => le_trans (by decide : 1 ≤ 2) (Equiv.Perm.two_le_of_mem_cycleType hc))]
  exact Equiv.Perm.sum_cycleType π

/-- `permCycleIndex π = 0` if and only if `π = 1`. -/
theorem permCycleIndex_eq_zero_iff {α : Type*} [Fintype α] [DecidableEq α]
    (π : Equiv.Perm α) :
    permCycleIndex π = 0 ↔ π = 1 := by
  constructor
  · intro h0
    by_contra hne
    have hct_ne : π.cycleType ≠ 0 := mt Equiv.Perm.cycleType_eq_zero.mp hne
    obtain ⟨c, hc⟩ := Multiset.exists_mem_of_ne_zero hct_ne
    have hc2 : 2 ≤ c := Equiv.Perm.two_le_of_mem_cycleType hc
    have hmem : c - 1 ∈ Multiset.map (· - 1) π.cycleType := Multiset.mem_map_of_mem (· - 1) hc
    have hle : c - 1 ≤ (Multiset.map (· - 1) π.cycleType).sum := Multiset.le_sum_of_mem hmem
    unfold permCycleIndex at h0
    omega
  · rintro rfl
    simp [permCycleIndex]

/-- `permCycleIndex π = 1` if and only if `π.cycleType = {2}` (a single transposition). -/
theorem permCycleIndex_eq_one_iff_cycleType_two {α : Type*} [Fintype α] [DecidableEq α]
    (π : Equiv.Perm α) :
    permCycleIndex π = 1 ↔ π.cycleType = {2} := by
  constructor
  · intro h1
    have hne : π ≠ 1 := by
      intro htriv
      have h0 : permCycleIndex π = 0 := (permCycleIndex_eq_zero_iff π).mpr htriv
      omega
    have hct_ne : π.cycleType ≠ 0 := mt Equiv.Perm.cycleType_eq_zero.mp hne
    obtain ⟨c, hc⟩ := Multiset.exists_mem_of_ne_zero hct_ne
    obtain ⟨M', hM'⟩ := Multiset.exists_cons_of_mem hc
    have hc2 : 2 ≤ c := Equiv.Perm.two_le_of_mem_cycleType hc
    have hM'_zero : M' = 0 := by
      by_contra hM'_ne
      obtain ⟨c', hc'⟩ := Multiset.exists_mem_of_ne_zero hM'_ne
      have hc'2 : 2 ≤ c' :=
        Equiv.Perm.two_le_of_mem_cycleType (hM' ▸ Multiset.mem_cons_of_mem hc')
      obtain ⟨M'', rfl⟩ := Multiset.exists_cons_of_mem hc'
      unfold permCycleIndex at h1
      rw [hM'] at h1
      simp only [Multiset.map_cons, Multiset.sum_cons] at h1
      omega
    subst hM'_zero
    unfold permCycleIndex at h1
    rw [hM'] at h1
    simp only [Multiset.map_cons, Multiset.map_zero, Multiset.sum_cons, Multiset.sum_zero] at h1
    have hc_eq : c = 2 := by omega
    subst hc_eq
    exact hM'
  · intro hct
    unfold permCycleIndex
    rw [hct]
    simp

/-- For every permutation `π` of a finite type `α`, `permCycleIndex π ≤ Fintype.card α - 1`. -/
theorem permCycleIndex_le_card_sub_one {α : Type*} [Fintype α] [DecidableEq α]
    (π : Equiv.Perm α) :
    permCycleIndex π ≤ Fintype.card α - 1 := by
  by_cases h1 : π = 1
  · rw [(permCycleIndex_eq_zero_iff π).mpr h1]
    exact Nat.zero_le _
  · have hct_ne : π.cycleType ≠ 0 := mt Equiv.Perm.cycleType_eq_zero.mp h1
    obtain ⟨c, hc⟩ := Multiset.exists_mem_of_ne_zero hct_ne
    have hcard_pos : 1 ≤ π.cycleType.card := by
      obtain ⟨M', hM'⟩ := Multiset.exists_cons_of_mem hc
      rw [hM', Multiset.card_cons]
      omega
    have hsupp : π.support.card ≤ Fintype.card α := Finset.card_le_univ _
    have hident := permCycleIndex_add_card_cycleType_eq_support π
    omega

/-- Exact cardinality of `K.1 →ₐ[ℚ] AlgebraicClosure ℚ` for `K : Subfields`. -/
theorem card_embeddings_eq_finrank (K : Subfields) :
    Fintype.card (K.1 →ₐ[ℚ] AlgebraicClosure ℚ) = finrank ℚ K.1 :=
  AlgHom.card ℚ K.1 (AlgebraicClosure ℚ)

/-- Universal upper bound `index K σ ≤ finrank ℚ K.1 - 1` on `ClassGroupsAndFields.CountingFields.index`. -/
theorem index_le_finrank_sub_one (K : Subfields)
    (σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) :
    index K σ ≤ finrank ℚ K.1 - 1 := by
  have hbound :=
    permCycleIndex_le_card_sub_one
      (AlgEquiv.arrowCongr (AlgEquiv.refl : K.1 ≃ₐ[ℚ] K.1) σ)
  rw [card_embeddings_eq_finrank K] at hbound
  exact hbound

/-- Every subfield `K : Subfields` of degree `2 ≤ finrank ℚ K.1` admits an automorphism
`σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ` with `1 ≤ index K σ ≤ finrank ℚ K.1 - 1`. -/
theorem exists_aut_index_pos_of_two_le_finrank (K : Subfields)
    (hdeg : 2 ≤ finrank ℚ K.1) :
    ∃ σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ,
      1 ≤ index K σ ∧ index K σ ≤ finrank ℚ K.1 - 1 := by
  have hne_bot : K.1 ≠ ⊥ := by
    intro hbot
    have h1 : finrank ℚ K.1 = 1 := by
      rw [hbot]
      exact IntermediateField.finrank_bot
    omega
  have hnot_le : ¬ (K.1 ≤ (⊥ : IntermediateField ℚ (AlgebraicClosure ℚ))) :=
    fun hle => hne_bot (le_antisymm hle bot_le)
  obtain ⟨x, hxK, hx_not_bot⟩ : ∃ x ∈ K.1, x ∉ (⊥ : IntermediateField ℚ (AlgebraicClosure ℚ)) := by
    by_contra hall
    apply hnot_le
    intro x hx
    exact Classical.not_not.mp fun hnb => hall ⟨x, hx, hnb⟩
  have hnot_fixed : ¬ ∀ f : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ, f x = x :=
    mt (InfiniteGalois.mem_bot_iff_fixed x).mpr hx_not_bot
  obtain ⟨σ, hσx⟩ := Classical.not_forall.mp hnot_fixed
  refine ⟨σ, ?_, index_le_finrank_sub_one K σ⟩
  have hperm_ne : AlgEquiv.arrowCongr (AlgEquiv.refl : K.1 ≃ₐ[ℚ] K.1) σ ≠ 1 := by
    intro htriv
    have hhom := Equiv.Perm.ext_iff.mp htriv K.1.val
    have happ := DFunLike.congr_fun hhom (⟨x, hxK⟩ : K.1)
    exact hσx happ
  have hidx_ne : index K σ ≠ 0 := by
    intro h0
    exact hperm_ne ((permCycleIndex_eq_zero_iff _).mp h0)
  omega

/-- **Malle High-Index Empty-Locus Theorem**:
for all `2 ≤ d ≤ a` and every `X : ℝ`, no degree-`d` subfield satisfies
`∀ σ, index K σ = 0 ∨ a ≤ index K σ`; the Malle locus is **literally empty (`= ∅`)**. -/
theorem malle_set_empty_of_two_le_finrank_le_a {d a : ℕ} (hd : 2 ≤ d) (hda : d ≤ a) (X : ℝ) :
    {K : Subfields | finrank ℚ K.1 = d ∧ |(discr K.1 : ℝ)| ≤ X ∧
      ∀ σ, index K σ = 0 ∨ a ≤ index K σ} = ∅ := by
  ext K
  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
  intro hdeg _ hall
  obtain ⟨σ, h1, hhi⟩ := exists_aut_index_pos_of_two_le_finrank K (hdeg ▸ hd)
  rcases hall σ with h0 | ha
  · omega
  · omega

/-- **Minkowski Exponential Empty-Locus Theorem**:
for every `2 ≤ d` and every `X < (4 / 9 : ℝ) * (3 * Real.pi / 4) ^ d`, the degree-`d` bounded
discriminant set `{K : Subfields | finrank ℚ K.1 = d ∧ |(discr K.1 : ℝ)| ≤ X}` is **empty (`= ∅`)**. -/
theorem minkowski_exponential_empty_locus {d : ℕ} (hd : 2 ≤ d) {X : ℝ}
    (hX : X < (4 / 9 : ℝ) * (3 * Real.pi / 4) ^ d) :
    {K : Subfields | finrank ℚ K.1 = d ∧ |(discr K.1 : ℝ)| ≤ X} = ∅ := by
  ext K
  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
  intro hdeg hbdd
  have hgt1 : 1 < finrank ℚ K.1 := by omega
  have hmink : (4 / 9 : ℝ) * (3 * Real.pi / 4) ^ finrank ℚ K.1 ≤ |(discr K.1 : ℝ)| := by
    exact_mod_cast NumberField.abs_discr_ge (K := K.1) hgt1
  rw [hdeg] at hmink
  linarith

end MalleCycleIndexTheory

section DegreeOneUnconditional

/-- The unique degree-`1` subfield inside `AlgebraicClosure ℚ` is `⊥` (`ℚ`). -/
theorem degree_one_subfields_eq_singleton_bot :
    {K : Subfields | finrank ℚ K.1 = 1} = {⟨⊥, inferInstance⟩} := by
  ext ⟨L, hL⟩
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Subtype.mk.injEq]
  constructor
  · intro h1
    have : FiniteDimensional ℚ L := hL
    have hbot : finrank ℚ (⊥ : IntermediateField ℚ (AlgebraicClosure ℚ)) = finrank ℚ L := by
      rw [IntermediateField.finrank_bot, h1]
    exact (IntermediateField.eq_of_le_of_finrank_eq bot_le hbot).symm
  · rintro rfl
    exact IntermediateField.finrank_bot

/-- Every number field `K` of degree `finrank ℚ K = 1` is ring-isomorphic to `ℚ`, has absolute
discriminant `discr K = 1`, has `classNumber K = 1`, and has trivial `l`-torsion class subgroup
for every `l : ℕ`. -/
theorem degree_one_discr_and_classNumber_eq_one
    (K : Type*) [Field K] [NumberField K] (hdeg : finrank ℚ K = 1) :
    discr K = 1 ∧
    NumberField.classNumber K = 1 ∧
    ∀ l : ℕ, Nat.card {c : ClassGroup (𝓞 K) // c ^ l = 1} = 1 := by
  let φ : ℚ →ₗ[ℚ] K := Algebra.linearMap ℚ K
  have hinj : Function.Injective φ := RingHom.injective (algebraMap ℚ K)
  have hrange_dim : finrank ℚ (LinearMap.range φ) = finrank ℚ K := by
    rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_self, hdeg]
  have hrange_top : LinearMap.range φ = ⊤ := Submodule.eq_top_of_finrank_eq hrange_dim
  have hsurj : Function.Surjective (algebraMap ℚ K) := fun y =>
    LinearMap.mem_range.mp (hrange_top.symm ▸ Submodule.mem_top)
  let e : ℚ ≃+* K := RingEquiv.ofBijective (algebraMap ℚ K) ⟨hinj, hsurj⟩
  have hdiscr : discr K = 1 := by
    rw [← NumberField.discr_eq_discr_of_ringEquiv ℚ e, NumberField.discr_rat]
  have hplaces : NumberField.InfinitePlace.nrComplexPlaces K = 0 := by
    have hsum := NumberField.InfinitePlace.card_add_two_mul_card_eq_rank K
    omega
  have hpid : IsPrincipalIdealRing (𝓞 K) := by
    apply RingOfIntegers.isPrincipalIdealRing_of_abs_discr_lt
    rw [hdiscr, hplaces, hdeg]
    norm_num
  have hcn : NumberField.classNumber K = 1 :=
    (NumberField.classNumber_eq_one_iff).mpr hpid
  refine ⟨hdiscr, hcn, fun l => ?_⟩
  have hcard_cg : Fintype.card (ClassGroup (𝓞 K)) = 1 := hcn
  have hsub : Subsingleton (ClassGroup (𝓞 K)) :=
    Fintype.card_le_one_iff_subsingleton.mp (by omega)
  rw [Nat.card_eq_fintype_card, Fintype.card_eq_one_iff]
  exact ⟨⟨1, one_pow l⟩, fun x => Subtype.ext (@Subsingleton.elim _ hsub x.1 1)⟩

/-- **Unconditional Sharp Degree-`1` Theorem**:
all five bounds `(a)–(e)` of `ClassGroupsAndFields.lean` hold unconditionally at `d = 1` across
all `g, m, D, a, l` and `X ≥ 1` with sharp leading constant `C = 1`. -/
theorem degree_one_all_five_bounds_sharp :
    (∀ g m : ℕ, 0 < m →
      AtMost {K : Subfields | finrank ℚ K.1 = 1 ∧
        ∀ p : ℕ, p.Prime → (p : ℤ) ∣ discr K.1 → p ∣ m}
        ((m : ℝ) ^ (1 / (g + 1 : ℝ)))) ∧
    (∀ g D : ℕ, 0 < D →
      AtMost {K : Subfields | finrank ℚ K.1 = 1 ∧ (discr K.1).natAbs = D}
        ((D : ℝ) ^ (1 / (g + 1 : ℝ)))) ∧
    (∀ (g : ℕ) (X : ℝ), 1 ≤ X →
      AtMost {K : Subfields | finrank ℚ K.1 = 1 ∧ |(discr K.1 : ℝ)| ≤ X}
        (X ^ (1 + 1 / (g + 1 : ℝ)))) ∧
    (∀ (a g : ℕ), 0 < a → ∀ X : ℝ, 1 ≤ X →
      AtMost {K : Subfields | finrank ℚ K.1 = 1 ∧ |(discr K.1 : ℝ)| ≤ X ∧
        ∀ σ, index K σ = 0 ∨ a ≤ index K σ}
        (X ^ (1 / (a : ℝ) + 1 / (g + 1 : ℝ)))) ∧
    (∀ (l g : ℕ) (K : Type) [Field K] [NumberField K], finrank ℚ K = 1 →
      (Nat.card {c : ClassGroup (𝓞 K) // c ^ l = 1} : ℝ) ≤
        |(discr K : ℝ)| ^ (1 / (g + 1 : ℝ))) := by
  have hbase : AtMost {K : Subfields | finrank ℚ K.1 = 1} 1 := by
    rw [degree_one_subfields_eq_singleton_bot]
    refine ⟨Set.finite_singleton _, ?_⟩
    simp
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro g m hm
    have h1 : (1 : ℝ) ≤ (m : ℝ) ^ (1 / (g + 1 : ℝ)) :=
      Real.one_le_rpow (by exact_mod_cast hm) (by positivity)
    exact atMost_mono hbase (fun _ h => h.1) h1
  · intro g D hD
    have h1 : (1 : ℝ) ≤ (D : ℝ) ^ (1 / (g + 1 : ℝ)) :=
      Real.one_le_rpow (by exact_mod_cast hD) (by positivity)
    exact atMost_mono hbase (fun _ h => h.1) h1
  · intro g X hX
    have h1 : (1 : ℝ) ≤ X ^ (1 + 1 / (g + 1 : ℝ)) :=
      Real.one_le_rpow hX (by positivity)
    exact atMost_mono hbase (fun _ h => h.1) h1
  · intro a g _ha X hX
    have h1 : (1 : ℝ) ≤ X ^ (1 / (a : ℝ) + 1 / (g + 1 : ℝ)) :=
      Real.one_le_rpow hX (by positivity)
    exact atMost_mono hbase (fun _ h => h.1) h1
  · intro l g K _ _ hdeg
    obtain ⟨hdisc, _, htors⟩ := degree_one_discr_and_classNumber_eq_one K hdeg
    rw [htors l, hdisc]
    simp

end DegreeOneUnconditional

section QuadraticFieldClassification

private lemma fin2_trace_compute {F : Type*} [Field F] [Algebra ℚ F]
    (b : Module.Basis (Fin 2) ℚ F) {y : F} {c : ℚ}
    (hb0 : b 0 = 1) (hb1 : b 1 = y) (hy2 : y * y = algebraMap ℚ F c) :
    Algebra.discr ℚ b = 4 * c := by
  have hrepr1 : b.repr 1 = Finsupp.single 0 (1 : ℚ) := by
    rw [← hb0, Module.Basis.repr_self]
  have hrepry : b.repr y = Finsupp.single 1 (1 : ℚ) := by
    rw [← hb1, Module.Basis.repr_self]
  have hrepry2 : b.repr (y * y) = Finsupp.single 0 c := by
    rw [hy2, Algebra.algebraMap_eq_smul_one, map_smul, hrepr1, Finsupp.smul_single, smul_eq_mul,
      mul_one]
  have htr1 : Algebra.trace ℚ F 1 = 2 := by
    rw [Algebra.trace_eq_matrix_trace b]
    simp
  have htry : Algebra.trace ℚ F y = 0 := by
    rw [Algebra.trace_eq_matrix_trace b]
    simp [Matrix.trace, Fin.sum_univ_two, Algebra.leftMulMatrix_eq_repr_mul, hb0, hb1,
      hrepry, hrepry2]
  have htry2 : Algebra.trace ℚ F (y * y) = 2 * c := by
    rw [hy2, Algebra.algebraMap_eq_smul_one, map_smul, htr1, smul_eq_mul, mul_comm]
  rw [Algebra.discr_def, Matrix.det_fin_two]
  simp only [Algebra.traceMatrix_apply, Algebra.traceForm_apply, hb0, hb1,
    one_mul, mul_one, htr1, htry, htry2]
  ring

/-- **Fundamental Quadratic Subfield Structure Theorem**:
every quadratic subfield `K : Subfields` (`finrank ℚ K.1 = 2`) contains an element
`z : AlgebraicClosure ℚ` such that `z ∈ K.1`, `z ∉ (⊥ : IntermediateField ℚ (AlgebraicClosure ℚ))`,
`z ^ 2 = (discr K.1 : AlgebraicClosure ℚ)`, and `K.1 = ℚ⟮z⟯`. -/
theorem quadratic_subfield_eq_adjoin_sqrt_discr (K : Subfields)
    (hdeg : finrank ℚ K.1 = 2) :
    ∃ z : AlgebraicClosure ℚ,
      z ∈ K.1 ∧
      z ∉ (⊥ : IntermediateField ℚ (AlgebraicClosure ℚ)) ∧
      z ^ 2 = (discr K.1 : AlgebraicClosure ℚ) ∧
      K.1 = ℚ⟮z⟯ := by
  have : FiniteDimensional ℚ K.1 := K.2
  -- 1. Pick x ∈ K.1 \ ⊥
  have hne_bot : K.1 ≠ ⊥ := by
    intro hbot
    have h1 : finrank ℚ K.1 = 1 := by
      rw [hbot]; exact IntermediateField.finrank_bot
    omega
  obtain ⟨x_alg, hxK, hx_not_bot⟩ :
      ∃ x ∈ K.1, x ∉ (⊥ : IntermediateField ℚ (AlgebraicClosure ℚ)) := by
    by_contra hall
    apply hne_bot
    refine le_antisymm (fun x hx => ?_) bot_le
    exact Classical.not_not.mp fun hnb => hall ⟨x, hx, hnb⟩
  let x : K.1 := ⟨x_alg, hxK⟩
  have hx_not_rat : ∀ q : ℚ, algebraMap ℚ K.1 q ≠ x := by
    intro q hq
    apply hx_not_bot
    rw [IntermediateField.mem_bot]
    refine ⟨q, ?_⟩
    exact congrArg Subtype.val hq
  -- 2. Build ℚ-basis ![1, x] of K.1
  have hlin_x : LinearIndependent ℚ (![1, x] : Fin 2 → K.1) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hg
    have hg1 : g 1 = 0 := by
      by_contra h1
      have hxeq : algebraMap ℚ K.1 (-g 0 / g 1) = x := by
        rw [Algebra.algebraMap_eq_smul_one]
        apply smul_right_injective K.1 h1
        dsimp
        rw [smul_smul, mul_div_cancel₀ _ h1, neg_smul]
        linear_combination -hg
      exact hx_not_rat (-g 0 / g 1) hxeq
    have hg0 : g 0 = 0 := by
      rw [hg1, zero_smul, add_zero, ← Algebra.algebraMap_eq_smul_one] at hg
      exact (RingHom.injective (algebraMap ℚ K.1)) (hg.trans (map_zero _).symm)
    fin_cases i
    · exact hg0
    · exact hg1
  let bx : Module.Basis (Fin 2) ℚ K.1 :=
    basisOfLinearIndependentOfCardEqFinrank hlin_x (by simp [hdeg])
  have hbx0 : bx 0 = 1 := by simp [bx, basisOfLinearIndependentOfCardEqFinrank]
  have hbx1 : bx 1 = x := by simp [bx, basisOfLinearIndependentOfCardEqFinrank]
  -- 3. Expand x * x in basis ![1, x] and complete the square: y = 2 • x - r₁ • 1
  let r₀ : ℚ := bx.repr (x * x) 0
  let r₁ : ℚ := bx.repr (x * x) 1
  have hxx : x * x = r₀ • (1 : K.1) + r₁ • x := by
    conv_lhs => rw [← bx.sum_repr (x * x)]
    rw [Fin.sum_univ_two, hbx0, hbx1]
  let y : K.1 := (2 : ℚ) • x - r₁ • (1 : K.1)
  let c : ℚ := 4 * r₀ + r₁ ^ 2
  have hy2 : y * y = algebraMap ℚ K.1 c := by
    rw [Algebra.algebraMap_eq_smul_one]
    simp only [y, c, Algebra.smul_def]
    have hxx' : x * x = algebraMap ℚ K.1 r₀ * 1 + algebraMap ℚ K.1 r₁ * x := by
      simpa [Algebra.smul_def] using hxx
    simp only [map_ofNat, map_add, map_mul, map_pow]
    linear_combination 4 * hxx'
  have hy_not_rat : ∀ q : ℚ, algebraMap ℚ K.1 q ≠ y := by
    intro q hq
    apply hx_not_rat ((q + r₁) / 2)
    have hq' : algebraMap ℚ K.1 q = algebraMap ℚ K.1 2 * x - algebraMap ℚ K.1 r₁ * 1 := by
      simpa [y, Algebra.smul_def] using hq
    have hhalf :
        algebraMap ℚ K.1 ((q + r₁) / 2) =
          (algebraMap ℚ K.1 q + algebraMap ℚ K.1 r₁) * (algebraMap ℚ K.1 2)⁻¹ := by
      simp [div_eq_mul_inv]
    rw [hhalf]
    have h2ne : (algebraMap ℚ K.1 2) ≠ 0 := by norm_num
    apply mul_right_cancel₀ h2ne
    rw [mul_assoc, inv_mul_cancel₀ h2ne, mul_one]
    linear_combination hq'
  -- 4. Build ℚ-basis ![1, y] of K.1 and compute Algebra.discr ℚ by = 4 * c
  have hlin_y : LinearIndependent ℚ (![1, y] : Fin 2 → K.1) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hg
    have hg1 : g 1 = 0 := by
      by_contra h1
      have hyeq : algebraMap ℚ K.1 (-g 0 / g 1) = y := by
        rw [Algebra.algebraMap_eq_smul_one]
        simp only [Algebra.smul_def] at hg ⊢
        have hg1' : (algebraMap ℚ K.1 (g 1)) ≠ 0 :=
          fun h0 => h1 ((RingHom.injective (algebraMap ℚ K.1)) (h0.trans (map_zero _).symm))
        apply mul_right_cancel₀ hg1'
        have hdiv : algebraMap ℚ K.1 (-g 0 / g 1) * algebraMap ℚ K.1 (g 1) =
            -algebraMap ℚ K.1 (g 0) := by
          rw [← map_mul, div_mul_cancel₀ _ h1, map_neg]
        linear_combination hdiv - hg
      exact hy_not_rat (-g 0 / g 1) hyeq
    have hg0 : g 0 = 0 := by
      rw [hg1, zero_smul, add_zero, ← Algebra.algebraMap_eq_smul_one] at hg
      exact (RingHom.injective (algebraMap ℚ K.1)) (hg.trans (map_zero _).symm)
    fin_cases i
    · exact hg0
    · exact hg1
  let by_bas : Module.Basis (Fin 2) ℚ K.1 :=
    basisOfLinearIndependentOfCardEqFinrank hlin_y (by simp [hdeg])
  have hby0 : by_bas 0 = 1 := by simp [by_bas, basisOfLinearIndependentOfCardEqFinrank]
  have hby1 : by_bas 1 = y := by simp [by_bas, basisOfLinearIndependentOfCardEqFinrank]
  have hdiscr_by : Algebra.discr ℚ by_bas = 4 * c :=
    fin2_trace_compute by_bas hby0 hby1 hy2
  -- 5. Compare with NumberField.integralBasis K.1 via toMatrix_map_vecMul
  let bint₀ := NumberField.integralBasis K.1
  let eIdx := bint₀.indexEquiv by_bas
  let bint : Module.Basis (Fin 2) ℚ K.1 := bint₀.reindex eIdx
  have hcoe_discr : (discr K.1 : ℚ) = Algebra.discr ℚ bint := by
    rw [NumberField.coe_discr, ← Algebra.discr_reindex ℚ bint₀ eIdx, ← Module.Basis.coe_reindex]
  let P : Matrix (Fin 2) (Fin 2) ℚ := by_bas.toMatrix bint
  have hvec : by_bas ᵥ* P.map (algebraMap ℚ K.1) = bint :=
    by_bas.toMatrix_map_vecMul bint
  have hdiscr_rel : (discr K.1 : ℚ) = P.det ^ 2 * (4 * c) := by
    rw [hcoe_discr, ← hvec, Algebra.discr_of_matrix_vecMul, hdiscr_by]
  -- 6. Set z_K = algebraMap ℚ K.1 (2 * P.det) * y ∈ K.1
  let z_K : K.1 := algebraMap ℚ K.1 (2 * P.det) * y
  have hzK_sq : z_K ^ 2 = (discr K.1 : K.1) := by
    have hmap := congrArg (algebraMap ℚ K.1) hdiscr_rel
    simp only [map_intCast, map_mul, map_pow, map_ofNat] at hmap
    calc z_K ^ 2
        = (algebraMap ℚ K.1 2) ^ 2 * (algebraMap ℚ K.1 P.det) ^ 2 * (y * y) := by
          simp only [z_K, map_mul]; ring
      _ = (algebraMap ℚ K.1 P.det) ^ 2 * (4 * algebraMap ℚ K.1 c) := by
          rw [hy2]; simp only [map_ofNat]; ring
      _ = (discr K.1 : K.1) := hmap.symm
  have hPdet_ne : P.det ≠ 0 := by
    intro h0
    have hd0 : (discr K.1 : ℚ) = 0 := by rw [hdiscr_rel, h0]; ring
    exact NumberField.discr_ne_zero K.1 (by exact_mod_cast hd0)
  let z : AlgebraicClosure ℚ := z_K.1
  have hz_mem : z ∈ K.1 := z_K.2
  have hz_sq : z ^ 2 = (discr K.1 : AlgebraicClosure ℚ) := by
    have hval := congrArg Subtype.val hzK_sq
    simpa [z] using hval
  have hz_not_bot : z ∉ (⊥ : IntermediateField ℚ (AlgebraicClosure ℚ)) := by
    intro hbot
    rw [IntermediateField.mem_bot] at hbot
    obtain ⟨q, hq⟩ := hbot
    apply hy_not_rat (q / (2 * P.det))
    have h2P_ne : (2 * P.det : ℚ) ≠ 0 := mul_ne_zero two_ne_zero hPdet_ne
    have hqK : algebraMap ℚ K.1 q = z_K := Subtype.ext hq
    have h2PK_ne : algebraMap ℚ K.1 (2 * P.det) ≠ 0 :=
      fun h0 => h2P_ne ((RingHom.injective (algebraMap ℚ K.1)) (h0.trans (map_zero _).symm))
    apply mul_left_cancel₀ h2PK_ne
    rw [← map_mul, mul_div_cancel₀ _ h2P_ne, hqK]
  -- 7. Deduce K.1 = ℚ⟮z⟯ from 1 < finrank ℚ ℚ⟮z⟯ ≤ finrank ℚ K.1 = 2
  have hadj_le : ℚ⟮z⟯ ≤ K.1 :=
    IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr hz_mem)
  have hadj_ne_bot : (ℚ⟮z⟯ : IntermediateField ℚ (AlgebraicClosure ℚ)) ≠ ⊥ := by
    intro hbot
    apply hz_not_bot
    rw [← hbot]
    exact IntermediateField.mem_adjoin_simple_self ℚ z
  let ι : ℚ⟮z⟯ →ₗ[ℚ] K.1 := (IntermediateField.inclusion hadj_le).toLinearMap
  have hι_inj : Function.Injective ι :=
    fun _ _ hab => Subtype.ext (congrArg (Subtype.val : K.1 → AlgebraicClosure ℚ) hab)
  have : FiniteDimensional ℚ ℚ⟮z⟯ := FiniteDimensional.of_injective ι hι_inj
  have hfin_le : finrank ℚ ℚ⟮z⟯ ≤ finrank ℚ K.1 := by
    rw [← LinearMap.finrank_range_of_inj hι_inj]
    exact Submodule.finrank_le (LinearMap.range ι)
  have hfin_gt1 : 1 < finrank ℚ ℚ⟮z⟯ := by
    have hpos : 0 < finrank ℚ ℚ⟮z⟯ := Module.finrank_pos
    by_contra hle1
    have h1 : finrank ℚ ℚ⟮z⟯ = 1 := by omega
    have hbot_eq : (⊥ : IntermediateField ℚ (AlgebraicClosure ℚ)) = ℚ⟮z⟯ :=
      IntermediateField.eq_of_le_of_finrank_eq bot_le
        ((IntermediateField.finrank_bot).trans h1.symm)
    exact hadj_ne_bot hbot_eq.symm
  have hfin_eq : finrank ℚ ℚ⟮z⟯ = finrank ℚ K.1 := by omega
  have hK_eq : K.1 = ℚ⟮z⟯ := (IntermediateField.eq_of_le_of_finrank_eq hadj_le hfin_eq).symm
  exact ⟨z, hz_mem, hz_not_bot, hz_sq, hK_eq⟩

private lemma adjoin_neg_eq (w : AlgebraicClosure ℚ) : ℚ⟮-w⟯ = ℚ⟮w⟯ := by
  apply le_antisymm
  · rw [IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
    exact neg_mem (IntermediateField.mem_adjoin_simple_self ℚ w)
  · rw [IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
    simpa using neg_mem (IntermediateField.mem_adjoin_simple_self ℚ (-w))

private lemma adjoin_rat_mul_eq (w : AlgebraicClosure ℚ) {q : ℚ} (hq : q ≠ 0) :
    ℚ⟮(algebraMap ℚ (AlgebraicClosure ℚ) q) * w⟯ = ℚ⟮w⟯ := by
  apply le_antisymm
  · rw [IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
    exact mul_mem (IntermediateField.algebraMap_mem _ q)
      (IntermediateField.mem_adjoin_simple_self ℚ w)
  · rw [IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
    have hinv_mem :
        algebraMap ℚ (AlgebraicClosure ℚ) q⁻¹ ∈
          ℚ⟮algebraMap ℚ (AlgebraicClosure ℚ) q * w⟯ :=
      IntermediateField.algebraMap_mem _ q⁻¹
    have hprod_mem :=
      mul_mem hinv_mem
        (IntermediateField.mem_adjoin_simple_self ℚ (algebraMap ℚ (AlgebraicClosure ℚ) q * w))
    have hcancel :
        algebraMap ℚ (AlgebraicClosure ℚ) q⁻¹ *
          (algebraMap ℚ (AlgebraicClosure ℚ) q * w) = w := by
      rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hq, map_one, one_mul]
    rwa [hcancel] at hprod_mem

/-- **Signed Quadratic Discriminant Uniqueness**:
at most one quadratic subfield `K : Subfields` (`finrank ℚ K.1 = 2`) has `discr K.1 = Δ`. -/
theorem quadratic_signed_discr_unique {K₁ K₂ : Subfields}
    (h1 : finrank ℚ K₁.1 = 2) (h2 : finrank ℚ K₂.1 = 2)
    (hdisc : discr K₁.1 = discr K₂.1) :
    K₁ = K₂ := by
  obtain ⟨z₁, _, _, hz1_sq, hK1⟩ := quadratic_subfield_eq_adjoin_sqrt_discr K₁ h1
  obtain ⟨z₂, _, _, hz2_sq, hK2⟩ := quadratic_subfield_eq_adjoin_sqrt_discr K₂ h2
  have hsq : z₁ ^ 2 = z₂ ^ 2 := by rw [hz1_sq, hdisc, hz2_sq]
  apply Subtype.ext
  rw [hK1, hK2]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with rfl | rfl
  · rfl
  · exact adjoin_neg_eq z₂

private lemma atMost_subsingleton_set {S : Set Subfields}
    (hsub : ∀ K₁ ∈ S, ∀ K₂ ∈ S, K₁ = K₂) :
    AtMost S 1 := by
  by_cases hemp : S = ∅
  · subst hemp
    exact atMost_empty (by norm_num)
  · obtain ⟨K₀, hK₀⟩ := Set.nonempty_iff_ne_empty.mpr hemp
    have heq : S = {K₀} := by
      ext K
      exact ⟨fun hK => Set.mem_singleton_iff.mpr (hsub K hK K₀ hK₀),
             fun hK => (Set.mem_singleton_iff.mp hK) ▸ hK₀⟩
    rw [heq]
    refine ⟨Set.finite_singleton K₀, ?_⟩
    simp

/-- **Sharp Unsigned Quadratic Discriminant Multiplicity `≤ 2`**:
for every positive integer `D > 0`, at most `2` quadratic subfields `K : Subfields` have
`(discr K.1).natAbs = D` (sharp at `D = 8`: `ℚ(√2)` with `Δ = +8` and `ℚ(√-2)` with `Δ = -8`). -/
theorem quadratic_discriminant_multiplicity_le_two (D : ℕ) :
    AtMost {K : Subfields | finrank ℚ K.1 = 2 ∧ (discr K.1).natAbs = D} 2 := by
  let S_pos : Set Subfields := {K | finrank ℚ K.1 = 2 ∧ discr K.1 = (D : ℤ)}
  let S_neg : Set Subfields := {K | finrank ℚ K.1 = 2 ∧ discr K.1 = -(D : ℤ)}
  have hpos : AtMost S_pos 1 :=
    atMost_subsingleton_set fun K₁ h1 K₂ h2 =>
      quadratic_signed_discr_unique h1.1 h2.1 (h1.2.trans h2.2.symm)
  have hneg : AtMost S_neg 1 :=
    atMost_subsingleton_set fun K₁ h1 K₂ h2 =>
      quadratic_signed_discr_unique h1.1 h2.1 (h1.2.trans h2.2.symm)
  have hsub :
      {K : Subfields | finrank ℚ K.1 = 2 ∧ (discr K.1).natAbs = D} ⊆ S_pos ∪ S_neg := by
    rintro K ⟨hdeg, habs⟩
    rcases Int.natAbs_eq (discr K.1) with h | h
    · exact Or.inl ⟨hdeg, by rw [h, habs]⟩
    · exact Or.inr ⟨hdeg, by rw [h, habs]⟩
  have hunion : AtMost (S_pos ∪ S_neg) 2 := by
    refine ⟨hpos.1.union hneg.1, ?_⟩
    have hnc := Set.ncard_union_le S_pos S_neg
    have hnc_real : ((S_pos ∪ S_neg).ncard : ℝ) ≤ (S_pos.ncard : ℝ) + (S_neg.ncard : ℝ) := by
      exact_mod_cast hnc
    linarith [hpos.2, hneg.2]
  exact atMost_mono hunion hsub (le_refl 2)

private lemma squarefree_eq_prod_subset_primeFactors {s m : ℕ}
    (hs_pos : 0 < s) (hs_sqf : Squarefree s) (hm_pos : 0 < m)
    (hprimes : ∀ p : ℕ, p.Prime → p ∣ s → p ∣ m) :
    s.primeFactors ⊆ m.primeFactors ∧ ∏ p ∈ s.primeFactors, p = s := by
  have hsub : s.primeFactors ⊆ m.primeFactors := by
    intro p hp
    have hp_prime := Nat.prime_of_mem_primeFactors hp
    have hp_dvd_s := Nat.dvd_of_mem_primeFactors hp
    exact Nat.mem_primeFactors.mpr ⟨hp_prime, hprimes p hp_prime hp_dvd_s, Nat.ne_of_gt hm_pos⟩
  refine ⟨hsub, ?_⟩
  obtain ⟨k, hk⟩ := Nat.prod_primeFactors_dvd s
  have hk_pos : 0 < k := by
    refine Nat.pos_of_ne_zero fun hk0 => ?_
    rw [hk0, mul_zero] at hk
    omega
  suffices hk1 : k = 1 by
    rw [hk1, mul_one] at hk
    exact hk.symm
  by_contra hkne1
  obtain ⟨q, hq_prime, hq_dvd_k⟩ := Nat.exists_prime_and_dvd hkne1
  have hq_dvd_s : q ∣ s := by
    rw [hk]
    exact dvd_mul_of_dvd_right hq_dvd_k _
  have hq_mem : q ∈ s.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hq_prime, hq_dvd_s, Nat.ne_of_gt hs_pos⟩
  have hq_dvd_prod : q ∣ ∏ p ∈ s.primeFactors, p := Finset.dvd_prod_of_mem _ hq_mem
  have hqq : q * q ∣ s := by
    rw [hk]
    exact mul_dvd_mul hq_dvd_prod hq_dvd_k
  have hq1 : q = 1 := Nat.isUnit_iff.mp (hs_sqf q hqq)
  have hq2 : 2 ≤ q := hq_prime.two_le
  omega

/-- **Exact Quadratic Unramified-Outside Upper Bound `≤ 2 ^ (ω(m) + 1)`**:
for every `m > 0`, the number of quadratic subfields `K : Subfields` (`finrank ℚ K.1 = 2`) whose
discriminant prime divisors all divide `m` is finite and at most `2 ^ (m.primeFactors.card + 1)`. -/
theorem quadratic_unramified_outside_le_two_pow {m : ℕ} (hm : 0 < m) :
    AtMost {K : Subfields | finrank ℚ K.1 = 2 ∧
      ∀ p : ℕ, p.Prime → (p : ℤ) ∣ discr K.1 → p ∣ m}
      ((2 ^ (m.primeFactors.card + 1) : ℕ) : ℝ) := by
  let idxSet : Finset (Bool × Finset ℕ) :=
    (Finset.univ : Finset Bool) ×ˢ m.primeFactors.powerset
  let cell : (Bool × Finset ℕ) → Set Subfields := fun ⟨sgn, A⟩ =>
    {K : Subfields | finrank ℚ K.1 = 2 ∧
      ∃ w : AlgebraicClosure ℚ, K.1 = ℚ⟮w⟯ ∧
        w ^ 2 = if sgn then ((∏ p ∈ A, p : ℕ) : AlgebraicClosure ℚ)
                else -((∏ p ∈ A, p : ℕ) : AlgebraicClosure ℚ)}
  have hcell_one : ∀ idx ∈ idxSet, AtMost (cell idx) 1 := by
    rintro ⟨sgn, A⟩ _
    refine atMost_subsingleton_set ?_
    rintro K₁ ⟨_, w₁, hK₁, hw₁⟩ K₂ ⟨_, w₂, hK₂, hw₂⟩
    apply Subtype.ext
    rw [hK₁, hK₂]
    have hsq : w₁ ^ 2 = w₂ ^ 2 := hw₁.trans hw₂.symm
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with rfl | rfl
    · rfl
    · exact adjoin_neg_eq w₂
  have hcover :
      {K : Subfields | finrank ℚ K.1 = 2 ∧
        ∀ p : ℕ, p.Prime → (p : ℤ) ∣ discr K.1 → p ∣ m} ⊆
        ⋃ idx ∈ idxSet, cell idx := by
    rintro K ⟨hdeg, hram⟩
    obtain ⟨z, _, _, hz_sq, hK_eq⟩ := quadratic_subfield_eq_adjoin_sqrt_discr K hdeg
    have hdisc_ne : discr K.1 ≠ 0 := NumberField.discr_ne_zero K.1
    have habs_pos : 0 < (discr K.1).natAbs := Int.natAbs_pos.mpr hdisc_ne
    obtain ⟨s, q, hs_pos, hq_pos, hsq_eq, hs_sqf⟩ := Nat.sq_mul_squarefree_of_pos habs_pos
    have hs_primes : ∀ p : ℕ, p.Prime → p ∣ s → p ∣ m := by
      intro p hp hps
      apply hram p hp
      apply Int.natCast_dvd.mpr
      rw [← hsq_eq]
      exact dvd_mul_of_dvd_right hps (q ^ 2)
    obtain ⟨hA_sub, hA_prod⟩ :=
      squarefree_eq_prod_subset_primeFactors hs_pos hs_sqf hm hs_primes
    let A : Finset ℕ := s.primeFactors
    have hq_rat_ne : ((q : ℕ) : ℚ)⁻¹ ≠ 0 :=
      inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hq_pos))
    let w : AlgebraicClosure ℚ := algebraMap ℚ (AlgebraicClosure ℚ) ((q : ℕ) : ℚ)⁻¹ * z
    have hK_w : K.1 = ℚ⟮w⟯ := by
      rw [hK_eq]
      exact (adjoin_rat_mul_eq z hq_rat_ne).symm
    have hq_alg_ne : ((q : ℕ) : AlgebraicClosure ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.ne_of_gt hq_pos)
    have hw_From_z : w = ((q : ℕ) : AlgebraicClosure ℚ)⁻¹ * z := by
      simp [w]
    rcases Int.natAbs_eq (discr K.1) with hpos_disc | hneg_disc
    · refine Set.mem_iUnion₂.mpr ⟨(true, A), ?_, ?_⟩
      · exact Finset.mem_product.mpr ⟨Finset.mem_univ true, Finset.mem_powerset.mpr hA_sub⟩
      · refine ⟨hdeg, w, hK_w, ?_⟩
        simp only [↓reduceIte]
        rw [hw_From_z, mul_pow, inv_pow, hz_sq, hpos_disc,
          Int.cast_natCast, ← hsq_eq, ← hA_prod]
        push_cast
        field_simp [hq_alg_ne]
        rfl
    · refine Set.mem_iUnion₂.mpr ⟨(false, A), ?_, ?_⟩
      · exact Finset.mem_product.mpr ⟨Finset.mem_univ false, Finset.mem_powerset.mpr hA_sub⟩
      · refine ⟨hdeg, w, hK_w, ?_⟩
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [hw_From_z, mul_pow, inv_pow, hz_sq, hneg_disc,
          Int.cast_neg, Int.cast_natCast, ← hsq_eq, ← hA_prod]
        push_cast
        field_simp [hq_alg_ne]
        rfl
  have hbi := atMost_biUnion_finset idxSet cell (fun _ => (1 : ℝ)) hcell_one
  have hcard_idx : idxSet.card = 2 ^ (m.primeFactors.card + 1) := by
    simp [idxSet, Finset.card_product, Finset.card_powerset, pow_succ']
  have hsum_eq : (∑ _i ∈ idxSet, (1 : ℝ)) = ((2 ^ (m.primeFactors.card + 1) : ℕ) : ℝ) := by
    rw [Finset.sum_const, hcard_idx, nsmul_one]
  exact atMost_mono hbi hcover (le_of_eq hsum_eq)

/-- Elementary prime-splitting bound `2 ^ (ω(m) + 1) ≤ 2 ^ (2 ^ (g + 1) + 1) * m ^ (1 / (g + 1))`
for every `g : ℕ` and `m > 0`. -/
theorem two_pow_primeFactors_le_rpow (g : ℕ) {m : ℕ} (hm : 0 < m) :
    ((2 ^ (m.primeFactors.card + 1) : ℕ) : ℝ) ≤
      ((2 ^ (2 ^ (g + 1) + 1) : ℕ) : ℝ) * (m : ℝ) ^ (1 / (g + 1 : ℝ)) := by
  let P : Finset ℕ := m.primeFactors
  let T : ℕ := 2 ^ (g + 1)
  let P_small : Finset ℕ := P.filter (· < T)
  let P_large : Finset ℕ := P.filter (fun p => T ≤ p)
  have hcard_split : P.card = P_small.card + P_large.card := by
    have hunion : P = P_small ∪ P_large := by
      ext p
      simp only [Finset.mem_union, Finset.mem_filter, P_small, P_large]
      constructor
      · intro hp
        rcases lt_or_ge p T with hlt | hge
        · exact Or.inl ⟨hp, hlt⟩
        · exact Or.inr ⟨hp, hge⟩
      · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
    have hdisj : Disjoint P_small P_large := by
      rw [Finset.disjoint_left]
      intro p h1 h2
      exact not_lt_of_ge (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    conv_lhs => rw [hunion]
    exact Finset.card_union_of_disjoint hdisj
  have hsmall_sub : P_small ⊆ Finset.range T := by
    intro p hp
    exact Finset.mem_range.mpr (Finset.mem_filter.mp hp).2
  have hsmall_le : P_small.card ≤ T := by
    simpa using Finset.card_le_card hsmall_sub
  have hlarge_pow : (2 ^ P_large.card) ^ (g + 1) ≤ m := by
    have hrew : (2 ^ P_large.card) ^ (g + 1) = T ^ P_large.card := by
      dsimp only [T]
      rw [← pow_mul, mul_comm, pow_mul]
    rw [hrew]
    have h1 : T ^ P_large.card ≤ ∏ p ∈ P_large, p := by
      rw [← Finset.prod_const]
      exact Finset.prod_le_prod fun p hp => (Finset.mem_filter.mp hp).2
    have h2 : ∏ p ∈ P_large, p ≤ ∏ p ∈ P, p :=
      Finset.prod_le_prod_of_subset_of_one_le (Finset.filter_subset _ P)
        fun p hp _ => (Nat.prime_of_mem_primeFactors hp).one_le
    exact le_trans h1 (le_trans h2 (radNat_le hm))
  have hlarge_real : ((2 ^ P_large.card : ℕ) : ℝ) ≤ (m : ℝ) ^ (1 / (g + 1 : ℝ)) := by
    have hg_pos : (0 : ℝ) < (g : ℝ) + 1 := by positivity
    have hcast : (((2 ^ P_large.card : ℕ) : ℝ) ^ (g + 1)) ≤ (m : ℝ) := by
      exact_mod_cast hlarge_pow
    have hrpow :=
      Real.rpow_le_rpow (by positivity) hcast (by positivity : (0 : ℝ) ≤ 1 / ((g : ℝ) + 1))
    have hlhs :
        ((((2 ^ P_large.card : ℕ) : ℝ) ^ (g + 1)) ^ (1 / ((g : ℝ) + 1))) =
          ((2 ^ P_large.card : ℕ) : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      have hexp : ((g + 1 : ℕ) : ℝ) * (1 / ((g : ℝ) + 1)) = 1 := by
        push_cast
        exact mul_one_div_cancel (ne_of_gt hg_pos)
      rw [hexp, Real.rpow_one]
    rwa [hlhs] at hrpow
  have hpow_decomp :
      2 ^ (P.card + 1) ≤ 2 ^ (T + 1) * 2 ^ P_large.card := by
    have hEq : 2 ^ (P.card + 1) = 2 ^ (P_small.card + 1) * 2 ^ P_large.card := by
      rw [hcard_split, ← pow_add]
      congr 1
      omega
    rw [hEq]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
  have hpow_real :
      ((2 ^ (P.card + 1) : ℕ) : ℝ) ≤
        ((2 ^ (T + 1) : ℕ) : ℝ) * ((2 ^ P_large.card : ℕ) : ℝ) := by
    exact_mod_cast hpow_decomp
  exact le_trans hpow_real (mul_le_mul_of_nonneg_left hlarge_real (by positivity))

/-- Tower dominance `2 ^ (2 ^ (g + 1) + 1) ≤ fiveExponentialsConstant 2 g` for every `g : ℕ`. -/
theorem two_pow_two_pow_le_fiveExponentialsConstant_two (g : ℕ) :
    2 ^ (2 ^ (g + 1) + 1) ≤ fiveExponentialsConstant 2 g := by
  have hpow_ge1 : 1 ≤ 2 ^ (7 * (2 + 4) ^ 4) := Nat.one_le_two_pow
  have hg6 : g + 1 ≤ (g + 1) ^ 6 := Nat.le_self_pow (by decide) (g + 1)
  have hg1_le_A : g + 1 ≤ 2 ^ (7 * (2 + 4) ^ 4) * (g + 1) ^ 6 := by
    calc g + 1 = 1 * (g + 1) := (one_mul _).symm
      _ ≤ 2 ^ (7 * (2 + 4) ^ 4) * (g + 1) ^ 6 := Nat.mul_le_mul hpow_ge1 hg6
  set A : ℕ := 2 ^ (7 * (2 + 4) ^ 4) * (g + 1) ^ 6
  have hexp1 : 2 ^ (g + 1) + 1 ≤ 2 ^ (2 ^ A) := by
    have h1 : 2 ^ (g + 1) ≤ 2 ^ A := Nat.pow_le_pow_right (by decide) hg1_le_A
    have h2 : 2 ^ A + 1 ≤ 2 ^ (A + 1) := by
      have hpos : 1 ≤ 2 ^ A := Nat.one_le_two_pow
      rw [pow_succ]
      omega
    have h3 : A + 1 ≤ 2 ^ A := by
      have hlt : A < 2 ^ A := Nat.lt_two_pow_self
      omega
    have h4 : 2 ^ (A + 1) ≤ 2 ^ (2 ^ A) := Nat.pow_le_pow_right (by decide) h3
    omega
  have htower3 : 2 ^ (2 ^ (g + 1) + 1) ≤ tower 3 A := by
    rw [tower_succ 2 A, tower_succ 1 A, tower_succ 0 A, tower_zero]
    exact Nat.pow_le_pow_right (by decide) hexp1
  have h3_le_5 : tower 3 A ≤ tower 5 A := by
    have hstep1 : tower 3 A ≤ tower 4 A := by
      rw [tower_succ 3 A]; exact Nat.le_of_lt Nat.lt_two_pow_self
    have hstep2 : tower 4 A ≤ tower 5 A := by
      rw [tower_succ 4 A]; exact Nat.le_of_lt Nat.lt_two_pow_self
    exact le_trans hstep1 hstep2
  rw [fiveExponentialsConstant]
  exact le_trans htower3 h3_le_5

/-- **Unconditional Proof of All Four Field-Counting Conjectures `(a)–(d)` of
`CountsFiveExponentials` at Degree `d = 2` (Quadratic Number Fields)**:
for every `g : ℕ`, `UnramifiedOutsideWith`, `DiscriminantMultiplicityWith`, `NearlyLinearWith`,
and `MalleUpperWith` with `fiveExponentialsConstant 2 g` hold unconditionally at `d = 2`. -/
theorem quadratic_all_four_counts_fiveExponentials :
    (∀ g m : ℕ, 0 < m →
      AtMost {K : Subfields | finrank ℚ K.1 = 2 ∧
        ∀ p : ℕ, p.Prime → (p : ℤ) ∣ discr K.1 → p ∣ m}
        (fiveExponentialsConstant 2 g * (m : ℝ) ^ (1 / (g + 1 : ℝ)))) ∧
    (∀ g D : ℕ, 0 < D →
      AtMost {K : Subfields | finrank ℚ K.1 = 2 ∧ (discr K.1).natAbs = D}
        (fiveExponentialsConstant 2 g * (D : ℝ) ^ (1 / (g + 1 : ℝ)))) ∧
    (∀ (g : ℕ) (X : ℝ), 1 ≤ X →
      AtMost {K : Subfields | finrank ℚ K.1 = 2 ∧ |(discr K.1 : ℝ)| ≤ X}
        (fiveExponentialsConstant 2 g * X ^ (1 + 1 / (g + 1 : ℝ)))) ∧
    (∀ a g : ℕ, 0 < a → ∀ X : ℝ, 1 ≤ X →
      AtMost {K : Subfields | finrank ℚ K.1 = 2 ∧ |(discr K.1 : ℝ)| ≤ X ∧
        ∀ σ, index K σ = 0 ∨ a ≤ index K σ}
        (fiveExponentialsConstant 2 g * X ^ (1 / (a : ℝ) + 1 / (g + 1 : ℝ)))) := by
  have hunram :
      ∀ g m : ℕ, 0 < m →
        AtMost {K : Subfields | finrank ℚ K.1 = 2 ∧
          ∀ p : ℕ, p.Prime → (p : ℤ) ∣ discr K.1 → p ∣ m}
          (fiveExponentialsConstant 2 g * (m : ℝ) ^ (1 / (g + 1 : ℝ))) := by
    intro g m hm
    have hbase := quadratic_unramified_outside_le_two_pow hm
    have hrpow := two_pow_primeFactors_le_rpow g hm
    have hconst :
        ((2 ^ (2 ^ (g + 1) + 1) : ℕ) : ℝ) ≤ (fiveExponentialsConstant 2 g : ℝ) := by
      exact_mod_cast two_pow_two_pow_le_fiveExponentialsConstant_two g
    have hle :
        ((2 ^ (m.primeFactors.card + 1) : ℕ) : ℝ) ≤
          (fiveExponentialsConstant 2 g : ℝ) * (m : ℝ) ^ (1 / (g + 1 : ℝ)) :=
      le_trans hrpow (mul_le_mul_of_nonneg_right hconst (by positivity))
    exact atMost_mono hbase (subset_refl _) hle
  have hmult :
      ∀ g D : ℕ, 0 < D →
        AtMost {K : Subfields | finrank ℚ K.1 = 2 ∧ (discr K.1).natAbs = D}
          (fiveExponentialsConstant 2 g * (D : ℝ) ^ (1 / (g + 1 : ℝ))) := by
    intro g D hD
    have h2 := quadratic_discriminant_multiplicity_le_two D
    have hc_ge2 : (2 : ℝ) ≤ (fiveExponentialsConstant 2 g : ℝ) := by
      have h1 : 2 ≤ 2 ^ (2 ^ (g + 1) + 1) :=
        Nat.le_self_pow (by omega) 2
      have h2' := le_trans h1 (two_pow_two_pow_le_fiveExponentialsConstant_two g)
      exact_mod_cast h2'
    have hD1 : (1 : ℝ) ≤ (D : ℝ) ^ (1 / (g + 1 : ℝ)) :=
      Real.one_le_rpow (by exact_mod_cast hD) (by positivity)
    have hle : (2 : ℝ) ≤ (fiveExponentialsConstant 2 g : ℝ) * (D : ℝ) ^ (1 / (g + 1 : ℝ)) := by
      nlinarith
    exact atMost_mono h2 (subset_refl _) hle
  have hnear :
      ∀ (g : ℕ) (X : ℝ), 1 ≤ X →
        AtMost {K : Subfields | finrank ℚ K.1 = 2 ∧ |(discr K.1 : ℝ)| ≤ X}
          (fiveExponentialsConstant 2 g * X ^ (1 + 1 / (g + 1 : ℝ))) := by
    intro g X hX
    let I : Finset ℕ := Finset.Icc 1 ⌊X⌋₊
    let F : ℕ → Set Subfields := fun D => {K | finrank ℚ K.1 = 2 ∧ (discr K.1).natAbs = D}
    have hsub :
        {K : Subfields | finrank ℚ K.1 = 2 ∧ |(discr K.1 : ℝ)| ≤ X} ⊆ ⋃ D ∈ I, F D := by
      rintro K ⟨hdeg, hbdd⟩
      have hne : discr K.1 ≠ 0 := NumberField.discr_ne_zero K.1
      have hpos : 1 ≤ (discr K.1).natAbs :=
        Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr hne)
      have habs_eq : ((discr K.1).natAbs : ℝ) = |(discr K.1 : ℝ)| := by
        rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
      have hle_fl : (discr K.1).natAbs ≤ ⌊X⌋₊ :=
        (Nat.le_floor_iff (by linarith)).mpr (by linarith [habs_eq, hbdd])
      exact Set.mem_biUnion (Finset.mem_Icc.mpr ⟨hpos, hle_fl⟩) ⟨hdeg, rfl⟩
    have hbi :=
      atMost_biUnion_finset I F (fun _ => (2 : ℝ))
        (fun D _ => quadratic_discriminant_multiplicity_le_two D)
    have hI_card : I.card = ⌊X⌋₊ := by simp [I]
    have hfloor_le : (⌊X⌋₊ : ℝ) ≤ X := Nat.floor_le (by linarith)
    have hc_ge2 : (2 : ℝ) ≤ (fiveExponentialsConstant 2 g : ℝ) := by
      have h1 : 2 ≤ 2 ^ (2 ^ (g + 1) + 1) := Nat.le_self_pow (by omega) 2
      exact_mod_cast le_trans h1 (two_pow_two_pow_le_fiveExponentialsConstant_two g)
    have hXrpow : X ≤ X ^ (1 + 1 / (g + 1 : ℝ)) := by
      have hpos : 0 < X := by linarith
      rw [Real.rpow_add hpos, Real.rpow_one]
      have h1 : (1 : ℝ) ≤ X ^ (1 / (g + 1 : ℝ)) :=
        Real.one_le_rpow hX (by positivity)
      nlinarith
    have hsum_le :
        (∑ _D ∈ I, (2 : ℝ)) ≤
          (fiveExponentialsConstant 2 g : ℝ) * X ^ (1 + 1 / (g + 1 : ℝ)) := by
      rw [Finset.sum_const, hI_card, nsmul_eq_mul]
      nlinarith
    exact atMost_mono hbi hsub hsum_le
  refine ⟨hunram, hmult, hnear, ?_⟩
  intro a g ha X hX
  by_cases ha2 : 2 ≤ a
  · rw [malle_set_empty_of_two_le_finrank_le_a (le_refl 2) ha2 X]
    exact atMost_empty (by positivity)
  · have ha1 : a = 1 := by omega
    subst ha1
    have hbase := hnear g X hX
    have hsub :
        {K : Subfields | finrank ℚ K.1 = 2 ∧ |(discr K.1 : ℝ)| ≤ X ∧
          ∀ σ, index K σ = 0 ∨ 1 ≤ index K σ} ⊆
        {K : Subfields | finrank ℚ K.1 = 2 ∧ |(discr K.1 : ℝ)| ≤ X} :=
      fun _ h => ⟨h.1, h.2.1⟩
    have heq :
        (fiveExponentialsConstant 2 g : ℝ) * X ^ (1 + 1 / (g + 1 : ℝ)) =
          (fiveExponentialsConstant 2 g : ℝ) * X ^ (1 / ((1 : ℕ) : ℝ) + 1 / (g + 1 : ℝ)) := by
      congr 2
      norm_num
    exact atMost_mono hbase hsub (le_of_eq heq)

end QuadraticFieldClassification

end

end TruthMines.ClassGroupsMalleFieldCounting
