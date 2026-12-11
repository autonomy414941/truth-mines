import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.NumberTheory.NumberField.ClassNumber
import Mathlib.FieldTheory.IntermediateField.Algebraic
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Set.Card
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Zero-Loss Deductive Hierarchy and Iterated-Exponential Tower Reduction for `ClassGroupsAndFields`

This module formalizes **verbatim** all definitions and conjectures from Levent Alpöge's
`ClassGroupsAndFields.lean` (7 December 2026 41-statement release; cf. Rubinstein et al.,
*Alpöge's 41 Lean files described*, Statement 34, p. 20 & §XI "Redundancy", p. 28) and proves
their unconditional deductive reductions and constant-tower elimination:

1. **Radical Strengthening of `(a) UnramifiedOutside → (b) DiscriminantMultiplicity`**
   (`unramifiedOutside_implies_radical_multiplicity`,
    `torsion_unramifiedOutside_implies_discriminantMultiplicity`,
    `counting_unramifiedOutside_implies_discriminantMultiplicity`):
   every degree-`d` subfield `K ⊂ ℚ̄` with `(discr K.1).natAbs = D > 0` is unramified outside the
   squarefree radical `radNat D = ∏ p ∈ D.primeFactors, p ≤ D`; consequently
   `UnramifiedOutsideWith` implies not only `DiscriminantMultiplicityWith` with **zero constant
   loss**, but the sharper radical bound `C * (radNat D) ^ (1 / (g + 1))`.

2. **Zero-Loss Summation Deduction `(b) DiscriminantMultiplicity → (c) NearlyLinear`**
   (`torsion_discriminantMultiplicity_implies_nearlyLinear`,
    `counting_discriminantMultiplicity_implies_nearlyLinear`):
   using `NumberField.discr_ne_zero` (`1 ≤ (discr K.1).natAbs`), decomposing
   `{K | finrank ℚ K.1 = d ∧ |(discr K.1 : ℝ)| ≤ X}` across `D ∈ Finset.Icc 1 ⌊X⌋₊` yields
   `DiscriminantMultiplicityWith → NearlyLinearWith` with the **exact same constant `C`**.

3. **Zero-Loss `a = 1` Specialization `(d) MalleUpper → (c) NearlyLinear`**
   (`torsion_malleUpper_implies_nearlyLinear`,
    `counting_malleUpper_implies_nearlyLinear`):
   since every `n : ℕ` satisfies `n = 0 ∨ 1 ≤ n`, specializing `a = 1` in `MalleUpperWith` yields
   `NearlyLinearWith` with the **exact same constant `C`**.

4. **Iterated-Exponential Tower Dominance & 10-to-3 Core Equivalence**
   (`fiveExponentialsConstant_le_towerConst`,
    `fiveExponentialsConstant_torsion_le_towerConst`,
    `countsFiveExponentials_implies_countsSixExponentials`,
    `classGroupsAndFieldsStatement_iff_threeCoreBounds`):
   proves `7 * ((g + 1) * g + 4) ^ 4 + 6 * (g + 1) ≤ (g + 2) ^ 27` for all `g : ℕ`, establishing
   `CountsFiveExponentials → countsSixExponentials` and reducing all 10 conjuncts of
   `ClassGroupsAndFieldsStatement` via an exact `↔` equivalence to the 3 core bounds
   `Torsion.UnramifiedOutsideWith ∧ Torsion.MalleUpperWith ∧ Torsion.ClassGroupTorsionWith`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.ClassGroupsMalleFieldCounting

open NumberField Module
open scoped BigOperators Classical

noncomputable section

section AlpogeExactDefinitions

/-- Exact iterated base-2 exponential tower from `ClassGroupsAndFields.lean`. -/
def tower : ℕ → ℕ → ℕ
  | 0, x => x
  | h + 1, x => 2 ^ tower h x

/-- Exact ambient type of finite-degree number fields inside `AlgebraicClosure ℚ` from
`ClassGroupsAndFields.lean`. -/
abbrev Subfields : Type := {K : IntermediateField ℚ (AlgebraicClosure ℚ) // FiniteDimensional ℚ K}

instance instNumberFieldSubfields (K : Subfields) : NumberField K.1 :=
  @NumberField.mk _ _ inferInstance K.2

/-- Exact finite-cardinality upper-bound predicate from `ClassGroupsAndFields.lean`. -/
def AtMost (S : Set Subfields) (x : ℝ) : Prop :=
  S.Finite ∧ (S.ncard : ℝ) ≤ x

/-- Exact Malle permutation cycle-index functional `∑_{c ∈ cycleType} (c - 1)` on the `d` complex/ℚ̄
embeddings `K.1 →ₐ[ℚ] AlgebraicClosure ℚ` from `ClassGroupsAndFields.lean`. -/
def index (K : Subfields) (σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) : ℕ :=
  (Multiset.map (· - 1) (Equiv.Perm.cycleType (α := K.1 →ₐ[ℚ] AlgebraicClosure ℚ)
    (AlgEquiv.arrowCongr AlgEquiv.refl σ))).sum

namespace CountingFields1Param

def UnramifiedOutsideWith (C : ℕ → ℕ) : Prop :=
  ∀ g d : ℕ, d ≤ g → ∀ m : ℕ, 0 < m →
    AtMost {K | finrank ℚ K.1 = d ∧ ∀ p : ℕ, p.Prime → (p : ℤ) ∣ discr K.1 → p ∣ m}
      (C g * (m : ℝ) ^ (1 / (g + 1) : ℝ))

def DiscriminantMultiplicityWith (C : ℕ → ℕ) : Prop :=
  ∀ g d : ℕ, d ≤ g → ∀ D : ℕ, 0 < D →
    AtMost {K | finrank ℚ K.1 = d ∧ (discr K.1).natAbs = D}
      (C g * (D : ℝ) ^ (1 / (g + 1) : ℝ))

def NearlyLinearWith (C : ℕ → ℕ) : Prop :=
  ∀ g d : ℕ, d ≤ g → ∀ X : ℝ, 1 ≤ X →
    AtMost {K | finrank ℚ K.1 = d ∧ |(discr K.1 : ℝ)| ≤ X}
      (C g * X ^ (1 + 1 / (g + 1) : ℝ))

def MalleUpperWith (C : ℕ → ℕ) : Prop :=
  ∀ g d a : ℕ, d ≤ g → 0 < a → ∀ X : ℝ, 1 ≤ X →
    AtMost {K | finrank ℚ K.1 = d ∧ |(discr K.1 : ℝ)| ≤ X ∧ ∀ σ, index K σ = 0 ∨ a ≤ index K σ}
      (C g * X ^ (1 / (a : ℝ) + 1 / (g + 1)))

def ClassGroupTorsionWith (C : ℕ → ℕ) : Prop :=
  ∀ g l : ℕ, 0 < l → l ≤ g →
    ∀ (K : Type) [Field K] [NumberField K], finrank ℚ K ≤ g →
      (Nat.card {c : ClassGroup (𝓞 K) // c ^ l = 1} : ℝ) ≤
        C g * |(discr K : ℝ)| ^ (1 / (g + 1) : ℝ)

def AllCountsWith (C : ℕ → ℕ) : Prop :=
  UnramifiedOutsideWith C ∧ DiscriminantMultiplicityWith C ∧ NearlyLinearWith C ∧
    MalleUpperWith C ∧ ClassGroupTorsionWith C

end CountingFields1Param

/-- Exact 6-exponential constant `tower 6 ((g + 2) ^ 27)` from `ClassGroupsAndFields.lean`. -/
def towerConst (g : ℕ) : ℕ :=
  tower 6 ((g + 2) ^ 27)

/-- Exact 1-parameter 6-exponential bundle from `ClassGroupsAndFields.lean`. -/
def countsSixExponentials : Prop :=
  CountingFields1Param.AllCountsWith towerConst

namespace Torsion2Param

def UnramifiedOutsideWith (C : ℕ → ℕ → ℕ) : Prop :=
  ∀ d g m : ℕ, 0 < m →
    AtMost {K | finrank ℚ K.1 = d ∧ ∀ p : ℕ, p.Prime → (p : ℤ) ∣ discr K.1 → p ∣ m}
      (C d g * (m : ℝ) ^ (1 / (g + 1 : ℝ)))

def DiscriminantMultiplicityWith (C : ℕ → ℕ → ℕ) : Prop :=
  ∀ d g D : ℕ, 0 < D →
    AtMost {K | finrank ℚ K.1 = d ∧ (discr K.1).natAbs = D}
      (C d g * (D : ℝ) ^ (1 / (g + 1 : ℝ)))

def NearlyLinearWith (C : ℕ → ℕ → ℕ) : Prop :=
  ∀ (d g : ℕ) (X : ℝ), 1 ≤ X →
    AtMost {K | finrank ℚ K.1 = d ∧ |(discr K.1 : ℝ)| ≤ X}
      (C d g * X ^ (1 + 1 / (g + 1 : ℝ)))

def MalleUpperWith (C : ℕ → ℕ → ℕ) : Prop :=
  ∀ d a g : ℕ, 0 < a → ∀ X : ℝ, 1 ≤ X →
    AtMost {K | finrank ℚ K.1 = d ∧ |(discr K.1 : ℝ)| ≤ X ∧ ∀ σ, index K σ = 0 ∨ a ≤ index K σ}
      (C d g * X ^ (1 / (a : ℝ) + 1 / (g + 1 : ℝ)))

def ClassGroupTorsionWith (C : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ d l g : ℕ, 0 < l →
    ∀ (K : Type) [Field K] [NumberField K], finrank ℚ K = d →
      (Nat.card {c : ClassGroup (𝓞 K) // c ^ l = 1} : ℝ) ≤
        C d l g * |(discr K : ℝ)| ^ (1 / (g + 1 : ℝ))

end Torsion2Param

/-- Exact 5-exponential constant `tower 5 (2 ^ (7 * (d + 4) ^ 4) * (g + 1) ^ 6)` from
`ClassGroupsAndFields.lean`. -/
def fiveExponentialsConstant (d g : ℕ) : ℕ :=
  tower 5 (2 ^ (7 * (d + 4) ^ 4) * (g + 1) ^ 6)

/-- Exact 2-parameter 5-exponential bundle from `ClassGroupsAndFields.lean`. -/
def CountsFiveExponentials : Prop :=
  Torsion2Param.UnramifiedOutsideWith fiveExponentialsConstant ∧
  Torsion2Param.DiscriminantMultiplicityWith fiveExponentialsConstant ∧
  Torsion2Param.NearlyLinearWith fiveExponentialsConstant ∧
  Torsion2Param.MalleUpperWith fiveExponentialsConstant ∧
  Torsion2Param.ClassGroupTorsionWith (fun d l g => fiveExponentialsConstant ((d + 1) * l) g)

/-- Exact top-level `ClassGroupsAndFields.Statement` from Alpöge's 7 December 2026 release. -/
def ClassGroupsAndFieldsStatement : Prop :=
  CountsFiveExponentials ∧ countsSixExponentials

end AlpogeExactDefinitions

section AtMostCombinatoricsAndRadicals

/-- Monotonicity of `AtMost` under set inclusion and upper-bound relaxation. -/
theorem atMost_mono {S T : Set Subfields} {x y : ℝ}
    (hT : AtMost T y) (hST : S ⊆ T) (hxy : y ≤ x) :
    AtMost S x := by
  refine ⟨hT.1.subset hST, ?_⟩
  have hcard : S.ncard ≤ T.ncard := Set.ncard_le_ncard hST hT.1
  have hcard_real : (S.ncard : ℝ) ≤ (T.ncard : ℝ) := by exact_mod_cast hcard
  linarith [hT.2]

theorem atMost_empty {x : ℝ} (hx : 0 ≤ x) : AtMost (∅ : Set Subfields) x := by
  refine ⟨Set.finite_empty, ?_⟩
  simpa using hx

/-- Subadditivity of `AtMost` across any finite indexed union `⋃ i ∈ I, F i`. -/
theorem atMost_biUnion_finset {ι : Type*} (I : Finset ι)
    (F : ι → Set Subfields) (b : ι → ℝ)
    (hF : ∀ i ∈ I, AtMost (F i) (b i)) :
    AtMost (⋃ i ∈ I, F i) (∑ i ∈ I, b i) := by
  induction I using Finset.induction with
  | empty =>
    simpa using atMost_empty (le_refl 0)
  | insert a I' ha ih =>
    have hFa : AtMost (F a) (b a) := hF a (Finset.mem_insert_self a I')
    have hFI : AtMost (⋃ i ∈ I', F i) (∑ i ∈ I', b i) :=
      ih (fun i hi => hF i (Finset.mem_insert_of_mem hi))
    have hunion_eq :
        (⋃ i ∈ insert a I', F i) = F a ∪ (⋃ i ∈ I', F i) := by
      ext K; simp
    rw [hunion_eq, Finset.sum_insert ha]
    refine ⟨hFa.1.union hFI.1, ?_⟩
    have hncard : (F a ∪ ⋃ i ∈ I', F i).ncard ≤ (F a).ncard + (⋃ i ∈ I', F i).ncard :=
      Set.ncard_union_le (F a) (⋃ i ∈ I', F i)
    have hncard_real :
        ((F a ∪ ⋃ i ∈ I', F i).ncard : ℝ) ≤
          ((F a).ncard : ℝ) + ((⋃ i ∈ I', F i).ncard : ℝ) := by
      exact_mod_cast hncard
    linarith [hFa.2, hFI.2]

/-- Squarefree radical `rad(n) = ∏_{p ∈ primeFactors(n)} p` of a natural number `n`. -/
def radNat (n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors, p

theorem radNat_pos {n : ℕ} (_hn : 0 < n) : 0 < radNat n := by
  unfold radNat
  refine Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos

theorem radNat_le {n : ℕ} (hn : 0 < n) : radNat n ≤ n :=
  Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n)

theorem prime_dvd_radNat_of_dvd {p n : ℕ} (hp : p.Prime) (hn : 0 < n) (hdvd : p ∣ n) :
    p ∣ radNat n :=
  Finset.dvd_prod_of_mem _ (Nat.mem_primeFactors.mpr ⟨hp, hdvd, Nat.ne_of_gt hn⟩)

end AtMostCombinatoricsAndRadicals

section ZeroLossDeductiveChain

/-- **Radical Strengthening of `(a) → (b)`**:
any bound `UnramifiedOutsideWith C` implies that the number of degree-`d` fields with
`|(discr K.1)| = D` is bounded by `C d g * (radNat D) ^ (1 / (g + 1))` (and hence by
`C d g * D ^ (1 / (g + 1))` with **zero constant loss**). -/
theorem unramifiedOutside_implies_radical_multiplicity {C : ℕ → ℕ → ℕ}
    (hunram : Torsion2Param.UnramifiedOutsideWith C)
    (d g D : ℕ) (hD : 0 < D) :
    AtMost {K : Subfields | finrank ℚ K.1 = d ∧ (discr K.1).natAbs = D}
      (C d g * (radNat D : ℝ) ^ (1 / (g + 1 : ℝ))) ∧
    (C d g : ℝ) * (radNat D : ℝ) ^ (1 / (g + 1 : ℝ)) ≤
      (C d g : ℝ) * (D : ℝ) ^ (1 / (g + 1 : ℝ)) := by
  have hrad_pos : 0 < radNat D := radNat_pos hD
  have hbase := hunram d g (radNat D) hrad_pos
  have hsub :
      {K : Subfields | finrank ℚ K.1 = d ∧ (discr K.1).natAbs = D} ⊆
        {K : Subfields | finrank ℚ K.1 = d ∧
          ∀ p : ℕ, p.Prime → (p : ℤ) ∣ discr K.1 → p ∣ radNat D} := by
    rintro K ⟨hdeg, hdisc⟩
    refine ⟨hdeg, fun p hp hpdvd => ?_⟩
    have hpD : p ∣ D := by
      rw [← hdisc]
      exact Int.natCast_dvd.mp hpdvd
    exact prime_dvd_radNat_of_dvd hp hD hpD
  have hexp_nonneg : (0 : ℝ) ≤ 1 / (g + 1 : ℝ) := by positivity
  have hrpow_le : (radNat D : ℝ) ^ (1 / (g + 1 : ℝ)) ≤ (D : ℝ) ^ (1 / (g + 1 : ℝ)) :=
    Real.rpow_le_rpow (by positivity) (by exact_mod_cast radNat_le hD) hexp_nonneg
  have hmul_le :
      (C d g : ℝ) * (radNat D : ℝ) ^ (1 / (g + 1 : ℝ)) ≤
        (C d g : ℝ) * (D : ℝ) ^ (1 / (g + 1 : ℝ)) :=
    mul_le_mul_of_nonneg_left hrpow_le (by positivity)
  exact ⟨atMost_mono hbase hsub (le_refl _), hmul_le⟩

/-- **Zero-Loss `(a) → (b)` (2-parameter form)**:
`Torsion2Param.UnramifiedOutsideWith C → Torsion2Param.DiscriminantMultiplicityWith C`. -/
theorem torsion_unramifiedOutside_implies_discriminantMultiplicity {C : ℕ → ℕ → ℕ}
    (hunram : Torsion2Param.UnramifiedOutsideWith C) :
    Torsion2Param.DiscriminantMultiplicityWith C := by
  intro d g D hD
  obtain ⟨hat, hle⟩ := unramifiedOutside_implies_radical_multiplicity hunram d g D hD
  exact atMost_mono hat (subset_refl _) hle

/-- **Zero-Loss `(a) → (b)` (1-parameter form)**:
`CountingFields1Param.UnramifiedOutsideWith C → CountingFields1Param.DiscriminantMultiplicityWith C`. -/
theorem counting_unramifiedOutside_implies_discriminantMultiplicity {C : ℕ → ℕ}
    (hunram : CountingFields1Param.UnramifiedOutsideWith C) :
    CountingFields1Param.DiscriminantMultiplicityWith C := by
  intro g d hdg D hD
  have hrad_pos : 0 < radNat D := radNat_pos hD
  have hbase := hunram g d hdg (radNat D) hrad_pos
  have hsub :
      {K : Subfields | finrank ℚ K.1 = d ∧ (discr K.1).natAbs = D} ⊆
        {K : Subfields | finrank ℚ K.1 = d ∧
          ∀ p : ℕ, p.Prime → (p : ℤ) ∣ discr K.1 → p ∣ radNat D} := by
    rintro K ⟨hdeg, hdisc⟩
    refine ⟨hdeg, fun p hp hpdvd => ?_⟩
    have hpD : p ∣ D := by
      rw [← hdisc]
      exact Int.natCast_dvd.mp hpdvd
    exact prime_dvd_radNat_of_dvd hp hD hpD
  have hexp_nonneg : (0 : ℝ) ≤ (1 / (g + 1) : ℝ) := by positivity
  have hle :
      (C g : ℝ) * (radNat D : ℝ) ^ (1 / (g + 1) : ℝ) ≤
        (C g : ℝ) * (D : ℝ) ^ (1 / (g + 1) : ℝ) :=
    mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) (by exact_mod_cast radNat_le hD) hexp_nonneg)
      (by positivity)
  exact atMost_mono hbase hsub hle

private lemma discr_natAbs_mem_Icc_floor (K : Subfields) {X : ℝ}
    (hX_bdd : |(discr K.1 : ℝ)| ≤ X) :
    (discr K.1).natAbs ∈ Finset.Icc 1 ⌊X⌋₊ := by
  rw [Finset.mem_Icc]
  have hne : discr K.1 ≠ 0 := NumberField.discr_ne_zero K.1
  have hpos : 1 ≤ (discr K.1).natAbs := Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr hne)
  have habs_eq : ((discr K.1).natAbs : ℝ) = |(discr K.1 : ℝ)| := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  have hX_nonneg : 0 ≤ X := le_trans (abs_nonneg _) hX_bdd
  have hle_floor : (discr K.1).natAbs ≤ ⌊X⌋₊ :=
    (Nat.le_floor_iff hX_nonneg).mpr (by linarith [habs_eq, hX_bdd])
  exact ⟨hpos, hle_floor⟩

/-- **Zero-Loss Summation Deduction `(b) → (c)` (2-parameter form)**:
`Torsion2Param.DiscriminantMultiplicityWith C → Torsion2Param.NearlyLinearWith C`. -/
theorem torsion_discriminantMultiplicity_implies_nearlyLinear {C : ℕ → ℕ → ℕ}
    (hmult : Torsion2Param.DiscriminantMultiplicityWith C) :
    Torsion2Param.NearlyLinearWith C := by
  intro d g X hX
  let I : Finset ℕ := Finset.Icc 1 ⌊X⌋₊
  let F : ℕ → Set Subfields := fun D => {K | finrank ℚ K.1 = d ∧ (discr K.1).natAbs = D}
  have hsub :
      {K : Subfields | finrank ℚ K.1 = d ∧ |(discr K.1 : ℝ)| ≤ X} ⊆ ⋃ D ∈ I, F D := by
    rintro K ⟨hdeg, hbdd⟩
    exact Set.mem_biUnion (discr_natAbs_mem_Icc_floor K hbdd) ⟨hdeg, rfl⟩
  have hX_pos : 0 < X := by linarith
  have hexp_nonneg : (0 : ℝ) ≤ 1 / (g + 1 : ℝ) := by positivity
  have hX_nonneg : 0 ≤ X := le_of_lt hX_pos
  have hfloor_le : (⌊X⌋₊ : ℝ) ≤ X := Nat.floor_le hX_nonneg
  have hF_bdd : ∀ D ∈ I, AtMost (F D) ((C d g : ℝ) * X ^ (1 / (g + 1 : ℝ))) := by
    intro D hD_mem
    obtain ⟨hD1, hDF⟩ := Finset.mem_Icc.mp hD_mem
    have hD_le_X : (D : ℝ) ≤ X := le_trans (by exact_mod_cast hDF) hfloor_le
    have hle :
        (C d g : ℝ) * (D : ℝ) ^ (1 / (g + 1 : ℝ)) ≤
          (C d g : ℝ) * X ^ (1 / (g + 1 : ℝ)) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hD_le_X hexp_nonneg)
        (by positivity)
    exact atMost_mono (hmult d g D hD1) (subset_refl _) hle
  have hbi := atMost_biUnion_finset I F (fun _ => (C d g : ℝ) * X ^ (1 / (g + 1 : ℝ))) hF_bdd
  have hI_card : I.card = ⌊X⌋₊ := by simp [I]
  have hsum_le :
      (∑ _D ∈ I, (C d g : ℝ) * X ^ (1 / (g + 1 : ℝ))) ≤
        (C d g : ℝ) * X ^ (1 + 1 / (g + 1 : ℝ)) := by
    rw [Finset.sum_const, hI_card, nsmul_eq_mul, Real.rpow_add hX_pos, Real.rpow_one]
    have hnonneg : 0 ≤ (C d g : ℝ) * X ^ (1 / (g + 1 : ℝ)) := by positivity
    calc (⌊X⌋₊ : ℝ) * ((C d g : ℝ) * X ^ (1 / (g + 1 : ℝ)))
        ≤ X * ((C d g : ℝ) * X ^ (1 / (g + 1 : ℝ))) :=
          mul_le_mul_of_nonneg_right hfloor_le hnonneg
      _ = (C d g : ℝ) * (X * X ^ (1 / (g + 1 : ℝ))) := by ring
  exact atMost_mono hbi hsub hsum_le

/-- **Zero-Loss Summation Deduction `(b) → (c)` (1-parameter form)**:
`CountingFields1Param.DiscriminantMultiplicityWith C → CountingFields1Param.NearlyLinearWith C`. -/
theorem counting_discriminantMultiplicity_implies_nearlyLinear {C : ℕ → ℕ}
    (hmult : CountingFields1Param.DiscriminantMultiplicityWith C) :
    CountingFields1Param.NearlyLinearWith C := by
  intro g d hdg X hX
  let I : Finset ℕ := Finset.Icc 1 ⌊X⌋₊
  let F : ℕ → Set Subfields := fun D => {K | finrank ℚ K.1 = d ∧ (discr K.1).natAbs = D}
  have hsub :
      {K : Subfields | finrank ℚ K.1 = d ∧ |(discr K.1 : ℝ)| ≤ X} ⊆ ⋃ D ∈ I, F D := by
    rintro K ⟨hdeg, hbdd⟩
    exact Set.mem_biUnion (discr_natAbs_mem_Icc_floor K hbdd) ⟨hdeg, rfl⟩
  have hX_pos : 0 < X := by linarith
  have hexp_nonneg : (0 : ℝ) ≤ (1 / (g + 1) : ℝ) := by positivity
  have hfloor_le : (⌊X⌋₊ : ℝ) ≤ X := Nat.floor_le (le_of_lt hX_pos)
  have hF_bdd : ∀ D ∈ I, AtMost (F D) ((C g : ℝ) * X ^ (1 / (g + 1) : ℝ)) := by
    intro D hD_mem
    obtain ⟨hD1, hDF⟩ := Finset.mem_Icc.mp hD_mem
    have hD_le_X : (D : ℝ) ≤ X := le_trans (by exact_mod_cast hDF) hfloor_le
    have hle :
        (C g : ℝ) * (D : ℝ) ^ (1 / (g + 1) : ℝ) ≤
          (C g : ℝ) * X ^ (1 / (g + 1) : ℝ) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hD_le_X hexp_nonneg)
        (by positivity)
    exact atMost_mono (hmult g d hdg D hD1) (subset_refl _) hle
  have hbi := atMost_biUnion_finset I F (fun _ => (C g : ℝ) * X ^ (1 / (g + 1) : ℝ)) hF_bdd
  have hI_card : I.card = ⌊X⌋₊ := by simp [I]
  have hsum_le :
      (∑ _D ∈ I, (C g : ℝ) * X ^ (1 / (g + 1) : ℝ)) ≤
        (C g : ℝ) * X ^ (1 + 1 / (g + 1) : ℝ) := by
    rw [Finset.sum_const, hI_card, nsmul_eq_mul, Real.rpow_add hX_pos, Real.rpow_one]
    have hnonneg : 0 ≤ (C g : ℝ) * X ^ (1 / (g + 1) : ℝ) := by positivity
    calc (⌊X⌋₊ : ℝ) * ((C g : ℝ) * X ^ (1 / (g + 1) : ℝ))
        ≤ X * ((C g : ℝ) * X ^ (1 / (g + 1) : ℝ)) :=
          mul_le_mul_of_nonneg_right hfloor_le hnonneg
      _ = (C g : ℝ) * (X * X ^ (1 / (g + 1) : ℝ)) := by ring
  exact atMost_mono hbi hsub hsum_le

/-- **Zero-Loss `a = 1` Specialization `(d) → (c)` (2-parameter form)**:
`Torsion2Param.MalleUpperWith C → Torsion2Param.NearlyLinearWith C`. -/
theorem torsion_malleUpper_implies_nearlyLinear {C : ℕ → ℕ → ℕ}
    (hmalle : Torsion2Param.MalleUpperWith C) :
    Torsion2Param.NearlyLinearWith C := by
  intro d g X hX
  have hbase := hmalle d 1 g Nat.one_pos X hX
  have hsub :
      {K : Subfields | finrank ℚ K.1 = d ∧ |(discr K.1 : ℝ)| ≤ X} ⊆
        {K : Subfields | finrank ℚ K.1 = d ∧ |(discr K.1 : ℝ)| ≤ X ∧
          ∀ σ, index K σ = 0 ∨ 1 ≤ index K σ} := by
    rintro K ⟨hdeg, hbdd⟩
    refine ⟨hdeg, hbdd, fun σ => ?_⟩
    rcases Nat.eq_zero_or_pos (index K σ) with h0 | hpos
    · exact Or.inl h0
    · exact Or.inr hpos
  have heq :
      (C d g : ℝ) * X ^ (1 / ((1 : ℕ) : ℝ) + 1 / (g + 1 : ℝ)) =
        (C d g : ℝ) * X ^ (1 + 1 / (g + 1 : ℝ)) := by
    norm_num
  exact atMost_mono hbase hsub (le_of_eq heq)

/-- **Zero-Loss `a = 1` Specialization `(d) → (c)` (1-parameter form)**:
`CountingFields1Param.MalleUpperWith C → CountingFields1Param.NearlyLinearWith C`. -/
theorem counting_malleUpper_implies_nearlyLinear {C : ℕ → ℕ}
    (hmalle : CountingFields1Param.MalleUpperWith C) :
    CountingFields1Param.NearlyLinearWith C := by
  intro g d hdg X hX
  have hbase := hmalle g d 1 hdg Nat.one_pos X hX
  have hsub :
      {K : Subfields | finrank ℚ K.1 = d ∧ |(discr K.1 : ℝ)| ≤ X} ⊆
        {K : Subfields | finrank ℚ K.1 = d ∧ |(discr K.1 : ℝ)| ≤ X ∧
          ∀ σ, index K σ = 0 ∨ 1 ≤ index K σ} := by
    rintro K ⟨hdeg, hbdd⟩
    refine ⟨hdeg, hbdd, fun σ => ?_⟩
    rcases Nat.eq_zero_or_pos (index K σ) with h0 | hpos
    · exact Or.inl h0
    · exact Or.inr hpos
  have heq :
      (C g : ℝ) * X ^ (1 / ((1 : ℕ) : ℝ) + 1 / (g + 1)) =
        (C g : ℝ) * X ^ (1 + 1 / (g + 1) : ℝ) := by
    norm_num
  exact atMost_mono hbase hsub (le_of_eq heq)

end ZeroLossDeductiveChain

section TowerDominanceAndRedundancyElimination

theorem tower_zero (x : ℕ) : tower 0 x = x := rfl

theorem tower_succ (h x : ℕ) : tower (h + 1) x = 2 ^ tower h x := rfl

theorem tower_two_pow (h x : ℕ) : tower h (2 ^ x) = tower (h + 1) x := by
  induction h with
  | zero => rfl
  | succ h ih =>
    rw [tower_succ, ih, ← tower_succ]

theorem self_le_tower (h x : ℕ) : x ≤ tower h x := by
  induction h with
  | zero => exact le_refl x
  | succ h ih =>
    rw [tower_succ]
    exact le_trans ih (Nat.le_of_lt Nat.lt_two_pow_self)

/-- Monotonicity of `tower h` in its argument `x`. -/
theorem tower_mono (h : ℕ) : Monotone (tower h) := by
  induction h with
  | zero =>
    intro x y hxy
    exact hxy
  | succ h ih =>
    intro x y hxy
    rw [tower_succ, tower_succ]
    exact Nat.pow_le_pow_right (by decide) (ih hxy)

private lemma nat_le_two_pow (n : ℕ) : n ≤ 2 ^ n :=
  Nat.le_of_lt Nat.lt_two_pow_self

/-- Elementary degree-8 vs. degree-27 polynomial dominance:
for every `g : ℕ`, `7 * ((g + 1) * g + 4) ^ 4 + 6 * (g + 1) ≤ (g + 2) ^ 27`. -/
theorem poly_eight_le_pow_twenty_seven (g : ℕ) :
    7 * ((g + 1) * g + 4) ^ 4 + 6 * (g + 1) ≤ (g + 2) ^ 27 := by
  have hquad : (g + 1) * g + 4 ≤ (g + 2) ^ 2 := by
    nlinarith
  have hpow4 : ((g + 1) * g + 4) ^ 4 ≤ ((g + 2) ^ 2) ^ 4 :=
    Nat.pow_le_pow_left hquad 4
  have hpow8 : ((g + 2) ^ 2) ^ 4 = (g + 2) ^ 8 := by ring
  rw [hpow8] at hpow4
  have hg2_ge : 2 ≤ g + 2 := by omega
  have h7 : 7 ≤ (g + 2) ^ 3 := by
    have h8 : 2 ^ 3 ≤ (g + 2) ^ 3 := Nat.pow_le_pow_left hg2_ge 3
    omega
  have hterm1 : 7 * ((g + 1) * g + 4) ^ 4 ≤ (g + 2) ^ 11 := by
    calc 7 * ((g + 1) * g + 4) ^ 4
        ≤ (g + 2) ^ 3 * (g + 2) ^ 8 := Nat.mul_le_mul h7 hpow4
      _ = (g + 2) ^ 11 := by ring
  have hterm2 : 6 * (g + 1) ≤ (g + 2) ^ 11 := by
    have h6 : 6 ≤ (g + 2) ^ 3 := by omega
    have hg1 : g + 1 ≤ (g + 2) ^ 8 := by
      have h1 : g + 1 ≤ g + 2 := by omega
      have h2 : g + 2 ≤ (g + 2) ^ 8 := Nat.le_self_pow (by decide) (g + 2)
      exact le_trans h1 h2
    calc 6 * (g + 1)
        ≤ (g + 2) ^ 3 * (g + 2) ^ 8 := Nat.mul_le_mul h6 hg1
      _ = (g + 2) ^ 11 := by ring
  have h2_le : 2 * (g + 2) ^ 11 ≤ (g + 2) ^ 12 := by
    calc 2 * (g + 2) ^ 11
        ≤ (g + 2) * (g + 2) ^ 11 := Nat.mul_le_mul_right _ hg2_ge
      _ = (g + 2) ^ 12 := by ring
  have h12_27 : (g + 2) ^ 12 ≤ (g + 2) ^ 27 :=
    Nat.pow_le_pow_right (by omega) (by decide)
  omega

private lemma fiveExp_bound_of_le {m g : ℕ} (hm : m ≤ (g + 1) * g) :
    fiveExponentialsConstant m g ≤ towerConst g := by
  have h4 : (m + 4) ^ 4 ≤ ((g + 1) * g + 4) ^ 4 :=
    Nat.pow_le_pow_left (by omega) 4
  have hg1_pow : (g + 1) ^ 6 ≤ 2 ^ (6 * (g + 1)) := by
    calc (g + 1) ^ 6
        ≤ (2 ^ (g + 1)) ^ 6 := Nat.pow_le_pow_left (nat_le_two_pow (g + 1)) 6
      _ = 2 ^ (6 * (g + 1)) := by rw [← pow_mul, mul_comm]
  have harg :
      2 ^ (7 * (m + 4) ^ 4) * (g + 1) ^ 6 ≤ 2 ^ ((g + 2) ^ 27) := by
    calc 2 ^ (7 * (m + 4) ^ 4) * (g + 1) ^ 6
        ≤ 2 ^ (7 * ((g + 1) * g + 4) ^ 4) * 2 ^ (6 * (g + 1)) :=
          Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left 7 h4)) hg1_pow
      _ = 2 ^ (7 * ((g + 1) * g + 4) ^ 4 + 6 * (g + 1)) := by rw [← pow_add]
      _ ≤ 2 ^ ((g + 2) ^ 27) :=
          Nat.pow_le_pow_right (by decide) (poly_eight_le_pow_twenty_seven g)
  rw [fiveExponentialsConstant, towerConst, ← tower_two_pow 5 ((g + 2) ^ 27)]
  exact tower_mono 5 harg

/-- Tower-constant dominance for torsion bounds: for all `d ≤ g` and `l ≤ g`,
`fiveExponentialsConstant ((d + 1) * l) g ≤ towerConst g`. -/
theorem fiveExponentialsConstant_torsion_le_towerConst {d l g : ℕ}
    (hd : d ≤ g) (hl : l ≤ g) :
    fiveExponentialsConstant ((d + 1) * l) g ≤ towerConst g :=
  fiveExp_bound_of_le (Nat.mul_le_mul (by omega) hl)

/-- Tower-constant dominance for field-counting bounds: for all `d ≤ g`,
`fiveExponentialsConstant d g ≤ towerConst g`. -/
theorem fiveExponentialsConstant_le_towerConst {d g : ℕ} (hd : d ≤ g) :
    fiveExponentialsConstant d g ≤ towerConst g := by
  have hd_prod : d ≤ (g + 1) * g := by
    calc d ≤ g := hd
      _ = 1 * g := (one_mul g).symm
      _ ≤ (g + 1) * g := Nat.mul_le_mul_right g (by omega)
  exact fiveExp_bound_of_le hd_prod

/-- **Redundancy Theorem for `ClassGroupsAndFields.lean`**
(machine-checking §XI of Rubinstein et al., *Alpöge's 41 Lean files described*, p. 28):
`CountsFiveExponentials` unconditionally implies `countsSixExponentials`. -/
theorem countsFiveExponentials_implies_countsSixExponentials :
    CountsFiveExponentials → countsSixExponentials := by
  rintro ⟨h1, h2, h3, h4, h5⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro g d hdg m hm
    have hc : (fiveExponentialsConstant d g : ℝ) ≤ (towerConst g : ℝ) := by
      exact_mod_cast fiveExponentialsConstant_le_towerConst hdg
    exact atMost_mono (h1 d g m hm) (subset_refl _)
      (mul_le_mul_of_nonneg_right hc (by positivity))
  · intro g d hdg D hD
    have hc : (fiveExponentialsConstant d g : ℝ) ≤ (towerConst g : ℝ) := by
      exact_mod_cast fiveExponentialsConstant_le_towerConst hdg
    exact atMost_mono (h2 d g D hD) (subset_refl _)
      (mul_le_mul_of_nonneg_right hc (by positivity))
  · intro g d hdg X hX
    have hc : (fiveExponentialsConstant d g : ℝ) ≤ (towerConst g : ℝ) := by
      exact_mod_cast fiveExponentialsConstant_le_towerConst hdg
    exact atMost_mono (h3 d g X hX) (subset_refl _)
      (mul_le_mul_of_nonneg_right hc (by positivity))
  · intro g d a hdg ha X hX
    have hc : (fiveExponentialsConstant d g : ℝ) ≤ (towerConst g : ℝ) := by
      exact_mod_cast fiveExponentialsConstant_le_towerConst hdg
    exact atMost_mono (h4 d a g ha X hX) (subset_refl _)
      (mul_le_mul_of_nonneg_right hc (by positivity))
  · intro g l hl hlg K _ _ hKdeg
    have hbase := h5 (finrank ℚ K) l g hl K rfl
    have hc :
        (fiveExponentialsConstant ((finrank ℚ K + 1) * l) g : ℝ) ≤ (towerConst g : ℝ) := by
      exact_mod_cast fiveExponentialsConstant_torsion_le_towerConst hKdeg hlg
    exact le_trans hbase (mul_le_mul_of_nonneg_right hc (by positivity))

/-- **Complete 10-to-3 Core Equivalence for `ClassGroupsAndFields.Statement`**:
the 10-conjunct top-level proposition `ClassGroupsAndFieldsStatement` is logically equivalent
to just the 3 core 5-exponential bounds `(a) UnramifiedOutsideWith`, `(d) MalleUpperWith`, and
`(e) ClassGroupTorsionWith`. -/
theorem classGroupsAndFieldsStatement_iff_threeCoreBounds :
    ClassGroupsAndFieldsStatement ↔
      (Torsion2Param.UnramifiedOutsideWith fiveExponentialsConstant ∧
       Torsion2Param.MalleUpperWith fiveExponentialsConstant ∧
       Torsion2Param.ClassGroupTorsionWith
         (fun d l g => fiveExponentialsConstant ((d + 1) * l) g)) := by
  constructor
  · rintro ⟨⟨h1, _, _, h4, h5⟩, _⟩
    exact ⟨h1, h4, h5⟩
  · rintro ⟨h1, h4, h5⟩
    have h2 := torsion_unramifiedOutside_implies_discriminantMultiplicity h1
    have h3 := torsion_discriminantMultiplicity_implies_nearlyLinear h2
    have hFive : CountsFiveExponentials := ⟨h1, h2, h3, h4, h5⟩
    exact ⟨hFive, countsFiveExponentials_implies_countsSixExponentials hFive⟩

end TowerDominanceAndRedundancyElimination

end

end TruthMines.ClassGroupsMalleFieldCounting
