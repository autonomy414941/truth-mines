import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import TruthMines.QuadraticClassGroupGenusTorsion.ChevalleyAmbiguousAndUnitIndex

/-!
# Gauss's Exact Quadratic `2`-Torsion Theorem, Odd Class Numbers, and Unconditional `2^k`-Torsion Bounds

For an arbitrary quadratic number field `K` (`Module.finrank ℚ K = 2`), this module completes
Gauss's genus theory for `ClassGroup (𝓞 K)` and settles the infinite family of all `2`-power
torsion exponents `l = 2 ^ k` (`k ∈ ℕ`) of Alpöge's `ClassGroupsAndFields.lean`
(`Torsion2Param.ClassGroupTorsionWith` at degree `d = 2`) unconditionally:

1. **Exact Norm-Sign Coboundary and Gauss's Exact `2`-Torsion Formula**:
   - Proves `[Cl(𝓞_K)[2] : A_amb(K)] = 1` whenever `discr K < 0`, whenever `∃ u : (𝓞 K)ˣ, norm u = -1`,
     or whenever `∀ α : K, norm α ≠ -1`.
   - When `0 < discr K`, no integral unit has norm `-1`, and `∃ α₀ : K, norm α₀ = -1` (e.g. `ℚ(√34)`),
     constructs an explicit half-split `2`-torsion ideal class outside `A_amb(K)` from the Dedekind
     prime factorization of `(α₀)` and proves `[Cl(𝓞_K)[2] : A_amb(K)] = 2`.
   - Combining with Chevalley's exact ambiguous class formula (`card_ambiguousClasses_exact`),
     establishes **Gauss's Exact Quadratic `2`-Torsion Formula** (`quadratic_classGroup_two_torsion_exact`):
     `#Cl(𝓞_K)[2] = 2 ^ (ω(|discr K|) - 1)` if `discr K < 0 ∨ ∃ α : K, Algebra.norm ℚ α = -1`, and
     `#Cl(𝓞_K)[2] = 2 ^ (ω(|discr K|) - 2)` otherwise (including whenever a prime `p ≡ 3 (mod 4)`
     divides `|discr K|` with `0 < discr K`).
   - Deduces **Gauss–Legendre's Odd Class Number Theorem** (`quadratic_odd_classNumber_iff`)
     characterizing `Odd (NumberField.classNumber K)` across all real and imaginary quadratic fields.
2. **Unconditional Resolution of All `2`-Power Exponents `l = 2 ^ k` in `ClassGroupsAndFields.lean`
   and Odd-Prime Reduction**:
   - Proves `#Cl(𝓞_K)[2 ^ k] ≤ 2 ^ (k * (ω(|discr K|) - 1))` for all `k ∈ ℕ`, and bounds
     `2 ^ (k * ω(n)) ≤ 2 ^ (k * 2 ^ (k * (g + 1))) * n ^ (1 / (g + 1)) ≤ fiveExponentialsConstant (3 * 2 ^ k) g * n ^ (1 / (g + 1))`,
     settling `quadratic_two_power_torsion_fiveExponentials` unconditionally for all `k, g ∈ ℕ`.
   - Proves `quadratic_brumer_silverman_iff_odd_primes`, reducing Brumer–Silverman `l`-torsion
     bounds on quadratic ideal class groups across all `l ≥ 1` to odd prime exponents `p ≥ 3`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.QuadraticClassGroupGenusTorsion

open NumberField IsDedekindDomain FractionalIdeal Ideal Module
open scoped Classical nonZeroDivisors

noncomputable section

section GaussExactTwoTorsionAndOddClassNumber

/-- The `2`-torsion subgroup `Cl(𝓞_K)[2] = {c : ClassGroup (𝓞 K) | c ^ 2 = 1}`. -/
def twoTorsionClasses (K : Type*) [Field K] [NumberField K] :
    Subgroup (ClassGroup (𝓞 K)) where
  carrier := {c : ClassGroup (𝓞 K) | c ^ 2 = 1}
  one_mem' := one_pow 2
  mul_mem' {a b} ha hb := by
    change (a * b) ^ 2 = 1
    rw [mul_pow, ha, hb, mul_one]
  inv_mem' {a} ha := by
    change a⁻¹ ^ 2 = 1
    rw [inv_pow, ha, inv_one]

lemma ambiguousClasses_le_twoTorsion (K : Type*) [Field K] [NumberField K]
    (hdeg : finrank ℚ K = 2) :
    ambiguousClasses K hdeg ≤ twoTorsionClasses K :=
  fun _ hc => ambiguousClasses_sq_eq_one hdeg hc

/-- Every invertible fractional ideal `I` representing a `2`-torsion class satisfies
`σ(I) = toPrincipalIdeal (𝓞 K) K α * I` for some `α : Kˣ` with `Algebra.norm ℚ α ∈ {1, -1}`. -/
lemma twoTorsion_rep_cocycle {K : Type*} [Field K] [NumberField K]
    (hdeg : finrank ℚ K = 2) {I : (FractionalIdeal (𝓞 K)⁰ K)ˣ}
    (hI2 : (ClassGroup.mk K I) ^ 2 = 1) :
    ∃ α : Kˣ,
      quadIdealEquiv K hdeg I = toPrincipalIdeal (𝓞 K) K α * I ∧
      (Algebra.norm ℚ (α : K) = 1 ∨ Algebra.norm ℚ (α : K) = -1) := by
  have hσc : ClassGroup.mk K (quadIdealEquiv K hdeg I) = ClassGroup.mk K I := by
    rw [← quadClassEquiv_mk, quadClassEquiv_eq_inv]
    apply mul_left_cancel (a := ClassGroup.mk K I)
    rw [mul_inv_cancel, ← sq, hI2]
  have hquot_one : ClassGroup.mk K (quadIdealEquiv K hdeg I * I⁻¹) = 1 := by
    rw [map_mul, map_inv, hσc, mul_inv_cancel]
  rw [ClassGroup.mk_eq_one_iff] at hquot_one
  obtain ⟨a, ha⟩ := @Submodule.IsPrincipal.principal _ _ _ _ _ _ hquot_one
  have ha_span :
      ((quadIdealEquiv K hdeg I * I⁻¹ : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
        FractionalIdeal (𝓞 K)⁰ K) = spanSingleton (𝓞 K)⁰ a := by
    ext x
    have hx := SetLike.ext_iff.mp ha x
    rwa [← coe_spanSingleton (𝓞 K)⁰ a] at hx
  have ha_ne : a ≠ 0 := by
    intro h0
    rw [h0, map_zero] at ha_span
    exact (quadIdealEquiv K hdeg I * I⁻¹).ne_zero ha_span
  let α : Kˣ := Units.mk0 a ha_ne
  have hα_eq : quadIdealEquiv K hdeg I * I⁻¹ = toPrincipalIdeal (𝓞 K) K α := by
    ext1
    rw [ha_span, coe_toPrincipalIdeal]
    rfl
  have hαI : quadIdealEquiv K hdeg I = toPrincipalIdeal (𝓞 K) K α * I := by
    rw [← hα_eq, inv_mul_cancel_right]
  -- Apply σ to hαI to deduce toPrincipalIdeal (σ α * α) = 1, hence (norm α)^2 = norm u = ±1
  have hσ2 :
      I = toPrincipalIdeal (𝓞 K) K
        (Units.map (quadAut K hdeg).toRingHom.toMonoidHom α * α) * I := by
    calc I = quadIdealEquiv K hdeg (quadIdealEquiv K hdeg I) :=
          (quadIdealEquiv_involutive K hdeg I).symm
      _ = quadIdealEquiv K hdeg (toPrincipalIdeal (𝓞 K) K α * I) := by rw [hαI]
      _ = toPrincipalIdeal (𝓞 K) K (Units.map (quadAut K hdeg).toRingHom.toMonoidHom α) *
            (toPrincipalIdeal (𝓞 K) K α * I) := by
          rw [map_mul, quadIdealEquiv_toPrincipalIdeal, hαI]
      _ = _ := by rw [← mul_assoc, ← map_mul]
  have hprin1 :
      toPrincipalIdeal (𝓞 K) K
        (Units.map (quadAut K hdeg).toRingHom.toMonoidHom α * α) = 1 := by
    apply mul_right_cancel (b := I)
    rw [one_mul]
    exact hσ2.symm
  obtain ⟨u, hu⟩ := (toPrincipalIdeal_eq_one_iff _).mp hprin1
  have hu_norm_eq :
      algebraMap (𝓞 K) K (u : 𝓞 K) = algebraMap ℚ K (Algebra.norm ℚ (α : K)) := by
    rw [hu]
    change quadAut K hdeg (α : K) * (α : K) = _
    rw [mul_comm, mul_quadAut_eq_norm]
  have hsq_eq : (Algebra.norm ℚ (α : K)) ^ 2 =
      Algebra.norm ℚ (algebraMap (𝓞 K) K (u : 𝓞 K)) := by
    rw [← norm_algebraMap_rat hdeg (Algebra.norm ℚ (α : K)), ← hu_norm_eq]
  have hsq1 : (Algebra.norm ℚ (α : K)) ^ 2 = 1 := by
    rcases unit_norm_eq_one_or_neg_one u with hu1 | hum1
    · rw [hsq_eq, hu1]
    · exfalso
      have hnn : 0 ≤ (Algebra.norm ℚ (α : K)) ^ 2 := sq_nonneg _
      rw [hsq_eq, hum1] at hnn
      linarith
  exact ⟨α, hαI, sq_eq_one_iff.mp hsq1⟩

/-- If `σ(I) = toPrincipalIdeal α * I` with `Algebra.norm ℚ α = 1`, then `[I] ∈ ambiguousClasses`. -/
lemma mem_ambiguousClasses_of_cocycle_norm_one {K : Type*} [Field K] [NumberField K]
    (hdeg : finrank ℚ K = 2) {I : (FractionalIdeal (𝓞 K)⁰ K)ˣ} {α : Kˣ}
    (hαI : quadIdealEquiv K hdeg I = toPrincipalIdeal (𝓞 K) K α * I)
    (hnorm1 : Algebra.norm ℚ (α : K) = 1) :
    ClassGroup.mk K I ∈ ambiguousClasses K hdeg := by
  obtain ⟨γ, hγ⟩ := (quadratic_hilbert90 hdeg (α : K)).mp hnorm1
  let J : (FractionalIdeal (𝓞 K)⁰ K)ˣ := toPrincipalIdeal (𝓞 K) K γ * I
  have hJ_amb : J ∈ ambiguousIdeals K hdeg := by
    have hσγ_ne : quadAut K hdeg (γ : K) ≠ 0 := by
      intro h0
      have h := congrArg (quadAut K hdeg) h0
      rw [quadAut_involutive K hdeg (γ : K), map_zero] at h
      exact Units.ne_zero γ h
    have hunit : Units.map (quadAut K hdeg).toRingHom.toMonoidHom γ * α = γ := by
      apply Units.ext
      rw [Units.val_mul]
      change quadAut K hdeg (γ : K) * (α : K) = (γ : K)
      rw [hγ]
      exact mul_div_cancel₀ (γ : K) hσγ_ne
    change quadIdealEquiv K hdeg J = J
    dsimp [J]
    rw [map_mul, quadIdealEquiv_toPrincipalIdeal, hαI, ← mul_assoc, ← map_mul, hunit]
  refine ⟨J, hJ_amb, ?_⟩
  dsimp [J]
  rw [map_mul]
  have hprin_mk : ClassGroup.mk K (toPrincipalIdeal (𝓞 K) K γ) = 1 := by
    rw [ClassGroup.mk_eq_one_iff]
    exact ⟨(γ : K), by simp [coe_spanSingleton]⟩
  rw [hprin_mk, one_mul]

/-- Whenever no element of `K` has norm `-1`, `Cl(𝓞_K)[2] = A_amb(K)`. -/
lemma twoTorsion_eq_ambiguous_of_no_field_norm_neg_one {K : Type*} [Field K] [NumberField K]
    (hdeg : finrank ℚ K = 2) (hno : ∀ x : K, Algebra.norm ℚ x ≠ -1) :
    twoTorsionClasses K = ambiguousClasses K hdeg := by
  apply le_antisymm _ (ambiguousClasses_le_twoTorsion K hdeg)
  intro c hc
  refine ClassGroup.induction K (fun I hI2 => ?_) c hc
  obtain ⟨α, hαI, hnorm⟩ := twoTorsion_rep_cocycle hdeg hI2
  exact mem_ambiguousClasses_of_cocycle_norm_one hdeg hαI
    (hnorm.resolve_right (hno (α : K)))

/-- Whenever an integral unit `u : (𝓞 K)ˣ` has norm `-1`, `Cl(𝓞_K)[2] = A_amb(K)`. -/
lemma twoTorsion_eq_ambiguous_of_exists_unit_norm_neg_one {K : Type*} [Field K] [NumberField K]
    (hdeg : finrank ℚ K = 2)
    (hex : ∃ u : (𝓞 K)ˣ, Algebra.norm ℚ (algebraMap (𝓞 K) K (u : 𝓞 K)) = -1) :
    twoTorsionClasses K = ambiguousClasses K hdeg := by
  obtain ⟨u, hu⟩ := hex
  apply le_antisymm _ (ambiguousClasses_le_twoTorsion K hdeg)
  intro c hc
  refine ClassGroup.induction K (fun I hI2 => ?_) c hc
  obtain ⟨α, hαI, hnorm⟩ := twoTorsion_rep_cocycle hdeg hI2
  rcases hnorm with h1 | hm1
  · exact mem_ambiguousClasses_of_cocycle_norm_one hdeg hαI h1
  · let uK : Kˣ := Units.map (algebraMap (𝓞 K) K).toMonoidHom u
    have huK1 : toPrincipalIdeal (𝓞 K) K uK = 1 :=
      (toPrincipalIdeal_eq_one_iff uK).mpr ⟨u, rfl⟩
    let α' : Kˣ := uK * α
    have hα'I : quadIdealEquiv K hdeg I = toPrincipalIdeal (𝓞 K) K α' * I := by
      dsimp [α']
      rw [map_mul, huK1, one_mul, hαI]
    have hnorm' : Algebra.norm ℚ (α' : K) = 1 := by
      change Algebra.norm ℚ (algebraMap (𝓞 K) K (u : 𝓞 K) * (α : K)) = 1
      rw [map_mul, hu, hm1]
      ring
    exact mem_ambiguousClasses_of_cocycle_norm_one hdeg hα'I hnorm'

/-- **Half-Split Ideal Realization of a Non-Ambiguous `2`-Torsion Class**:
if `∃ x₀ : K, Algebra.norm ℚ x₀ = -1` while no integral unit has norm `-1`, then
`((ambiguousClasses K hdeg).subgroupOf (twoTorsionClasses K)).index = 2`, so
`Nat.card (twoTorsionClasses K) = 2 * Nat.card (ambiguousClasses K hdeg)`. -/
lemma card_twoTorsion_eq_two_mul_ambiguous_of_field_norm_neg_one {K : Type*} [Field K]
    [NumberField K] (hdeg : finrank ℚ K = 2)
    (hfield : ∃ x₀ : K, Algebra.norm ℚ x₀ = -1)
    (hno_unit : ¬ ∃ u : (𝓞 K)ˣ, Algebra.norm ℚ (algebraMap (𝓞 K) K (u : 𝓞 K)) = -1) :
    Nat.card (twoTorsionClasses K) = 2 * Nat.card (ambiguousClasses K hdeg) := by
  obtain ⟨x₀, hx₀⟩ := hfield
  have hx₀_ne : x₀ ≠ 0 := by
    intro h0
    rw [h0, Algebra.norm_zero] at hx₀
    norm_num at hx₀
  let α₀ : Kˣ := Units.mk0 x₀ hx₀_ne
  -- Step 1: Build I₀ with σ(I₀) = toPrincipalIdeal α₀ * I₀ from the prime factorization of (x₀)
  have hα₀_prod_one :
      toPrincipalIdeal (𝓞 K) K α₀ * quadIdealEquiv K hdeg (toPrincipalIdeal (𝓞 K) K α₀) = 1 := by
    rw [quadIdealEquiv_toPrincipalIdeal, ← map_mul, toPrincipalIdeal_eq_one_iff]
    refine ⟨-1, ?_⟩
    change algebraMap (𝓞 K) K (-1 : 𝓞 K) = x₀ * quadAut K hdeg x₀
    rw [mul_quadAut_eq_norm hdeg, hx₀]
    simp
  have hcount_antisym : ∀ v : HeightOneSpectrum (𝓞 K),
      count K v (spanSingleton (𝓞 K)⁰ x₀) +
        count K (quadSpectrumEquiv K hdeg v) (spanSingleton (𝓞 K)⁰ x₀) = 0 := by
    intro v
    have hval := congrArg (fun J : (FractionalIdeal (𝓞 K)⁰ K)ˣ => count K v J.1) hα₀_prod_one
    have hσnz : quadFracRingEquiv K hdeg
        ((toPrincipalIdeal (𝓞 K) K α₀ : _) : FractionalIdeal (𝓞 K)⁰ K) ≠ 0 :=
      (quadIdealEquiv K hdeg (toPrincipalIdeal (𝓞 K) K α₀)).ne_zero
    dsimp at hval
    rw [count_one, count_mul K v (toPrincipalIdeal (𝓞 K) K α₀).ne_zero hσnz,
      count_quadFracRingEquiv hdeg v (toPrincipalIdeal (𝓞 K) K α₀).ne_zero] at hval
    simpa [α₀] using hval
  have hfin : {w : HeightOneSpectrum (𝓞 K) |
      count K w (spanSingleton (𝓞 K)⁰ x₀) ≠ 0}.Finite :=
    finite_factors (spanSingleton (𝓞 K)⁰ x₀)
  let supp : Finset (HeightOneSpectrum (𝓞 K)) := hfin.toFinset
  have hmem_supp : ∀ w : HeightOneSpectrum (𝓞 K),
      w ∈ supp ↔ count K w (spanSingleton (𝓞 K)⁰ x₀) ≠ 0 :=
    fun w => Set.Finite.mem_toFinset hfin
  have hσ_mem_supp : ∀ w ∈ supp, quadSpectrumEquiv K hdeg w ∈ supp := by
    intro w hw
    rw [hmem_supp] at hw ⊢
    have hanti := hcount_antisym w
    omega
  have hσ_ne_on_supp : ∀ w ∈ supp, quadSpectrumEquiv K hdeg w ≠ w := by
    intro w hw hfix
    have hanti := hcount_antisym w
    rw [hfix] at hanti
    have hc0 : count K w (spanSingleton (𝓞 K)⁰ x₀) = 0 := by omega
    exact ((hmem_supp w).mp hw) hc0
  let idxEquiv : supp ≃ Fin supp.card := supp.equivFin
  let halfSupp : Finset (HeightOneSpectrum (𝓞 K)) :=
    (supp.attach.filter fun w =>
      idxEquiv w < idxEquiv ⟨quadSpectrumEquiv K hdeg w.1, hσ_mem_supp w.1 w.2⟩).map
      ⟨Subtype.val, Subtype.val_injective⟩
  have hmem_halfSupp : ∀ {v : HeightOneSpectrum (𝓞 K)} (hv : v ∈ supp),
      v ∈ halfSupp ↔
        idxEquiv ⟨v, hv⟩ < idxEquiv ⟨quadSpectrumEquiv K hdeg v, hσ_mem_supp v hv⟩ := by
    intro v hv
    simp [halfSupp, hv]
  let uOf : HeightOneSpectrum (𝓞 K) → (FractionalIdeal (𝓞 K)⁰ K)ˣ := fun w =>
    Units.mk0 (w.asIdeal : FractionalIdeal (𝓞 K)⁰ K) (coeIdeal_ne_zero.mpr w.ne_bot)
  let I₀ : (FractionalIdeal (𝓞 K)⁰ K)ˣ :=
    ∏ w ∈ halfSupp, (uOf w) ^ (-count K w (spanSingleton (𝓞 K)⁰ x₀))
  have hcount_I₀ : ∀ v : HeightOneSpectrum (𝓞 K),
      count K v I₀.1 =
        if v ∈ halfSupp then -count K v (spanSingleton (𝓞 K)⁰ x₀) else 0 := by
    intro v
    have hcoe : I₀.1 =
        ∏ w ∈ halfSupp,
          ((w.asIdeal : FractionalIdeal (𝓞 K)⁰ K)) ^
            (-count K w (spanSingleton (𝓞 K)⁰ x₀)) := by
      dsimp [I₀]
      push_cast
      rfl
    rw [hcoe, count_prod]
    · simp only [count_zpow]
      by_cases hvh : v ∈ halfSupp
      · rw [ite_eq_left hvh, Finset.sum_eq_single v]
        · rw [count_self, mul_one]
        · intro w _ hwne
          rw [count_maximal_coprime K v hwne, mul_zero]
        · intro hnot; exact (hnot hvh).elim
      · rw [ite_eq_right hvh]
        refine Finset.sum_eq_zero fun w hw => ?_
        have hne_val : w ≠ v := fun h => hvh (h ▸ hw)
        rw [count_maximal_coprime K v hne_val, mul_zero]
    · intro w _
      exact zpow_ne_zero _ (coeIdeal_ne_zero.mpr w.ne_bot)
  -- Verify σ(I₀) = toPrincipalIdeal α₀ * I₀ pointwise via count!
  have hσI₀ : quadIdealEquiv K hdeg I₀ = toPrincipalIdeal (𝓞 K) K α₀ * I₀ := by
    apply Units.ext
    have h1_nz : ((quadIdealEquiv K hdeg I₀ : _) : FractionalIdeal (𝓞 K)⁰ K) ≠ 0 :=
      (quadIdealEquiv K hdeg I₀).ne_zero
    have h2_nz : ((toPrincipalIdeal (𝓞 K) K α₀ * I₀ : _) : FractionalIdeal (𝓞 K)⁰ K) ≠ 0 :=
      (toPrincipalIdeal (𝓞 K) K α₀ * I₀).ne_zero
    rw [← finprod_heightOneSpectrum_factorization' (K := K) h1_nz,
        ← finprod_heightOneSpectrum_factorization' (K := K) h2_nz]
    refine finprod_congr fun v => ?_
    congr 1
    rw [coe_quadIdealEquiv, count_quadFracRingEquiv hdeg v I₀.ne_zero,
      Units.val_mul, count_mul K v (toPrincipalIdeal (𝓞 K) K α₀).ne_zero I₀.ne_zero,
      coe_toPrincipalIdeal]
    change count K (quadSpectrumEquiv K hdeg v) I₀.1 =
      count K v (spanSingleton (𝓞 K)⁰ x₀) + count K v I₀.1
    rw [hcount_I₀ (quadSpectrumEquiv K hdeg v), hcount_I₀ v]
    by_cases hv : v ∈ supp
    · have hσv : quadSpectrumEquiv K hdeg v ∈ supp := hσ_mem_supp v hv
      let sv : {w // w ∈ supp} := ⟨v, hv⟩
      let sσv : {w // w ∈ supp} := ⟨quadSpectrumEquiv K hdeg v, hσv⟩
      have hne_sub : sσv ≠ sv := fun h => hσ_ne_on_supp v hv (congrArg Subtype.val h)
      have hne_idx : idxEquiv sv ≠ idxEquiv sσv := fun h => hne_sub (idxEquiv.injective h).symm
      have hσsσv :
          (⟨quadSpectrumEquiv K hdeg sσv.1, hσ_mem_supp sσv.1 sσv.2⟩ : {w // w ∈ supp}) = sv := by
        apply Subtype.ext
        exact quadSpectrumEquiv_involutive K hdeg v
      rcases lt_or_gt_of_ne hne_idx with hlt | hgt
      · have h_in : v ∈ halfSupp := (hmem_halfSupp hv).mpr hlt
        have hσ_out : quadSpectrumEquiv K hdeg v ∉ halfSupp := by
          rw [hmem_halfSupp hσv]
          change ¬ idxEquiv sσv < idxEquiv ⟨quadSpectrumEquiv K hdeg sσv.1, hσ_mem_supp sσv.1 sσv.2⟩
          rw [hσsσv]
          exact not_lt_of_gt hlt
        rw [ite_eq_right hσ_out, ite_eq_left h_in]
        omega
      · have h_out : v ∉ halfSupp := by
          rw [hmem_halfSupp hv]
          exact not_lt_of_gt hgt
        have hσ_in : quadSpectrumEquiv K hdeg v ∈ halfSupp := by
          rw [hmem_halfSupp hσv]
          change idxEquiv sσv < idxEquiv ⟨quadSpectrumEquiv K hdeg sσv.1, hσ_mem_supp sσv.1 sσv.2⟩
          rw [hσsσv]
          exact hgt
        rw [ite_eq_left hσ_in, ite_eq_right h_out]
        have hanti := hcount_antisym v
        omega
    · have hv_out : v ∉ halfSupp := by
        intro hmem
        simp only [halfSupp, Finset.mem_map, Finset.mem_filter, Finset.mem_attach, true_and,
          Function.Embedding.coeFn_mk] at hmem
        rcases hmem with ⟨w, _, rfl⟩
        exact hv w.2
      have hσv_out : quadSpectrumEquiv K hdeg v ∉ halfSupp := by
        intro hmem
        simp only [halfSupp, Finset.mem_map, Finset.mem_filter, Finset.mem_attach, true_and,
          Function.Embedding.coeFn_mk] at hmem
        rcases hmem with ⟨w, _, hw⟩
        have hmem_s : quadSpectrumEquiv K hdeg v ∈ supp := hw ▸ w.2
        have := hσ_mem_supp _ hmem_s
        rw [quadSpectrumEquiv_involutive] at this
        exact hv this
      rw [ite_eq_right hσv_out, ite_eq_right hv_out]
      have hc0 : count K v (spanSingleton (𝓞 K)⁰ x₀) = 0 := by
        by_contra hne
        exact hv ((hmem_supp v).mpr hne)
      omega
  -- Step 2: Show c₀ = ClassGroup.mk K I₀ is in twoTorsionClasses K \ ambiguousClasses K hdeg
  let c₀ : ClassGroup (𝓞 K) := ClassGroup.mk K I₀
  have hc₀_two : c₀ ∈ twoTorsionClasses K := by
    change c₀ ^ 2 = 1
    have hσc₀ : quadClassEquiv K hdeg c₀ = c₀ := by
      dsimp [c₀]
      rw [quadClassEquiv_mk, hσI₀, map_mul]
      have hprin : ClassGroup.mk K (toPrincipalIdeal (𝓞 K) K α₀) = 1 := by
        rw [ClassGroup.mk_eq_one_iff]
        exact ⟨x₀, by simp [α₀, coe_spanSingleton]⟩
      rw [hprin, one_mul]
    rw [quadClassEquiv_eq_inv] at hσc₀
    calc c₀ ^ 2
        = c₀⁻¹ * c₀ := by rw [sq]; nth_rw 1 [← hσc₀]
      _ = 1 := inv_mul_cancel c₀
  have hc₀_not_amb : c₀ ∉ ambiguousClasses K hdeg := by
    rintro ⟨J, hJ_amb, hJ_mk⟩
    have hquot1 : ClassGroup.mk K (J * I₀⁻¹) = 1 := by
      rw [map_mul, map_inv, hJ_mk]
      exact mul_inv_cancel c₀
    rw [ClassGroup.mk_eq_one_iff] at hquot1
    obtain ⟨b, hb⟩ := @Submodule.IsPrincipal.principal _ _ _ _ _ _ hquot1
    have hb_span :
        ((J * I₀⁻¹ : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K) =
          spanSingleton (𝓞 K)⁰ b := by
      ext x
      have hx := SetLike.ext_iff.mp hb x
      rwa [← coe_spanSingleton (𝓞 K)⁰ b] at hx
    have hb_ne : b ≠ 0 := by
      intro h0
      rw [h0, map_zero] at hb_span
      exact (J * I₀⁻¹).ne_zero hb_span
    let β : Kˣ := Units.mk0 b hb_ne
    have hb_eq : J * I₀⁻¹ = toPrincipalIdeal (𝓞 K) K β := by
      ext1
      rw [hb_span, coe_toPrincipalIdeal]
      rfl
    have hJ_eq : J = toPrincipalIdeal (𝓞 K) K β * I₀ := by
      rw [← hb_eq, inv_mul_cancel_right]
    have hJ_amb' : quadIdealEquiv K hdeg J = J := hJ_amb
    rw [hJ_eq, map_mul, quadIdealEquiv_toPrincipalIdeal, hσI₀, ← mul_assoc, ← map_mul] at hJ_amb'
    have hprin_eq :
        toPrincipalIdeal (𝓞 K) K (Units.map (quadAut K hdeg).toRingHom.toMonoidHom β * α₀) =
          toPrincipalIdeal (𝓞 K) K β :=
      mul_right_cancel hJ_amb'
    have hprin1 :
        toPrincipalIdeal (𝓞 K) K
          (β⁻¹ * (Units.map (quadAut K hdeg).toRingHom.toMonoidHom β * α₀)) = 1 := by
      rw [map_mul, map_inv, hprin_eq, inv_mul_cancel]
    obtain ⟨u, hu⟩ := (toPrincipalIdeal_eq_one_iff _).mp hprin1
    apply hno_unit
    refine ⟨u, ?_⟩
    have hnorm_β : Algebra.norm ℚ (β : K) ≠ 0 := Algebra.norm_ne_zero_iff.mpr hb_ne
    have hu_val : algebraMap (𝓞 K) K (u : 𝓞 K) =
        (β : K)⁻¹ * (quadAut K hdeg (β : K) * x₀) := hu
    apply mul_left_cancel₀ hnorm_β
    rw [← map_mul, hu_val]
    have hcancel : (β : K) * ((β : K)⁻¹ * (quadAut K hdeg (β : K) * x₀)) =
        quadAut K hdeg (β : K) * x₀ := by
      field_simp [hb_ne]
    rw [hcancel, map_mul, norm_quadAut, hx₀]
  -- Step 3: Show any two non-ambiguous 2-torsion classes lie in the same coset!
  have hcoset_two : ∀ {c₁ c₂ : ClassGroup (𝓞 K)},
      c₁ ∈ twoTorsionClasses K → c₂ ∈ twoTorsionClasses K →
      c₁ ∉ ambiguousClasses K hdeg → c₂ ∉ ambiguousClasses K hdeg →
      c₁⁻¹ * c₂ ∈ ambiguousClasses K hdeg := by
    intro c₁ c₂ hc₁ hc₂ hna₁ hna₂
    refine ClassGroup.induction K (fun I₁ h1 hna1 => ?_) c₁ hc₁ hna₁
    refine ClassGroup.induction K (fun I₂ h2 hna2 => ?_) c₂ hc₂ hna₂
    obtain ⟨α₁, hα₁I, hnorm₁⟩ := twoTorsion_rep_cocycle hdeg h1
    obtain ⟨α₂, hα₂I, hnorm₂⟩ := twoTorsion_rep_cocycle hdeg h2
    have hm₁ : Algebra.norm ℚ (α₁ : K) = -1 :=
      hnorm₁.resolve_left fun hpos => hna1 (mem_ambiguousClasses_of_cocycle_norm_one hdeg hα₁I hpos)
    have hm₂ : Algebra.norm ℚ (α₂ : K) = -1 :=
      hnorm₂.resolve_left fun hpos => hna2 (mem_ambiguousClasses_of_cocycle_norm_one hdeg hα₂I hpos)
    have hself₁ : (ClassGroup.mk K I₁)⁻¹ = ClassGroup.mk K I₁ := by
      apply mul_left_cancel (a := ClassGroup.mk K I₁)
      rw [mul_inv_cancel, ← sq, h1]
    rw [hself₁, ← map_mul]
    have hα12 : quadIdealEquiv K hdeg (I₁ * I₂) =
        toPrincipalIdeal (𝓞 K) K (α₁ * α₂) * (I₁ * I₂) := by
      rw [map_mul, hα₁I, hα₂I, map_mul]
      exact mul_mul_mul_comm _ _ _ _
    have hnorm12 : Algebra.norm ℚ ((α₁ * α₂ : Kˣ) : K) = 1 := by
      rw [Units.val_mul, map_mul, hm₁, hm₂]
      ring
    exact mem_ambiguousClasses_of_cocycle_norm_one hdeg hα12 hnorm12
  -- Conclude index = 2 via Nat.card_eq_two_iff on the quotient!
  let H : Subgroup (twoTorsionClasses K) :=
    (ambiguousClasses K hdeg).subgroupOf (twoTorsionClasses K)
  have hH_card : Nat.card H = Nat.card (ambiguousClasses K hdeg) :=
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe (ambiguousClasses_le_twoTorsion K hdeg)).toEquiv
  have hH_idx : H.index = 2 := by
    rw [Subgroup.index_eq_card, Nat.card_eq_two_iff]
    let g₀ : twoTorsionClasses K := ⟨c₀, hc₀_two⟩
    refine ⟨1, QuotientGroup.mk g₀, ?_, ?_⟩
    · intro h1
      exact hc₀_not_amb ((QuotientGroup.eq_one_iff g₀).mp h1.symm)
    · ext q
      refine QuotientGroup.induction_on q fun g => ?_
      simp only [Set.mem_univ, iff_true, Set.mem_insert_iff, Set.mem_singleton_iff]
      by_cases hg : g.1 ∈ ambiguousClasses K hdeg
      · left
        exact (QuotientGroup.eq_one_iff g).mpr hg
      · right
        rw [QuotientGroup.eq]
        exact hcoset_two g.2 hc₀_two hg hc₀_not_amb
  have hlagrange := Subgroup.card_mul_index H
  rw [hH_card, hH_idx, mul_comm] at hlagrange
  exact hlagrange.symm

/-- **Gauss's Exact Quadratic `2`-Torsion Theorem**:
for every quadratic number field `K` (`finrank ℚ K = 2`),
`Nat.card {c : ClassGroup (𝓞 K) // c ^ 2 = 1}` equals:
- `2 ^ (ω(|discr K|) - 1)` if `discr K < 0 ∨ ∃ α : K, Algebra.norm ℚ α = -1`;
- `2 ^ (ω(|discr K|) - 2)` otherwise (`0 < discr K` and `∀ α : K, Algebra.norm ℚ α ≠ -1`). -/
theorem quadratic_classGroup_two_torsion_exact (K : Type*) [Field K] [NumberField K]
    (hdeg : finrank ℚ K = 2) :
    Nat.card {c : ClassGroup (𝓞 K) // c ^ 2 = 1} =
      if discr K < 0 ∨ ∃ α : K, Algebra.norm ℚ α = -1 then
        2 ^ ((discr K).natAbs.primeFactors.card - 1)
      else
        2 ^ ((discr K).natAbs.primeFactors.card - 2) := by
  change Nat.card (twoTorsionClasses K) = _
  obtain ⟨hamb1, hamb2⟩ := card_ambiguousClasses_exact K hdeg
  by_cases hcond : discr K < 0 ∨ ∃ α : K, Algebra.norm ℚ α = -1
  · rw [ite_eq_left hcond]
    rcases hcond with hneg | hfield
    · have hno_neg1 : ∀ x : K, Algebra.norm ℚ x ≠ -1 := by
        intro x hx
        by_cases hx0 : x = 0
        · subst hx0; simp at hx
        · have hpos := norm_pos_of_discr_neg hdeg hneg hx0
          linarith
      rw [twoTorsion_eq_ambiguous_of_no_field_norm_neg_one hdeg hno_neg1]
      exact hamb1 (Or.inl hneg)
    · rcases lt_trichotomy (discr K) 0 with hneg | h0 | hpos
      · have hno_neg1 : ∀ x : K, Algebra.norm ℚ x ≠ -1 := by
          intro x hx
          by_cases hx0 : x = 0
          · subst hx0; simp at hx
          · have hpos_n := norm_pos_of_discr_neg hdeg hneg hx0
            linarith
        rw [twoTorsion_eq_ambiguous_of_no_field_norm_neg_one hdeg hno_neg1]
        exact hamb1 (Or.inl hneg)
      · exact (NumberField.discr_ne_zero K h0).elim
      · by_cases hunit : ∃ u : (𝓞 K)ˣ, Algebra.norm ℚ (algebraMap (𝓞 K) K (u : 𝓞 K)) = -1
        · rw [twoTorsion_eq_ambiguous_of_exists_unit_norm_neg_one hdeg hunit]
          exact hamb1 (Or.inr hunit)
        · rw [card_twoTorsion_eq_two_mul_ambiguous_of_field_norm_neg_one hdeg hfield hunit]
          obtain ⟨homega2, hamb_val⟩ := hamb2 ⟨hpos, hunit⟩
          rw [hamb_val, mul_comm, ← pow_succ,
            show (discr K).natAbs.primeFactors.card - 2 + 1 =
              (discr K).natAbs.primeFactors.card - 1 by omega]
  · rw [ite_eq_right hcond]
    push Not at hcond
    obtain ⟨hnonneg, hno_field⟩ := hcond
    have hpos : 0 < discr K :=
      lt_of_le_of_ne hnonneg (Ne.symm (NumberField.discr_ne_zero K))
    have hno_unit : ¬ ∃ u : (𝓞 K)ˣ, Algebra.norm ℚ (algebraMap (𝓞 K) K (u : 𝓞 K)) = -1 := by
      rintro ⟨u, hu⟩
      exact hno_field (algebraMap (𝓞 K) K (u : 𝓞 K)) hu
    rw [twoTorsion_eq_ambiguous_of_no_field_norm_neg_one hdeg hno_field]
    exact (hamb2 ⟨hpos, hno_unit⟩).2

/-- **Universal Sharp Gauss Upper Bound `#Cl(𝓞_K)[2] ≤ 2 ^ (ω(|discr K|) - 1)`**:
holds for every quadratic number field `K` (`finrank ℚ K = 2`), both real and imaginary. -/
theorem quadratic_classGroup_two_torsion_le_two_pow_sub_one (K : Type*) [Field K] [NumberField K]
    (hdeg : finrank ℚ K = 2) :
    Nat.card {c : ClassGroup (𝓞 K) // c ^ 2 = 1} ≤
      2 ^ ((discr K).natAbs.primeFactors.card - 1) := by
  rw [quadratic_classGroup_two_torsion_exact K hdeg]
  split_ifs
  · exact le_refl _
  · exact Nat.pow_le_pow_right (by decide) (by omega)

/-- Concrete `p ≡ 3 (mod 4)` real-quadratic exact `2`-torsion formula
`#Cl(𝓞_K)[2] = 2 ^ (ω(|discr K|) - 2)`. -/
theorem quadratic_classGroup_two_torsion_of_prime_mod_four_eq_three
    {K : Type*} [Field K] [NumberField K] (hdeg : finrank ℚ K = 2)
    (hpos : 0 < discr K) {p : ℕ} (hp : p.Prime) (hmod : p % 4 = 3)
    (hdvd : p ∣ (discr K).natAbs) :
    Nat.card {c : ClassGroup (𝓞 K) // c ^ 2 = 1} =
      2 ^ ((discr K).natAbs.primeFactors.card - 2) := by
  rw [quadratic_classGroup_two_torsion_exact K hdeg, ite_eq_right]
  rintro (hneg | ⟨α, hα⟩)
  · omega
  · exact no_norm_neg_one_of_prime_mod_four_eq_three hdeg hp hmod hdvd α hα

private lemma odd_natCard_iff_two_torsion_eq_one (G : Type*) [CommGroup G] [Finite G] :
    Odd (Nat.card G) ↔ Nat.card {g : G // g ^ 2 = 1} = 1 := by
  let _ : Fintype G := Fintype.ofFinite G
  constructor
  · intro hodd
    have heq_one : ∀ g : G, g ^ 2 = 1 → g = 1 := fun g hg2 => by
      have hdvd2 : orderOf g ∣ 2 := orderOf_dvd_of_pow_eq_one hg2
      have hdvdG : orderOf g ∣ Nat.card G := orderOf_dvd_natCard g
      have hcop : Nat.Coprime 2 (Nat.card G) := Nat.coprime_two_left.mpr hodd
      exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes hcop hdvd2 hdvdG)
    rw [Nat.card_eq_one_iff_unique]
    exact ⟨⟨fun ⟨a, ha⟩ ⟨b, hb⟩ => Subtype.ext ((heq_one a ha).trans (heq_one b hb).symm)⟩,
      ⟨⟨1, one_pow 2⟩⟩⟩
  · intro h1
    by_contra hnot_odd
    rw [Nat.not_odd_iff_even] at hnot_odd
    have hdvd : 2 ∣ Fintype.card G := by
      rw [← Nat.card_eq_fintype_card]
      exact Even.two_dvd hnot_odd
    obtain ⟨g, hord⟩ := exists_prime_orderOf_dvd_card (G := G) 2 hdvd
    have hg_ne : g ≠ 1 := by
      intro hg1
      rw [hg1, orderOf_one] at hord
      omega
    have hg2 : g ^ 2 = 1 := by
      rw [← hord, pow_orderOf_eq_one]
    have hcard_ge2 : 2 ≤ Nat.card {x : G // x ^ 2 = 1} := by
      let u1 : {x : G // x ^ 2 = 1} := ⟨1, one_pow 2⟩
      let ug : {x : G // x ^ 2 = 1} := ⟨g, hg2⟩
      have hne : u1 ≠ ug := fun h => hg_ne (congrArg Subtype.val h).symm
      have : Fintype {x : G // x ^ 2 = 1} := Fintype.ofFinite _
      rw [Nat.card_eq_fintype_card]
      calc 2 = ({u1, ug} : Finset {x : G // x ^ 2 = 1}).card := (Finset.card_pair hne).symm
        _ ≤ (Finset.univ : Finset {x : G // x ^ 2 = 1}).card := Finset.card_le_univ _
    omega

/-- **Gauss–Legendre Odd Class Number Theorem for Quadratic Number Fields**:
a quadratic number field `K` (`finrank ℚ K = 2`) has odd class number `Odd (NumberField.classNumber K)`
if and only if either:
- `(discr K < 0 ∨ ∃ α : K, Algebra.norm ℚ α = -1)` and `ω(|discr K|) = 1` (prime-power discriminant), or
- `0 < discr K`, `∀ α : K, Algebra.norm ℚ α ≠ -1`, and `ω(|discr K|) = 2`. -/
theorem quadratic_odd_classNumber_iff (K : Type*) [Field K] [NumberField K]
    (hdeg : finrank ℚ K = 2) :
    Odd (NumberField.classNumber K) ↔
      ((discr K < 0 ∨ ∃ α : K, Algebra.norm ℚ α = -1) ∧
        (discr K).natAbs.primeFactors.card = 1) ∨
      (0 < discr K ∧ (∀ α : K, Algebra.norm ℚ α ≠ -1) ∧
        (discr K).natAbs.primeFactors.card = 2) := by
  have hcn : NumberField.classNumber K = Nat.card (ClassGroup (𝓞 K)) := by
    rw [NumberField.classNumber, Nat.card_eq_fintype_card]
  rw [hcn, odd_natCard_iff_two_torsion_eq_one, quadratic_classGroup_two_torsion_exact K hdeg]
  have homega1 := one_le_quadratic_discr_omega K hdeg
  by_cases hcond : discr K < 0 ∨ ∃ α : K, Algebra.norm ℚ α = -1
  · rw [ite_eq_left hcond]
    constructor
    · intro hpow1
      have hsub0 : (discr K).natAbs.primeFactors.card - 1 = 0 := by
        by_contra hne0
        have hge2 : 2 ≤ 2 ^ ((discr K).natAbs.primeFactors.card - 1) :=
          Nat.le_self_pow hne0 2
        omega
      exact Or.inl ⟨hcond, by omega⟩
    · rintro (⟨_, h1⟩ | ⟨hpos, hno, _⟩)
      · rw [h1]; rfl
      · exfalso
        rcases hcond with hneg | ⟨α, hα⟩
        · omega
        · exact hno α hα
  · rw [ite_eq_right hcond]
    have hcond' := hcond
    push Not at hcond'
    obtain ⟨hnonneg, hno_field⟩ := hcond'
    have hpos : 0 < discr K :=
      lt_of_le_of_ne hnonneg (Ne.symm (NumberField.discr_ne_zero K))
    have hno_unit : ¬ ∃ u : (𝓞 K)ˣ, Algebra.norm ℚ (algebraMap (𝓞 K) K (u : 𝓞 K)) = -1 := by
      rintro ⟨u, hu⟩
      exact hno_field (algebraMap (𝓞 K) K (u : 𝓞 K)) hu
    have homega2 : 2 ≤ (discr K).natAbs.primeFactors.card :=
      ((card_ambiguousClasses_exact K hdeg).2 ⟨hpos, hno_unit⟩).1
    constructor
    · intro hpow1
      have hsub0 : (discr K).natAbs.primeFactors.card - 2 = 0 := by
        by_contra hne0
        have hge2 : 2 ≤ 2 ^ ((discr K).natAbs.primeFactors.card - 2) :=
          Nat.le_self_pow hne0 2
        omega
      exact Or.inr ⟨hpos, hno_field, by omega⟩
    · rintro (⟨hc, _⟩ | ⟨_, _, h2⟩)
      · exact (hcond hc).elim
      · rw [h2]; rfl

end GaussExactTwoTorsionAndOddClassNumber

section AlpogeTwoPowerTorsionAndOddPrimeReduction

/-- Iterated base-2 exponential tower `tower h x = exp₂^(h)(x)` from Alpöge's
`ClassGroupsAndFields.lean`. -/
def tower : ℕ → ℕ → ℕ
  | 0, x => x
  | h + 1, x => 2 ^ tower h x

/-- Five-exponential constant `C₅(d, g) = exp₂^(5)(2^(7(d+4)^4) (g+1)^6)` from Alpöge's
`ClassGroupsAndFields.lean`. -/
def fiveExponentialsConstant (d g : ℕ) : ℕ :=
  tower 5 (2 ^ (7 * (d + 4) ^ 4) * (g + 1) ^ 6)

private lemma tower_zero (x : ℕ) : tower 0 x = x := rfl

private lemma tower_succ (h x : ℕ) : tower (h + 1) x = 2 ^ tower h x := rfl

private lemma self_le_tower : ∀ h x : ℕ, x ≤ tower h x
  | 0, _ => le_refl _
  | h + 1, x => le_trans (self_le_tower h x) (Nat.le_of_lt (Nat.lt_two_pow_self))

private lemma tower_mono_right {x y : ℕ} (hxy : x ≤ y) : ∀ h : ℕ, tower h x ≤ tower h y
  | 0 => hxy
  | h + 1 => Nat.pow_le_pow_right (by decide) (tower_mono_right hxy h)

private lemma tower_mono_left {h₁ h₂ : ℕ} (hh : h₁ ≤ h₂) (x : ℕ) :
    tower h₁ x ≤ tower h₂ x := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hh
  rw [hd]
  clear hh hd
  induction d with
  | zero => exact le_refl _
  | succ d ih =>
    rw [Nat.add_succ, tower_succ]
    exact le_trans ih (Nat.le_of_lt (Nat.lt_two_pow_self))

/-- Chinese Remainder multiplicativity of finite abelian torsion cardinalities:
if `Nat.Coprime l₁ l₂`, then `#G[l₁ * l₂] = #G[l₁] * #G[l₂]`. -/
theorem card_torsion_mul_of_coprime {G : Type*} [CommGroup G] [Finite G]
    {l₁ l₂ : ℕ} (hcop : Nat.Coprime l₁ l₂) :
    Nat.card {g : G // g ^ (l₁ * l₂) = 1} =
      Nat.card {g : G // g ^ l₁ = 1} * Nat.card {g : G // g ^ l₂ = 1} := by
  let u : ℤ := Nat.gcdA l₁ l₂
  let v : ℤ := Nat.gcdB l₁ l₂
  have hbez : (l₁ : ℤ) * u + (l₂ : ℤ) * v = 1 := by
    have h := Nat.gcd_eq_gcd_ab l₁ l₂
    rw [hcop.gcd_eq_one] at h
    simpa [u, v] using h.symm
  let toPair : {g : G // g ^ (l₁ * l₂) = 1} →
      {g : G // g ^ l₁ = 1} × {g : G // g ^ l₂ = 1} := fun ⟨g, hg⟩ =>
    (⟨g ^ ((l₂ : ℤ) * v), by
        rw [← zpow_natCast, ← zpow_mul,
          show (l₂ : ℤ) * v * (l₁ : ℤ) = ((l₁ * l₂ : ℕ) : ℤ) * v by push_cast; ring,
          zpow_mul, zpow_natCast, hg, one_zpow]⟩,
     ⟨g ^ ((l₁ : ℤ) * u), by
        rw [← zpow_natCast, ← zpow_mul,
          show (l₁ : ℤ) * u * (l₂ : ℤ) = ((l₁ * l₂ : ℕ) : ℤ) * u by push_cast; ring,
          zpow_mul, zpow_natCast, hg, one_zpow]⟩)
  let fromPair : {g : G // g ^ l₁ = 1} × {g : G // g ^ l₂ = 1} →
      {g : G // g ^ (l₁ * l₂) = 1} := fun ⟨⟨g₁, h₁⟩, ⟨g₂, h₂⟩⟩ =>
    ⟨g₁ * g₂, by
      rw [mul_pow, pow_mul, h₁, one_pow, one_mul, mul_comm l₁ l₂, pow_mul, h₂, one_pow]⟩
  have hleft : Function.LeftInverse fromPair toPair := by
    rintro ⟨g, hg⟩
    apply Subtype.ext
    dsimp [fromPair, toPair]
    rw [← zpow_add, add_comm, hbez, zpow_one]
  have hright : Function.RightInverse fromPair toPair := by
    rintro ⟨⟨g₁, h₁⟩, ⟨g₂, h₂⟩⟩
    have hg₁_l₁ : g₁ ^ (l₁ : ℤ) = 1 := by rwa [zpow_natCast]
    have hg₂_l₂ : g₂ ^ (l₂ : ℤ) = 1 := by rwa [zpow_natCast]
    apply Prod.ext <;> apply Subtype.ext <;> dsimp [fromPair, toPair]
    · rw [mul_zpow]
      have h1 : g₁ ^ ((l₂ : ℤ) * v) = g₁ := by
        have hv : (l₂ : ℤ) * v = 1 - (l₁ : ℤ) * u := by linear_combination hbez
        rw [hv, zpow_sub, zpow_one, zpow_mul, hg₁_l₁, one_zpow, inv_one, mul_one]
      have h2 : g₂ ^ ((l₂ : ℤ) * v) = 1 := by
        rw [zpow_mul, hg₂_l₂, one_zpow]
      rw [h1, h2, mul_one]
    · rw [mul_zpow]
      have h1 : g₁ ^ ((l₁ : ℤ) * u) = 1 := by
        rw [zpow_mul, hg₁_l₁, one_zpow]
      have h2 : g₂ ^ ((l₁ : ℤ) * u) = g₂ := by
        have hu : (l₁ : ℤ) * u = 1 - (l₂ : ℤ) * v := by linear_combination hbez
        rw [hu, zpow_sub, zpow_one, zpow_mul, hg₂_l₂, one_zpow, inv_one, mul_one]
      rw [h1, h2, one_mul]
  rw [Nat.card_congr ⟨toPair, fromPair, hleft, hright⟩, Nat.card_prod]

private lemma card_torsion_mul_le {G : Type*} [CommGroup G] [Finite G] (m n : ℕ) :
    Nat.card {g : G // g ^ (m * n) = 1} ≤
      Nat.card {g : G // g ^ m = 1} * Nat.card {g : G // g ^ n = 1} := by
  let H_mn : Subgroup G :=
    { carrier := {g | g ^ (m * n) = 1}
      one_mem' := one_pow _
      mul_mem' := fun {a b} ha hb => by change (a * b) ^ _ = 1; rw [mul_pow, ha, hb, mul_one]
      inv_mem' := fun {a} ha => by change a⁻¹ ^ _ = 1; rw [inv_pow, ha, inv_one] }
  let H_n : Subgroup G :=
    { carrier := {g | g ^ n = 1}
      one_mem' := one_pow _
      mul_mem' := fun {a b} ha hb => by change (a * b) ^ _ = 1; rw [mul_pow, ha, hb, mul_one]
      inv_mem' := fun {a} ha => by change a⁻¹ ^ _ = 1; rw [inv_pow, ha, inv_one] }
  let φ : H_mn →* H_n :=
    { toFun := fun ⟨g, hg⟩ => ⟨g ^ m, by change (g ^ m) ^ n = 1; rwa [← pow_mul]⟩
      map_one' := by apply Subtype.ext; exact one_pow m
      map_mul' := fun ⟨a, _⟩ ⟨b, _⟩ => by apply Subtype.ext; exact mul_pow a b m }
  have hlagrange := Subgroup.card_mul_index φ.ker
  have hidx_le : φ.ker.index ≤ Nat.card H_n := by
    rw [Subgroup.index_eq_card]
    let eRange := QuotientGroup.quotientKerEquivRange φ
    rw [Nat.card_congr eRange.toEquiv]
    exact Subgroup.card_le_card_group φ.range
  have hker_le : Nat.card φ.ker ≤ Nat.card {g : G // g ^ m = 1} := by
    let ι : φ.ker → {g : G // g ^ m = 1} := fun ⟨⟨g, _⟩, hker⟩ =>
      ⟨g, congrArg Subtype.val hker⟩
    have hι_inj : Function.Injective ι := by
      rintro ⟨⟨g₁, _⟩, _⟩ ⟨⟨g₂, _⟩, _⟩ h
      apply Subtype.ext; apply Subtype.ext
      exact congrArg (Subtype.val : {g : G // g ^ m = 1} → G) h
    exact Nat.card_le_card_of_injective ι hι_inj
  change Nat.card H_mn ≤ Nat.card {g : G // g ^ m = 1} * Nat.card H_n
  rw [← hlagrange]
  exact Nat.mul_le_mul hker_le hidx_le

/-- Prime-power torsion submultiplicativity: `#G[p ^ k] ≤ (#G[p]) ^ k`. -/
theorem card_torsion_pow_le {G : Type*} [CommGroup G] [Finite G] (p : ℕ) :
    ∀ k : ℕ, Nat.card {g : G // g ^ (p ^ k) = 1} ≤ (Nat.card {g : G // g ^ p = 1}) ^ k
  | 0 => by
    have h1 : Nat.card {g : G // g ^ 1 = 1} = 1 := by
      rw [Nat.card_eq_one_iff_unique]
      exact ⟨⟨fun ⟨a, ha⟩ ⟨b, hb⟩ => Subtype.ext ((pow_one a ▸ ha).trans (pow_one b ▸ hb).symm)⟩,
        ⟨⟨1, pow_one 1⟩⟩⟩
    rw [pow_zero, pow_zero]
    exact h1.le
  | k + 1 => by
    rw [pow_succ', pow_succ']
    exact le_trans (card_torsion_mul_le p (p ^ k))
      (Nat.mul_le_mul_left _ (card_torsion_pow_le p k))

/-- **Sharp Quadratic `2^k`-Torsion Upper Bound**:
for every `k : ℕ` and every quadratic number field `K` (`finrank ℚ K = 2`),
`Nat.card {c : ClassGroup (𝓞 K) // c ^ (2 ^ k) = 1} ≤ 2 ^ (k * (ω(|discr K|) - 1))`. -/
theorem quadratic_classGroup_two_pow_torsion_le (k : ℕ) (K : Type*) [Field K] [NumberField K]
    (hdeg : finrank ℚ K = 2) :
    Nat.card {c : ClassGroup (𝓞 K) // c ^ (2 ^ k) = 1} ≤
      2 ^ (k * ((discr K).natAbs.primeFactors.card - 1)) := by
  calc Nat.card {c : ClassGroup (𝓞 K) // c ^ (2 ^ k) = 1}
      ≤ (Nat.card {c : ClassGroup (𝓞 K) // c ^ 2 = 1}) ^ k := card_torsion_pow_le 2 k
    _ ≤ (2 ^ ((discr K).natAbs.primeFactors.card - 1)) ^ k :=
        Nat.pow_le_pow_left (quadratic_classGroup_two_torsion_le_two_pow_sub_one K hdeg) k
    _ = 2 ^ (k * ((discr K).natAbs.primeFactors.card - 1)) := by
        rw [← pow_mul, mul_comm]

/-- Exponential-vs-power bound on `2 ^ (k * ω(n))`:
for all `k g n : ℕ` with `0 < n`,
`2 ^ (k * ω(n)) ≤ 2 ^ (k * 2 ^ (k * (g + 1))) * n ^ (1 / (g + 1))`. -/
theorem two_pow_mul_omega_le_rpow (k g : ℕ) {n : ℕ} (hn : 0 < n) :
    ((2 ^ (k * n.primeFactors.card) : ℕ) : ℝ) ≤
      ((2 ^ (k * 2 ^ (k * (g + 1))) : ℕ) : ℝ) * (n : ℝ) ^ (1 / (g + 1 : ℝ)) := by
  by_cases hk0 : k = 0
  · subst hk0
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hrpow1 : (1 : ℝ) ≤ (n : ℝ) ^ (1 / (g + 1 : ℝ)) :=
      Real.one_le_rpow hn1 (by positivity)
    simpa using hrpow1
  · let B : ℕ := 2 ^ (k * (g + 1))
    let S_small : Finset ℕ := n.primeFactors.filter (· < B)
    let S_big : Finset ℕ := n.primeFactors.filter (B ≤ ·)
    have hcard_split : n.primeFactors.card = S_small.card + S_big.card := by
      have hdisj : Disjoint S_small S_big := by
        rw [Finset.disjoint_filter]
        intro p _ hlt hge; omega
      have hunion : S_small ∪ S_big = n.primeFactors := by
        ext p
        simp only [S_small, S_big, Finset.mem_union, Finset.mem_filter]
        exact ⟨fun h => h.elim And.left And.left,
               fun hp => (lt_or_ge p B).imp (fun h => ⟨hp, h⟩) (fun h => ⟨hp, h⟩)⟩
      rw [← hunion, Finset.card_union_of_disjoint hdisj]
    have hsmall_le : S_small.card ≤ B := by
      have hsub : S_small ⊆ Finset.range B := by
        intro p hp
        exact Finset.mem_range.mpr (Finset.mem_filter.mp hp).2
      exact le_trans (Finset.card_le_card hsub) (by simp)
    have hsmall_pow : 2 ^ (k * S_small.card) ≤ 2 ^ (k * B) :=
      Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left k hsmall_le)
    -- Bound 2^(k * S_big.card) ≤ (∏ p ∈ S_big, p) ^ (1 / (g + 1))
    have hbig_term : ∀ p ∈ S_big,
        ((2 ^ k : ℕ) : ℝ) ≤ (p : ℝ) ^ (1 / (g + 1 : ℝ)) := by
      intro p hp
      have hpB : B ≤ p := (Finset.mem_filter.mp hp).2
      have hpB_real : ((2 : ℝ) ^ k) ^ (g + 1) ≤ (p : ℝ) := by
        have hpow_eq : ((2 : ℝ) ^ k) ^ (g + 1) = ((B : ℕ) : ℝ) := by
          dsimp [B]
          push_cast
          rw [← pow_mul]
        rw [hpow_eq]
        exact_mod_cast hpB
      have hg_pos : (0 : ℝ) < (g + 1 : ℝ) := by positivity
      calc ((2 ^ k : ℕ) : ℝ)
          = (((2 : ℝ) ^ k) ^ (g + 1)) ^ (1 / (g + 1 : ℝ)) := by
            push_cast
            rw [← Real.rpow_natCast ((2 : ℝ) ^ k) (g + 1),
              ← Real.rpow_mul (by positivity)]
            push_cast
            rw [mul_one_div_cancel (ne_of_gt hg_pos), Real.rpow_one]
        _ ≤ (p : ℝ) ^ (1 / (g + 1 : ℝ)) :=
            Real.rpow_le_rpow (by positivity) hpB_real (by positivity)
    have hbig_prod :
        ((2 ^ (k * S_big.card) : ℕ) : ℝ) ≤
          (∏ p ∈ S_big, (p : ℝ)) ^ (1 / (g + 1 : ℝ)) := by
      have hlhs : ((2 ^ (k * S_big.card) : ℕ) : ℝ) =
          ∏ _p ∈ S_big, ((2 ^ k : ℕ) : ℝ) := by
        rw [Finset.prod_const]
        push_cast
        rw [← pow_mul, mul_comm]
      rw [hlhs, ← Real.finsetProd_rpow S_big (fun p : ℕ => (p : ℝ))
        (fun p _ => Nat.cast_nonneg p) (1 / (g + 1 : ℝ))]
      have hprod_ineq : ∀ T : Finset ℕ,
          (∀ p ∈ T, ((2 ^ k : ℕ) : ℝ) ≤ (p : ℝ) ^ (1 / (g + 1 : ℝ))) →
          ∏ _p ∈ T, ((2 ^ k : ℕ) : ℝ) ≤ ∏ p ∈ T, (p : ℝ) ^ (1 / (g + 1 : ℝ)) := by
        intro T
        refine Finset.induction_on T (by simp) ?_
        intro a s ha ih hT
        rw [Finset.prod_insert ha, Finset.prod_insert ha]
        have hpos_s : 0 ≤ ∏ p ∈ s, (p : ℝ) ^ (1 / (g + 1 : ℝ)) :=
          Finset.prod_nonneg fun _ _ => by positivity
        exact mul_le_mul (hT a (Finset.mem_insert_self a s))
          (ih fun p hp => hT p (Finset.mem_insert_of_mem hp))
          (by positivity) (by positivity)
      exact hprod_ineq S_big hbig_term
    have hprod_le_n : (∏ p ∈ S_big, (p : ℝ)) ≤ (n : ℝ) := by
      have hdvd_pf : (∏ p ∈ S_big, p) ∣ (∏ p ∈ n.primeFactors, p) :=
        Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)
      have hdvd_n : (∏ p ∈ S_big, p) ∣ n :=
        dvd_trans hdvd_pf (Nat.prod_primeFactors_dvd n)
      have hle_nat : (∏ p ∈ S_big, p) ≤ n := Nat.le_of_dvd hn hdvd_n
      calc (∏ p ∈ S_big, (p : ℝ))
          = ((∏ p ∈ S_big, p : ℕ) : ℝ) := (Nat.cast_prod _ _).symm
        _ ≤ (n : ℝ) := Nat.cast_le.mpr hle_nat
    have hbig_le_n :
        ((2 ^ (k * S_big.card) : ℕ) : ℝ) ≤ (n : ℝ) ^ (1 / (g + 1 : ℝ)) :=
      le_trans hbig_prod
        (Real.rpow_le_rpow (Finset.prod_nonneg fun _ _ => by positivity) hprod_le_n (by positivity))
    have hsplit_pow :
        ((2 ^ (k * n.primeFactors.card) : ℕ) : ℝ) =
          ((2 ^ (k * S_small.card) : ℕ) : ℝ) * ((2 ^ (k * S_big.card) : ℕ) : ℝ) := by
      rw [hcard_split, mul_add, pow_add]
      push_cast
      rfl
    rw [hsplit_pow]
    exact mul_le_mul (by exact_mod_cast hsmall_pow) hbig_le_n
      (by positivity) (by positivity)

/-- Symbolic tower dominance `2 ^ (k * 2 ^ (k * (g + 1))) ≤ fiveExponentialsConstant (3 * 2 ^ k) g`. -/
theorem two_pow_mul_two_pow_le_fiveExponentials (k g : ℕ) :
    2 ^ (k * 2 ^ (k * (g + 1))) ≤ fiveExponentialsConstant (3 * 2 ^ k) g := by
  have hk_pow : k * 2 ^ (k * (g + 1)) ≤ tower 1 (k * (g + 2)) := by
    rw [tower_succ, tower_zero]
    have hk_le : k ≤ 2 ^ k := Nat.le_of_lt Nat.lt_two_pow_self
    calc k * 2 ^ (k * (g + 1))
        ≤ 2 ^ k * 2 ^ (k * (g + 1)) := Nat.mul_le_mul_right _ hk_le
      _ = 2 ^ (k * (g + 2)) := by
          rw [← pow_add]
          congr 1
          ring
  have h1 : 2 ^ (k * 2 ^ (k * (g + 1))) ≤ tower 2 (k * (g + 2)) := by
    rw [tower_succ]
    exact Nat.pow_le_pow_right (by decide) hk_pow
  have harg_le :
      k * (g + 2) ≤ 2 ^ (7 * (3 * 2 ^ k + 4) ^ 4) * (g + 1) ^ 6 := by
    have hk2 : 2 * k ≤ 2 ^ (7 * (3 * 2 ^ k + 4) ^ 4) := by
      have hk_exp : k + 1 ≤ 7 * (3 * 2 ^ k + 4) ^ 4 := by
        have hk_le : k ≤ 2 ^ k := Nat.le_of_lt Nat.lt_two_pow_self
        have hpos : 1 ≤ (3 * 2 ^ k + 4) ^ 3 := Nat.one_le_pow 3 _ (by omega)
        nlinarith
      calc 2 * k ≤ 2 * 2 ^ k := Nat.mul_le_mul_left 2 (Nat.le_of_lt Nat.lt_two_pow_self)
        _ = 2 ^ (k + 1) := by rw [pow_succ']
        _ ≤ 2 ^ (7 * (3 * 2 ^ k + 4) ^ 4) := Nat.pow_le_pow_right (by decide) hk_exp
    have hg2 : g + 2 ≤ 2 * (g + 1) ^ 6 := by
      have hg_pow : g + 1 ≤ (g + 1) ^ 6 := Nat.le_self_pow (by decide) (g + 1)
      omega
    calc k * (g + 2)
        ≤ k * (2 * (g + 1) ^ 6) := Nat.mul_le_mul_left k hg2
      _ = (2 * k) * (g + 1) ^ 6 := by ring
      _ ≤ 2 ^ (7 * (3 * 2 ^ k + 4) ^ 4) * (g + 1) ^ 6 := Nat.mul_le_mul_right _ hk2
  calc 2 ^ (k * 2 ^ (k * (g + 1)))
      ≤ tower 2 (k * (g + 2)) := h1
    _ ≤ tower 2 (2 ^ (7 * (3 * 2 ^ k + 4) ^ 4) * (g + 1) ^ 6) := tower_mono_right harg_le 2
    _ ≤ tower 5 (2 ^ (7 * (3 * 2 ^ k + 4) ^ 4) * (g + 1) ^ 6) := tower_mono_left (by decide) _

/-- **Unconditional Resolution of All `2`-Power Exponents `l = 2 ^ k` of
`ClassGroupsAndFields.lean` (`Torsion2Param.ClassGroupTorsionWith`) for Quadratic Fields (`d = 2`)**:
for every `k, g : ℕ` and every quadratic number field `K` (`finrank ℚ K = 2`),
`#Cl(𝓞_K)[2 ^ k] ≤ fiveExponentialsConstant (3 * 2 ^ k) g * |discr K| ^ (1 / (g + 1))`. -/
theorem quadratic_two_power_torsion_fiveExponentials (k g : ℕ)
    (K : Type*) [Field K] [NumberField K] (hdeg : finrank ℚ K = 2) :
    (Nat.card {c : ClassGroup (𝓞 K) // c ^ (2 ^ k) = 1} : ℝ) ≤
      fiveExponentialsConstant (3 * 2 ^ k) g * |(discr K : ℝ)| ^ (1 / (g + 1 : ℝ)) := by
  have hd_pos : 0 < (discr K).natAbs :=
    Int.natAbs_pos.mpr (NumberField.discr_ne_zero K)
  have habs_eq : (((discr K).natAbs : ℕ) : ℝ) = |(discr K : ℝ)| := by
    rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
  have h1 :
      Nat.card {c : ClassGroup (𝓞 K) // c ^ (2 ^ k) = 1} ≤
        2 ^ (k * (discr K).natAbs.primeFactors.card) :=
    le_trans (quadratic_classGroup_two_pow_torsion_le k K hdeg)
      (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left k (Nat.sub_le _ 1)))
  have h2 := two_pow_mul_omega_le_rpow k g hd_pos
  have h3 := two_pow_mul_two_pow_le_fiveExponentials k g
  calc (Nat.card {c : ClassGroup (𝓞 K) // c ^ (2 ^ k) = 1} : ℝ)
      ≤ ((2 ^ (k * (discr K).natAbs.primeFactors.card) : ℕ) : ℝ) := by exact_mod_cast h1
    _ ≤ ((2 ^ (k * 2 ^ (k * (g + 1))) : ℕ) : ℝ) *
          (((discr K).natAbs : ℕ) : ℝ) ^ (1 / (g + 1 : ℝ)) := h2
    _ ≤ (fiveExponentialsConstant (3 * 2 ^ k) g : ℝ) *
          |(discr K : ℝ)| ^ (1 / (g + 1 : ℝ)) := by
        rw [habs_eq]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast h3) (by positivity)

/-- Special case `k = 1` (`l = 2`): unconditional `2`-torsion bound
`#Cl(𝓞_K)[2] ≤ fiveExponentialsConstant 6 g * |discr K| ^ (1 / (g + 1))`. -/
theorem quadratic_two_torsion_fiveExponentials (g : ℕ)
    (K : Type*) [Field K] [NumberField K] (hdeg : finrank ℚ K = 2) :
    (Nat.card {c : ClassGroup (𝓞 K) // c ^ 2 = 1} : ℝ) ≤
      fiveExponentialsConstant 6 g * |(discr K : ℝ)| ^ (1 / (g + 1 : ℝ)) := by
  have h6 : 3 * 2 ^ 1 = 6 := rfl
  have h2 : (2 ^ 1 : ℕ) = 2 := rfl
  exact h6 ▸ h2 ▸ quadratic_two_power_torsion_fiveExponentials 1 g K hdeg

/-- **Exact Reduction of Quadratic Brumer–Silverman Torsion Bounds to Odd Primes `p ≥ 3`**:
existence of degree-`2` `l`-torsion bounds `#Cl(𝓞_K)[l] ≤ C(l, g) * |discr K| ^ (1 / (g + 1))`
for all `l ≥ 1` and `g ∈ ℕ` is logically equivalent (`↔`) to existence of such bounds for odd prime
exponents `p ≥ 3` (`p.Prime ∧ p ≠ 2`). -/
theorem quadratic_brumer_silverman_iff_odd_primes :
    (∀ l g : ℕ, 0 < l → ∃ C : ℝ, ∀ (K : Type) [Field K] [NumberField K], finrank ℚ K = 2 →
      (Nat.card {c : ClassGroup (𝓞 K) // c ^ l = 1} : ℝ) ≤
        C * |(discr K : ℝ)| ^ (1 / (g + 1 : ℝ))) ↔
    (∀ p g : ℕ, p.Prime → p ≠ 2 → ∃ C : ℝ, ∀ (K : Type) [Field K] [NumberField K],
      finrank ℚ K = 2 →
      (Nat.card {c : ClassGroup (𝓞 K) // c ^ p = 1} : ℝ) ≤
        C * |(discr K : ℝ)| ^ (1 / (g + 1 : ℝ))) := by
  constructor
  · intro hall p g hp _
    exact hall p g hp.pos
  · intro hodd l
    induction l using Nat.strong_induction_on with
    | h l ih =>
      intro g hl_pos
      by_cases hl1 : l = 1
      · subst hl1
        refine ⟨1, fun K _ _ _ => ?_⟩
        have h1 : Nat.card {c : ClassGroup (𝓞 K) // c ^ 1 = 1} = 1 := by
          rw [Nat.card_eq_one_iff_unique]
          exact ⟨⟨fun ⟨a, ha⟩ ⟨b, hb⟩ => Subtype.ext ((pow_one a ▸ ha).trans (pow_one b ▸ hb).symm)⟩,
            ⟨⟨1, pow_one 1⟩⟩⟩
        have hd1 : (1 : ℝ) ≤ |(discr K : ℝ)| := by
          have hnz := NumberField.discr_ne_zero K
          have : (1 : ℤ) ≤ |discr K| := Int.one_le_abs hnz
          exact_mod_cast this
        rw [h1, Nat.cast_one, one_mul]
        exact Real.one_le_rpow hd1 (by positivity)
      · obtain ⟨p, hp_prime, hp_dvd⟩ := Nat.exists_prime_and_dvd hl1
        let e : ℕ := l.factorization p
        have he_pos : 0 < e :=
          Nat.Prime.factorization_pos_of_dvd hp_prime (Nat.ne_of_gt hl_pos) hp_dvd
        let m : ℕ := l / p ^ e
        have hpe_dvd : p ^ e ∣ l := Nat.ordProj_dvd l p
        have hl_eq : p ^ e * m = l := Nat.mul_div_cancel' hpe_dvd
        have hcop : Nat.Coprime (p ^ e) m :=
          (Nat.coprime_ordCompl hp_prime (Nat.ne_of_gt hl_pos)).pow_left e
        have hm_pos : 0 < m := by
          refine Nat.pos_of_ne_zero fun hm0 => ?_
          rw [hm0, mul_zero] at hl_eq
          omega
        have hm_lt : m < l := by
          have hpe_gt1 : 1 < p ^ e := one_lt_pow₀ hp_prime.one_lt (Nat.ne_of_gt he_pos)
          rw [← hl_eq]
          nlinarith
        -- Obtain bound for m at exponent 2 * g + 1 (so 1 / ((2*g+1)+1) = 1 / (2*(g+1)))
        obtain ⟨Cm, hCm⟩ := ih m hm_lt (2 * g + 1) hm_pos
        -- Obtain bound for p^e at exponent 2 * g + 1
        have hpe_bound :
            ∃ Cp : ℝ, 0 ≤ Cp ∧ ∀ (K : Type) [Field K] [NumberField K], finrank ℚ K = 2 →
              (Nat.card {c : ClassGroup (𝓞 K) // c ^ (p ^ e) = 1} : ℝ) ≤
                Cp * |(discr K : ℝ)| ^ (1 / ((2 * g + 1 : ℕ) + 1 : ℝ)) := by
          by_cases hp2 : p = 2
          · subst hp2
            refine ⟨(fiveExponentialsConstant (3 * 2 ^ e) (2 * g + 1) : ℝ), by positivity,
              fun K _ _ hdeg => ?_⟩
            exact quadratic_two_power_torsion_fiveExponentials e (2 * g + 1) K hdeg
          · -- For odd prime p, apply hodd at exponent e * (2 * g + 2) - 1
            let g_p : ℕ := e * (2 * g + 2) - 1
            have hgp_eq : (g_p : ℝ) + 1 = (e : ℝ) * ((2 * g + 1 : ℕ) + 1 : ℝ) := by
              have hge1 : 1 ≤ e * (2 * g + 2) := Nat.one_le_iff_ne_zero.mpr (by positivity)
              dsimp [g_p]
              rw [Nat.cast_sub hge1]
              push_cast
              ring
            obtain ⟨C₀, hC₀⟩ := hodd p g_p hp_prime hp2
            refine ⟨(max C₀ 0) ^ e, by positivity, fun K _ _ hdeg => ?_⟩
            have hpow_le :
                (Nat.card {c : ClassGroup (𝓞 K) // c ^ (p ^ e) = 1} : ℝ) ≤
                  (Nat.card {c : ClassGroup (𝓞 K) // c ^ p = 1} : ℝ) ^ e := by
              exact_mod_cast card_torsion_pow_le (G := ClassGroup (𝓞 K)) p e
            have hbase := hC₀ K hdeg
            have hbase_max :
                (Nat.card {c : ClassGroup (𝓞 K) // c ^ p = 1} : ℝ) ≤
                  (max C₀ 0) * |(discr K : ℝ)| ^ (1 / (g_p + 1 : ℝ)) :=
              le_trans hbase (mul_le_mul_of_nonneg_right (le_max_left C₀ 0) (by positivity))
            calc (Nat.card {c : ClassGroup (𝓞 K) // c ^ (p ^ e) = 1} : ℝ)
                ≤ ((max C₀ 0) * |(discr K : ℝ)| ^ (1 / (g_p + 1 : ℝ))) ^ e :=
                    le_trans hpow_le (pow_le_pow_left₀ (by positivity) hbase_max e)
              _ = (max C₀ 0) ^ e * (|(discr K : ℝ)| ^ (1 / (g_p + 1 : ℝ))) ^ e :=
                    mul_pow _ _ e
              _ = (max C₀ 0) ^ e * |(discr K : ℝ)| ^ (1 / ((2 * g + 1 : ℕ) + 1 : ℝ)) := by
                    congr 1
                    rw [← Real.rpow_natCast (|(discr K : ℝ)| ^ _),
                      ← Real.rpow_mul (abs_nonneg _), hgp_eq]
                    congr 1
                    have he_ne : (e : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt he_pos)
                    have hg_ne : ((2 * g + 1 : ℕ) + 1 : ℝ) ≠ 0 := by positivity
                    field_simp [he_ne, hg_ne]
        obtain ⟨Cp, hCp_nn, hCp⟩ := hpe_bound
        refine ⟨Cp * max Cm 0, fun K _ _ hdeg => ?_⟩
        have hcrt := card_torsion_mul_of_coprime (G := ClassGroup (𝓞 K)) hcop
        rw [hl_eq] at hcrt
        have hCm_max :
            (Nat.card {c : ClassGroup (𝓞 K) // c ^ m = 1} : ℝ) ≤
              max Cm 0 * |(discr K : ℝ)| ^ (1 / ((2 * g + 1 : ℕ) + 1 : ℝ)) :=
          le_trans (hCm K hdeg) (mul_le_mul_of_nonneg_right (le_max_left Cm 0) (by positivity))
        have hrpow_half :
            |(discr K : ℝ)| ^ (1 / ((2 * g + 1 : ℕ) + 1 : ℝ)) *
              |(discr K : ℝ)| ^ (1 / ((2 * g + 1 : ℕ) + 1 : ℝ)) =
              |(discr K : ℝ)| ^ (1 / (g + 1 : ℝ)) := by
          have hd_pos : (0 : ℝ) < |(discr K : ℝ)| :=
            abs_pos.mpr (Int.cast_ne_zero.mpr (NumberField.discr_ne_zero K))
          rw [← Real.rpow_add hd_pos]
          congr 1
          push_cast
          have hg_ne : (g : ℝ) + 1 ≠ 0 := by positivity
          field_simp [hg_ne]
          ring
        rw [hcrt, Nat.cast_mul]
        calc (Nat.card {c : ClassGroup (𝓞 K) // c ^ (p ^ e) = 1} : ℝ) *
               (Nat.card {c : ClassGroup (𝓞 K) // c ^ m = 1} : ℝ)
            ≤ (Cp * |(discr K : ℝ)| ^ (1 / ((2 * g + 1 : ℕ) + 1 : ℝ))) *
                (max Cm 0 * |(discr K : ℝ)| ^ (1 / ((2 * g + 1 : ℕ) + 1 : ℝ))) :=
              mul_le_mul (hCp K hdeg) hCm_max (by positivity) (by positivity)
          _ = (Cp * max Cm 0) *
                (|(discr K : ℝ)| ^ (1 / ((2 * g + 1 : ℕ) + 1 : ℝ)) *
                  |(discr K : ℝ)| ^ (1 / ((2 * g + 1 : ℕ) + 1 : ℝ))) := by ring
          _ = (Cp * max Cm 0) * |(discr K : ℝ)| ^ (1 / (g + 1 : ℝ)) := by rw [hrpow_half]

end AlpogeTwoPowerTorsionAndOddPrimeReduction

end

end TruthMines.QuadraticClassGroupGenusTorsion
