import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem
import TruthMines.QuadraticClassGroupGenusTorsion.QuadraticGaloisAndAmbiguousIdeals

/-!
# Chevalley's Exact Ambiguous Class Formula and Dirichlet–Legendre Negative Pell Units

For an arbitrary quadratic number field `K` (`Module.finrank ℚ K = 2`), this module establishes
Chevalley's exact ambiguous ideal class formula over Mathlib's `ClassGroup (𝓞 K)` by combining the
`2 ^ ω(|discr K|)` ramified-parity theorem (`QuadraticGaloisAndAmbiguousIdeals.lean`), quadratic
Hilbert's Theorem 90, and Dirichlet's unit theorem (`NumberField.Units.exist_unique_eq_mul_prod`):

1. **Exact Unit Cohomology Index `|𝓞_K^{×,+} / (𝓞_K^×)^{1 - σ}| ∈ {2, 4}`**:
   - Proves that every integral unit `u : (𝓞 K)ˣ` has `Algebra.norm ℚ u ∈ {1, -1}` and satisfies
     `σ(u) = u⁻¹` (if `norm u = 1`) or `σ(u) = -u⁻¹` (if `norm u = -1`).
   - Using `NumberField.sign_discr`, `NumberField.InfinitePlace.card_add_two_mul_card_eq_rank`, and
     `NumberField.Units.exist_unique_eq_mul_prod`, proves:
     - `discr K < 0` (imaginary quadratic, `Units.rank K = 0`): index `= 2`;
     - `0 < discr K` with `∃ u : (𝓞 K)ˣ, norm u = -1` (real quadratic, negative Pell unit):
       index `= 2`;
     - `0 < discr K` with `∀ u : (𝓞 K)ˣ, norm u = 1` (real quadratic, positive-norm units only):
       index `= 4`.
2. **Chevalley's Exact Ambiguous Class Number Formula**:
   - Proves `(𝒫_K^σ / ℐ_ℚ) ≃* (𝓞_K^{×,+} / (𝓞_K^×)^{1 - σ})` via `quadratic_hilbert90`, yielding
     `Nat.card (ambiguousClasses K hdeg) * Nat.card (normOneUnits K ⧸ coboundaryUnitsSub K hdeg) = 2 ^ ω(|discr K|)`.
   - Concludes `Nat.card (ambiguousClasses K hdeg) = 2 ^ (ω(|discr K|) - 1)` when `discr K < 0` or
     a unit of norm `-1` exists, and `Nat.card (ambiguousClasses K hdeg) = 2 ^ (ω(|discr K|) - 2)`
     (with `2 ≤ ω(|discr K|)`) otherwise.
3. **Dirichlet–Legendre Negative Pell Unit Theorem**:
   - As an immediate corollary, every real quadratic number field `K` (`0 < discr K`) whose
     discriminant has a single prime divisor (`ω(|discr K|) = 1`, e.g. `ℚ(√2)` and `ℚ(√p)` for every
     prime `p ≡ 1 (mod 4)`) admits an integral unit `u : (𝓞 K)ˣ` of norm `-1`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.QuadraticClassGroupGenusTorsion

open NumberField NumberField.InfinitePlace IsDedekindDomain FractionalIdeal Ideal Module
open scoped Classical nonZeroDivisors

noncomputable section

section UnitCohomologyAndDirichletIndex

/-- Induced Galois involution on integral units `(𝓞 K)ˣ`. -/
def quadUnitEquiv (K : Type*) [Field K] [NumberField K] (hdeg : finrank ℚ K = 2) :
    (𝓞 K)ˣ ≃* (𝓞 K)ˣ :=
  Units.mapEquiv (quadRingAut K hdeg).toMulEquiv

@[simp]
lemma algebraMap_quadUnitEquiv {K : Type*} [Field K] [NumberField K] (hdeg : finrank ℚ K = 2)
    (u : (𝓞 K)ˣ) :
    algebraMap (𝓞 K) K ((quadUnitEquiv K hdeg u : (𝓞 K)ˣ) : 𝓞 K) =
      quadAut K hdeg (algebraMap (𝓞 K) K (u : 𝓞 K)) :=
  algebraMap_quadRingAut hdeg (u : 𝓞 K)

lemma quadUnitEquiv_involutive (K : Type*) [Field K] [NumberField K] (hdeg : finrank ℚ K = 2) :
    Function.Involutive (quadUnitEquiv K hdeg) := by
  intro u
  ext1
  exact quadRingAut_involutive K hdeg (u : 𝓞 K)

/-- Every integral unit `u : (𝓞 K)ˣ` has `ℚ`-norm equal to `1` or `-1`. -/
theorem unit_norm_eq_one_or_neg_one {K : Type*} [Field K] [NumberField K] (u : (𝓞 K)ˣ) :
    Algebra.norm ℚ (algebraMap (𝓞 K) K (u : 𝓞 K)) = 1 ∨
      Algebra.norm ℚ (algebraMap (𝓞 K) K (u : 𝓞 K)) = -1 := by
  have hmulZ : Algebra.norm ℤ (u : 𝓞 K) * Algebra.norm ℤ ((u⁻¹ : (𝓞 K)ˣ) : 𝓞 K) = 1 := by
    rw [← map_mul, Units.mul_inv, map_one]
  have habs := congrArg Int.natAbs hmulZ
  rw [Int.natAbs_mul, Int.natAbs_one] at habs
  have ha1 : (Algebra.norm ℤ (u : 𝓞 K)).natAbs = 1 := Nat.eq_one_of_mul_eq_one_right habs
  have hcoe : Algebra.norm ℚ (algebraMap (𝓞 K) K (u : 𝓞 K)) =
      ((Algebra.norm ℤ (u : 𝓞 K) : ℤ) : ℚ) := by
    simpa [NumberField.RingOfIntegers.coe_eq_algebraMap] using
      (Algebra.coe_norm_int (u : 𝓞 K)).symm
  rw [hcoe]
  rcases Int.natAbs_eq (Algebra.norm ℤ (u : 𝓞 K)) with hpos | hneg
  · left
    rw [hpos, ha1]
    norm_num
  · right
    rw [hneg, ha1]
    norm_num

lemma quadUnitEquiv_of_norm_one {K : Type*} [Field K] [NumberField K] (hdeg : finrank ℚ K = 2)
    {u : (𝓞 K)ˣ} (hu : Algebra.norm ℚ (algebraMap (𝓞 K) K (u : 𝓞 K)) = 1) :
    quadUnitEquiv K hdeg u = u⁻¹ := by
  apply Units.ext
  apply FaithfulSMul.algebraMap_injective (𝓞 K) K
  have hu_ne : algebraMap (𝓞 K) K (u : 𝓞 K) ≠ 0 := by
    intro h0
    have h1 : (u : 𝓞 K) = 0 :=
      FaithfulSMul.algebraMap_injective (𝓞 K) K (h0.trans (map_zero _).symm)
    exact Units.ne_zero u h1
  apply mul_left_cancel₀ hu_ne
  rw [algebraMap_quadUnitEquiv, mul_quadAut_eq_norm hdeg, hu, map_one, ← map_mul,
    Units.mul_inv, map_one]

lemma quadUnitEquiv_of_norm_neg_one {K : Type*} [Field K] [NumberField K] (hdeg : finrank ℚ K = 2)
    {u : (𝓞 K)ˣ} (hu : Algebra.norm ℚ (algebraMap (𝓞 K) K (u : 𝓞 K)) = -1) :
    quadUnitEquiv K hdeg u = -u⁻¹ := by
  apply Units.ext
  apply FaithfulSMul.algebraMap_injective (𝓞 K) K
  have hu_ne : algebraMap (𝓞 K) K (u : 𝓞 K) ≠ 0 := by
    intro h0
    have h1 : (u : 𝓞 K) = 0 :=
      FaithfulSMul.algebraMap_injective (𝓞 K) K (h0.trans (map_zero _).symm)
    exact Units.ne_zero u h1
  apply mul_left_cancel₀ hu_ne
  rw [algebraMap_quadUnitEquiv, mul_quadAut_eq_norm hdeg, hu, map_neg, map_one,
    Units.val_neg, map_neg, mul_neg, ← map_mul, Units.mul_inv, map_one]

lemma norm_neg_one_unit (K : Type*) [Field K] [NumberField K] (hdeg : finrank ℚ K = 2) :
    Algebra.norm ℚ (algebraMap (𝓞 K) K ((-1 : (𝓞 K)ˣ) : 𝓞 K)) = 1 := by
  apply RingHom.injective (algebraMap ℚ K)
  rw [← mul_quadAut_eq_norm hdeg]
  simp

/-- Subgroup `𝓞_K^{×,+}` of integral units of `ℚ`-norm `+1`. -/
def normOneUnits (K : Type*) [Field K] [NumberField K] : Subgroup (𝓞 K)ˣ where
  carrier := {u : (𝓞 K)ˣ | Algebra.norm ℚ (algebraMap (𝓞 K) K (u : 𝓞 K)) = 1}
  one_mem' := by simp
  mul_mem' {u v} hu hv := by
    change Algebra.norm ℚ (algebraMap (𝓞 K) K ((u * v : (𝓞 K)ˣ) : 𝓞 K)) = 1
    rw [Units.val_mul, map_mul, map_mul, hu, hv, mul_one]
  inv_mem' {u} hu := by
    change Algebra.norm ℚ (algebraMap (𝓞 K) K ((u⁻¹ : (𝓞 K)ˣ) : 𝓞 K)) = 1
    have hprod :
        Algebra.norm ℚ (algebraMap (𝓞 K) K (u : 𝓞 K)) *
          Algebra.norm ℚ (algebraMap (𝓞 K) K ((u⁻¹ : (𝓞 K)ˣ) : 𝓞 K)) = 1 := by
      rw [← map_mul, ← map_mul, Units.mul_inv, map_one, map_one]
    rw [hu, one_mul] at hprod
    exact hprod

/-- Coboundary homomorphism `v ↦ v * σ(v)⁻¹` from `(𝓞 K)ˣ` into `normOneUnits K`. -/
def coboundaryUnitHom (K : Type*) [Field K] [NumberField K] (hdeg : finrank ℚ K = 2) :
    (𝓞 K)ˣ →* normOneUnits K where
  toFun v :=
    ⟨v * (quadUnitEquiv K hdeg v)⁻¹, by
      change Algebra.norm ℚ (algebraMap (𝓞 K) K ((v * (quadUnitEquiv K hdeg v)⁻¹ : (𝓞 K)ˣ) : 𝓞 K)) = 1
      rcases unit_norm_eq_one_or_neg_one v with hv1 | hvm1
      · rw [quadUnitEquiv_of_norm_one hdeg hv1, inv_inv, Units.val_mul, map_mul, map_mul, hv1,
          mul_one]
      · have hv_eq : v * (-v⁻¹)⁻¹ = (-1 : (𝓞 K)ˣ) * (v * v) := by
          ext1
          simp [inv_neg]
        rw [quadUnitEquiv_of_norm_neg_one hdeg hvm1, hv_eq, Units.val_mul, Units.val_mul,
          map_mul, map_mul, map_mul, map_mul, norm_neg_one_unit K hdeg, hvm1]
        ring⟩
  map_one' := by
    ext1
    simp
  map_mul' u v := by
    ext1
    change u * v * (quadUnitEquiv K hdeg (u * v))⁻¹ =
      (u * (quadUnitEquiv K hdeg u)⁻¹) * (v * (quadUnitEquiv K hdeg v)⁻¹)
    rw [map_mul, mul_inv_rev,
      mul_comm (quadUnitEquiv K hdeg v)⁻¹ (quadUnitEquiv K hdeg u)⁻¹,
      mul_mul_mul_comm]

/-- The coboundary subgroup `(𝓞_K^×)^{1 - σ} ≤ 𝓞_K^{×,+}`. -/
def coboundaryUnitsSub (K : Type*) [Field K] [NumberField K] (hdeg : finrank ℚ K = 2) :
    Subgroup (normOneUnits K) :=
  (coboundaryUnitHom K hdeg).range

/-- In any finite cyclic commutative group `G` of even cardinality, the subgroup of squares has
index `2`. -/
private lemma card_quotient_squares_of_cyclic_even {G : Type*} [CommGroup G] [Finite G]
    [IsCyclic G] (heven : Even (Nat.card G)) :
    Nat.card (G ⧸ (powMonoidHom (α := G) 2).range) = 2 := by
  obtain ⟨g, hg₀⟩ := IsCyclic.exists_generator (α := G)
  have hord : orderOf g = Nat.card G := orderOf_eq_card_of_forall_mem_zpowers hg₀
  have hg : ∀ x : G, ∃ k : ℤ, g ^ k = x := fun x => Subgroup.mem_zpowers_iff.mp (hg₀ x)
  have hdvd2 : (2 : ℤ) ∣ (orderOf g : ℤ) := by
    obtain ⟨m, hm⟩ := heven
    rw [hord, hm]
    exact ⟨(m : ℤ), by push_cast; ring⟩
  have hparity_wd : ∀ {a b : ℤ}, g ^ a = g ^ b → (a : ZMod 2) = (b : ZMod 2) := by
    intro a b hab
    have hsub : g ^ (a - b) = 1 := by
      rw [zpow_sub, hab, mul_inv_cancel]
    have hdvd_ord : (orderOf g : ℤ) ∣ (a - b) := orderOf_dvd_iff_zpow_eq_one.mpr hsub
    have hdvd_ab : (2 : ℤ) ∣ (a - b) := dvd_trans hdvd2 hdvd_ord
    have h0 : ((a - b : ℤ) : ZMod 2) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr hdvd_ab
    rw [Int.cast_sub, sub_eq_zero] at h0
    exact h0
  let φ : G →* Multiplicative (ZMod 2) :=
    { toFun := fun x => Multiplicative.ofAdd (((hg x).choose : ZMod 2))
      map_one' := by
        have h1 : g ^ (hg 1).choose = g ^ (0 : ℤ) := by
          rw [(hg 1).choose_spec, zpow_zero]
        simp [hparity_wd h1]
      map_mul' := fun x y => by
        have hxy : g ^ (hg (x * y)).choose = g ^ ((hg x).choose + (hg y).choose) := by
          rw [(hg (x * y)).choose_spec, zpow_add, (hg x).choose_spec, (hg y).choose_spec]
        rw [hparity_wd hxy, Int.cast_add, ofAdd_add] }
  have hφ_surj : Function.Surjective φ := by
    intro z
    refine ⟨g ^ ((Multiplicative.toAdd z).val : ℤ), ?_⟩
    have hgz :
        g ^ (hg (g ^ ((Multiplicative.toAdd z).val : ℤ))).choose =
          g ^ ((Multiplicative.toAdd z).val : ℤ) :=
      (hg _).choose_spec
    dsimp [φ]
    rw [hparity_wd hgz, Int.cast_natCast, ZMod.natCast_zmod_val, ofAdd_toAdd]
  have hφ_ker : φ.ker = (powMonoidHom (α := G) 2).range := by
    ext x
    rw [MonoidHom.mem_ker, MonoidHom.mem_range]
    constructor
    · intro hker
      dsimp [φ] at hker
      rw [← ofAdd_zero, Equiv.apply_eq_iff_eq] at hker
      obtain ⟨m, hm⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp hker
      have hm' : (hg x).choose = 2 * m := by simpa using hm
      refine ⟨g ^ m, ?_⟩
      change (g ^ m) ^ 2 = x
      rw [← zpow_natCast, show ((2 : ℕ) : ℤ) = 2 by rfl, ← zpow_mul, mul_comm m 2, ← hm']
      exact (hg x).choose_spec
    · rintro ⟨y, rfl⟩
      change φ (y ^ 2) = 1
      rw [map_pow]
      have h2z : ∀ a : ZMod 2, 2 • a = 0 := fun a => by
        fin_cases a <;> decide
      have hz2 : ∀ w : Multiplicative (ZMod 2), w ^ 2 = 1 := by
        intro w
        rw [← ofAdd_toAdd w, ← ofAdd_nsmul, h2z (Multiplicative.toAdd w), ofAdd_zero]
      exact hz2 (φ y)
  have hequiv :
      (G ⧸ (powMonoidHom (α := G) 2).range) ≃* Multiplicative (ZMod 2) :=
    (QuotientGroup.congr (powMonoidHom (α := G) 2).range φ.ker (MulEquiv.refl G)
      (by simp [hφ_ker])).trans
      (QuotientGroup.quotientKerEquivOfSurjective φ hφ_surj)
  rw [Nat.card_congr hequiv.toEquiv, Nat.card_eq_fintype_card, Fintype.card_multiplicative,
    ZMod.card 2]

/-- Infinite-place and unit-rank dichotomy for quadratic number fields (`finrank ℚ K = 2`). -/
lemma quadratic_places_and_rank {K : Type*} [Field K] [NumberField K] (hdeg : finrank ℚ K = 2) :
    (discr K < 0 → nrRealPlaces K = 0 ∧ nrComplexPlaces K = 1 ∧ NumberField.Units.rank K = 0) ∧
    (0 < discr K → nrRealPlaces K = 2 ∧ nrComplexPlaces K = 0 ∧ NumberField.Units.rank K = 1 ∧
      ∀ ζ : NumberField.Units.torsion K, (ζ : (𝓞 K)ˣ) = 1 ∨ (ζ : (𝓞 K)ˣ) = -1) := by
  have hsum : nrRealPlaces K + 2 * nrComplexPlaces K = 2 := by
    rw [card_add_two_mul_card_eq_rank, hdeg]
  have hsign := NumberField.sign_discr K
  have hrank_eq : NumberField.Units.rank K = nrRealPlaces K + nrComplexPlaces K - 1 := by
    rw [NumberField.Units.rank, card_eq_nrRealPlaces_add_nrComplexPlaces]
  constructor
  · intro hneg
    rw [Int.sign_eq_neg_one_of_neg hneg] at hsign
    have hc1 : nrComplexPlaces K = 1 := by
      have hle : nrComplexPlaces K ≤ 1 := by omega
      interval_cases nrComplexPlaces K
      · norm_num at hsign
      · rfl
    have hr0 : nrRealPlaces K = 0 := by omega
    exact ⟨hr0, hc1, by omega⟩
  · intro hpos
    rw [Int.sign_eq_one_of_pos hpos] at hsign
    have hc0 : nrComplexPlaces K = 0 := by
      have hle : nrComplexPlaces K ≤ 1 := by omega
      interval_cases nrComplexPlaces K
      · rfl
      · norm_num at hsign
    have hr2 : nrRealPlaces K = 2 := by omega
    refine ⟨hr2, hc0, by omega, ?_⟩
    intro ζ
    have hord_K : orderOf (((ζ : (𝓞 K)ˣ) : 𝓞 K) : K) = orderOf (ζ : (𝓞 K)ˣ) := by
      let f : (𝓞 K)ˣ →* K := (algebraMap (𝓞 K) K).toMonoidHom.comp (Units.coeHom (𝓞 K))
      have hf_inj : Function.Injective f :=
        (FaithfulSMul.algebraMap_injective (𝓞 K) K).comp (fun _ _ h => Units.ext h)
      simpa [f, NumberField.RingOfIntegers.coe_eq_algebraMap] using
        orderOf_injective f hf_inj (ζ : (𝓞 K)ˣ)
    by_cases hc : 2 < orderOf (ζ : (𝓞 K)ˣ)
    · exfalso
      have hc' : 2 < orderOf (((ζ : (𝓞 K)ˣ) : 𝓞 K) : K) := by
        rwa [hord_K]
      have hr_zero : nrRealPlaces K = 0 :=
        IsPrimitiveRoot.nrRealPlaces_eq_zero_of_two_lt hc'
          (IsPrimitiveRoot.orderOf (((ζ : (𝓞 K)ˣ) : 𝓞 K) : K))
      omega
    · push Not at hc
      have hord_pos : 0 < orderOf (ζ : (𝓞 K)ˣ) :=
        orderOf_pos_iff.mpr ((CommGroup.mem_torsion ζ.1).mp ζ.2)
      interval_cases hi : orderOf (ζ : (𝓞 K)ˣ)
      · exact Or.inl (orderOf_eq_one_iff.mp hi)
      · have hiK : orderOf (((ζ : (𝓞 K)ˣ) : 𝓞 K) : K) = 2 := hord_K
        have hnegK : (((ζ : (𝓞 K)ˣ) : 𝓞 K) : K) = -1 :=
          (CharP.orderOf_eq_two_iff 0 (by decide)).mp hiK
        right
        ext1
        apply FaithfulSMul.algebraMap_injective (𝓞 K) K
        simpa [NumberField.RingOfIntegers.coe_eq_algebraMap] using hnegK

/-- **Unit Cohomology Index in Imaginary Quadratic Fields (`discr K < 0`)**:
`|𝓞_K^{×,+} / (𝓞_K^×)^{1 - σ}| = 2`. -/
theorem card_unitCohomology_of_discr_neg {K : Type*} [Field K] [NumberField K]
    (hdeg : finrank ℚ K = 2) (hneg : discr K < 0) :
    Nat.card (normOneUnits K ⧸ coboundaryUnitsSub K hdeg) = 2 := by
  obtain ⟨_, _, hrank0⟩ := (quadratic_places_and_rank hdeg).1 hneg
  -- Every unit is in torsion K because rank K = 0
  have hall_tors : ∀ u : (𝓞 K)ˣ, u ∈ NumberField.Units.torsion K := by
    intro u
    obtain ⟨⟨ζ, f⟩, huf, _⟩ := NumberField.Units.exist_unique_eq_mul_prod K u
    have hprod1 : (∏ i : Fin (NumberField.Units.rank K), (NumberField.Units.fundSystem K i) ^ (f i)) = 1 := by
      apply Finset.prod_eq_one
      intro i _
      exact Fin.elim0 (hrank0 ▸ i)
    rw [huf, hprod1, mul_one]
    exact ζ.2
  have htors_top : NumberField.Units.torsion K = ⊤ :=
    eq_top_iff.mpr fun u _ => hall_tors u
  let eTors : NumberField.Units.torsion K ≃* (𝓞 K)ˣ :=
    (MulEquiv.subgroupCongr htors_top).trans Subgroup.topEquiv
  have : Finite (𝓞 K)ˣ := Finite.of_equiv (NumberField.Units.torsion K) eTors.toEquiv
  have : IsCyclic (𝓞 K)ˣ := isCyclic_of_surjective eTors eTors.surjective
  have heven_card : Even (Nat.card (𝓞 K)ˣ) := by
    rw [Nat.card_congr eTors.symm.toEquiv]
    simpa [NumberField.Units.torsionOrder, Nat.card_eq_fintype_card] using
      NumberField.Units.even_torsionOrder K
  -- Every unit has norm +1
  have hall_norm1 : ∀ u : (𝓞 K)ˣ, u ∈ normOneUnits K := by
    intro u
    change Algebra.norm ℚ (algebraMap (𝓞 K) K (u : 𝓞 K)) = 1
    have hu_ne : algebraMap (𝓞 K) K (u : 𝓞 K) ≠ 0 := by
      intro h0
      exact Units.ne_zero u
        (FaithfulSMul.algebraMap_injective (𝓞 K) K (h0.trans (map_zero _).symm))
    have hpos_norm : 0 < Algebra.norm ℚ (algebraMap (𝓞 K) K (u : 𝓞 K)) :=
      norm_pos_of_discr_neg hdeg hneg hu_ne
    rcases unit_norm_eq_one_or_neg_one u with h1 | hm1
    · exact h1
    · linarith
  have hnorm_top : normOneUnits K = ⊤ := eq_top_iff.mpr fun u _ => hall_norm1 u
  let eNorm : normOneUnits K ≃* (𝓞 K)ˣ :=
    (MulEquiv.subgroupCongr hnorm_top).trans Subgroup.topEquiv
  have hmap_sub :
      Subgroup.map eNorm.toMonoidHom (coboundaryUnitsSub K hdeg) =
        (powMonoidHom (α := (𝓞 K)ˣ) 2).range := by
    ext u
    simp only [Subgroup.mem_map, coboundaryUnitsSub, MonoidHom.mem_range]
    constructor
    · rintro ⟨_, ⟨v, rfl⟩, rfl⟩
      refine ⟨v, ?_⟩
      have hv1 : Algebra.norm ℚ (algebraMap (𝓞 K) K (v : 𝓞 K)) = 1 := hall_norm1 v
      change v ^ 2 = v * (quadUnitEquiv K hdeg v)⁻¹
      rw [quadUnitEquiv_of_norm_one hdeg hv1, inv_inv, sq]
    · rintro ⟨v, rfl⟩
      refine ⟨coboundaryUnitHom K hdeg v, ⟨v, rfl⟩, ?_⟩
      have hv1 : Algebra.norm ℚ (algebraMap (𝓞 K) K (v : 𝓞 K)) = 1 := hall_norm1 v
      change v * (quadUnitEquiv K hdeg v)⁻¹ = v ^ 2
      rw [quadUnitEquiv_of_norm_one hdeg hv1, inv_inv, sq]
  let eQuot :
      (normOneUnits K ⧸ coboundaryUnitsSub K hdeg) ≃*
        ((𝓞 K)ˣ ⧸ (powMonoidHom (α := (𝓞 K)ˣ) 2).range) :=
    QuotientGroup.congr (coboundaryUnitsSub K hdeg) (powMonoidHom (α := (𝓞 K)ˣ) 2).range
      eNorm hmap_sub
  rw [Nat.card_congr eQuot.toEquiv]
  exact card_quotient_squares_of_cyclic_even heven_card

/-- Explicit decomposition `(±1) × ℤ` of `(𝓞 K)ˣ` for any real quadratic field (`0 < discr K`). -/
private lemma real_quadratic_fundamental_unit {K : Type*} [Field K] [NumberField K]
    (hdeg : finrank ℚ K = 2) (hpos : 0 < discr K) :
    ∃ ε : (𝓞 K)ˣ,
      ∀ u : (𝓞 K)ˣ, ∃! p : ZMod 2 × ℤ, u = (-1 : (𝓞 K)ˣ) ^ p.1.val * ε ^ p.2 := by
  obtain ⟨_, _, hrank1, htors2⟩ := (quadratic_places_and_rank hdeg).2 hpos
  let i₀ : Fin (NumberField.Units.rank K) := ⟨0, by omega⟩
  let ε : (𝓞 K)ˣ := NumberField.Units.fundSystem K i₀
  have hfin_sub : ∀ i : Fin (NumberField.Units.rank K), i = i₀ := by
    intro i
    ext
    dsimp [i₀]
    omega
  have hprod_single : ∀ f : Fin (NumberField.Units.rank K) → ℤ,
      (∏ i : Fin (NumberField.Units.rank K), (NumberField.Units.fundSystem K i) ^ (f i)) =
        ε ^ (f i₀) := by
    intro f
    rw [Finset.prod_eq_single i₀]
    · intro i _ hne
      exact (hne (hfin_sub i)).elim
    · intro hnot
      exact (hnot (Finset.mem_univ i₀)).elim
  have hneg1_ne_one : (-1 : (𝓞 K)ˣ) ≠ 1 := by
    intro h
    have hK := congrArg (fun w : (𝓞 K)ˣ => algebraMap (𝓞 K) K (w : 𝓞 K)) h
    simp only [Units.val_neg, Units.val_one, map_neg, map_one] at hK
    norm_num at hK
  refine ⟨ε, fun u => ?_⟩
  obtain ⟨⟨ζ, f⟩, huf, huniq⟩ := NumberField.Units.exist_unique_eq_mul_prod K u
  rw [hprod_single f] at huf
  let s : ZMod 2 := if (ζ : (𝓞 K)ˣ) = 1 then 0 else 1
  have hζ_eq : (ζ : (𝓞 K)ˣ) = (-1 : (𝓞 K)ˣ) ^ s.val := by
    rcases htors2 ζ with h1 | hm1
    · dsimp [s]; rw [ite_eq_left h1, h1, ZMod.val_zero, pow_zero]
    · dsimp [s]; rw [ite_eq_right (hm1 ▸ hneg1_ne_one), hm1, ZMod.val_one, pow_one]
  refine ⟨(s, f i₀), ?_, ?_⟩
  · dsimp
    rw [← hζ_eq]
    exact huf
  · rintro ⟨s', n'⟩ hu'
    dsimp at hu'
    have hpow_tors : ((-1 : (𝓞 K)ˣ) ^ s'.val) ∈ NumberField.Units.torsion K := by
      rw [NumberField.Units.torsion, CommGroup.mem_torsion]
      exact (isOfFinOrder_iff_pow_eq_one.mpr ⟨2, by decide, by
        rw [← pow_mul, mul_comm _ 2, pow_mul, neg_one_sq, one_pow]⟩)
    let ζ' : NumberField.Units.torsion K := ⟨(-1 : (𝓞 K)ˣ) ^ s'.val, hpow_tors⟩
    let f' : Fin (NumberField.Units.rank K) → ℤ := fun _ => n'
    have heq_pair := huniq (ζ', f') (by
      dsimp [ζ', f']
      rw [hprod_single]
      exact hu')
    have hζ_pair : (ζ' : (𝓞 K)ˣ) = (ζ : (𝓞 K)ˣ) :=
      congrArg (fun p => (p.1 : (𝓞 K)ˣ)) heq_pair
    have hf_pair : n' = f i₀ := by
      have hf := congrArg Prod.snd heq_pair
      exact congrFun hf i₀
    have hs_eq : s' = s := by
      rw [hζ_eq] at hζ_pair
      dsimp [ζ'] at hζ_pair
      apply ZMod.val_injective
      have hs'_lt : s'.val < 2 := s'.val_lt
      have hs_lt : s.val < 2 := s.val_lt
      interval_cases hs' : s'.val <;> interval_cases hs : s.val
      · rfl
      · exfalso
        rw [pow_zero, pow_one] at hζ_pair
        exact hneg1_ne_one hζ_pair.symm
      · exfalso
        rw [pow_one, pow_zero] at hζ_pair
        exact hneg1_ne_one hζ_pair
      · rfl
    exact Prod.ext hs_eq hf_pair

private lemma zmod2_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma zmod2_pow_eq_mul {G : Type*} [Monoid G] {g : G} (hg2 : g ^ 2 = 1)
    (a b : ZMod 2) :
    g ^ (a + b).val = g ^ a.val * g ^ b.val := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one b with rfl | rfl
  · rw [add_zero, ZMod.val_zero, pow_zero, mul_one]
  · rw [zero_add, ZMod.val_zero, pow_zero, one_mul]
  · rw [add_zero, ZMod.val_zero, pow_zero, mul_one]
  · rw [show (1 + 1 : ZMod 2) = 0 from rfl, ZMod.val_zero, ZMod.val_one,
      pow_zero, pow_one, ← sq, hg2]

private lemma pow_val_zmod2_eq_zpow {G : Type*} [CommGroup G] {g : G} (hg2 : g ^ 2 = 1) (n : ℤ) :
    g ^ ((n : ZMod 2).val) = g ^ n := by
  rcases Int.emod_two_eq_zero_or_one n with h0 | h1
  · have hn : n = 2 * (n / 2) := by omega
    have hcast0 : ((n : ℤ) : ZMod 2) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd n 2).mpr ⟨n / 2, hn⟩
    rw [hcast0, ZMod.val_zero, pow_zero, hn, zpow_mul,
      show g ^ (2 : ℤ) = g ^ (2 : ℕ) from zpow_natCast g 2, hg2, one_zpow]
  · have hn : n = 2 * (n / 2) + 1 := by omega
    have hcast1 : ((n : ℤ) : ZMod 2) = 1 := by
      rw [hn, Int.cast_add, Int.cast_one,
        (ZMod.intCast_zmod_eq_zero_iff_dvd (2 * (n / 2)) 2).mpr ⟨n / 2, rfl⟩, zero_add]
    rw [hcast1, ZMod.val_one, pow_one, hn, zpow_add, zpow_mul,
      show g ^ (2 : ℤ) = g ^ (2 : ℕ) from zpow_natCast g 2, hg2, one_zpow, one_mul, zpow_one]

/-- **Unit Cohomology Index in Real Quadratic Fields with a Negative-Norm Unit**:
if `0 < discr K` and `∃ u : (𝓞 K)ˣ, Algebra.norm ℚ u = -1`, then
`|𝓞_K^{×,+} / (𝓞_K^×)^{1 - σ}| = 2`. -/
theorem card_unitCohomology_of_discr_pos_exists_neg_one {K : Type*} [Field K] [NumberField K]
    (hdeg : finrank ℚ K = 2) (hpos : 0 < discr K)
    (hex : ∃ u : (𝓞 K)ˣ, Algebra.norm ℚ (algebraMap (𝓞 K) K (u : 𝓞 K)) = -1) :
    Nat.card (normOneUnits K ⧸ coboundaryUnitsSub K hdeg) = 2 := by
  obtain ⟨ε, hε_uniq⟩ := real_quadratic_fundamental_unit hdeg hpos
  have hneg1_sq : (-1 : (𝓞 K)ˣ) ^ 2 = 1 := by
    ext1; simp
  have hneg1_norm : Algebra.norm ℚ (algebraMap (𝓞 K) K ((-1 : (𝓞 K)ˣ) : 𝓞 K)) = 1 :=
    norm_neg_one_unit K hdeg
  -- Helper for norm of (-1)^s * ε^n
  have hnorm_zpow : ∀ (v : (𝓞 K)ˣ) (n : ℤ),
      Algebra.norm ℚ (algebraMap (𝓞 K) K (((v ^ n : (𝓞 K)ˣ)) : 𝓞 K)) =
        (Algebra.norm ℚ (algebraMap (𝓞 K) K (v : 𝓞 K))) ^ n := by
    intro v n
    let hom : (𝓞 K)ˣ →* ℚˣ :=
      { toFun := fun w => Units.mk0 (Algebra.norm ℚ (algebraMap (𝓞 K) K (w : 𝓞 K))) (by
          rcases unit_norm_eq_one_or_neg_one w with h1 | hm1
          · simp [h1]
          · simp [hm1])
        map_one' := by ext1; simp
        map_mul' := fun w₁ w₂ => by ext1; simp [Units.val_mul] }
    have hz := congrArg (Units.val : ℚˣ → ℚ) (map_zpow hom v n)
    simpa [hom] using hz
  -- Show norm ε = -1
  have hε_norm : Algebra.norm ℚ (algebraMap (𝓞 K) K (ε : 𝓞 K)) = -1 := by
    rcases unit_norm_eq_one_or_neg_one ε with hε1 | hεm1
    · exfalso
      obtain ⟨u₀, hu₀⟩ := hex
      obtain ⟨⟨s, n⟩, hu₀_eq, _⟩ := hε_uniq u₀
      have hn1 : Algebra.norm ℚ (algebraMap (𝓞 K) K (u₀ : 𝓞 K)) = 1 := by
        rw [hu₀_eq, Units.val_mul, map_mul, map_mul, Units.val_pow_eq_pow_val, map_pow, map_pow,
          hneg1_norm, one_pow, one_mul, hnorm_zpow, hε1, one_zpow]
      linarith
    · exact hεm1
  -- Every u ∈ normOneUnits K has even exponent n = 2 * (n / 2)
  have heven_of_norm1 : ∀ u : normOneUnits K, (2 : ℤ) ∣ (hε_uniq u.1).choose.2 := by
    intro u
    let p := (hε_uniq u.1).choose
    have hp : u.1 = (-1 : (𝓞 K)ˣ) ^ p.1.val * ε ^ p.2 := (hε_uniq u.1).choose_spec.1
    have hu1 : Algebra.norm ℚ (algebraMap (𝓞 K) K (u.1 : 𝓞 K)) = 1 := u.2
    rw [hp, Units.val_mul, map_mul, map_mul, Units.val_pow_eq_pow_val, map_pow, map_pow,
      hneg1_norm, one_pow, one_mul, hnorm_zpow, hε_norm] at hu1
    by_contra hnot2
    have hmod1 : p.2 % 2 = 1 := by
      rcases Int.emod_two_eq_zero_or_one p.2 with h0 | h1
      · exact (hnot2 (Int.dvd_iff_emod_eq_zero.mpr h0)).elim
      · exact h1
    have hp2_eq : p.2 = 2 * (p.2 / 2) + 1 := by omega
    rw [hp2_eq, zpow_add₀ (by norm_num), zpow_mul, show (-1 : ℚ) ^ (2 : ℤ) = 1 by norm_num,
      one_zpow, one_mul, zpow_one] at hu1
    norm_num at hu1
  -- Construct ψ : normOneUnits K →* Multiplicative (ZMod 2)
  let ψ : normOneUnits K →* Multiplicative (ZMod 2) :=
    { toFun := fun u =>
        let p := (hε_uniq u.1).choose
        Multiplicative.ofAdd (p.1 - ((p.2 / 2 : ℤ) : ZMod 2))
      map_one' := by
        have h1 : (hε_uniq (1 : (𝓞 K)ˣ)).choose = (0, 0) :=
          ((hε_uniq 1).choose_spec.2 (0, 0) (by simp)).symm
        dsimp
        rw [h1]
        simp
      map_mul' := fun u v => by
        let pu := (hε_uniq u.1).choose
        let pv := (hε_uniq v.1).choose
        have hpu : u.1 = (-1 : (𝓞 K)ˣ) ^ pu.1.val * ε ^ pu.2 := (hε_uniq u.1).choose_spec.1
        have hpv : v.1 = (-1 : (𝓞 K)ˣ) ^ pv.1.val * ε ^ pv.2 := (hε_uniq v.1).choose_spec.1
        obtain ⟨ku, hku⟩ := heven_of_norm1 u
        obtain ⟨kv, hkv⟩ := heven_of_norm1 v
        have hpuv_eq :
            (u * v).1 = (-1 : (𝓞 K)ˣ) ^ (pu.1 + pv.1).val * ε ^ (pu.2 + pv.2) := by
          change u.1 * v.1 = _
          rw [hpu, hpv, zmod2_pow_eq_mul hneg1_sq, zpow_add]
          exact mul_mul_mul_comm _ _ _ _
        have hpuv : (hε_uniq (u * v).1).choose = (pu.1 + pv.1, pu.2 + pv.2) :=
          ((hε_uniq (u * v).1).choose_spec.2 _ hpuv_eq).symm
        have hdiv_u : pu.2 / 2 = ku := by dsimp [pu]; rw [hku]; omega
        have hdiv_v : pv.2 / 2 = kv := by dsimp [pv]; rw [hkv]; omega
        have hdiv_uv : (pu.2 + pv.2) / 2 = ku + kv := by dsimp [pu, pv]; rw [hku, hkv]; omega
        apply Multiplicative.toAdd.injective
        change ((hε_uniq (u * v).1).choose.1 - (((hε_uniq (u * v).1).choose.2 / 2 : ℤ) : ZMod 2)) =
          (pu.1 - ((pu.2 / 2 : ℤ) : ZMod 2)) + (pv.1 - ((pv.2 / 2 : ℤ) : ZMod 2))
        rw [hpuv]
        dsimp only
        rw [hdiv_u, hdiv_v, hdiv_uv, Int.cast_add]
        ring }
  have hψ_surj : Function.Surjective ψ := by
    intro z
    fin_cases z
    · refine ⟨1, ?_⟩
      exact ψ.map_one
    · let u_neg : normOneUnits K := ⟨-1, hneg1_norm⟩
      refine ⟨u_neg, ?_⟩
      have hchoose : (hε_uniq (-1 : (𝓞 K)ˣ)).choose = (1, 0) :=
        ((hε_uniq (-1)).choose_spec.2 (1, 0) (by simp [ZMod.val_one])).symm
      change Multiplicative.ofAdd
        ((hε_uniq (-1 : (𝓞 K)ˣ)).choose.1 -
          (((hε_uniq (-1 : (𝓞 K)ˣ)).choose.2 / 2 : ℤ) : ZMod 2)) = _
      rw [hchoose]
      rfl
  -- Compute coboundaryUnitHom on arbitrary v = (-1)^s * ε^m
  have hcob_formula : ∀ v : (𝓞 K)ˣ,
      let m := (hε_uniq v).choose.2
      (coboundaryUnitHom K hdeg v).1 = (-1 : (𝓞 K)ˣ) ^ ((m : ZMod 2).val) * ε ^ (2 * m) := by
    intro v m
    let pv := (hε_uniq v).choose
    have hpv : v = (-1 : (𝓞 K)ˣ) ^ pv.1.val * ε ^ m := (hε_uniq v).choose_spec.1
    have hσ_neg1 : quadUnitEquiv K hdeg (-1) = -1 := by
      rw [quadUnitEquiv_of_norm_one hdeg hneg1_norm]
      exact inv_eq_of_mul_eq_one_right (by rw [← sq]; exact hneg1_sq)
    have hσ_ε : quadUnitEquiv K hdeg ε = -ε⁻¹ :=
      quadUnitEquiv_of_norm_neg_one hdeg hε_norm
    change v * (quadUnitEquiv K hdeg v)⁻¹ = _
    conv_lhs => rw [hpv]
    rw [map_mul, map_pow, hσ_neg1, map_zpow, hσ_ε]
    have hneg1_self_inv : ((-1 : (𝓞 K)ˣ) ^ pv.1.val) * (((-1 : (𝓞 K)ˣ) ^ pv.1.val))⁻¹ = 1 :=
      mul_inv_cancel _
    have hε_cob : ε ^ m * ((-ε⁻¹ : (𝓞 K)ˣ) ^ m)⁻¹ = (-1 : (𝓞 K)ˣ) ^ m * ε ^ (2 * m) := by
      have hneg_inv : (-ε⁻¹ : (𝓞 K)ˣ) = (-1 : (𝓞 K)ˣ) * ε⁻¹ := by simp
      rw [hneg_inv, mul_zpow, mul_inv_rev, inv_zpow', ← zpow_neg, neg_neg, ← zpow_neg]
      have hneg_z2 : ∀ a : ZMod 2, -a = a := fun a => by
        fin_cases a <;> rfl
      have hneg1_neg : (-1 : (𝓞 K)ˣ) ^ (-m) = (-1 : (𝓞 K)ˣ) ^ m := by
        rw [← pow_val_zmod2_eq_zpow hneg1_sq (-m), ← pow_val_zmod2_eq_zpow hneg1_sq m,
          Int.cast_neg, hneg_z2 (m : ZMod 2)]
      rw [hneg1_neg, two_mul, zpow_add, ← mul_assoc,
        mul_comm (ε ^ m * ε ^ m) ((-1 : (𝓞 K)ˣ) ^ m)]
    calc ((-1 : (𝓞 K)ˣ) ^ pv.1.val * ε ^ m) *
           (((-1 : (𝓞 K)ˣ) ^ pv.1.val * (-ε⁻¹) ^ m))⁻¹
        = ((-1 : (𝓞 K)ˣ) ^ pv.1.val * (((-1 : (𝓞 K)ˣ) ^ pv.1.val))⁻¹) *
            (ε ^ m * ((-ε⁻¹ : (𝓞 K)ˣ) ^ m)⁻¹) := by
          rw [mul_inv_rev,
            mul_comm ((-ε⁻¹ : (𝓞 K)ˣ) ^ m)⁻¹ (((-1 : (𝓞 K)ˣ) ^ pv.1.val))⁻¹,
            mul_mul_mul_comm]
      _ = (-1 : (𝓞 K)ˣ) ^ m * ε ^ (2 * m) := by rw [hneg1_self_inv, one_mul, hε_cob]
      _ = (-1 : (𝓞 K)ˣ) ^ ((m : ZMod 2).val) * ε ^ (2 * m) := by
        rw [pow_val_zmod2_eq_zpow hneg1_sq m]
  have hψ_ker : ψ.ker = coboundaryUnitsSub K hdeg := by
    ext u
    rw [MonoidHom.mem_ker]
    change ψ u = 1 ↔ u ∈ (coboundaryUnitHom K hdeg).range
    rw [MonoidHom.mem_range]
    constructor
    · intro hker
      let pu := (hε_uniq u.1).choose
      have hpu : u.1 = (-1 : (𝓞 K)ˣ) ^ pu.1.val * ε ^ pu.2 := (hε_uniq u.1).choose_spec.1
      obtain ⟨m, hm⟩ := heven_of_norm1 u
      have hdiv : pu.2 / 2 = m := by dsimp [pu]; rw [hm]; omega
      change Multiplicative.ofAdd (pu.1 - ((pu.2 / 2 : ℤ) : ZMod 2)) =
        Multiplicative.ofAdd 0 at hker
      have hker' : pu.1 - ((pu.2 / 2 : ℤ) : ZMod 2) = 0 :=
        Multiplicative.ofAdd.injective hker
      have hs_eq : pu.1 = (m : ZMod 2) := by
        rw [hdiv] at hker'
        exact sub_eq_zero.mp hker'
      refine ⟨ε ^ m, ?_⟩
      ext1
      have hεm_choose : (hε_uniq (ε ^ m)).choose = (0, m) :=
        ((hε_uniq (ε ^ m)).choose_spec.2 (0, m) (by simp)).symm
      have hcob := hcob_formula (ε ^ m)
      dsimp at hcob
      rw [hεm_choose] at hcob
      dsimp at hcob
      rw [hcob, ← hs_eq, ← hm, ← hpu]
    · rintro ⟨v, rfl⟩
      let m := (hε_uniq v).choose.2
      have hcob := hcob_formula v
      have hchoose : (hε_uniq (coboundaryUnitHom K hdeg v).1).choose = ((m : ZMod 2), 2 * m) :=
        ((hε_uniq _).choose_spec.2 ((m : ZMod 2), 2 * m) hcob).symm
      change Multiplicative.ofAdd
        ((hε_uniq (coboundaryUnitHom K hdeg v).1).choose.1 -
          (((hε_uniq (coboundaryUnitHom K hdeg v).1).choose.2 / 2 : ℤ) : ZMod 2)) = 1
      rw [hchoose]
      dsimp only
      have hdiv2 : (2 * m) / 2 = m := by omega
      rw [hdiv2, sub_self, ofAdd_zero]
  let eQuot :
      (normOneUnits K ⧸ coboundaryUnitsSub K hdeg) ≃* Multiplicative (ZMod 2) :=
    (QuotientGroup.congr (coboundaryUnitsSub K hdeg) ψ.ker (MulEquiv.refl _)
      (by simp [hψ_ker])).trans
      (QuotientGroup.quotientKerEquivOfSurjective ψ hψ_surj)
  rw [Nat.card_congr eQuot.toEquiv, Nat.card_eq_fintype_card, Fintype.card_multiplicative,
    ZMod.card 2]

/-- **Unit Cohomology Index in Real Quadratic Fields Without Negative-Norm Units**:
if `0 < discr K` and no integral unit has norm `-1`, then
`|𝓞_K^{×,+} / (𝓞_K^×)^{1 - σ}| = 4`. -/
theorem card_unitCohomology_of_discr_pos_no_neg_one {K : Type*} [Field K] [NumberField K]
    (hdeg : finrank ℚ K = 2) (hpos : 0 < discr K)
    (hno : ¬ ∃ u : (𝓞 K)ˣ, Algebra.norm ℚ (algebraMap (𝓞 K) K (u : 𝓞 K)) = -1) :
    Nat.card (normOneUnits K ⧸ coboundaryUnitsSub K hdeg) = 4 := by
  obtain ⟨ε, hε_uniq⟩ := real_quadratic_fundamental_unit hdeg hpos
  have hall_norm1 : ∀ u : (𝓞 K)ˣ, u ∈ normOneUnits K := by
    intro u
    change Algebra.norm ℚ (algebraMap (𝓞 K) K (u : 𝓞 K)) = 1
    rcases unit_norm_eq_one_or_neg_one u with h1 | hm1
    · exact h1
    · exact (hno ⟨u, hm1⟩).elim
  let ψ : normOneUnits K →* Multiplicative (ZMod 2 × ZMod 2) :=
    { toFun := fun u =>
        let p := (hε_uniq u.1).choose
        Multiplicative.ofAdd (p.1, (p.2 : ZMod 2))
      map_one' := by
        have h1 : (hε_uniq (1 : (𝓞 K)ˣ)).choose = (0, 0) :=
          ((hε_uniq 1).choose_spec.2 (0, 0) (by simp)).symm
        dsimp
        rw [h1]
        simp
      map_mul' := fun u v => by
        let pu := (hε_uniq u.1).choose
        let pv := (hε_uniq v.1).choose
        have hpu : u.1 = (-1 : (𝓞 K)ˣ) ^ pu.1.val * ε ^ pu.2 := (hε_uniq u.1).choose_spec.1
        have hpv : v.1 = (-1 : (𝓞 K)ˣ) ^ pv.1.val * ε ^ pv.2 := (hε_uniq v.1).choose_spec.1
        have hneg1_sq2 : (-1 : (𝓞 K)ˣ) ^ 2 = 1 := by ext1; simp
        have hpuv_eq :
            (u * v).1 = (-1 : (𝓞 K)ˣ) ^ (pu.1 + pv.1).val * ε ^ (pu.2 + pv.2) := by
          change u.1 * v.1 = _
          rw [hpu, hpv, zmod2_pow_eq_mul hneg1_sq2, zpow_add]
          exact mul_mul_mul_comm _ _ _ _
        have hpuv : (hε_uniq (u * v).1).choose = (pu.1 + pv.1, pu.2 + pv.2) :=
          ((hε_uniq (u * v).1).choose_spec.2 _ hpuv_eq).symm
        dsimp
        rw [hpuv]
        rw [Int.cast_add, ← ofAdd_add]
        rfl }
  have hψ_surj : Function.Surjective ψ := by
    intro z
    let ab := Multiplicative.toAdd z
    let u₀ : (𝓞 K)ˣ := (-1 : (𝓞 K)ˣ) ^ ab.1.val * ε ^ (ab.2.val : ℤ)
    refine ⟨⟨u₀, hall_norm1 u₀⟩, ?_⟩
    have hchoose : (hε_uniq u₀).choose = (ab.1, (ab.2.val : ℤ)) :=
      ((hε_uniq u₀).choose_spec.2 (ab.1, (ab.2.val : ℤ)) rfl).symm
    dsimp [ψ]
    rw [hchoose]
    dsimp
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
    change Multiplicative.ofAdd (ab.1, ab.2) = z
    simp [ab]
  have hcob_sq : ∀ v : (𝓞 K)ˣ,
      (coboundaryUnitHom K hdeg v).1 = ε ^ (2 * (hε_uniq v).choose.2) := by
    intro v
    have hv1 : Algebra.norm ℚ (algebraMap (𝓞 K) K (v : 𝓞 K)) = 1 := hall_norm1 v
    change v * (quadUnitEquiv K hdeg v)⁻¹ = _
    rw [quadUnitEquiv_of_norm_one hdeg hv1, inv_inv]
    let pv := (hε_uniq v).choose
    have hpv : v = (-1 : (𝓞 K)ˣ) ^ pv.1.val * ε ^ pv.2 := (hε_uniq v).choose_spec.1
    conv_lhs => rw [hpv]
    have hneg1_sq : ((-1 : (𝓞 K)ˣ) ^ pv.1.val) * ((-1 : (𝓞 K)ˣ) ^ pv.1.val) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]
      have : (-1 : (𝓞 K)ˣ) ^ 2 = 1 := by ext1; simp
      rw [this, one_pow]
    calc ((-1 : (𝓞 K)ˣ) ^ pv.1.val * ε ^ pv.2) * ((-1 : (𝓞 K)ˣ) ^ pv.1.val * ε ^ pv.2)
        = (((-1 : (𝓞 K)ˣ) ^ pv.1.val) * ((-1 : (𝓞 K)ˣ) ^ pv.1.val)) * (ε ^ pv.2 * ε ^ pv.2) :=
          mul_mul_mul_comm _ _ _ _
      _ = ε ^ (2 * pv.2) := by rw [hneg1_sq, one_mul, ← zpow_add, ← two_mul]
  have hψ_ker : ψ.ker = coboundaryUnitsSub K hdeg := by
    ext u
    rw [MonoidHom.mem_ker]
    change ψ u = 1 ↔ u ∈ (coboundaryUnitHom K hdeg).range
    rw [MonoidHom.mem_range]
    constructor
    · intro hker
      let pu := (hε_uniq u.1).choose
      have hpu : u.1 = (-1 : (𝓞 K)ˣ) ^ pu.1.val * ε ^ pu.2 := (hε_uniq u.1).choose_spec.1
      dsimp [ψ] at hker
      rw [← ofAdd_zero, Equiv.apply_eq_iff_eq, Prod.mk.injEq] at hker
      obtain ⟨hs0, hn0⟩ := hker
      obtain ⟨m, hm⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd pu.2 2).mp hn0
      have hm' : pu.2 = 2 * m := by simpa using hm
      have hs0' : pu.1 = 0 := hs0
      refine ⟨ε ^ m, ?_⟩
      ext1
      have hεm_choose : (hε_uniq (ε ^ m)).choose = (0, m) :=
        ((hε_uniq (ε ^ m)).choose_spec.2 (0, m) (by simp)).symm
      rw [hcob_sq (ε ^ m), hεm_choose]
      dsimp only
      rw [← hm', hpu, hs0', ZMod.val_zero, pow_zero, one_mul]
    · rintro ⟨v, rfl⟩
      let m := (hε_uniq v).choose.2
      have hchoose : (hε_uniq (coboundaryUnitHom K hdeg v).1).choose = (0, 2 * m) :=
        ((hε_uniq _).choose_spec.2 (0, 2 * m) (by rw [hcob_sq v]; simp [m])).symm
      change Multiplicative.ofAdd
        ((hε_uniq (coboundaryUnitHom K hdeg v).1).choose.1,
          (((hε_uniq (coboundaryUnitHom K hdeg v).1).choose.2 : ℤ) : ZMod 2)) = 1
      rw [hchoose]
      dsimp only
      have h2m0 : (((2 * m : ℤ) : ZMod 2)) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr ⟨m, rfl⟩
      rw [h2m0]
      rfl
  let eQuot :
      (normOneUnits K ⧸ coboundaryUnitsSub K hdeg) ≃*
        Multiplicative (ZMod 2 × ZMod 2) :=
    (QuotientGroup.congr (coboundaryUnitsSub K hdeg) ψ.ker (MulEquiv.refl _)
      (by simp [hψ_ker])).trans
      (QuotientGroup.quotientKerEquivOfSurjective ψ hψ_surj)
  rw [Nat.card_congr eQuot.toEquiv, Nat.card_eq_fintype_card, Fintype.card_multiplicative,
    Fintype.card_prod, ZMod.card 2]

end UnitCohomologyAndDirichletIndex

section ChevalleyAmbiguousClassFormula

/-- The subgroup `A_amb(K) ≤ ClassGroup (𝓞 K)` of ambiguous ideal classes (classes represented by
a Galois-invariant invertible fractional ideal). -/
def ambiguousClasses (K : Type*) [Field K] [NumberField K] (hdeg : finrank ℚ K = 2) :
    Subgroup (ClassGroup (𝓞 K)) :=
  (ambiguousIdeals K hdeg).map (ClassGroup.mk K)

/-- Every ambiguous ideal class is `2`-torsion (`c ^ 2 = 1`) in `ClassGroup (𝓞 K)`. -/
theorem ambiguousClasses_sq_eq_one {K : Type*} [Field K] [NumberField K]
    (hdeg : finrank ℚ K = 2) {c : ClassGroup (𝓞 K)} (hc : c ∈ ambiguousClasses K hdeg) :
    c ^ 2 = 1 := by
  rcases hc with ⟨I, hI, rfl⟩
  have hfix : quadClassEquiv K hdeg (ClassGroup.mk K I) = ClassGroup.mk K I := by
    rw [quadClassEquiv_mk, hI]
  rw [quadClassEquiv_eq_inv] at hfix
  calc ClassGroup.mk K I ^ 2
      = (ClassGroup.mk K I)⁻¹ * ClassGroup.mk K I := by rw [sq]; nth_rw 1 [← hfix]
    _ = 1 := inv_mul_cancel _

/-- An invertible principal fractional ideal `toPrincipalIdeal (𝓞 K) K y` equals `1` if and only if
`y` comes from an integral unit `u : (𝓞 K)ˣ`. -/
lemma toPrincipalIdeal_eq_one_iff {K : Type*} [Field K] [NumberField K] (y : Kˣ) :
    toPrincipalIdeal (𝓞 K) K y = 1 ↔
      ∃ u : (𝓞 K)ˣ, algebraMap (𝓞 K) K (u : 𝓞 K) = (y : K) := by
  rw [Units.ext_iff, coe_toPrincipalIdeal, Units.val_one]
  constructor
  · intro hspan
    have hy_mem : (y : K) ∈ (1 : FractionalIdeal (𝓞 K)⁰ K) := by
      rw [← hspan]
      exact FractionalIdeal.mem_spanSingleton_self (𝓞 K)⁰ (y : K)
    obtain ⟨r, hr⟩ := (FractionalIdeal.mem_one_iff (𝓞 K)⁰).mp hy_mem
    have hyinv_span : spanSingleton (𝓞 K)⁰ ((y⁻¹ : Kˣ) : K) = 1 := by
      rw [Units.val_inv_eq_inv_val, ← FractionalIdeal.spanSingleton_inv, hspan, inv_one]
    have hyinv_mem : ((y⁻¹ : Kˣ) : K) ∈ (1 : FractionalIdeal (𝓞 K)⁰ K) := by
      rw [← hyinv_span]
      exact FractionalIdeal.mem_spanSingleton_self (𝓞 K)⁰ ((y⁻¹ : Kˣ) : K)
    obtain ⟨s, hs⟩ := (FractionalIdeal.mem_one_iff (𝓞 K)⁰).mp hyinv_mem
    have hrs : r * s = 1 := by
      apply FaithfulSMul.algebraMap_injective (𝓞 K) K
      rw [map_mul, hr, hs, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]
    have hsr : s * r = 1 := by rw [mul_comm, hrs]
    exact ⟨⟨r, s, hrs, hsr⟩, hr⟩
  · rintro ⟨u, hu⟩
    apply le_antisymm
    · rw [FractionalIdeal.spanSingleton_le_iff_mem, FractionalIdeal.mem_one_iff]
      exact ⟨(u : 𝓞 K), hu⟩
    · intro z hz
      obtain ⟨a, rfl⟩ := (FractionalIdeal.mem_one_iff (𝓞 K)⁰).mp hz
      rw [FractionalIdeal.mem_spanSingleton]
      refine ⟨a * (u⁻¹ : (𝓞 K)ˣ), ?_⟩
      rw [Algebra.smul_def, map_mul, mul_assoc, ← hu, ← map_mul, Units.inv_mul, map_one, mul_one]

/-- Subgroup `𝒫_K^σ` of Galois-invariant principal fractional ideals inside `ambiguousIdeals K hdeg`. -/
def ambiguousPrincipalSub (K : Type*) [Field K] [NumberField K] (hdeg : finrank ℚ K = 2) :
    Subgroup (ambiguousIdeals K hdeg) :=
  ((toPrincipalIdeal (𝓞 K) K).range).subgroupOf (ambiguousIdeals K hdeg)

lemma ratPrincipalSub_le_ambiguousPrincipalSub (K : Type*) [Field K] [NumberField K]
    (hdeg : finrank ℚ K = 2) :
    (ratPrincipalIdeals K).subgroupOf (ambiguousIdeals K hdeg) ≤
      ambiguousPrincipalSub K hdeg := by
  rintro ⟨I, hI⟩ ⟨q, hq⟩
  have hq' : ratPrincipalHom K q = I := hq
  change I ∈ (toPrincipalIdeal (𝓞 K) K).range
  rw [← hq']
  exact ⟨Units.map (algebraMap ℚ K).toMonoidHom q, rfl⟩

private lemma exists_normOneUnit_of_ambiguous_gen {K : Type*} [Field K] [NumberField K]
    (hdeg : finrank ℚ K = 2) {I : ambiguousIdeals K hdeg} {x : Kˣ}
    (hx : toPrincipalIdeal (𝓞 K) K x = I.1) :
    ∃ u : normOneUnits K,
      algebraMap (𝓞 K) K (u.1 : 𝓞 K) = (x : K) / quadAut K hdeg (x : K) := by
  let σx : Kˣ := Units.map (quadAut K hdeg).toRingHom.toMonoidHom x
  have hσI : toPrincipalIdeal (𝓞 K) K σx = toPrincipalIdeal (𝓞 K) K x := by
    rw [← quadIdealEquiv_toPrincipalIdeal hdeg x, hx, I.2]
  have hquot1 : toPrincipalIdeal (𝓞 K) K (x * σx⁻¹) = 1 := by
    rw [map_mul, map_inv, hσI, mul_inv_cancel]
  obtain ⟨u, hu⟩ := (toPrincipalIdeal_eq_one_iff (x * σx⁻¹)).mp hquot1
  have hu_div : algebraMap (𝓞 K) K (u : 𝓞 K) = (x : K) / quadAut K hdeg (x : K) := by
    rw [hu, Units.val_mul, Units.val_inv_eq_inv_val, div_eq_mul_inv]
    rfl
  have hu_norm1 : u ∈ normOneUnits K := by
    change Algebra.norm ℚ (algebraMap (𝓞 K) K (u : 𝓞 K)) = 1
    rw [quadratic_hilbert90 hdeg]
    exact ⟨x, hu_div⟩
  exact ⟨⟨u, hu_norm1⟩, hu_div⟩

private lemma unitCohomology_mk_eq_of_ambiguous_gens {K : Type*} [Field K] [NumberField K]
    (hdeg : finrank ℚ K = 2) {I : ambiguousIdeals K hdeg} {x₁ x₂ : Kˣ}
    (hx₁ : toPrincipalIdeal (𝓞 K) K x₁ = I.1) (hx₂ : toPrincipalIdeal (𝓞 K) K x₂ = I.1)
    {u₁ u₂ : normOneUnits K}
    (hu₁ : algebraMap (𝓞 K) K (u₁.1 : 𝓞 K) = (x₁ : K) / quadAut K hdeg (x₁ : K))
    (hu₂ : algebraMap (𝓞 K) K (u₂.1 : 𝓞 K) = (x₂ : K) / quadAut K hdeg (x₂ : K)) :
    (QuotientGroup.mk u₁ : normOneUnits K ⧸ coboundaryUnitsSub K hdeg) =
      QuotientGroup.mk u₂ := by
  rw [QuotientGroup.eq, coboundaryUnitsSub, MonoidHom.mem_range]
  have h12 : toPrincipalIdeal (𝓞 K) K (x₁⁻¹ * x₂) = 1 := by
    rw [map_mul, map_inv, hx₁, hx₂, inv_mul_cancel]
  obtain ⟨w, hw⟩ := (toPrincipalIdeal_eq_one_iff (x₁⁻¹ * x₂)).mp h12
  have hx2_eq : (x₂ : K) = algebraMap (𝓞 K) K (w : 𝓞 K) * (x₁ : K) := by
    rw [hw, Units.val_mul, Units.val_inv_eq_inv_val]
    have hx10 : (x₁ : K) ≠ 0 := Units.ne_zero x₁
    field_simp [hx10]
  refine ⟨w, ?_⟩
  ext1
  ext1
  apply FaithfulSMul.algebraMap_injective (𝓞 K) K
  have hσx1_ne : quadAut K hdeg (x₁ : K) ≠ 0 := by
    intro h0
    have h := congrArg (quadAut K hdeg) h0
    rw [quadAut_involutive K hdeg (x₁ : K), map_zero] at h
    exact Units.ne_zero x₁ h
  have hσw_ne : quadAut K hdeg (algebraMap (𝓞 K) K (w : 𝓞 K)) ≠ 0 := by
    rw [← algebraMap_quadUnitEquiv]
    intro h0
    exact Units.ne_zero (quadUnitEquiv K hdeg w)
      (FaithfulSMul.algebraMap_injective (𝓞 K) K (h0.trans (map_zero _).symm))
  change algebraMap (𝓞 K) K (((w * (quadUnitEquiv K hdeg w)⁻¹ : (𝓞 K)ˣ)) : 𝓞 K) =
    algebraMap (𝓞 K) K (((u₁⁻¹ * u₂ : normOneUnits K).1 : (𝓞 K)ˣ) : 𝓞 K)
  have hlhs :
      algebraMap (𝓞 K) K (((w * (quadUnitEquiv K hdeg w)⁻¹ : (𝓞 K)ˣ)) : 𝓞 K) =
        algebraMap (𝓞 K) K (w : 𝓞 K) / quadAut K hdeg (algebraMap (𝓞 K) K (w : 𝓞 K)) := by
    have hinv_w :
        algebraMap (𝓞 K) K ((((quadUnitEquiv K hdeg w)⁻¹ : (𝓞 K)ˣ)) : 𝓞 K) =
          (quadAut K hdeg (algebraMap (𝓞 K) K (w : 𝓞 K)))⁻¹ := by
      apply mul_left_cancel₀ hσw_ne
      rw [mul_inv_cancel₀ hσw_ne, ← algebraMap_quadUnitEquiv, ← map_mul, ← Units.val_mul,
        mul_inv_cancel, Units.val_one, map_one]
    rw [Units.val_mul, map_mul, hinv_w, div_eq_mul_inv]
  have hu1_ne : algebraMap (𝓞 K) K (u₁.1 : 𝓞 K) ≠ 0 := by
    intro h0
    exact Units.ne_zero u₁.1
      (FaithfulSMul.algebraMap_injective (𝓞 K) K (h0.trans (map_zero _).symm))
  have hrhs :
      algebraMap (𝓞 K) K (((u₁⁻¹ * u₂ : normOneUnits K).1 : (𝓞 K)ˣ) : 𝓞 K) =
        algebraMap (𝓞 K) K (u₂.1 : 𝓞 K) / algebraMap (𝓞 K) K (u₁.1 : 𝓞 K) := by
    have hinv_u1 :
        algebraMap (𝓞 K) K (((u₁.1⁻¹ : (𝓞 K)ˣ)) : 𝓞 K) =
          (algebraMap (𝓞 K) K (u₁.1 : 𝓞 K))⁻¹ := by
      apply mul_left_cancel₀ hu1_ne
      rw [mul_inv_cancel₀ hu1_ne, ← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one,
        map_one]
    change algebraMap (𝓞 K) K ((u₁.1⁻¹ * u₂.1 : (𝓞 K)ˣ) : 𝓞 K) = _
    rw [Units.val_mul, map_mul, hinv_u1, mul_comm, div_eq_mul_inv]
  rw [hlhs, hrhs, hu₁, hu₂, hx2_eq, map_mul]
  have hx1_ne : (x₁ : K) ≠ 0 := Units.ne_zero x₁
  field_simp [hx1_ne, hσx1_ne, hσw_ne]

/-- Connecting homomorphism `𝒫_K^σ →* (𝓞_K^{×,+} / (𝓞_K^×)^{1 - σ})`. -/
def ambiguousPrincipalToUnitCohomology (K : Type*) [Field K] [NumberField K]
    (hdeg : finrank ℚ K = 2) :
    ambiguousPrincipalSub K hdeg →*
      (normOneUnits K ⧸ coboundaryUnitsSub K hdeg) where
  toFun J :=
    QuotientGroup.mk
      (exists_normOneUnit_of_ambiguous_gen hdeg J.2.choose_spec).choose
  map_one' := by
    have h1 : toPrincipalIdeal (𝓞 K) K (1 : Kˣ) = ((1 : ambiguousPrincipalSub K hdeg).1).1 :=
      map_one _
    have hu1 :
        algebraMap (𝓞 K) K (((1 : normOneUnits K).1 : (𝓞 K)ˣ) : 𝓞 K) =
          ((1 : Kˣ) : K) / quadAut K hdeg ((1 : Kˣ) : K) := by
      simp
    exact unitCohomology_mk_eq_of_ambiguous_gens hdeg
      (I := (1 : ambiguousPrincipalSub K hdeg).1)
      (1 : ambiguousPrincipalSub K hdeg).2.choose_spec h1
      (exists_normOneUnit_of_ambiguous_gen hdeg (I := (1 : ambiguousPrincipalSub K hdeg).1)
        (1 : ambiguousPrincipalSub K hdeg).2.choose_spec).choose_spec
      hu1
  map_mul' J₁ J₂ := by
    let x₁ := J₁.2.choose
    have hx₁ : toPrincipalIdeal (𝓞 K) K x₁ = J₁.1.1 := J₁.2.choose_spec
    let u₁ := (exists_normOneUnit_of_ambiguous_gen hdeg hx₁).choose
    have hu₁ : algebraMap (𝓞 K) K (u₁.1 : 𝓞 K) = (x₁ : K) / quadAut K hdeg (x₁ : K) :=
      (exists_normOneUnit_of_ambiguous_gen hdeg hx₁).choose_spec
    let x₂ := J₂.2.choose
    have hx₂ : toPrincipalIdeal (𝓞 K) K x₂ = J₂.1.1 := J₂.2.choose_spec
    let u₂ := (exists_normOneUnit_of_ambiguous_gen hdeg hx₂).choose
    have hu₂ : algebraMap (𝓞 K) K (u₂.1 : 𝓞 K) = (x₂ : K) / quadAut K hdeg (x₂ : K) :=
      (exists_normOneUnit_of_ambiguous_gen hdeg hx₂).choose_spec
    have hx12 : toPrincipalIdeal (𝓞 K) K (x₁ * x₂) = (J₁ * J₂).1.1 := by
      rw [map_mul, hx₁, hx₂]; rfl
    have hu12 :
        algebraMap (𝓞 K) K (((u₁ * u₂ : normOneUnits K).1 : (𝓞 K)ˣ) : 𝓞 K) =
          ((x₁ * x₂ : Kˣ) : K) / quadAut K hdeg ((x₁ * x₂ : Kˣ) : K) := by
      change algebraMap (𝓞 K) K ((u₁.1 * u₂.1 : (𝓞 K)ˣ) : 𝓞 K) = _
      rw [Units.val_mul, map_mul, hu₁, hu₂, Units.val_mul, map_mul, div_mul_div_comm]
    have heq :=
      unitCohomology_mk_eq_of_ambiguous_gens hdeg (I := (J₁ * J₂).1)
        (J₁ * J₂).2.choose_spec hx12
        (exists_normOneUnit_of_ambiguous_gen hdeg (I := (J₁ * J₂).1)
          (J₁ * J₂).2.choose_spec).choose_spec hu12
    exact heq.trans (QuotientGroup.mk_mul _ u₁ u₂)

lemma ambiguousPrincipalToUnitCohomology_surjective (K : Type*) [Field K] [NumberField K]
    (hdeg : finrank ℚ K = 2) :
    Function.Surjective (ambiguousPrincipalToUnitCohomology K hdeg) := by
  intro q
  refine QuotientGroup.induction_on q fun u => ?_
  obtain ⟨γ, hγ⟩ := (quadratic_hilbert90 hdeg (algebraMap (𝓞 K) K (u.1 : 𝓞 K))).mp u.2
  let I₀ : (FractionalIdeal (𝓞 K)⁰ K)ˣ := toPrincipalIdeal (𝓞 K) K γ
  have hI₀_amb : I₀ ∈ ambiguousIdeals K hdeg := by
    change quadIdealEquiv K hdeg (toPrincipalIdeal (𝓞 K) K γ) = toPrincipalIdeal (𝓞 K) K γ
    rw [quadIdealEquiv_toPrincipalIdeal]
    symm
    rw [← mul_inv_eq_one, ← map_inv, ← map_mul, toPrincipalIdeal_eq_one_iff]
    refine ⟨u.1, ?_⟩
    rw [hγ, div_eq_mul_inv, Units.val_mul, Units.val_inv_eq_inv_val]
    rfl
  let J : ambiguousPrincipalSub K hdeg := ⟨⟨I₀, hI₀_amb⟩, ⟨γ, rfl⟩⟩
  refine ⟨J, ?_⟩
  exact unitCohomology_mk_eq_of_ambiguous_gens hdeg (I := J.1) J.2.choose_spec
    (rfl : toPrincipalIdeal (𝓞 K) K γ = J.1.1)
    (exists_normOneUnit_of_ambiguous_gen hdeg (I := J.1) J.2.choose_spec).choose_spec hγ

lemma ker_ambiguousPrincipalToUnitCohomology (K : Type*) [Field K] [NumberField K]
    (hdeg : finrank ℚ K = 2) :
    (ambiguousPrincipalToUnitCohomology K hdeg).ker =
      ((ratPrincipalIdeals K).subgroupOf (ambiguousIdeals K hdeg)).subgroupOf
        (ambiguousPrincipalSub K hdeg) := by
  ext J
  rw [MonoidHom.mem_ker]
  let x := J.2.choose
  have hx : toPrincipalIdeal (𝓞 K) K x = J.1.1 := J.2.choose_spec
  let u := (exists_normOneUnit_of_ambiguous_gen hdeg hx).choose
  have hu : algebraMap (𝓞 K) K (u.1 : 𝓞 K) = (x : K) / quadAut K hdeg (x : K) :=
    (exists_normOneUnit_of_ambiguous_gen hdeg hx).choose_spec
  change (QuotientGroup.mk u : normOneUnits K ⧸ coboundaryUnitsSub K hdeg) = 1 ↔
    J.1.1 ∈ ratPrincipalIdeals K
  rw [QuotientGroup.eq_one_iff, coboundaryUnitsSub, MonoidHom.mem_range]
  constructor
  · rintro ⟨v, hv⟩
    have hv_eq :
        algebraMap (𝓞 K) K (((v * (quadUnitEquiv K hdeg v)⁻¹ : (𝓞 K)ˣ)) : 𝓞 K) =
          algebraMap (𝓞 K) K (u.1 : 𝓞 K) :=
      congrArg (fun w : normOneUnits K => algebraMap (𝓞 K) K (w.1 : 𝓞 K)) hv
    have hσv_ne : quadAut K hdeg (algebraMap (𝓞 K) K (v : 𝓞 K)) ≠ 0 := by
      rw [← algebraMap_quadUnitEquiv]
      intro h0
      exact Units.ne_zero (quadUnitEquiv K hdeg v)
        (FaithfulSMul.algebraMap_injective (𝓞 K) K (h0.trans (map_zero _).symm))
    have hv_div :
        algebraMap (𝓞 K) K (((v * (quadUnitEquiv K hdeg v)⁻¹ : (𝓞 K)ˣ)) : 𝓞 K) =
          algebraMap (𝓞 K) K (v : 𝓞 K) / quadAut K hdeg (algebraMap (𝓞 K) K (v : 𝓞 K)) := by
      have hinv :
          algebraMap (𝓞 K) K ((((quadUnitEquiv K hdeg v)⁻¹ : (𝓞 K)ˣ)) : 𝓞 K) =
            (quadAut K hdeg (algebraMap (𝓞 K) K (v : 𝓞 K)))⁻¹ := by
        apply mul_left_cancel₀ hσv_ne
        rw [mul_inv_cancel₀ hσv_ne, ← algebraMap_quadUnitEquiv, ← map_mul, ← Units.val_mul,
          mul_inv_cancel, Units.val_one, map_one]
      rw [Units.val_mul, map_mul, hinv, div_eq_mul_inv]
    rw [hv_div, hu] at hv_eq
    let vK : Kˣ := Units.map (algebraMap (𝓞 K) K).toMonoidHom v
    let y : Kˣ := vK⁻¹ * x
    have hy_fix : quadAut K hdeg (y : K) = (y : K) := by
      have hσx_ne : quadAut K hdeg (x : K) ≠ 0 := by
        intro h0
        have h := congrArg (quadAut K hdeg) h0
        rw [quadAut_involutive K hdeg (x : K), map_zero] at h
        exact Units.ne_zero x h
      have hvK_ne : (vK : K) ≠ 0 := Units.ne_zero vK
      have hσvK_ne : quadAut K hdeg (vK : K) ≠ 0 := hσv_ne
      have hv_eq' : (vK : K) / quadAut K hdeg (vK : K) = (x : K) / quadAut K hdeg (x : K) :=
        hv_eq
      rw [div_eq_div_iff hσvK_ne hσx_ne] at hv_eq'
      dsimp [y]
      rw [Units.val_inv_eq_inv_val, map_mul, map_inv₀]
      field_simp [hvK_ne, hσvK_ne]
      linear_combination hv_eq'
    obtain ⟨q₀, hq₀⟩ := (quadAut_fixed_iff hdeg (y : K)).mp hy_fix
    have hq₀_ne : q₀ ≠ 0 := by
      intro h0
      rw [h0, map_zero] at hq₀
      exact Units.ne_zero y hq₀.symm
    let q : ℚˣ := Units.mk0 q₀ hq₀_ne
    refine ⟨q, ?_⟩
    have hy_eq_q : Units.map (algebraMap ℚ K).toMonoidHom q = y := by
      ext1; exact hq₀
    change toPrincipalIdeal (𝓞 K) K (Units.map (algebraMap ℚ K).toMonoidHom q) = J.1.1
    rw [hy_eq_q, ← hx]
    dsimp [y]
    rw [map_mul]
    have hvK1 : toPrincipalIdeal (𝓞 K) K vK⁻¹ = 1 := by
      rw [map_inv, inv_eq_one, toPrincipalIdeal_eq_one_iff]
      exact ⟨v, rfl⟩
    rw [hvK1, one_mul]
  · rintro ⟨q, hq⟩
    have hxq : toPrincipalIdeal (𝓞 K) K (Units.map (algebraMap ℚ K).toMonoidHom q) = J.1.1 := hq
    have hu_rat :
        algebraMap (𝓞 K) K (((1 : normOneUnits K).1 : (𝓞 K)ˣ) : 𝓞 K) =
          ((Units.map (algebraMap ℚ K).toMonoidHom q : Kˣ) : K) /
            quadAut K hdeg ((Units.map (algebraMap ℚ K).toMonoidHom q : Kˣ) : K) := by
      have hqK_ne : algebraMap ℚ K (q : ℚ) ≠ 0 :=
        Units.ne_zero (Units.map (algebraMap ℚ K).toMonoidHom q)
      change (1 : K) = algebraMap ℚ K (q : ℚ) / quadAut K hdeg (algebraMap ℚ K (q : ℚ))
      rw [AlgEquiv.commutes, div_self hqK_ne]
    have hmk_eq :=
      unitCohomology_mk_eq_of_ambiguous_gens hdeg (I := J.1) hx hxq hu hu_rat
    rw [← MonoidHom.mem_range, ← coboundaryUnitsSub, ← QuotientGroup.eq_one_iff,
      hmk_eq, QuotientGroup.mk_one]

/-- Canonical isomorphism `(𝒫_K^σ / ℐ_ℚ) ≃* (𝓞_K^{×,+} / (𝓞_K^×)^{1 - σ})`. -/
def ambiguousPrincipalModRatEquivUnitCohomology (K : Type*) [Field K] [NumberField K]
    (hdeg : finrank ℚ K = 2) :
    (ambiguousPrincipalSub K hdeg ⧸
      ((ratPrincipalIdeals K).subgroupOf (ambiguousIdeals K hdeg)).subgroupOf
        (ambiguousPrincipalSub K hdeg)) ≃*
      (normOneUnits K ⧸ coboundaryUnitsSub K hdeg) :=
  (QuotientGroup.congr
      (((ratPrincipalIdeals K).subgroupOf (ambiguousIdeals K hdeg)).subgroupOf
        (ambiguousPrincipalSub K hdeg))
      (ambiguousPrincipalToUnitCohomology K hdeg).ker
      (MulEquiv.refl _)
      (by simp [ker_ambiguousPrincipalToUnitCohomology])).trans
    (QuotientGroup.quotientKerEquivOfSurjective
      (ambiguousPrincipalToUnitCohomology K hdeg)
      (ambiguousPrincipalToUnitCohomology_surjective K hdeg))

/-- **Fundamental Chevalley Product Identity for Quadratic Number Fields**:
`Nat.card A_amb(K) * Nat.card (𝓞_K^{×,+} / (𝓞_K^×)^{1 - σ}) = 2 ^ ω(|discr K|)`. -/
theorem card_ambiguousClasses_mul_unitCohomology (K : Type*) [Field K] [NumberField K]
    (hdeg : finrank ℚ K = 2) :
    Nat.card (ambiguousClasses K hdeg) *
      Nat.card (normOneUnits K ⧸ coboundaryUnitsSub K hdeg) =
      2 ^ (discr K).natAbs.primeFactors.card := by
  let H_rat : Subgroup (ambiguousIdeals K hdeg) :=
    (ratPrincipalIdeals K).subgroupOf (ambiguousIdeals K hdeg)
  let H_prin : Subgroup (ambiguousIdeals K hdeg) := ambiguousPrincipalSub K hdeg
  have hle : H_rat ≤ H_prin := ratPrincipalSub_le_ambiguousPrincipalSub K hdeg
  -- Subgroup.relIndex_mul_index: (H_rat.relIndex H_prin) * H_prin.index = H_rat.index
  have hlagrange : H_rat.relIndex H_prin * H_prin.index = H_rat.index :=
    Subgroup.relIndex_mul_index hle
  -- 1. H_rat.index = 2 ^ ω(|discr K|)
  have hidx_rat : H_rat.index = 2 ^ (discr K).natAbs.primeFactors.card := by
    rw [Subgroup.index_eq_card]
    exact card_ambiguousIdeals_quotient_ratPrincipal K hdeg
  -- 2. H_rat.relIndex H_prin = Nat.card (normOneUnits K ⧸ coboundaryUnitsSub K hdeg)
  have hrel_eq :
      H_rat.relIndex H_prin = Nat.card (normOneUnits K ⧸ coboundaryUnitsSub K hdeg) := by
    change (H_rat.subgroupOf H_prin).index = _
    rw [Subgroup.index_eq_card]
    exact Nat.card_congr (ambiguousPrincipalModRatEquivUnitCohomology K hdeg).toEquiv
  -- 3. H_prin.index = Nat.card (ambiguousClasses K hdeg)
  let mkRestricted : ambiguousIdeals K hdeg →* ClassGroup (𝓞 K) :=
    (ClassGroup.mk K).comp (ambiguousIdeals K hdeg).subtype
  have hker_mk : mkRestricted.ker = H_prin := by
    ext ⟨I, hI⟩
    rw [MonoidHom.mem_ker]
    change ClassGroup.mk K I = 1 ↔ I ∈ (toPrincipalIdeal (𝓞 K) K).range
    rw [ClassGroup.mk_eq_one_iff, mem_principal_ideals_iff]
    constructor
    · intro hprin
      obtain ⟨x, hx⟩ := @Submodule.IsPrincipal.principal _ _ _ _ _ _ hprin
      refine ⟨x, ?_⟩
      apply Subtype.coe_injective
      simp [hx, coe_spanSingleton]
    · rintro ⟨x, hx⟩
      refine ⟨⟨x, ?_⟩⟩
      rw [← hx, coe_spanSingleton]
  have hrange_mk : mkRestricted.range = ambiguousClasses K hdeg := by
    ext c
    simp [mkRestricted, ambiguousClasses]
  have hidx_prin : H_prin.index = Nat.card (ambiguousClasses K hdeg) := by
    rw [Subgroup.index_eq_card, ← hker_mk]
    let eRange :
        (ambiguousIdeals K hdeg ⧸ mkRestricted.ker) ≃* ambiguousClasses K hdeg :=
      (QuotientGroup.quotientKerEquivRange mkRestricted).trans
        (MulEquiv.subgroupCongr hrange_mk)
    exact Nat.card_congr eRange.toEquiv
  rw [← hidx_prin, ← hrel_eq, mul_comm, hlagrange, hidx_rat]

/-- Every quadratic number field discriminant has at least one prime divisor (`1 ≤ ω(|discr K|)`). -/
lemma one_le_quadratic_discr_omega (K : Type*) [Field K] [NumberField K]
    (hdeg : finrank ℚ K = 2) :
    1 ≤ (discr K).natAbs.primeFactors.card := by
  have hgt2 : (2 : ℤ) < |discr K| := NumberField.abs_discr_gt_two (by omega)
  have hnat_gt2 : 2 < (discr K).natAbs := by
    have : ((discr K).natAbs : ℤ) = |discr K| := Int.natCast_natAbs (discr K)
    omega
  obtain ⟨p, hp_prime, hp_dvd⟩ := Nat.exists_prime_and_dvd (by omega : (discr K).natAbs ≠ 1)
  have hp_mem : p ∈ (discr K).natAbs.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hp_prime, hp_dvd, by omega⟩
  exact Finset.card_pos.mpr ⟨p, hp_mem⟩

/-- **Chevalley's Exact Ambiguous Class Number Formula for Quadratic Fields**:
- If `discr K < 0` or `∃ u : (𝓞 K)ˣ, Algebra.norm ℚ u = -1`, then
  `Nat.card (ambiguousClasses K hdeg) = 2 ^ (ω(|discr K|) - 1)`.
- If `0 < discr K` and no integral unit has norm `-1`, then `2 ≤ ω(|discr K|)` and
  `Nat.card (ambiguousClasses K hdeg) = 2 ^ (ω(|discr K|) - 2)`. -/
theorem card_ambiguousClasses_exact (K : Type*) [Field K] [NumberField K]
    (hdeg : finrank ℚ K = 2) :
    ((discr K < 0 ∨ ∃ u : (𝓞 K)ˣ, Algebra.norm ℚ (algebraMap (𝓞 K) K (u : 𝓞 K)) = -1) →
      Nat.card (ambiguousClasses K hdeg) =
        2 ^ ((discr K).natAbs.primeFactors.card - 1)) ∧
    ((0 < discr K ∧ ¬ ∃ u : (𝓞 K)ˣ, Algebra.norm ℚ (algebraMap (𝓞 K) K (u : 𝓞 K)) = -1) →
      2 ≤ (discr K).natAbs.primeFactors.card ∧
        Nat.card (ambiguousClasses K hdeg) =
          2 ^ ((discr K).natAbs.primeFactors.card - 2)) := by
  have hprod := card_ambiguousClasses_mul_unitCohomology K hdeg
  have homega1 := one_le_quadratic_discr_omega K hdeg
  constructor
  · intro hcase
    have hunit2 : Nat.card (normOneUnits K ⧸ coboundaryUnitsSub K hdeg) = 2 := by
      rcases hcase with hneg | hex
      · exact card_unitCohomology_of_discr_neg hdeg hneg
      · rcases lt_trichotomy (discr K) 0 with hneg | h0 | hpos
        · exact card_unitCohomology_of_discr_neg hdeg hneg
        · exact (NumberField.discr_ne_zero K h0).elim
        · exact card_unitCohomology_of_discr_pos_exists_neg_one hdeg hpos hex
    rw [hunit2] at hprod
    have hpow :
        2 ^ (discr K).natAbs.primeFactors.card =
          2 ^ ((discr K).natAbs.primeFactors.card - 1) * 2 := by
      conv_lhs =>
        rw [show (discr K).natAbs.primeFactors.card =
          ((discr K).natAbs.primeFactors.card - 1) + 1 by omega, pow_succ]
    rw [hpow] at hprod
    exact Nat.eq_of_mul_eq_mul_right (by decide : 0 < 2) hprod
  · rintro ⟨hpos, hno⟩
    have hunit4 : Nat.card (normOneUnits K ⧸ coboundaryUnitsSub K hdeg) = 4 :=
      card_unitCohomology_of_discr_pos_no_neg_one hdeg hpos hno
    rw [hunit4] at hprod
    have hamb_pos : 0 < Nat.card (ambiguousClasses K hdeg) := by
      have : Finite (ClassGroup (𝓞 K)) := inferInstance
      exact Nat.card_pos
    have hge4 : 4 ≤ 2 ^ (discr K).natAbs.primeFactors.card := by
      rw [← hprod]
      nlinarith
    have homega2 : 2 ≤ (discr K).natAbs.primeFactors.card := by
      by_contra hlt2
      have h1 : (discr K).natAbs.primeFactors.card = 1 := by omega
      rw [h1] at hge4
      norm_num at hge4
    refine ⟨homega2, ?_⟩
    have hpow4 :
        2 ^ (discr K).natAbs.primeFactors.card =
          2 ^ ((discr K).natAbs.primeFactors.card - 2) * 4 := by
      conv_lhs =>
        rw [show (discr K).natAbs.primeFactors.card =
          ((discr K).natAbs.primeFactors.card - 2) + 2 by omega, pow_add]
      norm_num
    rw [hpow4] at hprod
    exact Nat.eq_of_mul_eq_mul_right (by decide : 0 < 4) hprod

/-- **Dirichlet–Legendre Negative Pell Unit Theorem**:
every real quadratic number field `K` (`0 < discr K`) whose discriminant has a single prime divisor
(`(discr K).natAbs.primeFactors.card = 1`, i.e. `ℚ(√2)` and `ℚ(√p)` for every prime `p ≡ 1 (mod 4)`)
admits an integral unit `u : (𝓞 K)ˣ` of norm `Algebra.norm ℚ u = -1`. -/
theorem exists_unit_norm_neg_one_of_discr_pos_omega_eq_one {K : Type*} [Field K] [NumberField K]
    (hdeg : finrank ℚ K = 2) (hpos : 0 < discr K)
    (homega : (discr K).natAbs.primeFactors.card = 1) :
    ∃ u : (𝓞 K)ˣ, Algebra.norm ℚ (algebraMap (𝓞 K) K (u : 𝓞 K)) = -1 := by
  by_contra hno
  have homega2 := ((card_ambiguousClasses_exact K hdeg).2 ⟨hpos, hno⟩).1
  omega

end ChevalleyAmbiguousClassFormula

end

end TruthMines.QuadraticClassGroupGenusTorsion
