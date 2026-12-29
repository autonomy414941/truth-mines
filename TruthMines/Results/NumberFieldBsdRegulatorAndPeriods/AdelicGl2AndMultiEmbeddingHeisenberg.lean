module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.TateCurve.ShortModel
public import TruthMines.Results.NumberFieldBsdRegulatorAndPeriods.NumberFieldCoverAndPeriodFrame
public import TruthMines.Core.NumberTheory.Arith.Local.ModCyc
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.Data.Nat.Choose.Dvd
import TruthMines.Core.NumberTheory.Transcendence.Drive.Closure

/-!
# `SL₂(ℤ_ℓ)` Transfer and Lifts, Galois-Orbit Free `ℤ`-Bases, and 4-Tuple Period–Regulator Algebraic Independence

Completes the arithmetic-Galois and motivic period-independence core over arbitrary number fields
`K` of arbitrary signature `(r₁, r₂)`:

1. **Section 1 (`NonSolvableSl2TransferAndPadicLift`)**:
   Embeds any number field `K` into a Galois closure `L : IntermediateField ℚ ℂ` containing `I`,
   transfers full `SL(2, ZMod ℓ)` from `derivedSeries GQ 1` to `GK L` for all primes
   `ℓ > max [L : ℚ] 5` via `[L : ℚ]`-th transvection powers and the 4-transvection generation of
   `SL(2, 𝔽_ℓ)`, and lifts all of `SL(2, ℤ_[ℓ])` into `GK L` via the three square-zero generators
   `N₁, N₂, N₃` of `sl₂(𝔽_ℓ)`.
2. **Section 2 (`GaloisOrbitFreeBasisAndBashmakovSahNF`)**:
   Establishes Northcott finiteness of `E(L)_tors`, extracts a finite `ℤ`-basis `B_pts` of the
   torsion-free Galois-orbit submodule spanned by all conjugates `(galAutOfEmb L σ)(Q i)` via
   `Module.basisOfFiniteTypeTorsionFree`, proves Northcott mod-`ℓ` linear independence in
   `E(L) / ℓ E(L)`, and performs Bashmakov–Sah Kummer isolation on `B_pts a₀` simultaneously with
   `SL(2, ℤ_[ℓ])` unipotent/torus period lifts in `GK L`.
3. **Section 3 (`FourTuplePeriodRegulatorIndependenceShort`)**:
   Proves `Transcendental ℚ Real.pi` and the 4-tuple algebraic independence
   `AlgebraicIndependent ℚ ![realPeriod E, complexPeriod E, Real.pi, numberFieldBsdRegulator E_L P₀]`
   across arbitrary number fields via 4-step `LoopD.DQual.assembled` decoupling.
-/

@[expose] public section

noncomputable section

open Filter Topology Complex Matrix WeierstrassCurve WeierstrassCurve.Affine NumberField
open TruthMines.Core.NumberTheory.Transcendence
open TruthMines.Core.NumberTheory.Transcendence.Curves
open TruthMines.Results.MultiplicativeBsdRegulator
open TruthMines.Results.UniversalBsdRegulatorAndPeriods (realPeriod)
open scoped Topology Matrix BigOperators MatrixGroups

open TruthMines.Core.NumberTheory.EllipticArithmetic.TateCurve

namespace TruthMines.Results.NumberFieldBsdRegulatorAndPeriods

/-! ## Section 1: Non-Solvable `SL₂(𝔽_ℓ)` Transfer and `SL₂(ℤ_ℓ)` Nilpotent-Power Lift Into `GK L` -/

section NonSolvableSl2TransferAndPadicLift

/-- Embed any number field `K` (`[Field K] [NumberField K]`) into a Galois subfield
`L : IntermediateField ℚ ℂ` (`[NumberField L] [IsGalois ℚ L]`) containing `Complex.I`. -/
theorem exists_galois_closure_with_I (K : Type*) [Field K] [NumberField K] :
    ∃ (L : IntermediateField ℚ ℂ) (_ : NumberField L) (_ : IsGalois ℚ L),
      I ∈ L ∧ Nonempty (K →ₐ[ℚ] L) := by
  obtain ⟨σ_K⟩ : Nonempty (K →+* ℂ) := NumberField.Embeddings.instNonemptyRingHom K ℂ
  let φ_K : K →ₐ[ℚ] ℂ := σ_K.toRatAlgHom
  let e_K : K ≃ₐ[ℚ] φ_K.fieldRange := AlgEquiv.ofInjectiveField φ_K
  let _ : NumberField φ_K.fieldRange :=
    NumberField.of_ringEquiv K φ_K.fieldRange e_K.toRingEquiv
  let K₀ : IntermediateField ℚ ℂ := φ_K.fieldRange ⊔ K_gauss
  obtain ⟨L, hL_nf, hL_gal, hK₀_le, _⟩ :=
    exists_galois_GK_subset K₀ (s := Set.univ) Filter.univ_mem
  let _ : NumberField L := hL_nf
  have hI_L : I ∈ L := hK₀_le ((le_sup_right : K_gauss ≤ K₀) I_mem_K_gauss)
  let ι_KL : K →ₐ[ℚ] L :=
    (IntermediateField.inclusion (le_sup_left.trans hK₀_le)).comp e_K.toAlgHom
  exact ⟨L, hL_nf, hL_gal, hI_L, ⟨ι_KL⟩⟩

private def sl2Upper {R : Type*} [CommRing R] (x : R) : SL(2, R) :=
  ⟨!![1, x; 0, 1], by rw [Matrix.det_fin_two]; simp⟩

private def sl2Lower {R : Type*} [CommRing R] (y : R) : SL(2, R) :=
  ⟨!![1, 0; y, 1], by rw [Matrix.det_fin_two]; simp⟩

private theorem sl2Upper_add {R : Type*} [CommRing R] (x₁ x₂ : R) :
    sl2Upper x₁ * sl2Upper x₂ = sl2Upper (x₁ + x₂) := by
  apply Subtype.ext
  rw [Matrix.SpecialLinearGroup.coe_mul]
  refine Matrix.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;>
    simp [sl2Upper, Matrix.mul_apply, Fin.sum_univ_two, add_comm]

private theorem sl2Lower_add {R : Type*} [CommRing R] (y₁ y₂ : R) :
    sl2Lower y₁ * sl2Lower y₂ = sl2Lower (y₁ + y₂) := by
  apply Subtype.ext
  rw [Matrix.SpecialLinearGroup.coe_mul]
  refine Matrix.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;>
    simp [sl2Lower, Matrix.mul_apply, Fin.sum_univ_two]

private theorem sl2Upper_pow {R : Type*} [CommRing R] (x : R) :
    ∀ d : ℕ, (sl2Upper x) ^ d = sl2Upper ((d : R) * x)
  | 0 => by
    apply Subtype.ext
    rw [pow_zero, Matrix.SpecialLinearGroup.coe_one]
    refine Matrix.ext fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;> simp [sl2Upper]
  | d + 1 => by
    rw [pow_succ, sl2Upper_pow x d, sl2Upper_add]
    congr 1; push_cast; ring

private theorem sl2Lower_pow {R : Type*} [CommRing R] (y : R) :
    ∀ d : ℕ, (sl2Lower y) ^ d = sl2Lower ((d : R) * y)
  | 0 => by
    apply Subtype.ext
    rw [pow_zero, Matrix.SpecialLinearGroup.coe_one]
    refine Matrix.ext fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;> simp [sl2Lower]
  | d + 1 => by
    rw [pow_succ, sl2Lower_pow y d, sl2Lower_add]
    congr 1; push_cast; ring

/-- Every `s ∈ SL(2, F)` over a field `F` factors into at most 4 upper/lower transvections. -/
private theorem sl2_eq_prod_transvections {F : Type*} [Field F]
    {H : Subgroup SL(2, F)}
    (hU : ∀ x : F, sl2Upper x ∈ H)
    (hL : ∀ y : F, sl2Lower y ∈ H)
    (s : SL(2, F)) :
    s ∈ H := by
  have hcase_c : ∀ t : SL(2, F), t.1 1 0 ≠ 0 → t ∈ H := by
    intro t hc_ne
    set a := t.1 0 0
    set b := t.1 0 1
    set c := t.1 1 0
    set e := t.1 1 1
    have hdet : a * e - b * c = 1 := by
      have hd := t.2
      rw [Matrix.det_fin_two] at hd
      exact hd
    have hfac : t = sl2Upper ((a - 1) * c⁻¹) * sl2Lower c * sl2Upper ((e - 1) * c⁻¹) := by
      apply Subtype.ext
      rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul]
      refine Matrix.ext fun i j ↦ ?_
      fin_cases i <;> fin_cases j
      · change a = _
        simp [sl2Upper, sl2Lower, Matrix.mul_apply, Fin.sum_univ_two]
        field_simp [hc_ne]; ring
      · change b = _
        simp [sl2Upper, sl2Lower, Matrix.mul_apply, Fin.sum_univ_two]
        have hae : a * e - 1 = b * c := by linear_combination hdet
        field_simp [hc_ne]
        linear_combination -hae
      · change c = _
        simp [sl2Upper, sl2Lower, Matrix.mul_apply, Fin.sum_univ_two]
      · change e = _
        simp [sl2Upper, sl2Lower, Matrix.mul_apply, Fin.sum_univ_two]
        field_simp [hc_ne]; ring
    rw [hfac]
    exact H.mul_mem (H.mul_mem (hU _) (hL _)) (hU _)
  by_cases hc : s.1 1 0 ≠ 0
  · exact hcase_c s hc
  · push Not at hc
    have hdet : s.1 0 0 * s.1 1 1 - s.1 0 1 * s.1 1 0 = 1 := by
      have hd := s.2; rw [Matrix.det_fin_two] at hd; exact hd
    rw [hc, mul_zero, sub_zero] at hdet
    have he_ne : s.1 1 1 ≠ 0 := right_ne_zero_of_mul_eq_one hdet
    let s' : SL(2, F) := s * sl2Lower 1
    have hs'_c : s'.1 1 0 ≠ 0 := by
      change (s.1 * (sl2Lower (1 : F)).1) 1 0 ≠ 0
      simp [sl2Lower, Matrix.mul_apply, Fin.sum_univ_two, hc, he_ne]
    have hs_eq : s = s' * sl2Lower (-1) := by
      dsimp [s']
      rw [mul_assoc, sl2Lower_add]
      have h0 : sl2Lower ((1 : F) + -1) = 1 := by
        rw [add_neg_cancel]
        apply Subtype.ext
        rw [Matrix.SpecialLinearGroup.coe_one]
        refine Matrix.ext fun i j ↦ ?_
        fin_cases i <;> fin_cases j <;> simp [sl2Lower]
      rw [h0, mul_one]
    rw [hs_eq]
    exact H.mul_mem (hcase_c s' hs'_c) (hL (-1))

/-- **Non-Solvable `SL(2, ZMod ℓ)` Transfer Into `GK L` for All Primes `ℓ > [L : ℚ]`**:
For *any* Galois number field `L : IntermediateField ℚ ℂ` (even non-solvable, e.g. `A₅` or `S_n`),
if `ℓ > Module.finrank ℚ L` is prime and `SL(2, ZMod ℓ)` is realized on `GQ`, then full
`SL(2, ZMod ℓ)` is realized inside `GK L`. -/
theorem sl2_transfer_to_GK_of_finrank_lt
    (L : IntermediateField ℚ ℂ) [NumberField L] [IsGalois ℚ L]
    {W : WeierstrassCurve ℚ} [W.IsElliptic]
    {ℓ : ℕ} [hℓ : Fact ℓ.Prime] [NeZero ℓ] (hℓ_gt : Module.finrank ℚ L < ℓ)
    (Ψ_p : (Fin 2 → ZMod ℓ) ≃+
      torsionAddSubgroup (Affine.baseChange W.toAffine qbar) ℓ)
    (hΨ_gq : ∀ s : SL(2, ZMod ℓ), ∃ σ : GQ, galoisTorsionRep Ψ_p σ = sl2ToGL s) :
    ∀ s : SL(2, ZMod ℓ), ∃ σ ∈ GK L, galoisTorsionRep Ψ_p σ = sl2ToGL s := by
  let d : ℕ := Fintype.card Gal(L/ℚ)
  have hd_eq : d = Module.finrank ℚ L := by
    dsimp [d]
    rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank ℚ L]
  have hd_pos : 0 < d := hd_eq ▸ Module.finrank_pos
  have hd_lt : d < ℓ := hd_eq ▸ hℓ_gt
  have hd_ne0 : (d : ZMod ℓ) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt hd_pos hd_lt
  have hpow_GK : ∀ σ : GQ, σ ^ d ∈ GK L := by
    intro σ
    rw [← ker_restrictK L, MonoidHom.mem_ker, map_pow]
    exact pow_card_eq_one
  let H_img : Subgroup SL(2, ZMod ℓ) :=
    { carrier := {s | ∃ σ ∈ GK L, galoisTorsionRep Ψ_p σ = sl2ToGL s}
      one_mem' := ⟨1, (GK L).one_mem, by rw [map_one, map_one]⟩
      mul_mem' := by
        rintro s₁ s₂ ⟨σ₁, hσ₁, h1⟩ ⟨σ₂, hσ₂, h2⟩
        exact ⟨σ₁ * σ₂, (GK L).mul_mem hσ₁ hσ₂, by rw [map_mul, map_mul, h1, h2]⟩
      inv_mem' := by
        rintro s ⟨σ, hσ, h1⟩
        exact ⟨σ⁻¹, (GK L).inv_mem hσ, by rw [map_inv, map_inv, h1]⟩ }
  refine sl2_eq_prod_transvections (H := H_img) (fun x ↦ ?_) (fun y ↦ ?_)
  · obtain ⟨σ, hσ⟩ := hΨ_gq (sl2Upper ((d : ZMod ℓ)⁻¹ * x))
    refine ⟨σ ^ d, hpow_GK σ, ?_⟩
    rw [map_pow, hσ, ← map_pow, sl2Upper_pow, ← mul_assoc, mul_inv_cancel₀ hd_ne0, one_mul]
  · obtain ⟨σ, hσ⟩ := hΨ_gq (sl2Lower ((d : ZMod ℓ)⁻¹ * y))
    refine ⟨σ ^ d, hpow_GK σ, ?_⟩
    rw [map_pow, hσ, ← map_pow, sl2Lower_pow, ← mul_assoc, mul_inv_cancel₀ hd_ne0, one_mul]

/-- In `SL(2, ZMod ℓ)` (`5 ≤ ℓ`), every element lies in the subgroup generated by single commutators
of `SL(2, ZMod ℓ)`. -/
private theorem sl2_mem_commutator_subgroup {ℓ : ℕ} [Fact ℓ.Prime] (hℓ_ge5 : 5 ≤ ℓ)
    {G : Type*} [Group G] (f : G →* Matrix.GeneralLinearGroup (Fin 2) (ZMod ℓ))
    (hsurj : ∀ s : SL(2, ZMod ℓ), ∃ g : G, f g = sl2ToGL s)
    {K_sub : Subgroup G}
    (hcomm : ∀ g₁ g₂ : G, g₁ * g₂ * g₁⁻¹ * g₂⁻¹ ∈ K_sub) :
    ∀ s : SL(2, ZMod ℓ), ∃ g ∈ K_sub, f g = sl2ToGL s := by
  have h2_ne0 : (2 : ZMod ℓ) ≠ 0 := by
    change ((2 : ℕ) : ZMod ℓ) ≠ 0
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  have h3_ne0 : (3 : ZMod ℓ) ≠ 0 := by
    change ((3 : ℕ) : ZMod ℓ) ≠ 0
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  let t2 : SL(2, ZMod ℓ) := ⟨!![(2 : ZMod ℓ), 0; 0, (2 : ZMod ℓ)⁻¹], by
    rw [Matrix.det_fin_two]; simp [mul_inv_cancel₀ h2_ne0]⟩
  let t2_inv : SL(2, ZMod ℓ) := ⟨!![(2 : ZMod ℓ)⁻¹, 0; 0, (2 : ZMod ℓ)], by
    rw [Matrix.det_fin_two]; simp [inv_mul_cancel₀ h2_ne0]⟩
  have ht2_mul : t2 * t2_inv = 1 := by
    apply Subtype.ext
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_one]
    refine Matrix.ext fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;>
      simp [t2, t2_inv, Matrix.mul_apply, Fin.sum_univ_two, mul_inv_cancel₀ h2_ne0,
        inv_mul_cancel₀ h2_ne0]
  have ht2_inv_eq : t2⁻¹ = t2_inv := inv_eq_of_mul_eq_one_right ht2_mul
  let H_img : Subgroup SL(2, ZMod ℓ) :=
    { carrier := {s | ∃ g ∈ K_sub, f g = sl2ToGL s}
      one_mem' := ⟨1, K_sub.one_mem, by rw [map_one, map_one]⟩
      mul_mem' := by
        rintro s₁ s₂ ⟨g₁, hg₁, h1⟩ ⟨g₂, hg₂, h2⟩
        exact ⟨g₁ * g₂, K_sub.mul_mem hg₁ hg₂, by rw [map_mul, map_mul, h1, h2]⟩
      inv_mem' := by
        rintro s ⟨g, hg, h1⟩
        exact ⟨g⁻¹, K_sub.inv_mem hg, by rw [map_inv, map_inv, h1]⟩ }
  refine sl2_eq_prod_transvections (H := H_img) (fun x ↦ ?_) (fun y ↦ ?_)
  · set u := (3 : ZMod ℓ)⁻¹ * x
    obtain ⟨g₁, hg₁⟩ := hsurj t2
    obtain ⟨g₂, hg₂⟩ := hsurj (sl2Upper u)
    refine ⟨g₁ * g₂ * g₁⁻¹ * g₂⁻¹, hcomm g₁ g₂, ?_⟩
    rw [map_mul, map_mul, map_mul, map_inv, map_inv, hg₁, hg₂,
      ← map_inv, ← map_inv, ← map_mul, ← map_mul, ← map_mul]
    refine congrArg sl2ToGL ?_
    have hu_inv : (sl2Upper u)⁻¹ = sl2Upper (-u) := by
      apply inv_eq_of_mul_eq_one_right
      rw [sl2Upper_add, add_neg_cancel]
      apply Subtype.ext
      rw [Matrix.SpecialLinearGroup.coe_one]
      refine Matrix.ext fun i j ↦ ?_
      fin_cases i <;> fin_cases j <;> simp [sl2Upper]
    rw [ht2_inv_eq, hu_inv]
    apply Subtype.ext
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
      Matrix.SpecialLinearGroup.coe_mul]
    refine Matrix.ext fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;>
      simp [t2, t2_inv, sl2Upper, Matrix.mul_apply, Fin.sum_univ_two,
        mul_inv_cancel₀ h2_ne0, inv_mul_cancel₀ h2_ne0]
    have h4 : -(u : ZMod ℓ) + 2 * u * 2 = (3 : ZMod ℓ) * u := by ring
    rw [h4]; dsimp [u]; rw [← mul_assoc, mul_inv_cancel₀ h3_ne0, one_mul]
  · set v := (3 : ZMod ℓ)⁻¹ * y
    obtain ⟨g₁, hg₁⟩ := hsurj t2_inv
    obtain ⟨g₂, hg₂⟩ := hsurj (sl2Lower v)
    refine ⟨g₁ * g₂ * g₁⁻¹ * g₂⁻¹, hcomm g₁ g₂, ?_⟩
    rw [map_mul, map_mul, map_mul, map_inv, map_inv, hg₁, hg₂,
      ← map_inv, ← map_inv, ← map_mul, ← map_mul, ← map_mul]
    refine congrArg sl2ToGL ?_
    have ht2inv_inv : t2_inv⁻¹ = t2 := inv_eq_of_mul_eq_one_left ht2_mul
    have hv_inv : (sl2Lower v)⁻¹ = sl2Lower (-v) := by
      apply inv_eq_of_mul_eq_one_right
      rw [sl2Lower_add, add_neg_cancel]
      apply Subtype.ext
      rw [Matrix.SpecialLinearGroup.coe_one]
      refine Matrix.ext fun i j ↦ ?_
      fin_cases i <;> fin_cases j <;> simp [sl2Lower]
    rw [ht2inv_inv, hv_inv]
    apply Subtype.ext
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
      Matrix.SpecialLinearGroup.coe_mul]
    refine Matrix.ext fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;>
      simp [t2, t2_inv, sl2Lower, Matrix.mul_apply, Fin.sum_univ_two,
        mul_inv_cancel₀ h2_ne0, inv_mul_cancel₀ h2_ne0]
    have h4 : 2 * (v : ZMod ℓ) * 2 + -v = (3 : ZMod ℓ) * v := by ring
    rw [h4]; dsimp [v]; rw [← mul_assoc, mul_inv_cancel₀ h3_ne0, one_mul]

private theorem toZModEllLvl_eq_zero_iff_dvd (ℓ : ℕ) [Fact ℓ.Prime] (n : ℕ) (z : ℤ_[ℓ]) :
    toZModEllLvl ℓ n z = 0 ↔ (ℓ : ℤ_[ℓ]) ^ (n + 1) ∣ z := by
  have heqv : toZModEllLvl ℓ n z = 0 ↔ PadicInt.toZModPow (n + 1) z = 0 := by
    constructor
    · intro h0
      let ψ : ZMod (ellLvl ℓ n) →+* ZMod (ℓ ^ (n + 1)) :=
        ZMod.castHom (dvd_of_eq (ellLvl_eq_pow ℓ n).symm) (ZMod (ℓ ^ (n + 1)))
      have hc := congrArg ψ h0
      simpa [toZModEllLvl, ψ] using hc
    · intro h0
      unfold toZModEllLvl
      simp [h0]
  rw [heqv, ← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton]

private def matCongr (ℓ : ℕ) [Fact ℓ.Prime] (k : ℕ)
    (A B : Matrix (Fin 2) (Fin 2) ℤ_[ℓ]) : Prop :=
  ∃ W : Matrix (Fin 2) (Fin 2) ℤ_[ℓ], A - B = ((ℓ : ℤ_[ℓ]) ^ k) • W

private theorem matCongr_iff_map_toZModEllLvl (ℓ : ℕ) [Fact ℓ.Prime] (n : ℕ)
    (A B : Matrix (Fin 2) (Fin 2) ℤ_[ℓ]) :
    matCongr ℓ (n + 1) A B ↔
      A.map (toZModEllLvl ℓ n) = B.map (toZModEllLvl ℓ n) := by
  constructor
  · rintro ⟨W, hW⟩
    ext i j
    have hij := congrFun (congrFun hW i) j
    rw [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at hij
    have hdvd : (ℓ : ℤ_[ℓ]) ^ (n + 1) ∣ A i j - B i j := ⟨W i j, hij⟩
    have h0 := (toZModEllLvl_eq_zero_iff_dvd ℓ n (A i j - B i j)).mpr hdvd
    rw [map_sub, sub_eq_zero] at h0
    simpa using h0
  · intro hmap
    have hdvd : ∀ i j : Fin 2, ∃ w : ℤ_[ℓ], A i j - B i j = (ℓ : ℤ_[ℓ]) ^ (n + 1) * w := by
      intro i j
      apply (toZModEllLvl_eq_zero_iff_dvd ℓ n (A i j - B i j)).mp
      rw [map_sub, sub_eq_zero]
      exact congrFun (congrFun hmap i) j
    choose W hW using fun p : Fin 2 × Fin 2 ↦ hdvd p.1 p.2
    refine ⟨Matrix.of fun i j ↦ W (i, j), ?_⟩
    refine Matrix.ext fun i j ↦ ?_
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
    exact hW (i, j)

private theorem matCongr_pow_ell_step {ℓ : ℕ} [hℓ : Fact ℓ.Prime] (hℓ_ge5 : 5 ≤ ℓ)
    {N : Matrix (Fin 2) (Fin 2) ℤ_[ℓ]} (hN2 : N * N = 0) :
    ∀ (k : ℕ) {B : Matrix (Fin 2) (Fin 2) ℤ_[ℓ]},
      matCongr ℓ (k + 1) B (1 + ((ℓ : ℤ_[ℓ]) ^ k) • N) →
      matCongr ℓ (k + 2) (B ^ ℓ) (1 + ((ℓ : ℤ_[ℓ]) ^ (k + 1)) • N) := by
  intro k B ⟨W₀, hW₀⟩
  have hℓ_prime : ℓ.Prime := hℓ.out
  let X : Matrix (Fin 2) (Fin 2) ℤ_[ℓ] := N + (ℓ : ℤ_[ℓ]) • W₀
  have hB_eq : B = ((ℓ : ℤ_[ℓ]) ^ k) • X + 1 := by
    have hsub : B = (1 + ((ℓ : ℤ_[ℓ]) ^ k) • N) + ((ℓ : ℤ_[ℓ]) ^ (k + 1)) • W₀ :=
      eq_add_of_sub_eq' hW₀
    rw [hsub]
    dsimp [X]
    rw [smul_add, smul_smul, ← pow_succ]
    abel
  let U : Matrix (Fin 2) (Fin 2) ℤ_[ℓ] := ((ℓ : ℤ_[ℓ]) ^ k) • X
  have hcomm : Commute U 1 := Commute.one_right U
  have hbinom := hcomm.add_pow ℓ
  have hsplit : Finset.range (ℓ + 1) =
      insert 0 (insert 1 (Finset.Icc 2 ℓ)) := by
    ext j
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  have h0_not : (0 : ℕ) ∉ insert 1 (Finset.Icc 2 ℓ) := by simp
  have h1_not : (1 : ℕ) ∉ Finset.Icc 2 ℓ := by simp
  have hnat_mat : ∀ m : ℕ,
      (m : Matrix (Fin 2) (Fin 2) ℤ_[ℓ]) = (m : ℤ_[ℓ]) • (1 : Matrix (Fin 2) (Fin 2) ℤ_[ℓ]) := by
    intro m; induction m with
    | zero => simp
    | succ m ihm => rw [Nat.cast_succ, ihm, Nat.cast_succ, add_smul, one_smul]
  rw [hB_eq, hbinom, hsplit, Finset.sum_insert h0_not, Finset.sum_insert h1_not]
  simp only [pow_zero, one_pow, mul_one, Nat.choose_zero_right, Nat.cast_one,
    pow_one, Nat.choose_one_right]
  have hterm1 : U * (ℓ : Matrix (Fin 2) (Fin 2) ℤ_[ℓ]) =
      ((ℓ : ℤ_[ℓ]) ^ (k + 1)) • N + ((ℓ : ℤ_[ℓ]) ^ (k + 2)) • W₀ := by
    rw [hnat_mat ℓ, Matrix.mul_smul, mul_one]
    dsimp [U, X]
    rw [smul_smul, mul_comm (ℓ : ℤ_[ℓ]), ← pow_succ, smul_add, smul_smul, ← pow_succ]
  have hhigher : ∀ j ∈ Finset.Icc 2 ℓ,
      ∃ Z : Matrix (Fin 2) (Fin 2) ℤ_[ℓ],
        (U ^ j) * (Nat.choose ℓ j : Matrix (Fin 2) (Fin 2) ℤ_[ℓ]) =
          ((ℓ : ℤ_[ℓ]) ^ (k + 2)) • Z := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    rw [hnat_mat (Nat.choose ℓ j), Matrix.mul_smul, mul_one]
    have hU_pow : U ^ j = ((ℓ : ℤ_[ℓ]) ^ (k * j)) • (X ^ j) := by
      dsimp [U]; rw [smul_pow, pow_mul]
    rw [hU_pow, smul_smul]
    cases k with
    | zero =>
      simp only [zero_mul, pow_zero, mul_one, zero_add]
      have hX2 : ∃ Y : Matrix (Fin 2) (Fin 2) ℤ_[ℓ], X ^ 2 = (ℓ : ℤ_[ℓ]) • Y := by
        refine ⟨N * W₀ + W₀ * N + (ℓ : ℤ_[ℓ]) • (W₀ * W₀), ?_⟩
        dsimp [X]
        rw [sq, add_mul, mul_add, mul_add, hN2, zero_add, Matrix.mul_smul,
          Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, ← smul_add, ← smul_add]
        abel_nf
      obtain ⟨Y, hY⟩ := hX2
      by_cases hj4 : 4 ≤ j
      · obtain ⟨m, rfl⟩ : ∃ m, j = 4 + m := ⟨j - 4, by omega⟩
        have hX4m : X ^ (4 + m) = ((ℓ : ℤ_[ℓ]) ^ 2) • (Y * Y * X ^ m) := by
          rw [pow_add, show (4 : ℕ) = 2 + 2 from rfl, pow_add, hY,
            Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← sq, Matrix.smul_mul]
        rw [hX4m, smul_smul]
        exact ⟨(Nat.choose ℓ (4 + m) : ℤ_[ℓ]) • (Y * Y * X ^ m),
          by rw [smul_smul, mul_comm]⟩
      · have hj_lt : j < ℓ := by omega
        obtain ⟨c_nat, hc_nat⟩ := Nat.Prime.dvd_choose_self hℓ_prime (by omega : j ≠ 0) hj_lt
        obtain ⟨m, rfl⟩ : ∃ m, j = 2 + m := ⟨j - 2, by omega⟩
        have hX2m : X ^ (2 + m) = (ℓ : ℤ_[ℓ]) • (Y * X ^ m) := by
          rw [pow_add, hY, Matrix.smul_mul]
        rw [hc_nat, Nat.cast_mul, hX2m, smul_smul]
        have hmul_sq : (ℓ : ℤ_[ℓ]) * (c_nat : ℤ_[ℓ]) * (ℓ : ℤ_[ℓ]) =
            (ℓ : ℤ_[ℓ]) ^ 2 * (c_nat : ℤ_[ℓ]) := by ring
        rw [hmul_sq]
        exact ⟨(c_nat : ℤ_[ℓ]) • (Y * X ^ m), by rw [smul_smul]⟩
    | succ k' =>
      by_cases hj_lt : j < ℓ
      · obtain ⟨c_nat, hc_nat⟩ := Nat.Prime.dvd_choose_self hℓ_prime (by omega : j ≠ 0) hj_lt
        have hle : k' + 1 + 1 ≤ (k' + 1) * j := by nlinarith [hj.1]
        obtain ⟨d_exp, hd_exp⟩ : ∃ d_exp, (k' + 1) * j = (k' + 2) + d_exp :=
          ⟨(k' + 1) * j - (k' + 2), by omega⟩
        rw [hc_nat, Nat.cast_mul, hd_exp, pow_add]
        have hmul_c : (ℓ : ℤ_[ℓ]) * (c_nat : ℤ_[ℓ]) *
            ((ℓ : ℤ_[ℓ]) ^ (k' + 2) * (ℓ : ℤ_[ℓ]) ^ d_exp) =
            (ℓ : ℤ_[ℓ]) ^ (k' + 1 + 2) * ((c_nat : ℤ_[ℓ]) * (ℓ : ℤ_[ℓ]) ^ d_exp) := by
          rw [pow_succ ((ℓ : ℤ_[ℓ])) (k' + 2)]; ring
        rw [hmul_c]
        exact ⟨((c_nat : ℤ_[ℓ]) * (ℓ : ℤ_[ℓ]) ^ d_exp) • (X ^ j), by rw [smul_smul]⟩
      · have hj_eq : j = ℓ := by omega
        rw [hj_eq]
        have hle : k' + 1 + 2 ≤ (k' + 1) * ℓ := by nlinarith [hℓ_ge5]
        obtain ⟨d_exp, hd_exp⟩ : ∃ d_exp, (k' + 1) * ℓ = (k' + 1 + 2) + d_exp :=
          ⟨(k' + 1) * ℓ - (k' + 1 + 2), by omega⟩
        rw [Nat.choose_self, Nat.cast_one, one_mul, hd_exp, pow_add]
        exact ⟨((ℓ : ℤ_[ℓ]) ^ d_exp) • (X ^ ℓ), by rw [smul_smul]⟩
  choose ZFn hZFn using fun j : {x // x ∈ Finset.Icc 2 ℓ} ↦ hhigher j.1 j.2
  have hsum_eq : (∑ j ∈ Finset.Icc 2 ℓ,
      (U ^ j) * (Nat.choose ℓ j : Matrix (Fin 2) (Fin 2) ℤ_[ℓ])) =
      ((ℓ : ℤ_[ℓ]) ^ (k + 2)) • (∑ j : {x // x ∈ Finset.Icc 2 ℓ}, ZFn j) := by
    rw [Finset.smul_sum, ← Finset.sum_attach (Finset.Icc 2 ℓ)]
    refine Finset.sum_congr rfl fun j _ ↦ hZFn j
  rw [hterm1, hsum_eq]
  refine ⟨W₀ + ∑ j : {x // x ∈ Finset.Icc 2 ℓ}, ZFn j, ?_⟩
  rw [smul_add]; abel

set_option maxHeartbeats 1600000 in
/-- **Full `SL(2, ℤ_[ℓ])` Lift Into `GK L` on Any `EllipticPeriodFrameNF` (`5 ≤ ℓ`)**:
Given mod-`ℓ` `SL(2, ZMod ℓ)` realization on `Ψ_an 0` over `GK L`, every `2 × 2` `ℓ`-adic matrix
`S_target : Matrix (Fin 2) (Fin 2) ℤ_[ℓ]` with `S_target.det = 1` is realized as the upper-left
`2 × 2` block of `EF₀.GHom hI_L ℓ σ` for some `σ ∈ GK L` (with `EF₀.GHom hI_L ℓ σ 2 2 = 1`). -/
theorem exists_sl2_padic_lifts_in_GK
    {L : IntermediateField ℚ ℂ} [NumberField L] (hI_L : I ∈ L)
    {A B : ℤ} [(shortWeierstrassCurve (A : ℚ) (B : ℚ)).IsElliptic]
    {ω₁ : ℝ} {hω₁ : 0 < ω₁} {τ : UpperHalfPlane}
    {hA_τ : scaleLam ω₁ ^ 4 * tateShortA (cexp (2 * Real.pi * I * (τ : ℂ))) = (A : ℂ)}
    {hB_τ : scaleLam ω₁ ^ 6 * tateShortB (cexp (2 * Real.pi * I * (τ : ℂ))) = (B : ℂ)}
    {S₀ : (shortWeierstrassCurve (A : L) (B : L)).toAffine.Point}
    {D₀ : AnalyticPointDataNF L A B hω₁ τ hA_τ hB_τ S₀}
    (EF₀ : EllipticPeriodFrameNF D₀)
    {ℓ : ℕ} [hℓ : Fact ℓ.Prime] [NeZero ℓ] (hℓ_ge5 : 5 ≤ ℓ)
    (Ψ_an : ∀ n : ℕ,
      (Fin 2 → ZMod (ellLvl ℓ n)) ≃+
        torsionAddSubgroup
          (Affine.baseChange (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine qbar)
          (ellLvl ℓ n))
    (hΨ_hom : ∀ n : ℕ, (Ψ_an n).toAddMonoidHom = D₀.torsionHom (ellLvl ℓ n))
    (hΨ_an0_sl2 : ∀ s : SL(2, ZMod ℓ), ∃ σ ∈ GK L, galoisTorsionRep (Ψ_an 0) σ = sl2ToGL s)
    (S_target : Matrix (Fin 2) (Fin 2) ℤ_[ℓ])
    (hS_det : S_target.det = 1) :
    ∃ σ : GK L,
      (∀ b c : Fin 2, EF₀.GHom hI_L ℓ σ ⟨b.1, by omega⟩ ⟨c.1, by omega⟩ = S_target b c) ∧
      EF₀.GHom hI_L ℓ σ 2 2 = 1 := by
  classical
  -- Upper-left `2 × 2` monoid homomorphism `ρPadic : GK L →* Matrix (Fin 2) (Fin 2) ℤ_[ℓ]`:
  let ρFn (σ : GK L) : Matrix (Fin 2) (Fin 2) ℤ_[ℓ] :=
    Matrix.of fun b c ↦ EF₀.GHom hI_L ℓ σ ⟨b.1, by omega⟩ ⟨c.1, by omega⟩
  have hρ_one : ρFn 1 = 1 := by
    refine Matrix.ext fun b c ↦ ?_
    dsimp only [ρFn, Matrix.of_apply]
    rw [map_one]
    fin_cases b <;> fin_cases c <;> rfl
  have hρ_mul : ∀ σ₁ σ₂ : GK L, ρFn (σ₁ * σ₂) = ρFn σ₁ * ρFn σ₂ := by
    intro σ₁ σ₂
    obtain ⟨_, h02_1, h12_1, _, _, _⟩ := EF₀.GHom_upperLeft_and_det hI_L ℓ Ψ_an hΨ_hom σ₁
    obtain ⟨_, _, _, h3_2, _, _⟩ := EF₀.GHom_upperLeft_and_det hI_L ℓ Ψ_an hΨ_hom σ₂
    have h30_2 : EF₀.GHom hI_L ℓ σ₂ 3 0 = 0 := h3_2 0
    have h31_2 : EF₀.GHom hI_L ℓ σ₂ 3 1 = 0 := h3_2 1
    refine Matrix.ext fun b c ↦ ?_
    dsimp only [ρFn, Matrix.of_apply]
    rw [map_mul, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_two]
    dsimp only [Matrix.of_apply]
    rcases b with ⟨_ | _ | b', hb⟩ <;> try omega
    all_goals
      rcases c with ⟨_ | _ | c', hc⟩ <;> try omega
    · change EF₀.GHom hI_L ℓ σ₁ 0 0 * EF₀.GHom hI_L ℓ σ₂ 0 0 +
          EF₀.GHom hI_L ℓ σ₁ 0 1 * EF₀.GHom hI_L ℓ σ₂ 1 0 +
          EF₀.GHom hI_L ℓ σ₁ 0 2 * EF₀.GHom hI_L ℓ σ₂ 2 0 +
          EF₀.GHom hI_L ℓ σ₁ 0 3 * EF₀.GHom hI_L ℓ σ₂ 3 0 =
        EF₀.GHom hI_L ℓ σ₁ 0 0 * EF₀.GHom hI_L ℓ σ₂ 0 0 +
          EF₀.GHom hI_L ℓ σ₁ 0 1 * EF₀.GHom hI_L ℓ σ₂ 1 0
      rw [h02_1, h30_2]; ring
    · change EF₀.GHom hI_L ℓ σ₁ 0 0 * EF₀.GHom hI_L ℓ σ₂ 0 1 +
          EF₀.GHom hI_L ℓ σ₁ 0 1 * EF₀.GHom hI_L ℓ σ₂ 1 1 +
          EF₀.GHom hI_L ℓ σ₁ 0 2 * EF₀.GHom hI_L ℓ σ₂ 2 1 +
          EF₀.GHom hI_L ℓ σ₁ 0 3 * EF₀.GHom hI_L ℓ σ₂ 3 1 =
        EF₀.GHom hI_L ℓ σ₁ 0 0 * EF₀.GHom hI_L ℓ σ₂ 0 1 +
          EF₀.GHom hI_L ℓ σ₁ 0 1 * EF₀.GHom hI_L ℓ σ₂ 1 1
      rw [h02_1, h31_2]; ring
    · change EF₀.GHom hI_L ℓ σ₁ 1 0 * EF₀.GHom hI_L ℓ σ₂ 0 0 +
          EF₀.GHom hI_L ℓ σ₁ 1 1 * EF₀.GHom hI_L ℓ σ₂ 1 0 +
          EF₀.GHom hI_L ℓ σ₁ 1 2 * EF₀.GHom hI_L ℓ σ₂ 2 0 +
          EF₀.GHom hI_L ℓ σ₁ 1 3 * EF₀.GHom hI_L ℓ σ₂ 3 0 =
        EF₀.GHom hI_L ℓ σ₁ 1 0 * EF₀.GHom hI_L ℓ σ₂ 0 0 +
          EF₀.GHom hI_L ℓ σ₁ 1 1 * EF₀.GHom hI_L ℓ σ₂ 1 0
      rw [h12_1, h30_2]; ring
    · change EF₀.GHom hI_L ℓ σ₁ 1 0 * EF₀.GHom hI_L ℓ σ₂ 0 1 +
          EF₀.GHom hI_L ℓ σ₁ 1 1 * EF₀.GHom hI_L ℓ σ₂ 1 1 +
          EF₀.GHom hI_L ℓ σ₁ 1 2 * EF₀.GHom hI_L ℓ σ₂ 2 1 +
          EF₀.GHom hI_L ℓ σ₁ 1 3 * EF₀.GHom hI_L ℓ σ₂ 3 1 =
        EF₀.GHom hI_L ℓ σ₁ 1 0 * EF₀.GHom hI_L ℓ σ₂ 0 1 +
          EF₀.GHom hI_L ℓ σ₁ 1 1 * EF₀.GHom hI_L ℓ σ₂ 1 1
      rw [h12_1, h31_2]; ring
  let ρPadic : GK L →* Matrix (Fin 2) (Fin 2) ℤ_[ℓ] :=
    { toFun := ρFn, map_one' := hρ_one, map_mul' := hρ_mul }
  have hρ_mod : ∀ (n : ℕ) (σ : GK L),
      (ρPadic σ).map (toZModEllLvl ℓ n) = (galoisTorsionRep (Ψ_an n) (σ : GQ)).val := by
    intro n σ
    obtain ⟨hUL, _, _, _, _, _⟩ := EF₀.GHom_upperLeft_and_det hI_L ℓ Ψ_an hΨ_hom σ
    ext b c
    exact hUL n b c
  have hρ_det_mul : ∀ σ₁ σ₂ : GK L, (ρPadic (σ₁ * σ₂)).det = (ρPadic σ₁).det * (ρPadic σ₂).det :=
    fun σ₁ σ₂ ↦ by rw [map_mul, Matrix.det_mul]
  let G_det1 : Subgroup (GK L) :=
    { carrier := {σ | (ρPadic σ).det = 1}
      one_mem' := by change (ρPadic 1).det = 1; rw [map_one, Matrix.det_one]
      mul_mem' := by
        intro σ₁ σ₂ h1 h2
        change (ρPadic (σ₁ * σ₂)).det = 1
        rw [hρ_det_mul, h1, h2, mul_one]
      inv_mem' := by
        intro σ h1
        change (ρPadic σ⁻¹).det = 1
        have hm := hρ_det_mul σ σ⁻¹
        rw [mul_inv_cancel, map_one, Matrix.det_one, h1, one_mul] at hm
        exact hm.symm }
  have hcomm_det1 : ∀ g₁ g₂ : GK L, g₁ * g₂ * g₁⁻¹ * g₂⁻¹ ∈ G_det1 := by
    intro g₁ g₂
    change (ρPadic (g₁ * g₂ * g₁⁻¹ * g₂⁻¹)).det = 1
    have h1 : (ρPadic g₁).det * (ρPadic g₁⁻¹).det = 1 := by
      rw [← hρ_det_mul, mul_inv_cancel, map_one, Matrix.det_one]
    have h2 : (ρPadic g₂).det * (ρPadic g₂⁻¹).det = 1 := by
      rw [← hρ_det_mul, mul_inv_cancel, map_one, Matrix.det_one]
    rw [hρ_det_mul, hρ_det_mul, hρ_det_mul]
    calc (ρPadic g₁).det * (ρPadic g₂).det * (ρPadic g₁⁻¹).det * (ρPadic g₂⁻¹).det
        = ((ρPadic g₁).det * (ρPadic g₁⁻¹).det) * ((ρPadic g₂).det * (ρPadic g₂⁻¹).det) := by ring
      _ = 1 := by rw [h1, h2, one_mul]
  -- Level-0 `SL(2, ZMod ℓ)` realization inside `G_det1`:
  have hG_det1_mod0 : ∀ s : SL(2, ZMod ℓ),
      ∃ σ ∈ G_det1, (ρPadic σ).map (toZModEllLvl ℓ 0) = s.1 := by
    intro s
    have hsurj_GK : ∀ t : SL(2, ZMod ℓ),
        ∃ g : GK L, ((galoisTorsionRep (Ψ_an 0)).comp (GK L).subtype) g = sl2ToGL t := by
      intro t
      obtain ⟨σ, hσ_mem, hσ⟩ := hΨ_an0_sl2 t
      exact ⟨⟨σ, hσ_mem⟩, hσ⟩
    obtain ⟨g, hg_mem, hg_eq⟩ := sl2_mem_commutator_subgroup hℓ_ge5
      ((galoisTorsionRep (Ψ_an 0)).comp (GK L).subtype) hsurj_GK hcomm_det1 s
    refine ⟨g, hg_mem, ?_⟩
    rw [hρ_mod 0 g]
    exact congrArg Units.val hg_eq
  -- Three square-zero `sl₂` generators in `Matrix (Fin 2) (Fin 2) ℤ_[ℓ]`:
  let N1 : Matrix (Fin 2) (Fin 2) ℤ_[ℓ] := !![0, 1; 0, 0]
  let N2 : Matrix (Fin 2) (Fin 2) ℤ_[ℓ] := !![0, 0; 1, 0]
  let N3 : Matrix (Fin 2) (Fin 2) ℤ_[ℓ] := !![-1, 1; -1, 1]
  have hN1_sq : N1 * N1 = 0 := by
    refine Matrix.ext fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;> simp [N1, Matrix.mul_apply, Fin.sum_univ_two]
  have hN2_sq : N2 * N2 = 0 := by
    refine Matrix.ext fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;> simp [N2, Matrix.mul_apply, Fin.sum_univ_two]
  have hN3_sq : N3 * N3 = 0 := by
    refine Matrix.ext fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;> simp [N3, Matrix.mul_apply, Fin.sum_univ_two]
  have hex_nilp_lift : ∀ N : Matrix (Fin 2) (Fin 2) ℤ_[ℓ],
      N * N = 0 → ((1 + N).map (toZModEllLvl ℓ 0)).det = 1 →
      ∀ k : ℕ, ∃ h ∈ G_det1, matCongr ℓ (k + 1) (ρPadic h) (1 + ((ℓ : ℤ_[ℓ]) ^ k) • N) := by
    intro N hN_sq hdet_mod k
    induction k with
    | zero =>
      obtain ⟨h, hh_mem, hh_eq⟩ := hG_det1_mod0 ⟨(1 + N).map (toZModEllLvl ℓ 0), hdet_mod⟩
      refine ⟨h, hh_mem, (matCongr_iff_map_toZModEllLvl ℓ 0 _ _).mpr ?_⟩
      simpa using hh_eq
    | succ k ih =>
      obtain ⟨h, hh_mem, hh_cong⟩ := ih
      refine ⟨h ^ ℓ, G_det1.pow_mem hh_mem ℓ, ?_⟩
      rw [map_pow]
      exact matCongr_pow_ell_step hℓ_ge5 hN_sq k hh_cong
  have hN1_det : ((1 + N1).map (toZModEllLvl ℓ 0)).det = 1 := by
    rw [Matrix.det_fin_two]; simp [N1]
  have hN2_det : ((1 + N2).map (toZModEllLvl ℓ 0)).det = 1 := by
    rw [Matrix.det_fin_two]; simp [N2]
  have hN3_det : ((1 + N3).map (toZModEllLvl ℓ 0)).det = 1 := by
    rw [Matrix.det_fin_two]; simp [N3]
  -- Inductive approximation of `S_target` (`S_target.det = 1`) at every level `n : ℕ`:
  have happrox_all : ∀ n : ℕ,
      ∃ σ ∈ G_det1, (ρPadic σ).map (toZModEllLvl ℓ n) = S_target.map (toZModEllLvl ℓ n) := by
    intro n
    induction n with
    | zero =>
      have hS0_det : (S_target.map (toZModEllLvl ℓ 0)).det = 1 := by
        rw [Matrix.det_fin_two]
        simp only [Matrix.map_apply, ← map_mul, ← map_sub, ← Matrix.det_fin_two, hS_det, map_one]
      exact hG_det1_mod0 ⟨S_target.map (toZModEllLvl ℓ 0), hS0_det⟩
    | succ n ih =>
      obtain ⟨σ₀, hσ₀_mem, hσ₀_eq⟩ := ih
      obtain ⟨W_A, hW_A⟩ := (matCongr_iff_map_toZModEllLvl ℓ n S_target (ρPadic σ₀)).mpr hσ₀_eq.symm
      let P₀ := ρPadic σ₀
      have hP₀_det : P₀.det = 1 := hσ₀_mem
      let P₀_adj : Matrix (Fin 2) (Fin 2) ℤ_[ℓ] := !![P₀ 1 1, -P₀ 0 1; -P₀ 1 0, P₀ 0 0]
      have hP₀_mul_adj : P₀ * P₀_adj = 1 := by
        have hd : P₀ 0 0 * P₀ 1 1 - P₀ 0 1 * P₀ 1 0 = 1 := by
          rw [← Matrix.det_fin_two]; exact hP₀_det
        refine Matrix.ext fun i j ↦ ?_
        fin_cases i <;> fin_cases j <;>
          simp [P₀_adj, Matrix.mul_apply, Fin.sum_univ_two]
        · linear_combination hd
        · ring
        · ring
        · linear_combination hd
      have hadj_mul_P₀ : P₀_adj * P₀ = 1 := by
        have hd : P₀ 0 0 * P₀ 1 1 - P₀ 0 1 * P₀ 1 0 = 1 := by
          rw [← Matrix.det_fin_two]; exact hP₀_det
        refine Matrix.ext fun i j ↦ ?_
        fin_cases i <;> fin_cases j <;>
          simp [P₀_adj, Matrix.mul_apply, Fin.sum_univ_two]
        · linear_combination hd
        · ring
        · ring
        · linear_combination hd
      let A_mat : Matrix (Fin 2) (Fin 2) ℤ_[ℓ] := P₀_adj * W_A
      have hS_decomp : S_target = P₀ * (1 + ((ℓ : ℤ_[ℓ]) ^ (n + 1)) • A_mat) := by
        have hS_add : S_target = P₀ + ((ℓ : ℤ_[ℓ]) ^ (n + 1)) • W_A := eq_add_of_sub_eq' hW_A
        dsimp [A_mat]
        rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, ← Matrix.mul_assoc,
          hP₀_mul_adj, Matrix.one_mul, ← hS_add]
      have htr_zero : toZModEllLvl ℓ 0 (A_mat 0 0 + A_mat 1 1) = 0 := by
        have hdet1 : (1 + ((ℓ : ℤ_[ℓ]) ^ (n + 1)) • A_mat).det = 1 := by
          have hd := congrArg Matrix.det hS_decomp
          rw [hS_det, Matrix.det_mul, hP₀_det, one_mul] at hd
          exact hd.symm
        rw [Matrix.det_fin_two] at hdet1
        simp only [Matrix.add_apply, Matrix.one_apply_eq, Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
          Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0), zero_add, Matrix.smul_apply,
          smul_eq_mul] at hdet1
        have hlin : (ℓ : ℤ_[ℓ]) ^ (n + 1) *
            ((A_mat 0 0 + A_mat 1 1) +
              (ℓ : ℤ_[ℓ]) ^ (n + 1) * (A_mat 0 0 * A_mat 1 1 - A_mat 0 1 * A_mat 1 0)) = 0 := by
          linear_combination hdet1
        have hℓ_prime : ℓ.Prime := hℓ.out
        have hℓ_ne0 : (ℓ : ℤ_[ℓ]) ^ (n + 1) ≠ 0 :=
          pow_ne_zero (n + 1) (Nat.cast_ne_zero.mpr hℓ_prime.ne_zero)
        have hsum0 := (mul_eq_zero.mp hlin).resolve_left hℓ_ne0
        have hdvd : (ℓ : ℤ_[ℓ]) ^ 1 ∣ A_mat 0 0 + A_mat 1 1 := by
          refine ⟨-((ℓ : ℤ_[ℓ]) ^ n * (A_mat 0 0 * A_mat 1 1 - A_mat 0 1 * A_mat 1 0)), ?_⟩
          rw [pow_one]
          have hp : (ℓ : ℤ_[ℓ]) ^ (n + 1) = (ℓ : ℤ_[ℓ]) * (ℓ : ℤ_[ℓ]) ^ n := pow_succ' _ n
          rw [hp] at hsum0
          linear_combination hsum0
        exact (toZModEllLvl_eq_zero_iff_dvd ℓ 0 _).mpr hdvd
      let e3 : ℕ := (toZModEllLvl ℓ 0 (-A_mat 0 0)).val
      let e1 : ℕ := (toZModEllLvl ℓ 0 (A_mat 0 1 + A_mat 0 0)).val
      let e2 : ℕ := (toZModEllLvl ℓ 0 (A_mat 1 0 - A_mat 0 0)).val
      obtain ⟨h1, hh1_mem, hh1_cong⟩ := hex_nilp_lift N1 hN1_sq hN1_det (n + 1)
      obtain ⟨h2, hh2_mem, hh2_cong⟩ := hex_nilp_lift N2 hN2_sq hN2_det (n + 1)
      obtain ⟨h3, hh3_mem, hh3_cong⟩ := hex_nilp_lift N3 hN3_sq hN3_det (n + 1)
      let σ₁ : GK L := σ₀ * h3 ^ e3 * h1 ^ e1 * h2 ^ e2
      have hσ₁_mem : σ₁ ∈ G_det1 :=
        G_det1.mul_mem (G_det1.mul_mem (G_det1.mul_mem hσ₀_mem (G_det1.pow_mem hh3_mem e3))
          (G_det1.pow_mem hh1_mem e1)) (G_det1.pow_mem hh2_mem e2)
      refine ⟨σ₁, hσ₁_mem, ?_⟩
      -- Congruence mod `ℓ^{n+2}` for powers `(1 + ℓ^{n+1} • C) ^ m`:
      have hmod_step : ∀ {U V : Matrix (Fin 2) (Fin 2) ℤ_[ℓ]},
          matCongr ℓ (n + 2) U V ↔
            U.map (toZModEllLvl ℓ (n + 1)) = V.map (toZModEllLvl ℓ (n + 1)) :=
        fun {U V} ↦ matCongr_iff_map_toZModEllLvl ℓ (n + 1) U V
      let φ := toZModEllLvl ℓ (n + 1)
      have hpow_lin : ∀ (N : Matrix (Fin 2) (Fin 2) ℤ_[ℓ]) (m : ℕ),
          (((1 + ((ℓ : ℤ_[ℓ]) ^ (n + 1)) • N) ^ m).map φ) =
            ((1 + ((m : ℤ_[ℓ]) * (ℓ : ℤ_[ℓ]) ^ (n + 1)) • N).map φ) := by
        intro N m
        induction m with
        | zero => simp
        | succ m ihm =>
          rw [pow_succ, Matrix.map_mul, ihm, ← Matrix.map_mul]
          apply (hmod_step).mp
          refine ⟨((m : ℤ_[ℓ]) * (ℓ : ℤ_[ℓ]) ^ n) • (N * N), ?_⟩
          rw [add_mul, one_mul, mul_add, mul_one, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
          have hexp : ((m : ℤ_[ℓ]) * (ℓ : ℤ_[ℓ]) ^ (n + 1)) * (ℓ : ℤ_[ℓ]) ^ (n + 1) =
              (ℓ : ℤ_[ℓ]) ^ (n + 2) * ((m : ℤ_[ℓ]) * (ℓ : ℤ_[ℓ]) ^ n) := by
            rw [pow_succ' (ℓ : ℤ_[ℓ]) (n + 1), pow_succ (ℓ : ℤ_[ℓ]) n]; ring
          rw [hexp, ← smul_smul]
          push_cast
          rw [add_mul, one_mul, add_smul]
          simp only [smul_smul]
          abel
      have hprod_lin : ∀ (C₁ C₂ : Matrix (Fin 2) (Fin 2) ℤ_[ℓ]),
          ((1 + ((ℓ : ℤ_[ℓ]) ^ (n + 1)) • C₁).map φ) *
            ((1 + ((ℓ : ℤ_[ℓ]) ^ (n + 1)) • C₂).map φ) =
          ((1 + ((ℓ : ℤ_[ℓ]) ^ (n + 1)) • (C₁ + C₂)).map φ) := by
        intro C₁ C₂
        rw [← Matrix.map_mul]
        apply (hmod_step).mp
        refine ⟨(ℓ : ℤ_[ℓ]) ^ n • (C₁ * C₂), ?_⟩
        rw [add_mul, one_mul, mul_add, mul_one, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
          smul_add]
        have hexp : (ℓ : ℤ_[ℓ]) ^ (n + 1) * (ℓ : ℤ_[ℓ]) ^ (n + 1) =
            (ℓ : ℤ_[ℓ]) ^ (n + 2) * (ℓ : ℤ_[ℓ]) ^ n := by
          rw [pow_succ' (ℓ : ℤ_[ℓ]) (n + 1), pow_succ (ℓ : ℤ_[ℓ]) n]; ring
        rw [hexp, ← smul_smul]
        abel
      have hh1_m := (hmod_step).mp hh1_cong
      have hh2_m := (hmod_step).mp hh2_cong
      have hh3_m := (hmod_step).mp hh3_cong
      dsimp [σ₁]
      change ((ρPadic (σ₀ * h3 ^ e3 * h1 ^ e1 * h2 ^ e2)).map φ) = S_target.map φ
      rw [map_mul, map_mul, map_mul, map_pow, map_pow, map_pow,
        Matrix.map_mul, Matrix.map_mul, Matrix.map_mul,
        matrix_map_pow_ringHom φ, matrix_map_pow_ringHom φ, matrix_map_pow_ringHom φ,
        hh3_m, hh1_m, hh2_m,
        ← matrix_map_pow_ringHom φ, ← matrix_map_pow_ringHom φ, ← matrix_map_pow_ringHom φ,
        hpow_lin N3 e3, hpow_lin N1 e1, hpow_lin N2 e2]
      have hsm_comm : ∀ (m : ℕ) (N : Matrix (Fin 2) (Fin 2) ℤ_[ℓ]),
          ((m : ℤ_[ℓ]) * (ℓ : ℤ_[ℓ]) ^ (n + 1)) • N =
            ((ℓ : ℤ_[ℓ]) ^ (n + 1)) • ((m : ℤ_[ℓ]) • N) := by
        intro m N; rw [smul_smul, mul_comm]
      rw [hsm_comm e3 N3, hsm_comm e1 N1, hsm_comm e2 N2]
      let M3 := (1 + ((ℓ : ℤ_[ℓ]) ^ (n + 1)) • ((e3 : ℤ_[ℓ]) • N3)).map φ
      let M1 := (1 + ((ℓ : ℤ_[ℓ]) ^ (n + 1)) • ((e1 : ℤ_[ℓ]) • N1)).map φ
      let M2 := (1 + ((ℓ : ℤ_[ℓ]) ^ (n + 1)) • ((e2 : ℤ_[ℓ]) • N2)).map φ
      have hassoc : (ρPadic σ₀).map φ * M3 * M1 * M2 =
          (ρPadic σ₀).map φ * ((M3 * M1) * M2) := by
        simp [Matrix.mul_assoc]
      rw [hassoc]
      dsimp [M3, M1, M2]
      rw [hprod_lin, hprod_lin, hS_decomp, Matrix.map_mul]
      congr 1
      apply (hmod_step).mp
      have hcomb_mod0 :
          ((e3 : ℤ_[ℓ]) • N3 + (e1 : ℤ_[ℓ]) • N1 + (e2 : ℤ_[ℓ]) • N2).map (toZModEllLvl ℓ 0) =
            A_mat.map (toZModEllLvl ℓ 0) := by
        have he3 : toZModEllLvl ℓ 0 (e3 : ℤ_[ℓ]) = -toZModEllLvl ℓ 0 (A_mat 0 0) := by
          dsimp [e3]; rw [map_natCast, ZMod.natCast_zmod_val, map_neg]
        have he1 : toZModEllLvl ℓ 0 (e1 : ℤ_[ℓ]) =
            toZModEllLvl ℓ 0 (A_mat 0 1) + toZModEllLvl ℓ 0 (A_mat 0 0) := by
          dsimp [e1]; rw [map_natCast, ZMod.natCast_zmod_val, map_add]
        have he2 : toZModEllLvl ℓ 0 (e2 : ℤ_[ℓ]) =
            toZModEllLvl ℓ 0 (A_mat 1 0) - toZModEllLvl ℓ 0 (A_mat 0 0) := by
          dsimp [e2]; rw [map_natCast, ZMod.natCast_zmod_val, map_sub]
        have h11 : toZModEllLvl ℓ 0 (A_mat 1 1) = -toZModEllLvl ℓ 0 (A_mat 0 0) := by
          rw [map_add] at htr_zero
          exact eq_neg_of_add_eq_zero_right htr_zero
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [N1, N2, N3, he3, he1, he2, h11]
      obtain ⟨W_comb, hW_comb⟩ :=
        (matCongr_iff_map_toZModEllLvl ℓ 0 _ _).mpr hcomb_mod0
      refine ⟨W_comb, ?_⟩
      have hsub :
          (1 + ((ℓ : ℤ_[ℓ]) ^ (n + 1)) •
              ((e3 : ℤ_[ℓ]) • N3 + (e1 : ℤ_[ℓ]) • N1 + (e2 : ℤ_[ℓ]) • N2)) -
            (1 + ((ℓ : ℤ_[ℓ]) ^ (n + 1)) • A_mat) =
          ((ℓ : ℤ_[ℓ]) ^ (n + 1)) •
            (((e3 : ℤ_[ℓ]) • N3 + (e1 : ℤ_[ℓ]) • N1 + (e2 : ℤ_[ℓ]) • N2) - A_mat) := by
        rw [smul_sub]; abel
      rw [hsub, hW_comb, pow_one, smul_smul, ← pow_succ]
  -- Compactness intersection in `GK L` over all levels `n : ℕ`:
  let S_closed (n : ℕ) : Set (GK L) :=
    {σ : GK L |
      (galoisTorsionRep (Ψ_an n) (σ : GQ)).val = S_target.map (toZModEllLvl ℓ n)}
  have hClosed_S : ∀ n : ℕ, IsClosed (S_closed n) := by
    intro n
    have hset_eq : S_closed n =
        ⋂ v : Fin 2 → ZMod (ellLvl ℓ n),
          {σ : GK L |
            Point.map (W' := (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine)
              (σ : GQ).toAlgHom (Ψ_an n v).1 =
            (Ψ_an n ((S_target.map (toZModEllLvl ℓ n)).mulVec v)).1} := by
      ext σ
      dsimp only [S_closed]
      simp only [Set.mem_iInter]
      constructor
      · intro hmat v
        apply (galoisTorsionRep_mulVec_iff (Ψ_an n) (σ : GQ) v _).mp
        rw [hmat]
      · intro hv
        ext a b
        have hmv := (galoisTorsionRep_mulVec_iff (Ψ_an n) (σ : GQ) (Pi.single b 1) _).mpr
          (hv (Pi.single b 1))
        simpa [Matrix.mulVec_single_one] using congrFun hmv a
    rw [hset_eq]
    exact isClosed_iInter fun v ↦ isClosed_galPoint_eq_nf L _ _
  have hNonempty_S : ∀ n : ℕ, (S_closed n).Nonempty := by
    intro n
    obtain ⟨σ, _, hσ⟩ := happrox_all n
    refine ⟨σ, ?_⟩
    change (galoisTorsionRep (Ψ_an n) (σ : GQ)).val = _
    rw [← hρ_mod n σ]
    exact hσ
  have hStep_S : ∀ n : ℕ, S_closed (n + 1) ⊆ S_closed n := by
    intro n σ hσ
    change (galoisTorsionRep (Ψ_an n) (σ : GQ)).val = S_target.map (toZModEllLvl ℓ n)
    change (galoisTorsionRep (Ψ_an (n + 1)) (σ : GQ)).val =
      S_target.map (toZModEllLvl ℓ (n + 1)) at hσ
    rw [← hρ_mod (n + 1) σ] at hσ
    rw [← hρ_mod n σ]
    apply (matCongr_iff_map_toZModEllLvl ℓ n _ _).mp
    obtain ⟨W, hW⟩ := (matCongr_iff_map_toZModEllLvl ℓ (n + 1) _ _).mpr hσ
    refine ⟨(ℓ : ℤ_[ℓ]) • W, ?_⟩
    rw [hW, smul_smul, ← pow_succ]
  obtain ⟨σ_lim, hσ_lim⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    S_closed hStep_S hNonempty_S (hClosed_S 0).isCompact hClosed_S
  have hlim_entry : ∀ b c : Fin 2,
      EF₀.GHom hI_L ℓ σ_lim ⟨b.1, by omega⟩ ⟨c.1, by omega⟩ = S_target b c := by
    intro b c
    refine padicInt_ext_of_toZModEllLvl fun n ↦ ?_
    have hn : σ_lim ∈ S_closed n := Set.mem_iInter.mp hσ_lim n
    change (galoisTorsionRep (Ψ_an n) (σ_lim : GQ)).val = S_target.map (toZModEllLvl ℓ n) at hn
    rw [← hρ_mod n σ_lim] at hn
    exact congrFun (congrFun hn b) c
  refine ⟨σ_lim, hlim_entry, ?_⟩
  obtain ⟨_, _, _, _, hG22_det, _⟩ := EF₀.GHom_upperLeft_and_det hI_L ℓ Ψ_an hΨ_hom σ_lim
  have h00 : EF₀.GHom hI_L ℓ σ_lim 0 0 = S_target 0 0 := hlim_entry 0 0
  have h11 : EF₀.GHom hI_L ℓ σ_lim 1 1 = S_target 1 1 := hlim_entry 1 1
  have h01 : EF₀.GHom hI_L ℓ σ_lim 0 1 = S_target 0 1 := hlim_entry 0 1
  have h10 : EF₀.GHom hI_L ℓ σ_lim 1 0 = S_target 1 0 := hlim_entry 1 0
  rw [hG22_det, h00, h11, h01, h10, ← Matrix.det_fin_two, hS_det]

end NonSolvableSl2TransferAndPadicLift

/-! ## Section 2: Galois-Orbit Free `ℤ`-Bases, Mod-`ℓ` Northcott Independence, and Bashmakov–Sah Over `GK L` -/

section GaloisOrbitFreeBasisAndBashmakovSahNF

/-- Northcott finiteness of `W(L)_tors` yields a global torsion annihilator `m_tors ≥ 1` killing
every finite-order point of `W(L)` over any number field `L`. -/
theorem exists_torsion_annihilator_nf {L : Type*} [Field L] [NumberField L] [DecidableEq L]
    (W : WeierstrassCurve L) [W.IsElliptic] :
    ∃ m_tors : ℕ, 1 ≤ m_tors ∧
      ∀ T : W.toAffine.Point, IsOfFinAddOrder T → m_tors • T = 0 := by
  classical
  obtain ⟨c_err, _, h_err⟩ := exists_naiveHeight_sub_two_numberFieldNeronTateHeight_le W
  have hfin_north : {T : W.toAffine.Point | Point.naiveHeight T ≤ c_err}.Finite :=
    WeierstrassCurve.Affine.finite_naiveHeight_le W.toAffine c_err
  have htors_sub : {T : W.toAffine.Point | IsOfFinAddOrder T} ⊆
      {T : W.toAffine.Point | Point.naiveHeight T ≤ c_err} := by
    intro T hT
    obtain ⟨m, hm_pos, hm0⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp hT
    have hnt0 : numberFieldNeronTateHeight W T = 0 := by
      have hm_nt := numberFieldNeronTateHeight_nsmul W m T
      rw [hm0, numberFieldNeronTateHeight_zero] at hm_nt
      have hm_ne : ((m : ℝ) ^ 2) ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr hm_pos.ne')
      exact (mul_eq_zero.mp hm_nt.symm).resolve_left hm_ne
    have hb := (abs_le.mp (h_err T)).2
    rw [hnt0, mul_zero, sub_zero] at hb
    exact hb
  have hfin_tors : {T : W.toAffine.Point | IsOfFinAddOrder T}.Finite :=
    hfin_north.subset htors_sub
  let ordOf (T : W.toAffine.Point) : ℕ :=
    if h : IsOfFinAddOrder T then (isOfFinAddOrder_iff_nsmul_eq_zero.mp h).choose else 1
  have hord_pos : ∀ T : W.toAffine.Point, 1 ≤ ordOf T := by
    intro T; dsimp [ordOf]
    split_ifs with h
    · exact (isOfFinAddOrder_iff_nsmul_eq_zero.mp h).choose_spec.1
    · exact le_rfl
  let m_tors : ℕ := ∏ T ∈ hfin_tors.toFinset, ordOf T
  refine ⟨m_tors, Finset.one_le_prod fun T _ ↦ hord_pos T, fun T hT ↦ ?_⟩
  have hmem : T ∈ hfin_tors.toFinset := hfin_tors.mem_toFinset.mpr hT
  obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem ordOf hmem
  have hkill : ordOf T • T = 0 := by
    dsimp [ordOf]; rw [dite_eq_left hT]
    exact (isOfFinAddOrder_iff_nsmul_eq_zero.mp hT).choose_spec.2
  dsimp [m_tors]
  rw [hk, mul_comm, mul_nsmul', hkill, smul_zero]

/-- Extract a bad-place-cleared multiple `Q i = M_clear • P₀ i` together with a free `ℤ`-basis
`B_pts : Fin R_dim → E(L)` (`0 < R_dim`) of the torsion-free Galois-orbit submodule generated by
all `Gal(L/ℚ)`-conjugates `(galAutOfEmb L σ)(Q i)`, arranged so `nCoeff (algebraMap L ℂ) 0 0 ≠ 0`. -/
theorem exists_galois_orbit_free_basis_and_bad_clearing
    (L : IntermediateField ℚ ℂ) [NumberField L] [IsGalois ℚ L]
    {A B : ℤ} [(shortWeierstrassCurve (A : ℚ) (B : ℚ)).IsElliptic]
    {r : ℕ} (hr : 0 < r)
    {P₀ : Fin r → (shortWeierstrassCurve (A : L) (B : L)).toAffine.Point}
    (hP₀ : LinearIndependent ℤ P₀) :
    let E_L := shortWeierstrassCurve (A : L) (B : L)
    ∃ (M_clear : ℕ), 1 ≤ M_clear ∧
      let Q : Fin r → E_L.toAffine.Point := fun i ↦ M_clear • P₀ i
      LinearIndependent ℤ Q ∧
      (∀ (σ : L →+* ℂ) (i : Fin r) (v : FinitePlace L),
        v ((2 * (4 * A ^ 3 + 27 * B ^ 2) : ℤ) : L) < 1 →
        mapShortPointRingHom A B (galAutOfEmb L σ).toRingHom (Q i) ∈
          finitePlaceFormalDiskSubgroup A B v) ∧
      ∃ (R_dim : ℕ) (hR_pos : 0 < R_dim)
        (B_pts : Fin R_dim → E_L.toAffine.Point)
        (nCoeff : (L →+* ℂ) → Fin r → Fin R_dim → ℤ),
        LinearIndependent ℤ B_pts ∧
        nCoeff (algebraMap L ℂ) ⟨0, hr⟩ ⟨0, hR_pos⟩ ≠ 0 ∧
        (∀ (σ : L →+* ℂ) (i : Fin r),
          mapShortPointRingHom A B (galAutOfEmb L σ).toRingHom (Q i) =
            ∑ a : Fin R_dim, nCoeff σ i a • B_pts a) := by
  classical
  dsimp only
  let E_L := shortWeierstrassCurve (A : L) (B : L)
  obtain ⟨m_tors, hm_tors_ge1, hm_tors_kill⟩ := exists_torsion_annihilator_nf E_L
  choose nBad hnBad_ge1 hnBad_mem using fun p : (L →+* ℂ) × Fin r ↦
    exists_pos_nsmul_mem_bad_formalDisk (L := L) (A := A) (B := B)
      (mapShortPointRingHom A B (galAutOfEmb L p.1).toRingHom (P₀ p.2))
  let N_bad : ℕ := ∏ p : (L →+* ℂ) × Fin r, nBad p
  have hN_bad_ge1 : 1 ≤ N_bad := Finset.one_le_prod fun p _ ↦ hnBad_ge1 p
  let M_clear : ℕ := N_bad * m_tors
  have hM_ge1 : 1 ≤ M_clear := Nat.mul_le_mul hN_bad_ge1 hm_tors_ge1
  let Q : Fin r → E_L.toAffine.Point := fun i ↦ M_clear • P₀ i
  have hM_int_ne0 : ((M_clear : ℕ) : ℤ) ≠ 0 := by omega
  have hQ_indep : LinearIndependent ℤ Q := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hsum : ∑ j : Fin r, (c j * (M_clear : ℤ)) • P₀ j = 0 := by
      have heq : (∑ j : Fin r, (c j * (M_clear : ℤ)) • P₀ j) = ∑ j : Fin r, c j • Q j := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        dsimp [Q]; rw [← natCast_zsmul, smul_smul]
      exact heq.trans hc
    have hci := Fintype.linearIndependent_iff.mp hP₀ (fun j ↦ c j * (M_clear : ℤ)) hsum i
    exact (mul_eq_zero.mp hci).resolve_right hM_int_ne0
  have hQ_bad : ∀ (σ : L →+* ℂ) (i : Fin r) (v : FinitePlace L),
      v ((2 * (4 * A ^ 3 + 27 * B ^ 2) : ℤ) : L) < 1 →
      mapShortPointRingHom A B (galAutOfEmb L σ).toRingHom (Q i) ∈
        finitePlaceFormalDiskSubgroup A B v := by
    intro σ i v hv
    dsimp [Q]
    rw [map_nsmul]
    obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem nBad (Finset.mem_univ (σ, i))
    have hmul : M_clear = nBad (σ, i) * (k * m_tors) := by
      dsimp [M_clear, N_bad]; rw [hk, mul_assoc]
    rw [hmul, mul_comm, mul_nsmul']
    exact (finitePlaceFormalDiskSubgroup A B v).nsmul_mem (hnBad_mem (σ, i) v hv) (k * m_tors)
  -- Submodule `M_sub ≤ E(L)` spanned by all Galois conjugates `(galAutOfEmb L σ)(Q i)`:
  let g_gen (p : (L →+* ℂ) × Fin r) : E_L.toAffine.Point :=
    mapShortPointRingHom A B (galAutOfEmb L p.1).toRingHom (Q p.2)
  let M_sub : Submodule ℤ E_L.toAffine.Point := Submodule.span ℤ (Set.range g_gen)
  let M_mult : Submodule ℤ E_L.toAffine.Point :=
    { carrier := {X : E_L.toAffine.Point | ∃ Y : E_L.toAffine.Point, X = m_tors • Y}
      zero_mem' := ⟨0, (smul_zero m_tors).symm⟩
      add_mem' := by
        rintro _ _ ⟨Y₁, rfl⟩ ⟨Y₂, rfl⟩
        exact ⟨Y₁ + Y₂, (nsmul_add Y₁ Y₂ m_tors).symm⟩
      smul_mem' := by
        rintro k _ ⟨Y, rfl⟩
        refine ⟨k • Y, ?_⟩
        rw [← natCast_zsmul, ← natCast_zsmul (k • Y), smul_smul, mul_comm, ← smul_smul] }
  have hM_le_mult : M_sub ≤ M_mult := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨p, rfl⟩
    refine ⟨N_bad • mapShortPointRingHom A B (galAutOfEmb L p.1).toRingHom (P₀ p.2), ?_⟩
    dsimp [g_gen, Q, M_clear]
    rw [map_nsmul, mul_comm N_bad m_tors, mul_nsmul']
  have hM_tf : Module.IsTorsionFree ℤ M_sub := by
    refine Module.IsTorsionFree.of_smul_eq_zero fun k x hkx ↦ ?_
    by_cases hk0 : k = 0
    · exact Or.inl hk0
    · right
      apply Subtype.ext
      obtain ⟨Y, hY⟩ := hM_le_mult x.2
      have hkx_val : k • (x : E_L.toAffine.Point) = 0 := congrArg Subtype.val hkx
      have hnat_kill : (k.natAbs * m_tors) • Y = 0 := by
        rw [mul_nsmul', ← hY]
        rcases Int.natAbs_eq k with hk_pos | hk_neg
        · rw [← natCast_zsmul, ← hk_pos]; exact hkx_val
        · have hneg : (-(k.natAbs : ℤ)) • (x : E_L.toAffine.Point) = 0 := by
            rw [← hk_neg]; exact hkx_val
          rw [neg_zsmul, neg_eq_zero, natCast_zsmul] at hneg
          exact hneg
      have hpos : 0 < k.natAbs * m_tors :=
        Nat.mul_pos (Int.natAbs_pos.mpr hk0) (by omega)
      have hfin_Y : IsOfFinAddOrder Y :=
        isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨k.natAbs * m_tors, hpos, hnat_kill⟩
      change (x : E_L.toAffine.Point) = 0
      rw [hY, hm_tors_kill Y hfin_Y]
  let s_sub (p : (L →+* ℂ) × Fin r) : M_sub := ⟨g_gen p, Submodule.subset_span ⟨p, rfl⟩⟩
  have hs_span : Submodule.span ℤ (Set.range s_sub) = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨x, hx⟩ _
    refine Submodule.span_induction (p := fun y hy ↦ (⟨y, hy⟩ : M_sub) ∈
        Submodule.span ℤ (Set.range s_sub)) ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨p, rfl⟩
      exact Submodule.subset_span ⟨p, rfl⟩
    · exact Submodule.zero_mem _
    · intro y₁ y₂ hy₁ hy₂ h1 h2
      exact Submodule.add_mem _ h1 h2
    · intro a y hy h1
      exact Submodule.smul_mem _ a h1
  obtain ⟨R_dim, b_raw⟩ := Module.basisOfFiniteTypeTorsionFree (R := ℤ) (M := M_sub) hs_span
  -- Non-vanishing of `Q ⟨0, hr⟩` at `σ₀ = algebraMap L ℂ` forces `0 < R_dim` and some `a₀` with
  -- non-zero coordinate:
  let σ₀ : L →+* ℂ := algebraMap L ℂ
  let i₀ : Fin r := ⟨0, hr⟩
  have hQ0_ne0 : g_gen (σ₀, i₀) ≠ 0 := by
    have hg0 : g_gen (σ₀, i₀) = Q i₀ := by
      dsimp [g_gen, σ₀]
      rw [galAutOfEmb_algebraMap]
      cases Q i₀ with
      | zero => rfl
      | some x y hns => rw [mapShortPointRingHom_some]; rfl
    rw [hg0]
    intro h0
    let c_i₀ : Fin r → ℤ := Pi.single i₀ 1
    have hsum : ∑ j : Fin r, c_i₀ j • Q j = 0 := by
      rw [Finset.sum_eq_single i₀ (fun j _ hji ↦ by simp [c_i₀, Pi.single_eq_of_ne hji])
        (fun hnot ↦ (hnot (Finset.mem_univ i₀)).elim)]
      simpa [c_i₀] using h0
    have h10 := Fintype.linearIndependent_iff.mp hQ_indep c_i₀ hsum i₀
    simp [c_i₀] at h10
  have hex_a₀ : ∃ a₀ : Fin R_dim, b_raw.repr (s_sub (σ₀, i₀)) a₀ ≠ 0 := by
    by_contra hall0
    push Not at hall0
    apply hQ0_ne0
    have hrepr0 : b_raw.repr (s_sub (σ₀, i₀)) = 0 := Finsupp.ext hall0
    have hs0 : s_sub (σ₀, i₀) = 0 := b_raw.repr.injective (hrepr0.trans (map_zero _).symm)
    exact congrArg Subtype.val hs0
  obtain ⟨a₀, ha₀_ne0⟩ := hex_a₀
  have hR_pos : 0 < R_dim := Nat.pos_of_ne_zero (fun h0 ↦ by subst h0; exact Fin.elim0 a₀)
  let b_free : Module.Basis (Fin R_dim) ℤ M_sub :=
    b_raw.reindex (Equiv.swap a₀ ⟨0, hR_pos⟩)
  let B_pts : Fin R_dim → E_L.toAffine.Point := fun a ↦ (b_free a).1
  let nCoeff (σ : L →+* ℂ) (i : Fin r) (a : Fin R_dim) : ℤ :=
    b_free.repr (s_sub (σ, i)) a
  have hB_indep : LinearIndependent ℤ B_pts := by
    have hinj : Function.Injective (M_sub.subtype : M_sub →ₗ[ℤ] E_L.toAffine.Point) :=
      Subtype.val_injective
    exact LinearIndependent.map' b_free.linearIndependent M_sub.subtype
      (LinearMap.ker_eq_bot.mpr hinj)
  have hnCoeff_00 : nCoeff σ₀ i₀ ⟨0, hR_pos⟩ ≠ 0 := by
    dsimp [nCoeff, b_free]
    rw [Module.Basis.repr_reindex, Finsupp.equivMapDomain_eq_mapDomain,
      Finsupp.mapDomain_equiv_apply, Equiv.symm_swap, Equiv.swap_apply_right]
    exact ha₀_ne0
  have hnCoeff_sum : ∀ (σ : L →+* ℂ) (i : Fin r),
      mapShortPointRingHom A B (galAutOfEmb L σ).toRingHom (Q i) =
        ∑ a : Fin R_dim, nCoeff σ i a • B_pts a := by
    intro σ i
    have hsum_sub := b_free.sum_repr (s_sub (σ, i))
    have hval := congrArg (M_sub.subtype : M_sub →ₗ[ℤ] E_L.toAffine.Point) hsum_sub
    rw [map_sum] at hval
    exact hval.symm
  exact ⟨M_clear, hM_ge1, hQ_indep, hQ_bad, R_dim, hR_pos, B_pts, nCoeff,
    hB_indep, hnCoeff_00, hnCoeff_sum⟩

/-- **Northcott Mod-`ℓ` Linear Independence in `E(L) / ℓ E(L)` Over Any Number Field `L`**:
For any `ℤ`-linearly independent tuple `B_pts : Fin R_dim → E_L.toAffine.Point`, there exists a
prime cutoff `L_mw : ℕ` such that for every prime `ℓ ≥ L_mw`, `B_pts` remains `𝔽_ℓ`-linearly
independent in `E(L) / ℓ E(L)`. -/
theorem exists_prime_cutoff_mod_ell_indep_nf
    {L : Type*} [Field L] [NumberField L] [DecidableEq L]
    {A B : ℤ} [(shortWeierstrassCurve (A : ℚ) (B : ℚ)).IsElliptic]
    {R_dim : ℕ}
    {B_pts : Fin R_dim → (shortWeierstrassCurve (A : L) (B : L)).toAffine.Point}
    (hB : LinearIndependent ℤ B_pts) :
    let E_L := shortWeierstrassCurve (A : L) (B : L)
    ∃ L_mw : ℕ, ∀ (ℓ : ℕ), ℓ.Prime → L_mw ≤ ℓ →
      ∀ (c : Fin R_dim → ZMod ℓ) (R_L : E_L.toAffine.Point),
        ∑ a : Fin R_dim, (c a).val • B_pts a = ℓ • R_L →
        c = 0 := by
  classical
  dsimp only
  let E_L := shortWeierstrassCurve (A : L) (B : L)
  let H := numberFieldBsdHeightMatrix E_L B_pts
  set C_B : ℝ := (1 / 2 : ℝ) * ∑ i : Fin R_dim, ∑ j : Fin R_dim, |H i j|
  obtain ⟨c_err, _, h_err⟩ := exists_naiveHeight_sub_two_numberFieldNeronTateHeight_le E_L
  have hfin_north : {R : E_L.toAffine.Point | Point.naiveHeight R ≤ 2 * C_B + c_err}.Finite :=
    WeierstrassCurve.Affine.finite_naiveHeight_le E_L.toAffine (2 * C_B + c_err)
  let depProp (R : E_L.toAffine.Point) : Prop :=
    ∃ m : ℕ, 1 ≤ m ∧ ∃ a : Fin R_dim → ℤ, ∑ i : Fin R_dim, a i • B_pts i = m • R
  let mOf (R : E_L.toAffine.Point) : ℕ :=
    if h : depProp R then h.choose else 1
  have hmOf_pos : ∀ R : E_L.toAffine.Point, 1 ≤ mOf R := by
    intro R; dsimp [mOf]
    split_ifs with h
    · exact h.choose_spec.1
    · exact le_rfl
  set M_prod : ℕ := ∏ R ∈ hfin_north.toFinset, mOf R
  have hM_prod_pos : 1 ≤ M_prod := Finset.one_le_prod fun R _ ↦ hmOf_pos R
  refine ⟨2 * M_prod + 3, ?_⟩
  intro ℓ hℓ hL_le c R_L hrel
  by_contra hc_ne0
  have h2_rel : ∑ i : Fin R_dim, (2 * (c i).val) • B_pts i = ℓ • ((2 : ℕ) • R_L) := by
    have hmul := congrArg (fun X ↦ (2 : ℕ) • X) hrel
    rw [Finset.smul_sum, ← mul_nsmul', mul_comm 2 ℓ, mul_nsmul'] at hmul
    refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans hmul
    rw [mul_nsmul']
  have : NeZero ℓ := ⟨hℓ.ne_zero⟩
  let d : Fin R_dim → ℤ := fun i ↦
    if 2 * (c i).val ≤ ℓ then ((c i).val : ℤ) else ((c i).val : ℤ) - (ℓ : ℤ)
  let k : Fin R_dim → ℤ := fun i ↦ if 2 * (c i).val ≤ ℓ then 0 else 1
  have hd_mod : ∀ i : Fin R_dim, (d i : ZMod ℓ) = c i := by
    intro i; dsimp [d]; split_ifs <;> simp
  have hd_bound : ∀ i : Fin R_dim, |(2 * d i : ℝ)| ≤ (ℓ : ℝ) := by
    intro i
    have hval_lt : (c i).val < ℓ := ZMod.val_lt (c i)
    dsimp [d]
    split_ifs with hle
    · have h1 : (0 : ℝ) ≤ 2 * ((c i).val : ℝ) := by positivity
      have h2 : 2 * ((c i).val : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hle
      push_cast; rw [abs_of_nonneg h1]; exact h2
    · have hgt : ℓ < 2 * (c i).val := Nat.lt_of_not_le hle
      have h1 : -(ℓ : ℝ) ≤ 2 * (((c i).val : ℝ) - (ℓ : ℝ)) := by
        have : (ℓ : ℝ) ≤ 2 * ((c i).val : ℝ) := by exact_mod_cast hgt.le
        linarith
      have h2 : 2 * (((c i).val : ℝ) - (ℓ : ℝ)) ≤ (ℓ : ℝ) := by
        have : ((c i).val : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hval_lt.le
        linarith
      push_cast; exact abs_le.mpr ⟨h1, h2⟩
  set R'_0 : E_L.toAffine.Point := (2 : ℕ) • R_L - ∑ i : Fin R_dim, (2 * k i) • B_pts i
  have hbal_rel : ∑ i : Fin R_dim, (2 * d i) • B_pts i = ℓ • R'_0 := by
    have hsplit : ∀ i : Fin R_dim, ((2 * (c i).val : ℕ) : ℤ) = 2 * d i + (ℓ : ℤ) * (2 * k i) := by
      intro i; dsimp [d, k]; split_ifs <;> push_cast <;> ring
    have hR0_add : (2 : ℕ) • R_L = R'_0 + ∑ i : Fin R_dim, (2 * k i) • B_pts i := by
      dsimp [R'_0]; abel
    have h1 : (ℓ : ℤ) • ((2 : ℕ) • R_L) =
        (ℓ : ℤ) • R'_0 + ∑ i : Fin R_dim, ((ℓ : ℤ) * (2 * k i)) • B_pts i := by
      rw [hR0_add, zsmul_add, Finset.smul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ (mul_smul (ℓ : ℤ) (2 * k i) (B_pts i)).symm
    have h2 : ∑ i : Fin R_dim, (2 * (c i).val) • B_pts i =
        ∑ i : Fin R_dim, (2 * d i) • B_pts i +
          ∑ i : Fin R_dim, ((ℓ : ℤ) * (2 * k i)) • B_pts i := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← natCast_zsmul, hsplit i, add_zsmul]
    rw [h2_rel, ← natCast_zsmul ((2 : ℕ) • R_L), h1, natCast_zsmul R'_0] at h2
    exact add_right_cancel h2.symm
  have hquad := numberFieldBsdHeightMatrix_quad_zsmul E_L B_pts (fun i ↦ 2 * d i)
  rw [hbal_rel, numberFieldNeronTateHeight_nsmul] at hquad
  have hquad_le :
      ((fun i ↦ ((2 * d i : ℤ) : ℝ)) ⬝ᵥ H *ᵥ (fun i ↦ ((2 * d i : ℤ) : ℝ))) ≤
        (∑ i : Fin R_dim, ∑ j : Fin R_dim, |H i j|) * (ℓ : ℝ) ^ 2 := by
    simp only [dotProduct, mulVec, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
    calc ((2 * d i : ℤ) : ℝ) * (H i j * ((2 * d j : ℤ) : ℝ))
        ≤ |((2 * d i : ℤ) : ℝ) * (H i j * ((2 * d j : ℤ) : ℝ))| := le_abs_self _
      _ = |H i j| * (|((2 * d i : ℤ) : ℝ)| * |((2 * d j : ℤ) : ℝ)|) := by
            rw [abs_mul, abs_mul]; ring
      _ ≤ |H i j| * ((ℓ : ℝ) * (ℓ : ℝ)) := by
            refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
            have hb1 : |((2 * d i : ℤ) : ℝ)| ≤ (ℓ : ℝ) := by simpa using hd_bound i
            have hb2 : |((2 * d j : ℤ) : ℝ)| ≤ (ℓ : ℝ) := by simpa using hd_bound j
            exact mul_le_mul hb1 hb2 (abs_nonneg _) (by positivity)
      _ = |H i j| * (ℓ : ℝ) ^ 2 := by ring
  have hℓ_sq_pos : (0 : ℝ) < 2 * (ℓ : ℝ) ^ 2 := by
    have : 0 < ℓ := hℓ.pos
    positivity
  have hnt_le : numberFieldNeronTateHeight E_L R'_0 ≤ C_B := by
    have h1 : 2 * ((ℓ : ℝ) ^ 2 * numberFieldNeronTateHeight E_L R'_0) ≤
        2 * C_B * (ℓ : ℝ) ^ 2 := by
      dsimp [C_B]; linarith
    nlinarith
  have hnaive_le : Point.naiveHeight R'_0 ≤ 2 * C_B + c_err := by
    have hb := (abs_le.mp (h_err R'_0)).2
    linarith
  have hmem_fin : R'_0 ∈ hfin_north.toFinset := hfin_north.mem_toFinset.mpr hnaive_le
  have hdep_R' : depProp R'_0 := ⟨ℓ, hℓ.one_lt.le, fun i ↦ 2 * d i, hbal_rel⟩
  have hm_eq : mOf R'_0 = hdep_R'.choose := dite_eq_left hdep_R'
  obtain ⟨hm_ge1, a_R, ha_R⟩ := hdep_R'.choose_spec
  rw [← hm_eq] at hm_ge1 ha_R
  have hcomb0 : ∑ i : Fin R_dim,
      (((mOf R'_0 : ℤ) * (2 * d i) - (ℓ : ℤ) * a_R i)) • B_pts i = 0 := by
    have h1 : ∑ i : Fin R_dim, ((mOf R'_0 : ℤ) * (2 * d i)) • B_pts i =
        (mOf R'_0 * ℓ) • R'_0 := by
      calc ∑ i : Fin R_dim, ((mOf R'_0 : ℤ) * (2 * d i)) • B_pts i
          = (mOf R'_0 : ℤ) • ∑ i : Fin R_dim, (2 * d i) • B_pts i := by
              rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun i _ ↦ mul_smul _ _ _
        _ = (mOf R'_0) • (ℓ • R'_0) := by rw [natCast_zsmul, hbal_rel]
        _ = (mOf R'_0 * ℓ) • R'_0 := (mul_nsmul' R'_0 (mOf R'_0) ℓ).symm
    have h2 : ∑ i : Fin R_dim, ((ℓ : ℤ) * a_R i) • B_pts i = (mOf R'_0 * ℓ) • R'_0 := by
      calc ∑ i : Fin R_dim, ((ℓ : ℤ) * a_R i) • B_pts i
          = (ℓ : ℤ) • ∑ i : Fin R_dim, (a_R i) • B_pts i := by
              rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun i _ ↦ mul_smul _ _ _
        _ = ℓ • (mOf R'_0 • R'_0) := by rw [natCast_zsmul, ha_R]
        _ = (ℓ * mOf R'_0) • R'_0 := (mul_nsmul' R'_0 ℓ (mOf R'_0)).symm
        _ = (mOf R'_0 * ℓ) • R'_0 := by rw [mul_comm]
    calc ∑ i : Fin R_dim, (((mOf R'_0 : ℤ) * (2 * d i) - (ℓ : ℤ) * a_R i)) • B_pts i
        = (∑ i : Fin R_dim, ((mOf R'_0 : ℤ) * (2 * d i)) • B_pts i) -
            (∑ i : Fin R_dim, ((ℓ : ℤ) * a_R i) • B_pts i) := by
              rw [← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun i _ ↦ sub_zsmul _ _ _
      _ = 0 := by rw [h1, h2, sub_self]
  have hcoeff0 := Fintype.linearIndependent_iff.mp hB _ hcomb0
  have hm_le_prod : mOf R'_0 ≤ M_prod :=
    Nat.le_of_dvd hM_prod_pos (Finset.dvd_prod_of_mem mOf hmem_fin)
  have h2m_lt_ℓ : 2 * mOf R'_0 < ℓ := by omega
  have hcop : IsCoprime (ℓ : ℤ) (2 * (mOf R'_0 : ℤ)) := by
    have hnat_cop : Nat.Coprime ℓ (2 * mOf R'_0) :=
      hℓ.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) h2m_lt_ℓ)
    simpa [Nat.cast_mul] using hnat_cop.isCoprime
  apply hc_ne0
  ext i
  have hi := sub_eq_zero.mp (hcoeff0 i)
  have hdvd_mul : (ℓ : ℤ) ∣ (2 * (mOf R'_0 : ℤ)) * d i := ⟨a_R i, by linarith⟩
  have hdvd_d : (ℓ : ℤ) ∣ d i := hcop.dvd_of_dvd_mul_left hdvd_mul
  rw [← hd_mod i]
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd (d i) ℓ).mpr hdvd_d

theorem toQbarPointNF_injective (L : IntermediateField ℚ ℂ) [NumberField L] (A B : ℤ) :
    Function.Injective (toQbarPointNF L A B) :=
  (Point.map_injective (inclQbar L)).comp (affineCurveEqPointEquiv _).symm.injective

/-- Analytic torsion bases `Ψ_an n` across all levels `ellLvl ℓ n = ℓ ^ (n + 1)` (`n : ℕ`),
transferred `SL(2, ZMod ℓ)` realization over `GK L`, level-reduction compatibility, and
`-I₂` power lift `σ₁ ^ (ℓ ^ n)` from an `SL(2, ZMod ℓ)`-open `p`-adic torsion basis `Ψ_p`. -/
theorem analyticTorsionEquiv_of_sl2_nf
    {L : IntermediateField ℚ ℂ} [NumberField L]
    {A B : ℤ} [(shortWeierstrassCurve (A : ℚ) (B : ℚ)).IsElliptic]
    {ω₁ : ℝ} (hω₁ : 0 < ω₁) (τ : UpperHalfPlane)
    (hA_τ : scaleLam ω₁ ^ 4 * tateShortA (cexp (2 * Real.pi * I * (τ : ℂ))) = (A : ℂ))
    (hB_τ : scaleLam ω₁ ^ 6 * tateShortB (cexp (2 * Real.pi * I * (τ : ℂ))) = (B : ℂ))
    {S₀ : (shortWeierstrassCurve (A : L) (B : L)).toAffine.Point}
    (D₀ : AnalyticPointDataNF L A B hω₁ τ hA_τ hB_τ S₀)
    {ℓ : ℕ} (hℓ : ℓ.Prime) [NeZero ℓ] (hℓ_odd : 2 < ℓ)
    (Ψ_p : (Fin 2 → ZMod ℓ) ≃+
      torsionAddSubgroup
        (Affine.baseChange (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine qbar) ℓ)
    (hΨ_p_sl2 : ∀ s : SL(2, ZMod ℓ), ∃ σ ∈ GK L, galoisTorsionRep Ψ_p σ = sl2ToGL s) :
    ∃ (Ψ_an : ∀ n : ℕ,
        (Fin 2 → ZMod (ellLvl ℓ n)) ≃+
          torsionAddSubgroup
            (Affine.baseChange (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine qbar)
            (ellLvl ℓ n)),
      (∀ n : ℕ, (Ψ_an n).toAddMonoidHom = D₀.torsionHom (ellLvl ℓ n)) ∧
      (∀ s : SL(2, ZMod ℓ), ∃ σ ∈ GK L, galoisTorsionRep (Ψ_an 0) σ = sl2ToGL s) ∧
      (∀ (σ : GQ) (n : ℕ),
        (galoisTorsionRep (Ψ_an (n + 1)) σ).val.map
          (ZMod.castHom (ellLvl_dvd_succ ℓ n) (ZMod (ellLvl ℓ n))) =
        (galoisTorsionRep (Ψ_an n) σ).val) ∧
      ∃ σ₁ : GK L,
        (galoisTorsionRep (Ψ_an 0) (σ₁ : GQ)).val = -1 ∧
        ∀ n : ℕ, (galoisTorsionRep (Ψ_an n) ((σ₁ ^ (ℓ ^ n) : GK L) : GQ)).val = -1 := by
  classical
  let E := shortWeierstrassCurve (A : ℚ) (B : ℚ)
  have hbij_1 : Function.Bijective (D₀.torsionHom ℓ) := by
    have hinj_comp : Function.Injective (Ψ_p.symm.toAddMonoidHom.comp (D₀.torsionHom ℓ)) :=
      Ψ_p.symm.injective.comp (D₀.torsionHom_injective ℓ)
    have hbij_comp : Function.Bijective (Ψ_p.symm.toAddMonoidHom.comp (D₀.torsionHom ℓ)) :=
      Finite.injective_iff_bijective.mp hinj_comp
    refine ⟨D₀.torsionHom_injective ℓ, fun P ↦ ?_⟩
    obtain ⟨v, hv⟩ := hbij_comp.2 (Ψ_p.symm P)
    exact ⟨v, Ψ_p.symm.injective hv⟩
  have hbij_all : ∀ n : ℕ, Function.Bijective (D₀.torsionHom (ellLvl ℓ n)) := by
    intro n
    induction n with
    | zero => exact hbij_1
    | succ n ih =>
      refine ⟨D₀.torsionHom_injective (ellLvl ℓ (n + 1)), ?_⟩
      rintro ⟨P, hP⟩
      have hℓP_tors : ℓ • P ∈ torsionAddSubgroup (Affine.baseChange E.toAffine qbar)
          (ellLvl ℓ n) := by
        change (ellLvl ℓ n) • (ℓ • P) = 0
        rw [← mul_nsmul', ← ellLvl_succ]
        exact hP
      obtain ⟨v, hv⟩ := ih.2 ⟨ℓ • P, hℓP_tors⟩
      let w : Fin 2 → ZMod (ellLvl ℓ (n + 1)) := fun j ↦ ((v j).val : ZMod (ellLvl ℓ (n + 1)))
      have hdvd_n : ellLvl ℓ n ∣ ellLvl ℓ (n + 1) := ellLvl_dvd_succ ℓ n
      have hquot_n : ellLvl ℓ (n + 1) / ellLvl ℓ n = ℓ :=
        Nat.mul_div_right ℓ (ellLvl_pos hℓ.pos n)
      have hℓw : ℓ • (D₀.torsionHom (ellLvl ℓ (n + 1)) w).1 = ℓ • P := by
        have h1 := D₀.div_nsmul_torsionHom hdvd_n w
        rw [hquot_n] at h1
        rw [h1]
        have hcast_w : (fun j : Fin 2 ↦ (w j).cast) = v := by
          ext j; dsimp [w]; rw [ZMod.cast_natCast hdvd_n, ZMod.natCast_zmod_val]
        rw [hcast_w, hv]
      have hdiff_tors : P - (D₀.torsionHom (ellLvl ℓ (n + 1)) w).1 ∈
          torsionAddSubgroup (Affine.baseChange E.toAffine qbar) ℓ := by
        change ℓ • (P - (D₀.torsionHom (ellLvl ℓ (n + 1)) w).1) = 0
        have hsub_add : P = (P - (D₀.torsionHom (ellLvl ℓ (n + 1)) w).1) +
            (D₀.torsionHom (ellLvl ℓ (n + 1)) w).1 := by abel
        have hadd := congrArg (fun X ↦ ℓ • X) hsub_add
        rw [nsmul_add, ← hℓw] at hadd
        exact add_right_cancel (hadd.symm.trans (zero_add _).symm)
      obtain ⟨u, hu⟩ := hbij_1.2 ⟨P - (D₀.torsionHom (ellLvl ℓ (n + 1)) w).1, hdiff_tors⟩
      have hdvd_1 : ℓ ∣ ellLvl ℓ (n + 1) := ellLvl_dvd_zero ℓ (n + 1)
      let w' : Fin 2 → ZMod (ellLvl ℓ (n + 1)) :=
        fun j ↦ ((ellLvl ℓ (n + 1) / ℓ : ℕ) : ZMod (ellLvl ℓ (n + 1))) *
          ((u j).val : ZMod (ellLvl ℓ (n + 1)))
      refine ⟨w + w', Subtype.ext ?_⟩
      rw [map_add, AddSubgroup.coe_add, D₀.torsionHom_mul_quot hdvd_1 u, hu]
      dsimp; abel
  let Ψ_an : ∀ n : ℕ,
      (Fin 2 → ZMod (ellLvl ℓ n)) ≃+
        torsionAddSubgroup (Affine.baseChange E.toAffine qbar) (ellLvl ℓ n) :=
    fun n ↦ AddEquiv.ofBijective (D₀.torsionHom (ellLvl ℓ n)) (hbij_all n)
  have hΨ_an_hom : ∀ n : ℕ, (Ψ_an n).toAddMonoidHom = D₀.torsionHom (ellLvl ℓ n) :=
    fun _ ↦ rfl
  have hΨ_an0_sl2 : ∀ s : SL(2, ZMod ℓ),
      ∃ σ ∈ GK L, galoisTorsionRep (Ψ_an 0) σ = sl2ToGL s := by
    intro s
    let e_chg : (Fin 2 → ZMod ℓ) ≃+ (Fin 2 → ZMod ℓ) := Ψ_p.trans (Ψ_an 0).symm
    let C_gl : Matrix.GeneralLinearGroup (Fin 2) (ZMod ℓ) := addEquivToGL e_chg
    have hconj_rep : ∀ σ : GQ,
        (galoisTorsionRep (Ψ_an 0) σ).val =
          C_gl.val * (galoisTorsionRep Ψ_p σ).val * (C_gl⁻¹).val := by
      intro σ
      ext a b
      have hmv1 : (galoisTorsionRep (Ψ_an 0) σ).val.mulVec (Pi.single b 1) =
          (C_gl.val * (galoisTorsionRep Ψ_p σ).val * (C_gl⁻¹).val).mulVec (Pi.single b 1) := by
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
        have hC_inv : (C_gl⁻¹).val.mulVec (Pi.single b 1) = e_chg.symm (Pi.single b 1) :=
          addEndToMatrix_mulVec e_chg.symm.toAddMonoidHom (Pi.single b 1)
        rw [hC_inv]
        set w₀ := e_chg.symm (Pi.single b 1)
        have hΨp_w₀ : (Ψ_p w₀).1 = (Ψ_an 0 (Pi.single b 1)).1 := by
          dsimp [w₀, e_chg]; rw [Ψ_p.apply_symm_apply]
        set w₁ := (galoisTorsionRep Ψ_p σ).val.mulVec w₀
        have hw₁ : Point.map σ.toAlgHom (Ψ_p w₀).1 = (Ψ_p w₁).1 :=
          (galoisTorsionRep_mulVec_iff Ψ_p σ w₀ w₁).mp rfl
        have hC_w₁ : C_gl.val.mulVec w₁ = (Ψ_an 0).symm (Ψ_p w₁) :=
          addEndToMatrix_mulVec e_chg.toAddMonoidHom w₁
        rw [hC_w₁]
        apply (galoisTorsionRep_mulVec_iff (Ψ_an 0) σ (Pi.single b 1) _).mpr
        rw [(Ψ_an 0).apply_symm_apply]
        change Point.map σ.toAlgHom (Ψ_an 0 (Pi.single b 1)).1 = (Ψ_p w₁).1
        rwa [← hΨp_w₀]
      simpa [Matrix.mulVec_single_one] using congrFun hmv1 a
    let s' : SL(2, ZMod ℓ) :=
      ⟨(C_gl⁻¹).val * s.1 * C_gl.val, by
        rw [Matrix.det_mul, Matrix.det_mul, s.2, mul_one, ← Matrix.det_mul,
          ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.det_one]⟩
    obtain ⟨σ, hσ_GK, hσ_rep⟩ := hΨ_p_sl2 s'
    refine ⟨σ, hσ_GK, Units.ext ?_⟩
    rw [hconj_rep σ, hσ_rep]
    change C_gl.val * ((C_gl⁻¹).val * s.1 * C_gl.val) * (C_gl⁻¹).val = s.1
    have hCC : C_gl.val * (C_gl⁻¹).val = 1 := by
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    calc C_gl.val * ((C_gl⁻¹).val * s.1 * C_gl.val) * (C_gl⁻¹).val
        = (C_gl.val * (C_gl⁻¹).val) * s.1 * (C_gl.val * (C_gl⁻¹).val) := by
            simp only [Matrix.mul_assoc]
      _ = s.1 := by rw [hCC, Matrix.one_mul, Matrix.mul_one]
  let negI_sl2 : SL(2, ZMod ℓ) := ⟨-1, by
    have hneg : (-1 : Matrix (Fin 2) (Fin 2) (ZMod ℓ)) = !![(-1 : ZMod ℓ), 0; 0, -1] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp
    rw [hneg, Matrix.det_fin_two]; simp⟩
  obtain ⟨σ₁_gq, hσ₁_mem, hσ₁_rep0⟩ := hΨ_an0_sl2 negI_sl2
  let σ₁ : GK L := ⟨σ₁_gq, hσ₁_mem⟩
  have hσ₁_0 : (galoisTorsionRep (Ψ_an 0) (σ₁ : GQ)).val = -1 := by
    change (galoisTorsionRep (Ψ_an 0) σ₁_gq).val = -1
    rw [hσ₁_rep0]; rfl
  have hrep_compat : ∀ (σ : GQ) (n : ℕ),
      (galoisTorsionRep (Ψ_an (n + 1)) σ).val.map
        (ZMod.castHom (ellLvl_dvd_succ ℓ n) (ZMod (ellLvl ℓ n))) =
      (galoisTorsionRep (Ψ_an n) σ).val := by
    intro σ n
    let φ := ZMod.castHom (ellLvl_dvd_succ ℓ n) (ZMod (ellLvl ℓ n))
    have hdvd : ellLvl ℓ n ∣ ellLvl ℓ (n + 1) := ellLvl_dvd_succ ℓ n
    have hquot : ellLvl ℓ (n + 1) / ellLvl ℓ n = ℓ :=
      Nat.mul_div_right ℓ (ellLvl_pos hℓ.pos n)
    ext a b
    set col_b := (galoisTorsionRep (Ψ_an (n + 1)) σ).val.mulVec (Pi.single b 1)
    have hpt_hi : Point.map σ.toAlgHom (Ψ_an (n + 1) (Pi.single b 1)).1 =
        (Ψ_an (n + 1) col_b).1 :=
      (galoisTorsionRep_mulVec_iff (Ψ_an (n + 1)) σ (Pi.single b 1) col_b).mp rfl
    have hpt_lo := congrArg (fun P ↦ ℓ • P) hpt_hi
    rw [← map_nsmul] at hpt_lo
    have hlhs : ℓ • (Ψ_an (n + 1) (Pi.single b 1)).1 = (Ψ_an n (Pi.single b 1)).1 := by
      have h1 := D₀.div_nsmul_torsionHom hdvd (Pi.single b (1 : ZMod (ellLvl ℓ (n + 1))))
      rw [hquot] at h1
      refine h1.trans (congrArg Subtype.val (congrArg (D₀.torsionHom (ellLvl ℓ n)) ?_))
      ext j; by_cases hj : j = b <;> simp [hj]
    have hrhs : ℓ • (Ψ_an (n + 1) col_b).1 = (Ψ_an n (fun j ↦ φ (col_b j))).1 := by
      have h1 := D₀.div_nsmul_torsionHom hdvd col_b
      rwa [hquot] at h1
    rw [hlhs, hrhs] at hpt_lo
    have hmv_lo := (galoisTorsionRep_mulVec_iff (Ψ_an n) σ (Pi.single b 1)
      (fun j ↦ φ (col_b j))).mpr hpt_lo
    have ha := congrFun hmv_lo a
    rw [Matrix.mulVec_single_one] at ha
    have hcol_a : col_b a = (galoisTorsionRep (Ψ_an (n + 1)) σ).val a b := by
      dsimp [col_b]; rw [Matrix.mulVec_single_one]; rfl
    change φ ((galoisTorsionRep (Ψ_an (n + 1)) σ).val a b) =
      (galoisTorsionRep (Ψ_an n) σ).val a b
    rw [← hcol_a]; exact ha.symm
  have hσ₁_pow_negI : ∀ n : ℕ,
      (galoisTorsionRep (Ψ_an n) ((σ₁ ^ (ℓ ^ n) : GK L) : GQ)).val = -1 := by
    intro n
    have hpow := neg_one_pow_lift_prime_pow hℓ hℓ_odd
      (fun k ↦ (galoisTorsionRep (Ψ_an k) (σ₁ : GQ)).val)
      hσ₁_0 (hrep_compat (σ₁ : GQ)) n
    rw [Subgroup.coe_pow, map_pow, Units.val_pow_eq_pow_val]
    exact hpow
  exact ⟨Ψ_an, hΨ_an_hom, hΨ_an0_sl2, hrep_compat, σ₁, hσ₁_0, hσ₁_pow_negI⟩

set_option maxHeartbeats 1200000 in
/-- **Bashmakov–Sah Arbitrary-Level Kummer Target Realization Over Any Number Field `L`**:
Realizes arbitrary torsion-shift tuples `target : Fin R_dim → (Fin 2 → ZMod (ellLvl ℓ n))` at all
levels `ellLvl ℓ n = ℓ ^ (n + 1)` inside `ker(ρ_{E, ellLvl ℓ n}) ≤ GK L`. -/
theorem bashmakov_sah_target_exists_nf
    {L : IntermediateField ℚ ℂ} [NumberField L]
    {A B : ℤ} [(shortWeierstrassCurve (A : ℚ) (B : ℚ)).IsElliptic]
    {ω₁ : ℝ} (hω₁ : 0 < ω₁) (τ : UpperHalfPlane)
    (hA_τ : scaleLam ω₁ ^ 4 * tateShortA (cexp (2 * Real.pi * I * (τ : ℂ))) = (A : ℂ))
    (hB_τ : scaleLam ω₁ ^ 6 * tateShortB (cexp (2 * Real.pi * I * (τ : ℂ))) = (B : ℂ))
    {R_dim : ℕ} (hR : 0 < R_dim)
    {B_pts : Fin R_dim → (shortWeierstrassCurve (A : L) (B : L)).toAffine.Point}
    (D : ∀ a : Fin R_dim, AnalyticPointDataNF L A B hω₁ τ hA_τ hB_τ (B_pts a))
    {ℓ : ℕ} (hℓ : ℓ.Prime) [NeZero ℓ] (hℓ_ge5 : 5 ≤ ℓ)
    (hB_mod : ∀ (c : Fin R_dim → ZMod ℓ)
        (R_L : (shortWeierstrassCurve (A : L) (B : L)).toAffine.Point),
        ∑ a : Fin R_dim, (c a).val • B_pts a = ℓ • R_L → c = 0)
    (Ψ_an : ∀ n : ℕ,
      (Fin 2 → ZMod (ellLvl ℓ n)) ≃+
        torsionAddSubgroup
          (Affine.baseChange (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine qbar)
          (ellLvl ℓ n))
    (hΨ_an_hom : ∀ n : ℕ, (Ψ_an n).toAddMonoidHom = (D ⟨0, hR⟩).torsionHom (ellLvl ℓ n))
    (hΨ_an0_sl2 : ∀ s : SL(2, ZMod ℓ), ∃ σ ∈ GK L, galoisTorsionRep (Ψ_an 0) σ = sl2ToGL s)
    (hrep_compat : ∀ (σ : GQ) (n : ℕ),
      (galoisTorsionRep (Ψ_an (n + 1)) σ).val.map
        (ZMod.castHom (ellLvl_dvd_succ ℓ n) (ZMod (ellLvl ℓ n))) =
      (galoisTorsionRep (Ψ_an n) σ).val)
    (σ₁ : GK L)
    (hσ₁_pow_negI : ∀ n : ℕ,
      (galoisTorsionRep (Ψ_an n) ((σ₁ ^ (ℓ ^ n) : GK L) : GQ)).val = -1) :
    ∀ (n : ℕ) (target : Fin R_dim → (Fin 2 → ZMod (ellLvl ℓ n))),
      ∃ h : GK L,
        (∀ T ∈ torsionAddSubgroup
            (Affine.baseChange (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine qbar)
            (ellLvl ℓ n),
          Point.map (W' := (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine)
            (h : GQ).toAlgHom T = T) ∧
        (∀ a : Fin R_dim,
          Point.map (W' := (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine)
              (h : GQ).toAlgHom ((D a).divPt (ellLvl ℓ n)) =
            (D a).divPt (ellLvl ℓ n) + (Ψ_an n (target a)).1) := by
  classical
  have : Fact ℓ.Prime := ⟨hℓ⟩
  let E := shortWeierstrassCurve (A : ℚ) (B : ℚ)
  let D₀ := D ⟨0, hR⟩
  have hΨ_apply : ∀ (m : ℕ) (v : Fin 2 → ZMod (ellLvl ℓ m)),
      Ψ_an m v = D₀.torsionHom (ellLvl ℓ m) v :=
    fun m v ↦ DFunLike.congr_fun (hΨ_an_hom m) v
  let H_sub : ∀ n : ℕ, Subgroup (GK L) := fun n ↦
    ((galoisTorsionRep (Ψ_an n)).comp (GK L).subtype).ker
  have hdiv_shift_tors : ∀ (n : ℕ) (g : GK L) (i : Fin R_dim),
      Point.map (W' := E.toAffine) (g : GQ).toAlgHom ((D i).divPt (ellLvl ℓ n)) -
        (D i).divPt (ellLvl ℓ n) ∈
      torsionAddSubgroup (Affine.baseChange E.toAffine qbar) (ellLvl ℓ n) := by
    intro n g i
    change (ellLvl ℓ n) • (Point.map (g : GQ).toAlgHom ((D i).divPt (ellLvl ℓ n)) -
      (D i).divPt (ellLvl ℓ n)) = 0
    have h1 : (ellLvl ℓ n) • Point.map (g : GQ).toAlgHom ((D i).divPt (ellLvl ℓ n)) =
        (ellLvl ℓ n) • (D i).divPt (ellLvl ℓ n) := by
      rw [← map_nsmul, (D i).nsmul_divPt, point_map_toQbarPointNF L A B g (B_pts i)]
    have hsub_add : Point.map (g : GQ).toAlgHom ((D i).divPt (ellLvl ℓ n)) =
        (Point.map (g : GQ).toAlgHom ((D i).divPt (ellLvl ℓ n)) - (D i).divPt (ellLvl ℓ n)) +
          (D i).divPt (ellLvl ℓ n) := by abel
    have h2 := congrArg (fun X ↦ (ellLvl ℓ n) • X) hsub_add
    rw [nsmul_add, h1] at h2
    exact add_right_cancel (h2.symm.trans (zero_add _).symm)
  let kumVec : ∀ (n : ℕ), GK L → Fin R_dim → (Fin 2 → ZMod (ellLvl ℓ n)) :=
    fun n g i ↦
      (Ψ_an n).symm ⟨Point.map (W' := E.toAffine) (g : GQ).toAlgHom ((D i).divPt (ellLvl ℓ n)) -
        (D i).divPt (ellLvl ℓ n), hdiv_shift_tors n g i⟩
  have hkumVec_spec : ∀ (n : ℕ) (g : GK L) (i : Fin R_dim),
      Point.map (W' := E.toAffine) (g : GQ).toAlgHom ((D i).divPt (ellLvl ℓ n)) =
        (D i).divPt (ellLvl ℓ n) + (Ψ_an n (kumVec n g i)).1 := by
    intro n g i
    dsimp [kumVec]; rw [(Ψ_an n).apply_symm_apply]; dsimp; abel
  have hH_fix_tors : ∀ (n : ℕ) {h : GK L}, h ∈ H_sub n →
      ∀ T ∈ torsionAddSubgroup (Affine.baseChange E.toAffine qbar) (ellLvl ℓ n),
        Point.map (W' := E.toAffine) (h : GQ).toAlgHom T = T := by
    intro n h hh T hT
    obtain ⟨v, hv⟩ := (Ψ_an n).surjective ⟨T, hT⟩
    have hv1 : (Ψ_an n v).1 = T := congrArg Subtype.val hv
    rw [← hv1]
    apply (galoisTorsionRep_mulVec_iff (Ψ_an n) (h : GQ) v v).mp
    have hrep1 : galoisTorsionRep (Ψ_an n) (h : GQ) = 1 := hh
    rw [hrep1]; simp
  have hH_desc : ∀ {k m : ℕ}, k ≤ m → ∀ {g : GK L}, g ∈ H_sub m → g ∈ H_sub k := by
    intro k m hkm
    induction m, hkm using Nat.le_induction with
    | base => exact fun hg ↦ hg
    | succ m _ ihm =>
      intro g hg
      apply ihm
      change galoisTorsionRep (Ψ_an m) (g : GQ) = 1
      apply Units.ext
      rw [← hrep_compat (g : GQ) m]
      have hm1 : (galoisTorsionRep (Ψ_an (m + 1)) (g : GQ)).val = 1 :=
        congrArg Units.val (hg : galoisTorsionRep (Ψ_an (m + 1)) (g : GQ) = 1)
      rw [hm1]
      ext a' b'
      let φ := ZMod.castHom (ellLvl_dvd_succ ℓ m) (ZMod (ellLvl ℓ m))
      change φ ((1 : Matrix (Fin 2) (Fin 2) _) a' b') = (1 : Matrix (Fin 2) (Fin 2) _) a' b'
      by_cases hab : a' = b'
      · subst hab; simp
      · simp [Matrix.one_apply_ne hab]
  have hH_le_0 : ∀ (n : ℕ) {h : GK L}, h ∈ H_sub n → h ∈ H_sub 0 :=
    fun n _ hh ↦ hH_desc (Nat.zero_le n) hh
  have hkumVec_cocycle : ∀ (n : ℕ) (g₁' g₂' : GK L) (i : Fin R_dim),
      kumVec n (g₁' * g₂') i =
        kumVec n g₁' i +
          (galoisTorsionRep (Ψ_an n) (g₁' : GQ)).val.mulVec (kumVec n g₂' i) := by
    intro n g₁' g₂' i
    apply (Ψ_an n).injective
    apply Subtype.ext
    rw [map_add, AddSubgroup.coe_add]
    have hact : Point.map (W' := E.toAffine) ((g₁' * g₂' : GK L) : GQ).toAlgHom
        ((D i).divPt (ellLvl ℓ n)) =
        Point.map (g₁' : GQ).toAlgHom
          (Point.map (g₂' : GQ).toAlgHom ((D i).divPt (ellLvl ℓ n))) := by
      set P₀ := (D i).divPt (ellLvl ℓ n)
      cases P₀ with
      | zero =>
        change Point.map ((g₁' * g₂' : GK L) : GQ).toAlgHom 0 =
          Point.map (g₁' : GQ).toAlgHom (Point.map (g₂' : GQ).toAlgHom 0)
        rw [Point.map_zero, Point.map_zero, Point.map_zero]
      | some x y hns =>
        rw [Point.map_some, Point.map_some, Point.map_some]; rfl
    have hmv : Point.map (g₁' : GQ).toAlgHom (Ψ_an n (kumVec n g₂' i)).1 =
        (Ψ_an n ((galoisTorsionRep (Ψ_an n) (g₁' : GQ)).val.mulVec (kumVec n g₂' i))).1 :=
      (galoisTorsionRep_mulVec_iff (Ψ_an n) (g₁' : GQ) (kumVec n g₂' i) _).mp rfl
    have h1 := hkumVec_spec n (g₁' * g₂') i
    rw [hact, hkumVec_spec n g₂' i, map_add, hkumVec_spec n g₁' i, hmv] at h1
    calc (Ψ_an n (kumVec n (g₁' * g₂') i)).1
        = ((D i).divPt (ellLvl ℓ n) + (Ψ_an n (kumVec n (g₁' * g₂') i)).1) -
            (D i).divPt (ellLvl ℓ n) := by abel
      _ = ((D i).divPt (ellLvl ℓ n) + (Ψ_an n (kumVec n g₁' i)).1 +
            (Ψ_an n ((galoisTorsionRep (Ψ_an n) (g₁' : GQ)).val.mulVec (kumVec n g₂' i))).1) -
            (D i).divPt (ellLvl ℓ n) := by rw [← h1]
      _ = _ := by abel
  have hkumVec_H_add : ∀ (n : ℕ) {h₁ : GK L} (h₂ : GK L), h₁ ∈ H_sub n →
      kumVec n (h₁ * h₂) = kumVec n h₁ + kumVec n h₂ := by
    intro n h₁ h₂ hh₁
    ext i j
    have hc := hkumVec_cocycle n h₁ h₂ i
    have hr1 : (galoisTorsionRep (Ψ_an n) (h₁ : GQ)).val = 1 :=
      congrArg Units.val (hh₁ : galoisTorsionRep (Ψ_an n) (h₁ : GQ) = 1)
    rw [hr1, Matrix.one_mulVec] at hc
    exact congrFun hc j
  have hkumVec_one : ∀ n : ℕ, kumVec n 1 = 0 := by
    intro n
    have h := hkumVec_H_add n 1 (H_sub n).one_mem
    rw [mul_one] at h
    exact add_right_cancel (h.symm.trans (zero_add _).symm)
  have hkumVec_H_pow : ∀ (n : ℕ) {h : GK L}, h ∈ H_sub n → ∀ m : ℕ,
      kumVec n (h ^ m) = m • kumVec n h := by
    intro n h hh m
    induction m with
    | zero => rw [pow_zero, zero_nsmul, hkumVec_one]
    | succ m ihm => rw [pow_succ', hkumVec_H_add n (h ^ m) hh, ihm, succ_nsmul']
  have hkumVec_compat : ∀ (n : ℕ) (g : GK L) (i : Fin R_dim) (j : Fin 2),
      (kumVec (n + 1) g i j).cast = kumVec n g i j := by
    intro n g i j
    have hdvd : ellLvl ℓ n ∣ ellLvl ℓ (n + 1) := ellLvl_dvd_succ ℓ n
    have hquot : ellLvl ℓ (n + 1) / ellLvl ℓ n = ℓ :=
      Nat.mul_div_right ℓ (ellLvl_pos hℓ.pos n)
    have hhi := congrArg (fun P ↦ ℓ • P) (hkumVec_spec (n + 1) g i)
    have hdiv_lo : ℓ • (D i).divPt (ellLvl ℓ (n + 1)) = (D i).divPt (ellLvl ℓ n) := by
      have h1 := (D i).div_nsmul_divPt hdvd
      rwa [hquot] at h1
    have htors_lo : ℓ • (Ψ_an (n + 1) (kumVec (n + 1) g i)).1 =
        (Ψ_an n (fun b ↦ (kumVec (n + 1) g i b).cast)).1 := by
      have h1 := D₀.div_nsmul_torsionHom hdvd (kumVec (n + 1) g i)
      rw [hquot] at h1
      rwa [hΨ_apply (n + 1), hΨ_apply n]
    rw [← map_nsmul, nsmul_add, hdiv_lo, htors_lo, hkumVec_spec n g i] at hhi
    have heq_pt : (Ψ_an n (kumVec n g i)).1 =
        (Ψ_an n (fun b ↦ (kumVec (n + 1) g i b).cast)).1 :=
      add_left_cancel hhi
    have heq_vec : kumVec n g i = fun b ↦ (kumVec (n + 1) g i b).cast :=
      (Ψ_an n).injective (Subtype.ext heq_pt)
    exact (congrFun heq_vec j).symm
  have hsurj_level0 : ∀ n : ℕ,
      ∀ target : Fin R_dim → (Fin 2 → ZMod ℓ), ∃ h ∈ H_sub n, kumVec 0 h = target := by
    intro n
    let W_n : Submodule (ZMod ℓ) (Fin R_dim → Fin 2 → ZMod ℓ) :=
      { carrier := kumVec 0 '' (H_sub n : Set (GK L))
        zero_mem' := ⟨1, (H_sub n).one_mem, hkumVec_one 0⟩
        add_mem' := by
          rintro _ _ ⟨h₁, hh₁, rfl⟩ ⟨h₂, hh₂, rfl⟩
          exact ⟨h₁ * h₂, (H_sub n).mul_mem hh₁ hh₂,
            hkumVec_H_add 0 h₂ (hH_le_0 n hh₁)⟩
        smul_mem' := by
          rintro c _ ⟨h, hh, rfl⟩
          refine ⟨h ^ c.val, (H_sub n).pow_mem hh c.val, ?_⟩
          rw [hkumVec_H_pow 0 (hH_le_0 n hh) c.val]
          ext i j
          simp [Pi.smul_apply, smul_eq_mul, nsmul_eq_mul] }
    have hW_sl2 : ∀ (s : SL(2, ZMod ℓ)) {w : Fin R_dim → Fin 2 → ZMod ℓ}, w ∈ W_n →
        (fun i ↦ s.1.mulVec (w i)) ∈ W_n := by
      rintro s _ ⟨h, hh, rfl⟩
      obtain ⟨σ_gq, hσ_mem, hσ_rep⟩ := hΨ_an0_sl2 s
      let σ : GK L := ⟨σ_gq, hσ_mem⟩
      have hconj_mem : σ * h * σ⁻¹ ∈ H_sub n := by
        change galoisTorsionRep (Ψ_an n) (((σ * h * σ⁻¹ : GK L) : GQ)) = 1
        rw [Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_mul, map_inv]
        have hh1 : galoisTorsionRep (Ψ_an n) (h : GQ) = 1 := hh
        rw [hh1, mul_one, mul_inv_cancel]
      refine ⟨σ * h * σ⁻¹, hconj_mem, ?_⟩
      ext i j
      have hc1 := hkumVec_cocycle 0 (σ * h) (σ⁻¹) i
      have hc2 := hkumVec_cocycle 0 σ h i
      have hh0 : (galoisTorsionRep (Ψ_an 0) (h : GQ)).val = 1 :=
        congrArg Units.val (hH_le_0 n hh : galoisTorsionRep (Ψ_an 0) (h : GQ) = 1)
      have hc_inv := hkumVec_cocycle 0 σ (σ⁻¹) i
      rw [mul_inv_cancel, hkumVec_one 0] at hc_inv
      have hsum0 : kumVec 0 σ i +
          (galoisTorsionRep (Ψ_an 0) (σ : GQ)).val.mulVec (kumVec 0 (σ⁻¹) i) = 0 := hc_inv.symm
      rw [Subgroup.coe_mul, map_mul, Units.val_mul, hh0, Matrix.mul_one, hc2,
        add_right_comm, hsum0, zero_add] at hc1
      have hs_eq : (galoisTorsionRep (Ψ_an 0) (σ : GQ)).val = s.1 := by
        change (galoisTorsionRep (Ψ_an 0) σ_gq).val = s.1
        rw [hσ_rep]; rfl
      rw [hs_eq] at hc1
      exact congrFun hc1 j
    suffices htop : W_n = ⊤ by
      intro target
      have hmem : target ∈ W_n := htop ▸ Submodule.mem_top
      exact hmem
    by_contra hne_top
    have hnt : Nontrivial ((Fin R_dim → Fin 2 → ZMod ℓ) ⧸ W_n) :=
      Submodule.Quotient.nontrivial_iff.mpr hne_top
    obtain ⟨x_q, hx_q⟩ := exists_ne (0 : (Fin R_dim → Fin 2 → ZMod ℓ) ⧸ W_n)
    let b_q := Module.Free.chooseBasis (ZMod ℓ) ((Fin R_dim → Fin 2 → ZMod ℓ) ⧸ W_n)
    have hrepr_ne0 : b_q.repr x_q ≠ 0 := fun h0 ↦
      hx_q (b_q.repr.injective (h0.trans (map_zero _).symm))
    obtain ⟨idx, hidx⟩ := Finsupp.ne_iff.mp hrepr_ne0
    let φ_quot : ((Fin R_dim → Fin 2 → ZMod ℓ) ⧸ W_n) →ₗ[ZMod ℓ] ZMod ℓ :=
      (Finsupp.lapply idx).comp b_q.repr.toLinearMap
    let φ_lin : (Fin R_dim → Fin 2 → ZMod ℓ) →ₗ[ZMod ℓ] ZMod ℓ := φ_quot.comp (Submodule.mkQ W_n)
    obtain ⟨v₀, hv₀_mk⟩ := Submodule.Quotient.mk_surjective W_n x_q
    have hφ_v₀ : φ_lin v₀ ≠ 0 := by
      change (b_q.repr (Submodule.Quotient.mk v₀)) idx ≠ 0
      rw [hv₀_mk]; exact hidx
    have hφ_W : ∀ w ∈ W_n, φ_lin w = 0 := by
      intro w hw
      change φ_quot (Submodule.Quotient.mk w) = 0
      rw [(Submodule.Quotient.mk_eq_zero W_n).mpr hw, map_zero]
    let e_basis (i : Fin R_dim) (b : Fin 2) : Fin R_dim → Fin 2 → ZMod ℓ :=
      fun i' b' ↦ if i' = i ∧ b' = b then 1 else 0
    let a : Fin R_dim → (Fin 2 → ZMod ℓ) := fun i b ↦ φ_lin (e_basis i b)
    have hφ_expand : ∀ w : Fin R_dim → Fin 2 → ZMod ℓ,
        φ_lin w = ∑ i : Fin R_dim, (a i 0 * w i 0 + a i 1 * w i 1) := by
      intro w
      have hw_eq : w = ∑ i : Fin R_dim,
          (w i 0 • e_basis i 0 + w i 1 • e_basis i 1) := by
        ext i b
        simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rw [Finset.sum_eq_single i]
        · fin_cases b <;> simp [e_basis]
        · intro i' _ hi'; simp [e_basis, hi'.symm]
        · intro hi; exact (hi (Finset.mem_univ i)).elim
      conv_lhs => rw [hw_eq]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm (w i 0),
        mul_comm (w i 1)]
    have ha_ne0 : ∃ i : Fin R_dim, a i 0 ≠ 0 ∨ a i 1 ≠ 0 := by
      by_contra h_all0
      simp only [not_exists, not_or, Classical.not_not] at h_all0
      apply hφ_v₀
      rw [hφ_expand]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [(h_all0 i).1, (h_all0 i).2, zero_mul, zero_mul, add_zero]
    have h2_ne0 : (2 : ZMod ℓ) ≠ 0 := by
      change ((2 : ℕ) : ZMod ℓ) ≠ 0
      rw [Ne, ZMod.natCast_eq_zero_iff]
      exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
    have h3_ne0 : (3 : ZMod ℓ) ≠ 0 := by
      change ((3 : ℕ) : ZMod ℓ) ≠ 0
      rw [Ne, ZMod.natCast_eq_zero_iff]
      exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
    let t_2 : SL(2, ZMod ℓ) := ⟨!![(2 : ZMod ℓ), 0; 0, (2 : ZMod ℓ)⁻¹], by
      rw [Matrix.det_fin_two]; simp [mul_inv_cancel₀ h2_ne0]⟩
    let u_swap : SL(2, ZMod ℓ) := ⟨!![(0 : ZMod ℓ), -1; 1, 0], by
      rw [Matrix.det_fin_two]; simp⟩
    have hsplit_W : ∀ w ∈ W_n,
        (∑ i : Fin R_dim, a i 0 * w i 0 = 0) ∧ (∑ i : Fin R_dim, a i 1 * w i 1 = 0) := by
      intro w hw
      have hw0 := hφ_W w hw
      rw [hφ_expand] at hw0
      have htw := hφ_W _ (hW_sl2 t_2 hw)
      rw [hφ_expand] at htw
      have htw_simp : (∑ i : Fin R_dim,
          (a i 0 * (t_2.1.mulVec (w i) 0) + a i 1 * (t_2.1.mulVec (w i) 1))) =
          (2 : ZMod ℓ) * (∑ i : Fin R_dim, a i 0 * w i 0) +
            (2 : ZMod ℓ)⁻¹ * (∑ i : Fin R_dim, a i 1 * w i 1) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        dsimp [t_2]
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        ring
      rw [htw_simp] at htw
      have hsum_add : (∑ i : Fin R_dim, a i 0 * w i 0) + (∑ i : Fin R_dim, a i 1 * w i 1) = 0 := by
        rw [← Finset.sum_add_distrib]; exact hw0
      have h3 : (3 : ZMod ℓ) * (∑ i : Fin R_dim, a i 0 * w i 0) = 0 := by
        have hmul2 : (2 : ZMod ℓ) * ((2 : ZMod ℓ) * (∑ i : Fin R_dim, a i 0 * w i 0) +
            (2 : ZMod ℓ)⁻¹ * (∑ i : Fin R_dim, a i 1 * w i 1)) = 0 := by
          rw [htw, mul_zero]
        have h2inv : (2 : ZMod ℓ) * ((2 : ZMod ℓ)⁻¹ * (∑ i : Fin R_dim, a i 1 * w i 1)) =
            ∑ i : Fin R_dim, a i 1 * w i 1 := by
          rw [← mul_assoc, mul_inv_cancel₀ h2_ne0, one_mul]
        rw [mul_add, h2inv] at hmul2
        have hsub : (2 : ZMod ℓ) * ((2 : ZMod ℓ) * ∑ i : Fin R_dim, a i 0 * w i 0) -
            ∑ i : Fin R_dim, a i 0 * w i 0 = 0 := by
          linear_combination hmul2 - hsum_add
        have h3_eq : (2 : ZMod ℓ) * ((2 : ZMod ℓ) * ∑ i : Fin R_dim, a i 0 * w i 0) -
            ∑ i : Fin R_dim, a i 0 * w i 0 = (3 : ZMod ℓ) * ∑ i : Fin R_dim, a i 0 * w i 0 := by
          ring
        rwa [← h3_eq]
      have hs0 : ∑ i : Fin R_dim, a i 0 * w i 0 = 0 := (mul_eq_zero.mp h3).resolve_left h3_ne0
      have hs1 : ∑ i : Fin R_dim, a i 1 * w i 1 = 0 := by linear_combination hsum_add - hs0
      exact ⟨hs0, hs1⟩
    obtain ⟨c, hc_ne0, hc_orth⟩ : ∃ c : Fin R_dim → ZMod ℓ, c ≠ 0 ∧
        ∀ w ∈ W_n, ∑ i : Fin R_dim, c i • w i = 0 := by
      obtain ⟨i_nz, hi_nz⟩ := ha_ne0
      rcases hi_nz with ha0 | ha1
      · refine ⟨fun i ↦ a i 0, fun h0 ↦ ha0 (congrFun h0 i_nz), fun w hw ↦ ?_⟩
        have hs0 := (hsplit_W w hw).1
        have hsw := (hsplit_W _ (hW_sl2 u_swap hw)).1
        have hsw_eq : (∑ i : Fin R_dim, a i 0 * (u_swap.1.mulVec (w i) 0)) =
            -(∑ i : Fin R_dim, a i 0 * w i 1) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          dsimp [u_swap]
          simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
          ring
        rw [hsw_eq, neg_eq_zero] at hsw
        ext b
        rw [Finset.sum_apply]
        fin_cases b
        · simpa [Pi.smul_apply] using hs0
        · simpa [Pi.smul_apply] using hsw
      · refine ⟨fun i ↦ a i 1, fun h0 ↦ ha1 (congrFun h0 i_nz), fun w hw ↦ ?_⟩
        have hs1 := (hsplit_W w hw).2
        have hsw := (hsplit_W _ (hW_sl2 u_swap hw)).2
        have hsw_eq : (∑ i : Fin R_dim, a i 1 * (u_swap.1.mulVec (w i) 1)) =
            ∑ i : Fin R_dim, a i 1 * w i 0 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          dsimp [u_swap]
          simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
          ring
        rw [hsw_eq] at hsw
        ext b
        rw [Finset.sum_apply]
        fin_cases b
        · simpa [Pi.smul_apply] using hsw
        · simpa [Pi.smul_apply] using hs1
    set P_c : (Affine.baseChange E.toAffine qbar).Point :=
      ∑ i : Fin R_dim, (c i).val • (D i).divPt ℓ
    have hℓ_Pc : ℓ • P_c =
        toQbarPointNF L A B (∑ i : Fin R_dim, (c i).val • B_pts i) := by
      dsimp [P_c]
      rw [Finset.smul_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← mul_nsmul', mul_comm, mul_nsmul', (D i).nsmul_divPt, map_nsmul]
    have hPc_H_fixed : ∀ {h : GK L}, h ∈ H_sub n →
        Point.map (W' := E.toAffine) (h : GQ).toAlgHom P_c = P_c := by
      intro h hh
      dsimp [P_c]
      rw [map_sum]
      have hdiff : (∑ i : Fin R_dim, Point.map (W' := E.toAffine) (h : GQ).toAlgHom
          ((c i).val • (D i).divPt ℓ)) =
          (∑ i : Fin R_dim, (c i).val • (D i).divPt ℓ) +
            (Ψ_an 0 (∑ i : Fin R_dim, c i • kumVec 0 h i)).1 := by
        have hsmul_eq : (∑ i : Fin R_dim, c i • kumVec 0 h i) =
            ∑ i : Fin R_dim, (c i).val • kumVec 0 h i := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          ext b; simp [Pi.smul_apply, smul_eq_mul, nsmul_eq_mul]
        have hcoe_sum : (Ψ_an 0 (∑ i : Fin R_dim, c i • kumVec 0 h i)).1 =
            ∑ i : Fin R_dim, (Ψ_an 0 ((c i).val • kumVec 0 h i)).1 := by
          rw [hsmul_eq, map_sum (Ψ_an 0)]
          exact map_sum (AddSubgroup.subtype _) _ _
        rw [hcoe_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_nsmul, hkumVec_spec 0 h i, nsmul_add, map_nsmul, AddSubgroup.coe_nsmul]
      have horth0 : ∑ i : Fin R_dim, c i • kumVec 0 h i = 0 :=
        hc_orth (kumVec 0 h) ⟨h, hh, rfl⟩
      rw [hdiff, horth0, map_zero, AddSubgroup.coe_zero, add_zero]
    set σ_n : GK L := σ₁ ^ (ℓ ^ n)
    have hσ_n_negI_n : (galoisTorsionRep (Ψ_an n) (σ_n : GQ)).val = -1 := hσ₁_pow_negI n
    have hσ_n_negI_0 : (galoisTorsionRep (Ψ_an 0) (σ_n : GQ)).val = -1 := by
      have hdesc : ∀ k : ℕ,
          (galoisTorsionRep (Ψ_an k) (σ_n : GQ)).val = -1 →
          (galoisTorsionRep (Ψ_an 0) (σ_n : GQ)).val = -1 := by
        intro k
        induction k with
        | zero => exact id
        | succ k ih =>
          intro hk1
          apply ih
          rw [← hrep_compat (σ_n : GQ) k, hk1]
          ext a' b'
          let φ := ZMod.castHom (ellLvl_dvd_succ ℓ k) (ZMod (ellLvl ℓ k))
          change φ ((-1 : Matrix (Fin 2) (Fin 2) _) a' b') = (-1 : Matrix (Fin 2) (Fin 2) _) a' b'
          by_cases hab : a' = b' <;> simp [hab]
      exact hdesc n hσ_n_negI_n
    have hσ_n_act_tors0 : ∀ T ∈ torsionAddSubgroup (Affine.baseChange E.toAffine qbar) ℓ,
        Point.map (W' := E.toAffine) (σ_n : GQ).toAlgHom T = -T := by
      intro T hT
      obtain ⟨v, hv⟩ := (Ψ_an 0).surjective ⟨T, hT⟩
      have hv1 : (Ψ_an 0 v).1 = T := congrArg Subtype.val hv
      have hneg1 : (Ψ_an 0 (-v)).1 = -(Ψ_an 0 v).1 := by rw [map_neg, AddSubgroup.coe_neg]
      rw [← hv1, ← hneg1]
      apply (galoisTorsionRep_mulVec_iff (Ψ_an 0) (σ_n : GQ) v (-v)).mp
      rw [hσ_n_negI_0]
      ext b; fin_cases b <;> simp
    have hPc_shift_tors : ∀ g : GK L,
        Point.map (W' := E.toAffine) (g : GQ).toAlgHom P_c - P_c ∈
          torsionAddSubgroup (Affine.baseChange E.toAffine qbar) ℓ := by
      intro g
      change ℓ • (Point.map (g : GQ).toAlgHom P_c - P_c) = 0
      have h1 : ℓ • Point.map (g : GQ).toAlgHom P_c = ℓ • P_c := by
        rw [← map_nsmul, hℓ_Pc, point_map_toQbarPointNF L A B g _]
      have hsub_add : Point.map (g : GQ).toAlgHom P_c =
          (Point.map (g : GQ).toAlgHom P_c - P_c) + P_c := by abel
      have h2 := congrArg (fun X ↦ ℓ • X) hsub_add
      rw [nsmul_add, h1] at h2
      exact add_right_cancel (h2.symm.trans (zero_add _).symm)
    set m_half : ℕ := (ℓ + 1) / 2
    have hm_half_eq : 2 * m_half = ℓ + 1 := by
      have hodd : Odd ℓ := hℓ.odd_of_ne_two (by omega)
      obtain ⟨k, hk⟩ := hodd
      dsimp [m_half]; omega
    set T₁ : (Affine.baseChange E.toAffine qbar).Point :=
      Point.map (W' := E.toAffine) (σ_n : GQ).toAlgHom P_c - P_c
    have hT₁_tors : T₁ ∈ torsionAddSubgroup (Affine.baseChange E.toAffine qbar) ℓ :=
      hPc_shift_tors σ_n
    set R₀ : (Affine.baseChange E.toAffine qbar).Point := P_c + m_half • T₁
    have hℓ_R₀ : ℓ • R₀ =
        toQbarPointNF L A B (∑ i : Fin R_dim, (c i).val • B_pts i) := by
      dsimp [R₀]
      have hℓ_T₁ : ℓ • T₁ = 0 := hT₁_tors
      rw [nsmul_add, ← mul_nsmul', mul_comm, mul_nsmul', hℓ_T₁, smul_zero, add_zero, hℓ_Pc]
    have hR₀_GK_fixed : ∀ g : GK L,
        Point.map (W' := E.toAffine) (g : GQ).toAlgHom R₀ = R₀ := by
      intro g
      set h_g : GK L := g * σ_n * g⁻¹ * σ_n⁻¹
      have hh_g_mem : h_g ∈ H_sub n := by
        change galoisTorsionRep (Ψ_an n) (h_g : GQ) = 1
        apply Units.ext
        dsimp [h_g]
        rw [map_mul, map_mul, map_mul, map_inv, map_inv,
          Units.val_mul, Units.val_mul, Units.val_mul]
        have hinv_σ : ((galoisTorsionRep (Ψ_an n) (σ_n : GQ))⁻¹).val = -1 := by
          have hsq : galoisTorsionRep (Ψ_an n) (σ_n : GQ) *
              galoisTorsionRep (Ψ_an n) (σ_n : GQ) = 1 :=
            Units.ext (by rw [Units.val_mul, hσ_n_negI_n, neg_mul_neg, one_mul, Units.val_one])
          rw [inv_eq_of_mul_eq_one_right hsq, hσ_n_negI_n]
        rw [hσ_n_negI_n, hinv_σ]
        simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_one, neg_neg]
        rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
      have hmul_rel : g * σ_n = h_g * (σ_n * g) := by dsimp [h_g]; group
      have hact_comp : ∀ (u v : GK L) (P : (Affine.baseChange E.toAffine qbar).Point),
          Point.map (W' := E.toAffine) ((u * v : GK L) : GQ).toAlgHom P =
            Point.map (u : GQ).toAlgHom (Point.map (v : GQ).toAlgHom P) := by
        intro u v P
        cases P with
        | zero =>
          change Point.map ((u * v : GK L) : GQ).toAlgHom 0 =
            Point.map (u : GQ).toAlgHom (Point.map (v : GQ).toAlgHom 0)
          rw [Point.map_zero, Point.map_zero, Point.map_zero]
        | some x y hns => rw [Point.map_some, Point.map_some, Point.map_some]; rfl
      set U_g := Point.map (W' := E.toAffine) (g : GQ).toAlgHom P_c - P_c
      have hUg_tors : U_g ∈ torsionAddSubgroup (Affine.baseChange E.toAffine qbar) ℓ :=
        hPc_shift_tors g
      have hg_Pc : Point.map (W' := E.toAffine) (g : GQ).toAlgHom P_c = P_c + U_g := by
        dsimp [U_g]; abel
      have hσn_g_Pc : Point.map (W' := E.toAffine) ((g * σ_n : GK L) : GQ).toAlgHom P_c =
          P_c + T₁ - U_g := by
        rw [hmul_rel, hact_comp h_g (σ_n * g), hact_comp σ_n g, hg_Pc, map_add,
          hσ_n_act_tors0 U_g hUg_tors]
        have hσ_Pc : Point.map (W' := E.toAffine) (σ_n : GQ).toAlgHom P_c = P_c + T₁ := by
          dsimp [T₁]; abel
        rw [hσ_Pc, map_add, map_add, hPc_H_fixed hh_g_mem,
          hH_fix_tors 0 (hH_le_0 n hh_g_mem) T₁ hT₁_tors, map_neg,
          hH_fix_tors 0 (hH_le_0 n hh_g_mem) U_g hUg_tors]
        abel
      have hg_T₁ : Point.map (W' := E.toAffine) (g : GQ).toAlgHom T₁ = T₁ - (2 : ℕ) • U_g := by
        change Point.map (W' := E.toAffine) (g : GQ).toAlgHom
          (Point.map (σ_n : GQ).toAlgHom P_c - P_c) = T₁ - (2 : ℕ) • U_g
        rw [map_sub, ← hact_comp g σ_n P_c, hσn_g_Pc, hg_Pc, two_nsmul]
        abel
      have hT₁_split : T₁ = (T₁ - (2 : ℕ) • U_g) + (2 : ℕ) • U_g := by abel
      have hm_T₁ : m_half • T₁ =
          m_half • (T₁ - (2 : ℕ) • U_g) + (ℓ + 1) • U_g := by
        conv_lhs => rhs; rw [hT₁_split]
        rw [nsmul_add, ← mul_nsmul', mul_comm m_half 2, hm_half_eq]
      have hℓ_Ug : ℓ • U_g = 0 := hUg_tors
      rw [add_nsmul, one_nsmul, hℓ_Ug, zero_add] at hm_T₁
      dsimp [R₀]
      rw [map_add, map_nsmul, hg_Pc, hg_T₁, hm_T₁]
      abel
    obtain ⟨R_L, hR_L⟩ : ∃ R_L : (shortWeierstrassCurve (A : L) (B : L)).toAffine.Point,
        toQbarPointNF L A B R_L = R₀ := by
      cases hR₀ : R₀ with
      | zero => exact ⟨0, map_zero _⟩
      | some x_qb y_qb hns_qb =>
        have hx_fix : ∀ g ∈ GK L, g x_qb = x_qb := by
          intro g hg
          have hpt := hR₀_GK_fixed ⟨g, hg⟩
          rw [hR₀, Point.map_some, Point.some.injEq] at hpt
          exact hpt.1
        have hy_fix : ∀ g ∈ GK L, g y_qb = y_qb := by
          intro g hg
          have hpt := hR₀_GK_fixed ⟨g, hg⟩
          rw [hR₀, Point.map_some, Point.some.injEq] at hpt
          exact hpt.2
        have hx_L : (x_qb : ℂ) ∈ L := (forall_GK_apply_eq_iff L).mp hx_fix
        have hy_L : (y_qb : ℂ) ∈ L := (forall_GK_apply_eq_iff L).mp hy_fix
        let xL : L := ⟨(x_qb : ℂ), hx_L⟩
        let yL : L := ⟨(y_qb : ℂ), hy_L⟩
        have hxL_incl : inclQbar L xL = x_qb := Subtype.ext rfl
        have hyL_incl : inclQbar L yL = y_qb := Subtype.ext rfl
        have hns_bc : (Affine.baseChange E.toAffine L).Nonsingular xL yL :=
          shortBaseChange_nonsingular_of_algHom_injective (inclQbar L)
            hxL_incl hyL_incl hns_qb
        let eqv := affineCurveEqPointEquiv (by
          ext <;> simp [E, Affine.baseChange, shortWeierstrassCurve] :
            Affine.baseChange E.toAffine L =
              (shortWeierstrassCurve (A : L) (B : L)).toAffine)
        refine ⟨eqv (Point.some xL yL hns_bc), ?_⟩
        dsimp [toQbarPointNF]
        change Point.map (inclQbar L) (eqv.symm (eqv (Point.some xL yL hns_bc))) = _
        rw [eqv.symm_apply_apply, Point.map_some]
        congr 1
    have hrel_L : ∑ i : Fin R_dim, (c i).val • B_pts i = ℓ • R_L := by
      apply toQbarPointNF_injective L A B
      rw [map_nsmul, hR_L, hℓ_R₀]
    exact hc_ne0 (hB_mod c R_L hrel_L)
  have hsurj_all : ∀ n : ℕ,
      ∀ target : Fin R_dim → (Fin 2 → ZMod (ellLvl ℓ n)),
        ∃ h ∈ H_sub n, kumVec n h = target := by
    intro n
    have hstep : ∀ (k : ℕ), k ≤ n →
        ∀ target : Fin R_dim → (Fin 2 → ZMod (ellLvl ℓ k)),
          ∃ h ∈ H_sub n, kumVec k h = target := by
      intro k hk_le
      induction k with
      | zero => exact hsurj_level0 n
      | succ k ih =>
        intro target
        have hk_le' : k ≤ n := Nat.le_of_succ_le hk_le
        let target_lo : Fin R_dim → (Fin 2 → ZMod (ellLvl ℓ k)) :=
          fun i b ↦ (target i b).cast
        obtain ⟨h₀, hh₀_mem, hh₀_eq⟩ := ih hk_le' target_lo
        let diff_hi : Fin R_dim → (Fin 2 → ZMod (ellLvl ℓ (k + 1))) :=
          target - kumVec (k + 1) h₀
        have hdiff_cast0 : ∀ (i : Fin R_dim) (b : Fin 2),
            ((diff_hi i b).cast : ZMod (ellLvl ℓ k)) = 0 := by
          intro i b
          dsimp [diff_hi]
          have hcast_sub : ((target i b - kumVec (k + 1) h₀ i b).cast : ZMod (ellLvl ℓ k)) =
              (target i b).cast - (kumVec (k + 1) h₀ i b).cast := by
            let φ := ZMod.castHom (ellLvl_dvd_succ ℓ k) (ZMod (ellLvl ℓ k))
            exact map_sub φ (target i b) (kumVec (k + 1) h₀ i b)
          rw [hcast_sub, hkumVec_compat k h₀ i b]
          have hlo := congrFun (congrFun hh₀_eq i) b
          dsimp [target_lo] at hlo
          rw [hlo, sub_self]
        have hdiff_dvd : ∀ (i : Fin R_dim) (b : Fin 2), ellLvl ℓ k ∣ (diff_hi i b).val := by
          intro i b
          have hc0 := hdiff_cast0 i b
          rw [ZMod.cast_eq_val, ZMod.natCast_eq_zero_iff] at hc0
          exact hc0
        let u : Fin R_dim → (Fin 2 → ZMod ℓ) :=
          fun i b ↦ (((diff_hi i b).val / ellLvl ℓ k : ℕ) : ZMod ℓ)
        obtain ⟨h₁, hh₁_mem, hh₁_eq⟩ := hsurj_level0 n u
        have hh₀_k1 : h₀ ∈ H_sub (k + 1) := hH_desc hk_le hh₀_mem
        have hh₁_k1 : h₁ ∈ H_sub (k + 1) := hH_desc hk_le hh₁_mem
        refine ⟨h₀ * h₁ ^ (ellLvl ℓ k),
          (H_sub n).mul_mem hh₀_mem ((H_sub n).pow_mem hh₁_mem _), ?_⟩
        rw [hkumVec_H_add (k + 1) _ hh₀_k1, hkumVec_H_pow (k + 1) hh₁_k1]
        have hcast_0 : ∀ (i : Fin R_dim) (b : Fin 2),
            ((kumVec (k + 1) h₁ i b).cast : ZMod ℓ) = u i b := by
          have hdesc_kum : ∀ (m : ℕ) (i : Fin R_dim) (b : Fin 2),
              ((kumVec m h₁ i b).cast : ZMod ℓ) = kumVec 0 h₁ i b := by
            intro m
            induction m with
            | zero => intro i b; exact ZMod.cast_id ℓ (kumVec 0 h₁ i b)
            | succ m ihm =>
              intro i b
              have hcomp : ((kumVec (m + 1) h₁ i b).cast : ZMod ℓ) =
                  (((kumVec (m + 1) h₁ i b).cast : ZMod (ellLvl ℓ m)).cast : ZMod ℓ) := by
                simp only [ZMod.cast_eq_val, ZMod.val_natCast]
                conv_lhs => rw [← Nat.div_add_mod (kumVec (m + 1) h₁ i b).val (ellLvl ℓ m)]
                push_cast
                have hm0 : ((ellLvl ℓ m : ℕ) : ZMod ℓ) = 0 :=
                  (ZMod.natCast_eq_zero_iff _ _).mpr (ellLvl_dvd_zero ℓ m)
                rw [hm0, zero_mul, zero_add]
              rw [hcomp, hkumVec_compat m h₁ i b, ihm i b]
          intro i b
          rw [hdesc_kum (k + 1) i b, hh₁_eq]
        have hpow_eq : (ellLvl ℓ k) • kumVec (k + 1) h₁ = diff_hi := by
          ext i b
          simp only [Pi.smul_apply, nsmul_eq_mul]
          have hc_eq := hcast_0 i b
          dsimp [u] at hc_eq
          rw [ZMod.cast_eq_val] at hc_eq
          have hdvd_ell : (ℓ : ℤ) ∣
              (((kumVec (k + 1) h₁ i b).val : ℤ) -
                (((diff_hi i b).val / ellLvl ℓ k : ℕ) : ℤ)) := by
            refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ ℓ).mp ?_
            rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast]
            exact sub_eq_zero.mpr hc_eq
          obtain ⟨q_z, hq_z⟩ := hdvd_ell
          have hmul_z : ((ellLvl ℓ k : ℕ) : ℤ) * ((kumVec (k + 1) h₁ i b).val : ℤ) -
              ((diff_hi i b).val : ℤ) = ((ellLvl ℓ (k + 1) : ℕ) : ℤ) * q_z := by
            have hdiv_z : ((ellLvl ℓ k : ℕ) : ℤ) *
                (((diff_hi i b).val / ellLvl ℓ k : ℕ) : ℤ) = ((diff_hi i b).val : ℤ) := by
              exact_mod_cast Nat.mul_div_cancel' (hdiff_dvd i b)
            have hpow_z : ((ellLvl ℓ k : ℕ) : ℤ) * (ℓ : ℤ) = ((ellLvl ℓ (k + 1) : ℕ) : ℤ) := by
              exact_mod_cast (ellLvl_succ ℓ k).symm
            calc ((ellLvl ℓ k : ℕ) : ℤ) * ((kumVec (k + 1) h₁ i b).val : ℤ) -
                  ((diff_hi i b).val : ℤ)
                = ((ellLvl ℓ k : ℕ) : ℤ) *
                    (((kumVec (k + 1) h₁ i b).val : ℤ) -
                      (((diff_hi i b).val / ellLvl ℓ k : ℕ) : ℤ)) := by
                    rw [mul_sub, hdiv_z]
              _ = ((ellLvl ℓ (k + 1) : ℕ) : ℤ) * q_z := by
                    rw [hq_z, ← mul_assoc, hpow_z]
          have hzero_zmod : (((ellLvl ℓ k : ℕ) : ZMod (ellLvl ℓ (k + 1))) *
              kumVec (k + 1) h₁ i b) - diff_hi i b = 0 := by
            have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (ellLvl ℓ (k + 1))).mpr ⟨q_z, hmul_z⟩
            push_cast at hz
            simpa only [ZMod.natCast_zmod_val] using hz
          exact sub_eq_zero.mp hzero_zmod
        rw [hpow_eq]; dsimp [diff_hi]; abel
    exact hstep n le_rfl
  intro n target
  obtain ⟨h, hh_H, hh_kum⟩ := hsurj_all n target
  exact ⟨h, hH_fix_tors n hh_H, fun i ↦ by rw [hkumVec_spec n h i, hh_kum]⟩

set_option maxHeartbeats 1200000 in
/-- **Joint Non-Solvable Bashmakov–Sah Heisenberg Isolation and `SL(2, ZMod ℓ)` Realization Over `GK L`**:
For *any* Galois number field `L : IntermediateField ℚ ℂ` (including non-solvable extensions) and
any `ℤ`-linearly independent tuple `B_pts : Fin R_dim → E_L.toAffine.Point` (`0 < R_dim`), selects
a prime `ℓ > max [L : ℚ] 5` and constructs analytic torsion bases `Ψ_an n`, `SL(2, ZMod ℓ)`
realization inside `GK L`, and Bashmakov–Sah Heisenberg commutators `τ₁, τ₀, γ_heis ∈ GK L`
isolating index `0 : Fin R_dim`. -/
theorem exists_bashmakov_sah_heisenberg_elements_nf
    (L : IntermediateField ℚ ℂ) [NumberField L] [IsGalois ℚ L]
    {A B : ℤ} [(shortWeierstrassCurve (A : ℚ) (B : ℚ)).IsElliptic]
    (p : ℕ) [Fact p.Prime]
    (hE_mult : 1 < ‖((shortWeierstrassCurve (A : ℚ) (B : ℚ)).map (algebraMap ℚ ℚ_[p])).j‖)
    {ω₁ : ℝ} (hω₁ : 0 < ω₁) (τ : UpperHalfPlane)
    (hA_τ : scaleLam ω₁ ^ 4 * tateShortA (cexp (2 * Real.pi * I * (τ : ℂ))) = (A : ℂ))
    (hB_τ : scaleLam ω₁ ^ 6 * tateShortB (cexp (2 * Real.pi * I * (τ : ℂ))) = (B : ℂ))
    {R_dim : ℕ} (hR : 0 < R_dim)
    {B_pts : Fin R_dim → (shortWeierstrassCurve (A : L) (B : L)).toAffine.Point}
    (hB : LinearIndependent ℤ B_pts)
    (D : ∀ a : Fin R_dim, AnalyticPointDataNF L A B hω₁ τ hA_τ hB_τ (B_pts a)) :
    ∃ (ℓ : ℕ) (_ : Fact ℓ.Prime) (_ : NeZero ℓ),
      5 ≤ ℓ ∧
      ∃ (Ψ_an : ∀ n : ℕ,
          (Fin 2 → ZMod (ellLvl ℓ n)) ≃+
            torsionAddSubgroup
              (Affine.baseChange (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine qbar)
              (ellLvl ℓ n)),
        (∀ n : ℕ, (Ψ_an n).toAddMonoidHom = (D ⟨0, hR⟩).torsionHom (ellLvl ℓ n)) ∧
        (∀ s : SL(2, ZMod ℓ), ∃ σ ∈ GK L, galoisTorsionRep (Ψ_an 0) σ = sl2ToGL s) ∧
        ∃ (g₁ g₀ σ₁ τ₁ τ₀ γ_heis : GK L),
          τ₁ = g₁ * σ₁ * g₁⁻¹ * σ₁⁻¹ ∧
          τ₀ = g₀ * σ₁ * g₀⁻¹ * σ₁⁻¹ ∧
          γ_heis = τ₁ * τ₀ * τ₁⁻¹ * τ₀⁻¹ ∧
          (∀ n : ℕ,
            galoisTorsionRep (Ψ_an n) (τ₁ : GQ) = 1 ∧
              galoisTorsionRep (Ψ_an n) (τ₀ : GQ) = 1) ∧
          (∀ (n : ℕ) (a : Fin R_dim), a.1 ≠ 0 →
            Point.map (W' := (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine)
                (τ₁ : GQ).toAlgHom ((D a).divPt (ellLvl ℓ n)) =
              (D a).divPt (ellLvl ℓ n) ∧
            Point.map (W' := (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine)
                (τ₀ : GQ).toAlgHom ((D a).divPt (ellLvl ℓ n)) =
              (D a).divPt (ellLvl ℓ n)) ∧
          (Point.map (W' := (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine)
              (τ₁ : GQ).toAlgHom ((D ⟨0, hR⟩).divPt ℓ) =
            (D ⟨0, hR⟩).divPt ℓ + (Ψ_an 0 ![(2 : ZMod ℓ), 0]).1 ∧
           Point.map (W' := (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine)
              (τ₀ : GQ).toAlgHom ((D ⟨0, hR⟩).divPt ℓ) =
            (D ⟨0, hR⟩).divPt ℓ + (Ψ_an 0 ![0, (2 : ZMod ℓ)]).1) := by
  classical
  let E := shortWeierstrassCurve (A : ℚ) (B : ℚ)
  let a₀ : Fin R_dim := ⟨0, hR⟩
  let D₀ := D a₀
  obtain ⟨ι_p⟩ := (inferInstance :
    Nonempty (qbar →+* TruthMines.Core.NumberTheory.Arith.Local.Qpbar p))
  obtain ⟨L₀, hL₀_open⟩ := multiplicative_sl2_open_image E p hE_mult ι_p
  obtain ⟨L_mw, hL_mw⟩ := exists_prime_cutoff_mod_ell_indep_nf hB
  obtain ⟨ℓ, hℓ_ge, hℓ⟩ :=
    Nat.exists_infinite_primes (max (max L₀ L_mw) (max 5 (Module.finrank ℚ L + 1)))
  have hℓ_L₀ : L₀ ≤ ℓ := ((le_max_left L₀ L_mw).trans (le_max_left _ _)).trans hℓ_ge
  have hℓ_mw : L_mw ≤ ℓ := ((le_max_right L₀ L_mw).trans (le_max_left _ _)).trans hℓ_ge
  have hℓ_ge5 : 5 ≤ ℓ := ((le_max_left 5 _).trans (le_max_right _ _)).trans hℓ_ge
  have hℓ_deg : Module.finrank ℚ L < ℓ := by
    have hle := ((le_max_right 5 (Module.finrank ℚ L + 1)).trans (le_max_right _ _)).trans hℓ_ge
    omega
  have hℓ_odd : 2 < ℓ := by omega
  have hℓ_fact : Fact ℓ.Prime := ⟨hℓ⟩
  have hℓ_ne : NeZero ℓ := ⟨hℓ.ne_zero⟩
  obtain ⟨Ψ_p, hΨ_p_solv⟩ := hL₀_open ℓ hℓ_L₀
  have hΨ_p_gq : ∀ s : SL(2, ZMod ℓ), ∃ σ : GQ, galoisTorsionRep Ψ_p σ = sl2ToGL s := by
    intro s
    obtain ⟨σ, _, hσ⟩ := hΨ_p_solv 0 ⊤ (le_top) s
    exact ⟨σ, hσ⟩
  have hΨ_p_sl2 : ∀ s : SL(2, ZMod ℓ), ∃ σ ∈ GK L, galoisTorsionRep Ψ_p σ = sl2ToGL s :=
    sl2_transfer_to_GK_of_finrank_lt L hℓ_deg Ψ_p hΨ_p_gq
  obtain ⟨Ψ_an, hΨ_an_hom, hΨ_an0_sl2, hrep_compat, σ₁, hσ₁_0, hσ₁_pow_negI⟩ :=
    analyticTorsionEquiv_of_sl2_nf hω₁ τ hA_τ hB_τ D₀ hℓ hℓ_odd Ψ_p hΨ_p_sl2
  have hΨ_apply : ∀ (m : ℕ) (v : Fin 2 → ZMod (ellLvl ℓ m)),
      Ψ_an m v = D₀.torsionHom (ellLvl ℓ m) v :=
    fun m v ↦ DFunLike.congr_fun (hΨ_an_hom m) v
  have hsurj := bashmakov_sah_target_exists_nf hω₁ τ hA_τ hB_τ hR D hℓ hℓ_ge5
    (hL_mw ℓ hℓ hℓ_mw) Ψ_an hΨ_an_hom hΨ_an0_sl2 hrep_compat σ₁ hσ₁_pow_negI
  let mkTargetSet (b_nat : Fin 2 → ℕ) (n : ℕ) : Set (GK L) :=
    (⋂ v : Fin 2 → ZMod (ellLvl ℓ n),
      {g : GK L |
        Point.map (W' := E.toAffine) (g : GQ).toAlgHom (Ψ_an n v).1 = (Ψ_an n v).1}) ∩
    (⋂ a : Fin R_dim,
      {g : GK L |
        Point.map (W' := E.toAffine) (g : GQ).toAlgHom ((D a).divPt (ellLvl ℓ n)) =
          (D a).divPt (ellLvl ℓ n) +
            (Ψ_an n (if a.1 = 0 then fun b ↦ (b_nat b : ZMod (ellLvl ℓ n)) else 0)).1})
  have hClosed_target : ∀ (b_nat : Fin 2 → ℕ) (n : ℕ), IsClosed (mkTargetSet b_nat n) := by
    intro b_nat n
    refine IsClosed.inter ?_ ?_
    · exact isClosed_iInter fun v ↦ isClosed_galPoint_eq_nf L _ _
    · exact isClosed_iInter fun a ↦ isClosed_galPoint_eq_nf L _ _
  have hNonempty_target : ∀ (b_nat : Fin 2 → ℕ) (n : ℕ), (mkTargetSet b_nat n).Nonempty := by
    intro b_nat n
    let t_n : Fin R_dim → (Fin 2 → ZMod (ellLvl ℓ n)) :=
      fun a ↦ if a.1 = 0 then fun b ↦ (b_nat b : ZMod (ellLvl ℓ n)) else 0
    obtain ⟨h, hh_tors, hh_div⟩ := hsurj n t_n
    exact ⟨h, Set.mem_inter
      (Set.mem_iInter.mpr fun v ↦ hh_tors (Ψ_an n v).1 (Ψ_an n v).2)
      (Set.mem_iInter.mpr fun a ↦ hh_div a)⟩
  have hStep_target : ∀ (b_nat : Fin 2 → ℕ) (n : ℕ),
      mkTargetSet b_nat (n + 1) ⊆ mkTargetSet b_nat n := by
    intro b_nat n g ⟨hg_tors, hg_div⟩
    have hdvd : ellLvl ℓ n ∣ ellLvl ℓ (n + 1) := ellLvl_dvd_succ ℓ n
    have hquot : ellLvl ℓ (n + 1) / ellLvl ℓ n = ℓ :=
      Nat.mul_div_right ℓ (ellLvl_pos hℓ.pos n)
    refine Set.mem_inter ?_ ?_
    · refine Set.mem_iInter.mpr fun v ↦ ?_
      let w : Fin 2 → ZMod (ellLvl ℓ (n + 1)) := fun b ↦ ((v b).val : ZMod (ellLvl ℓ (n + 1)))
      have hw : Point.map (W' := E.toAffine) (g : GQ).toAlgHom (Ψ_an (n + 1) w).1 =
          (Ψ_an (n + 1) w).1 := Set.mem_iInter.mp hg_tors w
      have hℓw := congrArg (fun P ↦ ℓ • P) hw
      have h1 := D₀.div_nsmul_torsionHom hdvd w
      rw [hquot] at h1
      have hcast_w : (fun b : Fin 2 ↦ (w b).cast) = v := by
        ext b; dsimp [w]; rw [ZMod.cast_natCast hdvd, ZMod.natCast_zmod_val]
      rw [hcast_w, ← hΨ_apply (n + 1), ← hΨ_apply n] at h1
      change Point.map (g : GQ).toAlgHom (Ψ_an n v).1 = (Ψ_an n v).1
      rw [← h1, map_nsmul]
      exact hℓw
    · refine Set.mem_iInter.mpr fun a ↦ ?_
      have hi : Point.map (W' := E.toAffine) (g : GQ).toAlgHom ((D a).divPt (ellLvl ℓ (n + 1))) =
          (D a).divPt (ellLvl ℓ (n + 1)) +
            (Ψ_an (n + 1) (if a.1 = 0 then fun b ↦ (b_nat b : ZMod (ellLvl ℓ (n + 1))) else 0)).1 :=
        Set.mem_iInter.mp hg_div a
      have hℓi := congrArg (fun P ↦ ℓ • P) hi
      have hdiv_lo : ℓ • (D a).divPt (ellLvl ℓ (n + 1)) = (D a).divPt (ellLvl ℓ n) := by
        have h1 := (D a).div_nsmul_divPt hdvd
        rwa [hquot] at h1
      let t_hi : Fin 2 → ZMod (ellLvl ℓ (n + 1)) :=
        if a.1 = 0 then fun b ↦ (b_nat b : ZMod (ellLvl ℓ (n + 1))) else 0
      let t_lo : Fin 2 → ZMod (ellLvl ℓ n) :=
        if a.1 = 0 then fun b ↦ (b_nat b : ZMod (ellLvl ℓ n)) else 0
      have htors_lo : ℓ • (Ψ_an (n + 1) t_hi).1 = (Ψ_an n t_lo).1 := by
        have h1 := D₀.div_nsmul_torsionHom hdvd t_hi
        rw [hquot, ← hΨ_apply (n + 1), ← hΨ_apply n] at h1
        have hcast_t : (fun b : Fin 2 ↦ (t_hi b).cast) = t_lo := by
          ext b; dsimp [t_hi, t_lo]
          split_ifs
          · rw [ZMod.cast_natCast hdvd]
          · simp
        rwa [hcast_t] at h1
      change Point.map (g : GQ).toAlgHom ((D a).divPt (ellLvl ℓ n)) =
        (D a).divPt (ellLvl ℓ n) + (Ψ_an n t_lo).1
      rw [← hdiv_lo, map_nsmul, hℓi, nsmul_add, hdiv_lo, htors_lo]
  obtain ⟨g₁, hg₁⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (mkTargetSet ![1, 0]) (hStep_target ![1, 0]) (hNonempty_target ![1, 0])
    (hClosed_target ![1, 0] 0).isCompact (hClosed_target ![1, 0])
  obtain ⟨g₀, hg₀⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (mkTargetSet ![0, 1]) (hStep_target ![0, 1]) (hNonempty_target ![0, 1])
    (hClosed_target ![0, 1] 0).isCompact (hClosed_target ![0, 1])
  let τ₁ : GK L := g₁ * σ₁ * g₁⁻¹ * σ₁⁻¹
  let τ₀ : GK L := g₀ * σ₁ * g₀⁻¹ * σ₁⁻¹
  let γ_heis : GK L := τ₁ * τ₀ * τ₁⁻¹ * τ₀⁻¹
  -- Verify properties of `τ_b = g_b * σ₁ * g_b⁻¹ * σ₁⁻¹` from `g_b ∈ ⋂ n, mkTargetSet b_nat n`:
  have hcomm_props : ∀ (b_nat : Fin 2 → ℕ) (g_b : GK L),
      g_b ∈ ⋂ n : ℕ, mkTargetSet b_nat n →
      let τ_b : GK L := g_b * σ₁ * g_b⁻¹ * σ₁⁻¹
      (∀ n : ℕ, galoisTorsionRep (Ψ_an n) (τ_b : GQ) = 1) ∧
      (∀ (n : ℕ) (a : Fin R_dim), a.1 ≠ 0 →
        Point.map (W' := E.toAffine) (τ_b : GQ).toAlgHom ((D a).divPt (ellLvl ℓ n)) =
          (D a).divPt (ellLvl ℓ n)) ∧
      (Point.map (W' := E.toAffine) (τ_b : GQ).toAlgHom (D₀.divPt ℓ) =
        D₀.divPt ℓ + (Ψ_an 0 (fun b ↦ (2 * (b_nat b : ZMod ℓ)))).1) := by
    intro b_nat g_b hg_b τ_b
    have hgb_tors : ∀ (n : ℕ) (T : (Affine.baseChange E.toAffine qbar).Point),
        T ∈ torsionAddSubgroup (Affine.baseChange E.toAffine qbar) (ellLvl ℓ n) →
        Point.map (W' := E.toAffine) (g_b : GQ).toAlgHom T = T := by
      intro n T hT
      obtain ⟨v, hv⟩ := (Ψ_an n).surjective ⟨T, hT⟩
      have hv1 : (Ψ_an n v).1 = T := congrArg Subtype.val hv
      rw [← hv1]
      exact Set.mem_iInter.mp (Set.mem_iInter.mp hg_b n).1 v
    have hgb_rep1 : ∀ n : ℕ, galoisTorsionRep (Ψ_an n) (g_b : GQ) = 1 := by
      intro n
      apply Units.ext
      ext a c
      have hmv := (galoisTorsionRep_mulVec_iff (Ψ_an n) (g_b : GQ) (Pi.single c 1)
        (Pi.single c 1)).mpr (hgb_tors n _ (Ψ_an n (Pi.single c 1)).2)
      simpa [Matrix.mulVec_single_one, Pi.single_apply, Matrix.one_apply] using congrFun hmv a
    have hgb_inv_tors : ∀ (n : ℕ) (T : (Affine.baseChange E.toAffine qbar).Point),
        T ∈ torsionAddSubgroup (Affine.baseChange E.toAffine qbar) (ellLvl ℓ n) →
        Point.map (W' := E.toAffine) ((g_b⁻¹ : GK L) : GQ).toAlgHom T = T := by
      intro n T hT
      obtain ⟨v, hv⟩ := (Ψ_an n).surjective ⟨T, hT⟩
      have hv1 : (Ψ_an n v).1 = T := congrArg Subtype.val hv
      rw [← hv1]
      apply (galoisTorsionRep_mulVec_iff (Ψ_an n) ((g_b⁻¹ : GK L) : GQ) v v).mp
      rw [Subgroup.coe_inv, map_inv, hgb_rep1 n, inv_one, Units.val_one, Matrix.one_mulVec]
    have hτ_rep1 : ∀ n : ℕ, galoisTorsionRep (Ψ_an n) (τ_b : GQ) = 1 := by
      intro n
      change galoisTorsionRep (Ψ_an n) (((g_b * σ₁ * g_b⁻¹ * σ₁⁻¹ : GK L) : GQ)) = 1
      rw [Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv,
        Subgroup.coe_inv, map_mul, map_mul, map_mul, map_inv, map_inv, hgb_rep1 n,
        one_mul, inv_one, mul_one, mul_inv_cancel]
    have hact_comp : ∀ (u v : GK L) (P : (Affine.baseChange E.toAffine qbar).Point),
        Point.map (W' := E.toAffine) ((u * v : GK L) : GQ).toAlgHom P =
          Point.map (u : GQ).toAlgHom (Point.map (v : GQ).toAlgHom P) := by
      intro u v P
      cases P with
      | zero =>
        change Point.map ((u * v : GK L) : GQ).toAlgHom 0 =
          Point.map (u : GQ).toAlgHom (Point.map (v : GQ).toAlgHom 0)
        rw [Point.map_zero, Point.map_zero, Point.map_zero]
      | some x y hns => rw [Point.map_some, Point.map_some, Point.map_some]; rfl
    have hact_inv : ∀ (u : GK L) (P Q : (Affine.baseChange E.toAffine qbar).Point),
        Point.map (W' := E.toAffine) (u : GQ).toAlgHom P = Q →
        Point.map (W' := E.toAffine) ((u⁻¹ : GK L) : GQ).toAlgHom Q = P := by
      intro u P Q hPQ
      rw [← hPQ, ← hact_comp u⁻¹ u P, inv_mul_cancel]
      cases P with
      | zero => change Point.map (1 : GQ).toAlgHom 0 = 0; rw [Point.map_zero]
      | some x y hns => rw [Point.map_some]; rfl
    refine ⟨hτ_rep1, ?_, ?_⟩
    · intro n a ha_ne0
      have hgb_a : ∀ (x : GK L),
          (x = g_b ∨ x = g_b⁻¹) →
          ∀ P : (Affine.baseChange E.toAffine qbar).Point,
            P - (D a).divPt (ellLvl ℓ n) ∈
              torsionAddSubgroup (Affine.baseChange E.toAffine qbar) (ellLvl ℓ n) →
            Point.map (W' := E.toAffine) (x : GQ).toAlgHom P = P := by
        intro x hx P hP_diff
        have hgb_div : Point.map (W' := E.toAffine) (g_b : GQ).toAlgHom
            ((D a).divPt (ellLvl ℓ n)) = (D a).divPt (ellLvl ℓ n) := by
          have h := Set.mem_iInter.mp (Set.mem_iInter.mp hg_b n).2 a
          simp [ha_ne0] at h; exact h
        have hgb_inv_div : Point.map (W' := E.toAffine) ((g_b⁻¹ : GK L) : GQ).toAlgHom
            ((D a).divPt (ellLvl ℓ n)) = (D a).divPt (ellLvl ℓ n) :=
          hact_inv g_b _ _ hgb_div
        set T := P - (D a).divPt (ellLvl ℓ n)
        have hP_eq : P = (D a).divPt (ellLvl ℓ n) + T := by dsimp [T]; abel
        rw [hP_eq, map_add]
        rcases hx with rfl | rfl
        · rw [hgb_div, hgb_tors n T hP_diff]
        · rw [hgb_inv_div, hgb_inv_tors n T hP_diff]
      have hσinv_diff :
          Point.map (W' := E.toAffine) ((σ₁⁻¹ : GK L) : GQ).toAlgHom
              ((D a).divPt (ellLvl ℓ n)) -
            (D a).divPt (ellLvl ℓ n) ∈
          torsionAddSubgroup (Affine.baseChange E.toAffine qbar) (ellLvl ℓ n) := by
        change (ellLvl ℓ n) • _ = 0
        have h1 : (ellLvl ℓ n) • Point.map ((σ₁⁻¹ : GK L) : GQ).toAlgHom
            ((D a).divPt (ellLvl ℓ n)) = (ellLvl ℓ n) • (D a).divPt (ellLvl ℓ n) := by
          rw [← map_nsmul, (D a).nsmul_divPt, point_map_toQbarPointNF L A B σ₁⁻¹ (B_pts a)]
        have hsp : Point.map ((σ₁⁻¹ : GK L) : GQ).toAlgHom ((D a).divPt (ellLvl ℓ n)) =
            (Point.map ((σ₁⁻¹ : GK L) : GQ).toAlgHom ((D a).divPt (ellLvl ℓ n)) -
              (D a).divPt (ellLvl ℓ n)) + (D a).divPt (ellLvl ℓ n) := by abel
        have h2 := congrArg (fun X ↦ (ellLvl ℓ n) • X) hsp
        rw [nsmul_add, h1] at h2
        exact add_right_cancel (h2.symm.trans (zero_add _).symm)
      change Point.map (W' := E.toAffine) ((g_b * σ₁ * g_b⁻¹ * σ₁⁻¹ : GK L) : GQ).toAlgHom
        ((D a).divPt (ellLvl ℓ n)) = (D a).divPt (ellLvl ℓ n)
      rw [hact_comp (g_b * σ₁ * g_b⁻¹) σ₁⁻¹, hact_comp (g_b * σ₁) g_b⁻¹, hact_comp g_b σ₁]
      rw [hgb_a g_b⁻¹ (Or.inr rfl) _ hσinv_diff]
      have hσ1_cancel : Point.map (W' := E.toAffine) (σ₁ : GQ).toAlgHom
          (Point.map ((σ₁⁻¹ : GK L) : GQ).toAlgHom ((D a).divPt (ellLvl ℓ n))) =
          (D a).divPt (ellLvl ℓ n) := by
        rw [← hact_comp σ₁ σ₁⁻¹, mul_inv_cancel]
        cases (D a).divPt (ellLvl ℓ n) with
        | zero => change Point.map (1 : GQ).toAlgHom 0 = 0; rw [Point.map_zero]
        | some x y hns => rw [Point.map_some]; rfl
      rw [hσ1_cancel]
      exact hgb_a g_b (Or.inl rfl) _ (by rw [sub_self]; exact zero_mem _)
    · -- At level `0` (`ellLvl ℓ 0 = ℓ`) and index `a₀ = ⟨0, hR⟩`:
      let u_vec : Fin 2 → ZMod ℓ := fun b ↦ (b_nat b : ZMod ℓ)
      have hgb_0 : Point.map (W' := E.toAffine) (g_b : GQ).toAlgHom (D₀.divPt ℓ) =
          D₀.divPt ℓ + (Ψ_an 0 u_vec).1 := by
        have h := Set.mem_iInter.mp (Set.mem_iInter.mp hg_b 0).2 a₀
        simpa [a₀, D₀, u_vec] using h
      have hgb_inv_0 : Point.map (W' := E.toAffine) ((g_b⁻¹ : GK L) : GQ).toAlgHom (D₀.divPt ℓ) =
          D₀.divPt ℓ - (Ψ_an 0 u_vec).1 := by
        have h1 := hact_inv g_b (D₀.divPt ℓ) (D₀.divPt ℓ + (Ψ_an 0 u_vec).1) hgb_0
        rw [map_add, hgb_inv_tors 0 _ (Ψ_an 0 u_vec).2] at h1
        exact eq_sub_of_add_eq h1
      have hσ1_act_tors0 : ∀ T ∈ torsionAddSubgroup (Affine.baseChange E.toAffine qbar) ℓ,
          Point.map (W' := E.toAffine) (σ₁ : GQ).toAlgHom T = -T := by
        intro T hT
        obtain ⟨v, hv⟩ := (Ψ_an 0).surjective ⟨T, hT⟩
        have hv1 : (Ψ_an 0 v).1 = T := congrArg Subtype.val hv
        have hneg1 : (Ψ_an 0 (-v)).1 = -(Ψ_an 0 v).1 := by rw [map_neg, AddSubgroup.coe_neg]
        rw [← hv1, ← hneg1]
        apply (galoisTorsionRep_mulVec_iff (Ψ_an 0) (σ₁ : GQ) v (-v)).mp
        rw [hσ₁_0]; ext b; fin_cases b <;> simp
      set W_σ := Point.map (W' := E.toAffine) ((σ₁⁻¹ : GK L) : GQ).toAlgHom (D₀.divPt ℓ) -
        D₀.divPt ℓ
      have hW_tors : W_σ ∈ torsionAddSubgroup (Affine.baseChange E.toAffine qbar) ℓ := by
        change ℓ • W_σ = 0
        have h1 : ℓ • Point.map ((σ₁⁻¹ : GK L) : GQ).toAlgHom (D₀.divPt ℓ) = ℓ • D₀.divPt ℓ := by
          have hn := D₀.nsmul_divPt ℓ
          rw [← map_nsmul, hn, point_map_toQbarPointNF L A B σ₁⁻¹ (B_pts a₀)]
        have hsp : Point.map ((σ₁⁻¹ : GK L) : GQ).toAlgHom (D₀.divPt ℓ) =
            W_σ + D₀.divPt ℓ := by dsimp [W_σ]; abel
        have h2 := congrArg (fun X ↦ ℓ • X) hsp
        rw [nsmul_add, h1] at h2
        exact add_right_cancel (h2.symm.trans (zero_add _).symm)
      have hσinv_eq : Point.map (W' := E.toAffine) ((σ₁⁻¹ : GK L) : GQ).toAlgHom (D₀.divPt ℓ) =
          D₀.divPt ℓ + W_σ := by dsimp [W_σ]; abel
      have hσ1_W : Point.map (W' := E.toAffine) (σ₁ : GQ).toAlgHom (D₀.divPt ℓ + W_σ) =
          D₀.divPt ℓ := by
        rw [← hσinv_eq, ← hact_comp σ₁ σ₁⁻¹, mul_inv_cancel]
        cases D₀.divPt ℓ with
        | zero => change Point.map (1 : GQ).toAlgHom 0 = 0; rw [Point.map_zero]
        | some x y hns => rw [Point.map_some]; rfl
      change Point.map (W' := E.toAffine) ((g_b * σ₁ * g_b⁻¹ * σ₁⁻¹ : GK L) : GQ).toAlgHom
        (D₀.divPt ℓ) = D₀.divPt ℓ + (Ψ_an 0 (fun b ↦ 2 * u_vec b)).1
      rw [hact_comp (g_b * σ₁ * g_b⁻¹) σ₁⁻¹, hact_comp (g_b * σ₁) g_b⁻¹, hact_comp g_b σ₁,
        hσinv_eq, map_add, hgb_inv_0, hgb_inv_tors 0 W_σ hW_tors]
      have hrearr : D₀.divPt ℓ - (Ψ_an 0 u_vec).1 + W_σ =
          (D₀.divPt ℓ + W_σ) - (Ψ_an 0 u_vec).1 := by abel
      rw [hrearr, map_sub, hσ1_W, hσ1_act_tors0 _ (Ψ_an 0 u_vec).2, sub_neg_eq_add,
        map_add, hgb_0, hgb_tors 0 _ (Ψ_an 0 u_vec).2]
      have h2u : (Ψ_an 0 (fun b ↦ 2 * u_vec b)).1 =
          (Ψ_an 0 u_vec).1 + (Ψ_an 0 u_vec).1 := by
        have hfn : (fun b ↦ 2 * u_vec b) = u_vec + u_vec := by ext b; dsimp; ring
        rw [hfn, map_add, AddSubgroup.coe_add]
      rw [h2u]; abel
  obtain ⟨hτ₁_rep, hτ₁_ne0, hτ₁_0⟩ := hcomm_props ![1, 0] g₁ hg₁
  obtain ⟨hτ₀_rep, hτ₀_ne0, hτ₀_0⟩ := hcomm_props ![0, 1] g₀ hg₀
  refine ⟨ℓ, hℓ_fact, hℓ_ne, hℓ_ge5, Ψ_an, hΨ_an_hom, hΨ_an0_sl2,
    g₁, g₀, σ₁, τ₁, τ₀, γ_heis, rfl, rfl, rfl,
    fun n ↦ ⟨hτ₁_rep n, hτ₀_rep n⟩,
    fun n a ha ↦ ⟨hτ₁_ne0 n a ha, hτ₀_ne0 n a ha⟩, ?_, ?_⟩
  · refine hτ₁_0.trans (congrArg (fun X ↦ D₀.divPt ℓ + X) (congrArg Subtype.val
      (congrArg (Ψ_an 0) ?_)))
    ext b; fin_cases b <;> simp
  · refine hτ₀_0.trans (congrArg (fun X ↦ D₀.divPt ℓ + X) (congrArg Subtype.val
      (congrArg (Ψ_an 0) ?_)))
    ext b; fin_cases b <;> simp

end GaloisOrbitFreeBasisAndBashmakovSahNF

/-! ## Section 3: 4-Step Motivic Decoupling and 4-Tuple Period–Regulator Algebraic Independence -/

section FourTuplePeriodRegulatorIndependenceShort

open MvPolynomial

/-- Any complex univariate polynomial vanishing on an infinite sequence `(Set.range y_seq).Infinite`
is identically zero. -/
private theorem eq_zero_of_infinite_eval_zero {p : Polynomial ℂ} {y_seq : ℕ → ℂ}
    (hinf : (Set.range y_seq).Infinite) (h0 : ∀ m : ℕ, p.eval (y_seq m) = 0) :
    p = 0 := by
  by_contra hp_ne0
  have hsub : Set.range y_seq ⊆ (p.roots.toFinset : Set ℂ) := by
    rintro _ ⟨m, rfl⟩
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hp_ne0]
    exact h0 m
  exact hinf ((Finset.finite_toSet p.roots.toFinset).subset hsub)

/-- Any complex polynomial `P` of positive degree (`1 ≤ P.natDegree`) takes infinitely many distinct
values along `m ↦ (m : ℂ) * κ` (`κ ≠ 0`). -/
theorem infinite_range_poly_eval_nat_mul {P : Polynomial ℂ} (hdeg : 1 ≤ P.natDegree)
    {κ : ℂ} (hκ : κ ≠ 0) :
    (Set.range fun m : ℕ ↦ P.eval ((m : ℂ) * κ)).Infinite := by
  intro hfin
  have hP_ne0 : P ≠ 0 := by
    intro hP0; rw [hP0, Polynomial.natDegree_zero] at hdeg; omega
  have hP_sub_ne0 : ∀ w : ℂ, P - Polynomial.C w ≠ 0 := by
    intro w h0
    have hlead : P.coeff P.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP_ne0
    have hC_coeff : (Polynomial.C w).coeff P.natDegree = 0 :=
      Polynomial.coeff_C_of_ne_zero (by omega)
    have hc := congrArg (fun q : Polynomial ℂ ↦ q.coeff P.natDegree) h0
    simp only [Polynomial.coeff_sub, hC_coeff, sub_zero, Polynomial.coeff_zero] at hc
    exact hlead hc
  let g : ℕ → ℂ := fun m ↦ (m : ℂ) * κ
  have hg_inj : Function.Injective g := fun m₁ m₂ h ↦
    Nat.cast_injective (R := ℂ) (mul_right_cancel₀ hκ h)
  have hg_inf : (Set.range g).Infinite := Set.infinite_range_of_injective hg_inj
  let U : Set ℂ :=
    ⋃ w ∈ Set.range (fun m : ℕ ↦ P.eval (g m)), (((P - Polynomial.C w).roots.toFinset : Set ℂ))
  have hU_fin : U.Finite := hfin.biUnion fun _ _ ↦ Finset.finite_toSet _
  have hsub : Set.range g ⊆ U := by
    rintro _ ⟨m, rfl⟩
    refine Set.mem_biUnion (Set.mem_range_self m) ?_
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots (hP_sub_ne0 _),
      Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_C, sub_self]
  exact hg_inf (hU_fin.subset hsub)

/-- Universal motivic `LoopD.DQual.assembled` step adjoining `y : ℝ` to an algebraically independent
tuple `s : Fin n → ℝ` whenever `y` moves through an infinite Galois-orbit value set `y_seq` while
`s` and the clearing denominator `Ω_y ≠ 0` remain invariant. -/
theorem algebraicIndependent_cons_of_motivic_orbit
    {L : IntermediateField ℚ ℂ} [NumberField L]
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (V : Drive.Vertex L ι) (hReady : V.Ready False) (hCont : Continuous V.gal)
    {n : ℕ} {s : Fin n → ℝ} (hs : AlgebraicIndependent ℚ s) (y : ℝ)
    (S_poly : Fin n → MvPolynomial (ι × ι) L)
    (D_poly Y_poly : MvPolynomial (ι × ι) L)
    (Ω_y : ℂ) (hΩ_ne : Ω_y ≠ 0)
    (p_ℓ : Nat.Primes) (γ_seq : ℕ → GK L) (y_seq : ℕ → ℂ)
    (hinf : (Set.range y_seq).Infinite)
    (hS_P : ∀ j : Fin n, aeval (fun ij : ι × ι ↦ V.P.val ij.1 ij.2) (S_poly j) = (s j : ℂ))
    (hS_gal : ∀ (m : ℕ) (j : Fin n),
      aeval (fun ij : ι × ι ↦
        (V.P * GeneralLinearGroup.map
          ((TruthMines.Core.NumberTheory.Arith.Local.stdEmbInt p_ℓ.1).comp (ZHat.proj p_ℓ))
          (V.gal (γ_seq m))).val ij.1 ij.2) (S_poly j) = (s j : ℂ))
    (hD_P : aeval (fun ij : ι × ι ↦ V.P.val ij.1 ij.2) D_poly = Ω_y)
    (hD_gal : ∀ m : ℕ,
      aeval (fun ij : ι × ι ↦
        (V.P * GeneralLinearGroup.map
          ((TruthMines.Core.NumberTheory.Arith.Local.stdEmbInt p_ℓ.1).comp (ZHat.proj p_ℓ))
          (V.gal (γ_seq m))).val ij.1 ij.2) D_poly = Ω_y)
    (hY_P : aeval (fun ij : ι × ι ↦ V.P.val ij.1 ij.2) Y_poly = Ω_y * (y : ℂ))
    (hY_gal : ∀ m : ℕ,
      aeval (fun ij : ι × ι ↦
        (V.P * GeneralLinearGroup.map
          ((TruthMines.Core.NumberTheory.Arith.Local.stdEmbInt p_ℓ.1).comp (ZHat.proj p_ℓ))
          (V.gal (γ_seq m))).val ij.1 ij.2) Y_poly = Ω_y * y_seq m) :
    AlgebraicIndependent ℚ (Fin.cons y s) := by
  classical
  rw [algebraicIndependent_iff]
  intro f hf
  let evalP : ι × ι → ℂ := fun ij ↦ V.P.val ij.1 ij.2
  let e_ℓ := TruthMines.Core.NumberTheory.Arith.Local.stdEmbInt p_ℓ.1
  let evalGal (m : ℕ) : ι × ι → ℂ := fun ij ↦
    (V.P * GeneralLinearGroup.map (e_ℓ.comp (ZHat.proj p_ℓ)) (V.gal (γ_seq m))).val ij.1 ij.2
  let P_mv : Polynomial (MvPolynomial (Fin n) ℚ) := MvPolynomial.finSuccEquiv ℚ n f
  let N_deg : ℕ := P_mv.natDegree
  let liftS (g : MvPolynomial (Fin n) ℚ) : MvPolynomial (ι × ι) L :=
    MvPolynomial.eval₂ (MvPolynomial.C.comp (algebraMap ℚ L)) S_poly g
  let ψ_s : MvPolynomial (Fin n) ℚ →+* ℂ :=
    Complex.ofRealHom.comp (MvPolynomial.aeval s : MvPolynomial (Fin n) ℚ →ₐ[ℚ] ℝ).toRingHom
  have hliftS_eval : ∀ (φ : ι × ι → ℂ),
      (∀ j : Fin n, aeval φ (S_poly j) = (s j : ℂ)) →
      ∀ g : MvPolynomial (Fin n) ℚ, aeval φ (liftS g) = ψ_s g := by
    intro φ hφS g
    induction g using MvPolynomial.induction_on with
    | C q =>
      dsimp [liftS, ψ_s]
      rw [MvPolynomial.eval₂_C, RingHom.comp_apply, aeval_C]
      simp
    | add g₁ g₂ ih₁ ih₂ =>
      dsimp [liftS] at ih₁ ih₂ ⊢
      rw [MvPolynomial.eval₂_add, map_add, map_add, ih₁, ih₂]
    | mul_X g₀ j ih =>
      dsimp [liftS] at ih ⊢
      rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, map_mul, map_mul, ih, hφS j]
      dsimp [ψ_s]
      simp
  let F_ann : MvPolynomial (ι × ι) L :=
    ∑ d ∈ P_mv.support, liftS (P_mv.coeff d) * Y_poly ^ d * D_poly ^ (N_deg - d)
  let p_C : Polynomial ℂ := P_mv.map ψ_s
  have hpC_formula : ∀ (φ : ι × ι → ℂ) (z : ℂ),
      (∀ j : Fin n, aeval φ (S_poly j) = (s j : ℂ)) →
      aeval φ D_poly = Ω_y →
      aeval φ Y_poly = Ω_y * z →
      aeval φ F_ann = Ω_y ^ N_deg * p_C.eval z := by
    intro φ z hφS hφD hφY
    dsimp [F_ann, p_C]
    rw [Polynomial.eval_map, Polynomial.eval₂_eq_sum, Polynomial.sum_def,
      Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hd_le : d ≤ N_deg := Polynomial.le_natDegree_of_mem_supp d hd
    rw [map_mul, map_mul, hliftS_eval φ hφS, map_pow, map_pow, hφY, hφD, mul_pow]
    have hpow : Ω_y ^ d * Ω_y ^ (N_deg - d) = Ω_y ^ N_deg := by
      rw [← pow_add, Nat.add_sub_of_le hd_le]
    calc ψ_s (P_mv.coeff d) * (Ω_y ^ d * z ^ d) * Ω_y ^ (N_deg - d)
        = (Ω_y ^ d * Ω_y ^ (N_deg - d)) * (ψ_s (P_mv.coeff d) * z ^ d) := by ring
      _ = Ω_y ^ N_deg * (ψ_s (P_mv.coeff d) * z ^ d) := by rw [hpow]
  have hfinSucc_eval :
      Polynomial.eval y (P_mv.map (MvPolynomial.aeval s : MvPolynomial (Fin n) ℚ →ₐ[ℚ] ℝ).toRingHom) =
        MvPolynomial.aeval (Fin.cons y s) f := by
    let evRHS : MvPolynomial (Fin (n + 1)) ℚ →ₐ[ℚ] ℝ :=
      { toRingHom := (Polynomial.evalRingHom y).comp
          ((Polynomial.mapRingHom (MvPolynomial.aeval s : MvPolynomial (Fin n) ℚ →ₐ[ℚ] ℝ).toRingHom).comp
            (MvPolynomial.finSuccEquiv ℚ n).toAlgHom.toRingHom)
        commutes' := fun q ↦ by
          change Polynomial.eval y (Polynomial.map (MvPolynomial.aeval s).toRingHom
            ((MvPolynomial.finSuccEquiv ℚ n).toAlgHom (algebraMap ℚ _ q))) = algebraMap ℚ ℝ q
          rw [AlgHom.commutes]
          change Polynomial.eval y (Polynomial.map (MvPolynomial.aeval s).toRingHom
            (Polynomial.C (MvPolynomial.C q))) = algebraMap ℚ ℝ q
          rw [Polynomial.map_C, Polynomial.eval_C]
          exact (MvPolynomial.aeval s).commutes q }
    have hhom_eq : evRHS = MvPolynomial.aeval (Fin.cons y s) := by
      apply MvPolynomial.algHom_ext
      intro i
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · change Polynomial.eval y (Polynomial.map (MvPolynomial.aeval s).toRingHom
          (MvPolynomial.finSuccEquiv ℚ n (X 0))) = _
        rw [MvPolynomial.finSuccEquiv_X_zero, Polynomial.map_X, Polynomial.eval_X,
          aeval_X, Fin.cons_zero]
      · change Polynomial.eval y (Polynomial.map (MvPolynomial.aeval s).toRingHom
          (MvPolynomial.finSuccEquiv ℚ n (X j.succ))) = _
        rw [MvPolynomial.finSuccEquiv_X_succ, Polynomial.map_C, Polynomial.eval_C,
          aeval_X, Fin.cons_succ]
        exact aeval_X s j
    exact DFunLike.congr_fun hhom_eq f
  have hpC_at_y : p_C.eval (y : ℂ) = 0 := by
    have hmap_comp : p_C =
        (P_mv.map (MvPolynomial.aeval s : MvPolynomial (Fin n) ℚ →ₐ[ℚ] ℝ).toRingHom).map
          Complex.ofRealHom := by
      dsimp [p_C, ψ_s]
      exact (Polynomial.map_map _ _ P_mv).symm
    rw [hmap_comp]
    change Polynomial.eval (Complex.ofRealHom y)
      (Polynomial.map Complex.ofRealHom
        (P_mv.map (MvPolynomial.aeval s : MvPolynomial (Fin n) ℚ →ₐ[ℚ] ℝ).toRingHom)) = 0
    rw [Polynomial.eval_map, Polynomial.eval₂_hom, hfinSucc_eval, hf, map_zero]
  have hF_ann0 : aeval evalP F_ann = 0 := by
    rw [hpC_formula evalP (y : ℂ) hS_P hD_P hY_P, hpC_at_y, mul_zero]
  have hroots : ∀ m : ℕ, p_C.eval (y_seq m) = 0 := by
    intro m
    have hD := TruthMines.Core.NumberTheory.Transcendence.LoopD.DQual.assembled
      V hReady hCont F_ann hF_ann0 p_ℓ e_ℓ (γ_seq m)
    change aeval (evalGal m) F_ann = 0 at hD
    rw [hpC_formula (evalGal m) (y_seq m) (hS_gal m) (hD_gal m) (hY_gal m)] at hD
    exact (mul_eq_zero.mp hD).resolve_left (pow_ne_zero N_deg hΩ_ne)
  have hpC_zero : p_C = 0 := eq_zero_of_infinite_eval_zero hinf hroots
  have hPmv_zero : P_mv = 0 := by
    refine Polynomial.ext fun d ↦ ?_
    have hc := congrArg (fun q : Polynomial ℂ ↦ q.coeff d) hpC_zero
    simp only [p_C, Polynomial.coeff_map, Polynomial.coeff_zero] at hc
    change Complex.ofRealHom (MvPolynomial.aeval s (P_mv.coeff d)) = 0 at hc
    have hreal0 : MvPolynomial.aeval s (P_mv.coeff d) = 0 :=
      Complex.ofReal_injective hc
    rw [Polynomial.coeff_zero]
    exact algebraicIndependent_iff.mp hs (P_mv.coeff d) hreal0
  exact (MvPolynomial.finSuccEquiv ℚ n).injective (hPmv_zero.trans (map_zero _).symm)

/-- Rescaling entries of an algebraically independent family over `ℚ` by non-zero rationals
preserves algebraic independence over `ℚ`. -/
theorem algebraicIndependent_scale_rat {ι : Type*} {x : ι → ℝ}
    (hx : AlgebraicIndependent ℚ x) (c : ι → ℚ) (hc : ∀ i, c i ≠ 0) :
    AlgebraicIndependent ℚ (fun i ↦ (c i : ℝ) * x i) := by
  rw [algebraicIndependent_iff]
  intro p hp
  let φ : MvPolynomial ι ℚ →ₐ[ℚ] MvPolynomial ι ℚ :=
    MvPolynomial.bind₁ (fun i ↦ MvPolynomial.C (c i) * MvPolynomial.X i)
  let ψ : MvPolynomial ι ℚ →ₐ[ℚ] MvPolynomial ι ℚ :=
    MvPolynomial.bind₁ (fun i ↦ MvPolynomial.C (c i)⁻¹ * MvPolynomial.X i)
  have hψφ : ψ.comp φ = AlgHom.id ℚ (MvPolynomial ι ℚ) := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply, AlgHom.id_apply]
    dsimp only [φ, ψ]
    rw [MvPolynomial.bind₁_X_right, map_mul, MvPolynomial.bind₁_C_right,
      MvPolynomial.bind₁_X_right, ← mul_assoc, ← MvPolynomial.C_mul,
      mul_inv_cancel₀ (hc i), MvPolynomial.C_1, one_mul]
  have haev : MvPolynomial.aeval x (φ p) = 0 := by
    have hcomp : (MvPolynomial.aeval x).comp φ =
        MvPolynomial.aeval (fun i ↦ (c i : ℝ) * x i) := by
      apply MvPolynomial.algHom_ext
      intro i
      simp [φ]
    exact (DFunLike.congr_fun hcomp p).trans hp
  have hφ0 : φ p = 0 := algebraicIndependent_iff.mp hx (φ p) haev
  calc p = (ψ.comp φ) p := (DFunLike.congr_fun hψφ p).symm
    _ = ψ (φ p) := rfl
    _ = 0 := by rw [hφ0, map_zero]

/-- **Motivic Proof of `AlgebraicIndependent ℚ ![Real.pi]` (and `Transcendental ℚ Real.pi`)**:
Applies `LoopD.DQual.assembled` to the `𝔾_m` frame over `K_gauss = ℚ(i)` at prime `5` using a
cyclotomic lift `σ_cyc = g₀ ^ 2 ∈ GK K_gauss` scaling `2 π i` by `4 ^ m`. -/
theorem algebraicIndependent_pi_singleton :
    AlgebraicIndependent ℚ ![Real.pi] := by
  obtain ⟨V_gm, hReady, hCont, hP_0, hP_pi, hgal_cyc, _⟩ :=
    exists_gm_log_vertex_nf K_gauss I_mem_K_gauss 1 one_pos
  have hP_empty0 : V_gm.P.val GM.letter GM.empty = 0 := by
    rw [hP_0]; simp
  let p₅ : Nat.Primes := ⟨5, by decide⟩
  have h5_fact : Fact (Nat.Prime 5) := ⟨by decide⟩
  have h2_unit5 : IsUnit (2 : ℤ_[5]) := by
    rw [PadicInt.isUnit_iff]
    change ‖((2 : ℕ) : ℤ_[5])‖ = 1
    rw [PadicInt.norm_natCast_eq_one_iff]
    decide
  let u_hat : ZHatˣ :=
    { val := fun p ↦ if h : p = p₅ then (h ▸ (2 : ℤ_[5])) else 1
      inv := fun p ↦ if h : p = p₅ then (h ▸ (↑h2_unit5.unit⁻¹ : ℤ_[5])) else 1
      val_inv := by
        funext p
        by_cases h : p = p₅
        · subst h; simp
        · simp [h]
      inv_val := by
        funext p
        by_cases h : p = p₅
        · subst h; simp
        · simp [h] }
  obtain ⟨g₀, hg₀_cyc⟩ :=
    TruthMines.Core.NumberTheory.Arith.Local.cycHat_surjective u_hat
  have hg₀_sq_GK : g₀ ^ 2 ∈ GK K_gauss := by
    rw [mem_GK]
    intro x hx
    obtain ⟨a, b, hab⟩ := (mem_K_gauss_iff (x : ℂ)).mp hx
    let i_qb : qbar := inclQbar K_gauss ⟨I, I_mem_K_gauss⟩
    have hi_sq : i_qb ^ 2 = -1 := by
      apply Subtype.ext
      change (I : ℂ) ^ 2 = -1
      exact Complex.I_sq
    have hgi_sq : (g₀ i_qb) ^ 2 = i_qb ^ 2 := by
      rw [← map_pow, hi_sq, map_neg, map_one]
    have hg2_i : (g₀ ^ 2) i_qb = i_qb := by
      rw [sq]
      change g₀ (g₀ i_qb) = i_qb
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hgi_sq with hpos | hneg
      · rw [hpos, hpos]
      · rw [hneg, map_neg, hneg, neg_neg]
    have hx_eq : x = (a : qbar) + (b : qbar) * i_qb := by
      apply Subtype.ext
      simpa [i_qb, coe_inclQbar] using hab
    rw [hx_eq, map_add, map_mul, map_ratCast, map_ratCast, hg2_i]
  let σ_cyc : GK K_gauss := ⟨g₀ ^ 2, hg₀_sq_GK⟩
  let e₅ := TruthMines.Core.NumberTheory.Arith.Local.stdEmbInt 5
  have hgal_p5 : ∀ m : ℕ,
      ZHat.proj p₅ ((V_gm.gal (σ_cyc ^ m)).val GM.letter GM.letter) = (4 : ℤ_[5]) ^ m := by
    intro m
    have hproj_eq : ZHat.proj p₅ ((V_gm.gal (σ_cyc ^ m)).val GM.letter GM.letter) =
        (cycHat ((σ_cyc ^ m : GK K_gauss) : GQ)).val p₅ := by
      refine PadicInt.ext_of_toZModPow.mp fun k ↦ ?_
      let _ : NeZero (5 ^ k) := ⟨pow_ne_zero k (by decide)⟩
      change PadicInt.toZModPow k (((V_gm.gal (σ_cyc ^ m)).val GM.letter GM.letter) p₅) =
        PadicInt.toZModPow k (((cycHat ((σ_cyc ^ m : GK K_gauss) : GQ)).val) p₅)
      rw [← ZHat.mod_prime_pow p₅ k, ← ZHat.mod_prime_pow p₅ k]
      have h1 := hgal_cyc (5 ^ k) (σ_cyc ^ m)
      change ZHat.mod (5 ^ k) ((V_gm.gal (σ_cyc ^ m)).val GM.letter GM.letter) = _ at h1
      rw [h1]
      exact (mod_cycHat (5 ^ k) ((σ_cyc ^ m : GK K_gauss) : GQ)).symm
    rw [hproj_eq, Subgroup.coe_pow, map_pow]
    change (((cycHat (g₀ ^ 2)) ^ m).val) p₅ = (4 : ℤ_[5]) ^ m
    rw [map_pow, hg₀_cyc, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val]
    simp only [Pi.pow_apply, u_hat, ↓reduceDIte]
    rw [← pow_mul]
    have h24 : (2 : ℤ_[5]) ^ 2 = 4 := by norm_num
    rw [pow_mul, h24]
  let P_pi : MvPolynomial (Word Unit 1 × Word Unit 1) K_gauss :=
    C (-(2⁻¹ : K_gauss) * ⟨I, I_mem_K_gauss⟩) * X (GM.letter, GM.letter)
  have hword_sum : ∀ f : Word Unit 1 → ℂ,
      (∑ w : Word Unit 1, f w) = f GM.empty + f GM.letter := by
    intro f
    have huniv : (Finset.univ : Finset (Word Unit 1)) = {GM.empty, GM.letter} := by
      ext w
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      rcases word1_cases w with rfl | ⟨⟨⟩, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
    have hne : (GM.empty : Word Unit 1) ≠ GM.letter := by decide
    rw [huniv, Finset.sum_pair hne]
  let evalP5 : Word Unit 1 × Word Unit 1 → ℂ := fun ij ↦ V_gm.P.val ij.1 ij.2
  let evalGal5 (m : ℕ) : Word Unit 1 × Word Unit 1 → ℂ := fun ij ↦
    (V_gm.P * GeneralLinearGroup.map (e₅.comp (ZHat.proj p₅))
      (V_gm.gal (σ_cyc ^ m))).val ij.1 ij.2
  have hY_P : aeval evalP5 P_pi = 1 * (Real.pi : ℂ) := by
    change aeval evalP5 (C (-(2⁻¹ : K_gauss) * ⟨I, I_mem_K_gauss⟩) * X (GM.letter, GM.letter)) = _
    rw [map_mul, aeval_C, aeval_X]
    change (algebraMap K_gauss ℂ) (-(2⁻¹ : K_gauss) * ⟨I, I_mem_K_gauss⟩) *
      V_gm.P.val GM.letter GM.letter = 1 * (Real.pi : ℂ)
    rw [hP_pi]
    change (-(2⁻¹ : ℂ) * I) * (2 * (Real.pi : ℂ) * I) = 1 * (Real.pi : ℂ)
    have hIsq : (I : ℂ) * I = -1 := by rw [← sq, Complex.I_sq]
    calc (-(2⁻¹ : ℂ) * I) * (2 * (Real.pi : ℂ) * I)
        = -(I * I) * (Real.pi : ℂ) * ((2⁻¹ : ℂ) * 2) := by ring
      _ = 1 * (Real.pi : ℂ) := by rw [hIsq]; norm_num
  have hY_gal : ∀ m : ℕ,
      aeval (evalGal5 m) P_pi = 1 * ((Real.pi : ℂ) * (4 : ℂ) ^ m) := by
    intro m
    have hentry : evalGal5 m (GM.letter, GM.letter) =
        (2 * (Real.pi : ℂ) * I) * (4 : ℂ) ^ m := by
      change (V_gm.P.val * ((V_gm.gal (σ_cyc ^ m)).val.map (e₅.comp (ZHat.proj p₅))))
        GM.letter GM.letter = _
      rw [Matrix.mul_apply, hword_sum, hP_empty0, zero_mul, zero_add, hP_pi]
      congr 1
      change e₅ (ZHat.proj p₅ ((V_gm.gal (σ_cyc ^ m)).val GM.letter GM.letter)) = (4 : ℂ) ^ m
      rw [hgal_p5 m, map_pow, map_ofNat]
    change aeval (evalGal5 m)
      (C (-(2⁻¹ : K_gauss) * ⟨I, I_mem_K_gauss⟩) * X (GM.letter, GM.letter)) = _
    rw [map_mul, aeval_C, aeval_X, hentry]
    change (-(2⁻¹ : ℂ) * I) * ((2 * (Real.pi : ℂ) * I) * (4 : ℂ) ^ m) =
      1 * ((Real.pi : ℂ) * (4 : ℂ) ^ m)
    have hIsq : (I : ℂ) * I = -1 := by rw [← sq, Complex.I_sq]
    calc (-(2⁻¹ : ℂ) * I) * ((2 * (Real.pi : ℂ) * I) * (4 : ℂ) ^ m)
        = (-(I * I) * ((2⁻¹ : ℂ) * 2)) * ((Real.pi : ℂ) * (4 : ℂ) ^ m) := by ring
      _ = 1 * ((Real.pi : ℂ) * (4 : ℂ) ^ m) := by rw [hIsq]; norm_num
  have hinj_pi : Function.Injective (fun m : ℕ ↦ (Real.pi : ℂ) * (4 : ℂ) ^ m) := by
    intro m₁ m₂ h
    have hnorm := congrArg Norm.norm h
    simp only [norm_mul, norm_pow, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le] at hnorm
    have hpow_eq : (4 : ℝ) ^ m₁ = (4 : ℝ) ^ m₂ := mul_left_cancel₀ Real.pi_pos.ne' hnorm
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact (pow_lt_pow_right₀ (by norm_num : (1 : ℝ) < 4) hlt).ne hpow_eq
    · exact (pow_lt_pow_right₀ (by norm_num : (1 : ℝ) < 4) hgt).ne hpow_eq.symm
  have hcons := algebraicIndependent_cons_of_motivic_orbit
    V_gm hReady hCont (algebraicIndependent_empty_type (x := (Fin.elim0 : Fin 0 → ℝ))) Real.pi
    Fin.elim0 1 P_pi 1 one_ne_zero p₅ (fun m ↦ σ_cyc ^ m)
    (fun m ↦ (Real.pi : ℂ) * (4 : ℂ) ^ m)
    (Set.infinite_range_of_injective hinj_pi)
    (fun j ↦ Fin.elim0 j) (fun _ j ↦ Fin.elim0 j)
    (map_one _) (fun _ ↦ map_one _) hY_P hY_gal
  have heq : (Fin.cons Real.pi Fin.elim0 : Fin 1 → ℝ) = ![Real.pi] := by
    ext i; fin_cases i; rfl
  rwa [heq] at hcons

private theorem mapShortPointRingHom_id_apply
    {F : Type*} [Field F] [CharZero F] [DecidableEq F]
    (A B : ℤ) (P : (shortWeierstrassCurve (A : F) (B : F)).toAffine.Point) :
    mapShortPointRingHom A B (RingHom.id F) P = P := by
  cases P with
  | zero => exact mapShortPointRingHom_zero A B _
  | @some x y hns => exact mapShortPointRingHom_some A B (RingHom.id F) x y hns

private theorem mapShortPointRingHom_comp_apply
    {F₁ F₂ F₃ : Type*} [Field F₁] [CharZero F₁] [DecidableEq F₁]
    [Field F₂] [CharZero F₂] [DecidableEq F₂] [Field F₃] [CharZero F₃] [DecidableEq F₃]
    (A B : ℤ) (f : F₁ →+* F₂) (g : F₂ →+* F₃)
    (P : (shortWeierstrassCurve (A : F₁) (B : F₁)).toAffine.Point) :
    mapShortPointRingHom A B (g.comp f) P =
      mapShortPointRingHom A B g (mapShortPointRingHom A B f P) := by
  cases P with
  | zero =>
    exact (map_zero (mapShortPointRingHom A B (g.comp f))).trans
      ((congrArg (mapShortPointRingHom A B g) (map_zero (mapShortPointRingHom A B f))).trans
        (map_zero (mapShortPointRingHom A B g))).symm
  | @some x y hns =>
    rw [mapShortPointRingHom_some, mapShortPointRingHom_some, mapShortPointRingHom_some]
    rfl

theorem periodMatNF_col_two
    {L : IntermediateField ℚ ℂ} [NumberField L]
    {A B : ℤ} [(shortWeierstrassCurve (A : ℚ) (B : ℚ)).IsElliptic]
    {ω₁ : ℝ} {hω₁ : 0 < ω₁} {τ : UpperHalfPlane}
    {hA_τ : scaleLam ω₁ ^ 4 * tateShortA (cexp (2 * Real.pi * I * (τ : ℂ))) = (A : ℂ)}
    {hB_τ : scaleLam ω₁ ^ 6 * tateShortB (cexp (2 * Real.pi * I * (τ : ℂ))) = (B : ℂ)}
    {S : (shortWeierstrassCurve (A : L) (B : L)).toAffine.Point}
    (D : AnalyticPointDataNF L A B hω₁ τ hA_τ hB_τ S) (a : Fin 4) :
    D.periodMat a 2 = if a = 2 then 2 * Real.pi * I else 0 := by
  unfold AnalyticPointDataNF.periodMat
  fin_cases a <;> simp

theorem periodMatNF_mul_heisenberg4_center
    {L : IntermediateField ℚ ℂ} [NumberField L]
    {A B : ℤ} [(shortWeierstrassCurve (A : ℚ) (B : ℚ)).IsElliptic]
    {ω₁ : ℝ} {hω₁ : 0 < ω₁} {τ : UpperHalfPlane}
    {hA_τ : scaleLam ω₁ ^ 4 * tateShortA (cexp (2 * Real.pi * I * (τ : ℂ))) = (A : ℂ)}
    {hB_τ : scaleLam ω₁ ^ 6 * tateShortB (cexp (2 * Real.pi * I * (τ : ℂ))) = (B : ℂ)}
    {S : (shortWeierstrassCurve (A : L) (B : L)).toAffine.Point}
    (D : AnalyticPointDataNF L A B hω₁ τ hA_τ hB_τ S)
    {R : Type*} [CommRing R] (φ : R →+* ℂ) (c : R) (a b : Fin 4) :
    (D.periodMat * (heisenberg4 0 0 c).map φ) a b =
      D.periodMat a b + if a = 2 ∧ b = 3 then (2 * Real.pi * I) * φ c else 0 := by
  have hgen : ∀ M : Matrix (Fin 4) (Fin 4) ℂ,
      (M * (heisenberg4 0 0 c).map φ) a b =
        M a b + if b = 3 then M a 2 * φ c else 0 := by
    intro M
    fin_cases b <;>
    · simp [heisenberg4, Matrix.mul_apply, Fin.sum_univ_four]
      try ring
  rw [hgen D.periodMat, periodMatNF_col_two D a]
  by_cases ha : a = 2 <;> by_cases hb : b = 3 <;> simp [ha, hb]

private theorem algebraicIndependent_shortIntegral_three_periods
    (L : IntermediateField ℚ ℂ) [NumberField L] [IsGalois ℚ L] (hI_L : I ∈ L)
    (A B : ℤ) [(shortWeierstrassCurve (A : ℚ) (B : ℚ)).IsElliptic]
    {τ : UpperHalfPlane} {q_r ω₁ : ℝ} (hq0 : q_r ≠ 0) (hq1 : |q_r| < 1) (hω₁ : 0 < ω₁)
    (hq_eq : cexp (2 * Real.pi * I * (τ : ℂ)) = (q_r : ℂ))
    (hA_τ : scaleLam ω₁ ^ 4 * tateShortA (cexp (2 * Real.pi * I * (τ : ℂ))) = (A : ℂ))
    (hB_τ : scaleLam ω₁ ^ 6 * tateShortB (cexp (2 * Real.pi * I * (τ : ℂ))) = (B : ℂ))
    (b_τ : ℤ) (hb_τ : 2 * τ.re = (b_τ : ℝ))
    {S₀ : (shortWeierstrassCurve (A : L) (B : L)).toAffine.Point}
    (D₀ : AnalyticPointDataNF L A B hω₁ τ hA_τ hB_τ S₀)
    (EF₀ : EllipticPeriodFrameNF D₀)
    (ℓ : ℕ) [hℓ_fact : Fact ℓ.Prime] [NeZero ℓ] (hℓ_ge5 : 5 ≤ ℓ)
    (Ψ_an : ∀ n : ℕ, (Fin 2 → ZMod (ellLvl ℓ n)) ≃+
      torsionAddSubgroup (Affine.baseChange (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine qbar)
        (ellLvl ℓ n))
    (hΨ_hom0 : ∀ n : ℕ, (Ψ_an n).toAddMonoidHom = D₀.torsionHom (ellLvl ℓ n))
    (hΨ_an0_sl2 : ∀ s : SL(2, ZMod ℓ),
      ∃ σ ∈ GK L, galoisTorsionRep (Ψ_an 0) σ = sl2ToGL s) :
    AlgebraicIndependent ℚ
      ![complexPeriod (shortWeierstrassCurve (A : ℚ) (B : ℚ)),
        realPeriod (shortWeierstrassCurve (A : ℚ) (B : ℚ)),
        Real.pi] := by
  let E := shortWeierstrassCurve (A : ℚ) (B : ℚ)
  have hreal_per := realPeriod_short_eq hq0 hq1 hω₁ τ hq_eq hA_τ hB_τ
  have hcomp_per := complexPeriod_short_eq hω₁ τ hA_τ hB_τ
  let p_ℓ : Nat.Primes := ⟨ℓ, hℓ_fact.out⟩
  let e_ℓ := TruthMines.Core.NumberTheory.Arith.Local.stdEmbInt ℓ
  let V₀ : Drive.Vertex L (Word EF₀.α 1) := EF₀.frame.vertex 1
  have hV₀_ready : V₀.Ready False := EF₀.ready_qual hI_L
  have hV₀_cont : Continuous V₀.gal := EF₀.continuous_gal
  let c_real : ℚ := if 0 < q_r then 2 else 1
  have hc_real_pos : (0 : ℝ) < (c_real : ℝ) := by
    dsimp [c_real]; split_ifs <;> norm_num
  have hreal_per_c : realPeriod E = (c_real : ℝ) * ω₁ := by
    rw [hreal_per]; dsimp [c_real]; split_ifs <;> norm_num
  let P_pi_0 : MvPolynomial (Word EF₀.α 1 × Word EF₀.α 1) L :=
    C (-(2⁻¹ : L) * ⟨I, hI_L⟩) * EF₀.YPoly 2 2
  let P_real_0 : MvPolynomial (Word EF₀.α 1 × Word EF₀.α 1) L :=
    C (c_real : L) * EF₀.YPoly 0 0
  let P_comp_0 : MvPolynomial (Word EF₀.α 1 × Word EF₀.α 1) L :=
    C (-(⟨I, hI_L⟩ : L)) *
      (C (2 : L) * EF₀.YPoly 0 1 - C (b_τ : L) * EF₀.YPoly 0 0) * EF₀.YPoly 0 0
  let evalP0 : Word EF₀.α 1 × Word EF₀.α 1 → ℂ := fun ij ↦ V₀.P.val ij.1 ij.2
  have hIsq : (I : ℂ) * I = -1 := by rw [← sq, Complex.I_sq]
  have hD₀_00 : D₀.periodMat 0 0 = (ω₁ : ℂ) := D₀.hγ₁_inv
  have hD₀_01 : D₀.periodMat 0 1 = (ω₁ : ℂ) * (τ : ℂ) := D₀.hγ₂_inv
  have hD₀_02 : D₀.periodMat 0 2 = 0 := by
    simpa using periodMatNF_col_two D₀ 0
  have hD₀_22 : D₀.periodMat 2 2 = 2 * (Real.pi : ℂ) * I := by
    simpa using periodMatNF_col_two D₀ 2
  have hP_pi_0_evalP : aeval evalP0 P_pi_0 = (Real.pi : ℂ) := by
    dsimp [P_pi_0]
    rw [map_mul, aeval_C, EF₀.aeval_YPoly_P 2 2, hD₀_22]
    change (-(2⁻¹ : ℂ) * I) * (2 * (Real.pi : ℂ) * I) = (Real.pi : ℂ)
    calc (-(2⁻¹ : ℂ) * I) * (2 * (Real.pi : ℂ) * I)
        = -(I * I) * (Real.pi : ℂ) * ((2⁻¹ : ℂ) * 2) := by ring
      _ = (Real.pi : ℂ) := by rw [hIsq]; norm_num
  have hP_real_0_evalP : aeval evalP0 P_real_0 = (realPeriod E : ℂ) := by
    dsimp [P_real_0]
    rw [map_mul, aeval_C, EF₀.aeval_YPoly_P 0 0, hD₀_00, hreal_per_c]
    push_cast; simp
  have hP_comp_0_evalP : aeval evalP0 P_comp_0 = (complexPeriod E : ℂ) := by
    dsimp [P_comp_0]
    rw [map_mul, map_mul, map_sub, map_mul, map_mul, aeval_C, aeval_C, aeval_C,
      EF₀.aeval_YPoly_P 0 1, EF₀.aeval_YPoly_P 0 0, hD₀_01, hD₀_00]
    change (-I) * (2 * ((ω₁ : ℂ) * (τ : ℂ)) - (b_τ : ℂ) * (ω₁ : ℂ)) * (ω₁ : ℂ) = _
    rw [two_mul_omega2_sub_eq_two_I_im hb_τ, hcomp_per]
    calc (-I) * (2 * I * (ω₁ : ℂ) * (τ.im : ℂ)) * (ω₁ : ℂ)
        = -(I * I) * (2 * (ω₁ : ℂ) ^ 2 * (τ.im : ℂ)) := by ring
      _ = ((2 * ω₁ ^ 2 * τ.im : ℝ) : ℂ) := by rw [hIsq]; push_cast; ring
  have hperiod_mul_G : ∀ g : GK L,
      let G := EF₀.GHom hI_L ℓ g
      (D₀.periodMat * G.map e_ℓ) 0 0 =
        (ω₁ : ℂ) * e_ℓ (G 0 0) + ((ω₁ : ℂ) * (τ : ℂ)) * e_ℓ (G 1 0) ∧
      (D₀.periodMat * G.map e_ℓ) 0 1 =
        (ω₁ : ℂ) * e_ℓ (G 0 1) + ((ω₁ : ℂ) * (τ : ℂ)) * e_ℓ (G 1 1) ∧
      (D₀.periodMat * G.map e_ℓ) 2 2 = (2 * (Real.pi : ℂ) * I) * e_ℓ (G 2 2) := by
    intro g G
    obtain ⟨_, h02, h12, h3, _, _⟩ := EF₀.GHom_upperLeft_and_det hI_L ℓ Ψ_an hΨ_hom0 g
    have h02' : G 0 2 = 0 := h02
    have h12' : G 1 2 = 0 := h12
    have h30 : G 3 0 = 0 := h3 0
    have h31 : G 3 1 = 0 := h3 1
    have h32 : G 3 2 = 0 := h3 2
    refine ⟨?_, ?_, ?_⟩
    · rw [Matrix.mul_apply, Fin.sum_univ_four]
      simp only [Matrix.map_apply, hD₀_00, hD₀_01, hD₀_02, h30, map_zero, zero_mul, mul_zero,
        add_zero]
    · rw [Matrix.mul_apply, Fin.sum_univ_four]
      simp only [Matrix.map_apply, hD₀_00, hD₀_01, hD₀_02, h31, map_zero, zero_mul, mul_zero,
        add_zero]
    · rw [Matrix.mul_apply, Fin.sum_univ_four]
      simp only [Matrix.map_apply, h02', h12', hD₀_22, h32, map_zero, mul_zero, zero_add, add_zero]
  have h2_unit_ℓ : IsUnit (2 : ℤ_[ℓ]) := by
    rw [PadicInt.isUnit_iff]
    change ‖((2 : ℕ) : ℤ_[ℓ])‖ = 1
    rw [PadicInt.norm_natCast_eq_one_iff]
    refine hℓ_fact.out.coprime_iff_not_dvd.mpr fun hdvd ↦ ?_
    have hle : ℓ ≤ 2 := Nat.le_of_dvd (by omega) hdvd
    omega
  let S_torus : Matrix (Fin 2) (Fin 2) ℤ_[ℓ] :=
    !![(2 : ℤ_[ℓ]), 0; 0, (↑h2_unit_ℓ.unit⁻¹ : ℤ_[ℓ])]
  have hS_torus_det : S_torus.det = 1 := by
    rw [Matrix.det_fin_two]
    dsimp [S_torus]
    rw [IsUnit.mul_val_inv]; norm_num
  obtain ⟨σ_torus, hσ_torus_UL, hσ_torus_22⟩ :=
    exists_sl2_padic_lifts_in_GK hI_L EF₀ hℓ_ge5 Ψ_an hΨ_hom0 hΨ_an0_sl2 S_torus hS_torus_det
  have htorus_pow : ∀ m : ℕ,
      EF₀.GHom hI_L ℓ (σ_torus ^ m) 0 0 = (2 : ℤ_[ℓ]) ^ m ∧
      EF₀.GHom hI_L ℓ (σ_torus ^ m) 1 0 = 0 ∧
      EF₀.GHom hI_L ℓ (σ_torus ^ m) 2 2 = 1 := by
    intro m
    induction m with
    | zero => rw [pow_zero, map_one]; exact ⟨rfl, rfl, rfl⟩
    | succ m ihm =>
      obtain ⟨_, h02_m, h12_m, _, _, _⟩ :=
        EF₀.GHom_upperLeft_and_det hI_L ℓ Ψ_an hΨ_hom0 (σ_torus ^ m)
      obtain ⟨_, h02_1, h12_1, h3_1, _, _⟩ :=
        EF₀.GHom_upperLeft_and_det hI_L ℓ Ψ_an hΨ_hom0 σ_torus
      have h00_1 : EF₀.GHom hI_L ℓ σ_torus 0 0 = 2 := hσ_torus_UL 0 0
      have h10_1 : EF₀.GHom hI_L ℓ σ_torus 1 0 = 0 := hσ_torus_UL 1 0
      have h30_1 : EF₀.GHom hI_L ℓ σ_torus 3 0 = 0 := h3_1 0
      have h32_1 : EF₀.GHom hI_L ℓ σ_torus 3 2 = 0 := h3_1 2
      rw [pow_succ, map_mul]
      refine ⟨?_, ?_, ?_⟩
      · rw [Matrix.mul_apply, Fin.sum_univ_four, ihm.1, h00_1, h10_1, h02_m, h30_1, pow_succ]
        ring
      · rw [Matrix.mul_apply, Fin.sum_univ_four, ihm.2.1, h00_1, h10_1, h12_m, h30_1]; ring
      · rw [Matrix.mul_apply, Fin.sum_univ_four, h02_1, h12_1, ihm.2.2, hσ_torus_22, h32_1]; ring
  have hAI_2 : AlgebraicIndependent ℚ ![realPeriod E, Real.pi] := by
    let evalGalT (m : ℕ) : Word EF₀.α 1 × Word EF₀.α 1 → ℂ := fun ij ↦
      (V₀.P * GeneralLinearGroup.map (e_ℓ.comp (ZHat.proj p_ℓ))
        (V₀.gal (σ_torus ^ m))).val ij.1 ij.2
    have hS_gal : ∀ (m : ℕ) (j : Fin 1),
        aeval (evalGalT m) (![P_pi_0] j) = (![Real.pi] j : ℂ) := by
      intro m j; fin_cases j
      dsimp [P_pi_0]
      rw [map_mul, aeval_C]
      have hy := EF₀.aeval_YPoly_gal hI_L ℓ (σ_torus ^ m) 2 2
      change aeval (evalGalT m) (EF₀.YPoly 2 2) = _ at hy
      rw [hy, (hperiod_mul_G (σ_torus ^ m)).2.2, (htorus_pow m).2.2, map_one, mul_one]
      change (-(2⁻¹ : ℂ) * I) * (2 * (Real.pi : ℂ) * I) = (Real.pi : ℂ)
      calc (-(2⁻¹ : ℂ) * I) * (2 * (Real.pi : ℂ) * I)
          = -(I * I) * (Real.pi : ℂ) * ((2⁻¹ : ℂ) * 2) := by ring
        _ = (Real.pi : ℂ) := by rw [hIsq]; norm_num
    have hY_gal : ∀ m : ℕ,
        aeval (evalGalT m) P_real_0 = 1 * ((realPeriod E : ℂ) * (2 : ℂ) ^ m) := by
      intro m
      dsimp [P_real_0]
      rw [map_mul, aeval_C]
      have hy := EF₀.aeval_YPoly_gal hI_L ℓ (σ_torus ^ m) 0 0
      change aeval (evalGalT m) (EF₀.YPoly 0 0) = _ at hy
      rw [hy, (hperiod_mul_G (σ_torus ^ m)).1, (htorus_pow m).1, (htorus_pow m).2.1,
        map_pow, map_ofNat, map_zero, mul_zero, add_zero, hreal_per_c]
      push_cast; simp [mul_assoc]
    have hreal_pos : 0 < realPeriod E := by rw [hreal_per_c]; exact mul_pos hc_real_pos hω₁
    have hinj_real : Function.Injective (fun m : ℕ ↦ (realPeriod E : ℂ) * (2 : ℂ) ^ m) := by
      intro m₁ m₂ h
      have hnorm := congrArg Norm.norm h
      simp only [norm_mul, norm_pow, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg hreal_pos.le] at hnorm
      have hpow_eq : (2 : ℝ) ^ m₁ = (2 : ℝ) ^ m₂ := mul_left_cancel₀ hreal_pos.ne' hnorm
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact (pow_lt_pow_right₀ (by norm_num : (1 : ℝ) < 2) hlt).ne hpow_eq
      · exact (pow_lt_pow_right₀ (by norm_num : (1 : ℝ) < 2) hgt).ne hpow_eq.symm
    have hcons := algebraicIndependent_cons_of_motivic_orbit
      V₀ hV₀_ready hV₀_cont algebraicIndependent_pi_singleton (realPeriod E)
      ![P_pi_0] 1 P_real_0 1 one_ne_zero p_ℓ (fun m ↦ σ_torus ^ m)
      (fun m ↦ (realPeriod E : ℂ) * (2 : ℂ) ^ m)
      (Set.infinite_range_of_injective hinj_real)
      (fun j ↦ by fin_cases j; exact hP_pi_0_evalP) hS_gal
      (map_one _) (fun _ ↦ map_one _)
      (by rw [one_mul]; exact hP_real_0_evalP) hY_gal
    have heq : (Fin.cons (realPeriod E) ![Real.pi] : Fin 2 → ℝ) = ![realPeriod E, Real.pi] := by
      ext i; fin_cases i <;> rfl
    rwa [heq] at hcons
  let S_unip : Matrix (Fin 2) (Fin 2) ℤ_[ℓ] := !![1, 1; 0, 1]
  have hS_unip_det : S_unip.det = 1 := by rw [Matrix.det_fin_two]; simp [S_unip]
  obtain ⟨σ_unip, hσ_unip_UL, hσ_unip_22⟩ :=
    exists_sl2_padic_lifts_in_GK hI_L EF₀ hℓ_ge5 Ψ_an hΨ_hom0 hΨ_an0_sl2 S_unip hS_unip_det
  have hunip_pow : ∀ m : ℕ,
      EF₀.GHom hI_L ℓ (σ_unip ^ m) 0 0 = 1 ∧
      EF₀.GHom hI_L ℓ (σ_unip ^ m) 0 1 = (m : ℤ_[ℓ]) ∧
      EF₀.GHom hI_L ℓ (σ_unip ^ m) 1 0 = 0 ∧
      EF₀.GHom hI_L ℓ (σ_unip ^ m) 1 1 = 1 ∧
      EF₀.GHom hI_L ℓ (σ_unip ^ m) 2 2 = 1 := by
    intro m
    induction m with
    | zero => rw [pow_zero, map_one]; exact ⟨rfl, by simp, rfl, rfl, rfl⟩
    | succ m ihm =>
      obtain ⟨_, h02_m, h12_m, _, _, _⟩ :=
        EF₀.GHom_upperLeft_and_det hI_L ℓ Ψ_an hΨ_hom0 (σ_unip ^ m)
      obtain ⟨_, h02_1, h12_1, h3_1, _, _⟩ :=
        EF₀.GHom_upperLeft_and_det hI_L ℓ Ψ_an hΨ_hom0 σ_unip
      have h00_1 : EF₀.GHom hI_L ℓ σ_unip 0 0 = 1 := hσ_unip_UL 0 0
      have h01_1 : EF₀.GHom hI_L ℓ σ_unip 0 1 = 1 := hσ_unip_UL 0 1
      have h10_1 : EF₀.GHom hI_L ℓ σ_unip 1 0 = 0 := hσ_unip_UL 1 0
      have h11_1 : EF₀.GHom hI_L ℓ σ_unip 1 1 = 1 := hσ_unip_UL 1 1
      have h30_1 : EF₀.GHom hI_L ℓ σ_unip 3 0 = 0 := h3_1 0
      have h31_1 : EF₀.GHom hI_L ℓ σ_unip 3 1 = 0 := h3_1 1
      have h32_1 : EF₀.GHom hI_L ℓ σ_unip 3 2 = 0 := h3_1 2
      rw [pow_succ, map_mul]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [Matrix.mul_apply, Fin.sum_univ_four, ihm.1, h00_1, h10_1, h02_m, h30_1]; ring
      · rw [Matrix.mul_apply, Fin.sum_univ_four, ihm.1, ihm.2.1, h01_1, h11_1, h02_m, h31_1]
        push_cast; ring
      · rw [Matrix.mul_apply, Fin.sum_univ_four, ihm.2.2.1, h00_1, h10_1, h12_m, h30_1]; ring
      · rw [Matrix.mul_apply, Fin.sum_univ_four, ihm.2.2.1, ihm.2.2.2.1, h01_1, h11_1, h12_m,
          h31_1]; ring
      · rw [Matrix.mul_apply, Fin.sum_univ_four, h02_1, h12_1, ihm.2.2.2.2, hσ_unip_22, h32_1]
        ring
  have hAI_3 : AlgebraicIndependent ℚ ![complexPeriod E, realPeriod E, Real.pi] := by
    let evalGalU (m : ℕ) : Word EF₀.α 1 × Word EF₀.α 1 → ℂ := fun ij ↦
      (V₀.P * GeneralLinearGroup.map (e_ℓ.comp (ZHat.proj p_ℓ))
        (V₀.gal (σ_unip ^ m))).val ij.1 ij.2
    have hY00_U : ∀ m : ℕ, aeval (evalGalU m) (EF₀.YPoly 0 0) = (ω₁ : ℂ) := by
      intro m
      have hy := EF₀.aeval_YPoly_gal hI_L ℓ (σ_unip ^ m) 0 0
      change aeval (evalGalU m) (EF₀.YPoly 0 0) = _ at hy
      rw [hy, (hperiod_mul_G (σ_unip ^ m)).1, (hunip_pow m).1, (hunip_pow m).2.2.1,
        map_one, map_zero, mul_one, mul_zero, add_zero]
    have hY01_U : ∀ m : ℕ,
        aeval (evalGalU m) (EF₀.YPoly 0 1) = (ω₁ : ℂ) * (m : ℂ) + (ω₁ : ℂ) * (τ : ℂ) := by
      intro m
      have hy := EF₀.aeval_YPoly_gal hI_L ℓ (σ_unip ^ m) 0 1
      change aeval (evalGalU m) (EF₀.YPoly 0 1) = _ at hy
      rw [hy, (hperiod_mul_G (σ_unip ^ m)).2.1, (hunip_pow m).2.1, (hunip_pow m).2.2.2.1,
        map_natCast, map_one, mul_one]
    have hY22_U : ∀ m : ℕ, aeval (evalGalU m) (EF₀.YPoly 2 2) = 2 * (Real.pi : ℂ) * I := by
      intro m
      have hy := EF₀.aeval_YPoly_gal hI_L ℓ (σ_unip ^ m) 2 2
      change aeval (evalGalU m) (EF₀.YPoly 2 2) = _ at hy
      rw [hy, (hperiod_mul_G (σ_unip ^ m)).2.2, (hunip_pow m).2.2.2.2, map_one, mul_one]
    have hS_gal : ∀ (m : ℕ) (j : Fin 2),
        aeval (evalGalU m) (![P_real_0, P_pi_0] j) = (![realPeriod E, Real.pi] j : ℂ) := by
      intro m j; fin_cases j
      · dsimp [P_real_0]
        rw [map_mul, aeval_C, hY00_U m, hreal_per_c]
        push_cast; simp
      · dsimp [P_pi_0]
        rw [map_mul, aeval_C, hY22_U m]
        change (-(2⁻¹ : ℂ) * I) * (2 * (Real.pi : ℂ) * I) = (Real.pi : ℂ)
        calc (-(2⁻¹ : ℂ) * I) * (2 * (Real.pi : ℂ) * I)
            = -(I * I) * (Real.pi : ℂ) * ((2⁻¹ : ℂ) * 2) := by ring
          _ = (Real.pi : ℂ) := by rw [hIsq]; norm_num
    let κ_comp : ℂ := -2 * I * (ω₁ : ℂ) ^ 2
    have hκ_comp_ne : κ_comp ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero)
        (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hω₁.ne'))
    have hY_gal : ∀ m : ℕ,
        aeval (evalGalU m) P_comp_0 = 1 * ((complexPeriod E : ℂ) + (m : ℂ) * κ_comp) := by
      intro m
      dsimp [P_comp_0]
      rw [map_mul, map_mul, map_sub, map_mul, map_mul, aeval_C, aeval_C, aeval_C,
        hY01_U m, hY00_U m]
      change (-I) * (2 * ((ω₁ : ℂ) * (m : ℂ) + (ω₁ : ℂ) * (τ : ℂ)) - (b_τ : ℂ) * (ω₁ : ℂ)) *
        (ω₁ : ℂ) = 1 * ((complexPeriod E : ℂ) + (m : ℂ) * κ_comp)
      have hexp :
          (-I) * (2 * ((ω₁ : ℂ) * (m : ℂ) + (ω₁ : ℂ) * (τ : ℂ)) - (b_τ : ℂ) * (ω₁ : ℂ)) *
            (ω₁ : ℂ) =
          (-I) * (2 * ((ω₁ : ℂ) * (τ : ℂ)) - (b_τ : ℂ) * (ω₁ : ℂ)) * (ω₁ : ℂ) +
            (m : ℂ) * κ_comp := by
        dsimp [κ_comp]; ring
      rw [hexp, two_mul_omega2_sub_eq_two_I_im hb_τ, hcomp_per, one_mul]
      have hbase : (-I) * (2 * I * (ω₁ : ℂ) * (τ.im : ℂ)) * (ω₁ : ℂ) =
          ((2 * ω₁ ^ 2 * τ.im : ℝ) : ℂ) := by
        calc (-I) * (2 * I * (ω₁ : ℂ) * (τ.im : ℂ)) * (ω₁ : ℂ)
            = -(I * I) * (2 * (ω₁ : ℂ) ^ 2 * (τ.im : ℂ)) := by ring
          _ = ((2 * ω₁ ^ 2 * τ.im : ℝ) : ℂ) := by rw [hIsq]; push_cast; ring
      rw [hbase]
    let P_lin : Polynomial ℂ := Polynomial.C (complexPeriod E : ℂ) + Polynomial.X
    have hP_lin_deg : 1 ≤ P_lin.natDegree := by
      refine Polynomial.le_natDegree_of_ne_zero ?_
      simp [P_lin]
    have hinf_comp : (Set.range fun m : ℕ ↦ (complexPeriod E : ℂ) + (m : ℂ) * κ_comp).Infinite := by
      have heq_fn : (fun m : ℕ ↦ (complexPeriod E : ℂ) + (m : ℂ) * κ_comp) =
          (fun m : ℕ ↦ P_lin.eval ((m : ℂ) * κ_comp)) := by
        ext m; simp [P_lin]
      rw [heq_fn]
      exact infinite_range_poly_eval_nat_mul hP_lin_deg hκ_comp_ne
    have hcons := algebraicIndependent_cons_of_motivic_orbit
      V₀ hV₀_ready hV₀_cont hAI_2 (complexPeriod E)
      ![P_real_0, P_pi_0] 1 P_comp_0 1 one_ne_zero p_ℓ (fun m ↦ σ_unip ^ m)
      (fun m ↦ (complexPeriod E : ℂ) + (m : ℂ) * κ_comp)
      hinf_comp
      (fun j ↦ by fin_cases j; exact hP_real_0_evalP; exact hP_pi_0_evalP) hS_gal
      (map_one _) (fun _ ↦ map_one _)
      (by rw [one_mul]; exact hP_comp_0_evalP) hY_gal
    have heq : (Fin.cons (complexPeriod E) ![realPeriod E, Real.pi] : Fin 3 → ℝ) =
        ![complexPeriod E, realPeriod E, Real.pi] := by
      ext i; fin_cases i <;> rfl
    rwa [heq] at hcons
  exact hAI_3

set_option maxHeartbeats 400000 in
/-- **4-Tuple Multi-Embedding Period–Regulator Algebraic Independence on Short Integral Models**:
For any Galois number field `L : IntermediateField ℚ ℂ` (`I ∈ L`), any integral short Weierstrass
curve `E = shortWeierstrassCurve (A : ℚ) (B : ℚ)` with potentially multiplicative reduction
(non-integral `j`-invariant `1 < ‖(E.map (algebraMap ℚ ℚ_[p])).j‖`, covering both multiplicative
reduction and additive reduction with negative `p`-adic `j`-valuation) at some prime `p`, and any
`ℤ`-linearly independent `r`-tuple `P₀ : Fin r → (shortWeierstrassCurve (A : L) (B : L)).toAffine.Point`
(`0 < r`), the four numbers
`![realPeriod E, complexPeriod E, Real.pi, numberFieldBsdRegulator E_L P₀]`
are algebraically independent over `ℚ`. -/
theorem algebraicIndependent_shortIntegral_periods_and_regulator
    (L : IntermediateField ℚ ℂ) [NumberField L] [IsGalois ℚ L] (hI_L : I ∈ L)
    (A B : ℤ) [hEll : (shortWeierstrassCurve (A : ℚ) (B : ℚ)).IsElliptic]
    (p : ℕ) [Fact p.Prime]
    (hE_mult : 1 < ‖((shortWeierstrassCurve (A : ℚ) (B : ℚ)).map (algebraMap ℚ ℚ_[p])).j‖)
    {r : ℕ} (hr : 0 < r)
    {P₀ : Fin r → (shortWeierstrassCurve (A : L) (B : L)).toAffine.Point}
    (hP₀ : LinearIndependent ℤ P₀) :
    AlgebraicIndependent ℚ
      ![realPeriod (shortWeierstrassCurve (A : ℚ) (B : ℚ)),
        complexPeriod (shortWeierstrassCurve (A : ℚ) (B : ℚ)),
        Real.pi,
        numberFieldBsdRegulator (shortWeierstrassCurve (A : L) (B : L)) P₀] := by
  classical
  have _ : Drive.Closure := Drive.assemblyStepClosure
  let E := shortWeierstrassCurve (A : ℚ) (B : ℚ)
  let E_L := shortWeierstrassCurve (A : L) (B : L)
  let σ₀_emb : L →+* ℂ := algebraMap L ℂ
  have hgalAut_id : (galAutOfEmb L σ₀_emb).toRingHom = RingHom.id L := by
    refine RingHom.ext fun x ↦ ?_
    exact (algebraMap L ℂ).injective (algebraMap_galAutOfEmb L σ₀_emb x)
  -- Step 1: Real/complex Tate uniformization parameters & period formulas for `E`:
  obtain ⟨hΔ_ne0, hA_ne0, hB_ne0⟩ :=
    shortIntegralA_ne_zero_and_B_ne_zero_of_mult A B p hE_mult
  obtain ⟨τ, q_r, ω₁, hq0_abs, hq1, hω₁, hq_eq, hA_qr, hB_qr⟩ :=
    exists_real_tate_uniformization_params A B hΔ_ne0 hA_ne0 hB_ne0
  have hq0 : q_r ≠ 0 := abs_pos.mp hq0_abs
  have hA_τ : scaleLam ω₁ ^ 4 * tateShortA (cexp (2 * Real.pi * I * (τ : ℂ))) = (A : ℂ) := by
    rw [hq_eq]; exact hA_qr
  have hB_τ : scaleLam ω₁ ^ 6 * tateShortB (cexp (2 * Real.pi * I * (τ : ℂ))) = (B : ℂ) := by
    rw [hq_eq]; exact hB_qr
  obtain ⟨b_τ, hb_τ, _⟩ := exists_two_mul_re_eq_int_of_cexp_eq_ofReal hq0 hq_eq
  -- Step 2: Galois-orbit free `ℤ`-basis `B_pts` and joint Bashmakov–Sah / `SL(2, ℤ_ℓ)` setup:
  obtain ⟨M_clear, hM_ge1, hQ_indep, hQ_bad, R_dim, hR_pos, B_pts, nCoeff,
      hB_indep, hnCoeff00_ne0, hQ_decomp⟩ :=
    exists_galois_orbit_free_basis_and_bad_clearing L hr hP₀
  let Q : Fin r → E_L.toAffine.Point := fun i ↦ M_clear • P₀ i
  have hB_inf : ∀ a : Fin R_dim, ¬ IsOfFinAddOrder (B_pts a) := by
    intro a hfin
    obtain ⟨k, hk_pos, hk0⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp hfin
    let c_a : Fin R_dim → ℤ := Pi.single a (k : ℤ)
    have hsum : ∑ b : Fin R_dim, c_a b • B_pts b = 0 := by
      rw [Finset.sum_eq_single a (fun b _ hba ↦ by simp [c_a, Pi.single_eq_of_ne hba])
        (fun hnot ↦ (hnot (Finset.mem_univ a)).elim)]
      simpa [c_a, natCast_zsmul] using hk0
    have ha0 := Fintype.linearIndependent_iff.mp hB_indep c_a hsum a
    simp [c_a] at ha0; omega
  have hB_ne0 : ∀ a : Fin R_dim, B_pts a ≠ 0 := fun a h0 ↦
    hB_inf a (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨1, Nat.one_pos, by simpa using h0⟩)
  choose z_basis _ hz_basis_param using fun a : Fin R_dim ↦
    exists_conjugate_symmetric_uniformizers L hI_L hq0 hq1 hq_eq hω₁ hA_τ hB_τ (hB_ne0 a)
  choose D_basis _ using fun a : Fin R_dim ↦
    exists_analyticPointDataNF L hω₁ τ hA_τ hB_τ (hB_inf a) (hz_basis_param a σ₀_emb)
  let a₀ : Fin R_dim := ⟨0, hR_pos⟩
  let D₀ := D_basis a₀
  obtain ⟨EF₀, -⟩ : ∃ EF : EllipticPeriodFrameNF D₀, True :=
    ⟨D₀.exists_periodFrame.some, trivial⟩
  obtain ⟨ℓ, hℓ_fact, hℓ_ne, hℓ_ge5, Ψ_an, hΨ_hom0, hΨ_an0_sl2,
      g₁, g₀, σ₁, τ₁, τ₀, γ_heis, hτ₁, hτ₀, hγ, hfix, hfix_ne0, hshift0⟩ :=
    exists_bashmakov_sah_heisenberg_elements_nf L p hE_mult hω₁ τ hA_τ hB_τ hR_pos hB_indep D_basis
  have _ : Fact ℓ.Prime := hℓ_fact
  have _ : NeZero ℓ := hℓ_ne
  let p_ℓ : Nat.Primes := ⟨ℓ, hℓ_fact.out⟩
  let e_ℓ := TruthMines.Core.NumberTheory.Arith.Local.stdEmbInt ℓ
  -- Step 3: 3-tuple period independence:
  let V₀ : Drive.Vertex L (Word EF₀.α 1) := EF₀.frame.vertex 1
  have hV₀_ready : V₀.Ready False := EF₀.ready_qual hI_L
  have hV₀_cont : Continuous V₀.gal := EF₀.continuous_gal
  let c_real : ℚ := if 0 < q_r then 2 else 1
  have hreal_per_c : realPeriod E = (c_real : ℝ) * ω₁ := by
    rw [realPeriod_short_eq hq0 hq1 hω₁ τ hq_eq hA_τ hB_τ]
    dsimp [c_real]; split_ifs <;> norm_num
  have hcomp_per := complexPeriod_short_eq hω₁ τ hA_τ hB_τ
  have hIsq : (I : ℂ) * I = -1 := by rw [← sq, Complex.I_sq]
  have hD₀_00 : D₀.periodMat 0 0 = (ω₁ : ℂ) := D₀.hγ₁_inv
  have hD₀_01 : D₀.periodMat 0 1 = (ω₁ : ℂ) * (τ : ℂ) := D₀.hγ₂_inv
  have hD₀_22 : D₀.periodMat 2 2 = 2 * (Real.pi : ℂ) * I := by
    simpa using periodMatNF_col_two D₀ 2
  have hAI_3 :=
    algebraicIndependent_shortIntegral_three_periods L hI_L A B hq0 hq1 hω₁ hq_eq hA_τ hB_τ
      b_τ hb_τ D₀ EF₀ ℓ hℓ_ge5 Ψ_an hΨ_hom0 hΨ_an0_sl2
  -- Step 4: Adjoin `numberFieldBsdRegulator E_L Q` via multi-embedding Heisenberg commutator `γ_heis ^ m`:
  let PairIdx := {ij : Fin r × Fin r // ij.1 < ij.2}
  let Idx := Fin r ⊕ PairIdx
  let ptOf : Idx → E_L.toAffine.Point
    | .inl i => Q i
    | .inr ij => Q ij.1.1 + Q ij.1.2
  let c_s : Idx → (L →+* ℂ) → Fin R_dim → ℤ
    | .inl i, σ, a => nCoeff σ i a
    | .inr ij, σ, a => nCoeff σ ij.1.1 a + nCoeff σ ij.1.2 a
  have hpt_decomp : ∀ (s : Idx) (σ : L →+* ℂ),
      mapShortPointRingHom A B (galAutOfEmb L σ).toRingHom (ptOf s) =
        ∑ a : Fin R_dim, c_s s σ a • B_pts a := by
    rintro (i | ij) σ
    · exact hQ_decomp σ i
    · have h1 : mapShortPointRingHom A B (galAutOfEmb L σ).toRingHom (Q ij.1.1) =
          ∑ a : Fin R_dim, nCoeff σ ij.1.1 a • B_pts a := hQ_decomp σ ij.1.1
      have h2 : mapShortPointRingHom A B (galAutOfEmb L σ).toRingHom (Q ij.1.2) =
          ∑ a : Fin R_dim, nCoeff σ ij.1.2 a • B_pts a := hQ_decomp σ ij.1.2
      change mapShortPointRingHom A B (galAutOfEmb L σ).toRingHom (Q ij.1.1 + Q ij.1.2) =
        ∑ a : Fin R_dim, (nCoeff σ ij.1.1 a + nCoeff σ ij.1.2 a) • B_pts a
      rw [map_add, h1, h2, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun a _ ↦ (add_smul _ _ _).symm
  have hpt_inf : ∀ s : Idx, ¬ IsOfFinAddOrder (ptOf s) := by
    rintro (i | ij) hfin
    · obtain ⟨k, hk_pos, hk0⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp hfin
      let c_i : Fin r → ℤ := Pi.single i (k : ℤ)
      have hsum : ∑ j : Fin r, c_i j • Q j = 0 := by
        rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [c_i, Pi.single_eq_of_ne hji])
          (fun hnot ↦ (hnot (Finset.mem_univ i)).elim)]
        simpa [c_i, natCast_zsmul] using hk0
      have hi0 := Fintype.linearIndependent_iff.mp hQ_indep c_i hsum i
      simp [c_i] at hi0; omega
    · obtain ⟨k, hk_pos, hk0⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp hfin
      dsimp [ptOf] at hk0
      rw [nsmul_add] at hk0
      let c₁ : Fin r → ℤ := Pi.single ij.1.1 (k : ℤ)
      let c₂ : Fin r → ℤ := Pi.single ij.1.2 (k : ℤ)
      let c_vec : Fin r → ℤ := c₁ + c₂
      have hsum : ∑ j : Fin r, c_vec j • Q j = 0 := by
        have hsplit : (∑ j : Fin r, c_vec j • Q j) =
            (∑ j : Fin r, c₁ j • Q j) + (∑ j : Fin r, c₂ j • Q j) := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun j _ ↦ add_smul _ _ _
        rw [hsplit,
          Finset.sum_eq_single ij.1.1 (fun j _ hji ↦ by simp [c₁, Pi.single_eq_of_ne hji])
            (fun hnot ↦ (hnot (Finset.mem_univ _)).elim),
          Finset.sum_eq_single ij.1.2 (fun j _ hji ↦ by simp [c₂, Pi.single_eq_of_ne hji])
            (fun hnot ↦ (hnot (Finset.mem_univ _)).elim)]
        simpa [c₁, c₂, natCast_zsmul] using hk0
      have hi0 := Fintype.linearIndependent_iff.mp hQ_indep c_vec hsum ij.1.1
      have hne : ij.1.1 ≠ ij.1.2 := ij.2.ne
      dsimp [c_vec, c₁, c₂] at hi0
      rw [Pi.single_eq_same, Pi.single_eq_of_ne hne, add_zero] at hi0
      omega
  have hpt_ne0 : ∀ s : Idx, ptOf s ≠ 0 := fun s h0 ↦
    hpt_inf s (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨1, Nat.one_pos, by simpa using h0⟩)
  have hpt_bad : ∀ (s : Idx) (v : FinitePlace L),
      v ((2 * (4 * A ^ 3 + 27 * B ^ 2) : ℤ) : L) < 1 →
      ptOf s ∈ finitePlaceFormalDiskSubgroup A B v := by
    intro s v hv
    have h1 : ∀ i : Fin r, Q i ∈ finitePlaceFormalDiskSubgroup A B v := by
      intro i
      have h := hQ_bad σ₀_emb i v hv
      rwa [hgalAut_id, mapShortPointRingHom_id_apply] at h
    cases s with
    | inl i => exact h1 i
    | inr ij => exact (finitePlaceFormalDiskSubgroup A B v).add_mem (h1 ij.1.1) (h1 ij.1.2)
  choose z_s hz_s_conj hz_s_param using fun s : Idx ↦
    exists_conjugate_symmetric_uniformizers L hI_L hq0 hq1 hq_eq hω₁ hA_τ hB_τ (hpt_ne0 s)
  have hpt_gal_inf : ∀ (s : Idx) (σ : L →+* ℂ),
      ¬ IsOfFinAddOrder (mapShortPointRingHom A B (galAutOfEmb L σ).toRingHom (ptOf s)) := by
    intro s σ hfin
    obtain ⟨k, hk_pos, hk0⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp hfin
    rw [← map_nsmul] at hk0
    have h0 := mapShortPointRingHom_injective A B (galAutOfEmb L σ).toRingHom
      (hk0.trans (mapShortPointRingHom_zero A B _).symm)
    exact hpt_inf s (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨k, hk_pos, h0⟩)
  have hz_s_gal_param : ∀ (s : Idx) (σ : L →+* ℂ),
      ellipticParamPoint hω₁ τ hA_τ hB_τ (z_s s σ) =
        mapShortPointRingHom A B (algebraMap L ℂ)
          (mapShortPointRingHom A B (galAutOfEmb L σ).toRingHom (ptOf s)) := by
    intro s σ
    rw [hz_s_param s σ]
    conv_lhs => rw [← ringHom_comp_galAutOfEmb L σ]
    exact mapShortPointRingHom_comp_apply A B (galAutOfEmb L σ).toRingHom (algebraMap L ℂ) (ptOf s)
  choose D_s hD_s_z using fun (s : Idx) (σ : L →+* ℂ) ↦
    exists_analyticPointDataNF L hω₁ τ hA_τ hB_τ (hpt_gal_inf s σ) (hz_s_gal_param s σ)
  obtain ⟨EF_s, -⟩ : ∃ EF : ∀ (s : Idx) (σ : L →+* ℂ), EllipticPeriodFrameNF (D_s s σ), True :=
    ⟨fun s σ ↦ (D_s s σ).exists_periodFrame.some, trivial⟩
  have hheight_id := fun s : Idx ↦
    numberField_cleared_period_height_identity L hq1 hq_eq hb_τ hω₁ hA_τ hB_τ
      (hpt_inf s) (hpt_bad s) (z_s s) (hz_s_conj s) (hz_s_param s) (D_s s) (hD_s_z s)
  choose r_S_fn k_S_fn hr_S_pos hheight_s_eq using fun s : Idx ↦ (hheight_id s).2.2
  choose V_gm hV_gm_ready hV_gm_cont hV_gm_log _ _ hV_gm_comm using fun s : Idx ↦
    exists_gm_log_vertex_nf L hI_L (r_S_fn s) (hr_S_pos s)
  -- Kummer linearity `Δ_heis s σ = (c_s s σ a₀ : ℤ_[ℓ]) ^ 2 * Δ_base`:
  have hΨ_hom_s : ∀ (s : Idx) (σ : L →+* ℂ) (n : ℕ),
      (Ψ_an n).toAddMonoidHom = (D_s s σ).torsionHom (ellLvl ℓ n) :=
    fun s σ n ↦ (hΨ_hom0 n).trans (D₀.torsionHom_eq (D_s s σ) (ellLvl ℓ n))
  have hkum_lin : ∀ (τ_g : GK L),
      (∀ n : ℕ, galoisTorsionRep (Ψ_an n) (τ_g : GQ) = 1) →
      (∀ (n : ℕ) (a : Fin R_dim), a.1 ≠ 0 →
        Point.map (W' := E.toAffine) (τ_g : GQ).toAlgHom ((D_basis a).divPt (ellLvl ℓ n)) =
          (D_basis a).divPt (ellLvl ℓ n)) →
      ∀ (s : Idx) (σ : L →+* ℂ),
        (EF_s s σ).GHom hI_L ℓ τ_g 0 3 = (c_s s σ a₀ : ℤ_[ℓ]) * EF₀.GHom hI_L ℓ τ_g 0 3 ∧
        (EF_s s σ).GHom hI_L ℓ τ_g 1 3 = (c_s s σ a₀ : ℤ_[ℓ]) * EF₀.GHom hI_L ℓ τ_g 1 3 := by
    intro τ_g hfix_g hfix_ne s σ
    have hfix_tors : ∀ (n : ℕ) (T : (Affine.baseChange E.toAffine qbar).Point),
        T ∈ torsionAddSubgroup (Affine.baseChange E.toAffine qbar) (ellLvl ℓ n) →
        Point.map (W' := E.toAffine) (τ_g : GQ).toAlgHom T = T := by
      intro n T hT
      obtain ⟨v, hv⟩ := (Ψ_an n).surjective ⟨T, hT⟩
      have hv1 : (Ψ_an n v).1 = T := congrArg Subtype.val hv
      rw [← hv1]
      apply (galoisTorsionRep_mulVec_iff (Ψ_an n) (τ_g : GQ) v v).mp
      rw [hfix_g n, Units.val_one, Matrix.one_mulVec]
    have hmod : ∀ n : ℕ,
        toZModEllLvl ℓ n ((EF_s s σ).GHom hI_L ℓ τ_g 0 3) =
          toZModEllLvl ℓ n ((c_s s σ a₀ : ℤ_[ℓ]) * EF₀.GHom hI_L ℓ τ_g 0 3) ∧
        toZModEllLvl ℓ n ((EF_s s σ).GHom hI_L ℓ τ_g 1 3) =
          toZModEllLvl ℓ n ((c_s s σ a₀ : ℤ_[ℓ]) * EF₀.GHom hI_L ℓ τ_g 1 3) := by
      intro n
      let M_n := ellLvl ℓ n
      have _ : NeZero M_n := inferInstanceAs (NeZero (ellLvl ℓ n))
      let T_0 := Point.map (W' := E.toAffine) (τ_g : GQ).toAlgHom (D₀.divPt M_n) - D₀.divPt M_n
      have hT0_mem : T_0 ∈ torsionAddSubgroup (Affine.baseChange E.toAffine qbar) M_n := by
        change M_n • T_0 = 0
        have h1 : M_n • Point.map (W' := E.toAffine) (τ_g : GQ).toAlgHom (D₀.divPt M_n) =
            M_n • D₀.divPt M_n := by
          rw [← map_nsmul, D₀.nsmul_divPt (m := M_n), point_map_toQbarPointNF L A B τ_g (B_pts a₀)]
        have hsp : Point.map (W' := E.toAffine) (τ_g : GQ).toAlgHom (D₀.divPt M_n) =
            T_0 + D₀.divPt M_n := by dsimp [T_0]; abel
        have h2 := congrArg (fun X ↦ M_n • X) hsp
        rw [nsmul_add, h1] at h2
        exact add_right_cancel (h2.symm.trans (zero_add _).symm)
      let u_0 : Fin 2 → ZMod M_n := (Ψ_an n).symm ⟨T_0, hT0_mem⟩
      have hu0_shift : Point.map (W' := E.toAffine) (τ_g : GQ).toAlgHom (D₀.divPt M_n) =
          D₀.divPt M_n + (Ψ_an n u_0).1 := by
        have hΨ : (Ψ_an n u_0).1 = T_0 :=
          congrArg Subtype.val ((Ψ_an n).apply_symm_apply ⟨T_0, hT0_mem⟩)
        rw [hΨ]; dsimp [T_0]; abel
      have h0_kum := (EF₀.GHom_eq_heisenberg4_of_fix_torsion hI_L ℓ Ψ_an hΨ_hom0 τ_g hfix_g).2
        n u_0 hu0_shift
      let T_lin := (D_s s σ).divPt M_n - ∑ a : Fin R_dim, c_s s σ a • (D_basis a).divPt M_n
      have hT_lin_mem : T_lin ∈ torsionAddSubgroup (Affine.baseChange E.toAffine qbar) M_n := by
        change M_n • T_lin = 0
        have h1 : M_n • (D_s s σ).divPt M_n =
            M_n • (∑ a : Fin R_dim, c_s s σ a • (D_basis a).divPt M_n) := by
          rw [(D_s s σ).nsmul_divPt (m := M_n), hpt_decomp s σ, map_sum, Finset.smul_sum]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [map_zsmul, ← (D_basis a).nsmul_divPt (m := M_n), smul_comm]
        have hsp : (D_s s σ).divPt M_n =
            T_lin + ∑ a : Fin R_dim, c_s s σ a • (D_basis a).divPt M_n := by
          dsimp [T_lin]; abel
        have h2 := congrArg (fun X ↦ M_n • X) hsp
        rw [nsmul_add, h1] at h2
        exact add_right_cancel (h2.symm.trans (zero_add _).symm)
      have hT_lin_fix : Point.map (W' := E.toAffine) (τ_g : GQ).toAlgHom T_lin = T_lin :=
        hfix_tors n T_lin hT_lin_mem
      have hsum_shift :
          Point.map (W' := E.toAffine) (τ_g : GQ).toAlgHom
              (∑ a : Fin R_dim, c_s s σ a • (D_basis a).divPt M_n) =
            (∑ a : Fin R_dim, c_s s σ a • (D_basis a).divPt M_n) +
              c_s s σ a₀ • (Ψ_an n u_0).1 := by
        rw [map_sum]
        have hterm : ∀ a : Fin R_dim,
            Point.map (W' := E.toAffine) (τ_g : GQ).toAlgHom
                (c_s s σ a • (D_basis a).divPt M_n) =
              c_s s σ a • (D_basis a).divPt M_n +
                if a = a₀ then c_s s σ a₀ • (Ψ_an n u_0).1 else 0 := by
          intro a
          rw [map_zsmul]
          by_cases ha : a = a₀
          · subst ha
            change c_s s σ a₀ • Point.map (W' := E.toAffine) (τ_g : GQ).toAlgHom (D₀.divPt M_n) = _
            rw [hu0_shift, smul_add, ite_eq_left rfl]
          · have ha_val : a.1 ≠ 0 := fun h0 ↦ ha (Fin.ext h0)
            rw [hfix_ne n a ha_val, ite_eq_right ha, add_zero]
        simp_rw [hterm]
        rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ a₀]
        simp
      have hs_decomp : (D_s s σ).divPt M_n =
          (∑ a : Fin R_dim, c_s s σ a • (D_basis a).divPt M_n) + T_lin := by
        dsimp [T_lin]; abel
      have hs_shift : Point.map (W' := E.toAffine) (τ_g : GQ).toAlgHom ((D_s s σ).divPt M_n) =
          (D_s s σ).divPt M_n + (Ψ_an n (c_s s σ a₀ • u_0)).1 := by
        conv_lhs => rw [hs_decomp]
        rw [map_add, hsum_shift, hT_lin_fix, map_zsmul (Ψ_an n), AddSubgroup.coe_zsmul, hs_decomp]
        abel
      have hs_kum := ((EF_s s σ).GHom_eq_heisenberg4_of_fix_torsion
        hI_L ℓ Ψ_an (hΨ_hom_s s σ) τ_g hfix_g).2 n (c_s s σ a₀ • u_0) hs_shift
      rw [map_mul, map_mul, map_intCast, h0_kum.1, h0_kum.2]
      simpa only [Pi.smul_apply, zsmul_eq_mul] using hs_kum
    exact ⟨padicInt_ext_of_toZModEllLvl fun n ↦ (hmod n).1,
      padicInt_ext_of_toZModEllLvl fun n ↦ (hmod n).2⟩
  let Δ_base : ℤ_[ℓ] :=
    EF₀.GHom hI_L ℓ τ₁ 0 3 * EF₀.GHom hI_L ℓ τ₀ 1 3 -
      EF₀.GHom hI_L ℓ τ₁ 1 3 * EF₀.GHom hI_L ℓ τ₀ 0 3
  have hΔ_base_ne0 : Δ_base ≠ 0 := by
    have h1 := (EF₀.GHom_eq_heisenberg4_of_fix_torsion
      hI_L ℓ Ψ_an hΨ_hom0 τ₁ (fun n ↦ (hfix n).1)).2 0 ![(2 : ZMod ℓ), 0] hshift0.1
    have h0 := (EF₀.GHom_eq_heisenberg4_of_fix_torsion
      hI_L ℓ Ψ_an hΨ_hom0 τ₀ (fun n ↦ (hfix n).2)).2 0 ![0, (2 : ZMod ℓ)] hshift0.2
    have hmod4 : toZModEllLvl ℓ 0 Δ_base = (4 : ZMod ℓ) := by
      dsimp -zeta only [Δ_base]
      rw [map_sub, map_mul, map_mul, h1.1, h1.2, h0.1, h0.2]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num
    have h4_ne0 : (4 : ZMod ℓ) ≠ 0 := by
      intro hz
      have hnat : ((4 : ℕ) : ZMod ℓ) = 0 := by simpa using hz
      have hdvd : ℓ ∣ 4 := (ZMod.natCast_eq_zero_iff 4 ℓ).mp hnat
      have hle : ℓ ≤ 4 := Nat.le_of_dvd (by omega) hdvd
      omega
    intro hzero
    rw [hzero, map_zero] at hmod4
    exact h4_ne0 hmod4.symm
  let Δ_heis (s : Idx) (σ : L →+* ℂ) : ℤ_[ℓ] :=
    (EF_s s σ).GHom hI_L ℓ τ₁ 0 3 * (EF_s s σ).GHom hI_L ℓ τ₀ 1 3 -
      (EF_s s σ).GHom hI_L ℓ τ₁ 1 3 * (EF_s s σ).GHom hI_L ℓ τ₀ 0 3
  have hΔ_heis_eq : ∀ (s : Idx) (σ : L →+* ℂ),
      Δ_heis s σ = (c_s s σ a₀ : ℤ_[ℓ]) ^ 2 * Δ_base := by
    intro s σ
    obtain ⟨hu1, hv1⟩ :=
      hkum_lin τ₁ (fun n ↦ (hfix n).1) (fun n a ha ↦ (hfix_ne0 n a ha).1) s σ
    obtain ⟨hu0, hv0⟩ :=
      hkum_lin τ₀ (fun n ↦ (hfix n).2) (fun n a ha ↦ (hfix_ne0 n a ha).2) s σ
    dsimp -zeta only [Δ_heis, Δ_base]
    rw [hu1, hv1, hu0, hv0]; ring
  -- Combined `Drive.Vertex.sigma` across `V₀`, `(EF_s s σ)`, and `V_gm s`:
  let Comp := Unit ⊕ (Idx × (L →+* ℂ)) ⊕ Idx
  let δ : Comp → Type
    | .inl () => Word EF₀.α 1
    | .inr (.inl p) => Word (EF_s p.1 p.2).α 1
    | .inr (.inr _) => Word Unit 1
  let _ : ∀ k : Comp, Fintype (δ k) := fun k ↦ by
    rcases k with ⟨⟩ | (p | s) <;> dsimp [δ] <;> infer_instance
  let _ : ∀ k : Comp, DecidableEq (δ k) := fun k ↦ by
    rcases k with ⟨⟩ | (p | s) <;> dsimp [δ] <;> infer_instance
  let V_comp : ∀ k : Comp, Drive.Vertex L (δ k)
    | .inl () => V₀
    | .inr (.inl p) => (EF_s p.1 p.2).frame.vertex 1
    | .inr (.inr s) => V_gm s
  let ι_tot := Σ k : Comp, δ k
  obtain ⟨V_tot, hV_tot_def⟩ : ∃ V : Drive.Vertex L ι_tot, V = Drive.Vertex.sigma V_comp :=
    ⟨_, rfl⟩
  have hV_tot_ready : V_tot.Ready False := by
    rw [hV_tot_def]
    exact Drive.Vertex.Ready.sigma fun k ↦ by
      rcases k with ⟨⟩ | (p | s)
      · exact hV₀_ready
      · exact (EF_s p.1 p.2).ready_qual hI_L
      · exact hV_gm_ready s
  have hV_tot_cont : Continuous V_tot.gal := by
    rw [hV_tot_def]
    exact Drive.Vertex.continuous_gal_sigma fun k ↦ by
      rcases k with ⟨⟩ | (p | s)
      · exact hV₀_cont
      · exact (EF_s p.1 p.2).continuous_gal
      · exact hV_gm_cont s
  let φ_ℓ : ZHat →+* ℂ := e_ℓ.comp (ZHat.proj p_ℓ)
  let evalP : ι_tot × ι_tot → ℂ := fun ij ↦ V_tot.P.val ij.1 ij.2
  let evalGal (m : ℕ) : ι_tot × ι_tot → ℂ := fun ij ↦
    (V_tot.P * GeneralLinearGroup.map φ_ℓ (V_tot.gal (γ_heis ^ m))).val ij.1 ij.2
  let liftComp (k : Comp) (f : MvPolynomial (δ k × δ k) L) :
      MvPolynomial (ι_tot × ι_tot) L :=
    MvPolynomial.rename (fun uv : δ k × δ k ↦ ((⟨k, uv.1⟩ : ι_tot), (⟨k, uv.2⟩ : ι_tot))) f
  have haeval_lift_P : ∀ (k : Comp) (f : MvPolynomial (δ k × δ k) L),
      aeval evalP (liftComp k f) = aeval (fun uv : δ k × δ k ↦ (V_comp k).P.val uv.1 uv.2) f := by
    intro k f
    dsimp only [liftComp]
    rw [MvPolynomial.aeval_rename]
    refine congrFun (congrArg DFunLike.coe (MvPolynomial.algHom_ext fun uv ↦ ?_)) f
    simp only [aeval_X, Function.comp_apply]
    change V_tot.P.val ⟨k, uv.1⟩ ⟨k, uv.2⟩ = _
    rw [hV_tot_def, Drive.Vertex.sigma_P, Groups.glBlock_val, Matrix.blockDiagonal'_apply_eq]
  have haeval_lift_gal : ∀ (m : ℕ) (k : Comp) (f : MvPolynomial (δ k × δ k) L),
      aeval (evalGal m) (liftComp k f) =
        aeval (fun uv : δ k × δ k ↦
          ((V_comp k).P * GeneralLinearGroup.map φ_ℓ ((V_comp k).gal (γ_heis ^ m))).val
            uv.1 uv.2) f := by
    intro m k f
    dsimp only [liftComp]
    rw [MvPolynomial.aeval_rename]
    refine congrFun (congrArg DFunLike.coe (MvPolynomial.algHom_ext fun uv ↦ ?_)) f
    simp only [aeval_X, Function.comp_apply]
    change (V_tot.P * GeneralLinearGroup.map φ_ℓ (V_tot.gal (γ_heis ^ m))).val ⟨k, uv.1⟩ ⟨k, uv.2⟩ = _
    rw [hV_tot_def, Drive.Vertex.sigma_P, Drive.Vertex.sigma_gal, Groups.map_glBlock,
      ← map_mul Groups.glBlock, Groups.glBlock_val, Matrix.blockDiagonal'_apply_eq]; rfl
  let Y₀ (a b : Fin 4) : MvPolynomial (ι_tot × ι_tot) L :=
    liftComp (.inl ()) (EF₀.YPoly a b)
  let Y_ell (s : Idx) (σ : L →+* ℂ) (a b : Fin 4) : MvPolynomial (ι_tot × ι_tot) L :=
    liftComp (.inr (.inl (s, σ))) ((EF_s s σ).YPoly a b)
  let L_log (s : Idx) : MvPolynomial (ι_tot × ι_tot) L :=
    liftComp (.inr (.inr s)) (X (GM.letter, GM.empty))
  have hY₀_P : ∀ a b : Fin 4, aeval evalP (Y₀ a b) = D₀.periodMat a b :=
    fun a b ↦ (haeval_lift_P (.inl ()) (EF₀.YPoly a b)).trans (EF₀.aeval_YPoly_P a b)
  have hY₀_gal : ∀ (m : ℕ) (a b : Fin 4),
      ¬ (a = 2 ∧ b = 3) → aeval (evalGal m) (Y₀ a b) = D₀.periodMat a b := by
    intro m a b hnot
    rw [haeval_lift_gal m (.inl ()) (EF₀.YPoly a b)]
    change aeval (fun uv ↦ (((EF₀.frame.vertex 1).P *
        GeneralLinearGroup.map (e_ℓ.comp (ZHat.proj p_ℓ))
          (((EF₀.frame.vertex 1).gal (γ_heis ^ m)))).val uv.1 uv.2))
      (EF₀.YPoly a b) = _
    rw [EF₀.aeval_YPoly_gal hI_L ℓ (γ_heis ^ m) a b]
    have hpow := EF₀.GHom_heisenberg_pow hI_L ℓ Ψ_an hΨ_hom0 hγ
      (fun n ↦ (hfix n).1) (fun n ↦ (hfix n).2) m
    change EF₀.GHom hI_L ℓ (γ_heis ^ m) = heisenberg4 0 0 (4 * (m : ℤ_[ℓ]) * Δ_base) at hpow
    rw [hpow, periodMatNF_mul_heisenberg4_center D₀ e_ℓ, ite_eq_right hnot, add_zero]
  have hY_ell_P : ∀ (s : Idx) (σ : L →+* ℂ) (a b : Fin 4),
      aeval evalP (Y_ell s σ a b) = (D_s s σ).periodMat a b :=
    fun s σ a b ↦ (haeval_lift_P (.inr (.inl (s, σ))) ((EF_s s σ).YPoly a b)).trans
      ((EF_s s σ).aeval_YPoly_P a b)
  have hY_ell_gal : ∀ (m : ℕ) (s : Idx) (σ : L →+* ℂ) (a b : Fin 4),
      aeval (evalGal m) (Y_ell s σ a b) =
        (D_s s σ).periodMat a b +
          if a = 2 ∧ b = 3 then
            (2 * Real.pi * I) * e_ℓ (4 * (m : ℤ_[ℓ]) * Δ_heis s σ)
          else 0 := by
    intro m s σ a b
    rw [haeval_lift_gal m (.inr (.inl (s, σ))) ((EF_s s σ).YPoly a b)]
    change aeval (fun uv ↦ ((((EF_s s σ).frame.vertex 1).P *
        GeneralLinearGroup.map (e_ℓ.comp (ZHat.proj p_ℓ))
          (((EF_s s σ).frame.vertex 1).gal (γ_heis ^ m))).val uv.1 uv.2))
      ((EF_s s σ).YPoly a b) = _
    rw [(EF_s s σ).aeval_YPoly_gal hI_L ℓ (γ_heis ^ m) a b]
    have hpow := (EF_s s σ).GHom_heisenberg_pow hI_L ℓ Ψ_an (hΨ_hom_s s σ) hγ
      (fun n ↦ (hfix n).1) (fun n ↦ (hfix n).2) m
    change (EF_s s σ).GHom hI_L ℓ (γ_heis ^ m) =
      heisenberg4 0 0 (4 * (m : ℤ_[ℓ]) * Δ_heis s σ) at hpow
    rw [hpow, periodMatNF_mul_heisenberg4_center (D_s s σ) e_ℓ]
  have hY_ell_gal_23 : ∀ (m : ℕ) (s : Idx) (σ : L →+* ℂ),
      aeval (evalGal m) (Y_ell s σ 2 3) =
        (D_s s σ).periodMat 2 3 +
          (2 * Real.pi * I) * e_ℓ (4 * (m : ℤ_[ℓ]) * Δ_heis s σ) := by
    intro m s σ
    rw [hY_ell_gal m s σ 2 3, ite_eq_left ⟨rfl, rfl⟩]
  have hY_ell_gal_ne : ∀ (m : ℕ) (s : Idx) (σ : L →+* ℂ) (a b : Fin 4),
      ¬ (a = 2 ∧ b = 3) →
      aeval (evalGal m) (Y_ell s σ a b) = (D_s s σ).periodMat a b := by
    intro m s σ a b hnot
    rw [hY_ell_gal m s σ a b, ite_eq_right hnot, add_zero]
  have hL_log_P : ∀ s : Idx, aeval evalP (L_log s) = (Real.log (r_S_fn s : ℝ) : ℂ) := by
    intro s
    rw [haeval_lift_P (.inr (.inr s)) (X (GM.letter, GM.empty)), aeval_X]
    exact hV_gm_log s
  have hL_log_gal : ∀ (m : ℕ) (s : Idx),
      aeval (evalGal m) (L_log s) = (Real.log (r_S_fn s : ℝ) : ℂ) := by
    intro m s
    rw [haeval_lift_gal m (.inr (.inr s)) (X (GM.letter, GM.empty)), aeval_X]
    change ((V_gm s).P * GeneralLinearGroup.map φ_ℓ ((V_gm s).gal (γ_heis ^ m))).val
      GM.letter GM.empty = _
    rw [hV_gm_comm s hτ₁ hτ₀ hγ m, map_one, mul_one]
    exact hV_gm_log s
  -- Cleared height polynomials `HPolyNF s` and `(r × r)` determinant `M_poly.det`:
  let Ω_im_poly : MvPolynomial (ι_tot × ι_tot) L :=
    C (2 : L) * Y₀ 0 1 - C (b_τ : L) * Y₀ 0 0
  let Ω_NF_poly : MvPolynomial (ι_tot × ι_tot) L :=
    C (8 : L) * Ω_im_poly * Y₀ 0 0
  let Ω_im_val : ℂ := 2 * D₀.periodMat 0 1 - (b_τ : ℂ) * D₀.periodMat 0 0
  let Ω_NF : ℂ := 8 * Ω_im_val * D₀.periodMat 0 0
  have hΩ_NF_ne : Ω_NF ≠ 0 := by
    have h0 : Ω_im_val = 2 * I * (ω₁ : ℂ) * (τ.im : ℂ) := by
      dsimp [Ω_im_val]; rw [hD₀_01, hD₀_00]; exact two_mul_omega2_sub_eq_two_I_im hb_τ
    dsimp [Ω_NF]; rw [h0, hD₀_00]
    exact mul_ne_zero
      (mul_ne_zero (by norm_num)
        (mul_ne_zero
          (mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero)
            (Complex.ofReal_ne_zero.mpr hω₁.ne'))
          (Complex.ofReal_ne_zero.mpr τ.im_pos.ne')))
      (Complex.ofReal_ne_zero.mpr hω₁.ne')
  have hΩ_im_P : aeval evalP Ω_im_poly = Ω_im_val := by
    dsimp only [Ω_im_poly, Ω_im_val]
    rw [map_sub, map_mul, map_mul, aeval_C, aeval_C, map_ofNat, map_intCast, hY₀_P 0 1, hY₀_P 0 0]
  have hΩ_im_gal : ∀ m : ℕ, aeval (evalGal m) Ω_im_poly = Ω_im_val := by
    intro m
    dsimp only [Ω_im_poly, Ω_im_val]
    rw [map_sub, map_mul, map_mul, aeval_C, aeval_C, map_ofNat, map_intCast,
      hY₀_gal m 0 1 (by decide), hY₀_gal m 0 0 (by decide)]
  have hΩ_NF_P : aeval evalP Ω_NF_poly = Ω_NF := by
    dsimp only [Ω_NF_poly, Ω_NF]
    rw [map_mul, map_mul, aeval_C, map_ofNat, hΩ_im_P, hY₀_P 0 0]
  have hΩ_NF_gal : ∀ m : ℕ, aeval (evalGal m) Ω_NF_poly = Ω_NF := by
    intro m
    dsimp only [Ω_NF_poly, Ω_NF]
    rw [map_mul, map_mul, aeval_C, map_ofNat, hΩ_im_gal m, hY₀_gal m 0 0 (by decide)]
  obtain ⟨HPolyNF, hHPolyNF_def⟩ :
      ∃ H : Idx → MvPolynomial (ι_tot × ι_tot) L,
        ∀ s : Idx, H s =
          Ω_im_poly *
            ((∑ σ : L →+* ℂ,
                (C (2 : L) * Y_ell s σ 0 0 * Y_ell s σ 2 3 +
                  C (4 : L) * Y_ell s σ 0 0 * Y_ell s σ 1 3 * Y_ell s σ 0 3 -
                  C (4 : L) * Y_ell s σ 1 0 * (Y_ell s σ 0 3) ^ 2 +
                  C (4 * (D_s s σ).lam_S : L) * Y_ell s σ 0 0 * Y_ell s σ 0 3)) -
              C (k_S_fn s : L) * Y₀ 0 0 * Y₀ 2 2 +
              C (2 : L) * Y₀ 0 0 * L_log s) +
          ∑ σ : L →+* ℂ,
            C (-2 : L) * Y₀ 2 2 * (Y_ell s σ 0 3 - Y_ell s (conjEmb σ) 0 3) ^ 2 :=
    ⟨_, fun _ ↦ rfl⟩
  have hH_P : ∀ s : Idx,
      aeval evalP (HPolyNF s) = Ω_NF * (numberFieldNeronTateHeight E_L (ptOf s) : ℂ) := by
    intro s
    have hDs_00 : (D_s s σ₀_emb).periodMat 0 0 = D₀.periodMat 0 0 :=
      (D_s s σ₀_emb).hγ₁_inv.trans hD₀_00.symm
    have hDs_01 : (D_s s σ₀_emb).periodMat 0 1 = D₀.periodMat 0 1 :=
      (D_s s σ₀_emb).hγ₂_inv.trans hD₀_01.symm
    have hDs_22 : (D_s s σ₀_emb).periodMat 2 2 = D₀.periodMat 2 2 :=
      (periodMatNF_col_two (D_s s σ₀_emb) 2).trans (periodMatNF_col_two D₀ 2).symm
    have hid := hheight_s_eq s
    rw [hDs_00, hDs_01, hDs_22] at hid
    rw [hHPolyNF_def s]
    simp only [map_add, map_sub, map_mul, map_pow, map_sum, aeval_C, map_neg, map_ofNat,
      map_intCast, hΩ_im_P, hY_ell_P, hY₀_P, hL_log_P]
    exact hid.symm
  have hH_gal : ∀ (m : ℕ) (s : Idx),
      aeval (evalGal m) (HPolyNF s) =
        aeval evalP (HPolyNF s) +
          Ω_NF * ((m : ℂ) * ((2 * Real.pi * I) * e_ℓ Δ_base) *
            ∑ σ : L →+* ℂ, ((c_s s σ a₀ : ℤ) : ℂ) ^ 2) := by
    intro m s
    have hdiff : aeval (evalGal m) (HPolyNF s) - aeval evalP (HPolyNF s) =
        Ω_im_val * ∑ σ : L →+* ℂ,
          (2 * (D_s s σ).periodMat 0 0 *
            ((2 * Real.pi * I) * e_ℓ (4 * (m : ℤ_[ℓ]) * Δ_heis s σ))) := by
      have h00 : ¬ ((0 : Fin 4) = 2 ∧ (0 : Fin 4) = 3) := by decide
      have h13 : ¬ ((1 : Fin 4) = 2 ∧ (3 : Fin 4) = 3) := by decide
      have h03 : ¬ ((0 : Fin 4) = 2 ∧ (3 : Fin 4) = 3) := by decide
      have h10 : ¬ ((1 : Fin 4) = 2 ∧ (0 : Fin 4) = 3) := by decide
      have hg00 : ∀ σ, aeval (evalGal m) (Y_ell s σ 0 0) = (D_s s σ).periodMat 0 0 :=
        fun σ ↦ hY_ell_gal_ne m s σ 0 0 h00
      have hg13 : ∀ σ, aeval (evalGal m) (Y_ell s σ 1 3) = (D_s s σ).periodMat 1 3 :=
        fun σ ↦ hY_ell_gal_ne m s σ 1 3 h13
      have hg03 : ∀ σ, aeval (evalGal m) (Y_ell s σ 0 3) = (D_s s σ).periodMat 0 3 :=
        fun σ ↦ hY_ell_gal_ne m s σ 0 3 h03
      have hg10 : ∀ σ, aeval (evalGal m) (Y_ell s σ 1 0) = (D_s s σ).periodMat 1 0 :=
        fun σ ↦ hY_ell_gal_ne m s σ 1 0 h10
      have hsub_outer : ∀ (a₁ a₀_sum c_k c_l r_riem : ℂ),
          (Ω_im_val * (a₁ - c_k + c_l) + r_riem) -
            (Ω_im_val * (a₀_sum - c_k + c_l) + r_riem) =
          Ω_im_val * (a₁ - a₀_sum) := fun _ _ _ _ _ ↦ by ring
      rw [hHPolyNF_def s]
      simp only [map_add, map_sub, map_mul, map_pow, map_sum, aeval_C, map_neg, map_ofNat,
        map_intCast, hΩ_im_gal m, hΩ_im_P, hY_ell_gal_23 m, hg00, hg13, hg03, hg10, hY_ell_P,
        hY₀_gal m 0 0 h00, hY₀_gal m 2 2 (by decide), hY₀_P, hL_log_gal m, hL_log_P]
      rw [hsub_outer, ← Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      ring
    have hrhs :
        Ω_im_val * ∑ σ : L →+* ℂ,
          (2 * (D_s s σ).periodMat 0 0 *
            ((2 * Real.pi * I) * e_ℓ (4 * (m : ℤ_[ℓ]) * Δ_heis s σ))) =
        Ω_NF * ((m : ℂ) * ((2 * Real.pi * I) * e_ℓ Δ_base) *
          ∑ σ : L →+* ℂ, ((c_s s σ a₀ : ℤ) : ℂ) ^ 2) := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      have h00_σ : (D_s s σ).periodMat 0 0 = D₀.periodMat 0 0 :=
        (D_s s σ).hγ₁_inv.trans hD₀_00.symm
      rw [h00_σ, hΔ_heis_eq s σ]
      have he_map : e_ℓ (4 * (m : ℤ_[ℓ]) * ((c_s s σ a₀ : ℤ_[ℓ]) ^ 2 * Δ_base)) =
          4 * (m : ℂ) * (((c_s s σ a₀ : ℤ) : ℂ) ^ 2 * e_ℓ Δ_base) := by
        simp only [map_mul, map_pow, map_ofNat, map_natCast, map_intCast]
      rw [he_map]
      dsimp [Ω_NF]; ring
    rw [hrhs] at hdiff
    exact eq_add_of_sub_eq' hdiff
  obtain ⟨M_poly, hM_poly_def⟩ :
      ∃ M : Matrix (Fin r) (Fin r) (MvPolynomial (ι_tot × ι_tot) L),
        ∀ i j : Fin r, M i j =
          if hlt : i < j then
            HPolyNF (.inr ⟨(i, j), hlt⟩) - HPolyNF (.inl i) - HPolyNF (.inl j)
          else if hgt : j < i then
            HPolyNF (.inr ⟨(j, i), hgt⟩) - HPolyNF (.inl j) - HPolyNF (.inl i)
          else
            C (2 : L) * HPolyNF (.inl i) :=
    ⟨Matrix.of fun i j ↦
      if hlt : i < j then
        HPolyNF (.inr ⟨(i, j), hlt⟩) - HPolyNF (.inl i) - HPolyNF (.inl j)
      else if hgt : j < i then
        HPolyNF (.inr ⟨(j, i), hgt⟩) - HPolyNF (.inl j) - HPolyNF (.inl i)
      else
        C (2 : L) * HPolyNF (.inl i),
      fun _ _ ↦ rfl⟩
  let B_outer : Matrix (Fin r) (Fin r) ℝ :=
    Matrix.of fun i j ↦ ∑ σ ∈ (Finset.univ : Finset (L →+* ℂ)),
      (nCoeff σ i a₀ : ℝ) * (nCoeff σ j a₀ : ℝ)
  let κ_slope : ℂ := 2 * (2 * Real.pi * I) * e_ℓ Δ_base
  have hκ_slope_ne : κ_slope ≠ 0 := by
    have h2pi_ne : (2 * Real.pi * I : ℂ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
        Complex.I_ne_zero
    have heΔ_ne : e_ℓ Δ_base ≠ 0 := by
      intro h0
      apply hΔ_base_ne0
      apply TruthMines.Core.NumberTheory.Arith.Local.stdEmbInt_injective ℓ
      rw [h0, map_zero]
    exact mul_ne_zero (mul_ne_zero two_ne_zero h2pi_ne) heΔ_ne
  have hM_P_entry : ∀ i j : Fin r,
      aeval evalP (M_poly i j) = Ω_NF * (numberFieldBsdHeightMatrix E_L Q i j : ℂ) := by
    intro i j
    rw [hM_poly_def i j]
    change aeval evalP _ = Ω_NF * (numberFieldNeronTatePairing E_L (Q i) (Q j) : ℂ)
    split_ifs with hlt hgt
    · rw [map_sub, map_sub, hH_P (.inr ⟨(i, j), hlt⟩), hH_P (.inl i), hH_P (.inl j)]
      dsimp [ptOf]; unfold numberFieldNeronTatePairing; push_cast; ring
    · rw [map_sub, map_sub, hH_P (.inr ⟨(j, i), hgt⟩), hH_P (.inl j), hH_P (.inl i),
        numberFieldNeronTatePairing_comm E_L (Q i) (Q j)]
      dsimp [ptOf]; unfold numberFieldNeronTatePairing; push_cast; ring
    · have hij : i = j := le_antisymm (not_lt.mp hgt) (not_lt.mp hlt)
      subst hij
      rw [map_mul, aeval_C, map_ofNat, hH_P (.inl i), numberFieldNeronTatePairing_self]
      push_cast; ring
  have hM_gal_entry : ∀ (m : ℕ) (i j : Fin r),
      aeval (evalGal m) (M_poly i j) =
        Ω_NF * ((numberFieldBsdHeightMatrix E_L Q i j : ℂ) +
          ((m : ℂ) * κ_slope) * (B_outer i j : ℂ)) := by
    intro m i j
    have hP_ij := hM_P_entry i j
    rw [hM_poly_def i j] at hP_ij ⊢
    split_ifs with hlt hgt
    · rw [dite_eq_left hlt] at hP_ij
      rw [map_sub, map_sub,
        hH_gal m (.inr ⟨(i, j), hlt⟩), hH_gal m (.inl i), hH_gal m (.inl j)]
      rw [map_sub, map_sub] at hP_ij
      have hsq_diff :
          (∑ σ : L →+* ℂ, ((c_s (.inr ⟨(i, j), hlt⟩) σ a₀ : ℤ) : ℂ) ^ 2) -
            (∑ σ : L →+* ℂ, ((c_s (.inl i) σ a₀ : ℤ) : ℂ) ^ 2) -
            (∑ σ : L →+* ℂ, ((c_s (.inl j) σ a₀ : ℤ) : ℂ) ^ 2) =
          2 * (B_outer i j : ℂ) := by
        dsimp only [B_outer, Matrix.of_apply, c_s]
        push_cast
        rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun σ _ ↦ ?_
        ring
      dsimp only [κ_slope]
      linear_combination hP_ij + Ω_NF * ((m : ℂ) * ((2 * Real.pi * I) * e_ℓ Δ_base)) * hsq_diff
    · rw [dite_eq_right hlt, dite_eq_left hgt] at hP_ij
      rw [map_sub, map_sub,
        hH_gal m (.inr ⟨(j, i), hgt⟩), hH_gal m (.inl j), hH_gal m (.inl i)]
      rw [map_sub, map_sub] at hP_ij
      have hsq_diff :
          (∑ σ : L →+* ℂ, ((c_s (.inr ⟨(j, i), hgt⟩) σ a₀ : ℤ) : ℂ) ^ 2) -
            (∑ σ : L →+* ℂ, ((c_s (.inl j) σ a₀ : ℤ) : ℂ) ^ 2) -
            (∑ σ : L →+* ℂ, ((c_s (.inl i) σ a₀ : ℤ) : ℂ) ^ 2) =
          2 * (B_outer i j : ℂ) := by
        dsimp only [B_outer, Matrix.of_apply, c_s]
        push_cast
        rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun σ _ ↦ ?_
        ring
      dsimp only [κ_slope]
      linear_combination hP_ij + Ω_NF * ((m : ℂ) * ((2 * Real.pi * I) * e_ℓ Δ_base)) * hsq_diff
    · rw [dite_eq_right hlt, dite_eq_right hgt] at hP_ij
      have hij : i = j := le_antisymm (not_lt.mp hgt) (not_lt.mp hlt)
      subst hij
      rw [map_mul, aeval_C, map_ofNat, hH_gal m (.inl i)]
      rw [map_mul, aeval_C, map_ofNat] at hP_ij
      have hsq_self :
          (∑ σ : L →+* ℂ, ((c_s (.inl i) σ a₀ : ℤ) : ℂ) ^ 2) = (B_outer i i : ℂ) := by
        dsimp only [B_outer, Matrix.of_apply, c_s]; push_cast
        exact Finset.sum_congr rfl fun σ _ ↦ sq _
      dsimp only [κ_slope]
      linear_combination hP_ij +
        2 * Ω_NF * ((m : ℂ) * ((2 * Real.pi * I) * e_ℓ Δ_base)) * hsq_self
  -- Trace-positivity determinant polynomial `P_det ∈ ℝ[X]` & `P_det_C ∈ ℂ[X]`:
  have hex_σ_ne : ∃ σ ∈ (Finset.univ : Finset (L →+* ℂ)),
      (fun i : Fin r ↦ (nCoeff σ i a₀ : ℝ)) ≠ 0 := by
    refine ⟨σ₀_emb, Finset.mem_univ _, fun h0 ↦ hnCoeff00_ne0 ?_⟩
    have h1 : (nCoeff σ₀_emb ⟨0, hr⟩ a₀ : ℝ) = 0 := congrFun h0 ⟨0, hr⟩
    exact Int.cast_eq_zero.mp h1
  have hP_det_pos :=
    coeff_one_ne_zero_and_pos_natDegree_det_add_outerSum
      (numberFieldBsdHeightMatrix E_L Q)
      (numberFieldBsdHeightMatrix_posDef E_L hQ_indep)
      one_ne_zero (Finset.univ : Finset (L →+* ℂ))
      (fun σ i ↦ (nCoeff σ i a₀ : ℝ)) hex_σ_ne
  let P_mat : Matrix (Fin r) (Fin r) (Polynomial ℝ) :=
    (numberFieldBsdHeightMatrix E_L Q).map Polynomial.C +
      Matrix.of (fun i j ↦ Polynomial.C ((1 : ℝ) * B_outer i j) * Polynomial.X)
  let P_det : Polynomial ℝ := P_mat.det
  let P_det_C : Polynomial ℂ := P_det.map Complex.ofRealHom
  have hP_det_C_deg : 1 ≤ P_det_C.natDegree := by
    refine Polynomial.le_natDegree_of_ne_zero ?_
    rw [Polynomial.coeff_map]
    exact Complex.ofReal_ne_zero.mpr hP_det_pos.1
  have hdet_P : aeval evalP M_poly.det =
      (Ω_NF ^ r) * (numberFieldBsdRegulator E_L Q : ℂ) := by
    rw [AlgHom.map_det]
    have hmat : (aeval evalP).mapMatrix M_poly =
        Ω_NF • ((numberFieldBsdHeightMatrix E_L Q).map Complex.ofRealHom) := by
      ext i j; exact hM_P_entry i j
    rw [hmat, Matrix.det_smul, Fintype.card_fin]
    congr 1
    exact (RingHom.map_det Complex.ofRealHom (numberFieldBsdHeightMatrix E_L Q)).symm
  have hdet_gal : ∀ m : ℕ,
      aeval (evalGal m) M_poly.det =
        (Ω_NF ^ r) * P_det_C.eval ((m : ℂ) * κ_slope) := by
    intro m
    rw [AlgHom.map_det]
    let evZ : Polynomial ℝ →+* ℂ :=
      (Polynomial.evalRingHom ((m : ℂ) * κ_slope)).comp
        (Polynomial.mapRingHom Complex.ofRealHom)
    have hmat : (aeval (evalGal m)).mapMatrix M_poly = Ω_NF • (P_mat.map evZ) := by
      ext i j
      rw [AlgHom.mapMatrix_apply, Matrix.map_apply, hM_gal_entry m i j,
        Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
      congr 1
      dsimp [P_mat, evZ]
      simp [one_mul, mul_comm ((m : ℂ) * κ_slope)]
    rw [hmat, Matrix.det_smul, Fintype.card_fin]
    congr 1
    exact (RingHom.map_det evZ P_mat).symm
  -- Period polynomials on `V_tot` via `Y₀` (without `vecCons` WHNF over `MvPolynomial`):
  let P_comp_tot : MvPolynomial (ι_tot × ι_tot) L :=
    C (-(⟨I, hI_L⟩ : L)) *
      (C (2 : L) * Y₀ 0 1 - C (b_τ : L) * Y₀ 0 0) * Y₀ 0 0
  let P_real_tot : MvPolynomial (ι_tot × ι_tot) L :=
    C (c_real : L) * Y₀ 0 0
  let P_pi_tot : MvPolynomial (ι_tot × ι_tot) L :=
    C (-(2⁻¹ : L) * ⟨I, hI_L⟩) * Y₀ 2 2
  obtain ⟨S_tot, hS_tot_0, hS_tot_1, hS_tot_2⟩ :
      ∃ S : Fin 3 → MvPolynomial (ι_tot × ι_tot) L,
        S 0 = P_comp_tot ∧ S 1 = P_real_tot ∧ S 2 = P_pi_tot :=
    ⟨fun j ↦ if j = 0 then P_comp_tot else if j = 1 then P_real_tot else P_pi_tot,
      rfl, rfl, rfl⟩
  have heval_comp : ∀ ev : ι_tot × ι_tot → ℂ,
      aeval ev (Y₀ 0 1) = D₀.periodMat 0 1 →
      aeval ev (Y₀ 0 0) = D₀.periodMat 0 0 →
      aeval ev P_comp_tot = (complexPeriod E : ℂ) := by
    intro ev h01 h00
    dsimp only [P_comp_tot]
    rw [map_mul, map_mul, map_sub, map_mul, map_mul, aeval_C, aeval_C, aeval_C,
      h01, h00, hD₀_01, hD₀_00]
    change (-I) * (2 * ((ω₁ : ℂ) * (τ : ℂ)) - (b_τ : ℂ) * (ω₁ : ℂ)) * (ω₁ : ℂ) = _
    rw [two_mul_omega2_sub_eq_two_I_im hb_τ, hcomp_per]
    calc (-I) * (2 * I * (ω₁ : ℂ) * (τ.im : ℂ)) * (ω₁ : ℂ)
        = -(I * I) * (2 * (ω₁ : ℂ) ^ 2 * (τ.im : ℂ)) := by ring
      _ = ((2 * ω₁ ^ 2 * τ.im : ℝ) : ℂ) := by rw [hIsq]; push_cast; ring
  have heval_real : ∀ ev : ι_tot × ι_tot → ℂ,
      aeval ev (Y₀ 0 0) = D₀.periodMat 0 0 →
      aeval ev P_real_tot = (realPeriod E : ℂ) := by
    intro ev h00
    dsimp only [P_real_tot]
    rw [map_mul, aeval_C, h00, hD₀_00, hreal_per_c]
    push_cast; simp
  have heval_pi : ∀ ev : ι_tot × ι_tot → ℂ,
      aeval ev (Y₀ 2 2) = D₀.periodMat 2 2 →
      aeval ev P_pi_tot = (Real.pi : ℂ) := by
    intro ev h22
    dsimp only [P_pi_tot]
    rw [map_mul, aeval_C, h22, hD₀_22]
    change (-(2⁻¹ : ℂ) * I) * (2 * (Real.pi : ℂ) * I) = (Real.pi : ℂ)
    calc (-(2⁻¹ : ℂ) * I) * (2 * (Real.pi : ℂ) * I)
        = -(I * I) * (Real.pi : ℂ) * ((2⁻¹ : ℂ) * 2) := by ring
      _ = (Real.pi : ℂ) := by rw [hIsq]; norm_num
  have hS_tot_P : ∀ j : Fin 3,
      aeval evalP (S_tot j) = (![complexPeriod E, realPeriod E, Real.pi] j : ℂ) := by
    rintro ⟨_ | _ | _ | k, hk⟩
    · have hj : (⟨0, hk⟩ : Fin 3) = 0 := rfl
      rw [hj, hS_tot_0]; exact heval_comp evalP (hY₀_P 0 1) (hY₀_P 0 0)
    · have hj : (⟨1, hk⟩ : Fin 3) = 1 := rfl
      rw [hj, hS_tot_1]; exact heval_real evalP (hY₀_P 0 0)
    · have hj : (⟨2, hk⟩ : Fin 3) = 2 := rfl
      rw [hj, hS_tot_2]; exact heval_pi evalP (hY₀_P 2 2)
    · omega
  have hS_tot_gal : ∀ (m : ℕ) (j : Fin 3),
      aeval (evalGal m) (S_tot j) = (![complexPeriod E, realPeriod E, Real.pi] j : ℂ) := by
    rintro m ⟨_ | _ | _ | k, hk⟩
    · have hj : (⟨0, hk⟩ : Fin 3) = 0 := rfl
      rw [hj, hS_tot_0]
      exact heval_comp (evalGal m) (hY₀_gal m 0 1 (by decide)) (hY₀_gal m 0 0 (by decide))
    · have hj : (⟨1, hk⟩ : Fin 3) = 1 := rfl
      rw [hj, hS_tot_1]; exact heval_real (evalGal m) (hY₀_gal m 0 0 (by decide))
    · have hj : (⟨2, hk⟩ : Fin 3) = 2 := rfl
      rw [hj, hS_tot_2]; exact heval_pi (evalGal m) (hY₀_gal m 2 2 (by decide))
    · omega
  have hAI_4 : AlgebraicIndependent ℚ
      ![numberFieldBsdRegulator E_L Q, complexPeriod E, realPeriod E, Real.pi] := by
    have hcons := algebraicIndependent_cons_of_motivic_orbit
      V_tot hV_tot_ready hV_tot_cont hAI_3 (numberFieldBsdRegulator E_L Q)
      S_tot (Ω_NF_poly ^ r) M_poly.det (Ω_NF ^ r) (pow_ne_zero r hΩ_NF_ne)
      p_ℓ (fun m ↦ γ_heis ^ m)
      (fun m ↦ P_det_C.eval ((m : ℂ) * κ_slope))
      (infinite_range_poly_eval_nat_mul hP_det_C_deg hκ_slope_ne)
      hS_tot_P hS_tot_gal
      (by rw [map_pow, hΩ_NF_P])
      (fun m ↦ by rw [map_pow, hΩ_NF_gal m])
      hdet_P hdet_gal
    have heq :
        (Fin.cons (numberFieldBsdRegulator E_L Q)
          ![complexPeriod E, realPeriod E, Real.pi] : Fin 4 → ℝ) =
        ![numberFieldBsdRegulator E_L Q, complexPeriod E, realPeriod E, Real.pi] := by
      ext i; fin_cases i <;> rfl
    rwa [heq] at hcons
  -- Step 5: Permute `(0, 1, 2, 3) ↦ (2, 1, 3, 0)` and rescale `Q = M_clear • P₀` back to `P₀`:
  let e_perm : Fin 4 ≃ Fin 4 :=
    { toFun := ![2, 1, 3, 0]
      invFun := ![3, 1, 0, 2]
      left_inv := fun i ↦ by fin_cases i <;> rfl
      right_inv := fun i ↦ by fin_cases i <;> rfl }
  have hAI_perm : AlgebraicIndependent ℚ
      ![realPeriod E, complexPeriod E, Real.pi, numberFieldBsdRegulator E_L Q] := by
    have hcomp := (algebraicIndependent_equiv e_perm).mpr hAI_4
    have heq : (![numberFieldBsdRegulator E_L Q, complexPeriod E, realPeriod E, Real.pi] ∘ e_perm) =
        ![realPeriod E, complexPeriod E, Real.pi, numberFieldBsdRegulator E_L Q] := by
      ext i; fin_cases i <;> rfl
    rwa [heq] at hcomp
  have hreg_Q_scale :
      numberFieldBsdRegulator E_L Q =
        ((M_clear : ℝ) ^ (2 * r)) * numberFieldBsdRegulator E_L P₀ := by
    have hmat_Q : numberFieldBsdHeightMatrix E_L Q =
        ((M_clear : ℝ) ^ 2) • numberFieldBsdHeightMatrix E_L P₀ := by
      ext i j
      dsimp [numberFieldBsdHeightMatrix, Q]
      rw [numberFieldNeronTatePairing_nsmul_left,
        numberFieldNeronTatePairing_comm E_L (P₀ i),
        numberFieldNeronTatePairing_nsmul_left,
        numberFieldNeronTatePairing_comm E_L (P₀ j)]
      ring
    dsimp [numberFieldBsdRegulator]
    rw [hmat_Q, Matrix.det_smul, Fintype.card_fin, ← pow_mul]
  let q_inv : ℚ := (((M_clear ^ (2 * r) : ℕ) : ℚ))⁻¹
  have hq_inv_ne : q_inv ≠ 0 :=
    inv_ne_zero (Nat.cast_ne_zero.mpr (pow_ne_zero (2 * r) (by omega)))
  let c_vec : Fin 4 → ℚ := ![1, 1, 1, q_inv]
  have hc_vec_ne : ∀ i : Fin 4, c_vec i ≠ 0 := by
    intro i; fin_cases i <;> simp [c_vec, hq_inv_ne]
  have hscaled := algebraicIndependent_scale_rat hAI_perm c_vec hc_vec_ne
  have htarget_eq :
      (fun i : Fin 4 ↦ (c_vec i : ℝ) *
        ![realPeriod E, complexPeriod E, Real.pi, numberFieldBsdRegulator E_L Q] i) =
      ![realPeriod E, complexPeriod E, Real.pi, numberFieldBsdRegulator E_L P₀] := by
    ext i
    fin_cases i
    · simp [c_vec]
    · simp [c_vec]
    · simp [c_vec]
    · dsimp [c_vec, q_inv]
      rw [hreg_Q_scale]
      have hM_ne : ((M_clear : ℝ) ^ (2 * r)) ≠ 0 :=
        pow_ne_zero (2 * r) (Nat.cast_ne_zero.mpr (by omega))
      push_cast
      rw [← mul_assoc, inv_mul_cancel₀ hM_ne, one_mul]
  rwa [htarget_eq] at hscaled

end FourTuplePeriodRegulatorIndependenceShort

end TruthMines.Results.NumberFieldBsdRegulatorAndPeriods

end
