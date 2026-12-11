import Mathlib.Data.Fintype.Perm
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.Subgroup.Center
import TruthMines.ErhCmTwoScaleAndNonCmBarriers.TwoScaleRampAndSqrtOptimization

/-!
# Non-CM Central-Conjugation Dichotomy, `S₃` CM-Hecke Factorization vs `A₅`-Compositum Brauer Triviality, and Bargmann–Fock Stirling Deficits

Establishes a concrete virtual-character Brauer obstruction motivated by §§12 and 15 (Question 9) of
Rubinstein et al.'s detective analysis (`forty-one-statements-detective.pdf` §12 p. 16 & §15 Q9)
concerning `ExtendedRiemannHypothesis.lean` (Statement 1 of Alpöge's 41 files). While §15, Q9 asks
more broadly whether the announced proof passes through CM fields, the `A₅` results below rule out a
specific virtual-character identity from `1`-dimensional characters on CM/totally-real intermediate
subgroups of compatible compositums with nontrivial complex conjugation, leaving other uses of CM
fields open:

1. **Central-Conjugation Criterion and Compositum Inheritance
   (`isUniformComplexConjugation_iff_mem_center`, `center_surjective_hom_inheritance`,
   `cmOrTotallyRealSubgroup_normalized`)**:
   Uniform embedding-independent complex conjugation (`∀ g, g * c₀ * g⁻¹ = c₀`) holds iff
   `c₀ ∈ Subgroup.center G` and passes to every Galois subextension of any CM/totally-real
   compositum; an intermediate field `L^H` carries an intrinsic CM/totally-real involution agreeing
   with complex conjugation at all embeddings iff `∀ g : G, c₀⁻¹ * g * c₀ * g⁻¹ ∈ H`.
2. **Sharpening Detective Note §12's `S₃` Benchmark (`ℚ(∛2, e^(2πi/3))`)
   (`s3_partner_collision_and_cm_hecke_factorization`)**:
   In `G = Equiv.Perm (Fin 3)` with `c₀ = swap 1 2`, every involution is non-central (`Z(S₃) = ⊥`)
   and no Frobenius conjugacy class acts as complex conjugation across all embeddings simultaneously;
   **nevertheless**, because `[c₀⁻¹, S₃]` generates the abelian subgroup `A₃`, `A₃` is a genuine CM
   subgroup (`L^A₃ = ℚ(√(-3))`) whose cubic Hecke character `ω₃` induces the exact Dedekind quotient
   character `Ind_{⟨c₀⟩}^{S₃}(1) - 1` of `ζ_{ℚ(∛2)}(s) / ζ(s)`. Thus non-centrality of `c₀` alone
   does **not** yet obstruct Brauer/Hecke reduction to CM fields.
3. **Compatible `A₅`-Compositum CM/Totally-Real Virtual Brauer Character Obstruction
   (`a5_compositum_cm_brauer_triviality_barrier`,
   `a5_compositum_virtual_brauer_obstruction`)**:
   Identifies `[N_{c₀}, N_{c₀}] ≠ 1` as the obstruction to this virtual-character decomposition and
   proves unconditionally that for **every** non-identity involution `cL ∈ A₅`, **every** auxiliary
   group `Γ` with central conjugation `cK ∈ Subgroup.center Γ`, and **every** compositum subgroup
   `G̃ ≤ A₅ × Γ` projecting surjectively onto `A₅` and containing the compatible lift
   `ctilde = (cL, cK) ∈ G̃` (modeling `L · K` with compatible complex conjugation for an icosahedral
   extension `L/ℚ` with nontrivial complex conjugation `cL` and any auxiliary CM/cyclotomic/totally-real
   extension `K/ℚ`), `G̃` contains `A₅ × {1}`, every CM/totally-real intermediate subgroup `H̃ ≤ G̃`
   (with respect to `ctilde`) contains `A₅ × {1}`, every `1`-dimensional character `ψ : H̃ →* A`
   vanishes on `A₅ × {1}`, and **every** virtual Brauer `ℤ`-linear combination of characters induced
   from such `1`-dimensional characters is identically constant on `A₅ × {1}`—ruling out this
   virtual-character identity for `ζ_L(s) / ζ(s)` (`59` at `1` vs `-1` at `s₅`) and for the
   degree-`5` icosahedral quotient `ζ_{L^{A₄}}(s) / ζ(s)` (`4` at `1` vs `-1` at `s₅`), while
   leaving other uses of CM fields open.
4. **Centralizer-Size Bargmann–Fock Stirling Deficit Barrier
   (`bargmann_fock_centralizer_stirling_deficit`)**:
   Proves `|Conj(c)| * |C_G(c)| = |G|` for every finite group `G`, showing that the doubled
   Bargmann–Fock conjugation-class density `2 |Conj(c)| / |G| = 2 / |C_G(c)|` cancels the leading
   `a log a` Stirling rate `1` iff `|C_G(c)| = 2` (holding in `C₂` and `S₃`), and suffers a strict
   deficit `1 - 2 |Conj(c)| / |G| ≥ 1 / 2` whenever `|C_G(c)| ≥ 4` (specifically `1 / 2` for every
   involution in `A₅`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.ErhCmTwoScaleAndNonCmBarriers

private lemma ite_true_eq {α : Type*} {P : Prop} [Decidable P] (h : P) (a b : α) :
    (if P then a else b) = a := by
  split_ifs; rfl

private lemma ite_false_eq {α : Type*} {P : Prop} [Decidable P] (h : ¬ P) (a b : α) :
    (if P then a else b) = b := by
  split_ifs; rfl

private lemma dite_true_eq {α : Type*} {P : Prop} [Decidable P] (h : P)
    (a : P → α) (b : ¬ P → α) :
    (if hp : P then a hp else b hp) = a h := by
  split_ifs; rfl

private lemma dite_false_eq {α : Type*} {P : Prop} [Decidable P] (h : ¬ P)
    (a : P → α) (b : ¬ P → α) :
    (if hp : P then a hp else b hp) = b h := by
  split_ifs; rfl

/-! ## Galois characterization of uniform complex conjugation and CM/totally-real subextensions -/

/-- Uniform complex conjugation across all complex embeddings `g ∈ G`: every conjugate `g c₀ g⁻¹`
equals `c₀`. -/
def IsUniformComplexConjugation {G : Type*} [Group G] (c₀ : G) : Prop :=
  ∀ g : G, g * c₀ * g⁻¹ = c₀

/-- Galois criterion for an intermediate field `L^H` (`H ≤ G`) to be totally real or CM relative to
base complex conjugation `c₀ ∈ G`: all conjugation commutators `c₀⁻¹ g c₀ g⁻¹` lie in `H`. -/
def IsCmOrTotallyRealSubgroup {G : Type*} [Group G] (c₀ : G) (H : Subgroup G) : Prop :=
  ∀ g : G, c₀⁻¹ * g * c₀ * g⁻¹ ∈ H

theorem isUniformComplexConjugation_iff_mem_center {G : Type*} [Group G] (c₀ : G) :
    IsUniformComplexConjugation c₀ ↔ c₀ ∈ Subgroup.center G := by
  rw [Subgroup.mem_center_iff]
  unfold IsUniformComplexConjugation
  refine ⟨fun h g => ?_, fun h g => ?_⟩
  · exact mul_inv_eq_iff_eq_mul.mp (h g)
  · exact mul_inv_eq_iff_eq_mul.mpr (h g)

/-- Every Galois subextension (quotient `G →* Q` surjective) of a Galois extension with central
complex conjugation (such as any compositum of totally real and CM Galois extensions) inherits
central complex conjugation. -/
theorem center_surjective_hom_inheritance {G Q : Type*} [Group G] [Group Q] {φ : G →* Q}
    (hsurj : Function.Surjective φ) {c₀ : G} (hc : c₀ ∈ Subgroup.center G) :
    φ c₀ ∈ Subgroup.center Q := by
  rw [Subgroup.mem_center_iff] at hc ⊢
  intro y
  obtain ⟨g, rfl⟩ := hsurj y
  rw [← map_mul, ← map_mul, hc g]

/-- When `c₀` is an involution (`c₀ * c₀ = 1`), any `H` satisfying `IsCmOrTotallyRealSubgroup c₀ H`
is normalized by `c₀` (`c₀ h c₀⁻¹ ∈ H`), so `c₀` descends to a well-defined intrinsic involution on
the fixed field `L^H`. -/
theorem cmOrTotallyRealSubgroup_normalized {G : Type*} [Group G] {c₀ : G} (hc₀ : c₀ * c₀ = 1)
    {H : Subgroup G} (hCM : IsCmOrTotallyRealSubgroup c₀ H) :
    ∀ h ∈ H, c₀ * h * c₀⁻¹ ∈ H := by
  have hinv : c₀⁻¹ = c₀ := inv_eq_of_mul_eq_one_right hc₀
  intro h hh
  have hcomm : c₀⁻¹ * h * c₀ * h⁻¹ ∈ H := hCM h
  have hmul : (c₀⁻¹ * h * c₀ * h⁻¹) * h ∈ H := H.mul_mem hcomm hh
  rw [mul_assoc, inv_mul_cancel, mul_one, hinv] at hmul
  rwa [hinv]

/-! ## Transversal-free Frobenius-induced characters -/

/-- Unnormalized Frobenius character sum `∑_{x ∈ G, x⁻¹ g x ∈ H} ψ(x⁻¹ g x)`. -/
noncomputable def frobeniusInducedSum {G : Type*} [Group G] [Fintype G]
    (H : Subgroup G) [DecidablePred (· ∈ H)] (ψ : H →* ℂˣ) (g : G) : ℂ :=
  ∑ x : G, if h : x⁻¹ * g * x ∈ H then (ψ ⟨x⁻¹ * g * x, h⟩ : ℂ) else 0

/-- Induced character `Ind_H^G(ψ)(g) = (1 / |H|) ∑_{x ∈ G, x⁻¹ g x ∈ H} ψ(x⁻¹ g x)`. -/
noncomputable def frobeniusInducedChar {G : Type*} [Group G] [Fintype G]
    (H : Subgroup G) [DecidablePred (· ∈ H)] (ψ : H →* ℂˣ) (g : G) : ℂ :=
  (1 / ((Finset.univ.filter (· ∈ H)).card : ℂ)) * frobeniusInducedSum H ψ g

/-! ## Detective Note §12 cubic benchmark `G = S₃`: partner collision vs CM-Hecke factorization -/

/-- `S₃ = Equiv.Perm (Fin 3)`, Galois group of `ℚ(∛2, e^(2πi/3)) / ℚ`. -/
abbrev S3Group : Type := Equiv.Perm (Fin 3)

/-- Base complex conjugation `c₀ = swap 1 2` on `ℚ(∛2, e^(2πi/3))` fixing `∛2`. -/
def cS3 : S3Group := Equiv.swap 1 2

/-- Even subgroup `A₃ ≤ S₃` (fixing the imaginary quadratic CM subfield `ℚ(e^(2πi/3)) = ℚ(√(-3))`). -/
def s3EvenSubgroup : Subgroup S3Group where
  carrier := {σ | Equiv.Perm.sign σ = 1}
  mul_mem' {a b} ha hb := by change Equiv.Perm.sign (a * b) = 1; rw [map_mul, ha, hb, mul_one]
  one_mem' := by change Equiv.Perm.sign 1 = 1; exact map_one _
  inv_mem' {a} ha := by change Equiv.Perm.sign a⁻¹ = 1; rw [map_inv, ha, inv_one]

instance instDecidableMemS3Even : DecidablePred (· ∈ s3EvenSubgroup) :=
  fun σ => inferInstanceAs (Decidable (Equiv.Perm.sign σ = 1))

/-- Stabilizer subgroup `{1, swap 1 2} ≤ S₃` fixing the non-Galois real cubic field `ℚ(∛2)`. -/
def s3FixZeroSubgroup : Subgroup S3Group where
  carrier := {σ | σ 0 = 0}
  mul_mem' {a b} ha hb := by change (a * b) 0 = 0; rw [Equiv.Perm.mul_apply, hb, ha]
  one_mem' := rfl
  inv_mem' {a} ha := by
    change (a⁻¹ : S3Group) 0 = 0
    calc (a⁻¹ : S3Group) 0
        = (a⁻¹ * a) 0 := by rw [Equiv.Perm.mul_apply, ha]
      _ = 0 := by rw [inv_mul_cancel]; rfl

instance instDecidableMemS3FixZero : DecidablePred (· ∈ s3FixZeroSubgroup) :=
  fun σ => inferInstanceAs (Decidable (σ 0 = 0))

/-- Primitive cube root of unity `ζ₃ = (-1 + i √3) / 2 ∈ ℂˣ`. -/
noncomputable def zeta3Unit : ℂˣ := by
  let z : ℂ := (-1 + Complex.I * (Real.sqrt 3 : ℂ)) / 2
  let w : ℂ := (-1 - Complex.I * (Real.sqrt 3 : ℂ)) / 2
  have hsq3 : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
    have hr : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    exact_mod_cast hr
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have hzw : z * w = 1 := by
    have hprod : z * w = (1 - Complex.I ^ 2 * ((Real.sqrt 3 : ℝ) : ℂ) ^ 2) / 4 := by
      dsimp [z, w]
      ring
    rw [hprod, hI2, hsq3]
    norm_num
  exact ⟨z, w, hzw, by rw [mul_comm]; exact hzw⟩

private lemma zeta3Unit_val_add_sq :
    (zeta3Unit : ℂ) + ((zeta3Unit ^ 2 : ℂˣ) : ℂ) = -1 := by
  have hsq3 : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
    have hr : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    exact_mod_cast hr
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  rw [Units.val_pow_eq_pow_val]
  change (-1 + Complex.I * ((Real.sqrt 3 : ℝ) : ℂ)) / 2 +
      ((-1 + Complex.I * ((Real.sqrt 3 : ℝ) : ℂ)) / 2) ^ 2 = -1
  have hsum :
      (-1 + Complex.I * ((Real.sqrt 3 : ℝ) : ℂ)) / 2 +
        ((-1 + Complex.I * ((Real.sqrt 3 : ℝ) : ℂ)) / 2) ^ 2 =
        (-1 + Complex.I ^ 2 * ((Real.sqrt 3 : ℝ) : ℂ) ^ 2) / 4 := by ring
  rw [hsum, hI2, hsq3]
  norm_num

private lemma zeta3Unit_cubed : zeta3Unit ^ 3 = 1 := by
  apply Units.ext
  rw [Units.val_pow_eq_pow_val, Units.val_one]
  have hsq3 : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
    have hr : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    exact_mod_cast hr
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  change ((-1 + Complex.I * ((Real.sqrt 3 : ℝ) : ℂ)) / 2) ^ 3 = 1
  have hcube :
      ((-1 + Complex.I * ((Real.sqrt 3 : ℝ) : ℂ)) / 2) ^ 3 =
        (-1 - 3 * (Complex.I ^ 2 * ((Real.sqrt 3 : ℝ) : ℂ) ^ 2) +
          (3 + Complex.I ^ 2 * ((Real.sqrt 3 : ℝ) : ℂ) ^ 2) *
            (Complex.I * ((Real.sqrt 3 : ℝ) : ℂ))) / 8 := by ring
  rw [hcube, hI2, hsq3]
  ring

private lemma zeta3Unit_pow_mod_three (n : ℕ) :
    zeta3Unit ^ n = zeta3Unit ^ (n % 3) := by
  conv_lhs => rw [← Nat.div_add_mod n 3]
  rw [pow_add, pow_mul, zeta3Unit_cubed, one_pow, one_mul]

private lemma s3Even_zero_add_mod :
    ∀ a b : S3Group, Equiv.Perm.sign a = 1 → Equiv.Perm.sign b = 1 →
      ((a * b) 0).val % 3 = ((a 0).val + (b 0).val) % 3 := by
  decide

/-- Nontrivial cubic character `ω₃ : A₃ →* ℂˣ` representing a CM Hecke character class of
`ℚ(e^(2πi/3))`. -/
noncomputable def s3CubicChar : s3EvenSubgroup →* ℂˣ where
  toFun σ := zeta3Unit ^ (σ.1 0).val
  map_one' := by simp
  map_mul' a b := by
    have hmod := s3Even_zero_add_mod a.1 b.1 a.2 b.2
    calc zeta3Unit ^ (((a * b).1 0).val)
        = zeta3Unit ^ ((((a.1 * b.1) 0).val) % 3) := zeta3Unit_pow_mod_three _
      _ = zeta3Unit ^ (((a.1 0).val + (b.1 0).val) % 3) := by rw [hmod]
      _ = zeta3Unit ^ ((a.1 0).val + (b.1 0).val) := (zeta3Unit_pow_mod_three _).symm
      _ = zeta3Unit ^ (a.1 0).val * zeta3Unit ^ (b.1 0).val := pow_add _ _ _

/-- **Sharpened `S₃` Dichotomy (`forty-one-statements-detective.pdf` §12 p. 16)**:
1. `Subgroup.center S3Group = ⊥`, so `cS3` is non-central and for every non-identity involution
   `σ ∈ S₃` there exists an embedding `g ∈ S₃` where `σ ≠ g * cS3 * g⁻¹` (partner-map collision).
2. Nevertheless, `IsCmOrTotallyRealSubgroup cS3 s3EvenSubgroup` holds (`ℚ(e^(2πi/3))` is CM) and
   `frobeniusInducedChar s3EvenSubgroup s3CubicChar g = frobeniusInducedChar s3FixZeroSubgroup 1 g - 1`
   for every `g ∈ S₃`, factoring `ζ_{ℚ(∛2)}(s) / ζ(s)` through a CM Hecke character! -/
theorem s3_partner_collision_and_cm_hecke_factorization :
    Subgroup.center S3Group = ⊥ ∧
    (∀ σ : S3Group, σ ≠ 1 → σ * σ = 1 → ∃ g : S3Group, σ ≠ g * cS3 * g⁻¹) ∧
    IsCmOrTotallyRealSubgroup cS3 s3EvenSubgroup ∧
    (∀ g : S3Group,
      frobeniusInducedChar s3EvenSubgroup s3CubicChar g =
        frobeniusInducedChar s3FixZeroSubgroup 1 g - 1) := by
  have hcenter : Subgroup.center S3Group = ⊥ := by
    rw [eq_bot_iff]
    intro σ hσ
    rw [Subgroup.mem_center_iff] at hσ
    have hcheck : ∀ τ : S3Group, (∀ g : S3Group, g * τ = τ * g) → τ = 1 := by decide
    exact hcheck σ hσ
  have hcoll : ∀ σ : S3Group, σ ≠ 1 → σ * σ = 1 → ∃ g : S3Group, σ ≠ g * cS3 * g⁻¹ := by
    decide
  have hcm : IsCmOrTotallyRealSubgroup cS3 s3EvenSubgroup := by
    intro g
    change Equiv.Perm.sign (cS3⁻¹ * g * cS3 * g⁻¹) = 1
    revert g
    decide
  refine ⟨hcenter, hcoll, hcm, fun g => ?_⟩
  have hcard_even : (Finset.univ.filter (· ∈ s3EvenSubgroup)).card = 3 := by decide
  have hcard_fix : (Finset.univ.filter (· ∈ s3FixZeroSubgroup)).card = 2 := by decide
  unfold frobeniusInducedChar
  rw [hcard_even, hcard_fix]
  push_cast
  by_cases hg1 : g = 1
  · subst hg1
    unfold frobeniusInducedSum
    have heven_all :
        ∀ x : S3Group, x⁻¹ * 1 * x ∈ s3EvenSubgroup ∧ ((x⁻¹ * 1 * x) 0).val = 0 := by decide
    have hfix_all : ∀ x : S3Group, x⁻¹ * 1 * x ∈ s3FixZeroSubgroup := by decide
    have hs1 :
        (∑ x : S3Group,
          if h : x⁻¹ * 1 * x ∈ s3EvenSubgroup then (s3CubicChar ⟨x⁻¹ * 1 * x, h⟩ : ℂ) else 0) =
          6 := by
      calc _ = ∑ _ : S3Group, (1 : ℂ) := by
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [dite_true_eq (heven_all x).1]
            change ((zeta3Unit ^ ((x⁻¹ * 1 * x) 0).val : ℂˣ) : ℂ) = 1
            rw [(heven_all x).2, pow_zero, Units.val_one]
        _ = 6 := by
            rw [Finset.sum_const, Finset.card_univ, show Fintype.card S3Group = 6 by decide]
            norm_num
    have hs2 :
        (∑ x : S3Group,
          if h : x⁻¹ * 1 * x ∈ s3FixZeroSubgroup then
            ((1 : s3FixZeroSubgroup →* ℂˣ) ⟨x⁻¹ * 1 * x, h⟩ : ℂ)
          else 0) = 6 := by
      calc _ = ∑ _ : S3Group, (1 : ℂ) := by
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [dite_true_eq (hfix_all x)]
            exact Units.val_one
        _ = 6 := by
            rw [Finset.sum_const, Finset.card_univ, show Fintype.card S3Group = 6 by decide]
            norm_num
    rw [hs1, hs2]
    norm_num
  · by_cases hgsign : Equiv.Perm.sign g = 1
    · -- 3-cycle case (`g ≠ 1`, `sign g = 1`):
      unfold frobeniusInducedSum
      have h3cycle_counts :
          ∀ τ : S3Group, τ ≠ 1 → Equiv.Perm.sign τ = 1 →
            (∀ x : S3Group, x⁻¹ * τ * x ∈ s3EvenSubgroup) ∧
            (∀ x : S3Group, ¬ (x⁻¹ * τ * x ∈ s3FixZeroSubgroup)) ∧
            (Finset.univ.filter (fun x : S3Group => ((x⁻¹ * τ * x) 0).val = 1)).card = 3 ∧
            (Finset.univ.filter (fun x : S3Group => ((x⁻¹ * τ * x) 0).val = 2)).card = 3 ∧
            (∀ x : S3Group, ((x⁻¹ * τ * x) 0).val = 1 ∨ ((x⁻¹ * τ * x) 0).val = 2) := by
        decide
      obtain ⟨heven_g, hnofix_g, hc1, hc2, h12⟩ := h3cycle_counts g hg1 hgsign
      have hs2 :
          (∑ x : S3Group,
            if h : x⁻¹ * g * x ∈ s3FixZeroSubgroup then
              ((1 : s3FixZeroSubgroup →* ℂˣ) ⟨x⁻¹ * g * x, h⟩ : ℂ)
            else 0) = 0 := by
        refine Finset.sum_eq_zero fun x _ => ?_
        exact dite_false_eq (hnofix_g x) _ _
      have hs1 :
          (∑ x : S3Group,
            if h : x⁻¹ * g * x ∈ s3EvenSubgroup then (s3CubicChar ⟨x⁻¹ * g * x, h⟩ : ℂ) else 0) =
            3 * ((zeta3Unit : ℂ) + ((zeta3Unit ^ 2 : ℂˣ) : ℂ)) := by
        have hdrop :
            (∑ x : S3Group,
              if h : x⁻¹ * g * x ∈ s3EvenSubgroup then (s3CubicChar ⟨x⁻¹ * g * x, h⟩ : ℂ) else 0) =
              ∑ x : S3Group,
                if ((x⁻¹ * g * x) 0).val = 1 then (zeta3Unit : ℂ) else ((zeta3Unit ^ 2 : ℂˣ) : ℂ) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [dite_true_eq (heven_g x)]
          by_cases hval1 : ((x⁻¹ * g * x) 0).val = 1
          · rw [ite_true_eq hval1]
            change ((zeta3Unit ^ ((x⁻¹ * g * x) 0).val : ℂˣ) : ℂ) = (zeta3Unit : ℂ)
            rw [hval1, pow_one]
          · rw [ite_false_eq hval1]
            change ((zeta3Unit ^ ((x⁻¹ * g * x) 0).val : ℂˣ) : ℂ) = ((zeta3Unit ^ 2 : ℂˣ) : ℂ)
            rcases h12 x with hv1 | hv2
            · exact False.elim (hval1 hv1)
            · rw [hv2]
        rw [hdrop]
        have hpart := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset S3Group)
          (fun x => ((x⁻¹ * g * x) 0).val = 1)
          (fun x => if ((x⁻¹ * g * x) 0).val = 1 then (zeta3Unit : ℂ) else ((zeta3Unit ^ 2 : ℂˣ) : ℂ))).symm
        rw [hpart]
        have hnot1_eq2 :
            Finset.univ.filter (fun x : S3Group => ¬ ((x⁻¹ * g * x) 0).val = 1) =
              Finset.univ.filter (fun x : S3Group => ((x⁻¹ * g * x) 0).val = 2) := by
          ext x
          rw [Finset.mem_filter, Finset.mem_filter]
          refine ⟨fun ⟨hx, hne⟩ => ⟨hx, ?_⟩, fun ⟨hx, h2⟩ => ⟨hx, ?_⟩⟩
          · rcases h12 x with hv1 | hv2
            · exact False.elim (hne hv1)
            · exact hv2
          · omega
        have hp1 :
            (∑ x ∈ Finset.univ.filter (fun x : S3Group => ((x⁻¹ * g * x) 0).val = 1),
              (if ((x⁻¹ * g * x) 0).val = 1 then (zeta3Unit : ℂ) else ((zeta3Unit ^ 2 : ℂˣ) : ℂ))) =
              3 * (zeta3Unit : ℂ) := by
          calc _ = ∑ _ ∈ Finset.univ.filter (fun x : S3Group => ((x⁻¹ * g * x) 0).val = 1),
                (zeta3Unit : ℂ) := by
                refine Finset.sum_congr rfl fun x hx => ?_
                exact ite_true_eq (Finset.mem_filter.mp hx).2 _ _
            _ = 3 * (zeta3Unit : ℂ) := by
                rw [Finset.sum_const, hc1, nsmul_eq_mul]
                norm_num
        have hp2 :
            (∑ x ∈ Finset.univ.filter (fun x : S3Group => ¬ ((x⁻¹ * g * x) 0).val = 1),
              (if ((x⁻¹ * g * x) 0).val = 1 then (zeta3Unit : ℂ) else ((zeta3Unit ^ 2 : ℂˣ) : ℂ))) =
              3 * ((zeta3Unit ^ 2 : ℂˣ) : ℂ) := by
          calc _ = ∑ _ ∈ Finset.univ.filter (fun x : S3Group => ¬ ((x⁻¹ * g * x) 0).val = 1),
                ((zeta3Unit ^ 2 : ℂˣ) : ℂ) := by
                refine Finset.sum_congr rfl fun x hx => ?_
                exact ite_false_eq (Finset.mem_filter.mp hx).2 _ _
            _ = 3 * ((zeta3Unit ^ 2 : ℂˣ) : ℂ) := by
                rw [Finset.sum_const, hnot1_eq2, hc2, nsmul_eq_mul]
                norm_num
        rw [hp1, hp2]
        ring
      rw [hs1, hs2, zeta3Unit_val_add_sq]
      norm_num
    · -- Transposition case (`sign g ≠ 1`):
      unfold frobeniusInducedSum
      have hodd_counts :
          ∀ τ : S3Group, Equiv.Perm.sign τ ≠ 1 →
            (∀ x : S3Group, ¬ (x⁻¹ * τ * x ∈ s3EvenSubgroup)) ∧
            (Finset.univ.filter (fun x : S3Group => x⁻¹ * τ * x ∈ s3FixZeroSubgroup)).card = 2 := by
        decide
      obtain ⟨hnoeven_g, hc_fix2⟩ := hodd_counts g hgsign
      have hs1 :
          (∑ x : S3Group,
            if h : x⁻¹ * g * x ∈ s3EvenSubgroup then (s3CubicChar ⟨x⁻¹ * g * x, h⟩ : ℂ) else 0) = 0 := by
        refine Finset.sum_eq_zero fun x _ => ?_
        exact dite_false_eq (hnoeven_g x) _ _
      have hs2 :
          (∑ x : S3Group,
            if h : x⁻¹ * g * x ∈ s3FixZeroSubgroup then
              ((1 : s3FixZeroSubgroup →* ℂˣ) ⟨x⁻¹ * g * x, h⟩ : ℂ)
            else 0) = 2 := by
        have hpart := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset S3Group)
          (fun x => x⁻¹ * g * x ∈ s3FixZeroSubgroup)
          (fun x => if h : x⁻¹ * g * x ∈ s3FixZeroSubgroup then
            ((1 : s3FixZeroSubgroup →* ℂˣ) ⟨x⁻¹ * g * x, h⟩ : ℂ) else 0)).symm
        rw [hpart]
        have hp_in :
            (∑ x ∈ Finset.univ.filter (fun x : S3Group => x⁻¹ * g * x ∈ s3FixZeroSubgroup),
              (if h : x⁻¹ * g * x ∈ s3FixZeroSubgroup then
                ((1 : s3FixZeroSubgroup →* ℂˣ) ⟨x⁻¹ * g * x, h⟩ : ℂ) else 0)) = 2 := by
          calc _ = ∑ _ ∈ Finset.univ.filter (fun x : S3Group => x⁻¹ * g * x ∈ s3FixZeroSubgroup),
                (1 : ℂ) := by
                refine Finset.sum_congr rfl fun x hx => ?_
                rw [dite_true_eq (Finset.mem_filter.mp hx).2]
                exact Units.val_one
            _ = 2 := by
                rw [Finset.sum_const, hc_fix2, nsmul_eq_mul]
                norm_num
        have hp_out :
            (∑ x ∈ Finset.univ.filter (fun x : S3Group => ¬ (x⁻¹ * g * x ∈ s3FixZeroSubgroup)),
              (if h : x⁻¹ * g * x ∈ s3FixZeroSubgroup then
                ((1 : s3FixZeroSubgroup →* ℂˣ) ⟨x⁻¹ * g * x, h⟩ : ℂ) else 0)) = 0 := by
          refine Finset.sum_eq_zero fun x hx => ?_
          exact dite_false_eq (Finset.mem_filter.mp hx).2 _ _
        rw [hp_in, hp_out, add_zero]
      rw [hs1, hs2]
      norm_num

/-! ## Universal `A₅`-compositum CM/totally-real Brauer triviality barrier -/

/-- Permutations of `Fin 5`. -/
abbrev Perm5 : Type := Equiv.Perm (Fin 5)

/-- Concrete 5-tuple value signature `(p 0, p 1, p 2, p 3, p 4)` of a permutation of `Fin 5`. -/
private def permTuple (p : Perm5) : Fin 5 × Fin 5 × Fin 5 × Fin 5 × Fin 5 :=
  (p 0, p 1, p 2, p 3, p 4)

private lemma perm_eq_of_permTuple_eq {p q : Perm5} (h : permTuple p = permTuple q) :
    p = q := by
  apply Equiv.ext
  intro x
  match x with
  | ⟨0, _⟩ => exact congrArg (fun t => t.1) h
  | ⟨1, _⟩ => exact congrArg (fun t => t.2.1) h
  | ⟨2, _⟩ => exact congrArg (fun t => t.2.2.1) h
  | ⟨3, _⟩ => exact congrArg (fun t => t.2.2.2.1) h
  | ⟨4, _⟩ => exact congrArg (fun t => t.2.2.2.2) h
  | ⟨n + 5, hn⟩ => omega

/-- Alternating subgroup `A₅ ≤ S₅` of even permutations of `Fin 5` (order `60`). -/
def a5EvenSubgroup : Subgroup Perm5 where
  carrier := {σ | Equiv.Perm.sign σ = 1}
  mul_mem' {a b} ha hb := by change Equiv.Perm.sign (a * b) = 1; rw [map_mul, ha, hb, mul_one]
  one_mem' := by change Equiv.Perm.sign 1 = 1; exact map_one _
  inv_mem' {a} ha := by change Equiv.Perm.sign a⁻¹ = 1; rw [map_inv, ha, inv_one]

instance instDecidableMemA5Even : DecidablePred (· ∈ a5EvenSubgroup) :=
  fun σ => inferInstanceAs (Decidable (Equiv.Perm.sign σ = 1))

/-- `A₅`, Galois group of icosahedral extensions over `ℚ`. -/
abbrev A5Group : Type := a5EvenSubgroup

instance instFintypeA5Group : Fintype A5Group :=
  Subtype.fintype (fun σ : Perm5 => σ ∈ a5EvenSubgroup)

instance instDecidableEqA5Group : DecidableEq A5Group :=
  inferInstanceAs (DecidableEq {σ : Perm5 // σ ∈ a5EvenSubgroup})

private lemma even_two_swaps {a b c d : Fin 5} (hab : a ≠ b) (hcd : c ≠ d) :
    Equiv.Perm.sign (Equiv.swap a b * Equiv.swap c d) = 1 := by
  rw [map_mul, Equiv.Perm.sign_swap hab, Equiv.Perm.sign_swap hcd]
  norm_num

private lemma even_four_swaps {a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ : Fin 5}
    (h1 : a₁ ≠ b₁) (h2 : a₂ ≠ b₂) (h3 : a₃ ≠ b₃) (h4 : a₄ ≠ b₄) :
    Equiv.Perm.sign
      (Equiv.swap a₁ b₁ * Equiv.swap a₂ b₂ * Equiv.swap a₃ b₃ * Equiv.swap a₄ b₄) = 1 := by
  rw [map_mul, map_mul, map_mul,
    Equiv.Perm.sign_swap h1, Equiv.Perm.sign_swap h2,
    Equiv.Perm.sign_swap h3, Equiv.Perm.sign_swap h4]
  norm_num

private def c0Perm : Perm5 := Equiv.swap 0 1 * Equiv.swap 2 3

private def s3Perm : Perm5 := Equiv.swap 0 1 * Equiv.swap 1 2

private def s5Perm : Perm5 :=
  Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3 * Equiv.swap 3 4

private lemma c0Perm_sign : Equiv.Perm.sign c0Perm = 1 :=
  even_two_swaps (by decide) (by decide)

private lemma s3Perm_sign : Equiv.Perm.sign s3Perm = 1 :=
  even_two_swaps (by decide) (by decide)

private lemma s5Perm_sign : Equiv.Perm.sign s5Perm = 1 :=
  even_four_swaps (by decide) (by decide) (by decide) (by decide)

/-- Canonical order-`2` involution `(0 1)(2 3) ∈ A₅`. -/
def c0A5 : A5Group := ⟨c0Perm, c0Perm_sign⟩

/-- Order-`3` generator `(0 1 2) ∈ A₅`. -/
def s3A5 : A5Group := ⟨s3Perm, s3Perm_sign⟩

/-- Order-`5` generator `(0 1 2 3 4) ∈ A₅`. -/
def s5A5 : A5Group := ⟨s5Perm, s5Perm_sign⟩

private def s3PowPerm : Fin 3 → Perm5
  | 0 => 1
  | 1 => Equiv.swap 0 1 * Equiv.swap 1 2
  | 2 => Equiv.swap 1 2 * Equiv.swap 0 1

private def s5PowPerm : Fin 5 → Perm5
  | 0 => 1
  | 1 => Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3 * Equiv.swap 3 4
  | 2 => Equiv.swap 0 2 * Equiv.swap 2 4 * Equiv.swap 4 1 * Equiv.swap 1 3
  | 3 => Equiv.swap 0 3 * Equiv.swap 3 1 * Equiv.swap 1 4 * Equiv.swap 4 2
  | 4 => Equiv.swap 3 4 * Equiv.swap 2 3 * Equiv.swap 1 2 * Equiv.swap 0 1

private def s5InvPowPerm : Fin 5 → Perm5
  | 0 => 1
  | 1 => s5PowPerm 4
  | 2 => s5PowPerm 3
  | 3 => s5PowPerm 2
  | 4 => s5PowPerm 1

private def a5KleinPerm : Fin 4 → Perm5
  | 0 => 1
  | 1 => Equiv.swap 0 2 * Equiv.swap 1 3
  | 2 => Equiv.swap 0 1 * Equiv.swap 2 3
  | 3 => Equiv.swap 0 3 * Equiv.swap 1 2

private lemma s3PowPerm_eq_pow (j : Fin 3) : s3PowPerm j = s3Perm ^ j.val := by
  fin_cases j <;> apply perm_eq_of_permTuple_eq <;> decide

private lemma s5PowPerm_eq_pow (i : Fin 5) : s5PowPerm i = s5Perm ^ i.val := by
  fin_cases i <;> apply perm_eq_of_permTuple_eq <;> decide

private lemma a5KleinPerm_sign (k : Fin 4) : Equiv.Perm.sign (a5KleinPerm k) = 1 := by
  fin_cases k
  · exact map_one _
  · exact even_two_swaps (by decide) (by decide)
  · exact even_two_swaps (by decide) (by decide)
  · exact even_two_swaps (by decide) (by decide)

private def a5ParamPerm (i : Fin 5) (j : Fin 3) (k : Fin 4) : Perm5 :=
  s5PowPerm i * s3PowPerm j * a5KleinPerm k

private lemma a5ParamPerm_sign (i : Fin 5) (j : Fin 3) (k : Fin 4) :
    Equiv.Perm.sign (a5ParamPerm i j k) = 1 := by
  unfold a5ParamPerm
  rw [s5PowPerm_eq_pow, s3PowPerm_eq_pow,
    map_mul, map_mul, map_pow, map_pow, s5Perm_sign, s3Perm_sign, a5KleinPerm_sign k]
  simp

/-- Exact normal-form bijection `Fin 5 × Fin 3 × Fin 4 → A₅`. -/
private def a5Param (t : Fin 5 × Fin 3 × Fin 4) : A5Group :=
  ⟨a5ParamPerm t.1 t.2.1 t.2.2, a5ParamPerm_sign t.1 t.2.1 t.2.2⟩

/-- Explicit `O(1)` left inverse of `a5ParamPerm` using short swap normal forms. -/
private def a5InvParam (σ : Perm5) : Fin 5 × Fin 3 × Fin 4 :=
  let i : Fin 5 := σ 4 + 1
  let τ : Perm5 := s5InvPowPerm i * σ
  let jk : Fin 3 × Fin 4 :=
    match (τ 0).val, (τ 3).val with
    | 0, 3 => (0, 0)
    | 1, 3 => (1, 0)
    | 2, 3 => (2, 0)
    | 2, 1 => (0, 1)
    | 0, 2 => (1, 1)
    | 1, 0 => (2, 1)
    | 1, 2 => (0, 2)
    | 2, 0 => (1, 2)
    | 0, 1 => (2, 2)
    | 3, 0 => (0, 3)
    | 3, 1 => (1, 3)
    | 3, 2 => (2, 3)
    | _, _ => (0, 0)
  (i, jk)

private lemma a5InvParam_left_inv (i : Fin 5) (j : Fin 3) (k : Fin 4) :
    a5InvParam (a5ParamPerm i j k) = (i, j, k) := by
  revert i j k
  decide

private lemma a5Param_injective : Function.Injective a5Param := by
  intro t₁ t₂ h
  have hval : a5ParamPerm t₁.1 t₁.2.1 t₁.2.2 = a5ParamPerm t₂.1 t₂.2.1 t₂.2.2 :=
    congrArg Subtype.val h
  calc t₁ = (t₁.1, t₁.2.1, t₁.2.2) := rfl
    _ = a5InvParam (a5ParamPerm t₁.1 t₁.2.1 t₁.2.2) :=
          (a5InvParam_left_inv t₁.1 t₁.2.1 t₁.2.2).symm
    _ = a5InvParam (a5ParamPerm t₂.1 t₂.2.1 t₂.2.2) := by rw [hval]
    _ = t₂ := a5InvParam_left_inv t₂.1 t₂.2.1 t₂.2.2

private def s5FullParam (bt : Bool × (Fin 5 × Fin 3 × Fin 4)) : Perm5 :=
  if bt.1 then Equiv.swap 0 1 * (a5Param bt.2).1 else (a5Param bt.2).1

private lemma a5Param_surjective : Function.Surjective a5Param := by
  have hswap_sign : Equiv.Perm.sign (Equiv.swap (0 : Fin 5) 1) = -1 :=
    Equiv.Perm.sign_swap (by decide)
  have hinj_full : Function.Injective s5FullParam := by
    rintro ⟨b₁, t₁⟩ ⟨b₂, t₂⟩ h
    cases b₁ <;> cases b₂
    · dsimp [s5FullParam] at h
      exact Prod.ext rfl (a5Param_injective (Subtype.ext h))
    · dsimp [s5FullParam] at h
      have hs := congrArg Equiv.Perm.sign h
      rw [map_mul, hswap_sign, (a5Param t₁).2, (a5Param t₂).2] at hs
      norm_num at hs
    · dsimp [s5FullParam] at h
      have hs := congrArg Equiv.Perm.sign h
      rw [map_mul, hswap_sign, (a5Param t₁).2, (a5Param t₂).2] at hs
      norm_num at hs
    · dsimp [s5FullParam] at h
      have hcancel : (a5Param t₁).1 = (a5Param t₂).1 := mul_left_cancel h
      exact Prod.ext rfl (a5Param_injective (Subtype.ext hcancel))
  have hcard_eq :
      Fintype.card (Bool × (Fin 5 × Fin 3 × Fin 4)) = Fintype.card Perm5 := by
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_prod,
      Fintype.card_bool, Fintype.card_perm, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
    decide
  have hbij_full : Function.Bijective s5FullParam :=
    (Fintype.bijective_iff_injective_and_card s5FullParam).mpr ⟨hinj_full, hcard_eq⟩
  intro x
  obtain ⟨⟨b, t⟩, hbt⟩ := hbij_full.2 x.1
  cases b
  · dsimp [s5FullParam] at hbt
    exact ⟨t, Subtype.ext hbt⟩
  · dsimp [s5FullParam] at hbt
    have hs := congrArg Equiv.Perm.sign hbt
    rw [map_mul, hswap_sign, (a5Param t).2, x.2] at hs
    norm_num at hs

theorem a5Group_card : Fintype.card A5Group = 60 := by
  have hbij : Function.Bijective a5Param := ⟨a5Param_injective, a5Param_surjective⟩
  rw [← Fintype.card_of_bijective hbij, Fintype.card_prod, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]

/-- `s3A5` and `s5A5` generate `A₅`. -/
theorem a5_closure_s3_s5_eq_top :
    Subgroup.closure ({s3A5, s5A5} : Set A5Group) = ⊤ := by
  let K : Subgroup A5Group := Subgroup.closure ({s3A5, s5A5} : Set A5Group)
  have hs3 : s3A5 ∈ K := Subgroup.subset_closure (by simp)
  have hs5 : s5A5 ∈ K := Subgroup.subset_closure (by simp)
  let w0 : A5Group := ⟨Equiv.swap 1 3 * Equiv.swap 2 4, even_two_swaps (by decide) (by decide)⟩
  have hw0_eq : s3A5 * (s5A5 * s5A5) = w0 := by
    apply Subtype.ext
    apply perm_eq_of_permTuple_eq
    decide
  have hw0 : w0 ∈ K := by
    rw [← hw0_eq]
    exact K.mul_mem hs3 (K.mul_mem hs5 hs5)
  let v1 : A5Group := ⟨a5KleinPerm 1, a5KleinPerm_sign 1⟩
  have hv1_eq : ⟨s5PowPerm 4, even_four_swaps (by decide) (by decide) (by decide) (by decide)⟩ *
      w0 * s5A5 = v1 := by
    apply Subtype.ext
    apply perm_eq_of_permTuple_eq
    decide
  have hs5_4_eq :
      (⟨s5PowPerm 4, even_four_swaps (by decide) (by decide) (by decide) (by decide)⟩ : A5Group) =
        s5A5 ^ 4 := by
    apply Subtype.ext
    exact s5PowPerm_eq_pow 4
  have hv1 : v1 ∈ K := by
    rw [← hv1_eq, hs5_4_eq]
    exact K.mul_mem (K.mul_mem (K.pow_mem hs5 4) hw0) hs5
  let s3Sq : A5Group := ⟨s3PowPerm 2, even_two_swaps (by decide) (by decide)⟩
  have hs3Sq_eq : s3Sq = s3A5 ^ 2 := by
    apply Subtype.ext
    exact s3PowPerm_eq_pow 2
  have hs3Sq : s3Sq ∈ K := by
    rw [hs3Sq_eq]
    exact K.pow_mem hs3 2
  have hv2_eq : s3A5 * v1 * s3Sq = ⟨a5KleinPerm 2, a5KleinPerm_sign 2⟩ := by
    apply Subtype.ext
    apply perm_eq_of_permTuple_eq
    decide
  have hv3_eq : s3Sq * v1 * s3A5 = ⟨a5KleinPerm 3, a5KleinPerm_sign 3⟩ := by
    apply Subtype.ext
    apply perm_eq_of_permTuple_eq
    decide
  have hv2 : (⟨a5KleinPerm 2, a5KleinPerm_sign 2⟩ : A5Group) ∈ K :=
    hv2_eq ▸ K.mul_mem (K.mul_mem hs3 hv1) hs3Sq
  have hv3 : (⟨a5KleinPerm 3, a5KleinPerm_sign 3⟩ : A5Group) ∈ K :=
    hv3_eq ▸ K.mul_mem (K.mul_mem hs3Sq hv1) hs3
  have hklein : ∀ k : Fin 4, (⟨a5KleinPerm k, a5KleinPerm_sign k⟩ : A5Group) ∈ K := by
    intro k
    match k with
    | ⟨0, _⟩ => exact K.one_mem
    | ⟨1, _⟩ => exact hv1
    | ⟨2, _⟩ => exact hv2
    | ⟨3, _⟩ => exact hv3
    | ⟨n + 4, hn⟩ => omega
  rw [eq_top_iff]
  intro x _
  obtain ⟨⟨i, j, k⟩, rfl⟩ := a5Param_surjective x
  have hfactor :
      a5Param (i, j, k) =
        s5A5 ^ i.val * s3A5 ^ j.val * ⟨a5KleinPerm k, a5KleinPerm_sign k⟩ := by
    apply Subtype.ext
    change s5PowPerm i * s3PowPerm j * a5KleinPerm k =
      s5Perm ^ i.val * s3Perm ^ j.val * a5KleinPerm k
    rw [s5PowPerm_eq_pow, s3PowPerm_eq_pow]
  rw [hfactor]
  exact K.mul_mem (K.mul_mem (K.pow_mem hs5 i.val) (K.pow_mem hs3 j.val)) (hklein k)

private def s3InvPowPerm : Fin 3 → Perm5
  | 0 => 1
  | 1 => s3PowPerm 2
  | 2 => s3PowPerm 1

private lemma s3PowPerm_mul_inv (j : Fin 3) : s3PowPerm j * s3InvPowPerm j = 1 := by
  fin_cases j <;> apply perm_eq_of_permTuple_eq <;> decide

private lemma s5PowPerm_mul_inv (i : Fin 5) : s5PowPerm i * s5InvPowPerm i = 1 := by
  fin_cases i <;> apply perm_eq_of_permTuple_eq <;> decide

private def a5ConjShortPerm (i : Fin 5) (j : Fin 3) : Perm5 :=
  (s5PowPerm i * s3PowPerm j) * c0Perm * (s3InvPowPerm j * s5InvPowPerm i)

/-- Explicit `15`-element parametrization of the unique involution conjugacy class of `A₅`. -/
private def a5ConjParam (p : Fin 5 × Fin 3) : A5Group :=
  (s5A5 ^ p.1.val * s3A5 ^ p.2.val) * c0A5 * (s5A5 ^ p.1.val * s3A5 ^ p.2.val)⁻¹

private lemma a5ConjParam_val_eq_short (i : Fin 5) (j : Fin 3) :
    (a5ConjParam (i, j)).1 = a5ConjShortPerm i j := by
  have hinv_eq :
      (s5Perm ^ i.val * s3Perm ^ j.val)⁻¹ = s3InvPowPerm j * s5InvPowPerm i := by
    apply inv_eq_of_mul_eq_one_right
    rw [← s5PowPerm_eq_pow i, ← s3PowPerm_eq_pow j]
    calc (s5PowPerm i * s3PowPerm j) * (s3InvPowPerm j * s5InvPowPerm i)
        = s5PowPerm i * (s3PowPerm j * s3InvPowPerm j) * s5InvPowPerm i := by group
      _ = 1 := by rw [s3PowPerm_mul_inv, mul_one, s5PowPerm_mul_inv]
  change (s5Perm ^ i.val * s3Perm ^ j.val) * c0Perm * (s5Perm ^ i.val * s3Perm ^ j.val)⁻¹ = _
  rw [hinv_eq, ← s5PowPerm_eq_pow i, ← s3PowPerm_eq_pow j]
  rfl

private lemma a5ConjParam_injective : Function.Injective a5ConjParam := by
  have hinj :
      ∀ i₁ : Fin 5, ∀ j₁ : Fin 3, ∀ i₂ : Fin 5, ∀ j₂ : Fin 3,
        permTuple (a5ConjShortPerm i₁ j₁) = permTuple (a5ConjShortPerm i₂ j₂) →
          i₁ = i₂ ∧ j₁ = j₂ := by
    decide
  rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ h
  have hval : (a5ConjParam (i₁, j₁)).1 = (a5ConjParam (i₂, j₂)).1 := congrArg Subtype.val h
  rw [a5ConjParam_val_eq_short, a5ConjParam_val_eq_short] at hval
  obtain ⟨hi, hj⟩ := hinj i₁ j₁ i₂ j₂ (congrArg permTuple hval)
  exact Prod.ext hi hj

private lemma a5_involution_eq_a5ConjParam {d : A5Group} (hd_ne : d ≠ 1) (hd_sq : d * d = 1) :
    ∃ p : Fin 5 × Fin 3, d = a5ConjParam p := by
  have hexh :
      ∀ i : Fin 5, ∀ j : Fin 3, ∀ k : Fin 4,
        permTuple (a5ParamPerm i j k) ≠ permTuple 1 →
        permTuple (a5ParamPerm i j k * a5ParamPerm i j k) = permTuple 1 →
          ∃ i' : Fin 5, ∃ j' : Fin 3,
            permTuple (a5ConjShortPerm i' j') = permTuple (a5ParamPerm i j k) := by
    decide
  obtain ⟨⟨i, j, k⟩, rfl⟩ := a5Param_surjective d
  have hne1 : permTuple (a5ParamPerm i j k) ≠ permTuple 1 :=
    fun h => hd_ne (Subtype.ext (perm_eq_of_permTuple_eq h))
  have hsq1 : permTuple (a5ParamPerm i j k * a5ParamPerm i j k) = permTuple 1 :=
    congrArg permTuple (congrArg Subtype.val hd_sq)
  obtain ⟨i', j', hval⟩ := hexh i j k hne1 hsq1
  refine ⟨(i', j'), Subtype.ext ?_⟩
  rw [a5ConjParam_val_eq_short]
  exact (perm_eq_of_permTuple_eq hval).symm

/-- Every homomorphism from `A₅` into any commutative group `A` is trivial (`[A₅, A₅] = A₅`). -/
theorem a5_hom_to_commGroup_trivial {A : Type*} [CommGroup A] (ψ : A5Group →* A) :
    ∀ x : A5Group, ψ x = 1 := by
  let a1 : A5Group := ⟨Equiv.swap 1 2 * Equiv.swap 3 4, even_two_swaps (by decide) (by decide)⟩
  let b1 : A5Group := ⟨Equiv.swap 0 1 * Equiv.swap 3 4, even_two_swaps (by decide) (by decide)⟩
  let a2 : A5Group := ⟨Equiv.swap 2 3 * Equiv.swap 3 4, even_two_swaps (by decide) (by decide)⟩
  let b2 : A5Group :=
    ⟨Equiv.swap 0 1 * Equiv.swap 0 3 * Equiv.swap 1 2 * Equiv.swap 3 4,
      even_four_swaps (by decide) (by decide) (by decide) (by decide)⟩
  have hs3_comm : s3A5 = a1 * b1 * a1⁻¹ * b1⁻¹ := by
    apply Subtype.ext
    apply perm_eq_of_permTuple_eq
    decide
  have hs5_comm : s5A5 = a2 * b2 * a2⁻¹ * b2⁻¹ := by
    apply Subtype.ext
    apply perm_eq_of_permTuple_eq
    decide
  have hcomm_one : ∀ u v : A5Group, ψ (u * v * u⁻¹ * v⁻¹) = 1 := by
    intro u v
    rw [map_mul, map_mul, map_mul, map_inv, map_inv]
    calc ψ u * ψ v * (ψ u)⁻¹ * (ψ v)⁻¹
        = ψ u * (ψ v * (ψ u)⁻¹) * (ψ v)⁻¹ := by group
      _ = ψ u * ((ψ u)⁻¹ * ψ v) * (ψ v)⁻¹ := by rw [mul_comm (ψ v) (ψ u)⁻¹]
      _ = 1 := by group
  have hs3_ker : s3A5 ∈ ψ.ker := by
    rw [MonoidHom.mem_ker, hs3_comm]
    exact hcomm_one a1 b1
  have hs5_ker : s5A5 ∈ ψ.ker := by
    rw [MonoidHom.mem_ker, hs5_comm]
    exact hcomm_one a2 b2
  have hsub : ({s3A5, s5A5} : Set A5Group) ⊆ (ψ.ker : Set A5Group) := by
    intro y hy
    rcases Set.mem_insert_iff.mp hy with rfl | hy2
    · exact hs3_ker
    · rw [Set.mem_singleton_iff.mp hy2]
      exact hs5_ker
  have htop : (⊤ : Subgroup A5Group) ≤ ψ.ker := by
    rw [← a5_closure_s3_s5_eq_top]
    exact (Subgroup.closure_le (K := ψ.ker)).mpr hsub
  intro x
  exact MonoidHom.mem_ker.mp (htop (Subgroup.mem_top x))

/-- For **every** non-identity involution `c ∈ A₅` (`c ≠ 1`, `c * c = 1`), the conjugation
commutators `{c⁻¹ * g * c * g⁻¹ | g ∈ A₅}` generate all of `A₅` directly as a subgroup (without
even taking normal closure). -/
theorem a5_involution_commutator_closure_eq_top {c : A5Group} (hc_ne : c ≠ 1) (hc_sq : c * c = 1) :
    Subgroup.closure {y : A5Group | ∃ g : A5Group, y = c⁻¹ * g * c * g⁻¹} = ⊤ := by
  have hc0_top :
      Subgroup.closure {y : A5Group | ∃ g : A5Group, y = c0A5⁻¹ * g * c0A5 * g⁻¹} = ⊤ := by
    set K0 := Subgroup.closure {y : A5Group | ∃ g : A5Group, y = c0A5⁻¹ * g * c0A5 * g⁻¹}
    let g3_1 : A5Group := ⟨Equiv.swap 2 3 * Equiv.swap 2 4, even_two_swaps (by decide) (by decide)⟩
    let g3_2 : A5Group := s5A5
    let g5_1 : A5Group := ⟨Equiv.swap 2 3 * Equiv.swap 3 4, even_two_swaps (by decide) (by decide)⟩
    let g5_2 : A5Group := ⟨Equiv.swap 0 1 * Equiv.swap 1 4, even_two_swaps (by decide) (by decide)⟩
    have hs3_prod :
        s3A5 = (c0A5⁻¹ * g3_1 * c0A5 * g3_1⁻¹) * (c0A5⁻¹ * g3_2 * c0A5 * g3_2⁻¹) := by
      apply Subtype.ext
      apply perm_eq_of_permTuple_eq
      decide
    have hs5_prod :
        s5A5 = (c0A5⁻¹ * g5_1 * c0A5 * g5_1⁻¹) * (c0A5⁻¹ * g5_2 * c0A5 * g5_2⁻¹) := by
      apply Subtype.ext
      apply perm_eq_of_permTuple_eq
      decide
    have hs3_mem : s3A5 ∈ K0 := by
      rw [hs3_prod]
      exact K0.mul_mem (Subgroup.subset_closure ⟨g3_1, rfl⟩) (Subgroup.subset_closure ⟨g3_2, rfl⟩)
    have hs5_mem : s5A5 ∈ K0 := by
      rw [hs5_prod]
      exact K0.mul_mem (Subgroup.subset_closure ⟨g5_1, rfl⟩) (Subgroup.subset_closure ⟨g5_2, rfl⟩)
    have hle : Subgroup.closure ({s3A5, s5A5} : Set A5Group) ≤ K0 := by
      rw [Subgroup.closure_le]
      intro y hy
      rcases Set.mem_insert_iff.mp hy with rfl | hy2
      · exact hs3_mem
      · rw [Set.mem_singleton_iff.mp hy2]; exact hs5_mem
    rw [a5_closure_s3_s5_eq_top] at hle
    exact top_unique hle
  obtain ⟨p, hcp⟩ := a5_involution_eq_a5ConjParam hc_ne hc_sq
  let u : A5Group := s5A5 ^ p.1.val * s3A5 ^ p.2.val
  have hcu : c = u * c0A5 * u⁻¹ := hcp
  rw [hcu]
  set Kc := Subgroup.closure
    {y : A5Group | ∃ g : A5Group, y = (u * c0A5 * u⁻¹)⁻¹ * g * (u * c0A5 * u⁻¹) * g⁻¹}
  have hpull_le :
      Subgroup.closure {y : A5Group | ∃ g : A5Group, y = c0A5⁻¹ * g * c0A5 * g⁻¹} ≤
        Kc.comap (MulAut.conj u).toMonoidHom := by
    rw [Subgroup.closure_le]
    rintro y ⟨g, rfl⟩
    change (MulAut.conj u) (c0A5⁻¹ * g * c0A5 * g⁻¹) ∈ Kc
    apply Subgroup.subset_closure
    refine ⟨u * g * u⁻¹, ?_⟩
    simp only [MulAut.conj_apply]
    group
  rw [hc0_top] at hpull_le
  rw [eq_top_iff]
  intro x _
  have hmem : (MulAut.conj u) (u⁻¹ * x * u) ∈ Kc :=
    hpull_le (Subgroup.mem_top (u⁻¹ * x * u))
  have hsimp : (MulAut.conj u) (u⁻¹ * x * u) = x := by
    simp only [MulAut.conj_apply]
    group
  rwa [hsimp] at hmem

private lemma a5_compositum_character_trivial
    {Γ : Type*} [Group Γ] {Gtilde : Subgroup (A5Group × Γ)}
    {Htilde : Subgroup Gtilde}
    (hall_in_H : ∀ x : A5Group, ∃ hx : (x, (1 : Γ)) ∈ Gtilde, (⟨(x, 1), hx⟩ : Gtilde) ∈ Htilde)
    {A : Type*} [CommGroup A] (ψ : Htilde →* A) (x : A5Group)
    (hxG : (x, (1 : Γ)) ∈ Gtilde) (hxH : (⟨(x, 1), hxG⟩ : Gtilde) ∈ Htilde) :
    ψ ⟨⟨(x, 1), hxG⟩, hxH⟩ = 1 := by
  let embedA5 : A5Group →* Htilde :=
    { toFun := fun y => ⟨⟨(y, 1), (hall_in_H y).choose⟩, (hall_in_H y).choose_spec⟩
      map_one' := by apply Subtype.ext; apply Subtype.ext; ext <;> simp
      map_mul' := fun y₁ y₂ => by apply Subtype.ext; apply Subtype.ext; ext <;> simp }
  have hcomp_triv := a5_hom_to_commGroup_trivial (ψ.comp embedA5)
  have heq_elem : (⟨⟨(x, 1), hxG⟩, hxH⟩ : Htilde) = embedA5 x :=
    Subtype.ext (Subtype.ext rfl)
  rw [heq_elem]
  exact hcomp_triv x

/-- **Compatible `A₅`-Compositum CM/Totally-Real Brauer Triviality Barrier**:
for **every** non-identity involution `cL ∈ A₅`, **every** auxiliary group `Γ` with central
complex conjugation `cK ∈ Subgroup.center Γ`, and **every** compositum subgroup
`Gtilde ≤ A₅ × Γ` projecting surjectively onto `A₅` and containing the compatible lift
`ctilde ∈ Gtilde` with `(ctilde : A₅ × Γ) = (cL, cK)`:
1. `A₅ × {1}` is contained in `Gtilde`, and **every** CM-or-totally-real subgroup
   `Htilde ≤ Gtilde` (`IsCmOrTotallyRealSubgroup ctilde Htilde`) contains all of `A₅ × {1}`.
2. **Every** `1`-dimensional character `ψ : Htilde →* A` into any commutative group `A` vanishes
   identically on `A₅ × {1}`.
3. When `Gtilde` is finite, **every** induced character `frobeniusInducedChar Htilde ψ` is
   identically constant along `A₅ × {1}`
   (`frobeniusInducedChar Htilde ψ ⟨(x, 1), hxG⟩ = frobeniusInducedChar Htilde ψ 1`). -/
theorem a5_compositum_cm_brauer_triviality_barrier
    {Γ : Type*} [Group Γ] {cK : Γ} (hcK : cK ∈ Subgroup.center Γ)
    {Gtilde : Subgroup (A5Group × Γ)}
    (hsurj : ∀ x : A5Group, ∃ γ : Γ, (x, γ) ∈ Gtilde)
    {cL : A5Group} (hcL_ne : cL ≠ 1) (hcL_sq : cL * cL = 1)
    {ctilde : Gtilde} (hctilde : (ctilde : A5Group × Γ) = (cL, cK))
    {Htilde : Subgroup Gtilde} (hCM : IsCmOrTotallyRealSubgroup ctilde Htilde) :
    (∀ x : A5Group, ∃ hx : (x, (1 : Γ)) ∈ Gtilde, (⟨(x, 1), hx⟩ : Gtilde) ∈ Htilde) ∧
    (∀ {A : Type*} [CommGroup A] (ψ : Htilde →* A) (x : A5Group)
      (hxG : (x, (1 : Γ)) ∈ Gtilde) (hxH : (⟨(x, 1), hxG⟩ : Gtilde) ∈ Htilde),
      ψ ⟨⟨(x, 1), hxG⟩, hxH⟩ = 1) ∧
    (∀ [Fintype Gtilde] [DecidablePred (· ∈ Htilde)] (ψ : Htilde →* ℂˣ)
      (x : A5Group) (hxG : (x, (1 : Γ)) ∈ Gtilde),
      frobeniusInducedChar Htilde ψ ⟨(x, 1), hxG⟩ = frobeniusInducedChar Htilde ψ 1) := by
  rw [Subgroup.mem_center_iff] at hcK
  let L0 : Subgroup A5Group :=
    { carrier := {x : A5Group | ∃ hx : (x, (1 : Γ)) ∈ Gtilde, (⟨(x, 1), hx⟩ : Gtilde) ∈ Htilde}
      one_mem' := ⟨Gtilde.one_mem, Htilde.one_mem⟩
      mul_mem' := by
        rintro a b ⟨haG, haH⟩ ⟨hbG, hbH⟩
        have habG : (a * b, (1 : Γ)) ∈ Gtilde := by
          simpa using Gtilde.mul_mem haG hbG
        refine ⟨habG, ?_⟩
        have heq : (⟨(a * b, (1 : Γ)), habG⟩ : Gtilde) = ⟨(a, 1), haG⟩ * ⟨(b, 1), hbG⟩ := by
          apply Subtype.ext
          ext <;> simp
        rw [heq]
        exact Htilde.mul_mem haH hbH
      inv_mem' := by
        rintro a ⟨haG, haH⟩
        have hainvG : (a⁻¹, (1 : Γ)) ∈ Gtilde := by
          simpa using Gtilde.inv_mem haG
        refine ⟨hainvG, ?_⟩
        have heq : (⟨(a⁻¹, (1 : Γ)), hainvG⟩ : Gtilde) = (⟨(a, 1), haG⟩)⁻¹ := by
          apply Subtype.ext
          ext <;> simp
        rw [heq]
        exact Htilde.inv_mem haH }
  have hcomm_in_L0 : {y : A5Group | ∃ g : A5Group, y = cL⁻¹ * g * cL * g⁻¹} ⊆ (L0 : Set A5Group) := by
    rintro y ⟨g, rfl⟩
    obtain ⟨γ, hgG⟩ := hsurj g
    let gtilde : Gtilde := ⟨(g, γ), hgG⟩
    have hmemH : ctilde⁻¹ * gtilde * ctilde * gtilde⁻¹ ∈ Htilde := hCM gtilde
    have hval : ((ctilde⁻¹ * gtilde * ctilde * gtilde⁻¹ : Gtilde) : A5Group × Γ) =
        (cL⁻¹ * g * cL * g⁻¹, (1 : Γ)) := by
      have hcK_comm : cK⁻¹ * γ * cK * γ⁻¹ = 1 := by
        have h1 : γ * cK = cK * γ := hcK γ
        calc cK⁻¹ * γ * cK * γ⁻¹
            = cK⁻¹ * (γ * cK) * γ⁻¹ := by group
          _ = cK⁻¹ * (cK * γ) * γ⁻¹ := by rw [h1]
          _ = 1 := by group
      change (ctilde : A5Group × Γ)⁻¹ * (g, γ) * (ctilde : A5Group × Γ) * (g, γ)⁻¹ = _
      rw [hctilde]
      ext
      · rfl
      · exact hcK_comm
    have hxG : (cL⁻¹ * g * cL * g⁻¹, (1 : Γ)) ∈ Gtilde := by
      rw [← hval]
      exact (ctilde⁻¹ * gtilde * ctilde * gtilde⁻¹).2
    refine ⟨hxG, ?_⟩
    have hsub_eq : (⟨(cL⁻¹ * g * cL * g⁻¹, 1), hxG⟩ : Gtilde) =
        ctilde⁻¹ * gtilde * ctilde * gtilde⁻¹ :=
      Subtype.ext hval.symm
    rwa [hsub_eq]
  have hL0_top : L0 = ⊤ := by
    apply top_unique
    rw [← a5_involution_commutator_closure_eq_top hcL_ne hcL_sq]
    exact (Subgroup.closure_le (K := L0)).mpr hcomm_in_L0
  have hall_in_H : ∀ x : A5Group, ∃ hx : (x, (1 : Γ)) ∈ Gtilde, (⟨(x, 1), hx⟩ : Gtilde) ∈ Htilde := by
    intro x
    have : x ∈ L0 := by rw [hL0_top]; exact Subgroup.mem_top x
    exact this
  refine ⟨hall_in_H, fun ψ x hxG hxH => a5_compositum_character_trivial hall_in_H ψ x hxG hxH, ?_⟩
  intro _ _ ψ x hxG
  unfold frobeniusInducedChar frobeniusInducedSum
  refine congrArg ((1 / ((Finset.univ.filter (· ∈ Htilde)).card : ℂ)) * ·) ?_
  refine Finset.sum_congr rfl fun r _ => ?_
  let r1 : A5Group := (r : A5Group × Γ).1
  have hconj_val : ((r⁻¹ * ⟨(x, 1), hxG⟩ * r : Gtilde) : A5Group × Γ) =
      (r1⁻¹ * x * r1, (1 : Γ)) := by
    ext
    · rfl
    · change (r : A5Group × Γ).2⁻¹ * 1 * (r : A5Group × Γ).2 = 1
      group
  obtain ⟨hconjG, hconjH⟩ := hall_in_H (r1⁻¹ * x * r1)
  have hconj_in_H : r⁻¹ * ⟨(x, 1), hxG⟩ * r ∈ Htilde := by
    have heq_g : r⁻¹ * ⟨(x, 1), hxG⟩ * r = ⟨(r1⁻¹ * x * r1, 1), hconjG⟩ :=
      Subtype.ext hconj_val
    rwa [heq_g]
  have hone_in_H : r⁻¹ * (1 : Gtilde) * r ∈ Htilde := by
    rw [mul_one, inv_mul_cancel]
    exact Htilde.one_mem
  rw [dite_true_eq hconj_in_H, dite_true_eq hone_in_H]
  have htriv1 : ψ ⟨r⁻¹ * ⟨(x, 1), hxG⟩ * r, hconj_in_H⟩ = 1 := by
    have heq_h : (⟨r⁻¹ * ⟨(x, 1), hxG⟩ * r, hconj_in_H⟩ : Htilde) =
        ⟨⟨(r1⁻¹ * x * r1, 1), hconjG⟩, hconjH⟩ :=
      Subtype.ext (Subtype.ext hconj_val)
    rw [heq_h]
    exact a5_compositum_character_trivial hall_in_H ψ (r1⁻¹ * x * r1) hconjG hconjH
  have htriv2 : ψ ⟨r⁻¹ * 1 * r, hone_in_H⟩ = 1 := by
    have hr1 : (r⁻¹ * (1 : Gtilde) * r : Gtilde) = 1 := by group
    have heq1 : (⟨r⁻¹ * 1 * r, hone_in_H⟩ : Htilde) = 1 := Subtype.ext hr1
    rw [heq1, map_one]
  rw [htriv1, htriv2]

/-- Point-stabilizer subgroup `A₄ ≤ A₅` fixing `4 ∈ Fin 5` (order `12`, index `5`), corresponding
to a non-Galois quintic icosahedral subfield `L^{A₄}`. -/
def a5FixFourSubgroup : Subgroup A5Group where
  carrier := {σ | σ.1 4 = 4}
  mul_mem' {a b} ha hb := by
    change (a.1 * b.1) 4 = 4
    rw [Equiv.Perm.mul_apply, hb, ha]
  one_mem' := rfl
  inv_mem' {a} ha := by
    change a.1⁻¹ 4 = 4
    calc a.1⁻¹ 4
        = (a.1⁻¹ * a.1) 4 := by rw [Equiv.Perm.mul_apply, ha]
      _ = 4 := by rw [inv_mul_cancel]; rfl

instance instDecidableMemA5FixFour : DecidablePred (· ∈ a5FixFourSubgroup) :=
  fun σ => inferInstanceAs (Decidable (σ.1 4 = 4))

instance instDecidableMemA5Bot : DecidablePred (· ∈ (⊥ : Subgroup A5Group)) :=
  fun σ => inferInstanceAs (Decidable (σ = 1))

private lemma a5FixFourSubgroup_card :
    (Finset.univ.filter (· ∈ a5FixFourSubgroup)).card = 12 := by
  have hparam_fix :
      ∀ i : Fin 5, ∀ j : Fin 3, ∀ k : Fin 4, a5ParamPerm i j k 4 = 4 ↔ i = 0 := by decide
  symm
  calc 12 = Fintype.card (Fin 3 × Fin 4) := by
        rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    _ = (Finset.univ : Finset (Fin 3 × Fin 4)).card := (Finset.card_univ).symm
    _ = (Finset.univ.filter (· ∈ a5FixFourSubgroup)).card := by
          refine Finset.card_bij (fun p _ => a5Param (0, p.1, p.2))
            (fun p _ => ?_) (fun p₁ _ p₂ _ h => ?_) (fun σ hσ => ?_)
          · rw [Finset.mem_filter]
            exact ⟨Finset.mem_univ _, (hparam_fix 0 p.1 p.2).mpr rfl⟩
          · have heq := a5Param_injective h
            exact Prod.ext (congrArg (fun t => t.2.1) heq) (congrArg (fun t => t.2.2) heq)
          · obtain ⟨⟨i, j, k⟩, rfl⟩ := a5Param_surjective σ
            have hi0 : i = 0 := (hparam_fix i j k).mp (Finset.mem_filter.mp hσ).2
            refine ⟨(j, k), Finset.mem_univ _, ?_⟩
            subst hi0
            rfl

/-- **Virtual Brauer `ℤ`-Linear Combination Obstruction for Compatible `A₅` Compositums
(cf. `forty-one-statements-detective.pdf` §§12, 15 Q9)**:
1. The degree-`5` icosahedral Dedekind quotient character
   `χ₅(x) = frobeniusInducedChar a5FixFourSubgroup 1 x - 1` (representing `ζ_{L^{A₄}}(s) / ζ(s)`)
   takes value `4` at `1` and `-1` at `s5A5`.
2. The regular Galois Dedekind quotient character
   `χ_reg(x) = frobeniusInducedChar (⊥ : Subgroup A5Group) 1 x - 1` (representing `ζ_L(s) / ζ(s)`)
   takes value `59` at `1` and `-1` at `s5A5`.
3. For any non-identity involution `cL ∈ A₅`, any finite auxiliary group `Γ` carrying central
   complex conjugation `cK ∈ Subgroup.center Γ`, and any compositum `Gtilde ≤ A₅ × Γ` projecting
   surjectively onto `A₅` and containing the compatible lift `ctilde ∈ Gtilde` with
   `(ctilde : A₅ × Γ) = (cL, cK)`, **no** finite `ℤ`-linear virtual Brauer combination
   `∑ i ∈ S, w_i · Ind_{H_i}^{Gtilde}(ψ_i)` of `1`-dimensional characters `ψ_i` on
   CM/totally-real intermediate subgroups `H_i ≤ Gtilde` (with respect to `ctilde`) can equal the
   pullback of any class function `Φ : A5Group → ℂ` with `Φ s5A5 ≠ Φ 1` (in particular, neither
   `χ₅` nor `χ_reg`). Other potential uses of CM fields outside this virtual-character identity
   remain open. -/
theorem a5_compositum_virtual_brauer_obstruction :
    (frobeniusInducedChar a5FixFourSubgroup 1 1 - 1 = 4 ∧
      frobeniusInducedChar a5FixFourSubgroup 1 s5A5 - 1 = -1) ∧
    (frobeniusInducedChar (⊥ : Subgroup A5Group) 1 1 - 1 = 59 ∧
      frobeniusInducedChar (⊥ : Subgroup A5Group) 1 s5A5 - 1 = -1) ∧
    (∀ {Γ : Type*} [Group Γ] [Fintype Γ] {cK : Γ} (_ : cK ∈ Subgroup.center Γ)
      {Gtilde : Subgroup (A5Group × Γ)} [Fintype Gtilde]
      (_ : ∀ x : A5Group, ∃ γ : Γ, (x, γ) ∈ Gtilde)
      {cL : A5Group} (_ : cL ≠ 1) (_ : cL * cL = 1)
      {ctilde : Gtilde} (_ : (ctilde : A5Group × Γ) = (cL, cK))
      {ι : Type*} (S : Finset ι) (H : ι → Subgroup Gtilde)
      [∀ i, DecidablePred (· ∈ H i)]
      (_ : ∀ i ∈ S, IsCmOrTotallyRealSubgroup ctilde (H i))
      (ψ : ∀ i, H i →* ℂˣ) (w : ι → ℤ)
      (Φ : A5Group → ℂ),
      Φ s5A5 ≠ Φ 1 →
      ¬ (∀ g : Gtilde,
          (∑ i ∈ S, (w i : ℂ) * frobeniusInducedChar (H i) (ψ i) g) =
            Φ (g : A5Group × Γ).1)) := by
  have hchi5_one : frobeniusInducedChar a5FixFourSubgroup 1 1 - 1 = 4 := by
    unfold frobeniusInducedChar frobeniusInducedSum
    rw [a5FixFourSubgroup_card]
    have hsum :
        (∑ x : A5Group,
          if h : x⁻¹ * 1 * x ∈ a5FixFourSubgroup then
            ((1 : a5FixFourSubgroup →* ℂˣ) ⟨x⁻¹ * 1 * x, h⟩ : ℂ)
          else 0) = 60 := by
      calc _ = ∑ _ : A5Group, (1 : ℂ) := by
            refine Finset.sum_congr rfl fun x _ => ?_
            have hm : x⁻¹ * 1 * x ∈ a5FixFourSubgroup := by
              rw [mul_one, inv_mul_cancel]
              exact a5FixFourSubgroup.one_mem
            rw [dite_true_eq hm]
            exact Units.val_one
        _ = 60 := by
            rw [Finset.sum_const, Finset.card_univ, a5Group_card]
            norm_num
    rw [hsum]
    norm_num
  have hchi5_s5 : frobeniusInducedChar a5FixFourSubgroup 1 s5A5 - 1 = -1 := by
    unfold frobeniusInducedChar frobeniusInducedSum
    -- `(x⁻¹ * s5A5 * x) 4 = 4 ↔ s5A5 (x 4) = x 4`, impossible since `s5Perm y ≠ y` for all `y : Fin 5`!
    have hs5_nofix : ∀ y : Fin 5, s5Perm y ≠ y := by decide
    have hsum :
        (∑ x : A5Group,
          if h : x⁻¹ * s5A5 * x ∈ a5FixFourSubgroup then
            ((1 : a5FixFourSubgroup →* ℂˣ) ⟨x⁻¹ * s5A5 * x, h⟩ : ℂ)
          else 0) = 0 := by
      refine Finset.sum_eq_zero fun x _ => ?_
      have hnot : ¬ (x⁻¹ * s5A5 * x ∈ a5FixFourSubgroup) := by
        intro hm
        change (x.1⁻¹ * s5Perm * x.1) 4 = 4 at hm
        have happly : s5Perm (x.1 4) = x.1 4 := by
          calc s5Perm (x.1 4)
              = (x.1 * (x.1⁻¹ * s5Perm * x.1)) 4 := by
                  simp [Equiv.Perm.mul_apply]
            _ = x.1 4 := by rw [Equiv.Perm.mul_apply, hm]
        exact hs5_nofix (x.1 4) happly
      exact dite_false_eq hnot _ _
    rw [hsum]
    norm_num
  have hbot_card : (Finset.univ.filter (· ∈ (⊥ : Subgroup A5Group))).card = 1 := by
    have hset : Finset.univ.filter (· ∈ (⊥ : Subgroup A5Group)) = ({1} : Finset A5Group) := by
      ext x
      simp
    rw [hset, Finset.card_singleton]
  have hreg_one : frobeniusInducedChar (⊥ : Subgroup A5Group) 1 1 - 1 = 59 := by
    unfold frobeniusInducedChar frobeniusInducedSum
    rw [hbot_card]
    have hsum :
        (∑ x : A5Group,
          if h : x⁻¹ * 1 * x ∈ (⊥ : Subgroup A5Group) then
            ((1 : (⊥ : Subgroup A5Group) →* ℂˣ) ⟨x⁻¹ * 1 * x, h⟩ : ℂ)
          else 0) = 60 := by
      calc _ = ∑ _ : A5Group, (1 : ℂ) := by
            refine Finset.sum_congr rfl fun x _ => ?_
            have hm : x⁻¹ * 1 * x ∈ (⊥ : Subgroup A5Group) := by
              rw [mul_one, inv_mul_cancel]
              exact (⊥ : Subgroup A5Group).one_mem
            rw [dite_true_eq hm]
            exact Units.val_one
        _ = 60 := by
            rw [Finset.sum_const, Finset.card_univ, a5Group_card]
            norm_num
    rw [hsum]
    norm_num
  have hreg_s5 : frobeniusInducedChar (⊥ : Subgroup A5Group) 1 s5A5 - 1 = -1 := by
    unfold frobeniusInducedChar frobeniusInducedSum
    have hs5_ne1 : s5A5 ≠ 1 := by
      intro h
      have hv : s5Perm 0 = (1 : Perm5) 0 := congrArg (fun σ : A5Group => σ.1 0) h
      revert hv
      decide
    have hsum :
        (∑ x : A5Group,
          if h : x⁻¹ * s5A5 * x ∈ (⊥ : Subgroup A5Group) then
            ((1 : (⊥ : Subgroup A5Group) →* ℂˣ) ⟨x⁻¹ * s5A5 * x, h⟩ : ℂ)
          else 0) = 0 := by
      refine Finset.sum_eq_zero fun x _ => ?_
      have hnot : ¬ (x⁻¹ * s5A5 * x ∈ (⊥ : Subgroup A5Group)) := by
        intro hm
        have h1 : x⁻¹ * s5A5 * x = 1 := Subgroup.mem_bot.mp hm
        have h2 : s5A5 = x * (x⁻¹ * s5A5 * x) * x⁻¹ := by group
        rw [h1, mul_one, mul_inv_cancel] at h2
        exact hs5_ne1 h2
      exact dite_false_eq hnot _ _
    rw [hsum]
    norm_num
  refine ⟨⟨hchi5_one, hchi5_s5⟩, ⟨hreg_one, hreg_s5⟩, ?_⟩
  intro Γ _ _ cK hcK Gtilde _ hsurj cL hcL_ne hcL_sq ctilde hctilde ι S H _ hCM ψ w Φ hΦ hEq
  have htop_CM : IsCmOrTotallyRealSubgroup ctilde (⊤ : Subgroup Gtilde) :=
    fun g => Subgroup.mem_top _
  have hs5_in_G : (s5A5, (1 : Γ)) ∈ Gtilde :=
    ((a5_compositum_cm_brauer_triviality_barrier.{_, 0} hcK hsurj hcL_ne hcL_sq hctilde htop_CM).1
      s5A5).choose
  have hconst :
      (∑ i ∈ S, (w i : ℂ) * frobeniusInducedChar (H i) (ψ i) ⟨(s5A5, 1), hs5_in_G⟩) =
        (∑ i ∈ S, (w i : ℂ) * frobeniusInducedChar (H i) (ψ i) 1) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have hbar :=
      (a5_compositum_cm_brauer_triviality_barrier.{_, 0} hcK hsurj hcL_ne hcL_sq hctilde
        (hCM i hi)).2.2 (ψ i) s5A5 hs5_in_G
    rw [hbar]
  have hval_s5 := hEq ⟨(s5A5, 1), hs5_in_G⟩
  have hval_one := hEq 1
  rw [hconst, hval_one] at hval_s5
  exact hΦ hval_s5.symm

/-! ## Bargmann–Fock centralizer-size Stirling deficit barrier -/

/-- Conjugacy class `{g * c * g⁻¹ | g ∈ G}` of `c` in a finite group `G`. -/
def conjClassFinset {G : Type*} [Group G] [Fintype G] [DecidableEq G] (c : G) : Finset G :=
  Finset.univ.image (fun g : G => g * c * g⁻¹)

/-- Centralizer `{g ∈ G | g * c = c * g}` of `c` in a finite group `G`. -/
def centralizerFinset {G : Type*} [Group G] [Fintype G] [DecidableEq G] (c : G) : Finset G :=
  Finset.univ.filter (fun g : G => g * c = c * g)

/-- Exact finite orbit-centralizer identity `|Conj(c)| * |C_G(c)| = |G|`. -/
theorem conjClassFinset_card_mul_centralizerFinset_card {G : Type*} [Group G] [Fintype G]
    [DecidableEq G] (c : G) :
    (conjClassFinset c).card * (centralizerFinset c).card = Fintype.card G := by
  have hpart :
      Fintype.card G =
        ∑ y ∈ conjClassFinset c,
          (Finset.univ.filter (fun g : G => g * c * g⁻¹ = y)).card := by
    simpa [conjClassFinset] using
      (Finset.card_eq_sum_card_image (fun g : G => g * c * g⁻¹) Finset.univ)
  have hfiber :
      ∀ y ∈ conjClassFinset c,
        (Finset.univ.filter (fun g : G => g * c * g⁻¹ = y)).card =
          (centralizerFinset c).card := by
    intro y hy
    obtain ⟨g₀, _, rfl⟩ := Finset.mem_image.mp hy
    symm
    refine Finset.card_bij (fun z _ => g₀ * z)
      (fun z hz => ?_) (fun _ _ _ _ h => mul_left_cancel h) (fun g hg => ?_)
    · rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      have hzc : z * c = c * z := (Finset.mem_filter.mp hz).2
      have hzc' : z * c * z⁻¹ = c := mul_inv_eq_iff_eq_mul.mpr hzc
      calc (g₀ * z) * c * (g₀ * z)⁻¹
          = g₀ * (z * c * z⁻¹) * g₀⁻¹ := by group
        _ = g₀ * c * g₀⁻¹ := by rw [hzc']
    · refine ⟨g₀⁻¹ * g, ?_, by rw [← mul_assoc, mul_inv_cancel, one_mul]⟩
      rw [centralizerFinset, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      have hgy : g * c * g⁻¹ = g₀ * c * g₀⁻¹ := (Finset.mem_filter.mp hg).2
      apply mul_inv_eq_iff_eq_mul.mp
      calc (g₀⁻¹ * g) * c * (g₀⁻¹ * g)⁻¹
          = g₀⁻¹ * (g * c * g⁻¹) * g₀ := by group
        _ = g₀⁻¹ * (g₀ * c * g₀⁻¹) * g₀ := by rw [hgy]
        _ = c := by group
  rw [hpart, Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul]

/-- **Centralizer-Size Bargmann–Fock Stirling Deficit Barrier (`rh-outline.tex` §8)**:
1. For any finite group `G` and `c ∈ G`, the doubled Bargmann–Fock conjugation-class density
   `2 * |Conj(c)| / |G|` equals `2 / |C_G(c)|`: it matches the leading `a log a` Stirling rate `1`
   iff `|C_G(c)| = 2` (as in `S₃` at `cS3`, where `|C_{S₃}(cS3)| = 2`), and suffers a strict
   deficit `1 - 2 * |Conj(c)| / |G| ≥ 1 / 2` whenever `4 ≤ |C_G(c)|`.
2. For **every** non-identity involution `c ∈ A₅`, `|Conj(c)| = 15`, `|C_{A₅}(c)| = 4`, and the
   leading-order Bargmann–Fock Stirling deficit is `1 - 2 * (15 / 60) = 1 / 2`. -/
theorem bargmann_fock_centralizer_stirling_deficit :
    (∀ {G : Type*} [Group G] [Fintype G] [DecidableEq G] (c : G),
      2 * ((conjClassFinset c).card : ℝ) / (Fintype.card G : ℝ) =
        2 / ((centralizerFinset c).card : ℝ) ∧
      (2 * ((conjClassFinset c).card : ℝ) / (Fintype.card G : ℝ) = 1 ↔
        (centralizerFinset c).card = 2) ∧
      (4 ≤ (centralizerFinset c).card →
        (1 : ℝ) / 2 ≤ 1 - 2 * ((conjClassFinset c).card : ℝ) / (Fintype.card G : ℝ))) ∧
    (centralizerFinset cS3).card = 2 ∧
    (∀ c : A5Group, c ≠ 1 → c * c = 1 →
      (conjClassFinset c).card = 15 ∧
      (centralizerFinset c).card = 4 ∧
      1 - 2 * ((conjClassFinset c).card : ℝ) / (Fintype.card A5Group : ℝ) = (1 : ℝ) / 2) := by
  refine ⟨?_, by decide, ?_⟩
  · intro G _ _ _ c
    have hcent_pos : 1 ≤ (centralizerFinset c).card :=
      Finset.card_pos.mpr ⟨1, by simp [centralizerFinset]⟩
    have hG_pos : 0 < Fintype.card G := Fintype.card_pos_iff.mpr ⟨1⟩
    have hcent_ne : ((centralizerFinset c).card : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (by omega)
    have hG_ne : (Fintype.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hG_pos.ne'
    have horbit : ((conjClassFinset c).card : ℝ) * ((centralizerFinset c).card : ℝ) =
        (Fintype.card G : ℝ) := by
      exact_mod_cast conjClassFinset_card_mul_centralizerFinset_card c
    have hratio :
        2 * ((conjClassFinset c).card : ℝ) / (Fintype.card G : ℝ) =
          2 / ((centralizerFinset c).card : ℝ) := by
      rw [div_eq_div_iff hG_ne hcent_ne, ← horbit]
      ring
    refine ⟨hratio, ?_, ?_⟩
    · rw [hratio, div_eq_iff hcent_ne, one_mul]
      exact ⟨fun h => by exact_mod_cast h.symm, fun h => by rw [h]; norm_num⟩
    · intro h4
      rw [hratio]
      have h4r : (4 : ℝ) ≤ ((centralizerFinset c).card : ℝ) := by exact_mod_cast h4
      have hdiv_le : 2 / ((centralizerFinset c).card : ℝ) ≤ (1 : ℝ) / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith
      linarith
  · intro c hc_ne hc_sq
    obtain ⟨p₀, hp₀⟩ := a5_involution_eq_a5ConjParam hc_ne hc_sq
    let u₀ : A5Group := s5A5 ^ p₀.1.val * s3A5 ^ p₀.2.val
    have hcu₀ : c = u₀ * c0A5 * u₀⁻¹ := hp₀
    have hconj_eq :
        conjClassFinset c = (Finset.univ : Finset (Fin 5 × Fin 3)).image a5ConjParam := by
      ext y
      constructor
      · intro hy
        obtain ⟨g, _, rfl⟩ := Finset.mem_image.mp hy
        have hy_ne : g * c * g⁻¹ ≠ 1 := by
          intro h1
          have h2 : c = g⁻¹ * (g * c * g⁻¹) * g := by group
          rw [h1, mul_one, inv_mul_cancel] at h2
          exact hc_ne h2
        have hy_sq : (g * c * g⁻¹) * (g * c * g⁻¹) = 1 := by
          calc (g * c * g⁻¹) * (g * c * g⁻¹)
              = g * (c * c) * g⁻¹ := by group
            _ = 1 := by rw [hc_sq, mul_one, mul_inv_cancel]
        obtain ⟨p, hp⟩ := a5_involution_eq_a5ConjParam hy_ne hy_sq
        exact Finset.mem_image.mpr ⟨p, Finset.mem_univ _, hp.symm⟩
      · intro hy
        obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hy
        refine Finset.mem_image.mpr ⟨(s5A5 ^ p.1.val * s3A5 ^ p.2.val) * u₀⁻¹, Finset.mem_univ _, ?_⟩
        rw [hcu₀]
        unfold a5ConjParam
        group
    have h15 : (conjClassFinset c).card = 15 := by
      rw [hconj_eq, Finset.card_image_of_injective _ a5ConjParam_injective,
        Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    have horb := conjClassFinset_card_mul_centralizerFinset_card c
    rw [h15, a5Group_card] at horb
    have h4 : (centralizerFinset c).card = 4 := by omega
    refine ⟨h15, h4, ?_⟩
    rw [h15, a5Group_card]
    norm_num

end TruthMines.ErhCmTwoScaleAndNonCmBarriers
