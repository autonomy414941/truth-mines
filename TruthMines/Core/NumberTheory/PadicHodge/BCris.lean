module

public import TruthMines.Core.NumberTheory.PadicHodge.CrystallinePeriod
public import TruthMines.Core.NumberTheory.PadicHodge.DeRhamInvariants

/-!
# The crystalline period ring `B_cris`

Let `C` be a complete, algebraically closed, ultrametric extension of `ℚ_p`, and let
`t = log [ε] ∈ A_cris`, for a generator `ε` of the Tate module of the group of roots of unity
(`tCris`). The ring `B_cris = A_cris[1/t]` is defined here as a subring of the field `B_dR`
(`BCris`).

* `isLocalizationAway_tCris`: `B_cris` is the localization of `A_cris` at the powers of `t`. It
  does not depend on the choice of `ε` (`mem_bCris_iff`).
* `isUnit_natCast_bCris`: `p` is invertible in `B_cris`, because `t ^ p` is divisible by `p` in
  `A_cris`. So `B_cris` contains `ℚ_p` (`algebraMap_padic_mem_bCris`).
* `frobeniusBCris`: the Frobenius endomorphism `φ` of `A_cris` extends to `B_cris`, because
  `φ(t) = p t`.
* For `C = ℂ_p` the absolute Galois group of `ℚ_p` acts on `B_cris` (`isInvariantSubring_bCris`),
  and the action commutes with `φ` (`frobeniusBCris_smul`).
* `forall_smul_eq_iff_bCris`: **the elements of `B_cris` fixed by the absolute Galois group of
  `ℚ_p` are those of `ℚ_p`**. For a finite extension `K` of `ℚ_p`, Fontaine proves that
  `B_cris^{G_K}` is the maximal unramified extension `K₀` of `ℚ_p` in `K`. This is not proved
  here.

## References

* J.-M. Fontaine, *Le corps des périodes p-adiques*, Astérisque 223 (1994), 59–101, 2.3.4.
* J.-M. Fontaine, *Représentations p-adiques semi-stables*, Astérisque 223 (1994), 113–184, 5.1.2.
-/

@[expose] public section

namespace TruthMines.Core.NumberTheory.PadicHodge

open Ideal WittVector IsLocalRing
open TruthMines.Core.NumberTheory.Arith.Local

section General

variable (p : ℕ) [Fact p.Prime] (C : Type*) [NormedField C] [IsUltrametricDist C]
  [NormedAlgebra ℚ_[p] C] [CompleteSpace C] [IsAlgClosed C]

local notation "W♭" => WittVector p (PreTilt (integers C) p)
local notation "B⁺" => BDeRhamPlus (integers C) p
local notation "B" => BDeRham (integers C) p
local notation "ι" => wittToBDeRhamPlus (integers C) p

/-- `A_cris` contains `ℤ_p`. -/
theorem algebraMap_padicInt_mem_aCris (a : ℤ_[p]) : algebraMap ℚ_[p] B⁺ a ∈ ACris p C := by
  rw [algebraMap_padicInt_bDeRhamPlus]
  exact algebraMap_mem_divPowCompletion _

/-- The element `t = log [ε]` of `A_cris`, for a generator `ε` of the Tate module. -/
noncomputable def tCris : ACris p C :=
  ⟨periodLog (exists_isTateGenerator p C).choose,
    periodLog_mem_aCris (exists_isTateGenerator p C).choose_spec.untilt_eq_one⟩

/-- The element `t` is a uniformizer of `B_dR⁺`. -/
theorem irreducible_tCris : Irreducible (tCris p C : B⁺) :=
  irreducible_periodLog (exists_isTateGenerator p C).choose_spec

/-- `φ(t) = p t`. -/
@[simp]
theorem frobeniusACris_tCris : frobeniusACris p C (tCris p C) = p * tCris p C :=
  frobeniusACris_periodLog (exists_isTateGenerator p C).choose_spec.untilt_eq_one

theorem algebraMap_tCris_ne_zero : algebraMap B⁺ B (tCris p C) ≠ 0 :=
  (map_ne_zero_iff _ (IsFractionRing.injective B⁺ B)).2 (irreducible_tCris p C).ne_zero

/-- Fontaine's ring `B_cris = A_cris[1/t]`, as a subring of `B_dR`. Its elements are the `x` with
`t ^ n x ∈ A_cris` for some `n`. -/
noncomputable def BCris : Subring B where
  carrier := {x | ∃ n : ℕ, ∃ y ∈ ACris p C, algebraMap B⁺ B (tCris p C) ^ n * x = algebraMap B⁺ B y}
  mul_mem' := by
    rintro x x' ⟨n, y, hy, hx⟩ ⟨n', y', hy', hx'⟩
    refine ⟨n + n', y * y', mul_mem hy hy', ?_⟩
    rw [map_mul, ← hx, ← hx']
    ring
  one_mem' := ⟨0, 1, one_mem _, by simp⟩
  add_mem' := by
    rintro x x' ⟨n, y, hy, hx⟩ ⟨n', y', hy', hx'⟩
    refine ⟨n + n', (tCris p C : B⁺) ^ n' * y + (tCris p C : B⁺) ^ n * y',
      add_mem (mul_mem (pow_mem (tCris p C).2 _) hy) (mul_mem (pow_mem (tCris p C).2 _) hy'), ?_⟩
    rw [map_add, map_mul, map_mul, map_pow, map_pow, ← hx, ← hx']
    ring
  zero_mem' := ⟨0, 0, zero_mem _, by simp⟩
  neg_mem' := by
    rintro x ⟨n, y, hy, hx⟩
    exact ⟨n, -y, neg_mem hy, by rw [map_neg, ← hx, mul_neg]⟩

variable {p C} in
/-- `B_cris` does not depend on the choice of `t`: any generator of the Tate module can be used. -/
theorem mem_bCris_iff {ε : PreTilt (integers C) p} (hε : IsTateGenerator ε) {x : B} :
    x ∈ BCris p C ↔ ∃ n : ℕ, ∃ y ∈ ACris p C,
      algebraMap B⁺ B (periodLog ε) ^ n * x = algebraMap B⁺ B y := by
  have h {ε ε' : PreTilt (integers C) p} (hε : IsTateGenerator ε) (hε' : ε'.untilt = 1) :
      (∃ n : ℕ, ∃ y ∈ ACris p C, algebraMap B⁺ B (periodLog ε) ^ n * x = algebraMap B⁺ B y) →
      ∃ n : ℕ, ∃ y ∈ ACris p C, algebraMap B⁺ B (periodLog ε') ^ n * x = algebraMap B⁺ B y := by
    rintro ⟨n, y, hy, hx⟩
    obtain ⟨a, ha⟩ := hε.exists_periodLog_eq hε'
    refine ⟨n, algebraMap ℚ_[p] B⁺ a ^ n * y,
      mul_mem (pow_mem (algebraMap_padicInt_mem_aCris p C a) n) hy, ?_⟩
    rw [ha, map_mul, mul_pow, mul_assoc, hx, map_mul, map_pow]
  have h0 := (exists_isTateGenerator p C).choose_spec
  exact ⟨h h0 hε.untilt_eq_one, h hε h0.untilt_eq_one⟩

variable {p C} in
theorem algebraMap_mem_bCris {x : B⁺} (hx : x ∈ ACris p C) : algebraMap B⁺ B x ∈ BCris p C :=
  ⟨0, x, hx, by simp⟩

/-- The inclusion `A_cris → B_cris`. -/
noncomputable instance algebraACrisBCris : Algebra (ACris p C) (BCris p C) :=
  RingHom.toAlgebra (((algebraMap B⁺ B).comp (ACris p C).subtype).codRestrict (BCris p C)
    fun x ↦ algebraMap_mem_bCris x.2)

/-- `B_cris` is the localization `A_cris[1/t]`. -/
instance isLocalizationAway_tCris : IsLocalization.Away (tCris p C) (BCris p C) := by
  have ht := algebraMap_tCris_ne_zero p C
  refine IsLocalization.Away.mk (R := ACris p C) (S := BCris p C) (tCris p C) ?_ ?_ ?_
  · refine IsUnit.of_mul_eq_one
      ⟨(algebraMap B⁺ B (tCris p C))⁻¹, 1, 1, one_mem _, by simp [ht]⟩ (Subtype.ext ?_)
    exact mul_inv_cancel₀ ht
  · rintro ⟨x, n, y, hy, hx⟩
    exact ⟨n, ⟨y, hy⟩, Subtype.ext ((mul_comm _ _).trans hx)⟩
  · intro x y hxy
    exact ⟨0, by rw [Subtype.ext (IsFractionRing.injective B⁺ B (congrArg Subtype.val hxy))]⟩

/-- `p` is invertible in `B_cris`, because `t ^ p = p! (t ^ p / p!)` in `A_cris`. -/
theorem isUnit_natCast_bCris : IsUnit (p : BCris p C) := by
  have hker : tCris p C ∈ RingHom.ker (thetaACris p C) := by
    rw [RingHom.mem_ker, ← Subtype.coe_inj, coe_thetaACris]
    exact mem_maximalIdeal_bDeRhamPlus_iff.1
      ((mem_maximalIdeal _).2 (irreducible_tCris p C).not_isUnit)
  have h1 := DividedPowers.factorial_mul_dpow_eq_pow (n := p) (dividedPowersACris p C) hker
  have h2 := (IsLocalization.Away.algebraMap_isUnit (S := BCris p C) (tCris p C)).pow p
  rw [← map_pow, ← h1, map_mul, map_natCast, ← Nat.mul_factorial_pred (NeZero.ne p),
    Nat.cast_mul, mul_assoc] at h2
  exact isUnit_of_mul_isUnit_left h2

/-- The Frobenius endomorphism `φ` of `B_cris`. It extends the one of `A_cris`, and `φ(t) = p t`. -/
noncomputable def frobeniusBCris : BCris p C →+* BCris p C :=
  IsLocalization.Away.lift (tCris p C)
    (g := (algebraMap (ACris p C) (BCris p C)).comp (frobeniusACris p C)) (by
      rw [RingHom.comp_apply, frobeniusACris_tCris, map_mul, map_natCast]
      exact (isUnit_natCast_bCris p C).mul (IsLocalization.Away.algebraMap_isUnit (tCris p C)))

@[simp]
theorem frobeniusBCris_algebraMap (x : ACris p C) :
    frobeniusBCris p C (algebraMap (ACris p C) (BCris p C) x) =
      algebraMap (ACris p C) (BCris p C) (frobeniusACris p C x) :=
  IsLocalization.Away.lift_eq _ _ x

end General

section Galois

open scoped TruthMines.Core.NumberTheory.Arith.Local

variable (p : ℕ) [Fact p.Prime]

local notation "B⁺" => BDeRhamPlus (integers ℂ_[p]) p
local notation "B" => BDeRham (integers ℂ_[p]) p

/-- `g t = χ(g) t` for the cyclotomic character `χ`. -/
theorem smul_tCris (g : GQp p) : g • (tCris p ℂ_[p] : B⁺) =
    algebraMap ℚ_[p] B⁺ (cyc p g : ℤ_[p]) * tCris p ℂ_[p] :=
  smul_periodLog g (exists_isTateGenerator p ℂ_[p]).choose_spec.untilt_eq_one

/-- `B_cris` is stable under the absolute Galois group of `ℚ_p`. -/
instance isInvariantSubring_bCris : IsInvariantSubring (GQp p) (BCris p ℂ_[p]) where
  smul_mem g x hx := by
    obtain ⟨n, y, hy, hxy⟩ := hx
    -- `g x = χ(g)⁻ⁿ g(y) / t ^ n`
    have h1 : algebraMap B⁺ B (algebraMap ℚ_[p] B⁺ (cyc p g : ℤ_[p])) ^ n *
        (algebraMap B⁺ B (tCris p ℂ_[p]) ^ n * g • x) = algebraMap B⁺ B (g • y) := by
      rw [← smul_algebraMap_bDeRham, ← hxy, smul_mul', smul_pow', smul_algebraMap_bDeRham,
        smul_tCris, map_mul, mul_pow, mul_assoc]
    have h2 : (algebraMap ℚ_[p] B⁺ ((cyc p g)⁻¹ : ℤ_[p]ˣ).1) *
        algebraMap ℚ_[p] B⁺ (cyc p g : ℤ_[p]) = 1 := by
      rw [← map_mul, ← PadicInt.coe_mul, Units.inv_mul, PadicInt.coe_one, map_one]
    refine ⟨n, (algebraMap ℚ_[p] B⁺ ((cyc p g)⁻¹ : ℤ_[p]ˣ).1) ^ n * g • y,
      mul_mem (pow_mem (algebraMap_padicInt_mem_aCris p ℂ_[p] _) n)
        (bDeRhamPlusMap_mem_aCris _ hy), ?_⟩
    rw [map_mul, ← h1, map_pow, ← mul_assoc, ← mul_pow, ← map_mul, h2, map_one, one_pow, one_mul]

variable {p}

@[simp]
theorem coe_smul_bCris (g : GQp p) (x : BCris p ℂ_[p]) :
    ((g • x : BCris p ℂ_[p]) : B) = g • (x : B) := rfl

/-- The Frobenius endomorphism of `B_cris` commutes with the action of the Galois group. -/
theorem frobeniusBCris_smul (g : GQp p) (x : BCris p ℂ_[p]) :
    frobeniusBCris p ℂ_[p] (g • x) = g • frobeniusBCris p ℂ_[p] x := by
  let γ : BCris p ℂ_[p] →+* BCris p ℂ_[p] := MulSemiringAction.toRingHom (GQp p) _ g
  have hγ (y : ACris p ℂ_[p]) : γ (algebraMap _ _ y) = algebraMap _ _ (g • y) :=
    Subtype.ext (smul_algebraMap_bDeRham p ℂ_[p] g (y : B⁺))
  have h : (frobeniusBCris p ℂ_[p]).comp γ = γ.comp (frobeniusBCris p ℂ_[p]) := by
    refine IsLocalization.ringHom_ext (Submonoid.powers (tCris p ℂ_[p])) (RingHom.ext fun y ↦ ?_)
    simp only [RingHom.comp_apply]
    rw [hγ, frobeniusBCris_algebraMap, frobeniusBCris_algebraMap, hγ, frobeniusACris_smul]
  exact RingHom.congr_fun h x

/-- `B_cris` contains `ℚ_p`. -/
theorem algebraMap_padic_mem_bCris (a : ℚ_[p]) :
    algebraMap B⁺ B (algebraMap ℚ_[p] B⁺ a) ∈ BCris p ℂ_[p] := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ‖a‖ (Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt)
  have hz : ‖(p : ℚ_[p]) ^ n * a‖ ≤ 1 := by
    rw [norm_mul, norm_pow, Padic.norm_p, inv_pow]
    exact inv_mul_le_one_of_le₀ hn.le (by positivity)
  obtain ⟨v, hv⟩ := (isUnit_natCast_bCris p ℂ_[p]).exists_right_inv
  have h : algebraMap B⁺ B (algebraMap ℚ_[p] B⁺ a) =
      (v : B) ^ n * algebraMap B⁺ B (algebraMap ℚ_[p] B⁺ (⟨_, hz⟩ : ℤ_[p])) := by
    have hv' : (p : B) * v = 1 := congrArg Subtype.val hv
    rw [map_mul, map_mul, map_pow, map_pow, map_natCast, map_natCast, ← mul_assoc, ← mul_pow,
      mul_comm (v : B), hv', one_pow, one_mul]
  rw [h]
  exact mul_mem (pow_mem v.2 n) (algebraMap_mem_bCris (algebraMap_padicInt_mem_aCris p ℂ_[p] _))

/-- **Invariants of `B_cris`** (Fontaine, 5.1.2, for `K = ℚ_p`). The elements of `B_cris` fixed by
the absolute Galois group of `ℚ_p` are those of `ℚ_p`. -/
theorem forall_smul_eq_iff_bCris {x : BCris p ℂ_[p]} :
    (∀ g : GQp p, g • x = x) ↔ ∃ a : ℚ_[p], algebraMap B⁺ B (algebraMap ℚ_[p] B⁺ a) = x := by
  have h := forall_smul_eq_iff_mem_image_algebraicSection (p := p) ⊥ (x := (x : B))
  constructor
  · intro hx
    obtain ⟨a, ha⟩ := h.1 fun g _ ↦ congrArg Subtype.val (hx g)
    obtain ⟨b, hb⟩ := IntermediateField.mem_bot.1 a.2
    exact ⟨b, by rw [← ha, ← hb, AlgHom.commutes]⟩
  · rintro ⟨a, ha⟩ g
    refine Subtype.ext (h.2 ⟨algebraMap ℚ_[p] _ a, ?_⟩ g ?_)
    · rw [← ha]
      exact congrArg _ ((algebraicSection p).commutes a)
    · rw [IntermediateField.fixingSubgroup_bot]
      exact Subgroup.mem_top g

end Galois

end TruthMines.Core.NumberTheory.PadicHodge
