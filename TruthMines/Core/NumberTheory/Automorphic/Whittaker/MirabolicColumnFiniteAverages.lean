module

public import TruthMines.Core.NumberTheory.Automorphic.Whittaker.MirabolicColumnLattice

/-!
# Detection by the finite character cuts of a compact column

Finite row-character sums separate the column classes outside a smaller
lattice. This gives a nonzero scalar multiple of a vector fixed by that
lattice, without assuming a cardinality formula for the dual quotients.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace TruthMines.Core.NumberTheory.Automorphic.Whittaker

open Finset NumberField Representation
open TruthMines.Core.NumberTheory.Arith

private theorem inv_character_sum_of_exists_ne_one {R : Type*} [Group R] [Fintype R]
    (η : R →* ℂˣ) (hη : ∃ r : R, η r ≠ 1) :
    (∑ r : R, ((η r)⁻¹ : ℂˣ).val) = 0 := by
  let _ : Fintype (Additive R) := inferInstanceAs (Fintype R)
  let φ : AddChar (Additive R) ℂ :=
    AddChar.toMonoidHomEquiv.symm ((Units.coeHom ℂ).comp η⁻¹)
  have hφ : φ ≠ 0 := by
    intro h
    obtain ⟨r, hr⟩ := hη
    have he := DFunLike.congr_fun h (Additive.ofMul r)
    change ((η r)⁻¹ : ℂˣ).val = 1 at he
    exact hr (inv_eq_one.mp (Units.ext he))
  have hsum := AddChar.sum_eq_zero_iff_ne_zero.mpr hφ
  change (∑ r : R, ((η r)⁻¹ : ℂˣ).val) = 0 at hsum
  exact hsum

variable {K : Type*} [Field K] [NumberField K] (v : FinPlace K) {m : ℕ}
  {V : Type*} [AddCommGroup V] [Module ℂ V]

local notation "Fv" => Place.Completion (Place.fin v)
local notation "Col" => Multiplicative (Fin m → Fv)

/-- If every compact character cut of a column-lattice-fixed vector is zero,
the vector is zero. The character index ranges over the actual annihilator
of the smaller lattice. -/
theorem mirabolicColumnAverages_detect
    {c0 c : Fv} (hc0 : c0 ≠ 0) (hc : c ≠ 0)
    (J : Subgroup (mirabolicScaledColumnLattice v m c)) [J.Normal]
    [Fintype ((mirabolicScaledColumnLattice v m c) ⧸ J)]
    (s : (mirabolicScaledColumnLattice v m c) ⧸ J → mirabolicScaledColumnLattice v m c)
    (hs : Function.RightInverse s (QuotientGroup.mk' J))
    (hJ : ∀ j : J, j.val.val ∈ mirabolicScaledColumnLattice v m c0)
    (σ : Representation ℂ Col V) (x : V)
    (hfix : ∀ b ∈ mirabolicScaledColumnLattice v m c0, σ b x = x)
    (hzero : ∀ r : mirabolicColumnAnnihilator v (mirabolicScaledColumnLattice v m c0),
      CompactAveraging.averageAlong
        (SmoothAveraging.inverseCharacterTwist (mirabolicColumnPairing v m r.val) σ)
        ((mirabolicScaledColumnLattice v m c).subtype ∘ s) x = 0) :
    x = 0 := by
  classical
  let L := mirabolicScaledColumnLattice v m c
  let L0 := mirabolicScaledColumnLattice v m c0
  let B := mirabolicColumnAnnihilator v L0
  let D : Subgroup B := (mirabolicColumnAnnihilator v L).comap B.subtype
  let A := L ⧸ J
  let R := B ⧸ D
  let _ : CompactSpace B :=
    isCompact_iff_compactSpace.mp (isCompact_mirabolicColumnAnnihilator_lattice v c0 hc0)
  have hD : IsOpen (D : Set B) :=
    (isOpen_mirabolicColumnAnnihilator_lattice v c hc).preimage continuous_subtype_val
  let _ : Finite R := D.quotient_finite_of_isOpen hD
  let _ : Fintype R := Fintype.ofFinite _
  let _ : Fintype A := inferInstanceAs (Fintype ((mirabolicScaledColumnLattice v m c) ⧸ J))
  obtain ⟨t, ht⟩ := (QuotientGroup.mk'_surjective D).hasRightInverse
  let β₀ (b : L) : B →* ℂˣ := (mirabolicColumnPairing v m b.val).comp B.subtype
  have hβker (b : L) : D ≤ (β₀ b).ker := by
    intro r hr
    change mirabolicColumnPairing v m b.val r.val = 1
    rw [mirabolicColumnPairing_comm]
    have hv : ∀ y : L, mirabolicColumnPairing v m r.val y.val = 1 := hr
    exact hv b
  let β (b : L) : R →* ℂˣ := QuotientGroup.lift D (β₀ b) (hβker b)
  have hβmk (b : L) (r : B) :
      β b (QuotientGroup.mk' D r) = mirabolicColumnPairing v m r.val b.val := by
    change QuotientGroup.lift D (β₀ b) (hβker b) (QuotientGroup.mk' D r) = _
    exact (QuotientGroup.lift_mk' D (hβker b) r).trans (mirabolicColumnPairing_comm v b.val r.val)
  have hβ (b : L) (r : R) : β b r = mirabolicColumnPairing v m (t r).val b.val :=
    (congrArg (β b) (ht r).symm).trans (hβmk b (t r))
  have hkeep (b : L) : (∀ r : R, β b r = 1) ↔ b.val ∈ L0 := by
    constructor
    · intro he
      have hb : b.val ∈ mirabolicColumnAnnihilator v B := by
        change ∀ r : B, mirabolicColumnPairing v m b.val r.val = 1
        intro r
        rw [mirabolicColumnPairing_comm]
        exact (hβmk b r).symm.trans (he _)
      change b.val ∈ mirabolicColumnAnnihilator v
        (mirabolicColumnAnnihilator v (mirabolicScaledColumnLattice v m c0)) at hb
      rw [mirabolicColumnAnnihilator_lattice_involutive v c0 hc0] at hb
      exact hb
    · intro hb r
      rw [hβ]
      exact (t r).prop ⟨b.val, hb⟩
  have hcardA : (Fintype.card A : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hrow (r : R) :
      (∑ a : A, ((β (s a) r)⁻¹ : ℂˣ).val • σ (s a).val x) = 0 := by
    have h := hzero (t r)
    rw [CompactAveraging.averageAlong_apply] at h
    have he :
        (Fintype.card A : ℂ)⁻¹ •
          (∑ a : A, ((β (s a) r)⁻¹ : ℂˣ).val • σ (s a).val x) = 0 := by
      simpa only [A, L, hβ, SmoothAveraging.inverseCharacterTwist_apply, Function.comp_apply,
        Subgroup.subtype_apply] using h
    exact (smul_eq_zero.mp he).resolve_left (inv_ne_zero hcardA)
  have hsum :
      (∑ a : A, ∑ r : R, ((β (s a) r)⁻¹ : ℂˣ).val • σ (s a).val x) = 0 := by
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun r _ => hrow r
  let good : Finset A := Finset.univ.filter fun a => (s a).val ∈ L0
  have hGood : good.Nonempty := by
    refine ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    exact hJ ⟨s 1, (QuotientGroup.eq_one_iff _).mp (hs 1)⟩
  have hresult :
      (∑ a : A, ∑ r : R, ((β (s a) r)⁻¹ : ℂˣ).val • σ (s a).val x) =
        ∑ a ∈ good, (Fintype.card R : ℂ) • x := by
    calc
      _ = ∑ a : A, (∑ r : R, ((β (s a) r)⁻¹ : ℂˣ).val) • σ (s a).val x := by
        apply Finset.sum_congr rfl
        intro a _
        rw [Finset.sum_smul]
      _ = ∑ a : A, if (s a).val ∈ L0 then (Fintype.card R : ℂ) • x else 0 := by
        apply Finset.sum_congr rfl
        intro a _
        by_cases ha : (s a).val ∈ L0
        · have htriv := (hkeep (s a)).2 ha
          simp [htriv, hfix _ ha, ha]
        · have hnz : ∃ r, β (s a) r ≠ 1 := not_forall.mp fun hb => ha ((hkeep (s a)).1 hb)
          rw [inv_character_sum_of_exists_ne_one _ hnz]
          simp [ha]
      _ = _ := (Finset.sum_filter (s := Finset.univ) (fun a : A => (s a).val ∈ L0)
        (fun _ => (Fintype.card R : ℂ) • x)).symm
  rw [hresult, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul] at hsum
  exact (smul_eq_zero.mp hsum).resolve_left
    (mul_ne_zero (Nat.cast_ne_zero.mpr (ne_of_gt (Finset.card_pos.mpr hGood)))
      (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))

end TruthMines.Core.NumberTheory.Automorphic.Whittaker
