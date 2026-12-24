module

public import TruthMines.Core.NumberTheory.Automorphic.Whittaker.MirabolicRealization

/-!
# A normalized compact Whittaker test on an actual local GL

The integral subgroup gives a compact test which is one at the identity.
It can be realized in any two smooth representations with nonzero
Whittaker functionals for the same standard character, including
ramified representations.
-/

@[expose] public section

namespace TruthMines.Core.NumberTheory.Automorphic.Whittaker

open NumberField Matrix Topology
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Arith

section CosetFunction

variable {G H : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Group H]

/-- The covariant compact test carried by the left-subgroup saturation of
an open subgroup. The test is normalized to one on that subgroup. -/
theorem exists_normalized_covariant_coset_function
    (φ : H →* G) (χ : H →* ℂˣ) (S : Subgroup G) (ho : IsOpen (S : Set G))
    (hχ : ∀ h, φ h ∈ S → χ h = 1) :
    ∃ f : G → ℂ, IsLocallyConstant f ∧
      (∀ h g, f (φ h * g) = (χ h).val * f g) ∧
      (∀ g, f g ≠ 0 → ∃ h : H, ∃ k ∈ S, g = φ h * k) ∧ (∀ k ∈ S, f k = 1) := by
  classical
  let f : G → ℂ := fun g =>
    if h : ∃ a : H, (φ a)⁻¹ * g ∈ S then (χ h.choose).val else 0
  have hfactor (a : H) (k : G) (hk : k ∈ S) : f (φ a * k) = (χ a).val := by
    have he : ∃ b : H, (φ b)⁻¹ * (φ a * k) ∈ S :=
      ⟨a, by simpa only [inv_mul_cancel_left] using hk⟩
    unfold f
    rw [dite_eq_left he]
    apply congrArg Units.val
    have hs : φ (he.choose⁻¹ * a) ∈ S := by
      have hm := S.mul_mem he.choose_spec (S.inv_mem hk)
      rw [map_mul, map_inv]
      simpa only [mul_assoc, mul_inv_cancel, mul_one] using hm
    calc
      χ he.choose = χ he.choose * χ (he.choose⁻¹ * a) := by rw [hχ _ hs, mul_one]
      _ = χ a := by rw [← map_mul, mul_inv_cancel_left]
  have hright (g k : G) (hk : k ∈ S) : f (g * k) = f g := by
    by_cases h : ∃ a : H, (φ a)⁻¹ * g ∈ S
    · obtain ⟨a, ha⟩ := h
      have he : g = φ a * ((φ a)⁻¹ * g) := by simp
      calc
        f (g * k) = f (φ a * (((φ a)⁻¹ * g) * k)) := by
          rw [← mul_assoc, mul_inv_cancel_left]
        _ = (χ a).val := hfactor a _ (S.mul_mem ha hk)
        _ = f g := (hfactor a _ ha).symm.trans (congrArg f he).symm
    · have hn : ¬ ∃ a : H, (φ a)⁻¹ * (g * k) ∈ S := by
        rintro ⟨a, ha⟩
        apply h
        refine ⟨a, ?_⟩
        simpa only [mul_assoc, mul_inv_cancel, mul_one] using S.mul_mem ha (S.inv_mem hk)
      simp [f, h, hn]
  refine ⟨f, ?_, ?_, ?_, ?_⟩
  · apply (IsLocallyConstant.iff_isOpen_fiber_apply).2
    intro g
    apply isOpen_iff_mem_nhds.2
    intro x hx
    have ht : {a | x⁻¹ * a ∈ S} ∈ 𝓝 x :=
      (ho.preimage (continuous_const.mul continuous_id)).mem_nhds (by simp)
    refine Filter.mem_of_superset ht fun a ha => ?_
    change f x = f g at hx
    change f a = f g
    have he := hright x (x⁻¹ * a) ha
    rw [mul_inv_cancel_left] at he
    exact he.trans hx
  · intro u g
    by_cases h : ∃ a : H, (φ a)⁻¹ * g ∈ S
    · obtain ⟨a, ha⟩ := h
      have he : g = φ a * ((φ a)⁻¹ * g) := by simp
      calc
        f (φ u * g) = f (φ (u * a) * ((φ a)⁻¹ * g)) := by
          rw [map_mul, mul_assoc, mul_inv_cancel_left]
        _ = (χ (u * a)).val := hfactor (u * a) _ ha
        _ = (χ u).val * f g := by
          have hg : (χ a).val = f g := (hfactor a _ ha).symm.trans (congrArg f he).symm
          rw [map_mul, Units.val_mul, hg]
    · have hn : ¬ ∃ a : H, (φ a)⁻¹ * (φ u * g) ∈ S := by
        rintro ⟨a, ha⟩
        apply h
        exact ⟨u⁻¹ * a, by simpa only [map_mul, map_inv, _root_.mul_inv_rev,
          inv_inv, mul_assoc] using ha⟩
      simp [f, h, hn]
  · intro g hg
    have he : ∃ a : H, (φ a)⁻¹ * g ∈ S := by
      by_contra h
      exact hg (by simp [f, h])
    obtain ⟨a, ha⟩ := he
    exact ⟨a, (φ a)⁻¹ * g, ha, by simp⟩
  · intro k hk
    simpa only [map_one, one_mul, Units.val_one] using hfactor 1 k hk

/-- The identity-normalized form of the covariant compact coset test. -/
theorem exists_compact_covariant_coset_function
    (φ : H →* G) (χ : H →* ℂˣ) (S : Subgroup G) (ho : IsOpen (S : Set G))
    (hχ : ∀ h, φ h ∈ S → χ h = 1) :
    ∃ f : G → ℂ, IsLocallyConstant f ∧
      (∀ h g, f (φ h * g) = (χ h).val * f g) ∧
      (∀ g, f g ≠ 0 → ∃ h : H, ∃ k ∈ S, g = φ h * k) ∧ f 1 = 1 := by
  obtain ⟨f, hloc, hcov, hsupp, hS⟩ :=
    exists_normalized_covariant_coset_function φ χ S ho hχ
  exact ⟨f, hloc, hcov, hsupp, hS 1 S.one_mem⟩

end CosetFunction

variable {K : Type*} [Field K] [NumberField K] (v : FinPlace K) {n : ℕ}

local notation "Fv" => Place.Completion (Place.fin v)
local notation "Ov" => Place.subring (Place.fin v)

theorem upperUnipotentWhittakerCharacter_integral (u : Gn.N n Fv)
    (hu : u.val ∈ finitePlaceIntegralSubgroup n v) :
    upperUnipotentWhittakerCharacter v n u = 1 := by
  apply Units.ext
  change (upperUnipotentWhittakerCharacter v n u).val = 1
  rw [upperUnipotentWhittakerCharacter_apply]
  apply Place.psi_fin_eq_one
  apply (Place.mem_subring_fin v _).1
  have hu' : u.val ∈ (GeneralLinearGroup.map ((Place.fin v).subring).subtype).range := hu
  obtain ⟨g, hg⟩ := hu'
  unfold globalSimpleRootSum
  refine ((Place.fin v).subring).sum_mem (fun i _ => ?_)
  rw [← hg]
  exact (g.val ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩).prop

/-- A real compact Whittaker test, nonzero at the identity, for each
existing arithmetic finite place and every rank. -/
theorem exists_mirabolicCompactTest_at_identity (n : ℕ) :
    ∃ f : Gn n Fv → ℂ, IsMirabolicCompactTest v f ∧ f 1 = 1 := by
  obtain ⟨f, hloc, hcov, hcover, h1⟩ :=
    exists_compact_covariant_coset_function (Gn.N n Fv).subtype
      (upperUnipotentWhittakerCharacter v n) (finitePlaceIntegralSubgroup n v)
      (finitePlaceIntegralSubgroup_isOpen n v)
      (fun u hu => upperUnipotentWhittakerCharacter_integral v u hu)
  exact ⟨f, ⟨hloc, hcov, (finitePlaceIntegralSubgroup n v : Set (Gn n Fv)),
    finitePlaceIntegralSubgroup_isCompact n v, hcover⟩, h1⟩


/-- At each finite place, two genuine smooth local GL representations
with the same nonzero Whittaker character have a common compact
Levi-coordinate test of value one at the identity. -/
theorem exists_shared_compact_whittaker_test
    {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (ρ : Representation ℂ (FinitePlaceGL (n + 1) v) V) (hρ : IsSmooth ρ)
    (τ : Representation ℂ (FinitePlaceGL (n + 1) v) W) (hτ : IsSmooth τ)
    (l : V →ₗ[ℂ] ℂ) (hl : l ≠ 0) (m : W →ₗ[ℂ] ℂ) (hm : m ≠ 0)
    (hcovl : ∀ (u : Gn.N (n + 1) Fv) w, l (ρ u.val w) =
      (upperUnipotentWhittakerCharacter v (n + 1) u).val * l w)
    (hcovm : ∀ (u : Gn.N (n + 1) Fv) w, m (τ u.val w) =
      (upperUnipotentWhittakerCharacter v (n + 1) u).val * m w) :
    ∃ f : Gn n Fv → ℂ, IsMirabolicCompactTest v f ∧ f 1 = 1 ∧
      ∃ w z,
        (∀ A : Gn n Fv, l (ρ (mirabolicLevi n Fv A).val w) = f A ∧
          m (τ (mirabolicLevi n Fv A).val z) = f A) ∧
        (∀ p : mirabolicSubgroup (n + 1) Fv, l (ρ p.val w) = m (τ p.val z)) := by
  obtain ⟨f, hf, h1⟩ := exists_mirabolicCompactTest_at_identity v n
  obtain ⟨w, hw⟩ := exists_compact_whittaker_test v ρ hρ l hl hcovl f hf
  obtain ⟨z, hz⟩ := exists_compact_whittaker_test v τ hτ m hm hcovm f hf
  have hlef (u : Gn.N (n + 1) Fv) (p : mirabolicSubgroup (n + 1) Fv) :
      l (ρ (mirabolicUnipotentInclusion n Fv u * p).val w) =
        (upperUnipotentWhittakerCharacter v (n + 1) u).val * l (ρ p.val w) := by
    change l (ρ (u.val * p.val) w) = _
    rw [map_mul, Module.End.mul_apply, hcovl]
  have hri (u : Gn.N (n + 1) Fv) (p : mirabolicSubgroup (n + 1) Fv) :
      m (τ (mirabolicUnipotentInclusion n Fv u * p).val z) =
        (upperUnipotentWhittakerCharacter v (n + 1) u).val * m (τ p.val z) := by
    change m (τ (u.val * p.val) z) = _
    rw [map_mul, Module.End.mul_apply, hcovm]
  have he := eq_of_mirabolic_covariant_eq_levi (upperUnipotentWhittakerCharacter v (n + 1))
    (f := fun p => l (ρ p.val w)) (g := fun p => m (τ p.val z))
    hlef hri (fun A => (hw A).trans (hz A).symm)
  exact ⟨f, hf, h1, w, z, fun A => ⟨hw A, hz A⟩, congrFun he⟩

end TruthMines.Core.NumberTheory.Automorphic.Whittaker
