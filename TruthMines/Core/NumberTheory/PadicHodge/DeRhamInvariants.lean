module

public import TruthMines.Core.NumberTheory.PadicHodge.AlgebraicSection
public import TruthMines.Core.NumberTheory.PadicHodge.TateInvariants

/-!
# The Galois invariants of `B_dR`

Let `K` be a finite extension of `ℚ_p` in `ℚ̄_p`. The absolute Galois group of `ℚ_p` acts on the
field `B_dR`, and the elements fixed by `Gal(ℚ̄_p/K)` are those of `K`, embedded in `B_dR` through
`ℚ̄_p → B_dR⁺` (`forall_smul_eq_iff_mem_image_algebraicSection`).

Let `x ≠ 0` be fixed. Write `x = t ^ n u` with a unit `u` of `B_dR⁺` and a uniformizer `t` with
`g t = χ(g) t`. Then `g θ(u) = χ(g) ^ (-n) θ(u)`, and `θ(u) ≠ 0`. By Tate's theorem `n = 0`, and
by the Ax–Sen–Tate theorem `a = θ(u)` is in `K`. So every nonzero fixed element is a unit of
`B_dR⁺` (`exists_unit_of_forall_smul_eq`). The fixed element `x - a` is in the kernel of `θ`,
hence it is `0`.

## Reference

* J.-M. Fontaine, *Le corps des périodes p-adiques*, Astérisque 223 (1994), 59–101.
-/

@[expose] public section

namespace TruthMines.Core.NumberTheory.PadicHodge

open TruthMines.Core.NumberTheory.Arith.Local

section General

variable (p : ℕ) [Fact p.Prime] (C : Type*) [NormedField C] [IsUltrametricDist C]
  [NormedAlgebra ℚ_[p] C] [CompleteSpace C] [IsAlgClosed C]

local notation "B⁺" => BDeRhamPlus (integers C) p
local notation "B" => BDeRham (integers C) p

/-- `B_dR` is a field. -/
noncomputable instance fieldBDeRham : Field B := IsFractionRing.toField B⁺

variable {G : Type*} [Group G] [MulSemiringAction G (integers C)]

/-- A group acting on `𝒪` acts on `B_dR`. -/
noncomputable instance mulSemiringActionBDeRham : MulSemiringAction G B :=
  IsFractionRing.mulSemiringAction G B⁺ B

/-- The action on `B_dR` extends the action on `B_dR⁺`. -/
theorem smul_algebraMap_bDeRham (g : G) (x : B⁺) :
    g • algebraMap B⁺ B x = algebraMap B⁺ B (g • x) :=
  IsFractionRing.ringEquivOfRingEquiv_algebraMap _ x

end General

section PadicComplex

open scoped TruthMines.Core.NumberTheory.Arith.Local

variable {p : ℕ} [Fact p.Prime] (K : IntermediateField ℚ_[p] (Qpbar p)) [FiniteDimensional ℚ_[p] K]

local notation "B⁺" => BDeRhamPlus (integers ℂ_[p]) p
local notation "B" => BDeRham (integers ℂ_[p]) p

/-- A nonzero element of `B_dR` fixed by `Gal(ℚ̄_p/K)` is a unit of `B_dR⁺`, and its image under `θ`
is in `K`. -/
theorem exists_unit_of_forall_smul_eq {x : B} (hx0 : x ≠ 0)
    (hx : ∀ g ∈ K.fixingSubgroup, g • x = x) :
    ∃ u : B⁺ˣ, x = algebraMap B⁺ B u ∧
      thetaDeRham (integers ℂ_[p]) p ℂ_[p] u ∈ Set.range (algebraMap K ℂ_[p]) := by
  obtain ⟨t, ht, htg⟩ := exists_irreducible_smul_eq_cyc_mul p
  obtain ⟨n, u, hu⟩ := IsDiscreteValuationRing.exists_units_eq_smul_zpow_of_irreducible
    (K := B) ht hx0
  rw [Units.smul_def, Algebra.smul_def] at hu
  have hinj : Function.Injective (algebraMap B⁺ B) := IsFractionRing.injective B⁺ B
  have ht0 : algebraMap B⁺ B t ≠ 0 := (map_ne_zero_iff _ hinj).2 ht.ne_zero
  let ι : ℚ_[p] →+* B := (algebraMap B⁺ B).comp (algebraMap ℚ_[p] B⁺)
  -- compare the unit parts of `g x` and `x`, and apply `θ`
  have key (g : GQp p) (hg : g ∈ K.fixingSubgroup) :
      g • thetaDeRham (integers ℂ_[p]) p ℂ_[p] u =
        algebraMap ℚ_[p] ℂ_[p] (((cyc p g : ℤ_[p]) : ℚ_[p]) ^ (-n)) *
          thetaDeRham (integers ℂ_[p]) p ℂ_[p] u := by
    set c : ℚ_[p] := ((cyc p g : ℤ_[p]) : ℚ_[p]) with hc
    have hc0 : c ≠ 0 := by
      rw [← norm_ne_zero_iff, hc, ← PadicInt.norm_def, PadicInt.norm_units]
      exact one_ne_zero
    have h1 : g • x = algebraMap B⁺ B (g • (u : B⁺)) * (ι c * algebraMap B⁺ B t) ^ n := by
      have h2 : g • (algebraMap B⁺ B t ^ n) = (g • algebraMap B⁺ B t) ^ n :=
        map_zpow₀ (MulSemiringAction.toRingHom (GQp p) B g) _ n
      rw [hu, smul_mul', h2, smul_algebraMap_bDeRham, smul_algebraMap_bDeRham, htg, map_mul]
      rfl
    have h3 : algebraMap B⁺ B (g • (u : B⁺)) * ι (c ^ n) = algebraMap B⁺ B u := by
      have h4 := h1.symm.trans ((hx g hg).trans hu)
      rw [mul_zpow, ← mul_assoc] at h4
      rw [map_zpow₀]
      exact mul_right_cancel₀ (zpow_ne_zero n ht0) h4
    have h5 : g • (u : B⁺) * algebraMap ℚ_[p] B⁺ (c ^ n) = u := hinj (by rw [map_mul]; exact h3)
    have h6 := congrArg (thetaDeRham (integers ℂ_[p]) p ℂ_[p]) h5
    rw [map_mul, thetaDeRham_smul_cp, thetaDeRham_algebraMap_padic] at h6
    have h7 : algebraMap ℚ_[p] ℂ_[p] (c ^ n) * algebraMap ℚ_[p] ℂ_[p] (c ^ (-n)) = 1 := by
      rw [← map_mul, ← zpow_add₀ hc0, add_neg_cancel, zpow_zero, map_one]
    conv_rhs => rw [← h6]
    rw [mul_comm, mul_assoc, h7, mul_one]
  have hθu : thetaDeRham (integers ℂ_[p]) p ℂ_[p] u ≠ 0 := (u.isUnit.map _).ne_zero
  have hn : n = 0 := by
    by_contra hn
    exact hθu (eq_zero_of_forall_mem_fixingSubgroup_smul_eq K (neg_ne_zero.2 hn) key)
  subst hn
  refine ⟨u, by rw [hu, zpow_zero, mul_one], (mem_range_algebraMap_iff K).2 fun g hg => ?_⟩
  rw [key g hg, neg_zero, zpow_zero, map_one, one_mul]

/-- **Fontaine's theorem `B_dR^{G_K} = K`.** Let `K` be finite over `ℚ_p`. The elements of `B_dR`
fixed by `Gal(ℚ̄_p/K)` are the images of those of `K` under the embedding `ℚ̄_p → B_dR⁺ → B_dR`. -/
theorem forall_smul_eq_iff_mem_image_algebraicSection {x : B} :
    (∀ g ∈ K.fixingSubgroup, g • x = x) ↔
      ∃ a : K, algebraMap B⁺ B (algebraicSection p a) = x := by
  constructor
  · intro hx
    rcases eq_or_ne x 0 with rfl | hx0
    · exact ⟨0, by simp⟩
    obtain ⟨u, hu, a, ha⟩ := exists_unit_of_forall_smul_eq K hx0 hx
    refine ⟨a, ?_⟩
    by_contra hne
    -- otherwise `x - a` is a unit of `B_dR⁺` in the kernel of `θ`
    obtain ⟨v, hv, -⟩ := exists_unit_of_forall_smul_eq K (x := x - algebraMap B⁺ B
      (algebraicSection p a)) (sub_ne_zero.2 (Ne.symm hne)) fun g hg => by
        have hga : g (a : Qpbar p) = a := hg a
        rw [smul_sub, hx g hg, smul_algebraMap_bDeRham, smul_algebraicSection, hga]
    have h1 : (u : B⁺) - algebraicSection p a = v :=
      IsFractionRing.injective B⁺ B (by rw [map_sub, ← hu, hv])
    have h2 := congrArg (thetaDeRham (integers ℂ_[p]) p ℂ_[p]) h1
    rw [map_sub, thetaDeRham_algebraicSection, ← ha] at h2
    exact (v.isUnit.map (thetaDeRham (integers ℂ_[p]) p ℂ_[p])).ne_zero (h2.symm.trans (sub_self _))
  · rintro ⟨a, rfl⟩ g hg
    have hga : g (a : Qpbar p) = a := hg a
    rw [smul_algebraMap_bDeRham, smul_algebraicSection, hga]

end PadicComplex

end TruthMines.Core.NumberTheory.PadicHodge
