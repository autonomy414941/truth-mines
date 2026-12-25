module

public import TruthMines.Core.NumberTheory.PadicHodge.Admissible
public import TruthMines.Core.NumberTheory.PadicHodge.DeRhamInvariants

/-!
# De Rham representations

Let `K` be a finite extension of `ℚ_p` in `ℚ̄_p`, with absolute Galois group `G_K = Gal(ℚ̄_p/K)`,
and let `V` be a finite-dimensional representation of `G_K` over `ℚ_p`. The field `B_dR` is
`(ℚ_p, G_K)`-regular, and `B_dR^{G_K} = K`. So `D_dR(V) = (B_dR ⊗ V)^{G_K}` (`deRhamModule`) is a
vector space over `K`, and `dim_K D_dR(V) ≤ dim V` (`finrank_deRhamModule_le`). The representation
is called de Rham if it is `B_dR`-admissible (`IsDeRham`), which means that there is equality
(`isDeRham_iff_finrank_eq`). The results of `Admissible.lean` on subrepresentations, quotients,
tensor products and duals apply.

If `G_K` acts on `V` through `χ ^ n`, for the cyclotomic character `χ` and an integer `n`, then
`V` is de Rham (`isDeRham_of_forall_apply_eq_cyc_zpow_smul`). For a line this is the Tate twist
`ℚ_p(n)`, and the fixed vector is `t ^ (-n) ⊗ e`, with the period `t` of `B_dR`.

Usually a `p`-adic representation of `G_K` is required to be continuous. Continuity is not used
here and is not part of the definition of `IsDeRham`.

## Reference

* J.-M. Fontaine, *Représentations p-adiques semi-stables*, Astérisque 223 (1994), 113–184.
-/

@[expose] public section

namespace TruthMines.Core.NumberTheory.PadicHodge

open Module TruthMines.Core.NumberTheory.Arith.Local
open scoped TensorProduct TruthMines.Core.NumberTheory.Arith.Local

variable {p : ℕ} [Fact p.Prime]

local notation "B⁺" => BDeRhamPlus (integers ℂ_[p]) p
local notation "B" => BDeRham (integers ℂ_[p]) p

/-- `B_dR` is a `ℚ̄_p`-algebra through the embedding `ℚ̄_p → B_dR⁺`. -/
noncomputable instance algebraQpbarBDeRham : Algebra (Qpbar p) B :=
  ((algebraMap B⁺ B).comp (algebraicSection p : Qpbar p →+* B⁺)).toAlgebra

/-- `B_dR` is a `ℚ_p`-algebra. -/
noncomputable instance algebraPadicBDeRham : Algebra ℚ_[p] B :=
  ((algebraMap B⁺ B).comp (algebraMap ℚ_[p] B⁺)).toAlgebra

instance isScalarTower_padic_qpbar_bDeRham : IsScalarTower ℚ_[p] (Qpbar p) B :=
  .of_algebraMap_eq fun a ↦ congrArg (algebraMap B⁺ B) ((algebraicSection p).commutes a).symm

/-- The absolute Galois group of `ℚ_p` acts on `B_dR` by `ℚ_p`-linear maps. -/
instance smulCommClass_gqp_padic_bDeRham : SMulCommClass (GQp p) ℚ_[p] B where
  smul_comm g a x := by
    have h : g • algebraMap ℚ_[p] B a = algebraMap ℚ_[p] B a :=
      (smul_algebraMap_bDeRham p ℂ_[p] g _).trans
        (congrArg (algebraMap B⁺ B) (smul_algebraMap_bDeRhamPlus g a))
    rw [Algebra.smul_def, smul_mul', h, ← Algebra.smul_def]

variable (K : IntermediateField ℚ_[p] (Qpbar p))

/-- The group `Gal(ℚ̄_p/K)` acts on `B_dR` by `K`-linear maps. -/
instance smulCommClass_fixingSubgroup_bDeRham : SMulCommClass K.fixingSubgroup K B where
  smul_comm g a x := by
    have hga : (g : GQp p) (a : Qpbar p) = a := g.2 a
    have h : g • algebraMap K B a = algebraMap K B a := by
      change (g : GQp p) • algebraMap B⁺ B (algebraicSection p a) = _
      rw [smul_algebraMap_bDeRham, smul_algebraicSection, hga]
      rfl
    rw [Algebra.smul_def, smul_mul', h, ← Algebra.smul_def]

variable [FiniteDimensional ℚ_[p] K]

/-- **`B_dR^{G_K} = K`** for `K` finite over `ℚ_p`, as an instance. -/
instance isInvariant_bDeRham : Algebra.IsInvariant K B K.fixingSubgroup where
  isInvariant _ hx := (forall_smul_eq_iff_mem_image_algebraicSection K).1 fun g hg ↦ hx ⟨g, hg⟩

variable {V : Type*} [AddCommGroup V] [Module ℚ_[p] V]
  (ρ : Representation ℚ_[p] K.fixingSubgroup V)

/-- Fontaine's `D_dR(V) = (B_dR ⊗ V)^{G_K}`, a vector space over `K`. -/
noncomputable abbrev deRhamModule : Submodule K (B ⊗[ℚ_[p]] V) := periodModule K B ρ

variable [FiniteDimensional ℚ_[p] V]

/-- For `K` finite over `ℚ_p`, `dim_K D_dR(V) ≤ dim V`. -/
theorem finrank_deRhamModule_le : finrank K (deRhamModule K ρ) ≤ finrank ℚ_[p] V :=
  finrank_periodModule_le ρ

/-- A finite-dimensional representation of `Gal(ℚ̄_p/K)` over `ℚ_p` is de Rham if it is
`B_dR`-admissible. -/
abbrev IsDeRham : Prop := IsAdmissible K B ρ

/-- A representation `V` is de Rham if and only if `dim_K D_dR(V) = dim V`. -/
theorem isDeRham_iff_finrank_eq :
    IsDeRham K ρ ↔ finrank K (deRhamModule K ρ) = finrank ℚ_[p] V :=
  isAdmissible_iff_finrank_eq ρ

/-- A representation on which `Gal(ℚ̄_p/K)` acts through an integral power of the cyclotomic
character is de Rham. In particular the Tate twists `ℚ_p(n)` are de Rham. -/
theorem isDeRham_of_forall_apply_eq_cyc_zpow_smul (n : ℤ)
    (h : ∀ g v, ρ g v = (((cyc p g : ℤ_[p]) : ℚ_[p]) ^ n) • v) : IsDeRham K ρ := by
  obtain ⟨t, ht, htg⟩ := exists_irreducible_smul_eq_cyc_mul p
  have ht0 : algebraMap B⁺ B t ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective B⁺ B)).2 ht.ne_zero
  set e := finBasis ℚ_[p] V
  refine isAdmissible_of_linearIndependent ρ
    (x := fun i ↦ (algebraMap B⁺ B t ^ (-n)) ⊗ₜ e i) (fun i g ↦ ?_) ?_ (Fintype.card_fin _)
  · set c : ℚ_[p] := ((cyc p g : ℤ_[p]) : ℚ_[p]) with hc
    have hc0 : c ≠ 0 := by
      rw [← norm_ne_zero_iff, hc, ← PadicInt.norm_def, PadicInt.norm_units]
      exact one_ne_zero
    have h1 : g • algebraMap B⁺ B t = algebraMap ℚ_[p] B c * algebraMap B⁺ B t :=
      (smul_algebraMap_bDeRham p ℂ_[p] (g : GQp p) t).trans (by rw [htg, map_mul]; rfl)
    have h2 : g • (algebraMap B⁺ B t ^ (-n)) = (g • algebraMap B⁺ B t) ^ (-n) :=
      map_zpow₀ (MulSemiringAction.toRingHom K.fixingSubgroup B g) _ _
    rw [periodAction_tmul, h, h2, h1, mul_zpow, ← map_zpow₀, ← Algebra.smul_def,
      TensorProduct.smul_tmul, smul_smul, ← zpow_add₀ hc0, neg_add_cancel, zpow_zero, one_smul]
  · convert (Algebra.TensorProduct.basis B e).linearIndependent.units_smul
      fun _ ↦ Units.mk0 _ (zpow_ne_zero (-n) ht0) using 2 with i
    simp [Units.smul_def, TensorProduct.smul_tmul']

end TruthMines.Core.NumberTheory.PadicHodge
