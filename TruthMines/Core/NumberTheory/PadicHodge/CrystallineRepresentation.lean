module

public import TruthMines.Core.NumberTheory.PadicHodge.Admissible
public import TruthMines.Core.NumberTheory.PadicHodge.BCris
public import TruthMines.Core.NumberTheory.PadicHodge.DeRhamRepresentation

/-!
# Crystalline representations

Let `K` be a finite extension of `ℚ_p` in `ℚ̄_p` and `V` a finite-dimensional representation of
`G_K = Gal(ℚ̄_p/K)` over `ℚ_p`. Put `D_cris(V) = (B_cris ⊗ V)^{G_K}` (`crystallineModule`). The
representation is crystalline if it is `B_cris`-admissible (`IsCrystalline`).

* `isInvariant_bCris`: `B_cris^{G_K}` is the field `F₀ = K ∩ B_cris` (`crystallineBase`), where
  `ℚ̄_p` and `B_cris` are subrings of `B_dR`. This follows from `B_dR^{G_K} = K`.
* `IsCrystalline.isDeRham`: **a crystalline representation is de Rham**.
* `IsCrystalline.finrank_eq`: if `V` is crystalline, then `dim D_cris(V) = dim V` over `F₀`.
* `isCrystalline_of_forall_apply_eq_cyc_zpow_smul`: the powers of the cyclotomic character are
  crystalline.

Fontaine proves that `F₀` is the maximal unramified extension `K₀` of `ℚ_p` in `K`, and that
`B_cris` is a regular ring, so that `V` is crystalline if `dim D_cris(V) = dim V` (5.1.2 and
5.1.7). These two theorems are not proved here, and are not used.

As for `D_dR`, the statements hold for every representation, and continuity is not assumed.

## Reference

* J.-M. Fontaine, *Représentations p-adiques semi-stables*, Astérisque 223 (1994), 113–184, 5.1.
-/

@[expose] public section

namespace TruthMines.Core.NumberTheory.PadicHodge

open Module TruthMines.Core.NumberTheory.Arith.Local
open scoped TensorProduct TruthMines.Core.NumberTheory.Arith.Local

variable {p : ℕ} [Fact p.Prime]

local notation "B⁺" => BDeRhamPlus (integers ℂ_[p]) p
local notation "B" => BDeRham (integers ℂ_[p]) p

/-- `B_cris` is a `ℚ_p`-algebra. -/
noncomputable instance algebraPadicBCris : Algebra ℚ_[p] (BCris p ℂ_[p]) :=
  (((algebraMap B⁺ B).comp (algebraMap ℚ_[p] B⁺)).codRestrict (BCris p ℂ_[p])
    algebraMap_padic_mem_bCris).toAlgebra

instance isScalarTower_padic_bCris_bDeRham : IsScalarTower ℚ_[p] (BCris p ℂ_[p]) B :=
  .of_algebraMap_eq fun _ ↦ rfl

/-- The absolute Galois group of `ℚ_p` acts on `B_cris` by `ℚ_p`-linear maps. -/
instance smulCommClass_gqp_padic_bCris : SMulCommClass (GQp p) ℚ_[p] (BCris p ℂ_[p]) where
  smul_comm g a x := Subtype.ext <| by
    have h (y : BCris p ℂ_[p]) : ((a • y : BCris p ℂ_[p]) : B) = a • (y : B) := by
      rw [Algebra.smul_def, Algebra.smul_def]
      rfl
    rw [coe_smul_bCris, h, h, coe_smul_bCris, smul_comm]

variable (p) in
/-- The subfield `ℚ̄_p ∩ B_cris` of `ℚ̄_p`, where both are subrings of `B_dR`. A subring of `ℚ̄_p`
which contains `ℚ_p` is a field. -/
noncomputable def qpbarInterBCris : IntermediateField ℚ_[p] (Qpbar p) :=
  subalgebraEquivIntermediateField
    { (BCris p ℂ_[p]).comap (algebraMap (Qpbar p) B) with
      algebraMap_mem' := fun a ↦ by
        change algebraMap (Qpbar p) B (algebraMap ℚ_[p] (Qpbar p) a) ∈ BCris p ℂ_[p]
        rw [← IsScalarTower.algebraMap_apply]
        exact algebraMap_padic_mem_bCris a }

theorem mem_qpbarInterBCris {a : Qpbar p} :
    a ∈ qpbarInterBCris p ↔ algebraMap (Qpbar p) B a ∈ BCris p ℂ_[p] := Iff.rfl

variable (K : IntermediateField ℚ_[p] (Qpbar p))

/-- The field `F₀ = K ∩ B_cris`. -/
noncomputable abbrev crystallineBase : IntermediateField ℚ_[p] (Qpbar p) := K ⊓ qpbarInterBCris p

/-- `B_cris` is an algebra over `F₀ = K ∩ B_cris`. -/
noncomputable instance algebraCrystallineBase : Algebra (crystallineBase K) (BCris p ℂ_[p]) :=
  (((algebraMap (Qpbar p) B).comp (algebraMap (crystallineBase K) (Qpbar p))).codRestrict
    (BCris p ℂ_[p]) fun a ↦ a.2.2).toAlgebra

instance isScalarTower_crystallineBase :
    IsScalarTower ℚ_[p] (crystallineBase K) (BCris p ℂ_[p]) :=
  .of_algebraMap_eq fun a ↦ Subtype.ext (IsScalarTower.algebraMap_apply ℚ_[p] (Qpbar p) B a)

/-- `Gal(ℚ̄_p/K)` acts on `B_cris` by `F₀`-linear maps. -/
instance smulCommClass_crystallineBase :
    SMulCommClass K.fixingSubgroup (crystallineBase K) (BCris p ℂ_[p]) where
  smul_comm g a x := Subtype.ext <| by
    have h (y : BCris p ℂ_[p]) :
        ((a • y : BCris p ℂ_[p]) : B) = (⟨a, a.2.1⟩ : K) • (y : B) := by
      rw [Algebra.smul_def, Algebra.smul_def]
      rfl
    have h' (y : BCris p ℂ_[p]) : ((g • y : BCris p ℂ_[p]) : B) = g • (y : B) := rfl
    rw [h', h, h, h', smul_comm]

variable [FiniteDimensional ℚ_[p] K]

/-- **`B_cris^{G_K} = K ∩ B_cris`**, for `K` finite over `ℚ_p`. -/
instance isInvariant_bCris : Algebra.IsInvariant (crystallineBase K) (BCris p ℂ_[p])
    K.fixingSubgroup where
  isInvariant x hx := by
    obtain ⟨a, ha⟩ := (forall_smul_eq_iff_mem_image_algebraicSection K).1
      fun g hg ↦ congrArg Subtype.val (hx ⟨g, hg⟩)
    exact ⟨⟨a, a.2, mem_qpbarInterBCris.2 (ha ▸ x.2)⟩, Subtype.ext ha⟩

variable {V : Type*} [AddCommGroup V] [Module ℚ_[p] V]
  (ρ : Representation ℚ_[p] K.fixingSubgroup V)

/-- Fontaine's `D_cris(V) = (B_cris ⊗ V)^{G_K}`, a vector space over `K ∩ B_cris`. -/
noncomputable abbrev crystallineModule :
    Submodule (crystallineBase K) (BCris p ℂ_[p] ⊗[ℚ_[p]] V) :=
  periodModule (crystallineBase K) (BCris p ℂ_[p]) ρ

/-- A finite-dimensional representation of `Gal(ℚ̄_p/K)` over `ℚ_p` is crystalline if it is
`B_cris`-admissible. -/
abbrev IsCrystalline : Prop := IsAdmissible (crystallineBase K) (BCris p ℂ_[p]) ρ

variable [FiniteDimensional ℚ_[p] V]

/-- **Crystalline representations are de Rham** (Fontaine, 5.1.7). -/
theorem IsCrystalline.isDeRham (h : IsCrystalline K ρ) : IsDeRham K ρ :=
  IsAdmissible.of_algebraMap ρ (fun _ _ ↦ rfl) h

omit [FiniteDimensional ℚ_[p] K] in
/-- If `V` is crystalline, then `dim D_cris(V) = dim V`, over the field `K ∩ B_cris`. -/
theorem IsCrystalline.finrank_eq (h : IsCrystalline K ρ) :
    finrank (crystallineBase K) (crystallineModule K ρ) = finrank ℚ_[p] V :=
  IsAdmissible.finrank_eq ρ h

/-- A representation on which `Gal(ℚ̄_p/K)` acts through an integral power of the cyclotomic
character is crystalline. In particular the Tate twists `ℚ_p(n)` are crystalline. -/
theorem isCrystalline_of_forall_apply_eq_cyc_zpow_smul (n : ℤ)
    (h : ∀ g v, ρ g v = (((cyc p g : ℤ_[p]) : ℚ_[p]) ^ n) • v) : IsCrystalline K ρ := by
  obtain ⟨u, hu⟩ := IsLocalization.Away.algebraMap_isUnit (S := BCris p ℂ_[p]) (tCris p ℂ_[p])
  have hun (m : ℤ) : (((u ^ m : (BCris p ℂ_[p])ˣ) : BCris p ℂ_[p]) : B) =
      algebraMap B⁺ B (tCris p ℂ_[p]) ^ m := by
    have h1 := congrArg Units.val (map_zpow (Units.map (BCris p ℂ_[p]).subtype.toMonoidHom) u m)
    rw [Units.val_zpow_eq_zpow_val] at h1
    refine h1.trans (congrArg (· ^ m) ?_)
    exact congrArg Subtype.val hu
  set e := finBasis ℚ_[p] V
  refine isAdmissible_of_basis ρ
    ((Algebra.TensorProduct.basis (BCris p ℂ_[p]) e).unitsSMul fun _ ↦ u ^ (-n)) fun i g ↦ ?_
  set c : ℚ_[p] := ((cyc p g : ℤ_[p]) : ℚ_[p]) with hc
  have hc0 : c ≠ 0 := by
    rw [← norm_ne_zero_iff, hc, ← PadicInt.norm_def, PadicInt.norm_units]
    exact one_ne_zero
  have h1 : g • algebraMap B⁺ B (tCris p ℂ_[p]) =
      algebraMap ℚ_[p] B c * algebraMap B⁺ B (tCris p ℂ_[p]) :=
    (smul_algebraMap_bDeRham p ℂ_[p] (g : GQp p) _).trans (by rw [smul_tCris, map_mul]; rfl)
  have h2 : g • ((u ^ (-n) : (BCris p ℂ_[p])ˣ) : BCris p ℂ_[p]) =
      c ^ (-n) • ((u ^ (-n) : (BCris p ℂ_[p])ˣ) : BCris p ℂ_[p]) := by
    refine Subtype.ext ?_
    have h3 : g • (algebraMap B⁺ B (tCris p ℂ_[p]) ^ (-n)) =
        (g • algebraMap B⁺ B (tCris p ℂ_[p])) ^ (-n) :=
      map_zpow₀ (MulSemiringAction.toRingHom K.fixingSubgroup B g) _ _
    rw [Algebra.smul_def]
    change g • (((u ^ (-n) : (BCris p ℂ_[p])ˣ) : BCris p ℂ_[p]) : B) = algebraMap ℚ_[p] B _ * _
    rw [hun, h3, h1, mul_zpow, map_zpow₀]
  rw [Basis.unitsSMul_apply, Algebra.TensorProduct.basis_apply, Units.smul_def,
    TensorProduct.smul_tmul', smul_eq_mul, mul_one, periodAction_tmul, h, h2,
    TensorProduct.smul_tmul, smul_smul, ← zpow_add₀ hc0, neg_add_cancel, zpow_zero, one_smul]

end TruthMines.Core.NumberTheory.PadicHodge
