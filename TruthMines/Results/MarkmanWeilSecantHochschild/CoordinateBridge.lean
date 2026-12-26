module

public import TruthMines.Results.MarkmanWeilSecantHochschild.WitnessAndEigenplanes
public import TruthMines.QuarticCMHochschildRank.GrassmannBridge
public import TruthMines.QuarticCMHochschildRank.WeightBridge
public import TruthMines.Core.Geometry.Hodge.ChernWeil.WedgeAlgebra
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Coordinate Dolbeault / HKR / Orlov Bridge for Principally Polarized RM Fourfolds and Weil Eightfolds

Internal proof module bridging the intrinsic geometric definitions on `ComplexTorus L` and
`ComplexTorus (prodLattice L L)` in `Statement.lean` across `coordDolbeaultEquiv`,
`dolbeaultGrassmannEquiv`, and `torusPolyvectorToHochschildEquiv`.
-/

@[expose] public section

namespace TruthMines.Results.MarkmanWeilSecantHochschild

open Complex Set Bundle
open scoped BigOperators DirectSum ExteriorAlgebra
open TruthMines.Core.Geometry.Hodge
open TruthMines.Core.Geometry.Hodge.TorusHodge
open TruthMines.Core.Geometry.Hodge.TorusHodgeRiemann
open TruthMines.Core.Geometry.Hodge.TorusDolbeaultSymbols
open TruthMines.QuarticCMHochschildRank
open scoped TruthMines.Core.Geometry.Hodge.TorusHochschildShortcuts Manifold

noncomputable section

/-! ### 1. Basis-free Appell–Humbert rational Lefschetz `(1, 1)` realization on RM fourfolds -/

theorem altTwoOfBilin_apply_of_isAlt {W : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    (B : LinearMap.BilinForm ℝ W) (hAlt : B.IsAlt) (u v : W) :
    altTwoOfBilin B ![u, v] = (B u v : ℂ) := by
  have h : altTwoOfBilin B ![u, v] =
      (2⁻¹ : ℝ) • (B u v : ℂ) - (2⁻¹ : ℝ) • (B v u : ℂ) := by
    rw [altTwoOfBilin, ContinuousAlternatingMap.alternatizeUncurryFin_apply, Fin.sum_univ_two]
    simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_smul, neg_one_smul,
      Matrix.cons_val_zero, Matrix.cons_val_one, sub_eq_add_neg]
    rfl
  rw [h, ← hAlt.neg_eq u v, Complex.real_smul, Complex.real_smul]
  push_cast
  ring

theorem altTwoOfBilin_add {W : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    (B₁ B₂ : LinearMap.BilinForm ℝ W) (h₁ : B₁.IsAlt) (h₂ : B₂.IsAlt) :
    altTwoOfBilin (B₁ + B₂) = altTwoOfBilin B₁ + altTwoOfBilin B₂ := by
  have h12 : (B₁ + B₂).IsAlt := fun u => by simp [h₁ u, h₂ u]
  apply ContinuousAlternatingMap.ext
  intro x
  have hx : x = ![x 0, x 1] := by
    funext i; fin_cases i <;> rfl
  rw [hx, ContinuousAlternatingMap.add_apply,
    altTwoOfBilin_apply_of_isAlt (B₁ + B₂) h12,
    altTwoOfBilin_apply_of_isAlt B₁ h₁,
    altTwoOfBilin_apply_of_isAlt B₂ h₂]
  simp

theorem altTwoOfBilin_smul {W : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    (r : ℝ) (B : LinearMap.BilinForm ℝ W) (h : B.IsAlt) :
    altTwoOfBilin (r • B) = (r : ℂ) • altTwoOfBilin B := by
  have hr : (r • B).IsAlt := fun u => by simp [h u]
  apply ContinuousAlternatingMap.ext
  intro x
  have hx : x = ![x 0, x 1] := by
    funext i; fin_cases i <;> rfl
  rw [hx, ContinuousAlternatingMap.smul_apply,
    altTwoOfBilin_apply_of_isAlt (r • B) hr,
    altTwoOfBilin_apply_of_isAlt B h]
  simp [smul_eq_mul]

/-- Every rational RM `(1, 1)` class in `rmRatOneOnePlane L R Φ` has a positive integer multiple
realized as `appellHumbertFirstChernDolbeault L Ω s` for a genuine holomorphic
`AppellHumbert.LineFiber Ω s` line bundle on `ComplexTorus L`. -/
theorem appellHumbert_realizes_rmRatOneOnePlane {t : ℕ} {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V]
    [IsScalarTower ℝ ℂ V] [FiniteDimensional ℝ V]
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L]
    (R : RiemannForm L) (Φ : V →L[ℂ] V)
    (hRM : IsPolarizedRealMult L R t Φ) :
    ∀ δ ∈ rmRatOneOnePlane L R Φ,
      ∃ (n : ℕ) (_ : 0 < n) (Ω : AppellHumbert.IntegralHodgeForm L)
        (s : AppellHumbert.Splitting Ω),
        appellHumbertFirstChernDolbeault L Ω s = (n : ℂ) • δ := by
  rcases hRM with ⟨_, _, ⟨N, hN_pos, hN_int⟩, _, hΦ_selfAdj⟩
  rintro δ ⟨c₁, c₂, rfl⟩
  let BΦ : LinearMap.BilinForm ℝ V :=
    R.bilin.comp (Φ.toLinearMap.restrictScalars ℝ) LinearMap.id
  have hBΦ_alt : BΦ.IsAlt := by
    intro u
    change R.bilin (Φ u) u = 0
    have h1 : R.bilin (Φ u) u = R.bilin u (Φ u) := hΦ_selfAdj u u
    have h2 : R.bilin u (Φ u) = -R.bilin (Φ u) u := (R.alternating.neg_eq (Φ u) u).symm
    linarith
  let Bδ : LinearMap.BilinForm ℝ V := (c₁ : ℝ) • R.bilin + (c₂ : ℝ) • BΦ
  have hBδ_alt : Bδ.IsAlt := fun u => by simp [Bδ, R.alternating u, hBΦ_alt u]
  have hBδ_apply : ∀ x y : V, Bδ x y = (c₁ : ℝ) * R.bilin x y + (c₂ : ℝ) * R.bilin (Φ x) y :=
    fun _ _ => rfl
  let ω : V [⋀^Fin 2]→L[ℝ] ℂ := altTwoOfBilin Bδ
  have hω_I : ∀ u v : V, ω ![Complex.I • u, Complex.I • v] = ω ![u, v] := by
    intro u v
    rw [altTwoOfBilin_apply_of_isAlt Bδ hBδ_alt, altTwoOfBilin_apply_of_isAlt Bδ hBδ_alt]
    congr 1
    rw [hBδ_apply, hBδ_apply, map_smul Φ Complex.I u, R.compatible, R.compatible]
  have hN_ne_R : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hN_pos)
  have hω_rat : ∀ u ∈ L, ∀ v ∈ L, ∃ r : ℚ, ω ![u, v] = (r : ℂ) := by
    intro u hu v hv
    obtain ⟨a, ha⟩ := R.integral ⟨u, hu⟩ ⟨v, hv⟩
    obtain ⟨b, hb⟩ := R.integral ⟨(N : ℤ) • Φ u, hN_int u hu⟩ ⟨v, hv⟩
    have hb' : R.bilin (Φ u) v = ((b : ℚ) / (N : ℚ) : ℝ) := by
      have hsmul : R.bilin ((N : ℤ) • Φ u) v = (N : ℝ) * R.bilin (Φ u) v := by
        rw [← Int.cast_smul_eq_zsmul ℝ, map_smul, LinearMap.smul_apply, smul_eq_mul]
        push_cast; rfl
      have hbuv : (b : ℝ) = (N : ℝ) * R.bilin (Φ u) v := by
        simpa only [hsmul] using hb
      push_cast
      rw [eq_div_iff hN_ne_R, mul_comm]
      exact hbuv.symm
    refine ⟨c₁ * (a : ℚ) + c₂ * ((b : ℚ) / (N : ℚ)), ?_⟩
    rw [altTwoOfBilin_apply_of_isAlt Bδ hBδ_alt, hBδ_apply]
    have hauv : R.bilin u v = (a : ℝ) := ha.symm
    rw [hauv, hb']
    push_cast
    ring
  obtain ⟨n, hn_pos, Ω, s, hch⟩ :=
    AppellHumbert.exists_appellHumbert_firstChern_eq_nsmul ω hω_I hω_rat
  refine ⟨n, hn_pos, Ω, s, ?_⟩
  unfold appellHumbertFirstChernDolbeault
  rw [hch]
  have heq_cls : torusSmoothDeRhamClass L 2 ω = torusSmoothDeRhamEquiv L 2 ω := rfl
  rw [heq_cls, LinearEquiv.map_smul, (torusSmoothDeRhamEquiv L 2).symm_apply_apply]
  have hcast_smul : (n : ℝ) • ω = (n : ℂ) • ω :=
    RCLike.real_smul_eq_coe_smul (K := ℂ) (n : ℝ) ω
  have hω_split : ω = ((c₁ : ℝ) : ℂ) • altTwoOfBilin R.bilin +
      ((c₂ : ℝ) : ℂ) • altTwoOfBilin BΦ := by
    dsimp only [ω, Bδ]
    rw [altTwoOfBilin_add _ _ (fun u => by simp [R.alternating u])
      (fun u => by simp [hBΦ_alt u]),
      altTwoOfBilin_smul (c₁ : ℝ) R.bilin R.alternating,
      altTwoOfBilin_smul (c₂ : ℝ) BΦ hBΦ_alt]
  rw [hcast_smul, map_smul, map_smul]
  push_cast at hω_split ⊢
  rw [hω_split, map_add, map_smul, map_smul, map_add, map_smul, map_smul]
  rfl


/-! ### 2. `coordDolbeaultEquiv` algebra laws, covector extraction, and Grassmann bidegree grading -/

section AlgebraAndGradingBridge

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedSpace ℂ W]
  [IsScalarTower ℝ ℂ W] [FiniteDimensional ℝ W]

omit [FiniteDimensional ℝ W] in
theorem torusTotalDolbeaultLof_castEquiv
    (Λ : Submodule ℤ W) [DiscreteTopology Λ]
    {p₁ p₂ q₁ q₂ : ℕ} (hp : p₁ = p₂) (hq : q₁ = q₂)
    (α : TorusDolbeaultCohomology Λ p₁ q₁) :
    torusTotalDolbeaultLof Λ p₂ q₂ (torusDolbeaultCastEquiv Λ hp hq α) =
      torusTotalDolbeaultLof Λ p₁ q₁ α := by
  subst hp; subst hq; rfl

omit [FiniteDimensional ℝ W] in
theorem torusTotalDolbeaultLof_injective'
    (Λ : Submodule ℤ W) [DiscreteTopology Λ] (p q : ℕ) :
    Function.Injective (torusTotalDolbeaultLof Λ p q) := by
  intro x y h
  exact DirectSum.of_injective (p, q)
    (by simpa only [torusTotalDolbeaultLof, DirectSum.lof_eq_of] using h)

@[simp]
theorem torusTotalDolbeaultCup_lof
    (Λ : Submodule ℤ W) [DiscreteTopology Λ]
    (p₁ q₁ p₂ q₂ : ℕ)
    (α : TorusDolbeaultCohomology Λ p₁ q₁)
    (β : TorusDolbeaultCohomology Λ p₂ q₂) :
    torusTotalDolbeaultCup Λ (torusTotalDolbeaultLof Λ p₁ q₁ α)
      (torusTotalDolbeaultLof Λ p₂ q₂ β) =
    torusTotalDolbeaultLof Λ (p₁ + p₂) (q₁ + q₂)
      (torusDolbeaultWedge Λ p₁ q₁ p₂ q₂ α β) := by
  unfold torusTotalDolbeaultCup torusTotalDolbeaultLof
  simp only [DirectSum.toModule_lof, LinearMap.flip_apply, LinearMap.compr₂_apply]

theorem torusTotalDolbeaultCup_assoc
    (Λ : Submodule ℤ W) [DiscreteTopology Λ]
    (x y z : TorusTotalDolbeault Λ) :
    torusTotalDolbeaultCup Λ (torusTotalDolbeaultCup Λ x y) z =
      torusTotalDolbeaultCup Λ x (torusTotalDolbeaultCup Λ y z) := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | add x₁ x₂ hx₁ hx₂ => simp [hx₁, hx₂]
  | of pq₁ α =>
    rw [← DirectSum.lof_eq_of ℂ]
    change torusTotalDolbeaultCup Λ
        (torusTotalDolbeaultCup Λ (torusTotalDolbeaultLof Λ pq₁.1 pq₁.2 α) y) z =
      torusTotalDolbeaultCup Λ (torusTotalDolbeaultLof Λ pq₁.1 pq₁.2 α)
        (torusTotalDolbeaultCup Λ y z)
    induction y using DirectSum.induction_on with
    | zero => simp
    | add y₁ y₂ hy₁ hy₂ => simp [hy₁, hy₂]
    | of pq₂ β =>
      rw [← DirectSum.lof_eq_of ℂ]
      change torusTotalDolbeaultCup Λ
          (torusTotalDolbeaultCup Λ (torusTotalDolbeaultLof Λ pq₁.1 pq₁.2 α)
            (torusTotalDolbeaultLof Λ pq₂.1 pq₂.2 β)) z =
        torusTotalDolbeaultCup Λ (torusTotalDolbeaultLof Λ pq₁.1 pq₁.2 α)
          (torusTotalDolbeaultCup Λ (torusTotalDolbeaultLof Λ pq₂.1 pq₂.2 β) z)
      induction z using DirectSum.induction_on with
      | zero => simp
      | add z₁ z₂ hz₁ hz₂ =>
        rw [LinearMap.map_add, LinearMap.map_add, LinearMap.map_add, hz₁, hz₂]
      | of pq₃ γ =>
        rw [← DirectSum.lof_eq_of ℂ]
        change torusTotalDolbeaultCup Λ
            (torusTotalDolbeaultCup Λ (torusTotalDolbeaultLof Λ pq₁.1 pq₁.2 α)
              (torusTotalDolbeaultLof Λ pq₂.1 pq₂.2 β))
            (torusTotalDolbeaultLof Λ pq₃.1 pq₃.2 γ) =
          torusTotalDolbeaultCup Λ (torusTotalDolbeaultLof Λ pq₁.1 pq₁.2 α)
            (torusTotalDolbeaultCup Λ (torusTotalDolbeaultLof Λ pq₂.1 pq₂.2 β)
              (torusTotalDolbeaultLof Λ pq₃.1 pq₃.2 γ))
        rw [torusTotalDolbeaultCup_lof, torusTotalDolbeaultCup_lof,
          torusTotalDolbeaultCup_lof, torusTotalDolbeaultCup_lof,
          ← torusDolbeaultWedge_assoc Λ pq₁.1 pq₁.2 pq₂.1 pq₂.2 pq₃.1 pq₃.2 α β γ,
          torusTotalDolbeaultLof_castEquiv]

theorem torusTotalDolbeaultCup_unit_left
    (Λ : Submodule ℤ W) [DiscreteTopology Λ]
    (x : TorusTotalDolbeault Λ) :
    torusTotalDolbeaultCup Λ (torusTotalUnit Λ) x = x := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | add x₁ x₂ hx₁ hx₂ => simp [hx₁, hx₂]
  | of pq α =>
    rw [← DirectSum.lof_eq_of ℂ]
    change torusTotalDolbeaultCup Λ (torusTotalUnit Λ)
        (torusTotalDolbeaultLof Λ pq.1 pq.2 α) =
      torusTotalDolbeaultLof Λ pq.1 pq.2 α
    unfold torusTotalUnit
    change torusTotalDolbeaultCup Λ (torusTotalDolbeaultLof Λ 0 0 (torusDolbeaultUnit Λ))
        (torusTotalDolbeaultLof Λ pq.1 pq.2 α) = _
    rw [torusTotalDolbeaultCup_lof,
      ← torusTotalDolbeaultLof_castEquiv Λ (Nat.zero_add pq.1) (Nat.zero_add pq.2),
      torusDolbeaultWedge_one_left]

theorem torusTotalDolbeaultCup_unit_right
    (Λ : Submodule ℤ W) [DiscreteTopology Λ]
    (x : TorusTotalDolbeault Λ) :
    torusTotalDolbeaultCup Λ x (torusTotalUnit Λ) = x := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | add x₁ x₂ hx₁ hx₂ => simp [hx₁, hx₂]
  | of pq α =>
    rw [← DirectSum.lof_eq_of ℂ]
    change torusTotalDolbeaultCup Λ (torusTotalDolbeaultLof Λ pq.1 pq.2 α)
        (torusTotalUnit Λ) =
      torusTotalDolbeaultLof Λ pq.1 pq.2 α
    unfold torusTotalUnit
    change torusTotalDolbeaultCup Λ (torusTotalDolbeaultLof Λ pq.1 pq.2 α)
        (torusTotalDolbeaultLof Λ 0 0 (torusDolbeaultUnit Λ)) = _
    rw [torusTotalDolbeaultCup_lof]
    have h := torusDolbeaultWedge_one_right Λ pq.1 pq.2 α
    simpa only [Nat.add_zero] using congrArg (torusTotalDolbeaultLof Λ pq.1 pq.2) h

theorem torusTotalHoloWedge_eq_cup
    (Λ : Submodule ℤ W) [DiscreteTopology Λ]
    (ζ : torusPureCovectors (E := W) 1 0) (y : TorusTotalDolbeault Λ) :
    torusTotalHoloWedge Λ ζ y =
      torusTotalDolbeaultCup Λ
        (torusTotalDolbeaultLof Λ 1 0 (torusDolbeaultClass Λ 1 0 ζ)) y := by
  induction y using DirectSum.induction_on with
  | zero => simp
  | add y₁ y₂ hy₁ hy₂ => simp [hy₁, hy₂]
  | of pq α =>
    rw [← DirectSum.lof_eq_of ℂ]
    change torusTotalHoloWedge Λ ζ (torusTotalDolbeaultLof Λ pq.1 pq.2 α) =
      torusTotalDolbeaultCup Λ (torusTotalDolbeaultLof Λ 1 0 (torusDolbeaultClass Λ 1 0 ζ))
        (torusTotalDolbeaultLof Λ pq.1 pq.2 α)
    rw [torusTotalHoloWedge_lof, torusTotalDolbeaultCup_lof,
      torusDolbeaultHoloWedge_eq_wedge, torusTotalDolbeaultLof_castEquiv]

theorem torusTotalAntiWedge_eq_cup
    (Λ : Submodule ℤ W) [DiscreteTopology Λ]
    (ξ : torusPureCovectors (E := W) 0 1) (y : TorusTotalDolbeault Λ) :
    torusTotalAntiWedge Λ ξ y =
      torusTotalDolbeaultCup Λ
        (torusTotalDolbeaultLof Λ 0 1 (torusDolbeaultClass Λ 0 1 ξ)) y := by
  induction y using DirectSum.induction_on with
  | zero => simp
  | add y₁ y₂ hy₁ hy₂ => simp [hy₁, hy₂]
  | of pq α =>
    rw [← DirectSum.lof_eq_of ℂ]
    change torusTotalAntiWedge Λ ξ (torusTotalDolbeaultLof Λ pq.1 pq.2 α) =
      torusTotalDolbeaultCup Λ (torusTotalDolbeaultLof Λ 0 1 (torusDolbeaultClass Λ 0 1 ξ))
        (torusTotalDolbeaultLof Λ pq.1 pq.2 α)
    rw [torusTotalAntiWedge_lof, torusTotalDolbeaultCup_lof,
      torusDolbeaultAntiWedge_eq_wedge, torusTotalDolbeaultLof_castEquiv]

theorem torusExteriorToDolbeault_one
    (Λ : Submodule ℤ W) [DiscreteTopology Λ] :
    torusExteriorToDolbeault Λ 1 = torusTotalUnit Λ := by
  change torusInvExteriorAction Λ 1 (torusTotalUnit Λ) = torusTotalUnit Λ
  simp

theorem torusExteriorToDolbeault_ι_mul'
    (Λ : Submodule ℤ W) [DiscreteTopology Λ]
    (m : TorusInvOneForms W) (b : ExteriorAlgebra ℂ (TorusInvOneForms W)) :
    torusExteriorToDolbeault Λ (ExteriorAlgebra.ι ℂ m * b) =
      torusTotalOneWedge Λ m (torusExteriorToDolbeault Λ b) := by
  change torusInvExteriorAction Λ (ExteriorAlgebra.ι ℂ m * b) (torusTotalUnit Λ) = _
  rw [map_mul, Module.End.mul_apply, torusInvExteriorAction_ι]
  rfl

theorem torusTotalOneWedge_eq_cup
    (Λ : Submodule ℤ W) [DiscreteTopology Λ]
    (m : TorusInvOneForms W) (y : TorusTotalDolbeault Λ) :
    torusTotalOneWedge Λ m y =
      torusTotalDolbeaultCup Λ
        (torusExteriorToDolbeault Λ (ExteriorAlgebra.ι ℂ m)) y := by
  have h1 : ExteriorAlgebra.ι ℂ m = ExteriorAlgebra.ι ℂ m * 1 := (mul_one _).symm
  rw [h1, torusExteriorToDolbeault_ι_mul', torusExteriorToDolbeault_one]
  change torusTotalHoloWedge Λ m.1 y + torusTotalAntiWedge Λ m.2 y =
    torusTotalDolbeaultCup Λ
      (torusTotalHoloWedge Λ m.1 (torusTotalUnit Λ) +
        torusTotalAntiWedge Λ m.2 (torusTotalUnit Λ)) y
  rw [torusTotalHoloWedge_eq_cup, torusTotalAntiWedge_eq_cup,
    torusTotalHoloWedge_eq_cup Λ m.1 (torusTotalUnit Λ),
    torusTotalAntiWedge_eq_cup Λ m.2 (torusTotalUnit Λ),
    torusTotalDolbeaultCup_unit_right, torusTotalDolbeaultCup_unit_right,
    map_add, LinearMap.add_apply]

theorem torusExteriorToDolbeault_mul
    (Λ : Submodule ℤ W) [DiscreteTopology Λ]
    (a b : ExteriorAlgebra ℂ (TorusInvOneForms W)) :
    torusExteriorToDolbeault Λ (a * b) =
      torusTotalDolbeaultCup Λ
        (torusExteriorToDolbeault Λ a) (torusExteriorToDolbeault Λ b) := by
  induction a using CliffordAlgebra.left_induction with
  | algebraMap r =>
    rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, map_smul, map_smul,
      torusExteriorToDolbeault_one, LinearMap.map_smul, LinearMap.smul_apply,
      torusTotalDolbeaultCup_unit_left]
  | add x y hx hy =>
    rw [add_mul, map_add, map_add, map_add, LinearMap.add_apply, hx, hy]
  | ι_mul a₀ m ih =>
    let aE : ExteriorAlgebra ℂ (TorusInvOneForms W) := a₀
    change torusExteriorToDolbeault Λ ((ExteriorAlgebra.ι ℂ m * aE) * b) =
      torusTotalDolbeaultCup Λ (torusExteriorToDolbeault Λ (ExteriorAlgebra.ι ℂ m * aE))
        (torusExteriorToDolbeault Λ b)
    have ihE : torusExteriorToDolbeault Λ (aE * b) =
        torusTotalDolbeaultCup Λ
          (torusExteriorToDolbeault Λ aE) (torusExteriorToDolbeault Λ b) := ih
    rw [mul_assoc, torusExteriorToDolbeault_ι_mul', torusTotalOneWedge_eq_cup, ihE,
      ← torusTotalDolbeaultCup_assoc, ← torusTotalOneWedge_eq_cup,
      ← torusExteriorToDolbeault_ι_mul']

theorem coordDolbeaultEquiv_one
    (Λ : Submodule ℤ W) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    {d : ℕ} (B : Module.Basis (Fin d) ℂ W) :
    coordDolbeaultEquiv Λ B 1 = torusTotalUnit Λ := by
  rw [coordDolbeaultEquiv_apply]
  change torusExteriorToDolbeault Λ (coordToInvExterior B 1) = torusTotalUnit Λ
  rw [map_one, torusExteriorToDolbeault_one]

theorem coordDolbeaultEquiv_mul
    (Λ : Submodule ℤ W) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    {d : ℕ} (B : Module.Basis (Fin d) ℂ W)
    (x y : DolbeaultCohomology ℂ d) :
    coordDolbeaultEquiv Λ B (x * y) =
      torusTotalDolbeaultCup Λ
        (coordDolbeaultEquiv Λ B x) (coordDolbeaultEquiv Λ B y) := by
  simp only [coordDolbeaultEquiv_apply]
  change torusExteriorToDolbeault Λ (coordToInvExterior B (x * y)) = _
  rw [map_mul, torusExteriorToDolbeault_mul]
  rfl

theorem coordDolbeaultEquiv_pow
    (Λ : Submodule ℤ W) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    {d : ℕ} (B : Module.Basis (Fin d) ℂ W)
    (x : DolbeaultCohomology ℂ d) (k : ℕ) :
    coordDolbeaultEquiv Λ B (x ^ k) =
      torusTotalDolbeaultPow Λ (coordDolbeaultEquiv Λ B x) k := by
  induction k with
  | zero =>
    rw [pow_zero, coordDolbeaultEquiv_one]
    rfl
  | succ k ih =>
    rw [pow_succ', coordDolbeaultEquiv_mul, ih]
    rfl

/-- Truncated coordinate exponential `∑_{k=0}^N (1 / k!) x^k` in `DolbeaultCohomology ℂ d`. -/
def coordExp {d : ℕ} (N : ℕ) (x : DolbeaultCohomology ℂ d) : DolbeaultCohomology ℂ d :=
  ∑ k ∈ Finset.range (N + 1), ((1 / (k.factorial : ℂ)) : ℂ) • (x ^ k)

theorem coordDolbeaultEquiv_exp
    (Λ : Submodule ℤ W) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    {d : ℕ} (B : Module.Basis (Fin d) ℂ W)
    (N : ℕ) (x : DolbeaultCohomology ℂ d) :
    coordDolbeaultEquiv Λ B (coordExp N x) =
      torusTotalDolbeaultExp Λ N (coordDolbeaultEquiv Λ B x) := by
  unfold coordExp torusTotalDolbeaultExp
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, coordDolbeaultEquiv_pow]

/-- Holomorphic `(1, 0)`-bit count of `m : BitMask (2 * d)` (indices `< d`). -/
def holoDeg (d : ℕ) (m : BitMask (2 * d)) : ℕ :=
  (Finset.univ.filter fun k : Fin (2 * d) => k.val < d ∧ m k = true).card

/-- Antiholomorphic `(0, 1)`-bit count of `m : BitMask (2 * d)` (indices `≥ d`). -/
def antiDeg (d : ℕ) (m : BitMask (2 * d)) : ℕ :=
  (Finset.univ.filter fun k : Fin (2 * d) => d ≤ k.val ∧ m k = true).card

@[simp]
theorem holoDeg_emptyMask (d : ℕ) : holoDeg d (emptyMask (2 * d)) = 0 := by
  simp [holoDeg, emptyMask]

@[simp]
theorem antiDeg_emptyMask (d : ℕ) : antiDeg d (emptyMask (2 * d)) = 0 := by
  simp [antiDeg, emptyMask]

lemma holoDeg_update_true_lt {d : ℕ} (m : BitMask (2 * d)) (i : Fin (2 * d))
    (hi : i.val < d) (hmi : m i = false) :
    holoDeg d (Function.update m i true) = holoDeg d m + 1 := by
  dsimp [holoDeg]
  have hmem : i ∈ Finset.univ.filter
      (fun k : Fin (2 * d) => k.val < d ∧ Function.update m i true k = true) := by
    simp [hi]
  rw [← Finset.card_erase_add_one hmem]
  congr 2
  ext k
  simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases hki : k = i
  · subst hki; simp [hmi]
  · simp [hki]

lemma antiDeg_update_true_lt {d : ℕ} (m : BitMask (2 * d)) (i : Fin (2 * d))
    (hi : i.val < d) :
    antiDeg d (Function.update m i true) = antiDeg d m := by
  dsimp [antiDeg]
  congr 1
  ext k
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases hki : k = i
  · subst hki
    have hnot : ¬ d ≤ k.val := not_le.mpr hi
    simp [hnot]
  · simp [hki]

lemma holoDeg_update_true_ge {d : ℕ} (m : BitMask (2 * d)) (i : Fin (2 * d))
    (hi : d ≤ i.val) :
    holoDeg d (Function.update m i true) = holoDeg d m := by
  dsimp [holoDeg]
  congr 1
  ext k
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases hki : k = i
  · subst hki
    have hnot : ¬ k.val < d := not_lt.mpr hi
    simp [hnot]
  · simp [hki]

lemma antiDeg_update_true_ge {d : ℕ} (m : BitMask (2 * d)) (i : Fin (2 * d))
    (hi : d ≤ i.val) (hmi : m i = false) :
    antiDeg d (Function.update m i true) = antiDeg d m + 1 := by
  dsimp [antiDeg]
  have hmem : i ∈ Finset.univ.filter
      (fun k : Fin (2 * d) => d ≤ k.val ∧ Function.update m i true k = true) := by
    simp [hi]
  rw [← Finset.card_erase_add_one hmem]
  congr 2
  ext k
  simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases hki : k = i
  · subst hki; simp [hmi]
  · simp [hki]

theorem coordDolbeaultEquiv_monomialSuffix_bidegree
    (Λ : Submodule ℤ W) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    {d : ℕ} (B : Module.Basis (Fin d) ℂ W) (m : BitMask (2 * d)) :
    ∀ (t : ℕ) (ht : t ≤ 2 * d),
      ∃ α : TorusDolbeaultCohomology Λ
          (holoDeg d (maskAbove (2 * d) (2 * d - t) m))
          (antiDeg d (maskAbove (2 * d) (2 * d - t) m)),
        coordDolbeaultEquiv Λ B (monomialSuffix ℂ d m t ht) =
          torusTotalDolbeaultLof Λ
            (holoDeg d (maskAbove (2 * d) (2 * d - t) m))
            (antiDeg d (maskAbove (2 * d) (2 * d - t) m)) α
  | 0, _ => by
    have hempty : maskAbove (2 * d) (2 * d - 0) m = emptyMask (2 * d) := by
      funext k
      have hk : ¬ 2 * d ≤ k.val := not_le.mpr k.isLt
      simp [maskAbove, emptyMask, hk]
    rw [hempty, holoDeg_emptyMask, antiDeg_emptyMask]
    refine ⟨torusDolbeaultUnit Λ, ?_⟩
    change coordDolbeaultEquiv Λ B 1 = _
    rw [coordDolbeaultEquiv_one]
    rfl
  | t + 1, ht => by
    let idx : Fin (2 * d) := ⟨2 * d - (t + 1), by omega⟩
    let s : BitMask (2 * d) := maskAbove (2 * d) (2 * d - t) m
    obtain ⟨α, hα⟩ := coordDolbeaultEquiv_monomialSuffix_bidegree Λ B m t (by omega)
    change ∃ β, coordDolbeaultEquiv Λ B
        (if m idx = true then stdExtGen ℂ d idx * monomialSuffix ℂ d m t (by omega)
         else monomialSuffix ℂ d m t (by omega)) = _
    by_cases hmidx : m idx = true
    · rw [ite_eq_left hmidx]
      have hs_idx : s idx = false := by
        have hnot : ¬ 2 * d - t ≤ idx.val := by dsimp [idx]; omega
        simp [s, maskAbove, hnot]
      have hmask_upd : maskAbove (2 * d) (2 * d - (t + 1)) m = Function.update s idx true := by
        funext k
        by_cases hki : k = idx
        · subst hki
          have hle : 2 * d - (t + 1) ≤ idx.val := le_refl _
          simp [maskAbove, hle, hmidx]
        · rw [Function.update_of_ne hki]
          dsimp [s, maskAbove]
          have hiff : (2 * d - (t + 1) ≤ k.val) ↔ (2 * d - t ≤ k.val) := by
            have hkne : k.val ≠ 2 * d - (t + 1) := fun h => hki (Fin.ext h)
            omega
          by_cases hle : 2 * d - t ≤ k.val
          · rw [ite_eq_left (hiff.mpr hle), ite_eq_left hle]
          · rw [ite_eq_right (mt hiff.mp hle), ite_eq_right hle]
      rw [hmask_upd]
      have hmul : coordDolbeaultEquiv Λ B (stdExtGen ℂ d idx * monomialSuffix ℂ d m t (by omega)) =
          torusTotalOneWedge Λ (coordPairToInvOneFormsEquiv B (cotangentStdVec d idx))
            (coordDolbeaultEquiv Λ B (monomialSuffix ℂ d m t (by omega))) := by
        simp only [coordDolbeaultEquiv_apply]
        change torusExteriorToDolbeault Λ
          (coordToInvExterior B (ExteriorAlgebra.ι ℂ (cotangentStdVec d idx) *
            monomialSuffix ℂ d m t (by omega))) = _
        rw [map_mul]
        have hι : coordToInvExterior B (ExteriorAlgebra.ι ℂ (cotangentStdVec d idx)) =
            ExteriorAlgebra.ι ℂ (coordPairToInvOneFormsEquiv B (cotangentStdVec d idx)) := by
          simp [coordToInvExterior, coordToInvExteriorEquiv, exteriorAlgebraMapEquiv]
          rfl
        rw [hι, torusExteriorToDolbeault_ι_mul']
        rfl
      rw [hmul, hα]
      by_cases hlt : idx.val < d
      · rw [holoDeg_update_true_lt s idx hlt hs_idx, antiDeg_update_true_lt s idx hlt]
        have hpair : coordPairToInvOneFormsEquiv B (cotangentStdVec (K := ℂ) d idx) =
            (coordHoloCovector B (Pi.single ⟨idx.val, hlt⟩ 1), 0) := by
          dsimp [cotangentStdVec]
          rw [dite_eq_left hlt]
          ext <;> simp [coordPairToInvOneFormsEquiv]
        rw [hpair]
        refine ⟨torusDolbeaultHoloWedge Λ _ _ (coordHoloCovector B (Pi.single ⟨idx.val, hlt⟩ 1)) α, ?_⟩
        change (torusTotalHoloWedge Λ _ + torusTotalAntiWedge Λ 0) _ = _
        rw [(torusTotalAntiWedge Λ).map_zero, add_zero, torusTotalHoloWedge_lof]
      · have hge : d ≤ idx.val := le_of_not_gt hlt
        rw [holoDeg_update_true_ge s idx hge, antiDeg_update_true_ge s idx hge hs_idx]
        have hpair : coordPairToInvOneFormsEquiv B (cotangentStdVec (K := ℂ) d idx) =
            (0, coordAntiCovector B (Pi.single ⟨idx.val - d, by omega⟩ 1)) := by
          dsimp [cotangentStdVec]
          rw [dite_eq_right hlt]
          ext <;> simp [coordPairToInvOneFormsEquiv]
        rw [hpair]
        refine ⟨torusDolbeaultAntiWedge Λ _ _
          (coordAntiCovector B (Pi.single ⟨idx.val - d, by omega⟩ 1)) α, ?_⟩
        change (torusTotalHoloWedge Λ 0 + torusTotalAntiWedge Λ _) _ = _
        rw [(torusTotalHoloWedge Λ).map_zero, zero_add, torusTotalAntiWedge_lof]
    · rw [ite_eq_right hmidx]
      have hmfls : m idx = false := Bool.eq_false_iff.mpr hmidx
      have hmask_eq : maskAbove (2 * d) (2 * d - (t + 1)) m = s := by
        funext k
        dsimp [s, maskAbove]
        by_cases hki : k = idx
        · subst hki
          have hnot : ¬ 2 * d - t ≤ idx.val := by dsimp [idx]; omega
          have hle : 2 * d - (t + 1) ≤ idx.val := le_refl _
          simp [hnot, hle, hmfls]
        · have hiff : (2 * d - (t + 1) ≤ k.val) ↔ (2 * d - t ≤ k.val) := by
            have hkne : k.val ≠ 2 * d - (t + 1) := fun h => hki (Fin.ext h)
            omega
          by_cases hle : 2 * d - t ≤ k.val
          · rw [ite_eq_left (hiff.mpr hle), ite_eq_left hle]
          · rw [ite_eq_right (mt hiff.mp hle), ite_eq_right hle]
      rw [hmask_eq]
      exact ⟨α, hα⟩

/-- Every Grassmann basis monomial `monomialOfMask ℂ d m` lands in pure Dolbeault bidegree
`(holoDeg d m, antiDeg d m)` under `coordDolbeaultEquiv Λ B`. -/
theorem coordDolbeaultEquiv_monomialOfMask_bidegree
    (Λ : Submodule ℤ W) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    {d : ℕ} (B : Module.Basis (Fin d) ℂ W) (m : BitMask (2 * d)) :
    ∃ α : TorusDolbeaultCohomology Λ (holoDeg d m) (antiDeg d m),
      coordDolbeaultEquiv Λ B (monomialOfMask ℂ d m) =
        torusTotalDolbeaultLof Λ (holoDeg d m) (antiDeg d m) α := by
  have hcast : ∀ {p₁ p₂ q₁ q₂ : ℕ} (hp : p₁ = p₂) (hq : q₁ = q₂)
      (α : TorusDolbeaultCohomology Λ p₁ q₁),
      ∃ β : TorusDolbeaultCohomology Λ p₂ q₂,
        torusTotalDolbeaultLof Λ p₁ q₁ α = torusTotalDolbeaultLof Λ p₂ q₂ β := by
    rintro p₁ p₂ q₁ q₂ rfl rfl α
    exact ⟨α, rfl⟩
  have hmask : maskAbove (2 * d) (2 * d - 2 * d) m = m := by
    funext k; simp [maskAbove]
  obtain ⟨α₀, hα₀⟩ := coordDolbeaultEquiv_monomialSuffix_bidegree Λ B m (2 * d) (le_refl _)
  obtain ⟨β, hβ⟩ := hcast (congrArg (holoDeg d) hmask) (congrArg (antiDeg d) hmask) α₀
  exact ⟨β, hα₀.trans hβ⟩

lemma holoDeg_add_antiDeg_eq_zero_iff {d : ℕ} (m : BitMask (2 * d)) :
    (holoDeg d m = 0 ∧ antiDeg d m = 0) ↔ m = emptyMask (2 * d) := by
  constructor
  · rintro ⟨hh, ha⟩
    funext k
    dsimp [emptyMask]
    by_contra hk
    have hkt : m k = true := by cases h : m k <;> simp_all
    by_cases hlt : k.val < d
    · have hmem : k ∈ Finset.univ.filter (fun j : Fin (2 * d) => j.val < d ∧ m j = true) := by
        simp [hlt, hkt]
      have hpos : 0 < holoDeg d m := Finset.card_pos.mpr ⟨k, hmem⟩
      omega
    · have hge : d ≤ k.val := le_of_not_gt hlt
      have hmem : k ∈ Finset.univ.filter (fun j : Fin (2 * d) => d ≤ j.val ∧ m j = true) := by
        simp [hge, hkt]
      have hpos : 0 < antiDeg d m := Finset.card_pos.mpr ⟨k, hmem⟩
      omega
  · rintro rfl
    exact ⟨holoDeg_emptyMask d, antiDeg_emptyMask d⟩

/-- `dolbeaultDegreeZero Λ` on `coordDolbeaultEquiv Λ B x` extracts the empty-mask Grassmann
coefficient `toGrassmann ℂ d x (emptyMask (2 * d))`. -/
theorem dolbeaultDegreeZero_coord
    (Λ : Submodule ℤ W) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    {d : ℕ} (B : Module.Basis (Fin d) ℂ W) (x : DolbeaultCohomology ℂ d) :
    dolbeaultDegreeZero Λ (coordDolbeaultEquiv Λ B x) =
      toGrassmann ℂ d x (emptyMask (2 * d)) := by
  conv_lhs => rw [← fromGrassmann_toGrassmann x, fromGrassmann_apply, map_sum, map_sum]
  rw [Finset.sum_eq_single (emptyMask (2 * d))]
  · rw [map_smul, map_smul, smul_eq_mul]
    have hempty : monomialOfMask ℂ d (emptyMask (2 * d)) = 1 := by
      dsimp [monomialOfMask]
      have h1 : ∀ (t : ℕ) (ht : t ≤ 2 * d),
          monomialSuffix ℂ d (emptyMask (2 * d)) t ht = 1 := by
        intro t ht
        induction t with
        | zero => rfl
        | succ t ih => simp [monomialSuffix, emptyMask, ih (by omega)]
      exact h1 (2 * d) (le_refl _)
    rw [hempty, coordDolbeaultEquiv_one]
    have hunit : dolbeaultDegreeZero Λ (torusTotalUnit Λ) = 1 := by
      unfold dolbeaultDegreeZero torusTotalUnit torusTotalDolbeaultLof
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [DirectSum.lof_eq_of, DirectSum.of_eq_same, ← torusDolbeaultEquiv_apply,
        (torusDolbeaultEquiv Λ 0 0).symm_apply_apply]
      rfl
    rw [hunit, mul_one]
  · intro m _ hm
    rw [map_smul, map_smul, smul_eq_mul]
    obtain ⟨α, hα⟩ := coordDolbeaultEquiv_monomialOfMask_bidegree Λ B m
    rw [hα]
    have hne : (holoDeg d m, antiDeg d m) ≠ (0, 0) := by
      intro h0
      exact hm ((holoDeg_add_antiDeg_eq_zero_iff m).mp ⟨Prod.mk.inj h0 |>.1, Prod.mk.inj h0 |>.2⟩)
    have hzero : dolbeaultDegreeZero Λ
        (torusTotalDolbeaultLof Λ (holoDeg d m) (antiDeg d m) α) = 0 := by
      unfold dolbeaultDegreeZero torusTotalDolbeaultLof
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [DirectSum.lof_eq_of, DirectSum.of_eq_of_ne _ _ _ (Ne.symm hne), LinearEquiv.map_zero]
      rfl
    rw [hzero, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- `dolbeaultTotalDegreePart Λ k` filters Grassmann coordinates by `holoDeg d m + antiDeg d m = k`. -/
theorem toGrassmann_dolbeaultTotalDegreePart_coord
    (Λ : Submodule ℤ W) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    {d : ℕ} (B : Module.Basis (Fin d) ℂ W) (k : ℕ)
    (x : DolbeaultCohomology ℂ d) (m : BitMask (2 * d)) :
    toGrassmann ℂ d ((coordDolbeaultEquiv Λ B).symm
        (dolbeaultTotalDegreePart Λ k (coordDolbeaultEquiv Λ B x))) m =
      if holoDeg d m + antiDeg d m = k then toGrassmann ℂ d x m else 0 := by
  have hmono : ∀ s : BitMask (2 * d),
      (coordDolbeaultEquiv Λ B).symm
        (dolbeaultTotalDegreePart Λ k (coordDolbeaultEquiv Λ B (monomialOfMask ℂ d s))) =
      if holoDeg d s + antiDeg d s = k then monomialOfMask ℂ d s else 0 := by
    intro s
    obtain ⟨α, hα⟩ := coordDolbeaultEquiv_monomialOfMask_bidegree Λ B s
    rw [hα]
    unfold dolbeaultTotalDegreePart torusTotalDolbeaultLof
    rw [DirectSum.toModule_lof]
    by_cases hsk : holoDeg d s + antiDeg d s = k
    · rw [ite_eq_left hsk, ite_eq_left hsk]
      change (coordDolbeaultEquiv Λ B).symm
        (torusTotalDolbeaultLof Λ (holoDeg d s) (antiDeg d s) α) = _
      rw [← hα, (coordDolbeaultEquiv Λ B).symm_apply_apply]
    · rw [ite_eq_right hsk, ite_eq_right hsk, LinearMap.zero_apply, LinearEquiv.map_zero]
  let F : DolbeaultCohomology ℂ d →ₗ[ℂ] GrassmannSpace ℂ (2 * d) :=
    (toGrassmann ℂ d).comp
      ((coordDolbeaultEquiv Λ B).symm.toLinearMap.comp
        ((dolbeaultTotalDegreePart Λ k).comp (coordDolbeaultEquiv Λ B).toLinearMap))
  change F x m = _
  conv_lhs => rw [← fromGrassmann_toGrassmann x, fromGrassmann_apply]
  rw [map_sum F, Finset.sum_apply, Finset.sum_eq_single m]
  · rw [map_smul F, Pi.smul_apply, smul_eq_mul]
    change toGrassmann ℂ d x m * toGrassmann ℂ d
        ((coordDolbeaultEquiv Λ B).symm
          (dolbeaultTotalDegreePart Λ k (coordDolbeaultEquiv Λ B (monomialOfMask ℂ d m)))) m = _
    rw [hmono m]
    by_cases hmk : holoDeg d m + antiDeg d m = k
    · rw [ite_eq_left hmk, ite_eq_left hmk, toGrassmann_monomialOfMask]
      simp [grassBasis]
    · rw [ite_eq_right hmk, ite_eq_right hmk, LinearMap.map_zero, Pi.zero_apply, mul_zero]
  · intro s _ hsm
    rw [map_smul F, Pi.smul_apply, smul_eq_mul]
    change toGrassmann ℂ d x s * toGrassmann ℂ d
        ((coordDolbeaultEquiv Λ B).symm
          (dolbeaultTotalDegreePart Λ k (coordDolbeaultEquiv Λ B (monomialOfMask ℂ d s)))) m = 0
    rw [hmono s]
    by_cases hsk : holoDeg d s + antiDeg d s = k
    · rw [ite_eq_left hsk, toGrassmann_monomialOfMask]
      simp [grassBasis, Ne.symm hsm]
    · rw [ite_eq_right hsk, LinearMap.map_zero, Pi.zero_apply, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- `mukaiDualInvolution Λ` multiplies each Grassmann coordinate `m` by
`(-1) ^ ((k * (k - 1)) / 2)` where `k = holoDeg d m + antiDeg d m`. -/
theorem toGrassmann_mukaiDualInvolution_coord
    (Λ : Submodule ℤ W) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    {d : ℕ} (B : Module.Basis (Fin d) ℂ W)
    (x : DolbeaultCohomology ℂ d) (m : BitMask (2 * d)) :
    toGrassmann ℂ d ((coordDolbeaultEquiv Λ B).symm
        (mukaiDualInvolution Λ (coordDolbeaultEquiv Λ B x))) m =
      ((-1 : ℂ) ^ (((holoDeg d m + antiDeg d m) * (holoDeg d m + antiDeg d m - 1)) / 2)) *
        toGrassmann ℂ d x m := by
  have hmono : ∀ s : BitMask (2 * d),
      (coordDolbeaultEquiv Λ B).symm
        (mukaiDualInvolution Λ (coordDolbeaultEquiv Λ B (monomialOfMask ℂ d s))) =
      ((-1 : ℂ) ^ (((holoDeg d s + antiDeg d s) * (holoDeg d s + antiDeg d s - 1)) / 2)) •
        monomialOfMask ℂ d s := by
    intro s
    obtain ⟨α, hα⟩ := coordDolbeaultEquiv_monomialOfMask_bidegree Λ B s
    rw [hα]
    unfold mukaiDualInvolution torusTotalDolbeaultLof
    rw [DirectSum.toModule_lof, LinearMap.smul_apply, LinearEquiv.map_smul]
    congr 1
    change (coordDolbeaultEquiv Λ B).symm
      (torusTotalDolbeaultLof Λ (holoDeg d s) (antiDeg d s) α) = _
    rw [← hα, (coordDolbeaultEquiv Λ B).symm_apply_apply]
  let F : DolbeaultCohomology ℂ d →ₗ[ℂ] GrassmannSpace ℂ (2 * d) :=
    (toGrassmann ℂ d).comp
      ((coordDolbeaultEquiv Λ B).symm.toLinearMap.comp
        ((mukaiDualInvolution Λ).comp (coordDolbeaultEquiv Λ B).toLinearMap))
  change F x m = _
  conv_lhs => rw [← fromGrassmann_toGrassmann x, fromGrassmann_apply]
  rw [map_sum F, Finset.sum_apply, Finset.sum_eq_single m]
  · rw [map_smul F, Pi.smul_apply, smul_eq_mul]
    change toGrassmann ℂ d x m * toGrassmann ℂ d
        ((coordDolbeaultEquiv Λ B).symm
          (mukaiDualInvolution Λ (coordDolbeaultEquiv Λ B (monomialOfMask ℂ d m)))) m = _
    rw [hmono m, LinearMap.map_smul, toGrassmann_monomialOfMask, Pi.smul_apply, smul_eq_mul]
    simp [grassBasis, mul_comm]
  · intro s _ hsm
    rw [map_smul F, Pi.smul_apply, smul_eq_mul]
    change toGrassmann ℂ d x s * toGrassmann ℂ d
        ((coordDolbeaultEquiv Λ B).symm
          (mukaiDualInvolution Λ (coordDolbeaultEquiv Λ B (monomialOfMask ℂ d s)))) m = 0
    rw [hmono s, LinearMap.map_smul, toGrassmann_monomialOfMask, Pi.smul_apply, smul_eq_mul]
    simp [grassBasis, Ne.symm hsm]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Extracting bidegree `(p, q)` in `TorusTotalDolbeault Λ` filters Grassmann coordinates by
`holoDeg d m = p ∧ antiDeg d m = q`. -/
theorem toGrassmann_bidegreeComponent_coord
    (Λ : Submodule ℤ W) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    {d : ℕ} (B : Module.Basis (Fin d) ℂ W) (p q : ℕ)
    (x : DolbeaultCohomology ℂ d) (m : BitMask (2 * d)) :
    toGrassmann ℂ d ((coordDolbeaultEquiv Λ B).symm
        (torusTotalDolbeaultLof Λ p q ((coordDolbeaultEquiv Λ B x) (p, q)))) m =
      if holoDeg d m = p ∧ antiDeg d m = q then toGrassmann ℂ d x m else 0 := by
  have hmono : ∀ s : BitMask (2 * d),
      (coordDolbeaultEquiv Λ B).symm
        (torusTotalDolbeaultLof Λ p q ((coordDolbeaultEquiv Λ B (monomialOfMask ℂ d s)) (p, q))) =
      if holoDeg d s = p ∧ antiDeg d s = q then monomialOfMask ℂ d s else 0 := by
    intro s
    obtain ⟨α, hα⟩ := coordDolbeaultEquiv_monomialOfMask_bidegree Λ B s
    rw [hα]
    by_cases hspq : holoDeg d s = p ∧ antiDeg d s = q
    · rcases hspq with ⟨rfl, rfl⟩
      simp only [and_self, ↓reduceIte]
      have hcomp : (torusTotalDolbeaultLof Λ (holoDeg d s) (antiDeg d s) α)
          (holoDeg d s, antiDeg d s) = α := by
        unfold torusTotalDolbeaultLof
        rw [DirectSum.lof_eq_of, DirectSum.of_eq_same]
      rw [hcomp, ← hα, (coordDolbeaultEquiv Λ B).symm_apply_apply]
    · rw [ite_eq_right hspq]
      have hne : (holoDeg d s, antiDeg d s) ≠ (p, q) := by
        rintro h; exact hspq ⟨Prod.mk.inj h |>.1, Prod.mk.inj h |>.2⟩
      have hcomp : (torusTotalDolbeaultLof Λ (holoDeg d s) (antiDeg d s) α) (p, q) = 0 := by
        unfold torusTotalDolbeaultLof
        rw [DirectSum.lof_eq_of, DirectSum.of_eq_of_ne _ _ _ (Ne.symm hne)]
      rw [hcomp, LinearMap.map_zero, LinearEquiv.map_zero]
  let compPQ : TorusTotalDolbeault Λ →ₗ[ℂ] TorusDolbeaultCohomology Λ p q :=
    DirectSum.component ℂ (ℕ × ℕ) (fun rs => TorusDolbeaultCohomology Λ rs.1 rs.2) (p, q)
  let F : DolbeaultCohomology ℂ d →ₗ[ℂ] GrassmannSpace ℂ (2 * d) :=
    (toGrassmann ℂ d).comp
      ((coordDolbeaultEquiv Λ B).symm.toLinearMap.comp
        ((torusTotalDolbeaultLof Λ p q).comp (compPQ.comp (coordDolbeaultEquiv Λ B).toLinearMap)))
  change F x m = _
  conv_lhs => rw [← fromGrassmann_toGrassmann x, fromGrassmann_apply]
  rw [map_sum F, Finset.sum_apply, Finset.sum_eq_single m]
  · rw [map_smul F, Pi.smul_apply, smul_eq_mul]
    change toGrassmann ℂ d x m * toGrassmann ℂ d
        ((coordDolbeaultEquiv Λ B).symm
          (torusTotalDolbeaultLof Λ p q
            ((coordDolbeaultEquiv Λ B (monomialOfMask ℂ d m)) (p, q)))) m = _
    rw [hmono m]
    by_cases hmpq : holoDeg d m = p ∧ antiDeg d m = q
    · rw [ite_eq_left hmpq, ite_eq_left hmpq, toGrassmann_monomialOfMask]
      simp [grassBasis]
    · rw [ite_eq_right hmpq, ite_eq_right hmpq, LinearMap.map_zero, Pi.zero_apply, mul_zero]
  · intro s _ hsm
    rw [map_smul F, Pi.smul_apply, smul_eq_mul]
    change toGrassmann ℂ d x s * toGrassmann ℂ d
        ((coordDolbeaultEquiv Λ B).symm
          (torusTotalDolbeaultLof Λ p q
            ((coordDolbeaultEquiv Λ B (monomialOfMask ℂ d s)) (p, q)))) m = 0
    rw [hmono s]
    by_cases hspq : holoDeg d s = p ∧ antiDeg d s = q
    · rw [ite_eq_left hspq, toGrassmann_monomialOfMask]
      simp [grassBasis, Ne.symm hsm]
    · rw [ite_eq_right hspq, LinearMap.map_zero, Pi.zero_apply, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

end AlgebraAndGradingBridge


/-! ### 3. Coordinate matrix bridges for `HT¹`, `kodairaSpencerKernel`, and `commutativeGerbyKernel` -/

section PolyvectorMatrixBridge

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedSpace ℂ W]
  [IsScalarTower ℝ ℂ W] [FiniteDimensional ℝ W]

/-- Ordered pairs `(p, q) ∈ Fin d × Fin d` with `p < q` (`d * (d - 1) / 2` pairs). -/
abbrev OrderedFinPair (d : ℕ) : Type := {pq : Fin d × Fin d // pq.1 < pq.2}

def finEquivPowersetCardOne (I : Type*) [DecidableEq I] :
    I ≃ Set.powersetCard I 1 :=
  Equiv.ofBijective (fun i => ⟨{i}, by simp⟩) ⟨by
    intro i j h
    have hval : ({i} : Finset I) = {j} := congrArg Subtype.val h
    exact Finset.singleton_injective hval, by
    intro s
    obtain ⟨i, hi⟩ := Finset.card_eq_one.mp s.2
    exact ⟨i, Subtype.ext hi.symm⟩⟩

def unitEquivPowersetCardZero (I : Type*) :
    Unit ≃ Set.powersetCard I 0 :=
  Equiv.ofBijective (fun _ => ⟨∅, by simp⟩) ⟨by
    intro a b _; cases a; cases b; rfl, by
    intro s
    have hs : s.1 = ∅ := Finset.card_eq_zero.mp s.2
    exact ⟨(), Subtype.ext hs.symm⟩⟩

def orderedFinPairEquivPowersetCardTwo (d : ℕ) :
    OrderedFinPair d ≃ Set.powersetCard (Fin d) 2 :=
  Equiv.ofBijective
    (fun pq => ⟨{pq.1.1, pq.1.2}, by simp [Finset.card_pair (ne_of_lt pq.2)]⟩)
    ⟨by
      rintro ⟨⟨p₁, q₁⟩, h₁⟩ ⟨⟨p₂, q₂⟩, h₂⟩ heq
      have hset : ({p₁, q₁} : Finset (Fin d)) = {p₂, q₂} := congrArg Subtype.val heq
      have hp₁ : p₁ = p₂ ∨ p₁ = q₂ := by
        have hm : p₁ ∈ ({p₂, q₂} : Finset (Fin d)) := hset ▸ Finset.mem_insert_self p₁ {q₁}
        simpa using hm
      have hq₁ : q₁ = p₂ ∨ q₁ = q₂ := by
        have hm : q₁ ∈ ({p₂, q₂} : Finset (Fin d)) :=
          hset ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self q₁)
        simpa using hm
      have hp₂ : p₂ = p₁ ∨ p₂ = q₁ := by
        have hm : p₂ ∈ ({p₁, q₁} : Finset (Fin d)) := hset.symm ▸ Finset.mem_insert_self p₂ {q₂}
        simpa using hm
      have hq₂ : q₂ = p₁ ∨ q₂ = q₁ := by
        have hm : q₂ ∈ ({p₁, q₁} : Finset (Fin d)) :=
          hset.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self q₂)
        simpa using hm
      apply Subtype.ext
      apply Prod.ext
      · rcases hp₁ with rfl | rfl
        · rfl
        · rcases hp₂ with h | h
          · exact h.symm
          · exfalso; exact lt_asymm h₁ (h ▸ h₂)
      · rcases hq₁ with rfl | rfl
        · rcases hq₂ with h | h
          · exfalso; exact lt_asymm h₁ (h ▸ h₂)
          · exact h.symm
        · rfl,
     by
      intro s
      obtain ⟨x, y, hxy, hs⟩ := Finset.card_eq_two.mp s.2
      rcases lt_or_gt_of_ne hxy with hlt | hgt
      · exact ⟨⟨(x, y), hlt⟩, Subtype.ext hs.symm⟩
      · refine ⟨⟨(y, x), hgt⟩, Subtype.ext ?_⟩
        dsimp
        rw [Finset.pair_comm]
        exact hs.symm⟩

/-- Whenever `torusHochschildContractionRank Λ 1 γ = 2 * d` on a `d`-dimensional compact complex
torus, `torusHochschildContraction Λ 1 γ` is injective. -/
theorem torusHochschildContraction_one_injective_of_rank
    (Λ : Submodule ℤ W) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    {d : ℕ} (B : Module.Basis (Fin d) ℂ W)
    (γ : TorusTotalDolbeault Λ)
    (hrk : torusHochschildContractionRank Λ 1 γ = 2 * d) :
    Function.Injective (torusHochschildContraction Λ 1 γ) := by
  let x : DolbeaultCohomology ℂ d := (coordDolbeaultEquiv Λ B).symm γ
  have hγ : γ = coordDolbeaultEquiv Λ B x := ((coordDolbeaultEquiv Λ B).apply_symm_apply γ).symm
  rw [hγ] at hrk ⊢
  rw [torusHochschildContractionRank_eq_coord Λ B 1 x] at hrk
  let bDual : Module.Basis (Fin d) ℂ (Module.Dual ℂ (Fin d → ℂ)) :=
    (Pi.basisFun ℂ (Fin d)).dualBasis
  let bGen : Module.Basis (Fin (d + d)) ℂ (CoordHochschildGen ℂ d) :=
    (bDual.prod (Pi.basisFun ℂ (Fin d))).reindex finSumFinEquiv
  let bPow1 := bGen.exteriorPower 1
  have : FiniteDimensional ℂ ↥(⋀[ℂ]^1 (CoordHochschildGen ℂ d)) :=
    bPow1.finiteDimensional_of_finite
  have hdim : Module.finrank ℂ ↥(⋀[ℂ]^1 (CoordHochschildGen ℂ d)) = 2 * d := by
    rw [Module.finrank_eq_card_basis bPow1,
      ← Fintype.card_congr (finEquivPowersetCardOne (Fin (d + d))),
      Fintype.card_fin, two_mul]
  have hrn := LinearMap.finrank_range_add_finrank_ker (coordHochschildContraction 1 x)
  unfold coordHochschildContractionRank at hrk
  rw [hrk, hdim] at hrn
  have hker0 : Module.finrank ℂ (LinearMap.ker (coordHochschildContraction 1 x)) = 0 := by
    omega
  have hsub_ker : Subsingleton (LinearMap.ker (coordHochschildContraction 1 x)) :=
    Module.finrank_zero_iff.mp hker0
  have hinj_coord : Function.Injective (coordHochschildContraction 1 x) := by
    intro w₁ w₂ hw
    have hmem : w₁ - w₂ ∈ LinearMap.ker (coordHochschildContraction 1 x) := by
      rw [LinearMap.mem_ker, map_sub, hw, sub_self]
    have h0 : (⟨w₁ - w₂, hmem⟩ : LinearMap.ker (coordHochschildContraction 1 x)) = 0 :=
      Subsingleton.elim _ _
    exact sub_eq_zero.mp (congrArg Subtype.val h0)
  let eGrade := Hochschild.exteriorGeneratorEquiv (coordPairToTorusHochschildEquiv B) 1
  have hcomp : ∀ w : ↥(⋀[ℂ]^1 (CoordHochschildGen ℂ d)),
      torusHochschildContraction Λ 1 (coordDolbeaultEquiv Λ B x) (eGrade w) =
        coordDolbeaultEquiv Λ B (coordHochschildContraction 1 x w) := by
    intro w
    rw [torusHochschildContraction_apply, coordDolbeaultEquiv_apply, coordDolbeaultEquiv_apply]
    change torusHochschildAction Λ
        ((exteriorPower.map 1 (coordPairToTorusHochschildEquiv B).toLinearMap w).val)
        (coordDolbeaultMap Λ B x) =
      coordDolbeaultMap Λ B (coordHochschildAction w.val x)
    rw [exteriorPower.coe_map]
    exact (torusCoordHKR_intertwines Λ B w.val x).symm
  intro u₁ u₂ hu
  have hw : eGrade.symm u₁ = eGrade.symm u₂ := by
    apply hinj_coord
    apply (coordDolbeaultEquiv Λ B).injective
    rw [← hcomp, ← hcomp, eGrade.apply_symm_apply, eGrade.apply_symm_apply, hu]
  exact eGrade.symm.injective hw

/-- Degree-`(1, 1)` coordinate Kodaira–Spencer polyvector `∑_{a, b} M_{a b} (v̄_b * ∂_a)`. -/
def ksCoordPoly {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) : CoordHochschildPolyvectors ℂ d :=
  ∑ a : Fin d, ∑ b : Fin d,
    M a b • (ExteriorAlgebra.ι ℂ ((0 : Module.Dual ℂ (Fin d → ℂ)), Pi.single b (1 : ℂ)) *
      ExteriorAlgebra.ι ℂ (LinearMap.proj a, (0 : Fin d → ℂ)))

/-- Degree-`(2, 0)` coordinate gerby `(0, 2)`-polyvector `∑_{p < q} c_{p q} (v̄_p * v̄_q)`. -/
def gerbyCoordPoly {d : ℕ} (c : OrderedFinPair d → ℂ) : CoordHochschildPolyvectors ℂ d :=
  ∑ pq : OrderedFinPair d,
    c pq • (ExteriorAlgebra.ι ℂ ((0 : Module.Dual ℂ (Fin d → ℂ)), Pi.single pq.1.1 (1 : ℂ)) *
      ExteriorAlgebra.ι ℂ ((0 : Module.Dual ℂ (Fin d → ℂ)), Pi.single pq.1.2 (1 : ℂ)))

def antiPowOne {d : ℕ} (B : Module.Basis (Fin d) ℂ W) (b : Fin d) :
    ↥(⋀[ℂ]^1 ↥(torusPureCovectors (E := W) 0 1)) :=
  exteriorPower.ιMulti ℂ 1 (fun _ => coordAntiCovector B (Pi.single b 1))

def tanPowOne {d : ℕ} (B : Module.Basis (Fin d) ℂ W) (a : Fin d) :
    ↥(⋀[ℂ]^1 W) :=
  exteriorPower.ιMulti ℂ 1 (fun _ => B a)

def antiPowTwo {d : ℕ} (B : Module.Basis (Fin d) ℂ W) (pq : OrderedFinPair d) :
    ↥(⋀[ℂ]^2 ↥(torusPureCovectors (E := W) 0 1)) :=
  exteriorPower.ιMulti ℂ 2
    ![coordAntiCovector B (Pi.single pq.1.1 1), coordAntiCovector B (Pi.single pq.1.2 1)]

omit [NormedSpace ℝ W] [IsScalarTower ℝ ℂ W] [FiniteDimensional ℝ W] in
def tanPowZero (W : Type*) [NormedAddCommGroup W] [NormedSpace ℂ W] :
    ↥(⋀[ℂ]^0 W) :=
  exteriorPower.ιMulti ℂ 0 Fin.elim0

/-- Coordinate matrix realization map `Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] HT^{1, 1}_∂̄(W ⧸ Λ)`. -/
def ksMatrixToPolyvector
    (Λ : Submodule ℤ W) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    {d : ℕ} (B : Module.Basis (Fin d) ℂ W) :
    Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] TorusPolyvectorDolbeaultCohomology Λ 1 1 where
  toFun M :=
    ∑ a : Fin d, ∑ b : Fin d,
      M a b • torusPolyvectorDolbeaultTensorEquiv Λ 1 1
        ((antiPowerToDolbeaultEquiv Λ 1 (antiPowOne B b)) ⊗ₜ[ℂ] (tanPowOne B a))
  map_add' M₁ M₂ := by
    simp only [Matrix.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' r M := by
    simp only [Matrix.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply, Finset.smul_sum]

/-- Coordinate skew-vector realization map `(OrderedFinPair d → ℂ) →ₗ[ℂ] HT^{2, 0}_∂̄(W ⧸ Λ)`. -/
def gerbyToPolyvector
    (Λ : Submodule ℤ W) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    {d : ℕ} (B : Module.Basis (Fin d) ℂ W) :
    (OrderedFinPair d → ℂ) →ₗ[ℂ] TorusPolyvectorDolbeaultCohomology Λ 2 0 where
  toFun c :=
    ∑ pq : OrderedFinPair d,
      c pq • torusPolyvectorDolbeaultTensorEquiv Λ 2 0
        ((antiPowerToDolbeaultEquiv Λ 2 (antiPowTwo B pq)) ⊗ₜ[ℂ] (tanPowZero W))
  map_add' c₁ c₂ := by
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' r c := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply, Finset.smul_sum]

omit [NormedSpace ℝ W] [IsScalarTower ℝ ℂ W] [FiniteDimensional ℝ W] in
lemma coordTangentVec_proj {d : ℕ} (B : Module.Basis (Fin d) ℂ W) (a : Fin d) :
    coordTangentVec B (LinearMap.proj a) = B a := by
  have hvec : coordTangentVec B (LinearMap.proj a) =
      ∑ j : Fin d, (LinearMap.proj a : Module.Dual ℂ (Fin d → ℂ)) (Pi.single j 1) • B j := by
    simp [coordTangentVec, coordTangentVecEquiv, Module.Basis.equivFun_symm_apply,
      Module.Basis.equivFun_apply]
  rw [hvec, Finset.sum_eq_single a]
  · simp
  · intro j _ hja
    simp [Pi.single_eq_of_ne (Ne.symm hja)]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem torusPolyvectorToHochschild_ksMatrix
    (Λ : Submodule ℤ W) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    {d : ℕ} (B : Module.Basis (Fin d) ℂ W) (M : Matrix (Fin d) (Fin d) ℂ) :
    torusPolyvectorToHochschildEquiv Λ
        (DirectSum.lof ℂ (ℕ × ℕ)
          (fun pq => TorusPolyvectorDolbeaultCohomology Λ pq.1 pq.2) (1, 1)
          (ksMatrixToPolyvector Λ B M)) =
      coordToTorusHochschild B (ksCoordPoly M) := by
  let F : TorusPolyvectorDolbeaultCohomology Λ 1 1 →ₗ[ℂ] TorusHochschildPolyvectors W :=
    (torusPolyvectorToHochschildEquiv Λ).toLinearMap.comp
      (DirectSum.lof ℂ (ℕ × ℕ)
        (fun pq => TorusPolyvectorDolbeaultCohomology Λ pq.1 pq.2) (1, 1))
  change F (ksMatrixToPolyvector Λ B M) = coordToTorusHochschild B (ksCoordPoly M)
  dsimp only [ksMatrixToPolyvector, ksCoordPoly, LinearMap.coe_mk, AddHom.coe_mk]
  rw [map_sum F, map_sum (coordToTorusHochschild B)]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_sum F, map_sum (coordToTorusHochschild B)]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [map_smul F, map_smul (coordToTorusHochschild B)]
  change (M a b) • torusPolyvectorToHochschildEquiv Λ
      (DirectSum.lof ℂ (ℕ × ℕ)
        (fun pq => TorusPolyvectorDolbeaultCohomology Λ pq.1 pq.2) (1, 1)
        (torusPolyvectorDolbeaultTensorEquiv Λ 1 1
          ((antiPowerToDolbeaultEquiv Λ 1 (antiPowOne B b)) ⊗ₜ[ℂ] (tanPowOne B a)))) = _
  rw [torusPolyvectorToHochschildEquiv_lof, polyvectorBidegreeToHochschildPower_tmul,
    (antiPowerToDolbeaultEquiv Λ 1).symm_apply_apply, map_mul]
  congr 1
  have hanti_val : (antiPowOne B b).val =
      ExteriorAlgebra.ι ℂ (coordAntiCovector B (Pi.single b 1)) := by
    change ExteriorAlgebra.ιMulti ℂ 1 _ = _
    simp [ExteriorAlgebra.ιMulti_succ_apply]
  have htan_val : (tanPowOne B a).val = ExteriorAlgebra.ι ℂ (B a) := by
    change ExteriorAlgebra.ιMulti ℂ 1 _ = _
    simp [ExteriorAlgebra.ιMulti_succ_apply]
  rw [hanti_val, htan_val, ExteriorAlgebra.map_apply_ι, ExteriorAlgebra.map_apply_ι]
  congr 1
  · simp [coordToTorusHochschild, coordToTorusHochschildEquiv, exteriorAlgebraMapEquiv,
      coordPairToTorusHochschildEquiv]
    change (0, coordAntiCovector B (Pi.single b 1)) =
      ((coordTangentVecEquiv B).prodCongr (coordAntiCovectorEquiv B)) (0, Pi.single b 1)
    simp
  · simp [coordToTorusHochschild, coordToTorusHochschildEquiv, exteriorAlgebraMapEquiv,
      coordPairToTorusHochschildEquiv]
    change (B a, (0 : ↥(torusPureCovectors (E := W) 0 1))) =
      ((coordTangentVecEquiv B).prodCongr (coordAntiCovectorEquiv B)) (LinearMap.proj a, 0)
    simpa [coordTangentVec] using (coordTangentVec_proj B a).symm

theorem torusPolyvectorToHochschild_gerby
    (Λ : Submodule ℤ W) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    {d : ℕ} (B : Module.Basis (Fin d) ℂ W) (c : OrderedFinPair d → ℂ) :
    torusPolyvectorToHochschildEquiv Λ
        (DirectSum.lof ℂ (ℕ × ℕ)
          (fun pq => TorusPolyvectorDolbeaultCohomology Λ pq.1 pq.2) (2, 0)
          (gerbyToPolyvector Λ B c)) =
      coordToTorusHochschild B (gerbyCoordPoly c) := by
  let F : TorusPolyvectorDolbeaultCohomology Λ 2 0 →ₗ[ℂ] TorusHochschildPolyvectors W :=
    (torusPolyvectorToHochschildEquiv Λ).toLinearMap.comp
      (DirectSum.lof ℂ (ℕ × ℕ)
        (fun pq => TorusPolyvectorDolbeaultCohomology Λ pq.1 pq.2) (2, 0))
  change F (gerbyToPolyvector Λ B c) = coordToTorusHochschild B (gerbyCoordPoly c)
  dsimp only [gerbyToPolyvector, gerbyCoordPoly, LinearMap.coe_mk, AddHom.coe_mk]
  rw [map_sum F, map_sum (coordToTorusHochschild B)]
  refine Finset.sum_congr rfl fun pq _ => ?_
  rw [map_smul F, map_smul (coordToTorusHochschild B)]
  change (c pq) • torusPolyvectorToHochschildEquiv Λ
      (DirectSum.lof ℂ (ℕ × ℕ)
        (fun pq' => TorusPolyvectorDolbeaultCohomology Λ pq'.1 pq'.2) (2, 0)
        (torusPolyvectorDolbeaultTensorEquiv Λ 2 0
          ((antiPowerToDolbeaultEquiv Λ 2 (antiPowTwo B pq)) ⊗ₜ[ℂ] (tanPowZero W)))) = _
  rw [torusPolyvectorToHochschildEquiv_lof, polyvectorBidegreeToHochschildPower_tmul,
    (antiPowerToDolbeaultEquiv Λ 2).symm_apply_apply, map_mul]
  congr 1
  have hanti_val : (antiPowTwo B pq).val =
      ExteriorAlgebra.ι ℂ (coordAntiCovector B (Pi.single pq.1.1 1)) *
        ExteriorAlgebra.ι ℂ (coordAntiCovector B (Pi.single pq.1.2 1)) := by
    change ExteriorAlgebra.ιMulti ℂ 2 _ = _
    simp [ExteriorAlgebra.ιMulti_succ_apply, Matrix.vecTail]
  have htan_val : (tanPowZero W).val = 1 := by
    change ExteriorAlgebra.ιMulti ℂ 0 _ = 1
    simp [ExteriorAlgebra.ιMulti_zero_apply]
  rw [hanti_val, htan_val, map_one, mul_one, map_mul,
    ExteriorAlgebra.map_apply_ι, ExteriorAlgebra.map_apply_ι]
  congr 1
  · simp [coordToTorusHochschild, coordToTorusHochschildEquiv, exteriorAlgebraMapEquiv,
      coordPairToTorusHochschildEquiv]
    change (0, coordAntiCovector B (Pi.single pq.1.1 1)) =
      ((coordTangentVecEquiv B).prodCongr (coordAntiCovectorEquiv B)) (0, Pi.single pq.1.1 1)
    simp
  · simp [coordToTorusHochschild, coordToTorusHochschildEquiv, exteriorAlgebraMapEquiv,
      coordPairToTorusHochschildEquiv]
    change (0, coordAntiCovector B (Pi.single pq.1.2 1)) =
      ((coordTangentVecEquiv B).prodCongr (coordAntiCovectorEquiv B)) (0, Pi.single pq.1.2 1)
    simp

/-- `ksMatrixToPolyvector Λ B M` acts on `coordDolbeaultEquiv Λ B x` via `coordHochschildAction (ksCoordPoly M)`. -/
theorem torusPolyvectorTotalAction_ksMatrix_coord
    (Λ : Submodule ℤ W) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    {d : ℕ} (B : Module.Basis (Fin d) ℂ W)
    (M : Matrix (Fin d) (Fin d) ℂ) (x : DolbeaultCohomology ℂ d) :
    torusPolyvectorTotalAction Λ 1 1 (ksMatrixToPolyvector Λ B M) (coordDolbeaultEquiv Λ B x) =
      coordDolbeaultEquiv Λ B (coordHochschildAction (ksCoordPoly M) x) := by
  rw [← torusPolyvectorToHochschildEquiv_action Λ 1 1 (ksMatrixToPolyvector Λ B M),
    torusPolyvectorToHochschild_ksMatrix, coordDolbeaultEquiv_apply, coordDolbeaultEquiv_apply,
    torusCoordHKR_intertwines]

/-- `gerbyToPolyvector Λ B c` acts on `coordDolbeaultEquiv Λ B x` via `coordHochschildAction (gerbyCoordPoly c)`. -/
theorem torusPolyvectorTotalAction_gerby_coord
    (Λ : Submodule ℤ W) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    {d : ℕ} (B : Module.Basis (Fin d) ℂ W)
    (c : OrderedFinPair d → ℂ) (x : DolbeaultCohomology ℂ d) :
    torusPolyvectorTotalAction Λ 2 0 (gerbyToPolyvector Λ B c) (coordDolbeaultEquiv Λ B x) =
      coordDolbeaultEquiv Λ B (coordHochschildAction (gerbyCoordPoly c) x) := by
  rw [← torusPolyvectorToHochschildEquiv_action Λ 2 0 (gerbyToPolyvector Λ B c),
    torusPolyvectorToHochschild_gerby, coordDolbeaultEquiv_apply, coordDolbeaultEquiv_apply,
    torusCoordHKR_intertwines]

lemma toGrassmann_coordHochschildAction_tan {d : ℕ} (a : Fin d) (ω : DolbeaultCohomology ℂ d) :
    toGrassmann ℂ d
        (coordHochschildAction
          (ExteriorAlgebra.ι ℂ (LinearMap.proj a, (0 : Fin d → ℂ))) ω) =
      grassAnnihilate ⟨a.val, by omega⟩ (toGrassmann ℂ d ω) := by
  rw [coordHochschildAction, pairHochschildAction_ι]
  change toGrassmann ℂ d (coordHochschildGenOp (LinearMap.proj a, (0 : Fin d → ℂ)) ω) = _
  rw [coordHochschildGenOp_apply]
  have hzero : ((0 : HolCotangent ℂ d), (0 : AntiCotangent ℂ d)) = (0 : CotangentSpace ℂ d) := rfl
  simp only [hzero, map_zero, zero_mul, add_zero]
  exact toGrassmann_contractLeft_hol (K := ℂ) (d := d) a ω

lemma toGrassmann_coordHochschildAction_anti {d : ℕ} (b : Fin d) (ω : DolbeaultCohomology ℂ d) :
    toGrassmann ℂ d
        (coordHochschildAction
          (ExteriorAlgebra.ι ℂ ((0 : Module.Dual ℂ (Fin d → ℂ)), Pi.single b (1 : ℂ))) ω) =
      grassCreate ⟨d + b.val, by omega⟩ (toGrassmann ℂ d ω) := by
  rw [coordHochschildAction, pairHochschildAction_ι]
  change toGrassmann ℂ d
    (coordHochschildGenOp ((0 : Module.Dual ℂ (Fin d → ℂ)), Pi.single b (1 : ℂ)) ω) = _
  rw [coordHochschildGenOp_apply]
  have hlift : liftHolDual (0 : Module.Dual ℂ (HolCotangent ℂ d)) = 0 := by
    apply LinearMap.ext; intro x; rfl
  simp only [hlift, map_zero, LinearMap.zero_apply, zero_add]
  have hnot : ¬ (⟨d + b.val, by omega⟩ : Fin (2 * d)).val < d := by simp
  have hvec : ((0 : HolCotangent ℂ d), (Pi.single b (1 : ℂ) : AntiCotangent ℂ d)) =
      cotangentStdVec (K := ℂ) d ⟨d + b.val, by omega⟩ := by
    dsimp [cotangentStdVec]
    rw [dite_eq_right hnot]
    have hb : (⟨d + b.val - d, by omega⟩ : Fin d) = b := by ext; dsimp; omega
    rw [hb]
  rw [hvec, toGrassmann_mul, dolbeaultToGrassmannEnd_stdVec]

theorem ksMatrixToPolyvector_injective
    (Λ : Submodule ℤ W) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    {d : ℕ} (B : Module.Basis (Fin d) ℂ W) :
    Function.Injective (ksMatrixToPolyvector Λ B) := by
  intro M₁ M₂ hEq
  have hsub : ksMatrixToPolyvector Λ B (M₁ - M₂) = 0 := by
    rw [map_sub, hEq, sub_self]
  suffices hzero : M₁ - M₂ = 0 from sub_eq_zero.mp hzero
  let M := M₁ - M₂
  change M = 0
  ext a₀ b₀
  let ia₀ : Fin (2 * d) := ⟨a₀.val, by omega⟩
  let ib₀ : Fin (2 * d) := ⟨d + b₀.val, by omega⟩
  let m_in : BitMask (2 * d) := Function.update (emptyMask (2 * d)) ia₀ true
  let m_out : BitMask (2 * d) := Function.update (emptyMask (2 * d)) ib₀ true
  have hact0 : coordDolbeaultEquiv Λ B
      (coordHochschildAction (ksCoordPoly M) (monomialOfMask ℂ d m_in)) = 0 := by
    rw [← torusPolyvectorTotalAction_ksMatrix_coord, hsub, LinearMap.map_zero,
      LinearMap.zero_apply]
  have hact : toGrassmann ℂ d
      (coordHochschildAction (ksCoordPoly M) (monomialOfMask ℂ d m_in)) m_out = 0 := by
    rw [(coordDolbeaultEquiv Λ B).injective
      (hact0.trans (coordDolbeaultEquiv Λ B).map_zero.symm)]
    simp
  dsimp only [ksCoordPoly] at hact
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, map_mul,
    Module.End.mul_apply, toGrassmann_coordHochschildAction_anti,
    toGrassmann_coordHochschildAction_tan, toGrassmann_monomialOfMask,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hact
  rw [Finset.sum_eq_single a₀] at hact
  · rw [Finset.sum_eq_single b₀] at hact
    · have hann : grassAnnihilate ia₀ (grassBasis ℂ m_in) =
          grassBasis ℂ (emptyMask (2 * d)) := by
        funext s
        rw [grassAnnihilate_apply]
        by_cases hs : s ia₀ = false
        · rw [ite_eq_left hs]
          by_cases hse : s = emptyMask (2 * d)
          · subst hse
            have hcnt : countBelow ia₀ (emptyMask (2 * d)) = 0 := by
              dsimp [countBelow]
              rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
              intro j _; simp [emptyMask]
            simp [m_in, grassBasis, hcnt]
          · have hne : Function.update s ia₀ true ≠ m_in := by
              intro h; apply hse; funext k
              by_cases hk : k = ia₀
              · subst hk; simp [hs, emptyMask]
              · have := congrFun h k
                simpa [m_in, Function.update_of_ne hk] using this
            simp [grassBasis, hne, hse]
        · rw [ite_eq_right hs]
          have hse : s ≠ emptyMask (2 * d) := by
            intro h; subst h; simp [emptyMask] at hs
          simp [grassBasis, hse]
      have hcre : grassCreate ib₀ (grassBasis ℂ (emptyMask (2 * d))) m_out = 1 := by
        rw [grassCreate_grassBasis]
        have he0 : emptyMask (2 * d) ib₀ = false := rfl
        have hcnt : countBelow ib₀ (emptyMask (2 * d)) = 0 := by
          dsimp [countBelow]
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro j _; simp [emptyMask]
        simp [he0, hcnt, m_out, grassBasis]
      change M a₀ b₀ *
          (grassCreate ib₀ (grassAnnihilate ia₀ (grassBasis ℂ m_in)) m_out) = 0 at hact
      rw [hann, hcre, mul_one] at hact
      exact hact
    · intro b _ hbb₀
      have hann_zero_or : ∀ f : GrassmannSpace ℂ (2 * d),
          f = grassBasis ℂ (emptyMask (2 * d)) →
          grassCreate ⟨d + b.val, by omega⟩ f m_out = 0 := by
        intro f hf; subst hf
        rw [grassCreate_grassBasis]
        have he0 : emptyMask (2 * d) ⟨d + b.val, by omega⟩ = false := rfl
        have hne : m_out ≠ Function.update (emptyMask (2 * d)) ⟨d + b.val, by omega⟩ true := by
          intro h
          have hv := congrFun h ⟨d + b.val, by omega⟩
          have hne_idx : (⟨d + b.val, by omega⟩ : Fin (2 * d)) ≠ ib₀ := by
            intro hi
            apply hbb₀
            ext
            have := congrArg Fin.val hi
            dsimp [ib₀] at this
            omega
          simp [m_out, Function.update_of_ne hne_idx, emptyMask] at hv
        simp [he0, grassBasis, hne]
      have hann : grassAnnihilate ia₀ (grassBasis ℂ m_in) =
          grassBasis ℂ (emptyMask (2 * d)) := by
        funext s
        rw [grassAnnihilate_apply]
        by_cases hs : s ia₀ = false
        · rw [ite_eq_left hs]
          by_cases hse : s = emptyMask (2 * d)
          · subst hse
            have hcnt : countBelow ia₀ (emptyMask (2 * d)) = 0 := by
              dsimp [countBelow]
              rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
              intro j _; simp [emptyMask]
            simp [m_in, grassBasis, hcnt]
          · have hne : Function.update s ia₀ true ≠ m_in := by
              intro h; apply hse; funext k
              by_cases hk : k = ia₀
              · subst hk; simp [hs, emptyMask]
              · have := congrFun h k
                simpa [m_in, Function.update_of_ne hk] using this
            simp [grassBasis, hne, hse]
        · rw [ite_eq_right hs]
          have hse : s ≠ emptyMask (2 * d) := by
            intro h; subst h; simp [emptyMask] at hs
          simp [grassBasis, hse]
      change M a₀ b *
          (grassCreate ⟨d + b.val, by omega⟩
            (grassAnnihilate ia₀ (grassBasis ℂ m_in)) m_out) = 0
      rw [hann_zero_or _ hann, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro a _ haa₀
    refine Finset.sum_eq_zero fun b _ => ?_
    have hann0 : grassAnnihilate (K := ℂ) ⟨a.val, by omega⟩ (grassBasis ℂ m_in) = 0 := by
      funext s
      rw [grassAnnihilate_apply]
      split_ifs with hs
      · have hne : Function.update s ⟨a.val, by omega⟩ true ≠ m_in := by
          intro h
          have hv := congrFun h ⟨a.val, by omega⟩
          have hne_idx : (⟨a.val, by omega⟩ : Fin (2 * d)) ≠ ia₀ := by
            intro hi
            apply haa₀
            have hval : a.val = a₀.val := congrArg (fun x : Fin (2 * d) => x.val) hi
            exact Fin.ext hval
          simp [m_in, Function.update_of_ne hne_idx, emptyMask] at hv
        simp [grassBasis, hne]
      · rfl
    rw [hann0, LinearMap.map_zero, Pi.zero_apply, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem gerbyToPolyvector_injective
    (Λ : Submodule ℤ W) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    {d : ℕ} (B : Module.Basis (Fin d) ℂ W) :
    Function.Injective (gerbyToPolyvector Λ B) := by
  intro c₁ c₂ hEq
  have hsub : gerbyToPolyvector Λ B (c₁ - c₂) = 0 := by
    rw [map_sub, hEq, sub_self]
  suffices hzero : c₁ - c₂ = 0 from sub_eq_zero.mp hzero
  let c := c₁ - c₂
  change c = 0
  funext pq₀
  let ip₀ : Fin (2 * d) := ⟨d + pq₀.1.1.val, by omega⟩
  let iq₀ : Fin (2 * d) := ⟨d + pq₀.1.2.val, by omega⟩
  let m_out : BitMask (2 * d) :=
    Function.update (Function.update (emptyMask (2 * d)) iq₀ true) ip₀ true
  have hact0 : coordDolbeaultEquiv Λ B
      (coordHochschildAction (gerbyCoordPoly c) (monomialOfMask ℂ d (emptyMask (2 * d)))) = 0 := by
    rw [← torusPolyvectorTotalAction_gerby_coord, hsub, LinearMap.map_zero,
      LinearMap.zero_apply]
  have hact : toGrassmann ℂ d
      (coordHochschildAction (gerbyCoordPoly c) (monomialOfMask ℂ d (emptyMask (2 * d))))
      m_out = 0 := by
    rw [(coordDolbeaultEquiv Λ B).injective
      (hact0.trans (coordDolbeaultEquiv Λ B).map_zero.symm)]
    simp
  dsimp only [gerbyCoordPoly] at hact
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, map_mul,
    Module.End.mul_apply, toGrassmann_coordHochschildAction_anti,
    toGrassmann_monomialOfMask, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hact
  have hcreate_pair : ∀ pq : OrderedFinPair d,
      grassCreate (K := ℂ) ⟨d + pq.1.1.val, by omega⟩
        (grassCreate ⟨d + pq.1.2.val, by omega⟩ (grassBasis ℂ (emptyMask (2 * d)))) =
      grassBasis ℂ
        (Function.update
          (Function.update (emptyMask (2 * d)) ⟨d + pq.1.2.val, by omega⟩ true)
          ⟨d + pq.1.1.val, by omega⟩ true) := by
    intro pq
    let jp : Fin (2 * d) := ⟨d + pq.1.1.val, by omega⟩
    let jq : Fin (2 * d) := ⟨d + pq.1.2.val, by omega⟩
    have hpq_lt : jp < jq := by
      apply Fin.lt_def.mpr
      have : pq.1.1.val < pq.1.2.val := pq.2
      dsimp [jp, jq]; omega
    rw [grassCreate_grassBasis]
    have heq0 : ¬ (emptyMask (2 * d) ⟨d + pq.1.2.val, by omega⟩ = true) := by simp [emptyMask]
    have hcnt0 : countBelow ⟨d + pq.1.2.val, by omega⟩ (emptyMask (2 * d)) = 0 := by
      dsimp [countBelow]
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro j _; simp [emptyMask]
    rw [ite_eq_right heq0, hcnt0, pow_zero, one_smul, grassCreate_grassBasis]
    have hep1 : ¬ (Function.update (emptyMask (2 * d)) ⟨d + pq.1.2.val, by omega⟩ true
        ⟨d + pq.1.1.val, by omega⟩ = true) := by
      rw [Function.update_of_ne (ne_of_lt hpq_lt)]; simp [emptyMask]
    have hcnt1 : countBelow ⟨d + pq.1.1.val, by omega⟩
        (Function.update (emptyMask (2 * d)) ⟨d + pq.1.2.val, by omega⟩ true) = 0 := by
      dsimp [countBelow]
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro j _
      rintro ⟨hjp, hjt⟩
      have hjne : j ≠ jq := ne_of_lt (lt_trans hjp hpq_lt)
      rw [Function.update_of_ne hjne] at hjt
      simp [emptyMask] at hjt
    rw [ite_eq_right hep1, hcnt1, pow_zero, one_smul]
  rw [Finset.sum_eq_single pq₀] at hact
  · rw [hcreate_pair pq₀] at hact
    simpa [m_out, ip₀, iq₀, grassBasis] using hact
  · intro pq _ hpq
    rw [hcreate_pair pq]
    have hne_mask : m_out ≠
        Function.update
          (Function.update (emptyMask (2 * d)) ⟨d + pq.1.2.val, by omega⟩ true)
          ⟨d + pq.1.1.val, by omega⟩ true := by
      intro hm
      apply hpq
      let s₁ : Finset (Fin d) := {pq₀.1.1, pq₀.1.2}
      let s₂ : Finset (Fin d) := {pq.1.1, pq.1.2}
      have hs : s₁ = s₂ := by
        ext k
        have hk := congrFun hm ⟨d + k.val, by omega⟩
        have hmem : ∀ r : OrderedFinPair d,
            Function.update
              (Function.update (emptyMask (2 * d)) ⟨d + r.1.2.val, by omega⟩ true)
              ⟨d + r.1.1.val, by omega⟩ true ⟨d + k.val, by omega⟩ = true ↔
            k ∈ ({r.1.1, r.1.2} : Finset (Fin d)) := by
          intro r
          by_cases hk1 : k = r.1.1
          · subst hk1; simp
          · have hne1 : (⟨d + k.val, by omega⟩ : Fin (2 * d)) ≠ ⟨d + r.1.1.val, by omega⟩ := by
              intro h; apply hk1; ext; have := congrArg Fin.val h; dsimp at this; omega
            rw [Function.update_of_ne hne1]
            by_cases hk2 : k = r.1.2
            · subst hk2; simp
            · have hne2 : (⟨d + k.val, by omega⟩ : Fin (2 * d)) ≠ ⟨d + r.1.2.val, by omega⟩ := by
                intro h; apply hk2; ext; have := congrArg Fin.val h; dsimp at this; omega
              rw [Function.update_of_ne hne2]
              simp [emptyMask, hk1, hk2]
        rw [← hmem pq₀, ← hmem pq]
        exact iff_of_eq (congrArg (· = true) hk)
      exact (orderedFinPairEquivPowersetCardTwo d).injective (Subtype.ext hs.symm)
    simp [grassBasis, hne_mask]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Two-sided `ℂ`-linear isomorphism `Matrix (Fin d) (Fin d) ℂ ≃ₗ[ℂ] HT^{1, 1}_∂̄(W ⧸ Λ)`. -/
def ksCoordEquiv
    (Λ : Submodule ℤ W) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    {d : ℕ} (B : Module.Basis (Fin d) ℂ W) :
    Matrix (Fin d) (Fin d) ℂ ≃ₗ[ℂ] TorusPolyvectorDolbeaultCohomology Λ 1 1 := by
  let bAnti : Module.Basis (Fin d) ℂ ↥(torusPureCovectors (E := W) 0 1) :=
    (Pi.basisFun ℂ (Fin d)).map (coordAntiCovectorEquiv B)
  let bA1 := bAnti.exteriorPower 1
  let bW1 := B.exteriorPower 1
  have : FiniteDimensional ℂ ↥(⋀[ℂ]^1 ↥(torusPureCovectors (E := W) 0 1)) :=
    bA1.finiteDimensional_of_finite
  have : FiniteDimensional ℂ ↥(⋀[ℂ]^1 W) := bW1.finiteDimensional_of_finite
  let eT := (torusPolyvectorDolbeaultTensorEquiv Λ 1 1).symm.trans
    (LinearEquiv.rTensor ↥(⋀[ℂ]^1 W) (antiPowerToDolbeaultEquiv Λ 1).symm)
  have : FiniteDimensional ℂ (TorusPolyvectorDolbeaultCohomology Λ 1 1) :=
    Module.Finite.equiv eT.symm
  have hdim_cod : Module.finrank ℂ (TorusPolyvectorDolbeaultCohomology Λ 1 1) = d * d := by
    rw [eT.finrank_eq, Module.finrank_tensorProduct,
      Module.finrank_eq_card_basis bA1, Module.finrank_eq_card_basis bW1,
      ← Fintype.card_congr (finEquivPowersetCardOne (Fin d)), Fintype.card_fin]
  have hdim_dom : Module.finrank ℂ (Matrix (Fin d) (Fin d) ℂ) = d * d := by
    simp [Module.finrank_matrix, Fintype.card_fin]
  have hinj := ksMatrixToPolyvector_injective Λ B
  have hsurj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (hdim_dom.trans hdim_cod.symm)).mp hinj
  exact LinearEquiv.ofBijective (ksMatrixToPolyvector Λ B) ⟨hinj, hsurj⟩

@[simp]
theorem ksCoordEquiv_apply
    (Λ : Submodule ℤ W) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    {d : ℕ} (B : Module.Basis (Fin d) ℂ W) (M : Matrix (Fin d) (Fin d) ℂ) :
    ksCoordEquiv Λ B M = ksMatrixToPolyvector Λ B M := by
  rfl

/-- Two-sided `ℂ`-linear isomorphism `(OrderedFinPair d → ℂ) ≃ₗ[ℂ] HT^{2, 0}_∂̄(W ⧸ Λ)`. -/
def gerbyCoordEquiv
    (Λ : Submodule ℤ W) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    {d : ℕ} (B : Module.Basis (Fin d) ℂ W) :
    (OrderedFinPair d → ℂ) ≃ₗ[ℂ] TorusPolyvectorDolbeaultCohomology Λ 2 0 := by
  let bAnti : Module.Basis (Fin d) ℂ ↥(torusPureCovectors (E := W) 0 1) :=
    (Pi.basisFun ℂ (Fin d)).map (coordAntiCovectorEquiv B)
  let bA2 := bAnti.exteriorPower 2
  let bW0 := B.exteriorPower 0
  have : FiniteDimensional ℂ ↥(⋀[ℂ]^2 ↥(torusPureCovectors (E := W) 0 1)) :=
    bA2.finiteDimensional_of_finite
  have : FiniteDimensional ℂ ↥(⋀[ℂ]^0 W) := bW0.finiteDimensional_of_finite
  let eT := (torusPolyvectorDolbeaultTensorEquiv Λ 2 0).symm.trans
    (LinearEquiv.rTensor ↥(⋀[ℂ]^0 W) (antiPowerToDolbeaultEquiv Λ 2).symm)
  have : FiniteDimensional ℂ (TorusPolyvectorDolbeaultCohomology Λ 2 0) :=
    Module.Finite.equiv eT.symm
  have hdim_cod : Module.finrank ℂ (TorusPolyvectorDolbeaultCohomology Λ 2 0) =
      Fintype.card (OrderedFinPair d) := by
    rw [eT.finrank_eq, Module.finrank_tensorProduct,
      Module.finrank_eq_card_basis bA2, Module.finrank_eq_card_basis bW0,
      ← Fintype.card_congr (orderedFinPairEquivPowersetCardTwo d),
      ← Fintype.card_congr (unitEquivPowersetCardZero (Fin d)),
      Fintype.card_unit, mul_one]
  have hdim_dom : Module.finrank ℂ (OrderedFinPair d → ℂ) = Fintype.card (OrderedFinPair d) := by
    rw [Module.finrank_pi]
  have hinj := gerbyToPolyvector_injective Λ B
  have hsurj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (hdim_dom.trans hdim_cod.symm)).mp hinj
  exact LinearEquiv.ofBijective (gerbyToPolyvector Λ B) ⟨hinj, hsurj⟩

@[simp]
theorem gerbyCoordEquiv_apply
    (Λ : Submodule ℤ W) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    {d : ℕ} (B : Module.Basis (Fin d) ℂ W) (c : OrderedFinPair d → ℂ) :
    gerbyCoordEquiv Λ B c = gerbyToPolyvector Λ B c := by
  rfl

/-- Coordinate Grassmann action map `Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] GrassmannSpace ℂ (2 * d)`
governing `kodairaSpencerKernel Λ (coordDolbeaultEquiv Λ B x)`. -/
def ksGrassmannActionMap {d : ℕ} (x : DolbeaultCohomology ℂ d) :
    Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] GrassmannSpace ℂ (2 * d) where
  toFun M := toGrassmann ℂ d (coordHochschildAction (ksCoordPoly M) x)
  map_add' M₁ M₂ := by
    have hadd : ksCoordPoly (M₁ + M₂) = ksCoordPoly M₁ + ksCoordPoly M₂ := by
      simp only [ksCoordPoly, Matrix.add_apply, add_smul, Finset.sum_add_distrib]
    rw [hadd, map_add, LinearMap.add_apply, map_add]
  map_smul' r M := by
    have hsmul : ksCoordPoly (r • M) = r • ksCoordPoly M := by
      simp only [ksCoordPoly, Matrix.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]
    rw [hsmul, map_smul, LinearMap.smul_apply, map_smul, RingHom.id_apply]

/-- Coordinate Grassmann action map `(Matrix (Fin d) (Fin d) ℂ × (OrderedFinPair d → ℂ)) →ₗ[ℂ]
GrassmannSpace ℂ (2 * d)` governing `commutativeGerbyKernel Λ (coordDolbeaultEquiv Λ B x)`. -/
def commutativeGerbyGrassmannActionMap {d : ℕ} (x : DolbeaultCohomology ℂ d) :
    (Matrix (Fin d) (Fin d) ℂ × (OrderedFinPair d → ℂ)) →ₗ[ℂ] GrassmannSpace ℂ (2 * d) where
  toFun p := toGrassmann ℂ d (coordHochschildAction (ksCoordPoly p.1 + gerbyCoordPoly p.2) x)
  map_add' p₁ p₂ := by
    have h1 : ksCoordPoly (p₁.1 + p₂.1) = ksCoordPoly p₁.1 + ksCoordPoly p₂.1 := by
      simp only [ksCoordPoly, Matrix.add_apply, add_smul, Finset.sum_add_distrib]
    have h2 : gerbyCoordPoly (p₁.2 + p₂.2) = gerbyCoordPoly p₁.2 + gerbyCoordPoly p₂.2 := by
      simp only [gerbyCoordPoly, Pi.add_apply, add_smul, Finset.sum_add_distrib]
    simp only [Prod.fst_add, Prod.snd_add, h1, h2]
    rw [show (ksCoordPoly p₁.1 + ksCoordPoly p₂.1) + (gerbyCoordPoly p₁.2 + gerbyCoordPoly p₂.2) =
        (ksCoordPoly p₁.1 + gerbyCoordPoly p₁.2) + (ksCoordPoly p₂.1 + gerbyCoordPoly p₂.2) by abel,
      map_add, LinearMap.add_apply, map_add]
  map_smul' r p := by
    have h1 : ksCoordPoly (r • p.1) = r • ksCoordPoly p.1 := by
      simp only [ksCoordPoly, Matrix.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]
    have h2 : gerbyCoordPoly (r • p.2) = r • gerbyCoordPoly p.2 := by
      simp only [gerbyCoordPoly, Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]
    simp only [Prod.smul_fst, Prod.smul_snd, h1, h2, ← smul_add,
      map_smul, LinearMap.smul_apply, RingHom.id_apply]

theorem mem_kodairaSpencerKernel_ksCoordEquiv_iff
    (Λ : Submodule ℤ W) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    {d : ℕ} (B : Module.Basis (Fin d) ℂ W)
    (x : DolbeaultCohomology ℂ d) (M : Matrix (Fin d) (Fin d) ℂ) :
    ksCoordEquiv Λ B M ∈ kodairaSpencerKernel Λ (coordDolbeaultEquiv Λ B x) ↔
      M ∈ LinearMap.ker (ksGrassmannActionMap x) := by
  change torusPolyvectorTotalAction Λ 1 1 (ksCoordEquiv Λ B M) (coordDolbeaultEquiv Λ B x) = 0 ↔
    toGrassmann ℂ d (coordHochschildAction (ksCoordPoly M) x) = 0
  rw [ksCoordEquiv_apply, torusPolyvectorTotalAction_ksMatrix_coord]
  constructor
  · intro h
    have hx0 : coordHochschildAction (ksCoordPoly M) x = 0 :=
      (coordDolbeaultEquiv Λ B).injective
        (h.trans (coordDolbeaultEquiv Λ B).map_zero.symm)
    rw [hx0, map_zero]
  · intro h
    have hx0 : coordHochschildAction (ksCoordPoly M) x = 0 :=
      (dolbeaultGrassmannEquiv ℂ d).injective
        (h.trans (dolbeaultGrassmannEquiv ℂ d).map_zero.symm)
    rw [hx0, LinearEquiv.map_zero]

theorem finrank_kodairaSpencerKernel_coord
    (Λ : Submodule ℤ W) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    {d : ℕ} (B : Module.Basis (Fin d) ℂ W) (x : DolbeaultCohomology ℂ d) :
    Module.finrank ℂ (kodairaSpencerKernel Λ (coordDolbeaultEquiv Λ B x)) =
      Module.finrank ℂ (LinearMap.ker (ksGrassmannActionMap x)) := by
  have hcomap : LinearMap.ker (ksGrassmannActionMap x) =
      Submodule.comap (ksCoordEquiv Λ B).toLinearMap
        (kodairaSpencerKernel Λ (coordDolbeaultEquiv Λ B x)) := by
    ext M
    exact (mem_kodairaSpencerKernel_ksCoordEquiv_iff Λ B x M).symm
  rw [hcomap]
  have hsub : Submodule.map (ksCoordEquiv Λ B).symm.toLinearMap
      (kodairaSpencerKernel Λ (coordDolbeaultEquiv Λ B x)) =
      Submodule.comap (ksCoordEquiv Λ B).toLinearMap
        (kodairaSpencerKernel Λ (coordDolbeaultEquiv Λ B x)) := by
    ext M
    simp only [Submodule.mem_map, Submodule.mem_comap, LinearEquiv.coe_coe]
    exact ⟨fun ⟨ξ, hξ, hEq⟩ => by rwa [← hEq, LinearEquiv.apply_symm_apply],
      fun hM => ⟨ksCoordEquiv Λ B M, hM, LinearEquiv.symm_apply_apply _ _⟩⟩
  rw [← hsub]
  exact ((kodairaSpencerKernel Λ (coordDolbeaultEquiv Λ B x)).equivMapOfInjective
    (ksCoordEquiv Λ B).symm.toLinearMap (ksCoordEquiv Λ B).symm.injective).finrank_eq

theorem mem_commutativeGerbyKernel_coord_iff
    (Λ : Submodule ℤ W) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    {d : ℕ} (B : Module.Basis (Fin d) ℂ W)
    (x : DolbeaultCohomology ℂ d)
    (p : Matrix (Fin d) (Fin d) ℂ × (OrderedFinPair d → ℂ)) :
    (ksCoordEquiv Λ B p.1, gerbyCoordEquiv Λ B p.2) ∈
        commutativeGerbyKernel Λ (coordDolbeaultEquiv Λ B x) ↔
      p ∈ LinearMap.ker (commutativeGerbyGrassmannActionMap x) := by
  change torusPolyvectorTotalAction Λ 1 1 (ksCoordEquiv Λ B p.1) (coordDolbeaultEquiv Λ B x) +
      torusPolyvectorTotalAction Λ 2 0 (gerbyCoordEquiv Λ B p.2) (coordDolbeaultEquiv Λ B x) = 0 ↔
    toGrassmann ℂ d (coordHochschildAction (ksCoordPoly p.1 + gerbyCoordPoly p.2) x) = 0
  rw [ksCoordEquiv_apply, gerbyCoordEquiv_apply,
    torusPolyvectorTotalAction_ksMatrix_coord, torusPolyvectorTotalAction_gerby_coord,
    ← map_add (coordDolbeaultEquiv Λ B), ← LinearMap.add_apply, ← map_add]
  constructor
  · intro h
    have hx0 : coordHochschildAction (ksCoordPoly p.1 + gerbyCoordPoly p.2) x = 0 :=
      (coordDolbeaultEquiv Λ B).injective
        (h.trans (coordDolbeaultEquiv Λ B).map_zero.symm)
    rw [hx0, map_zero]
  · intro h
    have hx0 : coordHochschildAction (ksCoordPoly p.1 + gerbyCoordPoly p.2) x = 0 :=
      (dolbeaultGrassmannEquiv ℂ d).injective
        (h.trans (dolbeaultGrassmannEquiv ℂ d).map_zero.symm)
    rw [hx0, LinearEquiv.map_zero]

theorem finrank_commutativeGerbyKernel_coord
    (Λ : Submodule ℤ W) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    {d : ℕ} (B : Module.Basis (Fin d) ℂ W) (x : DolbeaultCohomology ℂ d) :
    Module.finrank ℂ (commutativeGerbyKernel Λ (coordDolbeaultEquiv Λ B x)) =
      Module.finrank ℂ (LinearMap.ker (commutativeGerbyGrassmannActionMap x)) := by
  let eProd := LinearEquiv.prodCongr (ksCoordEquiv Λ B) (gerbyCoordEquiv Λ B)
  have hcomap : LinearMap.ker (commutativeGerbyGrassmannActionMap x) =
      Submodule.comap eProd.toLinearMap
        (commutativeGerbyKernel Λ (coordDolbeaultEquiv Λ B x)) := by
    ext p
    exact (mem_commutativeGerbyKernel_coord_iff Λ B x p).symm
  rw [hcomap]
  have hsub : Submodule.map eProd.symm.toLinearMap
      (commutativeGerbyKernel Λ (coordDolbeaultEquiv Λ B x)) =
      Submodule.comap eProd.toLinearMap
        (commutativeGerbyKernel Λ (coordDolbeaultEquiv Λ B x)) := by
    ext p
    simp only [Submodule.mem_map, Submodule.mem_comap, LinearEquiv.coe_coe]
    exact ⟨fun ⟨ξ, hξ, hEq⟩ => by rwa [← hEq, LinearEquiv.apply_symm_apply],
      fun hp => ⟨eProd p, hp, LinearEquiv.symm_apply_apply _ _⟩⟩
  rw [← hsub]
  exact ((commutativeGerbyKernel Λ (coordDolbeaultEquiv Λ B x)).equivMapOfInjective
    eProd.symm.toLinearMap eProd.symm.injective).finrank_eq

end PolyvectorMatrixBridge
