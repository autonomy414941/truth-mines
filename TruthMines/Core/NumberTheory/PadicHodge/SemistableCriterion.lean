module

public import TruthMines.Core.NumberTheory.PadicHodge.SemistableRepresentation
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Crystalline representations as semistable representations of zero monodromy

The polynomial description of the actual semistable period ring gives the
crystalline inclusion a linear retraction taking 1 to 1. Comparison maps
therefore descend bijectivity. Together with exactness of the genuine invariant monodromy
sequence, this proves the crystalline criterion without assuming regularity
of either period ring or replacing admissibility with a numerical proxy.
-/

@[expose] public section

namespace TruthMines.Core.NumberTheory.PadicHodge

open Module
open TruthMines.Core.NumberTheory.Arith.Local
open scoped TensorProduct TruthMines.Core.NumberTheory.Arith.Local

variable {p : ℕ} [Fact p.Prime]
local notation "A" => BCris p ℂ_[p]
local notation "S" => BSt p

/-- Evaluation at zero using the polynomial presentation of the actual
semistable period ring. -/
noncomputable def semistableEvaluationZero : S →ₐ[A] A :=
  (Polynomial.aeval (0 : A)).comp (semistablePolynomialEquiv p).symm.toAlgHom

variable (K : IntermediateField ℚ_[p] (Qpbar p))
variable {V : Type*} [AddCommGroup V] [Module ℚ_[p] V]
  (ρ : Representation ℚ_[p] K.fixingSubgroup V)

local notation "F₀" => crystallineBase K
local notation "Dcr" => (crystallineModule K ρ)
local notation "Dst" => (semistableModule K ρ)
local notation "cA" => periodComparison F₀ A ρ
local notation "cS" => periodComparison F₀ S ρ
local notation "j" => crystallineToSemistable K ρ
local notation "e₁" => TensorProduct.AlgebraTensorModule.cancelBaseChange F₀ A S S Dcr
local notation "e₂" => TensorProduct.AlgebraTensorModule.cancelBaseChange ℚ_[p] A S S V

set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 100000

private theorem cancel_crystallineTensor (s : S) (z : A ⊗[ℚ_[p]] V) :
    e₂ (s ⊗ₜ z) = s • crystallineSemistableTensor K V z := by
  refine TensorProduct.inductionOn z ?_ ?_
  · intro a v
    simp only [TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul,
      crystallineSemistableTensor_tmul, TensorProduct.smul_tmul',
      Algebra.smul_def]
    rw [Algebra.algebraMap_self_apply, mul_comm]
  · intro x y hx hy
    rw [TensorProduct.tmul_add, map_add, map_add, smul_add, hx, hy]

/-- The real crystalline and semistable period comparison maps form the base
change square with the actual inclusion of invariant periods. -/
theorem semistableComparison_square :
    (⇑cS ∘ ⇑((j).baseChange S)) =
      (⇑e₂ ∘ ⇑((cA).baseChange S) ∘ ⇑(e₁).symm) := by
  have h : (cS).comp ((j).baseChange S) =
      (e₂).toLinearMap.comp (((cA).baseChange S).comp (e₁).symm.toLinearMap) := by
    apply LinearMap.ext
    intro x
    refine TensorProduct.inductionOn x ?_ ?_
    · intro s d
      simp only [LinearMap.comp_apply, LinearMap.baseChange_tmul,
        TensorProduct.AlgebraTensorModule.cancelBaseChange_symm_tmul,
        periodComparison_tmul, one_smul, LinearEquiv.coe_coe]
      exact (cancel_crystallineTensor K s (d : A ⊗[ℚ_[p]] V)).symm
    · intro x y hx hy
      simp only [map_add, hx, hy]
  exact congrArg DFunLike.coe h

private theorem baseChange_bijective_iff_of_retract
    {R T X Y : Type*} [CommSemiring R] [CommSemiring T] [Algebra R T]
    [AddCommMonoid X] [AddCommMonoid Y] [Module R X] [Module R Y]
    (l : T →ₗ[R] R) (hl : l 1 = 1) (f : X →ₗ[R] Y) :
    Function.Bijective (f.baseChange T) ↔ Function.Bijective f := by
  let ex : T ⊗[R] X →ₗ[R] X := (TensorProduct.lid R X).toLinearMap.comp (l.rTensor X)
  let ey : T ⊗[R] Y →ₗ[R] Y := (TensorProduct.lid R Y).toLinearMap.comp (l.rTensor Y)
  have hx (x : X) : ex (1 ⊗ₜ x) = x := by
    simp [ex, hl]
  have hy (y : Y) : ey (1 ⊗ₜ y) = y := by
    simp [ey, hl]
  have hn (z : T ⊗[R] X) : ey (f.baseChange T z) = f (ex z) := by
    refine TensorProduct.inductionOn z ?_ ?_
    · intro t x
      simp [ex, ey]
    · intro z z' hz hz'
      simp only [map_add, hz, hz']
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · intro x x' hxx
      have ht : (1 : T) ⊗ₜ[R] x = 1 ⊗ₜ[R] x' :=
        h.injective (by rw [LinearMap.baseChange_tmul, LinearMap.baseChange_tmul, hxx])
      have h := congrArg ex ht
      rwa [hx, hx] at h
    · intro y
      obtain ⟨z,hz⟩ := h.surjective ((1 : T) ⊗ₜ[R] y)
      refine ⟨ex z, ?_⟩
      rw [← hn, hz, hy]
  · intro h
    exact ((LinearEquiv.ofBijective f h).baseChange R T _ _).bijective

private theorem comparisonSquare_bijective {X Y Z W U : Type*}
    {f : X → Y} {g : Z → W} {h : Y → U} {i : X → Z} {k : W → U}
    (hh : Function.Bijective h) (hi : Function.Bijective i) (hk : Function.Bijective k)
    (he : h ∘ f = k ∘ g ∘ i) : Function.Bijective f ↔ Function.Bijective g := by
  rw [← Function.Bijective.of_comp_iff' hh f, he,
    Function.Bijective.of_comp_iff' hk (g ∘ i), Function.Bijective.of_comp_iff g hi]

/-- If the semistable comparison is bijective, the crystalline comparison is
bijective exactly when crystalline periods exhaust the semistable periods. -/
theorem semistableComparison_bijective_iff (hS : IsSemistable K ρ) :
    Function.Bijective j ↔ IsCrystalline K ρ := by
  have hbase : Function.Bijective ((j).baseChange S) ↔
      Function.Bijective ((cA).baseChange S) :=
    comparisonSquare_bijective (h := ⇑cS) (f := ⇑((j).baseChange S))
      (g := ⇑((cA).baseChange S)) hS (e₁).symm.bijective (e₂).bijective
      (semistableComparison_square K ρ)
  obtain ⟨l,hl⟩ := Module.Projective.exists_dual_eq_one F₀ (one_ne_zero : (1 : S) ≠ 0)
  have hj : Function.Bijective ((j).baseChange S) ↔ Function.Bijective j :=
    baseChange_bijective_iff_of_retract (R := F₀) (T := S) (X := Dcr) (Y := Dst) l hl j
  have hc : Function.Bijective ((cA).baseChange S) ↔ Function.Bijective cA :=
    baseChange_bijective_iff_of_retract (R := A) (T := S)
      (X := A ⊗[F₀] Dcr) (Y := A ⊗[ℚ_[p]] V)
      (semistableEvaluationZero (p := p)).toLinearMap (map_one (semistableEvaluationZero (p := p))) cA
  change Function.Bijective j ↔ Function.Bijective cA
  exact hj.symm.trans (hbase.trans hc)

private theorem exact_bijective_iff_zero {R M N P : Type*} [Semiring R]
    [AddCommMonoid M] [AddCommMonoid N] [AddCommMonoid P]
    [Module R M] [Module R N] [Module R P]
    (f : M →ₗ[R] N) (g : N →ₗ[R] P) (hi : Function.Injective f)
    (he : Function.Exact f g) : Function.Bijective f ↔ g = 0 := by
  constructor
  · intro hf
    apply LinearMap.ext
    intro x
    obtain ⟨y,rfl⟩ := hf.2 x
    exact he.apply_apply_eq_zero y
  · intro hg
    refine ⟨hi, fun x ↦ (he x).mp ?_⟩
    rw [hg, LinearMap.zero_apply]

private theorem crystallineToSemistable_bijective_iff :
    Function.Bijective j ↔ semistableMonodromy K ρ = 0 :=
  exact_bijective_iff_zero (R := F₀) (M := Dcr) (N := Dst) (P := Dst) j
    (semistableMonodromy K ρ) (crystallineToSemistable_injective K ρ)
    (semistableMonodromy_exact K ρ)

variable [FiniteDimensional ℚ_[p] K] [FiniteDimensional ℚ_[p] V]

/-- A finite-dimensional representation is crystalline exactly when it is
semistable and its monodromy on actual invariant periods vanishes. -/
theorem isCrystalline_iff_isSemistable_monodromy_zero :
    IsCrystalline K ρ ↔ IsSemistable K ρ ∧ semistableMonodromy K ρ = 0 := by
  constructor
  · intro hC
    have hS := IsCrystalline.isSemistable K ρ hC
    exact ⟨hS, (crystallineToSemistable_bijective_iff K ρ).mp
      ((semistableComparison_bijective_iff K ρ hS).mpr hC)⟩
  · rintro ⟨hS,hN⟩
    exact (semistableComparison_bijective_iff K ρ hS).mp
      ((crystallineToSemistable_bijective_iff K ρ).mpr hN)

end TruthMines.Core.NumberTheory.PadicHodge
