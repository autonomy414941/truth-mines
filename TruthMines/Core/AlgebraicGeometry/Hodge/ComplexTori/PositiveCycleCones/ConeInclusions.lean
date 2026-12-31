module

public import TruthMines.Core.AlgebraicGeometry.Hodge.ComplexTori.PositiveCycleCones.Pairing
import TruthMines.Core.AlgebraicGeometry.Hodge.ChernWeil.WedgeAlgebra
import TruthMines.Core.AlgebraicGeometry.Hodge.ChernWeil.DeRhamCup
import TruthMines.Core.AlgebraicGeometry.Hodge.HodgeCovectorWedge
import Mathlib.LinearAlgebra.Determinant

/-!
# The analytic strong-to-semipositive cone inclusion on a complex torus

The genuine full exterior Hermitian pairing gives the positivity of every
strongly positive real Hodge class. No geometric cycle identification
or canonical divisor-class assumption is needed.
-/

@[expose] public section

namespace TruthMines.Core.AlgebraicGeometry.Hodge.PositiveCycleCones

open Complex Set
open scoped BigOperators Matrix
open TruthMines.Core.AlgebraicGeometry.Hodge
open TruthMines.Core.AlgebraicGeometry.Hodge.TorusHodge
open TruthMines.Core.AlgebraicGeometry.Hodge.TorusHodge.Spectral
open TruthMines.Core.AlgebraicGeometry.Hodge.TorusHodgeRiemann
open TruthMines.Core.AlgebraicGeometry.Hodge.TorusDolbeaultSymbols

noncomputable section

/-! ### 3. Real `(k, k)` Hodge type and `StrongPositiveCone Λ k ⊆ SemiPositiveCone Λ k` -/

section RealHodgeAndSemiPositive

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedSpace ℂ W]
  [IsScalarTower ℝ ℂ W]

theorem isRealHodgeType_zero (Λ : Submodule ℤ W) [DiscreteTopology Λ] (k : ℕ) :
    IsRealHodgeTypeClass Λ k 0 :=
  ⟨(torusPureClasses Λ k).zero_mem, map_zero (torusConjCohom Λ)⟩

theorem isRealHodgeType_add (Λ : Submodule ℤ W) [DiscreteTopology Λ] (k : ℕ)
    {α β : TorusDeRhamCohomology Λ (2 * k)}
    (hα : IsRealHodgeTypeClass Λ k α) (hβ : IsRealHodgeTypeClass Λ k β) :
    IsRealHodgeTypeClass Λ k (α + β) :=
  ⟨(torusPureClasses Λ k).add_mem hα.1 hβ.1, by rw [map_add, hα.2, hβ.2]⟩

theorem isRealHodgeType_real_smul (Λ : Submodule ℤ W) [DiscreteTopology Λ] (k : ℕ)
    (r : ℝ) {α : TorusDeRhamCohomology Λ (2 * k)} (hα : IsRealHodgeTypeClass Λ k α) :
    IsRealHodgeTypeClass Λ k ((r : ℂ) • α) :=
  ⟨(torusPureClasses Λ k).smul_mem (r : ℂ) hα.1, by
    rw [map_smulₛₗ, Complex.conj_ofReal, hα.2]⟩

theorem isRealHodgeType_sum {ι : Type*} (Λ : Submodule ℤ W) [DiscreteTopology Λ] (k : ℕ)
    (s : Finset ι) (f : ι → TorusDeRhamCohomology Λ (2 * k))
    (hf : ∀ i ∈ s, IsRealHodgeTypeClass Λ k (f i)) :
    IsRealHodgeTypeClass Λ k (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [isRealHodgeType_zero]
  | @insert i s hi ih =>
      rw [Finset.sum_insert hi]
      exact isRealHodgeType_add Λ k (hf i (Finset.mem_insert_self i s))
        (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

omit [NormedSpace ℝ W] [IsScalarTower ℝ ℂ W] in
private theorem removeNth_rotateSlots {n : ℕ} (i : Fin (n + 1)) (v : Fin (n + 1) → W) (t : ℝ) :
    i.removeNth (rotateSlots v t) = rotateSlots (i.removeNth v) t := by
  funext j; simp [Fin.removeNth, rotateSlots]

private theorem holoR_exp_smul (φ : W →L[ℂ] ℂ) (t : ℝ) (z : W) :
    holoR φ (Complex.exp (t • Complex.I) • z) = Complex.exp (t • Complex.I) * holoR φ z := by
  change φ (Complex.exp (t • Complex.I) • z) = _
  rw [φ.map_smul, smul_eq_mul]
  rfl

private theorem antiR_exp_smul (ψ : W →L[ℂ] ℂ) (t : ℝ) (z : W) :
    antiR ψ (Complex.exp (t • Complex.I) • z) = Complex.exp (-(t • Complex.I)) * antiR ψ z := by
  change starRingEnd ℂ (ψ (Complex.exp (t • Complex.I) • z)) = _
  rw [ψ.map_smul, smul_eq_mul, map_mul, ← Complex.exp_conj]
  have hconj : starRingEnd ℂ (t • Complex.I) = -(t • Complex.I) := by
    apply Complex.ext <;> simp
  rw [hconj]
  rfl

private theorem antiWedge_rotateSlots :
    ∀ (q : ℕ) (ψ : Fin q → (W →L[ℂ] ℂ)) (v : Fin q → W) (t : ℝ),
      antiWedge q ψ (rotateSlots v t) =
        Complex.exp (-(q : ℂ) * (t • Complex.I)) * antiWedge q ψ v
  | 0, _, _, _ => by simp [antiWedge, TorusLefschetz.unitCov]
  | q + 1, ψ, v, t => by
      simp only [antiWedge, leftWedge_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [show rotateSlots v t i = Complex.exp (t • Complex.I) • v i from rfl,
        antiR_exp_smul, removeNth_rotateSlots,
        antiWedge_rotateSlots q (ψ ∘ Fin.succ) (i.removeNth v) t]
      have hexp : Complex.exp (-(t • Complex.I)) * Complex.exp (-(q : ℂ) * (t • Complex.I)) =
          Complex.exp (-((q + 1 : ℕ) : ℂ) * (t • Complex.I)) := by
        rw [← Complex.exp_add]
        congr 1; push_cast; ring
      simp only [zsmul_eq_mul]
      rw [← hexp]
      ring

private theorem holOnAnti_rotateSlots :
    ∀ (p q : ℕ) (φ : Fin p → (W →L[ℂ] ℂ)) (ψ : Fin q → (W →L[ℂ] ℂ))
      (v : Fin (q + p) → W) (t : ℝ),
      holOnAnti p q φ ψ (rotateSlots v t) =
        Complex.exp (((p : ℂ) - (q : ℂ)) * (t • Complex.I)) * holOnAnti p q φ ψ v
  | 0, q, _, ψ, v, t => by
      simpa [holOnAnti] using antiWedge_rotateSlots q ψ v t
  | p + 1, q, φ, ψ, v, t => by
      simp only [holOnAnti, leftWedge_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [show rotateSlots v t i = Complex.exp (t • Complex.I) • v i from rfl,
        holoR_exp_smul, removeNth_rotateSlots,
        holOnAnti_rotateSlots p q (φ ∘ Fin.succ) ψ (i.removeNth v) t]
      have hexp : Complex.exp (t • Complex.I) *
            Complex.exp (((p : ℂ) - (q : ℂ)) * (t • Complex.I)) =
          Complex.exp ((((p + 1 : ℕ) : ℂ) - (q : ℂ)) * (t • Complex.I)) := by
        rw [← Complex.exp_add]
        congr 1; push_cast; ring
      simp only [zsmul_eq_mul]
      rw [← hexp]
      ring

theorem biWedge_rotateSlots (k : ℕ) (φ ψ : Fin k → (W →L[ℂ] ℂ))
    (v : Fin (2 * k) → W) (t : ℝ) :
    biWedge k φ ψ (rotateSlots v t) = biWedge k φ ψ v := by
  have hEq : k + k = 2 * k := by omega
  simp only [biWedge, ContinuousAlternatingMap.smul_apply, smul_eq_mul]
  rw [TorusHodgeRiemann.covector_cast_eval hEq, TorusHodgeRiemann.covector_cast_eval hEq]
  have hrot : rotateSlots v t ∘ finCongr hEq = rotateSlots (v ∘ finCongr hEq) t := rfl
  rw [hrot, holOnAnti_rotateSlots, sub_self, zero_mul, Complex.exp_zero, one_mul]

theorem biWedge_mem_torusPureClasses [FiniteDimensional ℝ W]
    (Λ : Submodule ℤ W) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (k : ℕ) (φ ψ : Fin k → (W →L[ℂ] ℂ)) :
    torusDeRhamEquiv Λ (2 * k) (biWedge k φ ψ) ∈ torusPureClasses Λ k := by
  refine (torusDeRham_type_iff_constant Λ (⟨k, by omega⟩ : Fin (2 * k + 1)) _).mpr ?_
  rw [LinearEquiv.symm_apply_apply, hodgeWeight_iff_rotationCharacter]
  intro v t
  have hw : weight (2 * k) k = 0 := by
    simp only [weight]; push_cast; ring
  change biWedge k φ ψ (rotateSlots v t) = Complex.exp (t • weight (2 * k) k) * biWedge k φ ψ v
  rw [hw, smul_zero, Complex.exp_zero, one_mul]
  exact biWedge_rotateSlots k φ ψ v t

private theorem conj_elementaryPositive11Covector_apply
    (φ : W →L[ℂ] ℂ) (v : Fin 2 → W) :
    starRingEnd ℂ (elementaryPositive11Covector φ v) = elementaryPositive11Covector φ v := by
  obtain ⟨x, y, rfl⟩ : ∃ x y : W, v = ![x, y] :=
    ⟨v 0, v 1, by ext i; fin_cases i <;> rfl⟩
  rw [elementaryPositive11Covector_apply_pair]
  simp only [map_mul, map_div₀, Complex.conj_I, map_ofNat, map_sub,
    RingHomCompTriple.comp_apply, RingHom.id_apply]
  ring

omit [NormedSpace ℂ W] [IsScalarTower ℝ ℂ W] in
private theorem conj_wedgeCovector_apply {k l : ℕ}
    (a : W [⋀^Fin k]→L[ℝ] ℂ) (b : W [⋀^Fin l]→L[ℝ] ℂ)
    (ha : ∀ u, starRingEnd ℂ (a u) = a u) (hb : ∀ w, starRingEnd ℂ (b w) = b w)
    (v : Fin (k + l) → W) :
    starRingEnd ℂ (wedgeCovector a b v) = wedgeCovector a b v := by
  classical
  change starRingEnd ℂ (wedgeAlt a b v) = wedgeAlt a b v
  simp only [wedgeAlt, LinearMap.compAlternatingMap_apply, AlternatingMap.domDomCongr_apply,
    AlternatingMap.domCoprod_apply, _root_.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  induction q using Quotient.inductionOn' with
  | _ σ =>
    simp only [AlternatingMap.domCoprod.summand_mk'', _root_.smul_apply,
      MultilinearMap.domDomCongr_apply, MultilinearMap.domCoprod_apply, map_zsmul_unit,
      LinearMap.mul'_apply, Function.comp_apply]
    congr 1
    rw [map_mul]
    exact congrArg₂ (· * ·) (ha _) (hb _)

private theorem conj_decomposableStrongClass_covector_apply
    [FiniteDimensional ℝ W] (Λ : Submodule ℤ W) [DiscreteTopology Λ] [IsZLattice ℝ Λ] :
    ∀ (k : ℕ) (ℓ : Fin k → (W →L[ℂ] ℂ)) (v : Fin (2 * k) → W),
      starRingEnd ℂ (((torusDeRhamEquiv Λ (2 * k)).symm (decomposableStrongClass Λ k ℓ)) v) =
        ((torusDeRhamEquiv Λ (2 * k)).symm (decomposableStrongClass Λ k ℓ)) v
  | 0, ℓ, v => by
      have h0 : (torusDeRhamEquiv Λ 0).symm (decomposableStrongClass Λ 0 ℓ) =
          ContinuousAlternatingMap.constOfIsEmpty ℝ W (Fin 0) 1 :=
        (torusDeRhamEquiv Λ 0).symm_apply_apply _
      rw [h0]
      simp
  | k + 1, ℓ, v => by
      have h2k : 2 + 2 * k = 2 * (k + 1) := by omega
      have hstep : ((torusDeRhamEquiv Λ (2 * (k + 1))).symm
          (decomposableStrongClass Λ (k + 1) ℓ)) v =
          wedgeCovector (elementaryPositive11Covector (ℓ 0))
            ((torusDeRhamEquiv Λ (2 * k)).symm (decomposableStrongClass Λ k (ℓ ∘ Fin.succ)))
            (v ∘ finCongr h2k) := by
        change ((torusDeRhamEquiv Λ (2 * (k + 1))).symm
          (cast (congrArg (TorusDeRhamCohomology Λ) h2k)
            (torusDeRhamCup Λ 2 (2 * k)
              (torusDeRhamEquiv Λ 2 (elementaryPositive11Covector (ℓ 0)))
              (decomposableStrongClass Λ k (ℓ ∘ Fin.succ))))) v = _
        rw [cohom_symm_cast Λ h2k, torusDeRhamCup_eq_equiv, LinearEquiv.symm_apply_apply,
          LinearEquiv.symm_apply_apply, TorusHodgeRiemann.covector_cast_eval h2k]
      rw [hstep]
      exact conj_wedgeCovector_apply _ _
        (conj_elementaryPositive11Covector_apply (ℓ 0))
        (conj_decomposableStrongClass_covector_apply Λ k (ℓ ∘ Fin.succ))
        (v ∘ finCongr h2k)

theorem decomposableStrongClass_isRealHodgeType
    [FiniteDimensional ℝ W] (Λ : Submodule ℤ W) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (k : ℕ) (ℓ : Fin k → (W →L[ℂ] ℂ)) :
    IsRealHodgeTypeClass Λ k (decomposableStrongClass Λ k ℓ) := by
  refine ⟨?_, ?_⟩
  · have hcov := decomposableStrongClass_covector Λ k ℓ
    rw [← (torusDeRhamEquiv Λ (2 * k)).apply_symm_apply (decomposableStrongClass Λ k ℓ), hcov]
    exact biWedge_mem_torusPureClasses Λ k ℓ ℓ
  · apply (torusDeRhamEquiv Λ (2 * k)).symm.injective
    ext v
    rw [torusDeRhamEquiv_symm_conj_apply]
    exact conj_decomposableStrongClass_covector_apply Λ k ℓ v

theorem strongPositive_isRealHodgeType
    [FiniteDimensional ℝ W] (Λ : Submodule ℤ W) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (k : ℕ) {α : TorusDeRhamCohomology Λ (2 * k)} (hα : α ∈ StrongPositiveCone Λ k) :
    IsRealHodgeTypeClass Λ k α := by
  obtain ⟨m, c, ℓ, _, rfl⟩ := hα
  exact isRealHodgeType_sum Λ k Finset.univ _ fun r _ =>
    isRealHodgeType_real_smul Λ k (c r) (decomposableStrongClass_isRealHodgeType Λ k (ℓ r))

/-- Universal inclusion `Strong^k(X) ⊆ Semi^k(X)` on any compact complex torus `ComplexTorus Λ`. -/
theorem strongPositive_subset_semiPositive
    [FiniteDimensional ℝ W] (Λ : Submodule ℤ W) [DiscreteTopology Λ] [IsZLattice ℝ Λ] (k : ℕ) :
    StrongPositiveCone Λ k ⊆ SemiPositiveCone Λ k := by
  intro α hα
  refine ⟨strongPositive_isRealHodgeType Λ k hα, ?_⟩
  obtain ⟨m₀, d, ℓ, hd, rfl⟩ := hα
  intro m c u
  have hexpand :
      (∑ r : Fin m, ∑ s : Fin m,
        starRingEnd ℂ (c r) * c s *
          iterPairContraction k (u r) (u s)
            ((torusDeRhamEquiv Λ (2 * k)).symm
              (∑ p : Fin m₀, (d p : ℂ) • decomposableStrongClass Λ k (ℓ p)))) =
      ∑ p : Fin m₀, (d p : ℂ) *
        (starRingEnd ℂ (∑ r : Fin m, c r * Matrix.det (fun i j : Fin k => ℓ p i (u r j))) *
          (∑ s : Fin m, c s * Matrix.det (fun i j : Fin k => ℓ p i (u s j)))) := by
    simp only [map_sum, LinearEquiv.map_smul, iterPairContraction_sum, iterPairContraction_csmul,
      iterPairContraction_decomposableStrongClass]
    trans ∑ r : Fin m, ∑ s : Fin m, ∑ p : Fin m₀,
        starRingEnd ℂ (c r) * c s *
          ((d p : ℂ) * (starRingEnd ℂ (Matrix.det (fun i j : Fin k => ℓ p i (u r j))) *
            Matrix.det (fun i j : Fin k => ℓ p i (u s j))))
    · refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.mul_sum]
    · rw [Finset.sum_comm]
      conv_lhs =>
        arg 2; ext r; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      simp only [Finset.sum_mul, Finset.mul_sum, map_mul]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
      ring
  rw [hexpand, Complex.re_sum]
  refine Finset.sum_nonneg fun p _ => ?_
  let Z : ℂ := ∑ s : Fin m, c s * Matrix.det (fun i j : Fin k => ℓ p i (u s j))
  change 0 ≤ ((d p : ℂ) * (starRingEnd ℂ Z * Z)).re
  have hre : ((d p : ℂ) * (starRingEnd ℂ Z * Z)).re = d p * (Z.re * Z.re + Z.im * Z.im) := by
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.conj_re, Complex.conj_im]
    ring
  rw [hre]
  exact mul_nonneg (hd p) (add_nonneg (mul_self_nonneg Z.re) (mul_self_nonneg Z.im))

end RealHodgeAndSemiPositive

section StrongConeClosure

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedSpace ℂ W]
  [IsScalarTower ℝ ℂ W] [FiniteDimensional ℝ W]

theorem decomposableStrongClass_one
    (Λ : Submodule ℤ W) [DiscreteTopology Λ] [IsZLattice ℝ Λ] (ℓ : Fin 1 → (W →L[ℂ] ℂ)) :
    decomposableStrongClass Λ 1 ℓ = torusDeRhamEquiv Λ 2 (elementaryPositive11Covector (ℓ 0)) := by
  apply (torusDeRhamEquiv Λ 2).symm.injective
  have hcov := decomposableStrongClass_covector Λ 1 ℓ
  change (torusDeRhamEquiv Λ 2).symm (decomposableStrongClass Λ 1 ℓ) = biWedge 1 ℓ ℓ at hcov
  rw [hcov, LinearEquiv.symm_apply_apply]
  ext v
  obtain ⟨x, y, rfl⟩ : ∃ x y : W, v = ![x, y] :=
    ⟨v 0, v 1, by ext i; fin_cases i <;> rfl⟩
  simp only [biWedge, elementaryPositive11Covector]
  have hcast :
      cast (congrArg (fun m => W [⋀^Fin m]→L[ℝ] ℂ) (by omega : 1 + 1 = 2 * 1))
        (holOnAnti 1 1 ℓ ℓ) =
      leftWedge (holoR (ℓ 0)) (leftWedge (antiR (ℓ 0)) (TorusLefschetz.unitCov (E := W))) := rfl
  rw [hcast]
  simp [holoR, antiR, TorusLefschetz.unitCov]

theorem strongPositiveCone_zero
    (Λ : Submodule ℤ W) [DiscreteTopology Λ] [IsZLattice ℝ Λ] (k : ℕ) :
    (0 : TorusDeRhamCohomology Λ (2 * k)) ∈ StrongPositiveCone Λ k :=
  ⟨0, Fin.elim0, Fin.elim0, fun r => Fin.elim0 r, by simp⟩

theorem strongPositiveCone_real_smul
    (Λ : Submodule ℤ W) [DiscreteTopology Λ] [IsZLattice ℝ Λ] (k : ℕ)
    {a : ℝ} (ha : 0 ≤ a) {α : TorusDeRhamCohomology Λ (2 * k)} (hα : α ∈ StrongPositiveCone Λ k) :
    (a : ℂ) • α ∈ StrongPositiveCone Λ k := by
  obtain ⟨m, c, ℓ, hc, rfl⟩ := hα
  refine ⟨m, fun r => a * c r, ℓ, fun r => mul_nonneg ha (hc r), ?_⟩
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Complex.ofReal_mul, smul_smul]

theorem strongPositiveCone_add
    (Λ : Submodule ℤ W) [DiscreteTopology Λ] [IsZLattice ℝ Λ] (k : ℕ)
    {α β : TorusDeRhamCohomology Λ (2 * k)}
    (hα : α ∈ StrongPositiveCone Λ k) (hβ : β ∈ StrongPositiveCone Λ k) :
    α + β ∈ StrongPositiveCone Λ k := by
  obtain ⟨m₁, c₁, ℓ₁, hc₁, rfl⟩ := hα
  obtain ⟨m₂, c₂, ℓ₂, hc₂, rfl⟩ := hβ
  refine ⟨m₁ + m₂, Fin.append c₁ c₂, Fin.append ℓ₁ ℓ₂, ?_, ?_⟩
  · intro r
    exact Fin.addCases (m := m₁) (n := m₂) (motive := fun r => 0 ≤ Fin.append c₁ c₂ r)
      (fun i => by simpa [Fin.append_left] using hc₁ i)
      (fun j => by simpa [Fin.append_right] using hc₂ j) r
  · rw [Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right]

theorem strongPositiveCone_sum {ι : Type*}
    (Λ : Submodule ℤ W) [DiscreteTopology Λ] [IsZLattice ℝ Λ] (k : ℕ)
    (s : Finset ι) (f : ι → TorusDeRhamCohomology Λ (2 * k))
    (hf : ∀ i ∈ s, f i ∈ StrongPositiveCone Λ k) :
    (∑ i ∈ s, f i) ∈ StrongPositiveCone Λ k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [strongPositiveCone_zero]
  | @insert i s hi ih =>
      rw [Finset.sum_insert hi]
      exact strongPositiveCone_add Λ k (hf i (Finset.mem_insert_self i s))
        (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

omit [NormedSpace ℂ W] [IsScalarTower ℝ ℂ W] [FiniteDimensional ℝ W] in
theorem cohom_cast_sum {ι : Type*}
    (Λ : Submodule ℤ W) [DiscreteTopology Λ] {m₁ m₂ : ℕ} (h : m₁ = m₂)
    (s : Finset ι) (f : ι → TorusDeRhamCohomology Λ m₁) :
    cast (congrArg (TorusDeRhamCohomology Λ) h) (∑ i ∈ s, f i) =
      ∑ i ∈ s, cast (congrArg (TorusDeRhamCohomology Λ) h) (f i) := by
  subst h; rfl

theorem strongPositive_one_cup_strongPositive
    (Λ : Submodule ℤ W) [DiscreteTopology Λ] [IsZLattice ℝ Λ] (k : ℕ)
    {δ : TorusDeRhamCohomology Λ 2} {β : TorusDeRhamCohomology Λ (2 * k)}
    (hδ : δ ∈ StrongPositiveCone Λ 1) (hβ : β ∈ StrongPositiveCone Λ k) :
    cast (congrArg (TorusDeRhamCohomology Λ) (by omega : 2 + 2 * k = 2 * (k + 1)))
      (torusDeRhamCup Λ 2 (2 * k) δ β) ∈ StrongPositiveCone Λ (k + 1) := by
  have h2k : 2 + 2 * k = 2 * (k + 1) := by omega
  obtain ⟨m₁, c₁, ℓ₁, hc₁, rfl⟩ := hδ
  obtain ⟨m₂, c₂, ℓ₂, hc₂, rfl⟩ := hβ
  rw [LinearMap.map_sum₂, cohom_cast_sum Λ h2k]
  refine strongPositiveCone_sum Λ (k + 1) Finset.univ _ fun p _ => ?_
  rw [map_sum, cohom_cast_sum Λ h2k]
  refine strongPositiveCone_sum Λ (k + 1) Finset.univ _ fun q _ => ?_
  rw [LinearMap.map_smul₂, map_smul, smul_smul,
    cohom_cast_csmul Λ h2k, decomposableStrongClass_one Λ (ℓ₁ p), ← Complex.ofReal_mul]
  refine strongPositiveCone_real_smul Λ (k + 1) (mul_nonneg (hc₁ p) (hc₂ q)) ?_
  refine ⟨1, fun _ => 1, fun _ => Fin.cons (ℓ₁ p 0) (ℓ₂ q), fun _ => zero_le_one, ?_⟩
  rw [Fin.sum_univ_one]
  simp only [Complex.ofReal_one, one_smul]
  let L' : Fin (k + 1) → W →L[ℂ] ℂ := Fin.cons (ℓ₁ p 0) (ℓ₂ q)
  have h0 : L' 0 = ℓ₁ p 0 := rfl
  have hsucc : L' ∘ Fin.succ = ℓ₂ q := by funext j; rfl
  change _ = cast (congrArg (TorusDeRhamCohomology Λ) h2k)
    (torusDeRhamCup Λ 2 (2 * k)
      (torusDeRhamEquiv Λ 2 (elementaryPositive11Covector (L' 0)))
      (decomposableStrongClass Λ k (L' ∘ Fin.succ)))
  rw [h0, hsucc]

theorem torusIterCupProduct_mem_strongPositive
    (Λ : Submodule ℤ W) [DiscreteTopology Λ] [IsZLattice ℝ Λ] :
    ∀ (k : ℕ) (δ : Fin k → TorusDeRhamCohomology Λ 2),
      (∀ j, δ j ∈ StrongPositiveCone Λ 1) →
        torusIterCupProduct Λ k δ ∈ StrongPositiveCone Λ k
  | 0, _, _ => ⟨1, fun _ => 1, fun _ => Fin.elim0, fun _ => zero_le_one, by
      rw [Fin.sum_univ_one]; simp [decomposableStrongClass, torusIterCupProduct]⟩
  | k + 1, δ, hδ =>
      strongPositive_one_cup_strongPositive Λ k (hδ 0)
        (torusIterCupProduct_mem_strongPositive Λ k (δ ∘ Fin.succ) fun j => hδ j.succ)

end StrongConeClosure

end

end TruthMines.Core.AlgebraicGeometry.Hodge.PositiveCycleCones
