module

public import TruthMines.Results.MarkmanWeilSecantHochschild.FourfoldClassification
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Coordinate Fiber Integration, Paired Orlov Factorization, and Hochschild Rank Additivity

Internal proof module establishing:
1. Basis-free Mukai duality on Markman's `[K : ℚ] = 4` secant classes
   (`mukaiDualInvolution_markmanSecantClass`).
2. Coordinate fiber integration `fiberIntegrateFourTorus` in any `R.toSesq`-orthonormal complex
   basis `B` and top-degree evaluation `(normOmega 4 0 * normOmega 4 1 * normOmega 4 2 * normOmega 4 3)`.
3. Exact 2-plane paired Orlov transform formula `markmanCheckPhi_secant_coord` on
   `ComplexTorus (prodLattice L L)`.
4. Partial Bogoliubov Grassmann intertwining and `3`-sector bidegree support decomposition proving
   `rk₂(ˇϕ_R(γ(v₁), γ(v₂))) = 64 + rk₂(γ(v₁)) + rk₂(γ(v₂))` and the `6`-value rational spectrum
   `{88, 94, 96, 100, 102, 104}`.
-/

@[expose] public section

namespace TruthMines.Results.MarkmanWeilSecantHochschild

open Complex Set
open scoped BigOperators DirectSum ExteriorAlgebra
open TruthMines.Core.Geometry.Hodge
open TruthMines.Core.Geometry.Hodge.TorusHodge
open TruthMines.Core.Geometry.Hodge.TorusDolbeaultSymbols
open TruthMines.Core.Geometry.Hodge.TorusLefschetzWedge
open TruthMines.QuarticCMHochschildRank

noncomputable section

/-! ### 1. Basis-free Mukai duality on Markman's `[K : ℚ] = 4` secant classes -/

section MukaiDualSecantBridge

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedSpace ℂ W]
  [IsScalarTower ℝ ℂ W] [FiniteDimensional ℝ W]

lemma dolbeaultTotalDegreePart_lof
    (Λ : Submodule ℤ W) [DiscreteTopology Λ]
    (k p q : ℕ) (α : TorusDolbeaultCohomology Λ p q) :
    dolbeaultTotalDegreePart Λ k (torusTotalDolbeaultLof Λ p q α) =
      if p + q = k then torusTotalDolbeaultLof Λ p q α else 0 := by
  unfold dolbeaultTotalDegreePart torusTotalDolbeaultLof
  rw [DirectSum.toModule_lof]
  split_ifs <;> rfl

lemma mukaiDualInvolution_lof
    (Λ : Submodule ℤ W) [DiscreteTopology Λ]
    (p q : ℕ) (α : TorusDolbeaultCohomology Λ p q) :
    mukaiDualInvolution Λ (torusTotalDolbeaultLof Λ p q α) =
      ((-1 : ℂ) ^ ((p + q) * (p + q - 1) / 2)) • torusTotalDolbeaultLof Λ p q α := by
  unfold mukaiDualInvolution torusTotalDolbeaultLof
  rw [DirectSum.toModule_lof, LinearMap.smul_apply]

lemma mukaiDualInvolution_of_totalDegreePart_eq_self_aux
    (Λ : Submodule ℤ W) [DiscreteTopology Λ]
    (k : ℕ) (z : TorusTotalDolbeault Λ) :
    mukaiDualInvolution Λ (dolbeaultTotalDegreePart Λ k z) =
      ((-1 : ℂ) ^ (k * (k - 1) / 2)) • dolbeaultTotalDegreePart Λ k z := by
  induction z using DirectSum.induction_on with
  | zero => simp
  | add x y hx hy =>
    rw [LinearMap.map_add, LinearMap.map_add, hx, hy, smul_add]
  | of pq α =>
    rw [← DirectSum.lof_eq_of ℂ]
    change mukaiDualInvolution Λ
        (dolbeaultTotalDegreePart Λ k (torusTotalDolbeaultLof Λ pq.1 pq.2 α)) =
      ((-1 : ℂ) ^ (k * (k - 1) / 2)) •
        dolbeaultTotalDegreePart Λ k (torusTotalDolbeaultLof Λ pq.1 pq.2 α)
    rw [dolbeaultTotalDegreePart_lof]
    by_cases h : pq.1 + pq.2 = k
    · rw [ite_eq_left h, mukaiDualInvolution_lof, h]
    · rw [ite_eq_right h, map_zero, smul_zero]

lemma mukaiDualInvolution_of_totalDegreePart_eq_self
    (Λ : Submodule ℤ W) [DiscreteTopology Λ]
    (k : ℕ) (z : TorusTotalDolbeault Λ) (hz : dolbeaultTotalDegreePart Λ k z = z) :
    mukaiDualInvolution Λ z = ((-1 : ℂ) ^ (k * (k - 1) / 2)) • z := by
  simpa only [hz] using mukaiDualInvolution_of_totalDegreePart_eq_self_aux Λ k z

lemma dolbeaultTotalDegreePart_deRhamToTotalDolbeault_same
    (Λ : Submodule ℤ W) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (k : ℕ) (c : TorusDeRhamCohomology Λ k) :
    dolbeaultTotalDegreePart Λ k (deRhamToTotalDolbeault Λ k c) =
      deRhamToTotalDolbeault Λ k c := by
  rw [← deRhamToTotalDolbeault_comp_totalDolbeaultToDeRham Λ k (deRhamToTotalDolbeault Λ k c),
    totalDolbeaultToDeRham_comp_deRhamToTotalDolbeault, dite_eq_left rfl]

lemma dolbeaultTotalDegreePart_unit
    (Λ : Submodule ℤ W) [DiscreteTopology Λ] :
    dolbeaultTotalDegreePart Λ 0 (torusTotalUnit Λ) = torusTotalUnit Λ := by
  unfold torusTotalUnit
  rw [dolbeaultTotalDegreePart_lof, ite_eq_left rfl]

lemma dolbeaultTotalDegreePart_cup_lof_lof
    (Λ : Submodule ℤ W) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (k₁ k₂ p₁ q₁ p₂ q₂ : ℕ)
    (α : TorusDolbeaultCohomology Λ p₁ q₁)
    (β : TorusDolbeaultCohomology Λ p₂ q₂) :
    dolbeaultTotalDegreePart Λ (k₁ + k₂)
        (torusTotalDolbeaultCup Λ
          (dolbeaultTotalDegreePart Λ k₁ (torusTotalDolbeaultLof Λ p₁ q₁ α))
          (dolbeaultTotalDegreePart Λ k₂ (torusTotalDolbeaultLof Λ p₂ q₂ β))) =
      torusTotalDolbeaultCup Λ
        (dolbeaultTotalDegreePart Λ k₁ (torusTotalDolbeaultLof Λ p₁ q₁ α))
        (dolbeaultTotalDegreePart Λ k₂ (torusTotalDolbeaultLof Λ p₂ q₂ β)) := by
  rw [dolbeaultTotalDegreePart_lof, dolbeaultTotalDegreePart_lof]
  by_cases h1 : p₁ + q₁ = k₁
  · rw [ite_eq_left h1]
    by_cases h2 : p₂ + q₂ = k₂
    · rw [ite_eq_left h2, torusTotalDolbeaultCup_lof, dolbeaultTotalDegreePart_lof,
        ite_eq_left (by omega)]
    · rw [ite_eq_right h2, map_zero, map_zero]
  · rw [ite_eq_right h1, map_zero, LinearMap.zero_apply, map_zero]

lemma dolbeaultTotalDegreePart_cup_aux
    (Λ : Submodule ℤ W) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (k₁ k₂ : ℕ) (x y : TorusTotalDolbeault Λ) :
    dolbeaultTotalDegreePart Λ (k₁ + k₂)
        (torusTotalDolbeaultCup Λ
          (dolbeaultTotalDegreePart Λ k₁ x) (dolbeaultTotalDegreePart Λ k₂ y)) =
      torusTotalDolbeaultCup Λ
        (dolbeaultTotalDegreePart Λ k₁ x) (dolbeaultTotalDegreePart Λ k₂ y) := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | add x₁ x₂ ih₁ ih₂ =>
    rw [LinearMap.map_add, LinearMap.map_add, LinearMap.add_apply, LinearMap.map_add, ih₁, ih₂]
  | of pq₁ α =>
    rw [← DirectSum.lof_eq_of ℂ]
    induction y using DirectSum.induction_on with
    | zero => simp
    | add y₁ y₂ jh₁ jh₂ =>
      rw [LinearMap.map_add, LinearMap.map_add, LinearMap.map_add, jh₁, jh₂]
    | of pq₂ β =>
      rw [← DirectSum.lof_eq_of ℂ]
      exact dolbeaultTotalDegreePart_cup_lof_lof Λ k₁ k₂ pq₁.1 pq₁.2 pq₂.1 pq₂.2 α β

lemma dolbeaultTotalDegreePart_cup
    (Λ : Submodule ℤ W) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    {k₁ k₂ : ℕ} {x y : TorusTotalDolbeault Λ}
    (hx : dolbeaultTotalDegreePart Λ k₁ x = x)
    (hy : dolbeaultTotalDegreePart Λ k₂ y = y) :
    dolbeaultTotalDegreePart Λ (k₁ + k₂) (torusTotalDolbeaultCup Λ x y) =
      torusTotalDolbeaultCup Λ x y := by
  simpa only [hx, hy] using dolbeaultTotalDegreePart_cup_aux Λ k₁ k₂ x y

lemma dolbeaultTotalDegreePart_pow_of_deg_two
    (Λ : Submodule ℤ W) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    {x : TorusTotalDolbeault Λ} (hx : dolbeaultTotalDegreePart Λ 2 x = x) :
    ∀ m : ℕ, dolbeaultTotalDegreePart Λ (2 * m) (torusTotalDolbeaultPow Λ x m) =
      torusTotalDolbeaultPow Λ x m
  | 0 => dolbeaultTotalDegreePart_unit Λ
  | m + 1 => by
      have hdeg : 2 + 2 * m = 2 * (m + 1) := by omega
      rw [← hdeg]
      exact dolbeaultTotalDegreePart_cup Λ hx (dolbeaultTotalDegreePart_pow_of_deg_two Λ hx m)

theorem mukaiDualInvolution_markmanSecantClass {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V]
    [IsScalarTower ℝ ℂ V] [FiniteDimensional ℝ V]
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L]
    (R : RiemannForm L) (t : ℕ) (Φ : V →L[ℂ] V) (q : ℚ) (v : Fin 4 → ℝ) :
    mukaiDualInvolution L (markmanSecantClass L R t Φ q v) =
      markmanSecantClass L R t Φ q ![v 0, -v 1, v 2, -v 3] := by
  have hΘ : dolbeaultTotalDegreePart L 2 (thetaDolbeault L R) = thetaDolbeault L R :=
    dolbeaultTotalDegreePart_deRhamToTotalDolbeault_same L 2 _
  have hΞ : dolbeaultTotalDegreePart L 2 (rmThetaDolbeault L R Φ) = rmThetaDolbeault L R Φ :=
    dolbeaultTotalDegreePart_deRhamToTotalDolbeault_same L 2 _
  have hU := mukaiDualInvolution_of_totalDegreePart_eq_self L 0 _ (dolbeaultTotalDegreePart_unit L)
  have hΘ1 := mukaiDualInvolution_of_totalDegreePart_eq_self L 2 _ hΘ
  have hΘ2 := mukaiDualInvolution_of_totalDegreePart_eq_self L 4 _
    (dolbeaultTotalDegreePart_pow_of_deg_two L hΘ 2)
  have hΘ3 := mukaiDualInvolution_of_totalDegreePart_eq_self L 6 _
    (dolbeaultTotalDegreePart_pow_of_deg_two L hΘ 3)
  have hΘ4 := mukaiDualInvolution_of_totalDegreePart_eq_self L 8 _
    (dolbeaultTotalDegreePart_pow_of_deg_two L hΘ 4)
  have hΞ1 := mukaiDualInvolution_of_totalDegreePart_eq_self L 2 _ hΞ
  have hΞ2 := mukaiDualInvolution_of_totalDegreePart_eq_self L 4 _
    (dolbeaultTotalDegreePart_pow_of_deg_two L hΞ 2)
  have hΞ3 := mukaiDualInvolution_of_totalDegreePart_eq_self L 6 _
    (dolbeaultTotalDegreePart_pow_of_deg_two L hΞ 3)
  have hΞ4 := mukaiDualInvolution_of_totalDegreePart_eq_self L 8 _
    (dolbeaultTotalDegreePart_pow_of_deg_two L hΞ 4)
  have hs0 : ((-1 : ℂ) ^ ((0 : ℕ) * ((0 : ℕ) - 1) / 2)) = 1 := by rfl
  have hs2 : ((-1 : ℂ) ^ (2 * (2 - 1) / 2)) = -1 := by norm_num
  have hs4 : ((-1 : ℂ) ^ (4 * (4 - 1) / 2)) = 1 := by norm_num
  have hs6 : ((-1 : ℂ) ^ (6 * (6 - 1) / 2)) = -1 := by norm_num
  have hs8 : ((-1 : ℂ) ^ (8 * (8 - 1) / 2)) = 1 := by norm_num
  rw [hs0, one_smul] at hU
  rw [hs2, neg_one_smul] at hΘ1 hΞ1
  rw [hs4, one_smul] at hΘ2 hΞ2
  rw [hs6, neg_one_smul] at hΘ3 hΞ3
  rw [hs8, one_smul] at hΘ4 hΞ4
  have hα : mukaiDualInvolution L (secantAlpha L R q) = secantAlpha L R q := by
    unfold secantAlpha; dsimp only
    rw [map_add, map_sub, map_smul, map_smul, hU, hΘ2, hΘ4]
  have hβ : mukaiDualInvolution L (secantBeta L R q) = -secantBeta L R q := by
    unfold secantBeta; dsimp only
    rw [map_sub, map_smul, hΘ1, hΘ3, smul_neg]; abel
  have hαT : mukaiDualInvolution L (secantAlphaTilde L R t Φ q) = secantAlphaTilde L R t Φ q := by
    unfold secantAlphaTilde; dsimp only
    rw [map_add, map_sub, map_smul, map_smul, hU, hΞ2, hΞ4]
  have hβT : mukaiDualInvolution L (secantSqrtTBetaTilde L R t Φ q) =
      -secantSqrtTBetaTilde L R t Φ q := by
    unfold secantSqrtTBetaTilde; dsimp only
    rw [map_sub, map_smul, hΞ1, hΞ3, smul_neg]; abel
  have hv0 : (![v 0, -v 1, v 2, -v 3] : Fin 4 → ℝ) 0 = v 0 := rfl
  have hv1 : (![v 0, -v 1, v 2, -v 3] : Fin 4 → ℝ) 1 = -v 1 := rfl
  have hv2 : (![v 0, -v 1, v 2, -v 3] : Fin 4 → ℝ) 2 = v 2 := rfl
  have hv3 : (![v 0, -v 1, v 2, -v 3] : Fin 4 → ℝ) 3 = -v 3 := rfl
  unfold markmanSecantClass
  rw [hv0, hv1, hv2, hv3]
  simp only [map_add, map_smul, hα, hβ, hαT, hβT, smul_neg, Complex.ofReal_neg, neg_smul]

end MukaiDualSecantBridge

/-! ### 2. Coordinate fiber integration `fiberIntegrateFourTorus` in an orthonormal frame -/

section CoordinateFiberIntegration

/-- Coordinate inclusion of fiber forms (`0..3`) into `DolbeaultCohomology ℂ 12`. -/
def embedFiberCotangent : CotangentSpace ℂ 4 →ₗ[ℂ] CotangentSpace ℂ 12 where
  toFun p :=
    (fun k => if h : k.val < 4 then p.1 ⟨k.val, h⟩ else 0,
     fun k => if h : k.val < 4 then p.2 ⟨k.val, h⟩ else 0)
  map_add' p q := by
    ext k <;> by_cases h : k.val < 4 <;> simp [h]
  map_smul' c p := by
    ext k <;> by_cases h : k.val < 4 <;> simp [h]

def embedFiber : DolbeaultCohomology ℂ 4 →ₐ[ℂ] DolbeaultCohomology ℂ 12 :=
  ExteriorAlgebra.map embedFiberCotangent

/-- Coordinate inclusion of base forms (`4..11`) into `DolbeaultCohomology ℂ 12`. -/
def embedBaseCotangent : CotangentSpace ℂ 8 →ₗ[ℂ] CotangentSpace ℂ 12 where
  toFun p :=
    (fun k => if h : 4 ≤ k.val then p.1 ⟨k.val - 4, by omega⟩ else 0,
     fun k => if h : 4 ≤ k.val then p.2 ⟨k.val - 4, by omega⟩ else 0)
  map_add' p q := by
    ext k <;> by_cases h : 4 ≤ k.val <;> simp [h]
  map_smul' c p := by
    ext k <;> by_cases h : 4 ≤ k.val <;> simp [h]

def embedBase : DolbeaultCohomology ℂ 8 →ₐ[ℂ] DolbeaultCohomology ℂ 12 :=
  ExteriorAlgebra.map embedBaseCotangent

lemma embedFiber_ι (p : CotangentSpace ℂ 4) :
    embedFiber (ExteriorAlgebra.ι ℂ p) = ExteriorAlgebra.ι ℂ (embedFiberCotangent p) :=
  ExteriorAlgebra.map_apply_ι embedFiberCotangent p

lemma embedBase_ι (p : CotangentSpace ℂ 8) :
    embedBase (ExteriorAlgebra.ι ℂ p) = ExteriorAlgebra.ι ℂ (embedBaseCotangent p) :=
  ExteriorAlgebra.map_apply_ι embedBaseCotangent p

lemma embedFiber_normHolo (j : Fin 4) :
    embedFiber (normHolo 4 j) = normHolo 12 (Fin.castAdd 8 j) := by
  unfold normHolo
  rw [AlgHom.map_smul_of_tower, embedFiber_ι]
  congr 2
  ext k
  · dsimp [embedFiberCotangent]
    by_cases hk : k.val < 4
    · rw [dite_eq_left hk]
      by_cases hkj : (⟨k.val, hk⟩ : Fin 4) = j
      · have hkj12 : k = Fin.castAdd 8 j := by
          ext; simpa only [Fin.val_castAdd] using congrArg Fin.val hkj
        rw [hkj, hkj12]; simp
      · have hkj12 : k ≠ Fin.castAdd 8 j := by
          intro h; apply hkj; ext; simpa [Fin.val_castAdd] using congrArg Fin.val h
        simp [Pi.single_eq_of_ne hkj, Pi.single_eq_of_ne hkj12]
    · rw [dite_eq_right hk]
      have hkj12 : k ≠ Fin.castAdd 8 j := by
        intro h; exact hk (by rw [h]; exact j.isLt)
      simp [Pi.single_eq_of_ne hkj12]
  · dsimp [embedFiberCotangent]; split_ifs <;> rfl

lemma embedFiber_normAnti (j : Fin 4) :
    embedFiber (normAnti 4 j) = normAnti 12 (Fin.castAdd 8 j) := by
  unfold normAnti
  rw [embedFiber_ι]
  congr 1
  ext k
  · dsimp [embedFiberCotangent]; split_ifs <;> rfl
  · dsimp [embedFiberCotangent]
    by_cases hk : k.val < 4
    · rw [dite_eq_left hk]
      by_cases hkj : (⟨k.val, hk⟩ : Fin 4) = j
      · have hkj12 : k = Fin.castAdd 8 j := by
          ext; simpa only [Fin.val_castAdd] using congrArg Fin.val hkj
        rw [hkj, hkj12]; simp
      · have hkj12 : k ≠ Fin.castAdd 8 j := by
          intro h; apply hkj; ext; simpa [Fin.val_castAdd] using congrArg Fin.val h
        simp [Pi.single_eq_of_ne hkj, Pi.single_eq_of_ne hkj12]
    · rw [dite_eq_right hk]
      have hkj12 : k ≠ Fin.castAdd 8 j := by
        intro h; exact hk (by rw [h]; exact j.isLt)
      simp [Pi.single_eq_of_ne hkj12]

lemma embedFiber_normOmega (j : Fin 4) :
    embedFiber (normOmega 4 j) = normOmega 12 (Fin.castAdd 8 j) := by
  unfold normOmega
  rw [map_mul, embedFiber_normHolo, embedFiber_normAnti]

lemma embedBase_normHolo (a : Fin 8) :
    embedBase (normHolo 8 a) = normHolo 12 (Fin.natAdd 4 a) := by
  unfold normHolo
  rw [AlgHom.map_smul_of_tower, embedBase_ι]
  congr 2
  ext k
  · dsimp [embedBaseCotangent]
    by_cases hk : 4 ≤ k.val
    · rw [dite_eq_left hk]
      by_cases hka : (⟨k.val - 4, by omega⟩ : Fin 8) = a
      · have hval : k.val - 4 = a.val := congrArg Fin.val hka
        have hka12 : k = Fin.natAdd 4 a := by
          ext; simp only [Fin.val_natAdd]; omega
        rw [hka, hka12]; simp
      · have hka12 : k ≠ Fin.natAdd 4 a := by
          intro h; apply hka; ext
          have hval : k.val = 4 + a.val := by simpa [Fin.val_natAdd] using congrArg Fin.val h
          dsimp; omega
        simp [Pi.single_eq_of_ne hka, Pi.single_eq_of_ne hka12]
    · rw [dite_eq_right hk]
      have hka12 : k ≠ Fin.natAdd 4 a := by
        intro h; apply hk
        have hval : k.val = 4 + a.val := by simpa [Fin.val_natAdd] using congrArg Fin.val h
        omega
      simp [Pi.single_eq_of_ne hka12]
  · dsimp [embedBaseCotangent]; split_ifs <;> rfl

lemma embedBase_normAnti (b : Fin 8) :
    embedBase (normAnti 8 b) = normAnti 12 (Fin.natAdd 4 b) := by
  unfold normAnti
  rw [embedBase_ι]
  congr 1
  ext k
  · dsimp [embedBaseCotangent]; split_ifs <;> rfl
  · dsimp [embedBaseCotangent]
    by_cases hk : 4 ≤ k.val
    · rw [dite_eq_left hk]
      by_cases hkb : (⟨k.val - 4, by omega⟩ : Fin 8) = b
      · have hval : k.val - 4 = b.val := congrArg Fin.val hkb
        have hkb12 : k = Fin.natAdd 4 b := by
          ext; simp only [Fin.val_natAdd]; omega
        rw [hkb, hkb12]; simp
      · have hkb12 : k ≠ Fin.natAdd 4 b := by
          intro h; apply hkb; ext
          have hval : k.val = 4 + b.val := by simpa [Fin.val_natAdd] using congrArg Fin.val h
          dsimp; omega
        simp [Pi.single_eq_of_ne hkb, Pi.single_eq_of_ne hkb12]
    · rw [dite_eq_right hk]
      have hkb12 : k ≠ Fin.natAdd 4 b := by
        intro h; apply hk
        have hval : k.val = 4 + b.val := by simpa [Fin.val_natAdd] using congrArg Fin.val h
        omega
      simp [Pi.single_eq_of_ne hkb12]

lemma embedBase_normOmega (a : Fin 8) :
    embedBase (normOmega 8 a) = normOmega 12 (Fin.natAdd 4 a) := by
  unfold normOmega
  rw [map_mul, embedBase_normHolo, embedBase_normAnti]

lemma iterCurryLeftLM_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ∀ (m r : ℕ) (u : Fin m → E) (ω : E [⋀^Fin (r + m)]→L[ℝ] ℂ) (w : Fin r → E),
      iterCurryLeftLM m u ω w =
        ω (fun k : Fin (r + m) =>
          if h : k.val < m then u ⟨k.val, h⟩ else w ⟨k.val - m, by omega⟩)
  | 0, r, _, ω, w => by
      change ω w = _
      congr 1
  | m + 1, r, u, ω, w => by
      change iterCurryLeftLM m (u ∘ Fin.succ) (ω.curryLeft (u 0)) w = _
      rw [iterCurryLeftLM_apply m r (u ∘ Fin.succ) (ω.curryLeft (u 0)) w,
        ContinuousAlternatingMap.curryLeft_apply_apply]
      congr 1
      funext k
      cases k using Fin.cases with
      | zero =>
        simp
      | succ j =>
        rw [Matrix.cons_val_succ]
        by_cases hj : j.val < m
        · have hj1 : (j.succ).val < m + 1 := by simp [Fin.val_succ]; omega
          rw [dite_eq_left hj, dite_eq_left hj1]
          rfl
        · have hj1 : ¬ (j.succ).val < m + 1 := by simp [Fin.val_succ]; omega
          rw [dite_eq_right hj, dite_eq_right hj1]
          congr 1
          ext; simp [Fin.val_succ]

lemma dolbeaultToAlt_fiberIntegrateFourTorus {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V]
    [IsScalarTower ℝ ℂ V] [FiniteDimensional ℝ V]
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L]
    {R : RiemannForm L} (M : PrincipalMarking R (Fin 4))
    (B : Module.Basis (Fin 4) ℂ V)
    (hB : ∀ i j : Fin 4, R.toSesq (B i) (B j) = if i = j then 1 else 0)
    (r : ℕ) (y : TorusTotalDolbeault (prodLattice L (prodLattice L L))) :
    dolbeaultToAlt (prodLattice L L) r (fiberIntegrateFourTorus L M y) =
      (iterCurryLeftLM 8
        (fun i => ContinuousLinearMap.inl ℝ V (V × V) (TorusLefschetzFrame.realFrame B i))
        (dolbeaultToAlt (prodLattice L (prodLattice L L)) (r + 8) y)).compContinuousLinearMap
        (ContinuousLinearMap.inr ℝ V (V × V)) := by
  let Λ₃ := prodLattice L (prodLattice L L)
  let Λ₂ := prodLattice L L
  let inlR : V →L[ℝ] V × (V × V) := ContinuousLinearMap.inl ℝ V (V × V)
  let inrR : (V × V) →L[ℝ] V × (V × V) := ContinuousLinearMap.inr ℝ V (V × V)
  by_cases hr : r < 17
  · have _ : FiniteDimensional ℂ V := B.finiteDimensional_of_finite
    let BM := firstHalf_complexBasis M
    let vM := markingIntBasis M
    let RFrameM := TorusLefschetzFrame.realFrame BM
    let RFrameB := TorusLefschetzFrame.realFrame B
    have hvol1 : TorusIntegration.cellVolume L B vM = 1 :=
      cellVolume_eq_one_of_sesq_orthonormal L R M B hB
    -- Use `TorusIntegration.classIntegral_frame_independent` with `complexBasisCovector`
    let sTop : Set.powersetCard (Fin (4 * 2)) (4 * 2) := ⟨Finset.univ, by simp⟩
    let detAlt : Alt (4 * 2) V := TorusLefschetzCoefficients.complexBasisCovector RFrameM sTop
    have hdet_eval : ∀ x : Fin (4 * 2) → V,
        detAlt x = (RFrameM.det x : ℂ) * detAlt RFrameM := by
      intro x
      let A : V [⋀^Fin (4 * 2)]→ₗ[ℝ] ℂ :=
        (LinearMap.toSpanSingleton ℝ ℂ (detAlt RFrameM)).compAlternatingMap RFrameM.det
      have hA : detAlt.toAlternatingMap = A := by
        apply RFrameM.ext_alternating
        intro f hf
        let σ : Equiv.Perm (Fin (4 * 2)) :=
          Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf)
        change detAlt.toAlternatingMap (RFrameM ∘ σ) = A (RFrameM ∘ σ)
        rw [AlternatingMap.map_perm, AlternatingMap.map_perm]
        congr 1; simp [A, Module.Basis.det_self]
      have hx := DFunLike.congr_fun hA x
      simpa [A, Complex.real_smul] using hx
    have hdetM_ne : detAlt RFrameM ≠ 0 := by
      intro h0
      have h1 : detAlt (TorusLefschetzCoefficients.tuple RFrameM sTop) = 1 := by
        have hc := TorusLefschetzCoefficients.coeff_complexBasisCovector RFrameM sTop sTop
        simpa [TorusLefschetzCoefficients.coeffLinear_apply, detAlt] using hc
      rw [hdet_eval, h0, mul_zero] at h1
      exact zero_ne_one h1
    have hframe0 := TorusIntegration.classIntegral_frame_independent
      (L := L) (B := BM) (C := B) (v := vM) (torusDeRhamEquiv L (4 * 2) detAlt)
    change (TorusIntegration.cellVolume L BM vM : ℂ) *
        ((torusDeRhamEquiv L (4 * 2)).symm (torusDeRhamEquiv L (4 * 2) detAlt) RFrameM) =
      (TorusIntegration.cellVolume L B vM : ℂ) *
        ((torusDeRhamEquiv L (4 * 2)).symm (torusDeRhamEquiv L (4 * 2) detAlt) RFrameB) at hframe0
    rw [(torusDeRhamEquiv L (4 * 2)).symm_apply_apply, hvol1, Complex.ofReal_one, one_mul,
      hdet_eval RFrameB] at hframe0
    have hframe : (TorusIntegration.cellVolume L BM vM : ℂ) = (RFrameM.det RFrameB : ℂ) :=
      mul_right_cancel₀ hdetM_ne hframe0
    unfold fiberIntegrateFourTorus
    rw [LinearMap.sum_apply, map_sum, Finset.sum_eq_single r]
    · dsimp only
      simp only [LinearMap.comp_apply, LinearMap.smul_apply, map_smul,
        LinearEquiv.coe_coe, dolbeaultToAlt_deRhamToTotalDolbeault_same]
      let ω : Alt (r + 8) (V × (V × V)) := dolbeaultToAlt Λ₃ (r + 8) y
      change (TorusIntegration.cellVolume L BM vM : ℂ) •
          ((iterCurryLeftLM 8 (fun i => inlR (RFrameM i)) ω).compContinuousLinearMap inrR) =
        (iterCurryLeftLM 8 (fun i => inlR (RFrameB i)) ω).compContinuousLinearMap inrR
      rw [hframe]
      ext w
      simp only [ContinuousAlternatingMap.smul_apply,
        ContinuousAlternatingMap.compContinuousLinearMap_apply,
        iterCurryLeftLM_apply, smul_eq_mul]
      let sliceVec : (Fin (4 * 2) → V) → (Fin (r + 8) → V × (V × V)) := fun u k =>
        if h : k.val < 8 then inlR (u ⟨k.val, h⟩) else inrR (w ⟨k.val - 8, by omega⟩)
      let η : V [⋀^Fin (4 * 2)]→ₗ[ℝ] ℂ :=
        { toFun := fun u => ω (sliceVec u)
          map_update_add' := fun {mdec} u idx x₁ x₂ => by
            have hdec : mdec = instDecidableEqFin (4 * 2) := Subsingleton.elim _ _
            subst hdec
            let idx' : Fin (r + 8) := ⟨idx.val, by omega⟩
            have hupd : ∀ z : V, sliceVec (Function.update u idx z) =
                Function.update (sliceVec u) idx' (inlR z) := by
              intro z; funext k
              by_cases hk : k = idx'
              · subst hk; simp [sliceVec, idx', idx.isLt]
              · by_cases hlt : k.val < 8
                · have hne : (⟨k.val, hlt⟩ : Fin (4 * 2)) ≠ idx := fun h =>
                    hk (Fin.ext (by simpa [idx'] using congrArg Fin.val h))
                  simp [sliceVec, hlt, hk, Function.update_of_ne hne]
                · simp [sliceVec, hlt, hk]
            rw [hupd (x₁ + x₂), map_add inlR, ω.map_update_add,
              ← hupd x₁, ← hupd x₂]
          map_update_smul' := fun {mdec} u idx c x => by
            have hdec : mdec = instDecidableEqFin (4 * 2) := Subsingleton.elim _ _
            subst hdec
            let idx' : Fin (r + 8) := ⟨idx.val, by omega⟩
            have hupd : ∀ z : V, sliceVec (Function.update u idx z) =
                Function.update (sliceVec u) idx' (inlR z) := by
              intro z; funext k
              by_cases hk : k = idx'
              · subst hk; simp [sliceVec, idx', idx.isLt]
              · by_cases hlt : k.val < 8
                · have hne : (⟨k.val, hlt⟩ : Fin (4 * 2)) ≠ idx := fun h =>
                    hk (Fin.ext (by simpa [idx'] using congrArg Fin.val h))
                  simp [sliceVec, hlt, hk, Function.update_of_ne hne]
                · simp [sliceVec, hlt, hk]
            rw [hupd (c • x), map_smul inlR, ω.map_update_smul,
              ← hupd x, Complex.real_smul]
          map_eq_zero_of_eq' := fun u i j hij hne => by
            let i' : Fin (r + 8) := ⟨i.val, by omega⟩
            let j' : Fin (r + 8) := ⟨j.val, by omega⟩
            have hne' : i' ≠ j' := fun h =>
              hne (Fin.ext (by simpa [i', j'] using congrArg Fin.val h))
            apply ω.toAlternatingMap.map_eq_zero_of_eq (sliceVec u) _ hne'
            simp [sliceVec, i', j', i.isLt, j.isLt, hij] }
      let ηDet : V [⋀^Fin (4 * 2)]→ₗ[ℝ] ℂ :=
        (LinearMap.toSpanSingleton ℝ ℂ (η RFrameM)).compAlternatingMap RFrameM.det
      have hη_eq : η = ηDet := by
        apply RFrameM.ext_alternating
        intro f hf
        let σ : Equiv.Perm (Fin (4 * 2)) :=
          Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf)
        change η (RFrameM ∘ σ) = ηDet (RFrameM ∘ σ)
        rw [AlternatingMap.map_perm, AlternatingMap.map_perm]
        congr 1
        simp [ηDet, Module.Basis.det_self]
      have heval := DFunLike.congr_fun hη_eq (⇑RFrameB)
      change ω (sliceVec RFrameB) = (RFrameM.det RFrameB : ℂ) * ω (sliceVec RFrameM) at heval
      exact heval.symm
    · intro s _ hsr
      exact dolbeaultToAlt_deRhamToTotalDolbeault_of_ne Λ₂ hsr _
    · intro h; exfalso; exact h (Finset.mem_range.mpr hr)
  · have hdim : Module.finrank ℝ (V × V) < r := by
      have hr2 := finrank_real_eq_two_mul_of_basis (prodEightBasis B)
      omega
    have h1 := alt_eq_zero_of_finrank_lt hdim
      (dolbeaultToAlt (prodLattice L L) r (fiberIntegrateFourTorus L M y))
    have h2 := alt_eq_zero_of_finrank_lt hdim
      ((iterCurryLeftLM 8
        (fun i => ContinuousLinearMap.inl ℝ V (V × V) (TorusLefschetzFrame.realFrame B i))
        (dolbeaultToAlt (prodLattice L (prodLattice L L)) (r + 8) y)).compContinuousLinearMap
        (ContinuousLinearMap.inr ℝ V (V × V)))
    rw [h1, h2]

lemma leftWedge_iterCurryLeftLM_eight_of_vanish {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {r : ℕ}
    (l : E →L[ℝ] ℂ) (u : Fin 8 → E) (hl : ∀ i : Fin 8, l (u i) = 0)
    (a : Alt (r + 8) E) :
    iterCurryLeftLM 8 u (leftWedge l a) = leftWedge l (iterCurryLeftLM 8 u a) := by
  have hstep : ∀ {k : ℕ} (z : E) (hz : l z = 0) (η : Alt (k + 1) E),
      (leftWedge l η).curryLeft z = -leftWedge l (η.curryLeft z) := by
    intro k z hz η
    have h := leftWedge_curryLeft l η z
    rw [hz] at h
    have hz0 : (0 : ℂ) • η = 0 := zero_smul ℂ η
    rw [hz0, add_eq_zero_iff_eq_neg] at h
    exact h
  have hneg : ∀ {k : ℕ} (η : Alt (k + 1) E), leftWedge l (-η) = -leftWedge l η := by
    intro k η; ext v; simp [leftWedge_apply]
  have hcurry_neg : ∀ {k : ℕ} (z : E) (η : Alt (k + 1) E),
      (-η).curryLeft z = -(η.curryLeft z) := by
    intro k z η; ext v; rfl
  ext w
  change ((((leftWedge l a).curryLeft (u 0)).curryLeft (u 1)).curryLeft (u 2)
    |>.curryLeft (u 3) |>.curryLeft (u 4) |>.curryLeft (u 5)
    |>.curryLeft (u 6) |>.curryLeft (u 7)) w =
    leftWedge l ((((a.curryLeft (u 0)).curryLeft (u 1)).curryLeft (u 2)
      |>.curryLeft (u 3) |>.curryLeft (u 4) |>.curryLeft (u 5)
      |>.curryLeft (u 6) |>.curryLeft (u 7))) w
  rw [hstep (u 0) (hl 0),
    hcurry_neg, hstep (u 1) (hl 1), neg_neg,
    hstep (u 2) (hl 2),
    hcurry_neg, hstep (u 3) (hl 3), neg_neg,
    hstep (u 4) (hl 4),
    hcurry_neg, hstep (u 5) (hl 5), neg_neg,
    hstep (u 6) (hl 6),
    hcurry_neg, hstep (u 7) (hl 7), neg_neg]

private lemma embedBase_oneCovector_vanish_inl {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V]
    [IsScalarTower ℝ ℂ V] [FiniteDimensional ℝ V]
    (B : Module.Basis (Fin 4) ℂ V) (p : CotangentSpace ℂ 8) (y : V) :
    (oneCovectorToCLM (coordPairToInvOneFormsEquiv (tripleTwelveBasis B) (embedBaseCotangent p)).1.val +
      oneCovectorToCLM (coordPairToInvOneFormsEquiv (tripleTwelveBasis B) (embedBaseCotangent p)).2.val)
      (ContinuousLinearMap.inl ℝ V (V × V) y) = 0 := by
  let B₃ := tripleTwelveBasis B
  let inlR : V →L[ℝ] V × (V × V) := ContinuousLinearMap.inl ℝ V (V × V)
  rw [oneCovectorToCLM_coordPair]
  simp only [_root_.add_apply, _root_.sum_apply, _root_.smul_apply]
  have hrepr0 : ∀ k : Fin 12, 4 ≤ k.val → B₃.repr (inlR y) k = 0 := by
    intro k hk4
    have hinl : inlR y = ∑ j : Fin 4, B.repr y j • B₃ (Fin.castAdd 8 j) := by
      conv_lhs => rw [← B.sum_repr y]
      change (∑ j : Fin 4, B.repr y j • B j, ((0 : V), (0 : V))) = _
      have hsum : (∑ j : Fin 4, B.repr y j • B j, ((0 : V), (0 : V))) =
          ∑ j : Fin 4, B.repr y j • (B j, ((0 : V), (0 : V))) := by
        apply Prod.ext
        · simp [Prod.fst_sum]
        · apply Prod.ext
          · simp [Prod.snd_sum]
          · simp [Prod.snd_sum]
      rw [hsum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [tripleTwelveBasis_y]
    rw [hinl, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [map_smul, B₃.repr_self, Finsupp.smul_apply, Finsupp.single_apply]
    have hne : Fin.castAdd 8 j ≠ k := by
      intro h; have := congrArg Fin.val h; simp only [Fin.val_castAdd] at this; omega
    simp [hne]
  have h1 : ∑ k : Fin 12, (embedBaseCotangent p).1 k *
      TorusLefschetz.holomorphicCoordinate B₃ k (inlR y) = 0 := by
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hk4 : 4 ≤ k.val
    · change (embedBaseCotangent p).1 k * B₃.repr (inlR y) k = 0
      rw [hrepr0 k hk4, mul_zero]
    · dsimp [embedBaseCotangent]; rw [dite_eq_right hk4, zero_mul]
  have h2 : ∑ k : Fin 12, (embedBaseCotangent p).2 k *
      TorusLefschetz.conjugateCoordinate B₃ k (inlR y) = 0 := by
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hk4 : 4 ≤ k.val
    · change (embedBaseCotangent p).2 k * starRingEnd ℂ (B₃.repr (inlR y) k) = 0
      rw [hrepr0 k hk4, map_zero, mul_zero]
    · dsimp [embedBaseCotangent]; rw [dite_eq_right hk4, zero_mul]
  simp only [smul_eq_mul]
  rw [h1, h2, add_zero]

private lemma embedBase_oneCovector_comp_inr {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V]
    [IsScalarTower ℝ ℂ V] [FiniteDimensional ℝ V]
    (B : Module.Basis (Fin 4) ℂ V) (p : CotangentSpace ℂ 8) :
    (oneCovectorToCLM (coordPairToInvOneFormsEquiv (tripleTwelveBasis B) (embedBaseCotangent p)).1.val +
      oneCovectorToCLM (coordPairToInvOneFormsEquiv (tripleTwelveBasis B) (embedBaseCotangent p)).2.val).comp
      (ContinuousLinearMap.inr ℝ V (V × V)) =
    (oneCovectorToCLM (coordPairToInvOneFormsEquiv (prodEightBasis B) p).1.val +
      oneCovectorToCLM (coordPairToInvOneFormsEquiv (prodEightBasis B) p).2.val) := by
  let B₂ := prodEightBasis B
  let B₃ := tripleTwelveBasis B
  let inrR : (V × V) →L[ℝ] V × (V × V) := ContinuousLinearMap.inr ℝ V (V × V)
  rw [oneCovectorToCLM_coordPair, oneCovectorToCLM_coordPair]
  apply ContinuousLinearMap.ext
  intro x
  simp only [ContinuousLinearMap.comp_apply, _root_.add_apply, _root_.sum_apply,
    _root_.smul_apply]
  have hrepr_inr : ∀ a : Fin 8, B₃.repr (inrR x) (Fin.natAdd 4 a) = B₂.repr x a := by
    intro a
    have hinr : inrR x = ∑ j : Fin 8, B₂.repr x j • B₃ (Fin.natAdd 4 j) := by
      conv_lhs => rw [← B₂.sum_repr x]
      change ((0 : V), ∑ j : Fin 8, B₂.repr x j • B₂ j) = _
      have hsum : ((0 : V), ∑ j : Fin 8, B₂.repr x j • B₂ j) =
          ∑ j : Fin 8, B₂.repr x j • ((0 : V), B₂ j) := by
        apply Prod.ext
        · simp [Prod.fst_sum]
        · simp [Prod.snd_sum]
      rw [hsum]
      refine Finset.sum_congr rfl fun j _ => ?_
      congr 1
      dsimp [B₃, tripleTwelveBasis]
      rw [Module.Basis.reindex_apply]
      have hs : finSumFinEquiv.symm (Fin.natAdd 4 j) = Sum.inr j :=
        finSumFinEquiv.symm_apply_apply (Sum.inr j)
      rw [hs, Module.Basis.prod_apply]; rfl
    rw [hinr, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply, Finset.sum_eq_single a]
    · rw [map_smul, B₃.repr_self, Finsupp.smul_apply, Finsupp.single_eq_same,
        smul_eq_mul, mul_one]
    · intro j _ hja
      have hne : Fin.natAdd 4 j ≠ Fin.natAdd 4 a := by
        intro h; apply hja; ext
        have hv := congrArg Fin.val h; simp only [Fin.val_natAdd] at hv; omega
      rw [map_smul, B₃.repr_self, Finsupp.smul_apply, Finsupp.single_eq_of_ne (Ne.symm hne),
        smul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  congr 1
  · rw [Fin.sum_univ_add (a := 4) (b := 8)]
    have hz : ∑ i : Fin 4, (embedBaseCotangent p).1 (Fin.castAdd 8 i) *
        TorusLefschetz.holomorphicCoordinate B₃ (Fin.castAdd 8 i) (inrR x) = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      have hnot : ¬ 4 ≤ i.val := by omega
      dsimp [embedBaseCotangent]; rw [dite_eq_right hnot, zero_mul]
    simp only [smul_eq_mul]; rw [hz, zero_add]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hge : 4 ≤ 4 + a.val := by omega
    have hsub : (⟨4 + a.val - 4, by omega⟩ : Fin 8) = a := by ext; dsimp; omega
    congr 1
    · dsimp [embedBaseCotangent]; rw [dite_eq_left hge, hsub]
    · exact hrepr_inr a
  · rw [Fin.sum_univ_add (a := 4) (b := 8)]
    have hz : ∑ i : Fin 4, (embedBaseCotangent p).2 (Fin.castAdd 8 i) *
        TorusLefschetz.conjugateCoordinate B₃ (Fin.castAdd 8 i) (inrR x) = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      have hnot : ¬ 4 ≤ i.val := by omega
      dsimp [embedBaseCotangent]; rw [dite_eq_right hnot, zero_mul]
    simp only [smul_eq_mul]; rw [hz, zero_add]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hge : 4 ≤ 4 + a.val := by omega
    have hsub : (⟨4 + a.val - 4, by omega⟩ : Fin 8) = a := by ext; dsimp; omega
    congr 1
    · dsimp [embedBaseCotangent]; rw [dite_eq_left hge, hsub]
    · change starRingEnd ℂ (B₃.repr (inrR x) (Fin.natAdd 4 a)) =
        starRingEnd ℂ (B₂.repr x a)
      rw [hrepr_inr a]

private lemma oneWedge_fiberIntegrate_alt_step {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V]
    [IsScalarTower ℝ ℂ V] [FiniteDimensional ℝ V]
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L]
    (B : Module.Basis (Fin 4) ℂ V) (p : CotangentSpace ℂ 8)
    (x₃ : TorusTotalDolbeault (prodLattice L (prodLattice L L)))
    (x₂ : TorusTotalDolbeault (prodLattice L L))
    (ih : ∀ m : ℕ,
      (iterCurryLeftLM 8
        (fun i => ContinuousLinearMap.inl ℝ V (V × V) (TorusLefschetzFrame.realFrame B i))
        (dolbeaultToAlt (prodLattice L (prodLattice L L)) (m + 8) x₃)).compContinuousLinearMap
        (ContinuousLinearMap.inr ℝ V (V × V)) =
      dolbeaultToAlt (prodLattice L L) m x₂)
    (r : ℕ) :
    (iterCurryLeftLM 8
      (fun i => ContinuousLinearMap.inl ℝ V (V × V) (TorusLefschetzFrame.realFrame B i))
      (dolbeaultToAlt (prodLattice L (prodLattice L L)) (r + 8)
        (torusTotalOneWedge (prodLattice L (prodLattice L L))
          (coordPairToInvOneFormsEquiv (tripleTwelveBasis B) (embedBaseCotangent p))
          x₃))).compContinuousLinearMap
      (ContinuousLinearMap.inr ℝ V (V × V)) =
    dolbeaultToAlt (prodLattice L L) r
      (torusTotalOneWedge (prodLattice L L)
        (coordPairToInvOneFormsEquiv (prodEightBasis B) p) x₂) := by
  let Λ₃ := prodLattice L (prodLattice L L)
  let Λ₂ := prodLattice L L
  let B₂ := prodEightBasis B
  let B₃ := tripleTwelveBasis B
  let inlR : V →L[ℝ] V × (V × V) := ContinuousLinearMap.inl ℝ V (V × V)
  let inrR : (V × V) →L[ℝ] V × (V × V) := ContinuousLinearMap.inr ℝ V (V × V)
  let uVec : Fin 8 → V × (V × V) := fun i => inlR (TorusLefschetzFrame.realFrame B i)
  let l₃ : V × (V × V) →L[ℝ] ℂ :=
    oneCovectorToCLM (coordPairToInvOneFormsEquiv B₃ (embedBaseCotangent p)).1.val +
      oneCovectorToCLM (coordPairToInvOneFormsEquiv B₃ (embedBaseCotangent p)).2.val
  let l₂ : V × V →L[ℝ] ℂ :=
    oneCovectorToCLM (coordPairToInvOneFormsEquiv B₂ p).1.val +
      oneCovectorToCLM (coordPairToInvOneFormsEquiv B₂ p).2.val
  have hl_vanish : ∀ i : Fin 8, l₃ (uVec i) = 0 :=
    fun i => embedBase_oneCovector_vanish_inl B p (TorusLefschetzFrame.realFrame B i)
  have hl_inr : l₃.comp inrR = l₂ :=
    embedBase_oneCovector_comp_inr B p
  cases r with
  | zero =>
    have hlhs : dolbeaultToAlt Λ₃ (0 + 8)
        (torusTotalOneWedge Λ₃
          (coordPairToInvOneFormsEquiv B₃ (embedBaseCotangent p)) x₃) =
        leftWedge l₃ (dolbeaultToAlt Λ₃ 7 x₃) :=
      dolbeaultToAlt_oneWedge_succ Λ₃ _ 7 x₃
    change (iterCurryLeftLM 8 uVec
      (dolbeaultToAlt Λ₃ (0 + 8)
        (torusTotalOneWedge Λ₃
          (coordPairToInvOneFormsEquiv B₃ (embedBaseCotangent p)) x₃))).compContinuousLinearMap
        inrR =
      dolbeaultToAlt Λ₂ 0 (torusTotalOneWedge Λ₂ (coordPairToInvOneFormsEquiv B₂ p) x₂)
    rw [hlhs, dolbeaultToAlt_oneWedge_zero]
    ext w
    rw [ContinuousAlternatingMap.compContinuousLinearMap_apply,
      iterCurryLeftLM_apply, leftWedge_apply]
    change ∑ k : Fin 8, _ = (0 : ℂ)
    refine Finset.sum_eq_zero fun k _ => ?_
    have hk : k.val < 8 := k.isLt
    rw [dite_eq_left hk, hl_vanish ⟨k.val, hk⟩, zero_mul, smul_zero]
  | succ r =>
    have hr8 : (r + 1) + 8 = (r + 8) + 1 := Nat.add_right_comm r 1 8
    change (iterCurryLeftLM (r := r + 1) 8 uVec
      (dolbeaultToAlt Λ₃ ((r + 1) + 8)
        (torusTotalOneWedge Λ₃
          (coordPairToInvOneFormsEquiv B₃ (embedBaseCotangent p)) x₃))).compContinuousLinearMap
        inrR =
      dolbeaultToAlt Λ₂ (r + 1) (torusTotalOneWedge Λ₂ (coordPairToInvOneFormsEquiv B₂ p) x₂)
    have hlhs : (iterCurryLeftLM (r := r + 1) 8 uVec
        (dolbeaultToAlt Λ₃ ((r + 1) + 8)
          (torusTotalOneWedge Λ₃
            (coordPairToInvOneFormsEquiv B₃ (embedBaseCotangent p)) x₃))).compContinuousLinearMap
        inrR =
      (iterCurryLeftLM (r := r + 1) 8 uVec
        (leftWedge l₃ (dolbeaultToAlt Λ₃ (r + 8) x₃))).compContinuousLinearMap inrR := by
      ext v
      rw [ContinuousAlternatingMap.compContinuousLinearMap_apply,
        ContinuousAlternatingMap.compContinuousLinearMap_apply,
        iterCurryLeftLM_apply, iterCurryLeftLM_apply]
      have hw : dolbeaultToAlt Λ₃ ((r + 8) + 1)
          (torusTotalOneWedge Λ₃
            (coordPairToInvOneFormsEquiv B₃ (embedBaseCotangent p)) x₃) =
          leftWedge l₃ (dolbeaultToAlt Λ₃ (r + 8) x₃) :=
        dolbeaultToAlt_oneWedge_succ Λ₃
          (coordPairToInvOneFormsEquiv B₃ (embedBaseCotangent p)) (r + 8) x₃
      have hpt : ∀ (k₁ k₂ : ℕ) (hk : k₁ = k₂) (z : TorusTotalDolbeault Λ₃)
          (vec : Fin k₁ → V × (V × V)),
          dolbeaultToAlt Λ₃ k₁ z vec =
            dolbeaultToAlt Λ₃ k₂ z (fun j => vec (Fin.cast hk.symm j)) := by
        intro k₁ k₂ hk z vec; subst hk; rfl
      rw [hpt ((r + 1) + 8) ((r + 8) + 1) hr8, hw]
      rfl
    have hrhs : dolbeaultToAlt Λ₂ (r + 1)
        (torusTotalOneWedge Λ₂ (coordPairToInvOneFormsEquiv B₂ p) x₂) =
        leftWedge l₂ (dolbeaultToAlt Λ₂ r x₂) :=
      dolbeaultToAlt_oneWedge_succ Λ₂ (coordPairToInvOneFormsEquiv B₂ p) r x₂
    rw [hlhs, leftWedge_iterCurryLeftLM_eight_of_vanish l₃ uVec hl_vanish,
      leftWedge_compContinuousLinearMap, hl_inr, ih r, hrhs]

theorem fiberIntegrateFourTorus_embedBase_mul_embedFiber {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V]
    [IsScalarTower ℝ ℂ V] [FiniteDimensional ℝ V]
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L]
    {R : RiemannForm L} (M : PrincipalMarking R (Fin 4))
    (B : Module.Basis (Fin 4) ℂ V)
    (hB : ∀ i j : Fin 4, R.toSesq (B i) (B j) = if i = j then 1 else 0)
    (b : DolbeaultCohomology ℂ 8) (f : DolbeaultCohomology ℂ 4) :
    fiberIntegrateFourTorus L M
        (coordDolbeaultEquiv (prodLattice L (prodLattice L L)) (tripleTwelveBasis B)
          (embedBase b * embedFiber f)) =
      ((dolbeaultToAlt L 8 (coordDolbeaultEquiv L B f))
        (TorusLefschetzFrame.realFrame B)) •
        coordDolbeaultEquiv (prodLattice L L) (prodEightBasis B) b := by
  let Λ₃ := prodLattice L (prodLattice L L)
  let Λ₂ := prodLattice L L
  let B₂ := prodEightBasis B
  let B₃ := tripleTwelveBasis B
  let inlR : V →L[ℝ] V × (V × V) := ContinuousLinearMap.inl ℝ V (V × V)
  let inrR : (V × V) →L[ℝ] V × (V × V) := ContinuousLinearMap.inr ℝ V (V × V)
  let uVec : Fin 8 → V × (V × V) := fun i => inlR (TorusLefschetzFrame.realFrame B i)
  let cInt : ℂ := (dolbeaultToAlt L 8 (coordDolbeaultEquiv L B f))
    (TorusLefschetzFrame.realFrame B)
  rw [torusTotalDolbeault_ext_alt]
  intro r
  rw [dolbeaultToAlt_fiberIntegrateFourTorus L M B hB r]
  induction b using CliffordAlgebra.left_induction generalizing r with
  | algebraMap s =>
    have hs1 : algebraMap ℂ (DolbeaultCohomology ℂ 8) s =
        s • (1 : DolbeaultCohomology ℂ 8) := Algebra.algebraMap_eq_smul_one s
    rw [hs1, AlgHom.map_smul_of_tower, map_one, smul_mul_assoc, one_mul,
      LinearEquiv.map_smul, LinearMap.map_smul, LinearMap.map_smul,
      LinearEquiv.map_smul, coordDolbeaultEquiv_one, smul_comm cInt s,
      LinearMap.map_smul, LinearMap.map_smul]
    ext w
    simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply,
      ContinuousAlternatingMap.smul_apply, smul_eq_mul]
    congr 1
    let pY : V × (V × V) →L[ℂ] V := ContinuousLinearMap.fst ℂ V (V × V)
    have hpull_eq : embedFiber f = coordPullback B₃ B pY f := by
      unfold embedFiber coordPullback
      have hlin : embedFiberCotangent = coordCotangentPullback B₃ B pY := by
        apply LinearMap.ext
        intro p
        have hendo : ∀ (j : Fin 4) (k : Fin 12),
            endoMatrix B₃ B pY j k =
              if h : k.val < 4 then (if j = ⟨k.val, h⟩ then 1 else 0) else 0 := by
          intro j k
          unfold endoMatrix
          by_cases hk : k.val < 4
          · rw [dite_eq_left hk]
            let j0 : Fin 4 := ⟨k.val, hk⟩
            have hkeq : k = Fin.castAdd 8 j0 := by ext; rfl
            have hkB : B₃ k = (B j0, (0, 0)) := by
              rw [hkeq]; exact tripleTwelveBasis_y B j0
            change B.repr (pY (B₃ k)) j = if j = j0 then 1 else 0
            rw [hkB]
            change B.repr (B j0) j = _
            rw [B.repr_self, Finsupp.single_apply]
            by_cases hjj : j0 = j
            · subst hjj; simp
            · have hjj' : j ≠ j0 := Ne.symm hjj
              simp [hjj, hjj']
          · rw [dite_eq_right hk]
            have hpz : pY (B₃ k) = 0 := by
              by_cases hk8 : k.val < 8
              · let j0 : Fin 4 := ⟨k.val - 4, by omega⟩
                have hkeq : k = Fin.natAdd 4 (Fin.castAdd 4 j0) := by
                  ext; simp only [Fin.val_natAdd, Fin.val_castAdd]; dsimp [j0]; omega
                have hkB : B₃ k = (0, (B j0, 0)) := by
                  rw [hkeq]; exact tripleTwelveBasis_x B j0
                rw [hkB]; rfl
              · let j0 : Fin 4 := ⟨k.val - 8, by omega⟩
                have hkeq : k = Fin.natAdd 4 (Fin.natAdd 4 j0) := by
                  ext; simp only [Fin.val_natAdd]; dsimp [j0]; omega
                have hkB : B₃ k = (0, (0, B j0)) := by
                  rw [hkeq]; exact tripleTwelveBasis_z B j0
                rw [hkB]; rfl
            rw [hpz, map_zero, Finsupp.zero_apply]
        ext k <;> dsimp [embedFiberCotangent, coordCotangentPullback] <;> simp_rw [hendo]
        · by_cases hk : k.val < 4 <;> simp [hk]
        · by_cases hk : k.val < 4
          · simp only [hk, ↓reduceDIte]
            rw [Finset.sum_eq_single ⟨k.val, hk⟩]
            · simp
            · intro j _ hjk; simp [hjk]
            · intro h; exact absurd (Finset.mem_univ _) h
          · simp [hk]
      rw [hlin]
    rw [hpull_eq, ← torusTotalDolbeaultPullback_coord Λ₃ L B₃ B (by decide) pY f,
      dolbeaultToAlt_pullback Λ₃ L B₃ (by decide) pY (r + 8)]
    cases r with
    | zero =>
      rw [dolbeaultToAlt_unit_zero, iterCurryLeftLM_apply]
      have hunit1 : (torusPureUnitCovector (E := V × V)).val w = 1 := rfl
      rw [hunit1, mul_one]
      change (dolbeaultToAlt L 8 (coordDolbeaultEquiv L B f)) _ = cInt
      dsimp only [cInt]
      congr 1
      funext k
      have hk : k.val < 8 := k.isLt
      simp [hk, pY]
    | succ r =>
      have hdimL : Module.finrank ℝ V < (r + 1) + 8 := by
        have hfr := finrank_real_eq_two_mul_of_basis B
        omega
      rw [alt_eq_zero_of_finrank_lt hdimL (dolbeaultToAlt L ((r + 1) + 8) _),
        dolbeaultToAlt_unit_of_ne Λ₂ (Nat.succ_ne_zero r), iterCurryLeftLM_apply]
      change (0 : ℂ) = cInt * 0
      ring
  | add b₁ b₂ hb₁ hb₂ =>
    rw [map_add, add_mul, map_add, map_add, map_add]
    have hcomp_add :
        ((iterCurryLeftLM 8 uVec
          (dolbeaultToAlt Λ₃ (r + 8) (coordDolbeaultEquiv Λ₃ B₃ (embedBase b₁ * embedFiber f))) +
        iterCurryLeftLM 8 uVec
          (dolbeaultToAlt Λ₃ (r + 8)
            (coordDolbeaultEquiv Λ₃ B₃ (embedBase b₂ * embedFiber f)))).compContinuousLinearMap
          inrR) =
        ((iterCurryLeftLM 8 uVec
          (dolbeaultToAlt Λ₃ (r + 8)
            (coordDolbeaultEquiv Λ₃ B₃ (embedBase b₁ * embedFiber f)))).compContinuousLinearMap
          inrR) +
        ((iterCurryLeftLM 8 uVec
          (dolbeaultToAlt Λ₃ (r + 8)
            (coordDolbeaultEquiv Λ₃ B₃ (embedBase b₂ * embedFiber f)))).compContinuousLinearMap
          inrR) := by
      ext v; rfl
    rw [hcomp_add, hb₁ r, hb₂ r, ← LinearMap.map_add]
    congr 1
    let b₁E : DolbeaultCohomology ℂ 8 := b₁
    let b₂E : DolbeaultCohomology ℂ 8 := b₂
    change cInt • coordDolbeaultEquiv Λ₂ B₂ b₁E + cInt • coordDolbeaultEquiv Λ₂ B₂ b₂E =
      cInt • coordDolbeaultEquiv Λ₂ B₂ (b₁E + b₂E)
    rw [LinearEquiv.map_add]
    exact (smul_add cInt
      (coordDolbeaultEquiv Λ₂ B₂ b₁E) (coordDolbeaultEquiv Λ₂ B₂ b₂E)).symm
  | ι_mul b₀ p ih =>
    let bE : DolbeaultCohomology ℂ 8 := b₀
    have ihE : ∀ m : ℕ,
        (iterCurryLeftLM 8 uVec
          (dolbeaultToAlt Λ₃ (m + 8)
            (coordDolbeaultEquiv Λ₃ B₃ (embedBase bE * embedFiber f)))).compContinuousLinearMap
          inrR =
        dolbeaultToAlt Λ₂ m (cInt • coordDolbeaultEquiv Λ₂ B₂ bE) := ih
    change (iterCurryLeftLM 8 uVec
        (dolbeaultToAlt Λ₃ (r + 8)
          (coordDolbeaultEquiv Λ₃ B₃
            (embedBase (ExteriorAlgebra.ι ℂ p * bE) * embedFiber f)))).compContinuousLinearMap
          inrR =
      dolbeaultToAlt Λ₂ r (cInt • coordDolbeaultEquiv Λ₂ B₂ (ExteriorAlgebra.ι ℂ p * bE))
    have hmul : embedBase (ExteriorAlgebra.ι ℂ p * bE) * embedFiber f =
        ExteriorAlgebra.ι ℂ (embedBaseCotangent p) * (embedBase bE * embedFiber f) := by
      rw [map_mul, embedBase_ι, mul_assoc]
    rw [hmul, coordDolbeaultEquiv_ι_mul, coordDolbeaultEquiv_ι_mul]
    have hsmul_wedge :
        cInt • torusTotalOneWedge Λ₂ (coordPairToInvOneFormsEquiv B₂ p)
          (coordDolbeaultEquiv Λ₂ B₂ bE) =
        torusTotalOneWedge Λ₂ (coordPairToInvOneFormsEquiv B₂ p)
          (cInt • coordDolbeaultEquiv Λ₂ B₂ bE) :=
      ((torusTotalOneWedge Λ₂ (coordPairToInvOneFormsEquiv B₂ p)).map_smul cInt _).symm
    rw [hsmul_wedge]
    dsimp only [Λ₃, B₃, Λ₂, B₂, uVec, inlR, inrR] at ihE ⊢
    exact oneWedge_fiberIntegrate_alt_step L B p
      (coordDolbeaultEquiv (prodLattice L (prodLattice L L)) (tripleTwelveBasis B)
        (embedBase bE * embedFiber f))
      (cInt • coordDolbeaultEquiv (prodLattice L L) (prodEightBasis B) bE) ihE r

/-- Fiber subspaces `fiberDegBound m` of `DolbeaultCohomology ℂ 4` spanned by products of at most
`m` coordinate `1`-forms (`dolbeaultToAlt L k = 0` for all `k > m`). -/
def fiberDegBound : ℕ → Submodule ℂ (DolbeaultCohomology ℂ 4)
  | 0 => Submodule.span ℂ {(1 : DolbeaultCohomology ℂ 4)}
  | m + 1 =>
      fiberDegBound m ⊔
        Submodule.span ℂ {z | ∃ (p : CotangentSpace ℂ 4) (y : DolbeaultCohomology ℂ 4),
          y ∈ fiberDegBound m ∧ z = ExteriorAlgebra.ι ℂ p * y}

lemma one_mem_fiberDegBound : ∀ m : ℕ, (1 : DolbeaultCohomology ℂ 4) ∈ fiberDegBound m
  | 0 => Submodule.subset_span rfl
  | m + 1 => Submodule.mem_sup_left (one_mem_fiberDegBound m)

lemma fiberDegBound_mono {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) :
    fiberDegBound m₁ ≤ fiberDegBound m₂ := by
  induction h with
  | refl => exact le_refl _
  | step _ ih => exact le_trans ih le_sup_left

lemma ι_mem_fiberDegBound_one (p : CotangentSpace ℂ 4) :
    ExteriorAlgebra.ι ℂ p ∈ fiberDegBound 1 := by
  apply Submodule.mem_sup_right
  refine Submodule.subset_span ⟨p, 1, one_mem_fiberDegBound 0, ?_⟩
  rw [mul_one]

lemma normHolo_mem_fiberDegBound_one (j : Fin 4) :
    normHolo 4 j ∈ fiberDegBound 1 :=
  (fiberDegBound 1).smul_mem _ (ι_mem_fiberDegBound_one _)

lemma normAnti_mem_fiberDegBound_one (j : Fin 4) :
    normAnti 4 j ∈ fiberDegBound 1 :=
  ι_mem_fiberDegBound_one _

lemma mul_mem_fiberDegBound :
    ∀ {m₁ m₂ : ℕ} {x y : DolbeaultCohomology ℂ 4},
      x ∈ fiberDegBound m₁ → y ∈ fiberDegBound m₂ → x * y ∈ fiberDegBound (m₁ + m₂)
  | 0, m₂, x, y, hx, hy => by
      refine Submodule.span_induction (p := fun u _ => u * y ∈ fiberDegBound (0 + m₂))
        ?_ ?_ ?_ ?_ hx
      · rintro _ rfl; simpa using hy
      · simp
      · intro u₁ u₂ _ _ h₁ h₂; rw [add_mul]; exact (fiberDegBound _).add_mem h₁ h₂
      · intro c u _ hu; rw [smul_mul_assoc]; exact (fiberDegBound _).smul_mem c hu
  | m₁ + 1, m₂, x, y, hx, hy => by
      rcases Submodule.mem_sup.mp hx with ⟨x₁, hx₁, x₂, hx₂, rfl⟩
      rw [add_mul]
      refine (fiberDegBound (m₁ + 1 + m₂)).add_mem ?_ ?_
      · exact fiberDegBound_mono (by omega) (mul_mem_fiberDegBound hx₁ hy)
      · refine Submodule.span_induction
          (p := fun u _ => u * y ∈ fiberDegBound (m₁ + 1 + m₂)) ?_ ?_ ?_ ?_ hx₂
        · rintro _ ⟨p, u₀, hu₀, rfl⟩
          rw [mul_assoc]
          have hsub : u₀ * y ∈ fiberDegBound (m₁ + m₂) := mul_mem_fiberDegBound hu₀ hy
          have hmem : ExteriorAlgebra.ι ℂ p * (u₀ * y) ∈ fiberDegBound ((m₁ + m₂) + 1) :=
            Submodule.mem_sup_right (Submodule.subset_span ⟨p, u₀ * y, hsub, rfl⟩)
          simpa [Nat.add_right_comm m₁ 1 m₂] using hmem
        · simp
        · intro u₁ u₂ _ _ h₁ h₂; rw [add_mul]; exact (fiberDegBound _).add_mem h₁ h₂
        · intro c u _ hu; rw [smul_mul_assoc]; exact (fiberDegBound _).smul_mem c hu

lemma normOmega_mem_fiberDegBound_two (j : Fin 4) :
    normOmega 4 j ∈ fiberDegBound 2 :=
  mul_mem_fiberDegBound (normHolo_mem_fiberDegBound_one j) (normAnti_mem_fiberDegBound_one j)

lemma dolbeaultToAlt_eq_zero_of_fiberDegBound {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V]
    [IsScalarTower ℝ ℂ V] [FiniteDimensional ℝ V]
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L]
    (B : Module.Basis (Fin 4) ℂ V) :
    ∀ (m k : ℕ), m < k → ∀ f ∈ fiberDegBound m,
      dolbeaultToAlt L k (coordDolbeaultEquiv L B f) = 0
  | 0, k, hmk, f, hf => by
      refine Submodule.span_induction
        (p := fun u _ => dolbeaultToAlt L k (coordDolbeaultEquiv L B u) = 0) ?_ ?_ ?_ ?_ hf
      · rintro _ rfl
        rw [coordDolbeaultEquiv_one, dolbeaultToAlt_unit_of_ne L (by omega)]
      · simp
      · intro u₁ u₂ _ _ h₁ h₂; rw [map_add, map_add, h₁, h₂, add_zero]
      · intro c u _ hu; rw [LinearEquiv.map_smul, LinearMap.map_smul, hu, smul_zero]
  | m + 1, k, hmk, f, hf => by
      rcases Submodule.mem_sup.mp hf with ⟨f₁, hf₁, f₂, hf₂, rfl⟩
      rw [map_add, map_add,
        dolbeaultToAlt_eq_zero_of_fiberDegBound L B m k (by omega) f₁ hf₁, zero_add]
      refine Submodule.span_induction
        (p := fun u _ => dolbeaultToAlt L k (coordDolbeaultEquiv L B u) = 0) ?_ ?_ ?_ ?_ hf₂
      · rintro _ ⟨p, y, hy, rfl⟩
        cases k with
        | zero => omega
        | succ k' =>
          rw [coordDolbeaultEquiv_ι_mul, dolbeaultToAlt_oneWedge_succ,
            dolbeaultToAlt_eq_zero_of_fiberDegBound L B m k' (by omega) y hy]
          ext v; simp [leftWedge_apply]
      · simp
      · intro u₁ u₂ _ _ h₁ h₂; rw [map_add, map_add, h₁, h₂, add_zero]
      · intro c u _ hu; rw [LinearEquiv.map_smul, LinearMap.map_smul, hu, smul_zero]

lemma leftWedge_normOmega_eq_realPair {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V]
    [IsScalarTower ℝ ℂ V] [FiniteDimensional ℝ V]
    (B : Module.Basis (Fin 4) ℂ V) (j : Fin 4) {k : ℕ} (a : Alt k V) :
    (Complex.I / 2) •
      leftWedge (TorusLefschetz.holomorphicCoordinate B j)
        (leftWedge (TorusLefschetz.conjugateCoordinate B j) a) =
    leftWedge (TorusLefschetz.leftCoordinate B j)
      (leftWedge (TorusLefschetz.rightCoordinate B j) a) := by
  let lx := TorusLefschetz.leftCoordinate B j
  let ly := TorusLefschetz.rightCoordinate B j
  have hholo : TorusLefschetz.holomorphicCoordinate B j = lx + Complex.I • ly := by
    apply ContinuousLinearMap.ext; intro v
    simp only [TorusLefschetz.holomorphicCoordinate, add_apply,
      smul_apply, smul_eq_mul, LinearMap.coe_toContinuousLinearMap',
      LinearMap.coe_restrictScalars, Module.Basis.coord_apply, lx, ly,
      TorusLefschetz.leftCoordinate_apply, TorusLefschetz.rightCoordinate_apply]
    rw [mul_comm Complex.I]
    exact (Complex.re_add_im (B.repr v j)).symm
  have hconj : TorusLefschetz.conjugateCoordinate B j = lx - Complex.I • ly := by
    apply ContinuousLinearMap.ext; intro v
    simp only [sub_apply, smul_apply, smul_eq_mul, lx, ly,
      TorusLefschetz.conjugateCoordinate_apply,
      TorusLefschetz.leftCoordinate_apply, TorusLefschetz.rightCoordinate_apply]
    apply Complex.ext <;> simp
  have hadd_l : ∀ {m : ℕ} (ξ₁ ξ₂ : V →L[ℝ] ℂ) (η : Alt m V),
      leftWedge (ξ₁ + ξ₂) η = leftWedge ξ₁ η + leftWedge ξ₂ η := by
    intro m ξ₁ ξ₂ η; ext v
    simp only [ContinuousAlternatingMap.add_apply, leftWedge_apply, add_apply,
      add_mul, zsmul_add, Finset.sum_add_distrib]
  have hsub_l : ∀ {m : ℕ} (ξ₁ ξ₂ : V →L[ℝ] ℂ) (η : Alt m V),
      leftWedge (ξ₁ - ξ₂) η = leftWedge ξ₁ η - leftWedge ξ₂ η := by
    intro m ξ₁ ξ₂ η; ext v
    simp only [ContinuousAlternatingMap.sub_apply, leftWedge_apply, sub_apply,
      sub_mul, zsmul_sub, Finset.sum_sub_distrib]
  have hsmul_l : ∀ {m : ℕ} (c : ℂ) (ξ : V →L[ℝ] ℂ) (η : Alt m V),
      leftWedge (c • ξ) η = c • leftWedge ξ η := by
    intro m c ξ η; ext v
    simp only [ContinuousAlternatingMap.smul_apply, leftWedge_apply,
      smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [zsmul_eq_mul, zsmul_eq_mul]; ring
  have hsub_r : ∀ {m : ℕ} (ξ : V →L[ℝ] ℂ) (η₁ η₂ : Alt m V),
      leftWedge ξ (η₁ - η₂) = leftWedge ξ η₁ - leftWedge ξ η₂ := by
    intro m ξ η₁ η₂; ext v
    simp only [ContinuousAlternatingMap.sub_apply, leftWedge_apply,
      mul_sub, zsmul_sub, Finset.sum_sub_distrib]
  have hsmul_r : ∀ {m : ℕ} (ξ : V →L[ℝ] ℂ) (c : ℂ) (η : Alt m V),
      leftWedge ξ (c • η) = c • leftWedge ξ η := by
    intro m ξ c η; ext v
    simp only [ContinuousAlternatingMap.smul_apply, leftWedge_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [zsmul_eq_mul, zsmul_eq_mul]; ring
  have hskew : leftWedge ly (leftWedge lx a) = -leftWedge lx (leftWedge ly a) :=
    neg_eq_iff_eq_neg.mp (TorusLefschetzWedge.leftWedge_flip lx ly a).symm
  rw [hholo, hconj, hadd_l, hsmul_l, hsub_l, hsmul_l,
    hsub_r lx, hsub_r ly, hsmul_r lx, hsmul_r ly,
    TorusLefschetzWedge.leftWedge_self lx, TorusLefschetzWedge.leftWedge_self ly, hskew]
  have hz0 : (Complex.I : ℂ) • (0 : Alt (k + 1 + 1) V) = 0 := by ext v; simp
  rw [hz0, zero_sub, sub_zero, smul_add, smul_neg, smul_neg, smul_neg, smul_smul]
  ext v
  simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.neg_apply,
    ContinuousAlternatingMap.smul_apply, smul_eq_mul]
  dsimp only [lx, ly]
  linear_combination (-Complex.I_sq) *
    (leftWedge (TorusLefschetz.leftCoordinate B j)
      (leftWedge (TorusLefschetz.rightCoordinate B j) a) v)

lemma dolbeaultToAlt_normOmega_mul {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V]
    [IsScalarTower ℝ ℂ V] [FiniteDimensional ℝ V]
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L]
    (B : Module.Basis (Fin 4) ℂ V) (j : Fin 4) (k : ℕ) (y : DolbeaultCohomology ℂ 4) :
    dolbeaultToAlt L (k + 2) (coordDolbeaultEquiv L B (normOmega 4 j * y)) =
      leftWedge (TorusLefschetz.leftCoordinate B j)
        (leftWedge (TorusLefschetz.rightCoordinate B j)
          (dolbeaultToAlt L k (coordDolbeaultEquiv L B y))) := by
  let pH : CotangentSpace ℂ 4 := (Pi.single j (1 : ℂ), (0 : Fin 4 → ℂ))
  let pA : CotangentSpace ℂ 4 := ((0 : Fin 4 → ℂ), Pi.single j (1 : ℂ))
  have hmul : normOmega 4 j * y =
      (Complex.I / 2) • (ExteriorAlgebra.ι ℂ pH * (ExteriorAlgebra.ι ℂ pA * y)) := by
    unfold normOmega normHolo normAnti
    rw [smul_mul_assoc, smul_mul_assoc, mul_assoc]
  have hlH : oneCovectorToCLM (coordPairToInvOneFormsEquiv B pH).1.val +
      oneCovectorToCLM (coordPairToInvOneFormsEquiv B pH).2.val =
      TorusLefschetz.holomorphicCoordinate B j := by
    rw [oneCovectorToCLM_coordPair]; ext w
    simp only [pH, _root_.add_apply, _root_.sum_apply, _root_.smul_apply,
      Pi.zero_apply, zero_smul, Finset.sum_const_zero, add_zero]
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij; rw [Pi.single_eq_of_ne hij, zero_smul]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hlA : oneCovectorToCLM (coordPairToInvOneFormsEquiv B pA).1.val +
      oneCovectorToCLM (coordPairToInvOneFormsEquiv B pA).2.val =
      TorusLefschetz.conjugateCoordinate B j := by
    rw [oneCovectorToCLM_coordPair]; ext w
    simp only [pA, _root_.add_apply, _root_.sum_apply, _root_.smul_apply,
      Pi.zero_apply, zero_smul, Finset.sum_const_zero, zero_add]
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij; rw [Pi.single_eq_of_ne hij, zero_smul]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hmul, LinearEquiv.map_smul, LinearMap.map_smul,
    coordDolbeaultEquiv_ι_mul, coordDolbeaultEquiv_ι_mul,
    dolbeaultToAlt_oneWedge_succ, dolbeaultToAlt_oneWedge_succ,
    hlH, hlA, leftWedge_normOmega_eq_realPair]

private lemma eval_pair_0 {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (bR : Module.Basis (Fin 8) ℝ V) (a : Alt 6 V) :
    leftWedge (TorusLefschetzWedge.coordinate bR 0)
      (leftWedge (TorusLefschetzWedge.coordinate bR 1) a) bR =
      a (bR ∘ fun k : Fin 6 => ⟨k.val + 2, by omega⟩) := by
  let f0 : Fin 8 → Fin 8 := fun k => k
  let f1 : Fin 6 → Fin 8 := fun k => ⟨k.val + 2, by omega⟩
  have hb : (⇑bR : Fin 8 → V) = bR ∘ f0 := rfl
  have hinj0 : Function.Injective f0 := fun _ _ h => h
  have hrem0 : TorusLefschetzPairSign.removeAdjacent f0 (0 : Fin 7) = f1 := by
    funext k; ext; dsimp [TorusLefschetzPairSign.removeAdjacent, Fin.removeNth, f0, f1]
  conv_lhs => rw [hb]
  rw [TorusLefschetzPairSign.leftWedge_pair_adjacent bR 0 1 a f0 hinj0 (0 : Fin 7) rfl rfl,
    hrem0]

private lemma eval_pair_1 {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (bR : Module.Basis (Fin 8) ℝ V) (a : Alt 4 V) :
    leftWedge (TorusLefschetzWedge.coordinate bR 2)
      (leftWedge (TorusLefschetzWedge.coordinate bR 3) a)
      (bR ∘ fun k : Fin 6 => ⟨k.val + 2, by omega⟩) =
      a (bR ∘ fun k : Fin 4 => ⟨k.val + 4, by omega⟩) := by
  let f1 : Fin 6 → Fin 8 := fun k => ⟨k.val + 2, by omega⟩
  let f2 : Fin 4 → Fin 8 := fun k => ⟨k.val + 4, by omega⟩
  have hinj1 : Function.Injective f1 := fun x y h => by
    ext; have := congrArg Fin.val h; dsimp [f1] at this; omega
  have hrem1 : TorusLefschetzPairSign.removeAdjacent f1 (0 : Fin 5) = f2 := by
    funext k; ext; dsimp [TorusLefschetzPairSign.removeAdjacent, Fin.removeNth, f1, f2]
  rw [TorusLefschetzPairSign.leftWedge_pair_adjacent bR 2 3 a f1 hinj1 (0 : Fin 5) rfl rfl,
    hrem1]

private lemma eval_pair_2 {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (bR : Module.Basis (Fin 8) ℝ V) (a : Alt 2 V) :
    leftWedge (TorusLefschetzWedge.coordinate bR 4)
      (leftWedge (TorusLefschetzWedge.coordinate bR 5) a)
      (bR ∘ fun k : Fin 4 => ⟨k.val + 4, by omega⟩) =
      a (bR ∘ fun k : Fin 2 => ⟨k.val + 6, by omega⟩) := by
  let f2 : Fin 4 → Fin 8 := fun k => ⟨k.val + 4, by omega⟩
  let f3 : Fin 2 → Fin 8 := fun k => ⟨k.val + 6, by omega⟩
  have hinj2 : Function.Injective f2 := fun x y h => by
    ext; have := congrArg Fin.val h; dsimp [f2] at this; omega
  have hrem2 : TorusLefschetzPairSign.removeAdjacent f2 (0 : Fin 3) = f3 := by
    funext k; ext; dsimp [TorusLefschetzPairSign.removeAdjacent, Fin.removeNth, f2, f3]
  rw [TorusLefschetzPairSign.leftWedge_pair_adjacent bR 4 5 a f2 hinj2 (0 : Fin 3) rfl rfl,
    hrem2]

private lemma eval_pair_3 {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (bR : Module.Basis (Fin 8) ℝ V) (a : Alt 0 V) :
    leftWedge (TorusLefschetzWedge.coordinate bR 6)
      (leftWedge (TorusLefschetzWedge.coordinate bR 7) a)
      (bR ∘ fun k : Fin 2 => ⟨k.val + 6, by omega⟩) =
      a (bR ∘ TorusLefschetzPairSign.removeAdjacent
        (fun k : Fin 2 => (⟨k.val + 6, by omega⟩ : Fin 8)) (0 : Fin 1)) := by
  let f3 : Fin 2 → Fin 8 := fun k => ⟨k.val + 6, by omega⟩
  have hinj3 : Function.Injective f3 := fun x y h => by
    ext; have := congrArg Fin.val h; dsimp [f3] at this; omega
  exact TorusLefschetzPairSign.leftWedge_pair_adjacent bR 6 7 a f3 hinj3 (0 : Fin 1) rfl rfl

private lemma realPair_step_0 {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V]
    [IsScalarTower ℝ ℂ V] [FiniteDimensional ℝ V]
    (B : Module.Basis (Fin 4) ℂ V) (a : Alt 6 V) :
    leftWedge (TorusLefschetz.leftCoordinate B 0)
      (leftWedge (TorusLefschetz.rightCoordinate B 0) a)
      (TorusLefschetzFrame.realFrame B) =
      a ((TorusLefschetzFrame.realFrame B) ∘ fun k : Fin 6 => ⟨k.val + 2, by omega⟩) := by
  have hp0 : TorusLefschetzFrame.pairIndex 4 (0, false) = (0 : Fin 8) := by
    ext; simpa using TorusLefschetzFrame.pairIndex_val (0 : Fin 4) false
  have hp1 : TorusLefschetzFrame.pairIndex 4 (0, true) = (1 : Fin 8) := by
    ext; simpa using TorusLefschetzFrame.pairIndex_val (0 : Fin 4) true
  unfold TorusLefschetz.leftCoordinate TorusLefschetz.rightCoordinate
  rw [hp0, hp1]
  exact eval_pair_0 (TorusLefschetzFrame.realFrame B) a

private lemma realPair_step_1 {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V]
    [IsScalarTower ℝ ℂ V] [FiniteDimensional ℝ V]
    (B : Module.Basis (Fin 4) ℂ V) (a : Alt 4 V) :
    leftWedge (TorusLefschetz.leftCoordinate B 1)
      (leftWedge (TorusLefschetz.rightCoordinate B 1) a)
      ((TorusLefschetzFrame.realFrame B) ∘ fun k : Fin 6 => ⟨k.val + 2, by omega⟩) =
      a ((TorusLefschetzFrame.realFrame B) ∘ fun k : Fin 4 => ⟨k.val + 4, by omega⟩) := by
  have hp2 : TorusLefschetzFrame.pairIndex 4 (1, false) = (2 : Fin 8) := by
    ext; simpa using TorusLefschetzFrame.pairIndex_val (1 : Fin 4) false
  have hp3 : TorusLefschetzFrame.pairIndex 4 (1, true) = (3 : Fin 8) := by
    ext; simpa using TorusLefschetzFrame.pairIndex_val (1 : Fin 4) true
  unfold TorusLefschetz.leftCoordinate TorusLefschetz.rightCoordinate
  rw [hp2, hp3]
  exact eval_pair_1 (TorusLefschetzFrame.realFrame B) a

private lemma realPair_step_2 {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V]
    [IsScalarTower ℝ ℂ V] [FiniteDimensional ℝ V]
    (B : Module.Basis (Fin 4) ℂ V) (a : Alt 2 V) :
    leftWedge (TorusLefschetz.leftCoordinate B 2)
      (leftWedge (TorusLefschetz.rightCoordinate B 2) a)
      ((TorusLefschetzFrame.realFrame B) ∘ fun k : Fin 4 => ⟨k.val + 4, by omega⟩) =
      a ((TorusLefschetzFrame.realFrame B) ∘ fun k : Fin 2 => ⟨k.val + 6, by omega⟩) := by
  have hp4 : TorusLefschetzFrame.pairIndex 4 (2, false) = (4 : Fin 8) := by
    ext; simpa using TorusLefschetzFrame.pairIndex_val (2 : Fin 4) false
  have hp5 : TorusLefschetzFrame.pairIndex 4 (2, true) = (5 : Fin 8) := by
    ext; simpa using TorusLefschetzFrame.pairIndex_val (2 : Fin 4) true
  unfold TorusLefschetz.leftCoordinate TorusLefschetz.rightCoordinate
  rw [hp4, hp5]
  exact eval_pair_2 (TorusLefschetzFrame.realFrame B) a

private lemma realPair_step_3 {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V]
    [IsScalarTower ℝ ℂ V] [FiniteDimensional ℝ V]
    (B : Module.Basis (Fin 4) ℂ V) (a : Alt 0 V) :
    leftWedge (TorusLefschetz.leftCoordinate B 3)
      (leftWedge (TorusLefschetz.rightCoordinate B 3) a)
      ((TorusLefschetzFrame.realFrame B) ∘ fun k : Fin 2 => ⟨k.val + 6, by omega⟩) =
      a ((TorusLefschetzFrame.realFrame B) ∘ TorusLefschetzPairSign.removeAdjacent
        (fun k : Fin 2 => (⟨k.val + 6, by omega⟩ : Fin 8)) (0 : Fin 1)) := by
  have hp6 : TorusLefschetzFrame.pairIndex 4 (3, false) = (6 : Fin 8) := by
    ext; simpa using TorusLefschetzFrame.pairIndex_val (3 : Fin 4) false
  have hp7 : TorusLefschetzFrame.pairIndex 4 (3, true) = (7 : Fin 8) := by
    ext; simpa using TorusLefschetzFrame.pairIndex_val (3 : Fin 4) true
  unfold TorusLefschetz.leftCoordinate TorusLefschetz.rightCoordinate
  rw [hp6, hp7]
  exact eval_pair_3 (TorusLefschetzFrame.realFrame B) a

theorem topFiberEval_prod_normOmega {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V]
    [IsScalarTower ℝ ℂ V] [FiniteDimensional ℝ V]
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L]
    (B : Module.Basis (Fin 4) ℂ V) :
    (dolbeaultToAlt L 8
      (coordDolbeaultEquiv L B
        (normOmega 4 0 * normOmega 4 1 * normOmega 4 2 * normOmega 4 3)))
      (TorusLefschetzFrame.realFrame B) = 1 := by
  have h0 : (dolbeaultToAlt L (6 + 2)
      (coordDolbeaultEquiv L B
        (normOmega 4 0 * (normOmega 4 1 * (normOmega 4 2 * (normOmega 4 3 * 1))))))
      (TorusLefschetzFrame.realFrame B) =
    (dolbeaultToAlt L 6
      (coordDolbeaultEquiv L B
        (normOmega 4 1 * (normOmega 4 2 * (normOmega 4 3 * 1)))))
      ((TorusLefschetzFrame.realFrame B) ∘ fun k : Fin 6 => ⟨k.val + 2, by omega⟩) := by
    rw [dolbeaultToAlt_normOmega_mul L B 0 6]
    exact realPair_step_0 B _
  have h1 : (dolbeaultToAlt L (4 + 2)
      (coordDolbeaultEquiv L B
        (normOmega 4 1 * (normOmega 4 2 * (normOmega 4 3 * 1)))))
      ((TorusLefschetzFrame.realFrame B) ∘ fun k : Fin 6 => ⟨k.val + 2, by omega⟩) =
    (dolbeaultToAlt L 4
      (coordDolbeaultEquiv L B (normOmega 4 2 * (normOmega 4 3 * 1))))
      ((TorusLefschetzFrame.realFrame B) ∘ fun k : Fin 4 => ⟨k.val + 4, by omega⟩) := by
    rw [dolbeaultToAlt_normOmega_mul L B 1 4]
    exact realPair_step_1 B _
  have h2 : (dolbeaultToAlt L (2 + 2)
      (coordDolbeaultEquiv L B (normOmega 4 2 * (normOmega 4 3 * 1))))
      ((TorusLefschetzFrame.realFrame B) ∘ fun k : Fin 4 => ⟨k.val + 4, by omega⟩) =
    (dolbeaultToAlt L 2 (coordDolbeaultEquiv L B (normOmega 4 3 * 1)))
      ((TorusLefschetzFrame.realFrame B) ∘ fun k : Fin 2 => ⟨k.val + 6, by omega⟩) := by
    rw [dolbeaultToAlt_normOmega_mul L B 2 2]
    exact realPair_step_2 B _
  have h3 : (dolbeaultToAlt L (0 + 2) (coordDolbeaultEquiv L B (normOmega 4 3 * 1)))
      ((TorusLefschetzFrame.realFrame B) ∘ fun k : Fin 2 => ⟨k.val + 6, by omega⟩) = 1 := by
    rw [dolbeaultToAlt_normOmega_mul L B 3 0, realPair_step_3 B _,
      coordDolbeaultEquiv_one, dolbeaultToAlt_unit_zero]
    rfl
  have hassoc : normOmega 4 0 * normOmega 4 1 * normOmega 4 2 * normOmega 4 3 =
      normOmega 4 0 * (normOmega 4 1 * (normOmega 4 2 * (normOmega 4 3 * 1))) := by
    rw [mul_one, mul_assoc, mul_assoc]
  rw [hassoc]
  exact ((h0.trans h1).trans h2).trans h3

end CoordinateFiberIntegration

/-! ### 3. Exact 4-slot and 2-plane paired Orlov transform formula (`markmanCheckPhi_secant_coord`) -/

section OrlovCheckPhiSecantCoord

/-- Off-diagonal Poincaré-type `(1, 1)` pairing `Q_j = u_j v̄_{4+j} + u_{4+j} v̄_j` on
`DolbeaultCohomology ℂ 8` (`j : Fin 4`). -/
def orlovQ (j : Fin 4) : DolbeaultCohomology ℂ 8 :=
  normHolo 8 (Fin.castAdd 4 j) * normAnti 8 (Fin.natAdd 4 j) +
    normHolo 8 (Fin.natAdd 4 j) * normAnti 8 (Fin.castAdd 4 j)

/-- Slot exponential `exp(-Q_j) = 1 - Q_j - ω_{x, j} ω_{z, j}` on `DolbeaultCohomology ℂ 8`. -/
def orlovExpNegQ (j : Fin 4) : DolbeaultCohomology ℂ 8 :=
  1 - orlovQ j - normOmega 8 (Fin.castAdd 4 j) * normOmega 8 (Fin.natAdd 4 j)

/-- 1D slot paired Orlov transform `ˇϕ₁(a, b)` (`a, b ∈ Fin 2`, `0 ↦ 1`, `1 ↦ ω_j`). -/
def slotCheckPhi (j : Fin 4) : Fin 2 → Fin 2 → DolbeaultCohomology ℂ 8
  | 0, 0 => -normOmega 8 (Fin.natAdd 4 j)
  | 0, 1 => -1
  | 1, 0 => orlovExpNegQ j
  | 1, 1 => -normOmega 8 (Fin.castAdd 4 j)

/-- Paired Orlov `2 × 2` matrix `P_s(a, c)` on a `2`-slot eigenplane `(j0, j1)`
(`0 ↦ 1 - q ω_{j0} ω_{j1}`, `1 ↦ ω_{j0} + ω_{j1}`). -/
def orlovPlaneP (q : ℚ) (j0 j1 : Fin 4) : Fin 2 → Fin 2 → DolbeaultCohomology ℂ 8
  | 0, 0 =>
      slotCheckPhi j0 0 0 * slotCheckPhi j1 0 0 -
      (q : ℂ) • (slotCheckPhi j0 0 1 * slotCheckPhi j1 0 1) -
      (q : ℂ) • (slotCheckPhi j0 1 0 * slotCheckPhi j1 1 0) +
      ((q : ℂ) ^ 2) • (slotCheckPhi j0 1 1 * slotCheckPhi j1 1 1)
  | 0, 1 =>
      slotCheckPhi j0 0 1 * slotCheckPhi j1 0 0 +
      slotCheckPhi j0 0 0 * slotCheckPhi j1 0 1 -
      (q : ℂ) • (slotCheckPhi j0 1 1 * slotCheckPhi j1 1 0 +
        slotCheckPhi j0 1 0 * slotCheckPhi j1 1 1)
  | 1, 0 =>
      slotCheckPhi j0 1 0 * slotCheckPhi j1 0 0 +
      slotCheckPhi j0 0 0 * slotCheckPhi j1 1 0 -
      (q : ℂ) • (slotCheckPhi j0 1 1 * slotCheckPhi j1 0 1 +
        slotCheckPhi j0 0 1 * slotCheckPhi j1 1 1)
  | 1, 1 =>
      slotCheckPhi j0 1 1 * slotCheckPhi j1 0 0 +
      slotCheckPhi j0 1 0 * slotCheckPhi j1 0 1 +
      slotCheckPhi j0 0 1 * slotCheckPhi j1 1 0 +
      slotCheckPhi j0 0 0 * slotCheckPhi j1 1 1

/-- Coordinate `2 × 2` secant coefficient matrix `C(v)` indexed by `Fin 2 → Fin 2`. -/
def secCMat (t : ℕ) (q : ℚ) (v : Fin 4 → ℝ) : Fin 2 → Fin 2 → ℂ
  | 0, 0 => secC00 v
  | 0, 1 => secC01 t v
  | 1, 0 => secC10 t v
  | 1, 1 => secC11 q v

/-- Coordinate representation of `markmanCheckPhi L M (markmanSecantClass ... v₁)
(markmanSecantClass ... v₂)` in `DolbeaultCohomology ℂ 8`. -/
def checkPhiSecantCoord (t : ℕ) (q : ℚ) (v₁ v₂ : Fin 4 → ℝ) : DolbeaultCohomology ℂ 8 :=
  ∑ a : Fin 2, ∑ b : Fin 2, ∑ c : Fin 2, ∑ d : Fin 2,
    (secCMat t q v₁ a b * secCMat t q v₂ c d) •
      (orlovPlaneP q 0 1 a c * orlovPlaneP q 2 3 b d)

/-- Even central subalgebra predicate on `DolbeaultCohomology ℂ d`. -/
def IsCentralDolbeault {d : ℕ} (x : DolbeaultCohomology ℂ d) : Prop :=
  ∀ z : DolbeaultCohomology ℂ d, x * z = z * x

lemma isCentralDolbeault_one (d : ℕ) : IsCentralDolbeault (1 : DolbeaultCohomology ℂ d) := by
  intro z; simp

lemma isCentralDolbeault_zero (d : ℕ) : IsCentralDolbeault (0 : DolbeaultCohomology ℂ d) := by
  intro z; simp

lemma isCentralDolbeault_add {d : ℕ} {x y : DolbeaultCohomology ℂ d}
    (hx : IsCentralDolbeault x) (hy : IsCentralDolbeault y) :
    IsCentralDolbeault (x + y) := by
  intro z; rw [add_mul, mul_add, hx z, hy z]

lemma isCentralDolbeault_neg {d : ℕ} {x : DolbeaultCohomology ℂ d}
    (hx : IsCentralDolbeault x) : IsCentralDolbeault (-x) := by
  intro z; rw [neg_mul, mul_neg, hx z]

lemma isCentralDolbeault_sub {d : ℕ} {x y : DolbeaultCohomology ℂ d}
    (hx : IsCentralDolbeault x) (hy : IsCentralDolbeault y) :
    IsCentralDolbeault (x - y) := by
  intro z; rw [sub_mul, mul_sub, hx z, hy z]

lemma isCentralDolbeault_smul {d : ℕ} (c : ℂ) {x : DolbeaultCohomology ℂ d}
    (hx : IsCentralDolbeault x) : IsCentralDolbeault (c • x) := by
  intro z; rw [smul_mul_assoc, mul_smul_comm, hx z]

lemma isCentralDolbeault_mul {d : ℕ} {x y : DolbeaultCohomology ℂ d}
    (hx : IsCentralDolbeault x) (hy : IsCentralDolbeault y) :
    IsCentralDolbeault (x * y) := by
  intro z; rw [mul_assoc, hy z, ← mul_assoc, hx z, mul_assoc]

lemma isCentralDolbeault_normHolo_mul_normAnti {d : ℕ} (a b : Fin d) :
    IsCentralDolbeault (normHolo d a * normAnti d b) := by
  intro z
  unfold normHolo normAnti
  rw [smul_mul_assoc, smul_mul_assoc, exterior_pair_central, mul_smul_comm]

lemma isCentralDolbeault_normOmega {d : ℕ} (a : Fin d) :
    IsCentralDolbeault (normOmega d a) :=
  normOmega_central a

lemma isCentralDolbeault_slotCheckPhi (j : Fin 4) (a b : Fin 2) :
    IsCentralDolbeault (slotCheckPhi j a b) := by
  fin_cases a <;> fin_cases b <;> dsimp [slotCheckPhi, orlovExpNegQ, orlovQ]
  · exact isCentralDolbeault_neg (isCentralDolbeault_normOmega _)
  · exact isCentralDolbeault_neg (isCentralDolbeault_one 8)
  · exact isCentralDolbeault_sub
      (isCentralDolbeault_sub (isCentralDolbeault_one 8)
        (isCentralDolbeault_add
          (isCentralDolbeault_normHolo_mul_normAnti _ _)
          (isCentralDolbeault_normHolo_mul_normAnti _ _)))
      (isCentralDolbeault_mul
        (isCentralDolbeault_normOmega _) (isCentralDolbeault_normOmega _))
  · exact isCentralDolbeault_neg (isCentralDolbeault_normOmega _)

lemma isCentralDolbeault_embedBase_slotCheckPhi (j : Fin 4) (a b : Fin 2) :
    IsCentralDolbeault (embedBase (slotCheckPhi j a b)) := by
  fin_cases a <;> fin_cases b <;>
    dsimp [slotCheckPhi, orlovExpNegQ, orlovQ] <;>
    simp only [map_neg, map_one, map_sub, map_add, map_mul,
      embedBase_normOmega, embedBase_normHolo, embedBase_normAnti]
  · exact isCentralDolbeault_neg (isCentralDolbeault_normOmega _)
  · exact isCentralDolbeault_neg (isCentralDolbeault_one 12)
  · exact isCentralDolbeault_sub
      (isCentralDolbeault_sub (isCentralDolbeault_one 12)
        (isCentralDolbeault_add
          (isCentralDolbeault_normHolo_mul_normAnti _ _)
          (isCentralDolbeault_normHolo_mul_normAnti _ _)))
      (isCentralDolbeault_mul
        (isCentralDolbeault_normOmega _) (isCentralDolbeault_normOmega _))
  · exact isCentralDolbeault_neg (isCentralDolbeault_normOmega _)

/-- Elements of `DolbeaultCohomology ℂ 12` expressible as sums of `embedBase b * embedFiber f`
with `f ∈ fiberDegBound m`. -/
def tripleFiberDegBound (m : ℕ) : Submodule ℂ (DolbeaultCohomology ℂ 12) :=
  Submodule.span ℂ {z | ∃ (b : DolbeaultCohomology ℂ 8) (f : DolbeaultCohomology ℂ 4),
    f ∈ fiberDegBound m ∧ z = embedBase b * embedFiber f}

lemma tripleFiberDegBound_mono {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) :
    tripleFiberDegBound m₁ ≤ tripleFiberDegBound m₂ := by
  apply Submodule.span_mono
  rintro _ ⟨b, f, hf, rfl⟩
  exact ⟨b, f, fiberDegBound_mono h hf, rfl⟩

lemma embedFiber_ι_comm_embedBase (q : CotangentSpace ℂ 4) (b : DolbeaultCohomology ℂ 8) :
    ∃ b' : DolbeaultCohomology ℂ 8,
      embedFiber (ExteriorAlgebra.ι ℂ q) * embedBase b =
        embedBase b' * embedFiber (ExteriorAlgebra.ι ℂ q) := by
  induction b using CliffordAlgebra.left_induction with
  | algebraMap r =>
    refine ⟨algebraMap ℂ _ r, ?_⟩
    rw [Algebra.algebraMap_eq_smul_one, AlgHom.map_smul_of_tower, map_one,
      mul_smul_comm, smul_mul_assoc, mul_one, one_mul]
  | add b₁ b₂ ih₁ ih₂ =>
    rcases ih₁ with ⟨b₁', h₁⟩
    rcases ih₂ with ⟨b₂', h₂⟩
    refine ⟨b₁' + b₂', ?_⟩
    rw [map_add, mul_add, h₁, h₂, map_add, add_mul]
  | ι_mul b₀ p ih =>
    rcases ih with ⟨b₀', h₀⟩
    refine ⟨-(ExteriorAlgebra.ι ℂ p * b₀'), ?_⟩
    let bE : DolbeaultCohomology ℂ 8 := b₀
    have hmapF : embedFiber (ExteriorAlgebra.ι ℂ q) =
        ExteriorAlgebra.ι ℂ (embedFiberCotangent q) := embedFiber_ι q
    have hmapB : embedBase (ExteriorAlgebra.ι ℂ p * bE) =
        ExteriorAlgebra.ι ℂ (embedBaseCotangent p) * embedBase bE := by
      rw [map_mul, embedBase_ι]
    have hmapB' : embedBase (-(ExteriorAlgebra.ι ℂ p * b₀')) =
        -(ExteriorAlgebra.ι ℂ (embedBaseCotangent p) * embedBase b₀') := by
      rw [map_neg, map_mul, embedBase_ι]
    change embedFiber (ExteriorAlgebra.ι ℂ q) * embedBase (ExteriorAlgebra.ι ℂ p * bE) = _
    rw [hmapB, hmapB', ← mul_assoc, hmapF,
      exterior_ι_anticomm (embedFiberCotangent q) (embedBaseCotangent p),
      ← hmapF, neg_mul, mul_assoc]
    change -(ExteriorAlgebra.ι ℂ (embedBaseCotangent p) *
        (embedFiber (ExteriorAlgebra.ι ℂ q) * embedBase bE)) = _
    rw [h₀, ← mul_assoc, ← neg_mul]

lemma embedFiber_comm_embedBase :
    ∀ (m : ℕ) {f : DolbeaultCohomology ℂ 4}, f ∈ fiberDegBound m →
      ∀ (b : DolbeaultCohomology ℂ 8),
        ∃ z ∈ tripleFiberDegBound m, embedFiber f * embedBase b = z
  | 0, f, hf, b => by
      refine Submodule.span_induction
        (p := fun u _ => ∃ z ∈ tripleFiberDegBound 0, embedFiber u * embedBase b = z)
        ?_ ?_ ?_ ?_ hf
      · rintro _ rfl
        refine ⟨embedBase b * embedFiber 1,
          Submodule.subset_span ⟨b, 1, one_mem_fiberDegBound 0, rfl⟩, ?_⟩
        simp
      · exact ⟨0, (tripleFiberDegBound 0).zero_mem, by simp⟩
      · rintro u₁ u₂ _ _ ⟨z₁, hz₁, h₁⟩ ⟨z₂, hz₂, h₂⟩
        exact ⟨z₁ + z₂, (tripleFiberDegBound 0).add_mem hz₁ hz₂,
          by rw [map_add, add_mul, h₁, h₂]⟩
      · rintro c u _ ⟨z, hz, h⟩
        exact ⟨c • z, (tripleFiberDegBound 0).smul_mem c hz,
          by rw [AlgHom.map_smul_of_tower, smul_mul_assoc, h]⟩
  | m + 1, f, hf, b => by
      rcases Submodule.mem_sup.mp hf with ⟨f₁, hf₁, f₂, hf₂, rfl⟩
      obtain ⟨z₁, hz₁, h₁⟩ := embedFiber_comm_embedBase m hf₁ b
      have hz₁' : z₁ ∈ tripleFiberDegBound (m + 1) :=
        tripleFiberDegBound_mono (Nat.le_succ m) hz₁
      suffices h₂_all : ∃ z₂ ∈ tripleFiberDegBound (m + 1), embedFiber f₂ * embedBase b = z₂ by
        rcases h₂_all with ⟨z₂, hz₂, h₂⟩
        exact ⟨z₁ + z₂, (tripleFiberDegBound (m + 1)).add_mem hz₁' hz₂,
          by rw [map_add, add_mul, h₁, h₂]⟩
      refine Submodule.span_induction
        (p := fun u _ => ∃ z ∈ tripleFiberDegBound (m + 1), embedFiber u * embedBase b = z)
        ?_ ?_ ?_ ?_ hf₂
      · rintro _ ⟨q, y, hy, rfl⟩
        obtain ⟨z₀, hz₀, h₀⟩ := embedFiber_comm_embedBase m hy b
        have heq : embedFiber (ExteriorAlgebra.ι ℂ q * y) * embedBase b =
            embedFiber (ExteriorAlgebra.ι ℂ q) * z₀ := by
          rw [map_mul, mul_assoc, h₀]
        rw [heq]
        refine Submodule.span_induction
          (p := fun w _ => ∃ z ∈ tripleFiberDegBound (m + 1),
            embedFiber (ExteriorAlgebra.ι ℂ q) * w = z) ?_ ?_ ?_ ?_ hz₀
        · rintro _ ⟨b₀, f₀, hf₀, rfl⟩
          obtain ⟨b₀', hb₀'⟩ := embedFiber_ι_comm_embedBase q b₀
          refine ⟨embedBase b₀' * embedFiber (ExteriorAlgebra.ι ℂ q * f₀),
            Submodule.subset_span ⟨b₀', ExteriorAlgebra.ι ℂ q * f₀,
              Submodule.mem_sup_right (Submodule.subset_span ⟨q, f₀, hf₀, rfl⟩), rfl⟩, ?_⟩
          rw [← mul_assoc, hb₀', mul_assoc, ← map_mul]
        · exact ⟨0, (tripleFiberDegBound (m + 1)).zero_mem, by simp⟩
        · rintro w₁ w₂ _ _ ⟨z₁', hz₁'', h₁'⟩ ⟨z₂', hz₂'', h₂'⟩
          exact ⟨z₁' + z₂', (tripleFiberDegBound (m + 1)).add_mem hz₁'' hz₂'',
            by rw [mul_add, h₁', h₂']⟩
        · rintro c w _ ⟨z', hz'', h'⟩
          exact ⟨c • z', (tripleFiberDegBound (m + 1)).smul_mem c hz'',
            by rw [mul_smul_comm, h']⟩
      · exact ⟨0, (tripleFiberDegBound (m + 1)).zero_mem, by simp⟩
      · rintro u₁ u₂ _ _ ⟨z₁', hz₁'', h₁'⟩ ⟨z₂', hz₂'', h₂'⟩
        exact ⟨z₁' + z₂', (tripleFiberDegBound (m + 1)).add_mem hz₁'' hz₂'',
          by rw [map_add, add_mul, h₁', h₂']⟩
      · rintro c u _ ⟨z', hz'', h'⟩
        exact ⟨c • z', (tripleFiberDegBound (m + 1)).smul_mem c hz'',
          by rw [AlgHom.map_smul_of_tower, smul_mul_assoc, h']⟩

lemma tripleFiberDegBound_mul {m₁ m₂ : ℕ} {x y : DolbeaultCohomology ℂ 12}
    (hx : x ∈ tripleFiberDegBound m₁) (hy : y ∈ tripleFiberDegBound m₂) :
    x * y ∈ tripleFiberDegBound (m₁ + m₂) := by
  refine Submodule.span_induction
    (p := fun u _ => u * y ∈ tripleFiberDegBound (m₁ + m₂)) ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨b₁, f₁, hf₁, rfl⟩
    refine Submodule.span_induction
      (p := fun w _ => (embedBase b₁ * embedFiber f₁) * w ∈ tripleFiberDegBound (m₁ + m₂))
      ?_ ?_ ?_ ?_ hy
    · rintro _ ⟨b₂, f₂, hf₂, rfl⟩
      obtain ⟨z, hz, hcomm⟩ := embedFiber_comm_embedBase m₁ hf₁ b₂
      have heq : (embedBase b₁ * embedFiber f₁) * (embedBase b₂ * embedFiber f₂) =
          embedBase b₁ * (z * embedFiber f₂) := by
        calc (embedBase b₁ * embedFiber f₁) * (embedBase b₂ * embedFiber f₂)
            = embedBase b₁ * ((embedFiber f₁ * embedBase b₂) * embedFiber f₂) := by
                simp [mul_assoc]
          _ = embedBase b₁ * (z * embedFiber f₂) := by rw [hcomm]
      rw [heq]
      refine Submodule.span_induction
        (p := fun w _ => embedBase b₁ * (w * embedFiber f₂) ∈ tripleFiberDegBound (m₁ + m₂))
        ?_ ?_ ?_ ?_ hz
      · rintro _ ⟨b', f', hf', rfl⟩
        rw [mul_assoc, ← map_mul, ← mul_assoc, ← map_mul]
        exact Submodule.subset_span
          ⟨b₁ * b', f' * f₂, mul_mem_fiberDegBound hf' hf₂, rfl⟩
      · simp
      · intro w₁ w₂ _ _ h₁ h₂
        rw [add_mul, mul_add]
        exact (tripleFiberDegBound _).add_mem h₁ h₂
      · intro c w _ hw
        rw [smul_mul_assoc, mul_smul_comm]
        exact (tripleFiberDegBound _).smul_mem c hw
    · simp
    · intro w₁ w₂ _ _ h₁ h₂; rw [mul_add]; exact (tripleFiberDegBound _).add_mem h₁ h₂
    · intro c w _ hw; rw [mul_smul_comm]; exact (tripleFiberDegBound _).smul_mem c hw
  · simp
  · intro u₁ u₂ _ _ h₁ h₂; rw [add_mul]; exact (tripleFiberDegBound _).add_mem h₁ h₂
  · intro c u _ hu; rw [smul_mul_assoc]; exact (tripleFiberDegBound _).smul_mem c hu

lemma fiberIntegrateFourTorus_eq_zero_of_tripleFiberDegBound {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V]
    [IsScalarTower ℝ ℂ V] [FiniteDimensional ℝ V]
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L]
    {R : RiemannForm L} (M : PrincipalMarking R (Fin 4))
    (B : Module.Basis (Fin 4) ℂ V)
    (hB : ∀ i j : Fin 4, R.toSesq (B i) (B j) = if i = j then 1 else 0)
    {m : ℕ} (hm : m < 8) {z : DolbeaultCohomology ℂ 12} (hz : z ∈ tripleFiberDegBound m) :
    fiberIntegrateFourTorus L M
      (coordDolbeaultEquiv (prodLattice L (prodLattice L L)) (tripleTwelveBasis B) z) = 0 := by
  refine Submodule.span_induction
    (p := fun w _ => fiberIntegrateFourTorus L M
      (coordDolbeaultEquiv (prodLattice L (prodLattice L L)) (tripleTwelveBasis B) w) = 0)
    ?_ ?_ ?_ ?_ hz
  · rintro _ ⟨b, f, hf, rfl⟩
    rw [fiberIntegrateFourTorus_embedBase_mul_embedFiber L M B hB b f,
      dolbeaultToAlt_eq_zero_of_fiberDegBound L B m 8 hm f hf]
    exact zero_smul ℂ (coordDolbeaultEquiv (prodLattice L L) (prodEightBasis B) b)
  · simp
  · intro w₁ w₂ _ _ h₁ h₂; rw [map_add, map_add, h₁, h₂, add_zero]
  · intro c w _ hw; rw [LinearEquiv.map_smul, LinearMap.map_smul, hw, smul_zero]

/-- Truncated exponential product law `coordExp N (x + y) = coordExp N₁ x * coordExp N₂ y` for
commuting nilpotent elements (`x^(N₁+1) = 0`, `y^(N₂+1) = 0`, `N₁ + N₂ ≤ N`). -/
lemma coordExp_add_of_comm_nilpotent {d : ℕ} (N N₁ N₂ : ℕ) (hN : N₁ + N₂ ≤ N)
    (x y : DolbeaultCohomology ℂ d) (hcomm : x * y = y * x)
    (hx : x ^ (N₁ + 1) = 0) (hy : y ^ (N₂ + 1) = 0) :
    coordExp N (x + y) = coordExp N₁ x * coordExp N₂ y := by
  have hx_ge : ∀ i : ℕ, N₁ < i → x ^ i = 0 := by
    intro i hi
    have hsplit : i = (N₁ + 1) + (i - (N₁ + 1)) := by omega
    rw [hsplit, pow_add, hx, zero_mul]
  have hy_ge : ∀ j : ℕ, N₂ < j → y ^ j = 0 := by
    intro j hj
    have hsplit : j = (N₂ + 1) + (j - (N₂ + 1)) := by omega
    rw [hsplit, pow_add, hy, zero_mul]
  unfold coordExp
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum, smul_mul_assoc, mul_smul_comm, smul_smul]
  have hcm : Commute x y := hcomm
  have hterm : ∀ k : ℕ,
      ((1 / (k.factorial : ℂ)) : ℂ) • ((x + y) ^ k) =
      ∑ i ∈ Finset.range (k + 1),
        ((1 / (i.factorial : ℂ)) * (1 / ((k - i).factorial : ℂ))) •
          (x ^ i * y ^ (k - i)) := by
    intro k
    rw [hcm.add_pow k, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hnsmul : (x ^ i * y ^ (k - i)) * (k.choose i : DolbeaultCohomology ℂ d) =
        (k.choose i : ℂ) • (x ^ i * y ^ (k - i)) := by
      have halg : (k.choose i : DolbeaultCohomology ℂ d) =
          algebraMap ℂ (DolbeaultCohomology ℂ d) (k.choose i : ℂ) := (map_natCast _ _).symm
      rw [halg, Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one]
    rw [hnsmul, smul_smul]
    congr 1
    have hfac : (k.choose i : ℂ) =
        (k.factorial : ℂ) / ((i.factorial : ℂ) * ((k - i).factorial : ℂ)) := by
      have hnat := Nat.choose_mul_factorial_mul_factorial hik
      have hcast : (k.choose i : ℂ) * (i.factorial : ℂ) * ((k - i).factorial : ℂ) =
          (k.factorial : ℂ) := by exact_mod_cast hnat
      have hif : (i.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
      have hkf : ((k - i).factorial : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k - i))
      rw [eq_div_iff (mul_ne_zero hif hkf)]
      linear_combination hcast
    have hk_ne : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    rw [hfac]
    field_simp [hk_ne]
  simp_rw [hterm]
  rw [Finset.sum_sigma', ← Finset.sum_product']
  let S_prod : Finset (ℕ × ℕ) := Finset.range (N₁ + 1) ×ˢ Finset.range (N₂ + 1)
  let pairEmb : ℕ → (ℕ ↪ ℕ × ℕ) := fun k =>
    { toFun := fun i => (k, i)
      inj' := fun _ _ h => (Prod.mk.inj h).2 }
  let S_sig : Finset (ℕ × ℕ) :=
    (Finset.range (N + 1)).biUnion fun k => (Finset.range (k + 1)).map (pairEmb k)
  -- Rewrite `sigma` sum as `biUnion` over `ℕ × ℕ` to avoid dependent `Sigma` equality issues
  have hsig_eq :
      (∑ q ∈ (Finset.range (N + 1)).sigma (fun k => Finset.range (k + 1)),
        ((1 / (q.2.factorial : ℂ)) * (1 / ((q.1 - q.2).factorial : ℂ))) •
          (x ^ q.2 * y ^ (q.1 - q.2))) =
      ∑ q ∈ S_sig,
        ((1 / (q.2.factorial : ℂ)) * (1 / ((q.1 - q.2).factorial : ℂ))) •
          (x ^ q.2 * y ^ (q.1 - q.2)) := by
    dsimp only [S_sig]
    rw [Finset.sum_sigma, Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_map]; rfl
    · intro k₁ _ k₂ _ hne s hs₁ hs₂ p hp
      rcases Finset.mem_map.mp (hs₁ hp) with ⟨i₁, _, heq₁⟩
      rcases Finset.mem_map.mp (hs₂ hp) with ⟨i₂, _, heq₂⟩
      exact absurd ((Prod.mk.inj (heq₁.trans heq₂.symm)).1) hne
  rw [hsig_eq]
  let emb : (ℕ × ℕ) ↪ (ℕ × ℕ) :=
    { toFun := fun p => (p.1 + p.2, p.1)
      inj' := fun ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ h => by
        have h1 : i₁ + j₁ = i₂ + j₂ := (Prod.mk.inj h).1
        have h2 : i₁ = i₂ := (Prod.mk.inj h).2
        ext <;> dsimp <;> omega }
  have hmem_sig : ∀ k i : ℕ, (k, i) ∈ S_sig ↔ k < N + 1 ∧ i < k + 1 := by
    intro k i
    simp only [S_sig, Finset.mem_biUnion, Finset.mem_range, Finset.mem_map]
    constructor
    · rintro ⟨k', hk', i', hi', heq⟩
      rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
      exact ⟨hk', hi'⟩
    · rintro ⟨hk, hi⟩
      exact ⟨k, hk, i, hi, rfl⟩
  have hsub : S_prod.map emb ⊆ S_sig := by
    intro q hq
    rcases Finset.mem_map.mp hq with ⟨⟨i, j⟩, hij, rfl⟩
    simp only [S_prod, Finset.mem_product, Finset.mem_range] at hij
    change (i + j, i) ∈ S_sig
    rw [hmem_sig]
    omega
  symm
  calc
    (∑ p ∈ S_prod,
        ((1 / (p.1.factorial : ℂ)) * (1 / (p.2.factorial : ℂ))) • (x ^ p.1 * y ^ p.2))
      = ∑ q ∈ S_prod.map emb,
          ((1 / (q.2.factorial : ℂ)) * (1 / ((q.1 - q.2).factorial : ℂ))) •
            (x ^ q.2 * y ^ (q.1 - q.2)) := by
          rw [Finset.sum_map]
          refine Finset.sum_congr rfl fun ⟨i, j⟩ _ => ?_
          change ((1 / (i.factorial : ℂ)) * (1 / (j.factorial : ℂ))) • (x ^ i * y ^ j) =
            ((1 / (i.factorial : ℂ)) * (1 / (((i + j) - i).factorial : ℂ))) •
              (x ^ i * y ^ ((i + j) - i))
          rw [Nat.add_sub_cancel_left]
    _ = ∑ q ∈ S_sig,
          ((1 / (q.2.factorial : ℂ)) * (1 / ((q.1 - q.2).factorial : ℂ))) •
            (x ^ q.2 * y ^ (q.1 - q.2)) := by
          refine Finset.sum_subset hsub fun ⟨k, i⟩ hki hnot => ?_
          obtain ⟨hk, hi_lt⟩ := (hmem_sig k i).mp hki
          have hout : N₁ < i ∨ N₂ < k - i := by
            by_contra hle
            push Not at hle
            apply hnot
            refine Finset.mem_map.mpr ⟨(i, k - i), ?_, ?_⟩
            · simp only [S_prod, Finset.mem_product, Finset.mem_range]; omega
            · change (i + (k - i), i) = (k, i)
              ext
              · dsimp; omega
              · rfl
          rcases hout with hi | hj
          · rw [hx_ge i hi, zero_mul, smul_zero]
          · rw [hy_ge (k - i) hj, mul_zero, smul_zero]

/-- Coordinate `x - y` pullback `DolbeaultCohomology ℂ 4 →ₐ[ℂ] DolbeaultCohomology ℂ 12`. -/
def triplePullXMinusYCotangent : CotangentSpace ℂ 4 →ₗ[ℂ] CotangentSpace ℂ 12 where
  toFun p :=
    (fun k =>
      if h1 : k.val < 4 then -p.1 ⟨k.val, h1⟩
      else if h2 : k.val < 8 then p.1 ⟨k.val - 4, by omega⟩
      else 0,
     fun k =>
      if h1 : k.val < 4 then -p.2 ⟨k.val, h1⟩
      else if h2 : k.val < 8 then p.2 ⟨k.val - 4, by omega⟩
      else 0)
  map_add' p q := by
    ext k
    · by_cases h1 : k.val < 4
      · simp [h1]; abel
      · by_cases h2 : k.val < 8 <;> simp [h1, h2]
    · by_cases h1 : k.val < 4
      · simp [h1]; abel
      · by_cases h2 : k.val < 8 <;> simp [h1, h2]
  map_smul' c p := by
    ext k
    · by_cases h1 : k.val < 4
      · simp [h1]
      · by_cases h2 : k.val < 8 <;> simp [h1, h2]
    · by_cases h1 : k.val < 4
      · simp [h1]
      · by_cases h2 : k.val < 8 <;> simp [h1, h2]

def triplePullXMinusY : DolbeaultCohomology ℂ 4 →ₐ[ℂ] DolbeaultCohomology ℂ 12 :=
  ExteriorAlgebra.map triplePullXMinusYCotangent

lemma triplePullXMinusY_ι (p : CotangentSpace ℂ 4) :
    triplePullXMinusY (ExteriorAlgebra.ι ℂ p) =
      ExteriorAlgebra.ι ℂ (triplePullXMinusYCotangent p) :=
  ExteriorAlgebra.map_apply_ι triplePullXMinusYCotangent p

lemma triplePullXMinusY_normHolo (j : Fin 4) :
    triplePullXMinusY (normHolo 4 j) =
      embedBase (normHolo 8 (Fin.castAdd 4 j)) - embedFiber (normHolo 4 j) := by
  rw [embedBase_normHolo, embedFiber_normHolo]
  unfold normHolo
  rw [AlgHom.map_smul_of_tower, triplePullXMinusY_ι, ← smul_sub, ← map_sub]
  congr 2
  ext k
  · dsimp [triplePullXMinusYCotangent]
    by_cases h1 : k.val < 4
    · rw [dite_eq_left h1]
      have hne_x : k ≠ Fin.natAdd 4 (Fin.castAdd 4 j) := by
        intro h
        have hv : k.val = 4 + j.val := by
          simpa [Fin.val_natAdd, Fin.val_castAdd] using congrArg Fin.val h
        omega
      rw [Pi.single_eq_of_ne hne_x, zero_sub]
      by_cases hkj : (⟨k.val, h1⟩ : Fin 4) = j
      · have hk12 : k = Fin.castAdd 8 j := by
          ext; simpa only [Fin.val_castAdd] using congrArg Fin.val hkj
        rw [hkj, hk12]; simp
      · have hk12 : k ≠ Fin.castAdd 8 j := by
          intro h; apply hkj; ext; simpa [Fin.val_castAdd] using congrArg Fin.val h
        simp [Pi.single_eq_of_ne hkj, Pi.single_eq_of_ne hk12]
    · rw [dite_eq_right h1]
      have hne_y : k ≠ Fin.castAdd 8 j := by
        intro h; apply h1; rw [h]; exact j.isLt
      rw [Pi.single_eq_of_ne hne_y, sub_zero]
      by_cases h2 : k.val < 8
      · rw [dite_eq_left h2]
        by_cases hkj : (⟨k.val - 4, by omega⟩ : Fin 4) = j
        · have hv : k.val - 4 = j.val := congrArg Fin.val hkj
          have hk12 : k = Fin.natAdd 4 (Fin.castAdd 4 j) := by
            ext; simp only [Fin.val_natAdd, Fin.val_castAdd]; omega
          rw [hkj, hk12]; simp
        · have hk12 : k ≠ Fin.natAdd 4 (Fin.castAdd 4 j) := by
            intro h; apply hkj; ext
            have hv : k.val = 4 + j.val := by
              simpa [Fin.val_natAdd, Fin.val_castAdd] using congrArg Fin.val h
            dsimp; omega
          simp [Pi.single_eq_of_ne hkj, Pi.single_eq_of_ne hk12]
      · rw [dite_eq_right h2]
        have hne_x : k ≠ Fin.natAdd 4 (Fin.castAdd 4 j) := by
          intro h; apply h2
          have hv : k.val = 4 + j.val := by
            simpa [Fin.val_natAdd, Fin.val_castAdd] using congrArg Fin.val h
          omega
        simp [Pi.single_eq_of_ne hne_x]
  · dsimp [triplePullXMinusYCotangent]
    by_cases h1 : k.val < 4 <;> by_cases h2 : k.val < 8 <;> simp [h1, h2]

lemma triplePullXMinusY_normAnti (j : Fin 4) :
    triplePullXMinusY (normAnti 4 j) =
      embedBase (normAnti 8 (Fin.castAdd 4 j)) - embedFiber (normAnti 4 j) := by
  rw [embedBase_normAnti, embedFiber_normAnti]
  unfold normAnti
  rw [triplePullXMinusY_ι, ← map_sub]
  congr 1
  ext k
  · dsimp [triplePullXMinusYCotangent]
    by_cases h1 : k.val < 4 <;> by_cases h2 : k.val < 8 <;> simp [h1, h2]
  · dsimp [triplePullXMinusYCotangent]
    by_cases h1 : k.val < 4
    · rw [dite_eq_left h1]
      have hne_x : k ≠ Fin.natAdd 4 (Fin.castAdd 4 j) := by
        intro h
        have hv : k.val = 4 + j.val := by
          simpa [Fin.val_natAdd, Fin.val_castAdd] using congrArg Fin.val h
        omega
      rw [Pi.single_eq_of_ne hne_x, zero_sub]
      by_cases hkj : (⟨k.val, h1⟩ : Fin 4) = j
      · have hk12 : k = Fin.castAdd 8 j := by
          ext; simpa only [Fin.val_castAdd] using congrArg Fin.val hkj
        rw [hkj, hk12]; simp
      · have hk12 : k ≠ Fin.castAdd 8 j := by
          intro h; apply hkj; ext; simpa [Fin.val_castAdd] using congrArg Fin.val h
        simp [Pi.single_eq_of_ne hkj, Pi.single_eq_of_ne hk12]
    · rw [dite_eq_right h1]
      have hne_y : k ≠ Fin.castAdd 8 j := by
        intro h; apply h1; rw [h]; exact j.isLt
      rw [Pi.single_eq_of_ne hne_y, sub_zero]
      by_cases h2 : k.val < 8
      · rw [dite_eq_left h2]
        by_cases hkj : (⟨k.val - 4, by omega⟩ : Fin 4) = j
        · have hv : k.val - 4 = j.val := congrArg Fin.val hkj
          have hk12 : k = Fin.natAdd 4 (Fin.castAdd 4 j) := by
            ext; simp only [Fin.val_natAdd, Fin.val_castAdd]; omega
          rw [hkj, hk12]; simp
        · have hk12 : k ≠ Fin.natAdd 4 (Fin.castAdd 4 j) := by
            intro h; apply hkj; ext
            have hv : k.val = 4 + j.val := by
              simpa [Fin.val_natAdd, Fin.val_castAdd] using congrArg Fin.val h
            dsimp; omega
          simp [Pi.single_eq_of_ne hkj, Pi.single_eq_of_ne hk12]
      · rw [dite_eq_right h2]
        have hne_x : k ≠ Fin.natAdd 4 (Fin.castAdd 4 j) := by
          intro h; apply h2
          have hv : k.val = 4 + j.val := by
            simpa [Fin.val_natAdd, Fin.val_castAdd] using congrArg Fin.val h
          omega
        simp [Pi.single_eq_of_ne hne_x]

/-- 1D slot Poincaré `(1, 1)` element `P_j = u_{y, j} v̄_{z, j} + u_{z, j} v̄_{y, j}` on
`DolbeaultCohomology ℂ 12`. -/
def triplePoincareSlot (j : Fin 4) : DolbeaultCohomology ℂ 12 :=
  normHolo 12 (Fin.castAdd 8 j) * normAnti 12 (Fin.natAdd 4 (Fin.natAdd 4 j)) +
    normHolo 12 (Fin.natAdd 4 (Fin.natAdd 4 j)) * normAnti 12 (Fin.castAdd 8 j)

lemma isCentralDolbeault_triplePoincareSlot (j : Fin 4) :
    IsCentralDolbeault (triplePoincareSlot j) :=
  isCentralDolbeault_add
    (isCentralDolbeault_normHolo_mul_normAnti _ _)
    (isCentralDolbeault_normHolo_mul_normAnti _ _)

lemma normHolo_sq_zero {d : ℕ} (a : Fin d) :
    normHolo d a * normHolo d a = 0 := by
  unfold normHolo
  rw [smul_mul_assoc, mul_smul_comm, ExteriorAlgebra.ι_sq_zero, smul_zero, smul_zero]

lemma normAnti_sq_zero {d : ℕ} (b : Fin d) :
    normAnti d b * normAnti d b = 0 :=
  ExteriorAlgebra.ι_sq_zero _

lemma normHolo_anticomm_normAnti {d : ℕ} (a b : Fin d) :
    normAnti d b * normHolo d a = -(normHolo d a * normAnti d b) := by
  unfold normHolo normAnti
  rw [mul_smul_comm, smul_mul_assoc, exterior_ι_anticomm, smul_neg]

lemma normHolo_anticomm {d : ℕ} (a b : Fin d) :
    normHolo d a * normHolo d b = -(normHolo d b * normHolo d a) := by
  unfold normHolo
  rw [smul_mul_assoc, mul_smul_comm, smul_mul_assoc, mul_smul_comm,
    exterior_ι_anticomm, smul_neg, smul_neg]

lemma normAnti_anticomm {d : ℕ} (a b : Fin d) :
    normAnti d a * normAnti d b = -(normAnti d b * normAnti d a) :=
  exterior_ι_anticomm _ _

lemma triplePoincareSlot_sq (j : Fin 4) :
    triplePoincareSlot j * triplePoincareSlot j =
      (-2 : ℂ) • (embedBase (normOmega 8 (Fin.natAdd 4 j)) * embedFiber (normOmega 4 j)) := by
  let iz : Fin 12 := Fin.natAdd 4 (Fin.natAdd 4 j)
  let iy : Fin 12 := Fin.castAdd 8 j
  let uy := normHolo 12 iy
  let vy := normAnti 12 iy
  let uz := normHolo 12 iz
  let vz := normAnti 12 iz
  change (uy * vz + uz * vy) * (uy * vz + uz * vy) = _
  have h1 : (uy * vz) * (uy * vz) = 0 := by
    calc (uy * vz) * (uy * vz) = uy * ((vz * uy) * vz) := by simp [mul_assoc]
      _ = uy * (-(uy * vz) * vz) := by rw [normHolo_anticomm_normAnti]
      _ = -((uy * uy) * (vz * vz)) := by simp [mul_assoc]
      _ = 0 := by rw [normHolo_sq_zero, zero_mul, neg_zero]
  have h2 : (uz * vy) * (uz * vy) = 0 := by
    calc (uz * vy) * (uz * vy) = uz * ((vy * uz) * vy) := by simp [mul_assoc]
      _ = uz * (-(uz * vy) * vy) := by rw [normHolo_anticomm_normAnti]
      _ = -((uz * uz) * (vy * vy)) := by simp [mul_assoc]
      _ = 0 := by rw [normHolo_sq_zero, zero_mul, neg_zero]
  have hoz_comm : (uz * vz) * uy = uy * (uz * vz) :=
    isCentralDolbeault_normOmega iz uy
  have hcross1 : (uy * vz) * (uz * vy) =
      -(embedBase (normOmega 8 (Fin.natAdd 4 j)) * embedFiber (normOmega 4 j)) := by
    rw [embedBase_normOmega, embedFiber_normOmega]
    change (uy * vz) * (uz * vy) = -((uz * vz) * (uy * vy))
    have hvz_uz : vz * uz = -(uz * vz) := normHolo_anticomm_normAnti iz iz
    calc (uy * vz) * (uz * vy)
        = uy * ((vz * uz) * vy) := by simp [mul_assoc]
      _ = uy * (-(uz * vz) * vy) := by rw [hvz_uz]
      _ = -((uy * (uz * vz)) * vy) := by simp [mul_assoc]
      _ = -(((uz * vz) * uy) * vy) := by rw [hoz_comm]
      _ = -((uz * vz) * (uy * vy)) := by simp [mul_assoc]
  have hcross2 : (uz * vy) * (uy * vz) = (uy * vz) * (uz * vy) :=
    isCentralDolbeault_normHolo_mul_normAnti _ _ _
  rw [mul_add, add_mul, add_mul, h1, h2, zero_add, add_zero, hcross2, hcross1]
  module

lemma neg_triplePoincareSlot_pow_three (j : Fin 4) :
    (-triplePoincareSlot j) ^ 3 = 0 := by
  rw [pow_succ', sq, neg_mul_neg, triplePoincareSlot_sq]
  let iz : Fin 12 := Fin.natAdd 4 (Fin.natAdd 4 j)
  let iy : Fin 12 := Fin.castAdd 8 j
  let uy := normHolo 12 iy
  let vy := normAnti 12 iy
  let uz := normHolo 12 iz
  let vz := normAnti 12 iz
  rw [embedBase_normOmega, embedFiber_normOmega]
  change (-(uy * vz + uz * vy)) * ((-2 : ℂ) • ((uz * vz) * (uy * vy))) = 0
  rw [mul_smul_comm, neg_mul, add_mul]
  have hoz_comm : (uz * vz) * (uy * vz) = (uy * vz) * (uz * vz) :=
    isCentralDolbeault_normOmega iz (uy * vz)
  have hz1 : (uy * vz) * ((uz * vz) * (uy * vy)) = 0 := by
    have hvz_sq : vz * vz = 0 := normAnti_sq_zero iz
    have hvz_uy : vz * uy = -(uy * vz) := normHolo_anticomm_normAnti iy iz
    calc (uy * vz) * ((uz * vz) * (uy * vy))
        = ((uy * vz) * (uz * vz)) * (uy * vy) := (mul_assoc _ _ _).symm
      _ = ((uz * vz) * (uy * vz)) * (uy * vy) := by rw [hoz_comm]
      _ = uz * ((vz * uy) * vz) * (uy * vy) := by simp [mul_assoc]
      _ = uz * (-(uy * (vz * vz))) * (uy * vy) := by rw [hvz_uy]; simp [mul_assoc]
      _ = 0 := by rw [hvz_sq, mul_zero, neg_zero, mul_zero, zero_mul]
  have hz2 : (uz * vy) * ((uz * vz) * (uy * vy)) = 0 := by
    have huz_sq : uz * uz = 0 := normHolo_sq_zero iz
    have hvy_uz : vy * uz = -(uz * vy) := normHolo_anticomm_normAnti iz iy
    calc (uz * vy) * ((uz * vz) * (uy * vy))
        = (uz * (vy * uz)) * (vz * (uy * vy)) := by simp [mul_assoc]
      _ = (uz * (-(uz * vy))) * (vz * (uy * vy)) := by rw [hvy_uz]
      _ = (-((uz * uz) * vy)) * (vz * (uy * vy)) := by simp [mul_assoc]
      _ = 0 := by rw [huz_sq, zero_mul, neg_zero, zero_mul]
  rw [hz1, hz2, add_zero, neg_zero, smul_zero]

lemma coordExp_two_neg_triplePoincareSlot (j : Fin 4) :
    coordExp 2 (-triplePoincareSlot j) =
      1 - triplePoincareSlot j -
        embedBase (normOmega 8 (Fin.natAdd 4 j)) * embedFiber (normOmega 4 j) := by
  unfold coordExp
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.factorial, Nat.cast_one, div_one, pow_zero, one_smul, pow_one,
    sq, neg_mul_neg, triplePoincareSlot_sq, smul_smul]
  have hfac : ((1 / ((2 * 1 : ℕ) : ℂ)) : ℂ) * (-2 : ℂ) = (-1 : ℂ) := by norm_num
  rw [hfac]
  module

/-- Exact 1D slot decomposition in `DolbeaultCohomology ℂ 12`:
for each slot `j : Fin 4` and `a, b ∈ Fin 2`, the slot integrand equals
`embedBase (slotCheckPhi j a b) * embedFiber (normOmega 4 j)` modulo `tripleFiberDegBound 1`. -/
lemma slotIntegrand_decomp (j : Fin 4) (a b : Fin 2) :
    let g₁ : DolbeaultCohomology ℂ 12 :=
      if a = 0 then 1 else triplePullXMinusY (normOmega 4 j)
    let g₂ : DolbeaultCohomology ℂ 12 :=
      if b = 0 then 1 else -embedFiber (normOmega 4 j)
    ∃ r ∈ tripleFiberDegBound 1,
      (g₁ * g₂) * coordExp 2 (-triplePoincareSlot j) =
        embedBase (slotCheckPhi j a b) * embedFiber (normOmega 4 j) + r := by
  let uxB := normHolo 8 (Fin.castAdd 4 j)
  let vxB := normAnti 8 (Fin.castAdd 4 j)
  let uzB := normHolo 8 (Fin.natAdd 4 j)
  let vzB := normAnti 8 (Fin.natAdd 4 j)
  let oxB := normOmega 8 (Fin.castAdd 4 j)
  let ozB := normOmega 8 (Fin.natAdd 4 j)
  let uyF := normHolo 4 j
  let vyF := normAnti 4 j
  let oyF := normOmega 4 j
  have hPj : triplePoincareSlot j =
      -(embedBase vzB * embedFiber uyF) + embedBase uzB * embedFiber vyF := by
    unfold triplePoincareSlot
    have hanti : normHolo 12 (Fin.castAdd 8 j) * normAnti 12 (Fin.natAdd 4 (Fin.natAdd 4 j)) =
        -(normAnti 12 (Fin.natAdd 4 (Fin.natAdd 4 j)) * normHolo 12 (Fin.castAdd 8 j)) := by
      rw [normHolo_anticomm_normAnti, neg_neg]
    rw [hanti, ← embedBase_normAnti, ← embedFiber_normHolo,
      ← embedBase_normHolo, ← embedFiber_normAnti]
  have hPull : triplePullXMinusY oyF =
      embedBase oxB * embedFiber 1 -
        embedBase uxB * embedFiber vyF +
        embedBase vxB * embedFiber uyF +
        embedBase 1 * embedFiber oyF := by
    change triplePullXMinusY (uyF * vyF) = _
    rw [map_mul, triplePullXMinusY_normHolo, triplePullXMinusY_normAnti]
    have hanti : embedFiber uyF * embedBase vxB = -(embedBase vxB * embedFiber uyF) := by
      rw [embedFiber_normHolo, embedBase_normAnti,
        normHolo_anticomm_normAnti (Fin.castAdd 8 j) (Fin.natAdd 4 (Fin.castAdd 4 j)), neg_neg]
    have hox : embedBase uxB * embedBase vxB = embedBase oxB * embedFiber 1 := by
      rw [map_one, mul_one, ← map_mul]; rfl
    have hoy : embedFiber uyF * embedFiber vyF = embedBase 1 * embedFiber oyF := by
      rw [map_one, one_mul, ← map_mul]; rfl
    rw [sub_mul, mul_sub, mul_sub, hox, hoy, hanti]
    abel
  have hmem0 : ∀ x : DolbeaultCohomology ℂ 8,
      embedBase x * embedFiber 1 ∈ tripleFiberDegBound 1 := fun x =>
    Submodule.subset_span ⟨x, 1, one_mem_fiberDegBound 1, rfl⟩
  have hmemH : ∀ x : DolbeaultCohomology ℂ 8,
      embedBase x * embedFiber uyF ∈ tripleFiberDegBound 1 := fun x =>
    Submodule.subset_span ⟨x, uyF, normHolo_mem_fiberDegBound_one j, rfl⟩
  have hmemA : ∀ x : DolbeaultCohomology ℂ 8,
      embedBase x * embedFiber vyF ∈ tripleFiberDegBound 1 := fun x =>
    Submodule.subset_span ⟨x, vyF, normAnti_mem_fiberDegBound_one j, rfl⟩
  have hoy_sq : embedFiber oyF * embedFiber oyF = 0 := by
    rw [← map_mul, normOmega_sq_zero, map_zero]
  have huy_oy : embedFiber uyF * embedFiber oyF = 0 := by
    rw [← map_mul]
    change embedFiber (uyF * (uyF * vyF)) = 0
    rw [← mul_assoc, normHolo_sq_zero, zero_mul, map_zero]
  have hvy_oy : embedFiber vyF * embedFiber oyF = 0 := by
    rw [← map_mul]
    change embedFiber (vyF * (uyF * vyF)) = 0
    rw [← mul_assoc, normHolo_anticomm_normAnti, neg_mul, mul_assoc,
      normAnti_sq_zero, mul_zero, neg_zero, map_zero]
  have hoy_uy : embedFiber oyF * embedFiber uyF = 0 := by
    rw [← map_mul, normOmega_central j uyF, map_mul, huy_oy]
  have hoy_vy : embedFiber oyF * embedFiber vyF = 0 := by
    rw [← map_mul, normOmega_central j vyF, map_mul, hvy_oy]
  fin_cases a <;> fin_cases b <;> dsimp
  · rw [one_mul, one_mul, coordExp_two_neg_triplePoincareSlot, hPj]
    refine ⟨embedBase 1 * embedFiber 1 + embedBase vzB * embedFiber uyF -
        embedBase uzB * embedFiber vyF, ?_, ?_⟩
    · exact (tripleFiberDegBound 1).sub_mem
        ((tripleFiberDegBound 1).add_mem (hmem0 1) (hmemH vzB)) (hmemA uzB)
    · dsimp [slotCheckPhi]; rw [map_neg, map_one, map_one, mul_one, neg_mul]; abel
  · rw [one_mul, coordExp_two_neg_triplePoincareSlot, hPj]
    refine ⟨0, (tripleFiberDegBound 1).zero_mem, ?_⟩
    dsimp [slotCheckPhi]
    rw [add_zero, map_neg, map_one, neg_one_mul, neg_mul, mul_sub, mul_sub, mul_one]
    have hp1 : embedFiber oyF * (-(embedBase vzB * embedFiber uyF) +
        embedBase uzB * embedFiber vyF) = 0 := by
      rw [mul_add, mul_neg, ← mul_assoc, ← mul_assoc]
      have hc1 : embedFiber oyF * embedBase vzB = embedBase vzB * embedFiber oyF := by
        dsimp [oyF]; rw [embedFiber_normOmega]; exact isCentralDolbeault_normOmega _ _
      have hc2 : embedFiber oyF * embedBase uzB = embedBase uzB * embedFiber oyF := by
        dsimp [oyF]; rw [embedFiber_normOmega]; exact isCentralDolbeault_normOmega _ _
      rw [hc1, hc2, mul_assoc, mul_assoc, hoy_uy, hoy_vy, mul_zero, mul_zero, neg_zero, add_zero]
    have hp2 : embedFiber oyF * (embedBase ozB * embedFiber oyF) = 0 := by
      have hc : embedFiber oyF * embedBase ozB = embedBase ozB * embedFiber oyF := by
        dsimp [oyF]; rw [embedFiber_normOmega]; exact isCentralDolbeault_normOmega _ _
      rw [← mul_assoc, hc, mul_assoc, hoy_sq, mul_zero]
    rw [hp1, hp2, sub_zero, sub_zero]
  · rw [mul_one, coordExp_two_neg_triplePoincareSlot, hPull, hPj]
    let rem : DolbeaultCohomology ℂ 12 :=
      embedBase oxB * embedFiber 1 -
      embedBase uxB * embedFiber vyF +
      embedBase vxB * embedFiber uyF +
      embedBase (oxB * vzB) * embedFiber uyF -
      embedBase (oxB * uzB) * embedFiber vyF
    refine ⟨rem, ?_, ?_⟩
    · dsimp only [rem]
      exact (tripleFiberDegBound 1).sub_mem
        ((tripleFiberDegBound 1).add_mem
          ((tripleFiberDegBound 1).add_mem
            ((tripleFiberDegBound 1).sub_mem (hmem0 oxB) (hmemA uxB))
            (hmemH vxB))
          (hmemH (oxB * vzB)))
        (hmemA (oxB * uzB))
    · have hc_oz : IsCentralDolbeault (embedBase ozB) := by
        dsimp [ozB]; rw [embedBase_normOmega]; exact isCentralDolbeault_normOmega _
      have hc_oy : IsCentralDolbeault (embedFiber oyF) := by
        dsimp [oyF]; rw [embedFiber_normOmega]; exact isCentralDolbeault_normOmega _
      have h_vy_vz : embedFiber vyF * embedBase vzB = -(embedBase vzB * embedFiber vyF) := by
        dsimp [vyF, vzB]; rw [embedFiber_normAnti, embedBase_normAnti]; exact normAnti_anticomm _ _
      have h_vy_uz : embedFiber vyF * embedBase uzB = -(embedBase uzB * embedFiber vyF) := by
        dsimp [vyF, uzB]; rw [embedFiber_normAnti, embedBase_normHolo]
        exact normHolo_anticomm_normAnti _ _
      have h_uy_vz : embedFiber uyF * embedBase vzB = -(embedBase vzB * embedFiber uyF) := by
        dsimp [uyF, vzB]; rw [embedFiber_normHolo, embedBase_normAnti,
          normHolo_anticomm_normAnti (Fin.castAdd 8 j) (Fin.natAdd 4 (Fin.natAdd 4 j)), neg_neg]
      have h_uy_uz : embedFiber uyF * embedBase uzB = -(embedBase uzB * embedFiber uyF) := by
        dsimp [uyF, uzB]; rw [embedFiber_normHolo, embedBase_normHolo]; exact normHolo_anticomm _ _
      have h_vy_uy : embedFiber vyF * embedFiber uyF = -embedFiber oyF := by
        rw [← map_mul, ← map_neg]; congr 1; exact normHolo_anticomm_normAnti j j
      have h_uy_vy : embedFiber uyF * embedFiber vyF = embedFiber oyF := by
        rw [← map_mul]; rfl
      have h_vy_vy : embedFiber vyF * embedFiber vyF = 0 := by
        rw [← map_mul, normAnti_sq_zero, map_zero]
      have h_uy_uy : embedFiber uyF * embedFiber uyF = 0 := by
        rw [← map_mul, normHolo_sq_zero, map_zero]
      have h_vx_uz : vxB * uzB = -(uzB * vxB) := normHolo_anticomm_normAnti _ _
      have t1 : (embedBase oxB * embedFiber 1 - embedBase uxB * embedFiber vyF +
            embedBase vxB * embedFiber uyF + embedBase 1 * embedFiber oyF) * 1 =
          embedBase 1 * embedFiber oyF +
            (embedBase oxB * embedFiber 1 - embedBase uxB * embedFiber vyF +
              embedBase vxB * embedFiber uyF) := by
        rw [mul_one]; abel
      have t2 : (embedBase oxB * embedFiber 1 - embedBase uxB * embedFiber vyF +
            embedBase vxB * embedFiber uyF + embedBase 1 * embedFiber oyF) *
            (-(embedBase vzB * embedFiber uyF) + embedBase uzB * embedFiber vyF) =
          -(embedBase (oxB * vzB) * embedFiber uyF) +
            embedBase (oxB * uzB) * embedFiber vyF +
            embedBase (orlovQ j) * embedFiber oyF := by
        rw [map_one, mul_one, map_one, one_mul]
        have s1 : embedBase oxB * (-(embedBase vzB * embedFiber uyF) +
              embedBase uzB * embedFiber vyF) =
            -(embedBase (oxB * vzB) * embedFiber uyF) +
              embedBase (oxB * uzB) * embedFiber vyF := by
          rw [mul_add, mul_neg, ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul]
        have s2 : (embedBase uxB * embedFiber vyF) *
              (-(embedBase vzB * embedFiber uyF) + embedBase uzB * embedFiber vyF) =
            -(embedBase (uxB * vzB) * embedFiber oyF) := by
          rw [mul_add, mul_neg,
            show (embedBase uxB * embedFiber vyF) * (embedBase vzB * embedFiber uyF) =
              embedBase uxB * ((embedFiber vyF * embedBase vzB) * embedFiber uyF) by
                simp [mul_assoc],
            h_vy_vz, neg_mul, mul_neg, neg_neg,
            show embedBase uxB * ((embedBase vzB * embedFiber vyF) * embedFiber uyF) =
              (embedBase uxB * embedBase vzB) * (embedFiber vyF * embedFiber uyF) by
                simp [mul_assoc],
            ← map_mul, h_vy_uy, mul_neg,
            show (embedBase uxB * embedFiber vyF) * (embedBase uzB * embedFiber vyF) =
              embedBase uxB * ((embedFiber vyF * embedBase uzB) * embedFiber vyF) by
                simp [mul_assoc],
            h_vy_uz, neg_mul, mul_assoc (embedBase uzB), h_vy_vy, mul_zero, neg_zero,
            mul_zero, add_zero]
        have s3 : (embedBase vxB * embedFiber uyF) *
              (-(embedBase vzB * embedFiber uyF) + embedBase uzB * embedFiber vyF) =
            embedBase (uzB * vxB) * embedFiber oyF := by
          rw [mul_add, mul_neg,
            show (embedBase vxB * embedFiber uyF) * (embedBase vzB * embedFiber uyF) =
              embedBase vxB * ((embedFiber uyF * embedBase vzB) * embedFiber uyF) by
                simp [mul_assoc],
            h_uy_vz, neg_mul, mul_assoc (embedBase vzB), h_uy_uy, mul_zero, neg_zero,
            mul_zero, neg_zero, zero_add,
            show (embedBase vxB * embedFiber uyF) * (embedBase uzB * embedFiber vyF) =
              embedBase vxB * ((embedFiber uyF * embedBase uzB) * embedFiber vyF) by
                simp [mul_assoc],
            h_uy_uz, neg_mul, mul_neg,
            show embedBase vxB * ((embedBase uzB * embedFiber uyF) * embedFiber vyF) =
              (embedBase vxB * embedBase uzB) * (embedFiber uyF * embedFiber vyF) by
                simp [mul_assoc],
            ← map_mul, h_vx_uz, map_neg, neg_mul, neg_neg, h_uy_vy]
        have s4 : embedFiber oyF * (-(embedBase vzB * embedFiber uyF) +
              embedBase uzB * embedFiber vyF) = 0 := by
          rw [mul_add, mul_neg, ← mul_assoc, ← mul_assoc, hc_oy (embedBase vzB),
            hc_oy (embedBase uzB), mul_assoc, mul_assoc, hoy_uy, hoy_vy,
            mul_zero, mul_zero, neg_zero, add_zero]
        rw [add_mul, add_mul, sub_mul, s1, s2, s3, s4, add_zero]
        unfold orlovQ
        change (-(embedBase (oxB * vzB) * embedFiber uyF) + embedBase (oxB * uzB) * embedFiber vyF -
            -(embedBase (uxB * vzB) * embedFiber oyF) +
            embedBase (uzB * vxB) * embedFiber oyF) =
          -(embedBase (oxB * vzB) * embedFiber uyF) + embedBase (oxB * uzB) * embedFiber vyF +
            embedBase (uxB * vzB + uzB * vxB) * embedFiber oyF
        rw [map_add, add_mul]
        abel
      have t3 : (embedBase oxB * embedFiber 1 - embedBase uxB * embedFiber vyF +
            embedBase vxB * embedFiber uyF + embedBase 1 * embedFiber oyF) *
            (embedBase ozB * embedFiber oyF) =
          embedBase (oxB * ozB) * embedFiber oyF := by
        rw [map_one, mul_one, map_one, one_mul, add_mul, add_mul, sub_mul]
        have u1 : embedBase oxB * (embedBase ozB * embedFiber oyF) =
            embedBase (oxB * ozB) * embedFiber oyF := by
          rw [← mul_assoc, ← map_mul]
        have u2 : (embedBase uxB * embedFiber vyF) * (embedBase ozB * embedFiber oyF) = 0 := by
          rw [show (embedBase uxB * embedFiber vyF) * (embedBase ozB * embedFiber oyF) =
            embedBase uxB * ((embedFiber vyF * embedBase ozB) * embedFiber oyF) by
              simp [mul_assoc],
            ← hc_oz (embedFiber vyF), mul_assoc (embedBase ozB), hvy_oy, mul_zero, mul_zero]
        have u3 : (embedBase vxB * embedFiber uyF) * (embedBase ozB * embedFiber oyF) = 0 := by
          rw [show (embedBase vxB * embedFiber uyF) * (embedBase ozB * embedFiber oyF) =
            embedBase vxB * ((embedFiber uyF * embedBase ozB) * embedFiber oyF) by
              simp [mul_assoc],
            ← hc_oz (embedFiber uyF), mul_assoc (embedBase ozB), huy_oy, mul_zero, mul_zero]
        have u4 : embedFiber oyF * (embedBase ozB * embedFiber oyF) = 0 := by
          rw [← mul_assoc, hc_oy (embedBase ozB), mul_assoc, hoy_sq, mul_zero]
        rw [u1, u2, u3, u4, sub_zero, add_zero, add_zero]
      rw [mul_sub, mul_sub, t1, t2, t3]
      dsimp [slotCheckPhi, orlovExpNegQ, rem, oxB, ozB]
      rw [map_sub, map_sub, sub_mul, sub_mul]
      abel
  · rw [coordExp_two_neg_triplePoincareSlot, hPull, hPj]
    refine ⟨0, (tripleFiberDegBound 1).zero_mem, ?_⟩
    rw [add_zero, mul_neg, map_one, mul_one, map_one, one_mul]
    have hc_oy : IsCentralDolbeault (embedFiber oyF) := by
      dsimp [oyF]; rw [embedFiber_normOmega]; exact isCentralDolbeault_normOmega _
    have hprod1 : (embedBase oxB - embedBase uxB * embedFiber vyF +
          embedBase vxB * embedFiber uyF + embedFiber oyF) * embedFiber oyF =
        embedBase oxB * embedFiber oyF := by
      rw [add_mul, add_mul, sub_mul, mul_assoc (embedBase uxB), hvy_oy, mul_zero,
        mul_assoc (embedBase vxB), huy_oy, mul_zero, hoy_sq, sub_zero, add_zero, add_zero]
    rw [hprod1, neg_mul]
    have hp1 : (embedBase oxB * embedFiber oyF) *
        (-(embedBase vzB * embedFiber uyF) + embedBase uzB * embedFiber vyF) = 0 := by
      rw [mul_add, mul_neg, mul_assoc (embedBase oxB), mul_assoc (embedBase oxB),
        ← mul_assoc (embedFiber oyF), ← mul_assoc (embedFiber oyF),
        hc_oy (embedBase vzB), hc_oy (embedBase uzB),
        mul_assoc (embedBase vzB), mul_assoc (embedBase uzB),
        hoy_uy, hoy_vy, mul_zero, mul_zero, mul_zero, neg_zero, mul_zero, add_zero]
    have hp2 : (embedBase oxB * embedFiber oyF) * (embedBase ozB * embedFiber oyF) = 0 := by
      rw [mul_assoc (embedBase oxB), ← mul_assoc (embedFiber oyF), hc_oy (embedBase ozB),
        mul_assoc (embedBase ozB), hoy_sq, mul_zero, mul_zero]
    rw [mul_sub, mul_sub, mul_one, hp1, hp2, sub_zero, sub_zero]
    dsimp [slotCheckPhi, oxB]; rw [map_neg, neg_mul]

private lemma expNeg_sum_triplePoincareSlot :
    coordExp 8 (-(∑ j : Fin 4, triplePoincareSlot j)) =
      coordExp 2 (-triplePoincareSlot 0) * coordExp 2 (-triplePoincareSlot 1) *
        coordExp 2 (-triplePoincareSlot 2) * coordExp 2 (-triplePoincareSlot 3) := by
  have hP_sum : -(∑ j : Fin 4, triplePoincareSlot j) =
      ((-triplePoincareSlot 0) + (-triplePoincareSlot 1)) +
        ((-triplePoincareSlot 2) + (-triplePoincareSlot 3)) := by
    rw [Fin.sum_univ_four]; abel
  have hcomm_negP : ∀ i j : Fin 4,
      (-triplePoincareSlot i) * (-triplePoincareSlot j) =
        (-triplePoincareSlot j) * (-triplePoincareSlot i) := fun i j =>
    isCentralDolbeault_neg (isCentralDolbeault_triplePoincareSlot i) _
  have hnil01 : ((-triplePoincareSlot 0) + (-triplePoincareSlot 1)) ^ 5 = 0 := by
    have hc : Commute (-triplePoincareSlot 0) (-triplePoincareSlot 1) := hcomm_negP 0 1
    rw [hc.add_pow 5]
    refine Finset.sum_eq_zero fun k hk => ?_
    have hk5 : k ≤ 5 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    by_cases hk3 : 3 ≤ k
    · have hsplit : k = 3 + (k - 3) := by omega
      rw [hsplit, pow_add, neg_triplePoincareSlot_pow_three 0, zero_mul, zero_mul, zero_mul]
    · have hsplit : 5 - k = 3 + (2 - k) := by omega
      rw [hsplit, pow_add, neg_triplePoincareSlot_pow_three 1, zero_mul, mul_zero, zero_mul]
  have hnil23 : ((-triplePoincareSlot 2) + (-triplePoincareSlot 3)) ^ 5 = 0 := by
    have hc : Commute (-triplePoincareSlot 2) (-triplePoincareSlot 3) := hcomm_negP 2 3
    rw [hc.add_pow 5]
    refine Finset.sum_eq_zero fun k hk => ?_
    have hk5 : k ≤ 5 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    by_cases hk3 : 3 ≤ k
    · have hsplit : k = 3 + (k - 3) := by omega
      rw [hsplit, pow_add, neg_triplePoincareSlot_pow_three 2, zero_mul, zero_mul, zero_mul]
    · have hsplit : 5 - k = 3 + (2 - k) := by omega
      rw [hsplit, pow_add, neg_triplePoincareSlot_pow_three 3, zero_mul, mul_zero, zero_mul]
  rw [hP_sum,
    coordExp_add_of_comm_nilpotent 8 4 4 (by decide) _ _
      (isCentralDolbeault_add
        (isCentralDolbeault_neg (isCentralDolbeault_triplePoincareSlot 0))
        (isCentralDolbeault_neg (isCentralDolbeault_triplePoincareSlot 1)) _)
      hnil01 hnil23,
    coordExp_add_of_comm_nilpotent 4 2 2 (by decide) _ _ (hcomm_negP 0 1)
      (neg_triplePoincareSlot_pow_three 0) (neg_triplePoincareSlot_pow_three 1),
    coordExp_add_of_comm_nilpotent 4 2 2 (by decide) _ _ (hcomm_negP 2 3)
      (neg_triplePoincareSlot_pow_three 2) (neg_triplePoincareSlot_pow_three 3),
    ← mul_assoc]

private lemma isCentral_coordExp_neg_triplePoincareSlot (j : Fin 4) :
    IsCentralDolbeault (coordExp 2 (-triplePoincareSlot j)) := by
  rw [coordExp_two_neg_triplePoincareSlot, embedBase_normOmega, embedFiber_normOmega]
  exact isCentralDolbeault_sub
    (isCentralDolbeault_sub (isCentralDolbeault_one 12)
      (isCentralDolbeault_triplePoincareSlot j))
    (isCentralDolbeault_mul
      (isCentralDolbeault_normOmega _) (isCentralDolbeault_normOmega _))

private def g₁Slot12 (j : Fin 4) (u : Fin 2) : DolbeaultCohomology ℂ 12 :=
  if u = 0 then 1 else triplePullXMinusY (normOmega 4 j)

private def g₂Slot12 (j : Fin 4) (u : Fin 2) : DolbeaultCohomology ℂ 12 :=
  if u = 0 then 1 else -embedFiber (normOmega 4 j)

private def slotIntegrand12 (j : Fin 4) (u w : Fin 2) : DolbeaultCohomology ℂ 12 :=
  (g₁Slot12 j u * g₂Slot12 j w) * coordExp 2 (-triplePoincareSlot j)

private def slotTopTerm12 (j : Fin 4) (u w : Fin 2) : DolbeaultCohomology ℂ 12 :=
  embedBase (slotCheckPhi j u w) * embedFiber (normOmega 4 j)

private lemma slotTopTerm12_mem (j : Fin 4) (u w : Fin 2) :
    slotTopTerm12 j u w ∈ tripleFiberDegBound 2 :=
  Submodule.subset_span ⟨slotCheckPhi j u w, normOmega 4 j,
    normOmega_mem_fiberDegBound_two j, rfl⟩

private lemma slotIntegrand12_decomp (j : Fin 4) (u w : Fin 2) :
    ∃ r ∈ tripleFiberDegBound 1,
      slotIntegrand12 j u w = slotTopTerm12 j u w + r :=
  slotIntegrand_decomp j u w

private lemma rem4_mem_degBound
    (S : ℕ → Submodule ℂ (DolbeaultCohomology ℂ 12))
    (hmono : ∀ {m₁ m₂ : ℕ}, m₁ ≤ m₂ → S m₁ ≤ S m₂)
    (hmul : ∀ {m₁ m₂ : ℕ} {x y : DolbeaultCohomology ℂ 12},
      x ∈ S m₁ → y ∈ S m₂ → x * y ∈ S (m₁ + m₂))
    (T0 T1 T2 T3 r0 r1 r2 r3 : DolbeaultCohomology ℂ 12)
    (hT0 : T0 ∈ S 2) (hT1 : T1 ∈ S 2) (hT2 : T2 ∈ S 2) (hT3 : T3 ∈ S 2)
    (hr0 : r0 ∈ S 1) (hr1 : r1 ∈ S 1) (hr2 : r2 ∈ S 1) (hr3 : r3 ∈ S 1) :
    (r0 * (T1 + r1) * (T2 + r2) * (T3 + r3) +
      T0 * r1 * (T2 + r2) * (T3 + r3) +
      T0 * T1 * r2 * (T3 + r3) +
      T0 * T1 * T2 * r3) ∈ S 7 := by
  have hS1 : T1 + r1 ∈ S 2 := (S 2).add_mem hT1 (hmono (by decide : 1 ≤ 2) hr1)
  have hS2 : T2 + r2 ∈ S 2 := (S 2).add_mem hT2 (hmono (by decide : 1 ≤ 2) hr2)
  have hS3 : T3 + r3 ∈ S 2 := (S 2).add_mem hT3 (hmono (by decide : 1 ≤ 2) hr3)
  have hm1 : r0 * (T1 + r1) * (T2 + r2) * (T3 + r3) ∈ S 7 := by
    have h7 : (7 : ℕ) = 1 + 2 + 2 + 2 := rfl; rw [h7]
    exact hmul (hmul (hmul hr0 hS1) hS2) hS3
  have hm2 : T0 * r1 * (T2 + r2) * (T3 + r3) ∈ S 7 := by
    have h7 : (7 : ℕ) = 2 + 1 + 2 + 2 := rfl; rw [h7]
    exact hmul (hmul (hmul hT0 hr1) hS2) hS3
  have hm3 : T0 * T1 * r2 * (T3 + r3) ∈ S 7 := by
    have h7 : (7 : ℕ) = 2 + 2 + 1 + 2 := rfl; rw [h7]
    exact hmul (hmul (hmul hT0 hT1) hr2) hS3
  have hm4 : T0 * T1 * T2 * r3 ∈ S 7 := by
    have h7 : (7 : ℕ) = 2 + 2 + 2 + 1 := rfl; rw [h7]
    exact hmul (hmul (hmul hT0 hT1) hT2) hr3
  exact (S 7).add_mem ((S 7).add_mem ((S 7).add_mem hm1 hm2) hm3) hm4

private lemma fourSlot_integrand_eval {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V]
    [IsScalarTower ℝ ℂ V] [FiniteDimensional ℝ V]
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L]
    {R : RiemannForm L} (M : PrincipalMarking R (Fin 4))
    (B : Module.Basis (Fin 4) ℂ V)
    (hB : ∀ i j : Fin 4, R.toSesq (B i) (B j) = if i = j then 1 else 0)
    (a0 a1 a2 a3 b0 b1 b2 b3 : Fin 2) :
    fiberIntegrateFourTorus L M
        (coordDolbeaultEquiv (prodLattice L (prodLattice L L)) (tripleTwelveBasis B)
          (((g₁Slot12 0 a0 * g₁Slot12 1 a1 * g₁Slot12 2 a2 * g₁Slot12 3 a3) *
            (g₂Slot12 0 b0 * g₂Slot12 1 b1 * g₂Slot12 2 b2 * g₂Slot12 3 b3)) *
            coordExp 8 (-(∑ j : Fin 4, triplePoincareSlot j)))) =
      coordDolbeaultEquiv (prodLattice L L) (prodEightBasis B)
        (slotCheckPhi 0 a0 b0 * slotCheckPhi 1 a1 b1 *
          slotCheckPhi 2 a2 b2 * slotCheckPhi 3 a3 b3) := by
  have hg₂_cent : ∀ (j : Fin 4) (u : Fin 2), IsCentralDolbeault (g₂Slot12 j u) := by
    intro j u; unfold g₂Slot12
    by_cases h : u = 0
    · rw [ite_eq_left h]; exact isCentralDolbeault_one 12
    · rw [ite_eq_right h, embedFiber_normOmega]
      exact isCentralDolbeault_neg (isCentralDolbeault_normOmega _)
  have hE_cent : ∀ j : Fin 4, IsCentralDolbeault (coordExp 2 (-triplePoincareSlot j)) :=
    isCentral_coordExp_neg_triplePoincareSlot
  have hrearr :
      ((g₁Slot12 0 a0 * g₁Slot12 1 a1 * g₁Slot12 2 a2 * g₁Slot12 3 a3) *
        (g₂Slot12 0 b0 * g₂Slot12 1 b1 * g₂Slot12 2 b2 * g₂Slot12 3 b3)) *
        coordExp 8 (-(∑ j : Fin 4, triplePoincareSlot j)) =
      slotIntegrand12 0 a0 b0 * slotIntegrand12 1 a1 b1 *
        slotIntegrand12 2 a2 b2 * slotIntegrand12 3 a3 b3 := by
    rw [expNeg_sum_triplePoincareSlot]
    unfold slotIntegrand12
    have hrearr_gen : ∀ {A : Type} [Ring A] (x0 x1 x2 x3 y0 y1 y2 y3 : A),
        (∀ z, y0 * z = z * y0) → (∀ z, y1 * z = z * y1) → (∀ z, y2 * z = z * y2) →
        (x0 * x1 * x2 * x3) * (y0 * y1 * y2 * y3) =
          (x0 * y0) * (x1 * y1) * (x2 * y2) * (x3 * y3) := by
      intro A _ x0 x1 x2 x3 y0 y1 y2 y3 c0 c1 c2
      calc (x0 * x1 * x2 * x3) * (y0 * y1 * y2 * y3)
          = x0 * ((x1 * x2 * x3) * y0) * (y1 * y2 * y3) := by simp only [mul_assoc]
        _ = (x0 * y0) * ((x1 * x2 * x3) * (y1 * y2 * y3)) := by
              rw [← c0 (x1 * x2 * x3)]; simp only [mul_assoc]
        _ = (x0 * y0) * (x1 * ((x2 * x3) * y1) * (y2 * y3)) := by simp only [mul_assoc]
        _ = (x0 * y0) * (x1 * y1) * ((x2 * x3) * (y2 * y3)) := by
              rw [← c1 (x2 * x3)]; simp only [mul_assoc]
        _ = (x0 * y0) * (x1 * y1) * (x2 * (x3 * y2) * y3) := by simp only [mul_assoc]
        _ = (x0 * y0) * (x1 * y1) * (x2 * y2) * (x3 * y3) := by
              rw [← c2 x3]; simp only [mul_assoc]
    rw [hrearr_gen (g₁Slot12 0 a0) (g₁Slot12 1 a1) (g₁Slot12 2 a2) (g₁Slot12 3 a3)
          (g₂Slot12 0 b0) (g₂Slot12 1 b1) (g₂Slot12 2 b2) (g₂Slot12 3 b3)
          (hg₂_cent 0 b0) (hg₂_cent 1 b1) (hg₂_cent 2 b2),
        hrearr_gen (g₁Slot12 0 a0 * g₂Slot12 0 b0)
          (g₁Slot12 1 a1 * g₂Slot12 1 b1)
          (g₁Slot12 2 a2 * g₂Slot12 2 b2)
          (g₁Slot12 3 a3 * g₂Slot12 3 b3)
          (coordExp 2 (-triplePoincareSlot 0)) (coordExp 2 (-triplePoincareSlot 1))
          (coordExp 2 (-triplePoincareSlot 2)) (coordExp 2 (-triplePoincareSlot 3))
          (hE_cent 0) (hE_cent 1) (hE_cent 2)]
  rw [hrearr]
  obtain ⟨r0, hr0, hS0⟩ := slotIntegrand12_decomp 0 a0 b0
  obtain ⟨r1, hr1, hS1⟩ := slotIntegrand12_decomp 1 a1 b1
  obtain ⟨r2, hr2, hS2⟩ := slotIntegrand12_decomp 2 a2 b2
  obtain ⟨r3, hr3, hS3⟩ := slotIntegrand12_decomp 3 a3 b3
  rw [hS0, hS1, hS2, hS3]
  have hsplit_gen : ∀ {A : Type} [Ring A] (t0 t1 t2 t3 u0 u1 u2 u3 : A),
      (t0 + u0) * (t1 + u1) * (t2 + u2) * (t3 + u3) =
        t0 * t1 * t2 * t3 +
          (u0 * (t1 + u1) * (t2 + u2) * (t3 + u3) +
            t0 * u1 * (t2 + u2) * (t3 + u3) +
            t0 * t1 * u2 * (t3 + u3) +
            t0 * t1 * t2 * u3) := by
    intro A _ t0 t1 t2 t3 u0 u1 u2 u3
    simp only [add_mul, mul_add, mul_assoc]
    abel
  have hrem_mem := rem4_mem_degBound tripleFiberDegBound
    (fun h => tripleFiberDegBound_mono h) (fun hx hy => tripleFiberDegBound_mul hx hy)
    (slotTopTerm12 0 a0 b0) (slotTopTerm12 1 a1 b1)
    (slotTopTerm12 2 a2 b2) (slotTopTerm12 3 a3 b3)
    r0 r1 r2 r3
    (slotTopTerm12_mem 0 a0 b0) (slotTopTerm12_mem 1 a1 b1)
    (slotTopTerm12_mem 2 a2 b2) (slotTopTerm12_mem 3 a3 b3)
    hr0 hr1 hr2 hr3
  rw [hsplit_gen (slotTopTerm12 0 a0 b0) (slotTopTerm12 1 a1 b1)
        (slotTopTerm12 2 a2 b2) (slotTopTerm12 3 a3 b3) r0 r1 r2 r3,
    LinearEquiv.map_add, LinearMap.map_add,
    fiberIntegrateFourTorus_eq_zero_of_tripleFiberDegBound L M B hB (by decide) hrem_mem,
    add_zero]
  have hT_prod :
      slotTopTerm12 0 a0 b0 * slotTopTerm12 1 a1 b1 *
        slotTopTerm12 2 a2 b2 * slotTopTerm12 3 a3 b3 =
      embedBase (slotCheckPhi 0 a0 b0 * slotCheckPhi 1 a1 b1 *
        slotCheckPhi 2 a2 b2 * slotCheckPhi 3 a3 b3) *
      embedFiber (normOmega 4 0 * normOmega 4 1 * normOmega 4 2 * normOmega 4 3) := by
    unfold slotTopTerm12
    have hc1 := isCentralDolbeault_embedBase_slotCheckPhi 1 a1 b1
    have hc2 := isCentralDolbeault_embedBase_slotCheckPhi 2 a2 b2
    have hc3 := isCentralDolbeault_embedBase_slotCheckPhi 3 a3 b3
    simp only [map_mul]
    have hrearr_left : ∀ {A : Type} [Ring A] (x0 x1 x2 x3 y0 y1 y2 y3 : A),
        (∀ z, x1 * z = z * x1) → (∀ z, x2 * z = z * x2) → (∀ z, x3 * z = z * x3) →
        (x0 * y0) * (x1 * y1) * (x2 * y2) * (x3 * y3) =
          (x0 * x1 * x2 * x3) * (y0 * y1 * y2 * y3) := by
      intro A _ x0 x1 x2 x3 y0 y1 y2 y3 c1 c2 c3
      calc (x0 * y0) * (x1 * y1) * (x2 * y2) * (x3 * y3)
          = x0 * (y0 * x1) * y1 * (x2 * y2) * (x3 * y3) := by simp only [mul_assoc]
        _ = (x0 * x1) * (y0 * y1) * (x2 * y2) * (x3 * y3) := by
              rw [← c1 y0]; simp only [mul_assoc]
        _ = (x0 * x1) * ((y0 * y1) * x2) * y2 * (x3 * y3) := by simp only [mul_assoc]
        _ = (x0 * x1 * x2) * (y0 * y1 * y2) * (x3 * y3) := by
              rw [← c2 (y0 * y1)]; simp only [mul_assoc]
        _ = (x0 * x1 * x2) * ((y0 * y1 * y2) * x3) * y3 := by simp only [mul_assoc]
        _ = (x0 * x1 * x2 * x3) * (y0 * y1 * y2 * y3) := by
              rw [← c3 (y0 * y1 * y2)]; simp only [mul_assoc]
    exact hrearr_left _ _ _ _ _ _ _ _ hc1 hc2 hc3
  rw [hT_prod, fiberIntegrateFourTorus_embedBase_mul_embedFiber L M B hB,
    topFiberEval_prod_normOmega L B, ← LinearEquiv.map_smul, one_smul]

private lemma coordPullback_pXMinusY {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    (B : Module.Basis (Fin 4) ℂ V) :
    coordPullback (tripleTwelveBasis B) B
      ((ContinuousLinearMap.fst ℂ V V).comp (ContinuousLinearMap.snd ℂ V (V × V)) -
        ContinuousLinearMap.fst ℂ V (V × V)) =
      triplePullXMinusY := by
  let B₃ := tripleTwelveBasis B
  let pXMinusY : V × (V × V) →L[ℂ] V :=
    (ContinuousLinearMap.fst ℂ V V).comp (ContinuousLinearMap.snd ℂ V (V × V)) -
      ContinuousLinearMap.fst ℂ V (V × V)
  unfold coordPullback triplePullXMinusY
  have hlin : coordCotangentPullback B₃ B pXMinusY = triplePullXMinusYCotangent := by
    apply LinearMap.ext; intro p
    have hendo : ∀ (j : Fin 4) (k : Fin 12),
        endoMatrix B₃ B pXMinusY j k =
          if h1 : k.val < 4 then (if j = ⟨k.val, h1⟩ then -1 else 0)
          else if h2 : k.val < 8 then (if j = ⟨k.val - 4, by omega⟩ then 1 else 0)
          else 0 := by
      intro j k
      unfold endoMatrix
      by_cases h1 : k.val < 4
      · rw [dite_eq_left h1]
        let j0 : Fin 4 := ⟨k.val, h1⟩
        have hk : k = Fin.castAdd 8 j0 := by ext; rfl
        have hkB : B₃ k = (B j0, (0, 0)) := by
          rw [hk]; exact tripleTwelveBasis_y B j0
        change B.repr (pXMinusY (B₃ k)) j = if j = j0 then -1 else 0
        rw [hkB]
        change B.repr ((0 : V) - B j0) j = _
        rw [zero_sub, map_neg, B.repr_self, Finsupp.neg_apply, Finsupp.single_apply]
        by_cases hjj : j0 = j
        · subst hjj; simp
        · have hjj' : j ≠ j0 := Ne.symm hjj
          simp [hjj, hjj']
      · rw [dite_eq_right h1]
        by_cases h2 : k.val < 8
        · rw [dite_eq_left h2]
          let j0 : Fin 4 := ⟨k.val - 4, by omega⟩
          have hk : k = Fin.natAdd 4 (Fin.castAdd 4 j0) := by
            ext; simp only [Fin.val_natAdd, Fin.val_castAdd]; dsimp [j0]; omega
          have hkB : B₃ k = (0, (B j0, 0)) := by
            rw [hk]; exact tripleTwelveBasis_x B j0
          change B.repr (pXMinusY (B₃ k)) j = if j = j0 then 1 else 0
          rw [hkB]
          change B.repr (B j0 - 0) j = _
          rw [sub_zero, B.repr_self, Finsupp.single_apply]
          by_cases hjj : j0 = j
          · subst hjj; simp
          · have hjj' : j ≠ j0 := Ne.symm hjj
            simp [hjj, hjj']
        · rw [dite_eq_right h2]
          let j0 : Fin 4 := ⟨k.val - 8, by omega⟩
          have hk : k = Fin.natAdd 4 (Fin.natAdd 4 j0) := by
            ext; simp only [Fin.val_natAdd]; dsimp [j0]; omega
          have hkB : B₃ k = (0, (0, B j0)) := by
            rw [hk]; exact tripleTwelveBasis_z B j0
          rw [hkB]
          change B.repr ((0 : V) - 0) j = 0
          simp
    ext k <;> dsimp [coordCotangentPullback, triplePullXMinusYCotangent] <;> simp_rw [hendo]
    · by_cases h1 : k.val < 4
      · simp [h1]
      · by_cases h2 : k.val < 8 <;> simp [h1, h2]
    · by_cases h1 : k.val < 4
      · simp only [h1, ↓reduceDIte]
        rw [Finset.sum_eq_single ⟨k.val, h1⟩]
        · simp
        · intro j _ hjk; simp [hjk]
        · intro h; exact absurd (Finset.mem_univ _) h
      · by_cases h2 : k.val < 8
        · simp only [h1, h2, ↓reduceDIte]
          rw [Finset.sum_eq_single ⟨k.val - 4, by omega⟩]
          · simp
          · intro j _ hjk; simp [hjk]
          · intro h; exact absurd (Finset.mem_univ _) h
        · simp [h1, h2]
  rw [hlin]

private lemma coordPullback_pY {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    (B : Module.Basis (Fin 4) ℂ V) :
    coordPullback (tripleTwelveBasis B) B (ContinuousLinearMap.fst ℂ V (V × V)) = embedFiber := by
  let B₃ := tripleTwelveBasis B
  let pY : V × (V × V) →L[ℂ] V := ContinuousLinearMap.fst ℂ V (V × V)
  unfold coordPullback embedFiber
  have hlin : coordCotangentPullback B₃ B pY = embedFiberCotangent := by
    apply LinearMap.ext; intro p
    have hendo : ∀ (j : Fin 4) (k : Fin 12),
        endoMatrix B₃ B pY j k =
          if h1 : k.val < 4 then (if j = ⟨k.val, h1⟩ then 1 else 0) else 0 := by
      intro j k
      unfold endoMatrix
      by_cases h1 : k.val < 4
      · rw [dite_eq_left h1]
        let j0 : Fin 4 := ⟨k.val, h1⟩
        have hk : k = Fin.castAdd 8 j0 := by ext; rfl
        have hkB : B₃ k = (B j0, (0, 0)) := by
          rw [hk]; exact tripleTwelveBasis_y B j0
        change B.repr (pY (B₃ k)) j = if j = j0 then 1 else 0
        rw [hkB]
        change B.repr (B j0) j = _
        rw [B.repr_self, Finsupp.single_apply]
        by_cases hjj : j0 = j
        · subst hjj; simp
        · have hjj' : j ≠ j0 := Ne.symm hjj
          simp [hjj, hjj']
      · rw [dite_eq_right h1]
        have hp0 : pY (B₃ k) = 0 := by
          by_cases h2 : k.val < 8
          · let j0 : Fin 4 := ⟨k.val - 4, by omega⟩
            have hk : k = Fin.natAdd 4 (Fin.castAdd 4 j0) := by
              ext; simp only [Fin.val_natAdd, Fin.val_castAdd]; dsimp [j0]; omega
            have hkB : B₃ k = (0, (B j0, 0)) := by
              rw [hk]; exact tripleTwelveBasis_x B j0
            rw [hkB]; rfl
          · let j0 : Fin 4 := ⟨k.val - 8, by omega⟩
            have hk : k = Fin.natAdd 4 (Fin.natAdd 4 j0) := by
              ext; simp only [Fin.val_natAdd]; dsimp [j0]; omega
            have hkB : B₃ k = (0, (0, B j0)) := by
              rw [hk]; exact tripleTwelveBasis_z B j0
            rw [hkB]; rfl
        rw [hp0, map_zero, Finsupp.zero_apply]
    ext k <;> dsimp [coordCotangentPullback, embedFiberCotangent] <;> simp_rw [hendo]
    · by_cases h1 : k.val < 4 <;> simp [h1]
    · by_cases h1 : k.val < 4
      · simp only [h1, ↓reduceDIte]
        rw [Finset.sum_eq_single ⟨k.val, h1⟩]
        · simp
        · intro j _ hjk; simp [hjk]
        · intro h; exact absurd (Finset.mem_univ _) h
      · simp [h1]
  rw [hlin]

private def secPlaneGen (q : ℚ) (j0 j1 : Fin 4) (u : Fin 2) : DolbeaultCohomology ℂ 4 :=
  if u = 0 then 1 - (q : ℂ) • (normOmega 4 j0 * normOmega 4 j1)
  else normOmega 4 j0 + normOmega 4 j1

private def secPlaneCoeff (q : ℚ) : Fin 2 → Fin 2 × Fin 2 → ℂ
  | 0, (0, 0) => 1
  | 0, (0, 1) => 0
  | 0, (1, 0) => 0
  | 0, (1, 1) => -(q : ℂ)
  | 1, (0, 0) => 0
  | 1, (0, 1) => 1
  | 1, (1, 0) => 1
  | 1, (1, 1) => 0

private lemma secPlaneGen_pull_exp (q : ℚ) (j0 j1 : Fin 4) (u : Fin 2) :
    triplePullXMinusY (secPlaneGen q j0 j1 u) =
      ∑ s : Fin 2 × Fin 2, secPlaneCoeff q u s • (g₁Slot12 j0 s.1 * g₁Slot12 j1 s.2) := by
  rw [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  fin_cases u <;> dsimp [secPlaneGen, secPlaneCoeff, g₁Slot12] <;>
    simp only [map_sub, map_add, map_mul, map_one, AlgHom.map_smul_of_tower,
      one_mul, mul_one, zero_smul, one_smul, neg_smul, zero_add, add_zero] <;> abel

private lemma secPlaneGen_fiber_exp (q : ℚ) (j0 j1 : Fin 4) (u : Fin 2) :
    ((-1 : ℂ) ^ u.val) • embedFiber (secPlaneGen q j0 j1 u) =
      ∑ s : Fin 2 × Fin 2, secPlaneCoeff q u s • (g₂Slot12 j0 s.1 * g₂Slot12 j1 s.2) := by
  rw [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  fin_cases u <;> dsimp [secPlaneGen, secPlaneCoeff, g₂Slot12] <;>
    simp only [pow_zero, pow_one, map_sub, map_add, map_mul, map_one,
      AlgHom.map_smul_of_tower, neg_mul, mul_neg, neg_neg,
      one_mul, mul_one, zero_smul, one_smul, neg_smul, zero_add, add_zero] <;> abel

private lemma orlovPlaneP_exp (q : ℚ) (j0 j1 : Fin 4) (u w : Fin 2) :
    orlovPlaneP q j0 j1 u w =
      ∑ s : Fin 2 × Fin 2, ∑ s' : Fin 2 × Fin 2,
        (secPlaneCoeff q u s * secPlaneCoeff q w s') •
          (slotCheckPhi j0 s.1 s'.1 * slotCheckPhi j1 s.2 s'.2) := by
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two]
  fin_cases u <;> fin_cases w <;> dsimp [orlovPlaneP, secPlaneCoeff] <;>
    simp only [zero_mul, mul_zero, one_mul, mul_one, neg_mul, mul_neg, neg_neg,
      zero_smul, one_smul, neg_smul, add_zero, zero_add]
  · rw [show (q : ℂ) * (q : ℂ) = (q : ℂ) ^ 2 by ring]; abel
  · rw [smul_add]; abel
  · rw [smul_add]; abel
  · abel

private lemma plane_integrand_eval {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V]
    [IsScalarTower ℝ ℂ V] [FiniteDimensional ℝ V]
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L]
    {R : RiemannForm L} (M : PrincipalMarking R (Fin 4))
    (B : Module.Basis (Fin 4) ℂ V)
    (hB : ∀ i j : Fin 4, R.toSesq (B i) (B j) = if i = j then 1 else 0)
    (q : ℚ) (a b c d : Fin 2) :
    ((-1 : ℂ) ^ c.val * (-1 : ℂ) ^ d.val) •
      fiberIntegrateFourTorus L M
        (coordDolbeaultEquiv (prodLattice L (prodLattice L L)) (tripleTwelveBasis B)
          (triplePullXMinusY (secPlaneGen q 0 1 a * secPlaneGen q 2 3 b) *
            embedFiber (secPlaneGen q 0 1 c * secPlaneGen q 2 3 d) *
            coordExp 8 (-∑ j : Fin 4, triplePoincareSlot j))) =
      coordDolbeaultEquiv (prodLattice L L) (prodEightBasis B)
        (orlovPlaneP q 0 1 a c * orlovPlaneP q 2 3 b d) := by
  rw [← LinearMap.map_smul, ← LinearEquiv.map_smul]
  have hpull_split_gen : ∀ {A : Type} [Ring A] [Algebra ℂ A]
      (u v : ℂ) (x₁ x₂ y₁ y₂ z : A),
      (u * v) • ((x₁ * x₂) * (y₁ * y₂) * z) =
        ((x₁ * x₂) * ((u • y₁) * (v • y₂))) * z := by
    intro A _ _ u v x₁ x₂ y₁ y₂ z
    rw [mul_smul, smul_mul_assoc, mul_smul_comm, smul_mul_assoc]
    congr 1
    rw [mul_smul_comm v y₁ y₂, mul_smul_comm v (x₁ * x₂) (y₁ * y₂), smul_mul_assoc]
  have hpull_split :
      ((-1 : ℂ) ^ c.val * (-1 : ℂ) ^ d.val) •
        (triplePullXMinusY (secPlaneGen q 0 1 a * secPlaneGen q 2 3 b) *
          embedFiber (secPlaneGen q 0 1 c * secPlaneGen q 2 3 d) *
          coordExp 8 (-∑ j : Fin 4, triplePoincareSlot j)) =
      ((triplePullXMinusY (secPlaneGen q 0 1 a) * triplePullXMinusY (secPlaneGen q 2 3 b)) *
        (((-1 : ℂ) ^ c.val • embedFiber (secPlaneGen q 0 1 c)) *
          ((-1 : ℂ) ^ d.val • embedFiber (secPlaneGen q 2 3 d)))) *
        coordExp 8 (-∑ j : Fin 4, triplePoincareSlot j) := by
    rw [map_mul, map_mul]
    exact hpull_split_gen _ _ _ _ _ _ _
  rw [hpull_split,
    secPlaneGen_pull_exp q 0 1 a, secPlaneGen_pull_exp q 2 3 b,
    secPlaneGen_fiber_exp q 0 1 c, secPlaneGen_fiber_exp q 2 3 d,
    orlovPlaneP_exp q 0 1 a c, orlovPlaneP_exp q 2 3 b d]
  have hsum4_gen : ∀ {A : Type} [Ring A] [Algebra ℂ A]
      (f₁ f₂ g₁ g₂ : Fin 2 × Fin 2 → ℂ) (X₁ X₂ Y₁ Y₂ : Fin 2 × Fin 2 → A) (Z : A),
      ((∑ s₁, f₁ s₁ • X₁ s₁) * (∑ s₂, f₂ s₂ • X₂ s₂) *
        ((∑ s₁', g₁ s₁' • Y₁ s₁') * (∑ s₂', g₂ s₂' • Y₂ s₂'))) * Z =
      ∑ s₁, ∑ s₁', ∑ s₂, ∑ s₂',
        ((f₁ s₁ * g₁ s₁') * (f₂ s₂ * g₂ s₂')) •
          (((X₁ s₁ * X₂ s₂) * (Y₁ s₁' * Y₂ s₂')) * Z) := by
    intro A _ _ f₁ f₂ g₁ g₂ X₁ X₂ Y₁ Y₂ Z
    trans (∑ s₁, ∑ s₂, ∑ s₁', ∑ s₂',
        ((f₁ s₁ * g₁ s₁') * (f₂ s₂ * g₂ s₂')) •
          (((X₁ s₁ * X₂ s₂) * (Y₁ s₁' * Y₂ s₂')) * Z))
    · rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun s₁ _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun s₂ _ => ?_
      rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun s₁' _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun s₂' _ => ?_
      simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
      congr 1; ring
    · refine Finset.sum_congr rfl fun s₁ _ => ?_
      exact Finset.sum_comm
  have hsum4_rhs : ∀ {A : Type} [Ring A] [Algebra ℂ A]
      (h₁ h₂ : Fin 2 × Fin 2 → Fin 2 × Fin 2 → ℂ)
      (P₁ P₂ : Fin 2 × Fin 2 → Fin 2 × Fin 2 → A),
      (∑ s₁, ∑ s₁', h₁ s₁ s₁' • P₁ s₁ s₁') * (∑ s₂, ∑ s₂', h₂ s₂ s₂' • P₂ s₂ s₂') =
      ∑ s₁, ∑ s₁', ∑ s₂, ∑ s₂',
        (h₁ s₁ s₁' * h₂ s₂ s₂') • (P₁ s₁ s₁' * P₂ s₂ s₂') := by
    intro A _ _ h₁ h₂ P₁ P₂
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun s₁ _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun s₁' _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s₂ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s₂' _ => ?_
    rw [smul_mul_assoc, mul_smul_comm, smul_smul]
  rw [hsum4_gen, hsum4_rhs]
  rw [map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun s₁ _ => ?_
  rw [map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun s₁' _ => ?_
  rw [map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun s₂ _ => ?_
  rw [map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun s₂' _ => ?_
  rw [LinearEquiv.map_smul, LinearMap.map_smul, LinearEquiv.map_smul]
  congr 1
  have hassoc4 : ∀ {A : Type} [Semigroup A] (x0 x1 x2 x3 : A),
      (x0 * x1) * (x2 * x3) = x0 * x1 * x2 * x3 :=
    fun x0 x1 x2 x3 => (mul_assoc (x0 * x1) x2 x3).symm
  rw [hassoc4 (g₁Slot12 0 s₁.1) (g₁Slot12 1 s₁.2) (g₁Slot12 2 s₂.1) (g₁Slot12 3 s₂.2),
    hassoc4 (g₂Slot12 0 s₁'.1) (g₂Slot12 1 s₁'.2) (g₂Slot12 2 s₂'.1) (g₂Slot12 3 s₂'.2),
    hassoc4 (slotCheckPhi 0 s₁.1 s₁'.1) (slotCheckPhi 1 s₁.2 s₁'.2)
      (slotCheckPhi 2 s₂.1 s₂'.1) (slotCheckPhi 3 s₂.2 s₂'.2)]
  exact fourSlot_integrand_eval L M B hB s₁.1 s₁.2 s₂.1 s₂.2 s₁'.1 s₁'.2 s₂'.1 s₂'.2

/-- **Exact coordinate paired Orlov transform theorem (`markmanCheckPhi_secant_coord`)**:
in any `R.toSesq`-orthonormal RM-eigenbasis `B`, `markmanCheckPhi` sends `(γ(v₁), γ(v₂))` to
`coordDolbeaultEquiv (prodLattice L L) (prodEightBasis B) (checkPhiSecantCoord t q v₁ v₂)`. -/
theorem markmanCheckPhi_secant_coord {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V]
    [IsScalarTower ℝ ℂ V] [FiniteDimensional ℝ V]
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L]
    {R : RiemannForm L} (M : PrincipalMarking R (Fin 4))
    (t : ℕ) (Φ : V →L[ℂ] V) (q : ℚ)
    (hRM : IsPolarizedRealMult L R t Φ)
    (B : Module.Basis (Fin 4) ℂ V)
    (hB : ∀ i j : Fin 4, R.toSesq (B i) (B j) = if i = j then 1 else 0)
    (hEig : ∀ i : Fin 4,
      Φ (B i) = (if i.val < 2 then (Real.sqrt (t : ℝ) : ℂ) else -(Real.sqrt (t : ℝ) : ℂ)) • B i)
    (v₁ v₂ : Fin 4 → ℝ) :
    markmanCheckPhi L M
        (markmanSecantClass L R t Φ q v₁) (markmanSecantClass L R t Φ q v₂) =
      coordDolbeaultEquiv (prodLattice L L) (prodEightBasis B)
        (checkPhiSecantCoord t q v₁ v₂) := by
  let Λ₃ := prodLattice L (prodLattice L L)
  let B₃ := tripleTwelveBasis B
  let v₂' : Fin 4 → ℝ := ![v₂ 0, -v₂ 1, v₂ 2, -v₂ 3]
  unfold markmanCheckPhi
  rw [mukaiDualInvolution_markmanSecantClass,
    markmanSecantClass_coord L R t Φ q hRM B hB hEig v₁,
    markmanSecantClass_coord L R t Φ q hRM B hB hEig v₂']
  unfold orlovCohomologicalFM
  dsimp only
  let pXMinusY : V × (V × V) →L[ℂ] V :=
    (ContinuousLinearMap.fst ℂ V V).comp (ContinuousLinearMap.snd ℂ V (V × V)) -
      ContinuousLinearMap.fst ℂ V (V × V)
  let pY : V × (V × V) →L[ℂ] V := ContinuousLinearMap.fst ℂ V (V × V)
  rw [torusTotalDolbeaultPullback_coord Λ₃ L B₃ B (by decide) pXMinusY,
    torusTotalDolbeaultPullback_coord Λ₃ L B₃ B (by decide) pY,
    coordPullback_pXMinusY B, coordPullback_pY B,
    poincareDolbeaultOnTriple_coord L R B hB,
    ← map_neg (coordDolbeaultEquiv Λ₃ B₃),
    ← coordDolbeaultEquiv_exp Λ₃ B₃ 8,
    ← coordDolbeaultEquiv_mul Λ₃ B₃,
    ← coordDolbeaultEquiv_mul Λ₃ B₃]
  have hsec_sum : ∀ w : Fin 4 → ℝ,
      secantCoordClass t q w =
        ∑ a : Fin 2, ∑ b : Fin 2,
          secCMat t q w a b • (secPlaneGen q 0 1 a * secPlaneGen q 2 3 b) := by
    intro w
    rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    dsimp [secCMat, secPlaneGen, secantCoordClass, secAPlus, secAMinus,
      secOmegaPlus, secOmegaMinus, secPiPlus, secPiMinus]
    abel
  have hv₂'_mat : ∀ c d : Fin 2,
      secCMat t q v₂' c d =
        ((-1 : ℂ) ^ c.val * (-1 : ℂ) ^ d.val) * secCMat t q v₂ c d := by
    intro c d
    have hv0 : v₂' 0 = v₂ 0 := rfl
    have hv1 : v₂' 1 = -v₂ 1 := rfl
    have hv2 : v₂' 2 = v₂ 2 := rfl
    have hv3 : v₂' 3 = -v₂ 3 := rfl
    fin_cases c <;> fin_cases d <;>
      dsimp [secCMat, secC00, secC01, secC10, secC11] <;>
      simp only [hv0, hv1, hv2, hv3] <;>
      push_cast <;> ring
  have hsum2_gen : ∀ {A : Type} [Ring A] [Algebra ℂ A]
      (f g : Fin 2 → Fin 2 → ℂ) (X Y : Fin 2 → Fin 2 → A) (Z : A),
      (∑ a : Fin 2, ∑ b : Fin 2, f a b • X a b) *
        (∑ c : Fin 2, ∑ d : Fin 2, g c d • Y c d) * Z =
      ∑ a : Fin 2, ∑ b : Fin 2, ∑ c : Fin 2, ∑ d : Fin 2,
        (f a b * g c d) • (X a b * Y c d * Z) := by
    intro A _ _ f g X Y Z
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [smul_mul_assoc, mul_smul_comm, smul_smul, smul_mul_assoc]
  rw [hsec_sum v₁, hsec_sum v₂']
  simp only [map_sum, AlgHom.map_smul_of_tower]
  rw [hsum2_gen (secCMat t q v₁) (secCMat t q v₂')]
  unfold checkPhiSecantCoord
  simp only [map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  refine Finset.sum_congr rfl fun b _ => ?_
  refine Finset.sum_congr rfl fun c _ => ?_
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [LinearEquiv.map_smul, LinearMap.map_smul, LinearEquiv.map_smul, hv₂'_mat c d]
  have hsc : secCMat t q v₁ a b * (((-1 : ℂ) ^ c.val * (-1 : ℂ) ^ d.val) * secCMat t q v₂ c d) =
      (secCMat t q v₁ a b * secCMat t q v₂ c d) * ((-1 : ℂ) ^ c.val * (-1 : ℂ) ^ d.val) := by
    ring
  rw [hsc, ← smul_smul]
  congr 1
  exact plane_integrand_eval L M B hB q a b c d

end OrlovCheckPhiSecantCoord

end
end TruthMines.Results.MarkmanWeilSecantHochschild
