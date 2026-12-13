import Mathlib.Analysis.Normed.Module.FiniteDimension
import TruthMines.QuadraticKreissPowerBounds.Defs
import TruthMines.QuadraticKreissPowerBounds.FirstPower

/-!
# Definitions for Higher-Power and Cubic Kreiss Bounds

Core definitions and structural properties for:
- the arbitrary-norm Kreiss multiplier `normKreissMultiplier E` (`C_{‖·‖}(E)`) on any complex
  normed space `E`,
- the three-dimensional Euclidean Kreiss multiplier `euclideanKreissMultiplier3` (`C_2(3)`) and
  fixed-`K` envelope `euclideanFixedKEnvelope3`,
- the cubic-annihilation predicate `IsAnnihilatedByCubic` and its linear-factor characterization
  over `ℂ` via `LinearMap.charpoly`.
-/

set_option autoImplicit false

open scoped BigOperators ENNReal
open TruthMines.QuadraticKreissPowerBounds

namespace TruthMines.CubicKreissPowerBounds

section Definitions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The operator-norm Kreiss multiplier `C_{‖·‖}(E) = sup_{𝒦(A) < ∞} M(A) / 𝒦(A)` on a complex
normed space `E`. -/
noncomputable def normKreissMultiplier (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] :
    ℝ≥0∞ :=
  ⨆ (A : E →L[ℂ] E) (_ : kreissConstant A ≠ ⊤), powerSup A / kreissConstant A

/-- The three-dimensional Euclidean Kreiss multiplier `C_2(3)`. -/
noncomputable def euclideanKreissMultiplier3 : ℝ≥0∞ :=
  normKreissMultiplier (EuclideanSpace ℂ (Fin 3))

/-- The fixed-`K` three-dimensional Euclidean Kreiss power envelope `P_2(3, K)`. -/
noncomputable def euclideanFixedKEnvelope3 (K : ℝ) : ℝ≥0∞ :=
  ⨆ (A : EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3))
    (_ : kreissConstant A ≤ ENNReal.ofReal K), powerSup A

/-- An operator `A : E →L[ℂ] E` is annihilated by a cubic polynomial if there exists a nonzero
complex polynomial `p` of degree at most `3` such that `p(A) = 0`. -/
def IsAnnihilatedByCubic (A : E →L[ℂ] E) : Prop :=
  ∃ p : Polynomial ℂ, p ≠ 0 ∧ p.natDegree ≤ 3 ∧ Polynomial.aeval A p = 0

end Definitions

section BasicProperties

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- Linearly isometric complex normed spaces have identical Kreiss multipliers. -/
theorem normKreissMultiplier_congr_isometry (U : E ≃ₗᵢ[ℂ] F) :
    normKreissMultiplier E = normKreissMultiplier F := by
  apply le_antisymm
  · refine iSup_le fun A => iSup_le fun hfin => ?_
    let B : F →L[ℂ] F := TruthMines.Core.conjIsometry U A
    have hKB : kreissConstant B = kreissConstant A := kreissConstant_conjIsometry U A
    have hPB : powerSup B = powerSup A := powerSup_conjIsometry U A
    have hfinB : kreissConstant B ≠ ⊤ := by rwa [hKB]
    rw [← hKB, ← hPB]
    exact le_iSup₂ (f := fun (T : F →L[ℂ] F) (_ : kreissConstant T ≠ ⊤) =>
      powerSup T / kreissConstant T) B hfinB
  · refine iSup_le fun B => iSup_le fun hfinB => ?_
    let A : E →L[ℂ] E := TruthMines.Core.conjIsometry U.symm B
    have hKA : kreissConstant A = kreissConstant B := kreissConstant_conjIsometry U.symm B
    have hPA : powerSup A = powerSup B := powerSup_conjIsometry U.symm B
    have hfinA : kreissConstant A ≠ ⊤ := by rwa [hKA]
    rw [← hKA, ← hPA]
    exact le_iSup₂ (f := fun (T : E →L[ℂ] E) (_ : kreissConstant T ≠ ⊤) =>
      powerSup T / kreissConstant T) A hfinA

/-- Every operator annihilated by a quadratic polynomial is annihilated by a cubic polynomial. -/
theorem IsAnnihilatedByQuadratic.isAnnihilatedByCubic {A : E →L[ℂ] E}
    (h : IsAnnihilatedByQuadratic A) : IsAnnihilatedByCubic A := by
  rcases h with ⟨p, hp0, hdeg, hAp⟩
  exact ⟨p, hp0, hdeg.trans (by norm_num), hAp⟩

/-- Helper factoring any nonzero complex polynomial of degree `3` into three monic linear factors
times a nonzero leading scalar. -/
private theorem exists_cubic_factorization_poly {p : Polynomial ℂ}
    (hp0 : p ≠ 0) (h3 : p.natDegree = 3) :
    ∃ (r₀ a b c : ℂ), r₀ ≠ 0 ∧
      p = Polynomial.C r₀ *
        ((Polynomial.X - Polynomial.C a) * (Polynomial.X - Polynomial.C b) *
          (Polynomial.X - Polynomial.C c)) := by
  have hdeg1 : p.degree ≠ 0 := by
    rw [Polynomial.degree_eq_natDegree hp0, h3]; simp
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_root p hdeg1
  obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.2 ha
  have hq0 : q ≠ 0 := fun h0 => hp0 (by rw [hq, h0, mul_zero])
  have hqdeg : q.natDegree = 2 := by
    have := Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero a) hq0
    rw [← hq, h3, Polynomial.natDegree_X_sub_C] at this
    omega
  have hdeg2 : q.degree ≠ 0 := by
    rw [Polynomial.degree_eq_natDegree hq0, hqdeg]; simp
  obtain ⟨b, hb⟩ := IsAlgClosed.exists_root q hdeg2
  obtain ⟨r, hr⟩ := Polynomial.dvd_iff_isRoot.2 hb
  have hr0 : r ≠ 0 := fun h0 => hq0 (by rw [hr, h0, mul_zero])
  have hrdeg : r.natDegree = 1 := by
    have := Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero b) hr0
    rw [← hr, hqdeg, Polynomial.natDegree_X_sub_C] at this
    omega
  have hdeg3 : r.degree ≠ 0 := by
    rw [Polynomial.degree_eq_natDegree hr0, hrdeg]; simp
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_root r hdeg3
  obtain ⟨s, hs⟩ := Polynomial.dvd_iff_isRoot.2 hc
  have hs0 : s ≠ 0 := fun h0 => hr0 (by rw [hs, h0, mul_zero])
  have hsdeg : s.natDegree = 0 := by
    have := Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero c) hs0
    rw [← hs, hrdeg, Polynomial.natDegree_X_sub_C] at this
    omega
  let r₀ : ℂ := s.coeff 0
  have hsC : s = Polynomial.C r₀ := Polynomial.eq_C_of_natDegree_eq_zero hsdeg
  have hr₀_ne : r₀ ≠ 0 := fun h0 => hs0 (by rw [hsC, h0, map_zero])
  refine ⟨r₀, a, b, c, hr₀_ne, ?_⟩
  rw [hq, hr, hs, hsC]
  ring

/-- Over `ℂ`, being annihilated by a nonzero polynomial of degree at most `3` is equivalent to
`(A - a • 1) * (A - b • 1) * (A - c • 1) = 0` for some `a, b, c : ℂ`. -/
theorem isAnnihilatedByCubic_iff_exists_roots (A : E →L[ℂ] E) :
    IsAnnihilatedByCubic A ↔
      ∃ a b c : ℂ, (A - a • 1) * (A - b • 1) * (A - c • 1) = 0 := by
  constructor
  · rintro ⟨p, hp0, hdeg, hAp⟩
    by_cases hle2 : p.natDegree ≤ 2
    · obtain ⟨a, b, hab⟩ := (isAnnihilatedByQuadratic_iff_exists_roots A).mp ⟨p, hp0, hle2, hAp⟩
      exact ⟨a, b, 0, by rw [hab, zero_mul]⟩
    · have h3 : p.natDegree = 3 := by omega
      obtain ⟨r₀, a, b, c, hr₀, hfac⟩ := exists_cubic_factorization_poly hp0 h3
      rw [hfac, map_mul, map_mul, map_mul, Polynomial.aeval_C, map_sub, map_sub, map_sub,
        Polynomial.aeval_X, Polynomial.aeval_C, Polynomial.aeval_C, Polynomial.aeval_C,
        Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
        Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
        smul_mul_assoc, one_mul] at hAp
      have h0 : (A - a • 1) * (A - b • 1) * (A - c • 1) = 0 := by
        have := congrArg (r₀⁻¹ • ·) hAp
        simpa [smul_smul, inv_mul_cancel₀ hr₀] using this
      exact ⟨a, b, c, h0⟩
  · rintro ⟨a, b, c, h⟩
    let p : Polynomial ℂ :=
      (Polynomial.X - Polynomial.C a) * (Polynomial.X - Polynomial.C b) *
        (Polynomial.X - Polynomial.C c)
    refine ⟨p, ?_, ?_, ?_⟩
    · exact mul_ne_zero
        (mul_ne_zero (Polynomial.X_sub_C_ne_zero a) (Polynomial.X_sub_C_ne_zero b))
        (Polynomial.X_sub_C_ne_zero c)
    · dsimp only [p]
      have h1 := Polynomial.natDegree_mul_le
        (p := (Polynomial.X - Polynomial.C a) * (Polynomial.X - Polynomial.C b))
        (q := Polynomial.X - Polynomial.C c)
      have h2 := Polynomial.natDegree_mul_le
        (p := Polynomial.X - Polynomial.C a)
        (q := Polynomial.X - Polynomial.C b)
      simp only [Polynomial.natDegree_X_sub_C] at h1 h2
      omega
    · dsimp only [p]
      simp only [map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C,
        Algebra.algebraMap_eq_smul_one]
      exact h

/-- Every continuous linear operator on a complex normed space of dimension at most `3` is
annihilated by a nonzero polynomial of degree at most `3` (its characteristic polynomial). -/
theorem isAnnihilatedByCubic_of_finrank_le_three [FiniteDimensional ℂ E]
    (hdim : Module.finrank ℂ E ≤ 3) (A : E →L[ℂ] E) :
    IsAnnihilatedByCubic A := by
  let p : Polynomial ℂ := LinearMap.charpoly A.toLinearMap
  refine ⟨p, (LinearMap.charpoly_monic A.toLinearMap).ne_zero, ?_, ?_⟩
  · rw [LinearMap.charpoly_natDegree]
    exact hdim
  · have hch := LinearMap.aeval_self_charpoly A.toLinearMap
    let coeHom : (E →L[ℂ] E) →ₐ[ℂ] (E →ₗ[ℂ] E) :=
      { toFun := ContinuousLinearMap.toLinearMap
        map_one' := rfl
        map_mul' := fun _ _ => rfl
        map_zero' := rfl
        map_add' := fun _ _ => rfl
        commutes' := fun _ => rfl }
    have hcoe : coeHom (Polynomial.aeval A p) = 0 := by
      rw [← Polynomial.aeval_algHom_apply]
      exact hch
    ext x
    exact congrArg (fun (L : E →ₗ[ℂ] E) => L x) hcoe

end BasicProperties

end TruthMines.CubicKreissPowerBounds
