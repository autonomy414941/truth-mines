-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.GL4BeyondEndoscopy.QuarticRationalShell4
public import TruthMines.Results.GL4BeyondEndoscopy.QuarticYunResidue4
public import TruthMines.Results.GL4BeyondEndoscopy.IdelicClassVolume4
public import TruthMines.Results.GL4BeyondEndoscopy.RepresentativeIndependence4

/-! # Global exact centralizer volume and finite orbital factorization -/

@[expose] public noncomputable section
set_option autoImplicit false

open Matrix Polynomial NumberField
open scoped Classical Matrix Polynomial BigOperators
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Arith.Local
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Results.HigherRankBeyondEndoscopy

namespace TruthMines.Results.GL4BeyondEndoscopy

section General
variable (P : ℤ[X]) [Fact (Irreducible (P.map (algebraMap ℤ ℚ)))]
variable [NumberField (monogenicRationalAlgebra4 P)]
variable (hP : P.Monic)

theorem globalYunNumeratorAtOne4 :
    HasProd (fun v : FinPlace ℚ => (localOrderEulerNumerator4 P v hP).eval 1)
      ((globalYunIndex4 P hP : ℂ)*globalYunConductorCorrection4 P hP 1) := by
  have he := globalYunConductorCorrection4_functional P hP 0
  norm_num at he
  have hh := globalYunConductorCorrection4_hasProd P hP 0
  simpa only [localYunVariable4,neg_zero,Complex.cpow_zero,he] using hh

variable (γ : Matrix.GeneralLinearGroup (Fin 4) ℚ)
variable (hγ : γ.val.charpoly=P.map (algebraMap ℤ ℚ))

/-- The frozen actual idelic shell volume agrees with the exact class
number residue of its actual characteristic field. -/
theorem quarticCentralizerVolume4 :
    centralizerTamagawaVolume4 γ (localOrbitalIrreducible4 P γ hγ) =
      Real.sqrt |(NumberField.discr (monogenicRationalAlgebra4 P):ℝ)| *
      dedekindZeta_residue (monogenicRationalAlgebra4 P) := by
  let V (q : {Q : ℚ[X] // Irreducible Q}) : ℝ :=
    let Q := q.val
    let : Fact (Irreducible Q) := ⟨q.property⟩
    let : CharZero (AdjoinRoot Q) := ⟨fun m n h => by
      apply Nat.cast_injective (R := ℚ)
      apply RingHom.injective (algebraMap ℚ (AdjoinRoot Q))
      simpa only [map_natCast] using h⟩
    let : FiniteDimensional ℚ (AdjoinRoot Q) := (AdjoinRoot.powerBasis q.property.ne_zero).finite
    let : NumberField (AdjoinRoot Q) := {}
    ((Idele.classSlice (AdjoinRoot Q))
      {t : Idele (AdjoinRoot Q) | Idele.moduleCharacter t ∈ Set.Icc (1:ℝ) (Real.exp 1)}).toReal
  change V ⟨γ.val.charpoly,localOrbitalIrreducible4 P γ hγ⟩=_
  rw [show (⟨γ.val.charpoly,localOrbitalIrreducible4 P γ hγ⟩ : {Q : ℚ[X] // Irreducible Q}) =
    ⟨P.map (algebraMap ℤ ℚ),Fact.out⟩ from Subtype.ext hγ]
  exact ideleClassShell_volume_eq_dedekindResidue (monogenicRationalAlgebra4 P)

def quarticShellWeight4 (p : ℕ) (hp : p.Prime) (k : ℕ) : ℂ :=
  ((((residueCardSqrt (ratPlaceOfPrime p hp))⁻¹ : ℂˣ)^(3*k) : ℂ))

include hγ in
theorem globalFiniteOrbitalFactor4 (p : ℕ) (hp : p.Prime) (k : ℕ)
    (hd : ∀ v : FinPlace ℚ, v.ord (Matrix.GeneralLinearGroup.det (embedFinitePlaceGL4 v γ))=
      if v=ratPlaceOfPrime p hp then (k:ℤ) else 0) :
    ∏' v : FinPlace ℚ, padicOrbitalIntegral4 v γ (beLocalTestFunction4 p hp k v) =
      quarticShellWeight4 p hp k*
        ((globalYunIndex4 P hP:ℂ)*globalYunConductorCorrection4 P hP 1) := by
  have hw := hasProd_pi_single (ratPlaceOfPrime p hp) (quarticShellWeight4 p hp k)
  have hprod := hw.mul (globalYunNumeratorAtOne4 P hP)
  rw [←hprod.tprod_eq]
  apply tprod_congr
  intro v
  rw [beLocalOrbitalFactor4 v γ P hP hγ p hp k,hd v]
  by_cases hv : v=ratPlaceOfPrime p hp
  · subst v
    simp [quarticShellWeight4,Pi.mulSingle]
  · simp [hv,Pi.mulSingle]

end General

/-- The arithmetic normalization and the real dilation have precisely
the same factor. -/
theorem quarticShellWeight4_dilation (p : ℕ) (hp : p.Prime) (k : ℕ) :
    quarticShellWeight4 p hp k = ((((p:ℝ)^(-(k:ℝ)/4))^6 : ℝ):ℂ) := by
  have hpR : (0:ℝ)<p := by exact_mod_cast hp.pos
  unfold quarticShellWeight4
  change ((Real.sqrt ((ratPlaceOfPrime p hp).asIdeal.absNorm : ℝ):ℂ)⁻¹)^(3*k)=_
  rw [ratPlaceOfPrime_absNorm4,←Complex.ofReal_inv,←Complex.ofReal_pow]
  congr 1
  rw [Real.sqrt_eq_rpow,←Real.rpow_neg hpR.le,←Real.rpow_mul_natCast hpR.le,
    ←Real.rpow_mul_natCast hpR.le]
  congr 1
  push_cast
  ring

end TruthMines.Results.GL4BeyondEndoscopy
