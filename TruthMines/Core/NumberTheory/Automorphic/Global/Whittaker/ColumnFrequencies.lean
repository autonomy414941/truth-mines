/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Global.Whittaker.ColumnMove
public import TruthMines.Core.NumberTheory.Automorphic.GodementJacquet.AdelicPoisson.FourierHilbert
public import TruthMines.Core.NumberTheory.Automorphic.Global.CuspidalSpectrum.VectorAverage
import TruthMines.Core.NumberTheory.Automorphic.Global.ConstantTerm.BlockQuotient

/-!
# The Fourier coefficients in a single exact adelic column quotient

The variable-coefficient and zero-coefficient identities are kept on one
normalized compact quotient throughout.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace TruthMines.Core.NumberTheory.Automorphic.Global

open Matrix _root_.MeasureTheory NumberField Set
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Automorphic.GodementJacquet.AdelicPoisson

variable {n r : ℕ} {K : Type*} [Field K] [NumberField K]

/-- A partial Whittaker period viewed as a function of its removed additive
column. -/
def columnSlice (hrn : r < n) (φ : AdelicGL n K → ℂ) (g : AdelicGL n K) :
    (Fin r → Adele K) → ℂ :=
  fun x => columnWhittakerPeriod (r + 1) φ ((columnVector hrn x).val * g)

theorem continuous_columnSlice (hrn : r < n) {φ : AdelicGL n K → ℂ}
    (hφ : Continuous φ) (g : AdelicGL n K) : Continuous (columnSlice hrn φ g) := by
  let p := afterColumns n (r + 1)
  obtain ⟨C, hC, hDC⟩ := PatternUnipotent.fundamentalDomain_subset_compact (K := K) p
  have hD := PatternUnipotent.adelicHaar_fundamentalDomain_eq_one p
    (PatternUnipotent.isFundamentalDomain_fundamentalDomain p K)
  have hcolumn : Continuous (fun x : Fin r → Adele K => (columnVector hrn x).val * g) :=
    (continuous_subtype_val.comp (columnVectorHomeomorph hrn).continuous).mul continuous_const
  have hphase : Continuous (fun u : p.grp (Adele K) =>
      ((afterColumnsPhase n (r + 1) K u)⁻¹ : ℂˣ).val) :=
    Units.continuous_val.comp (continuous_radicalGenericCharacter p _).inv
  have hDmeas := PatternUnipotent.measurableSet_fundamentalDomain p K
  have hDfin := hD.trans_lt ENNReal.one_lt_top
  have hDreal : (PatternUnipotent.adelicHaar p K).real (PatternUnipotent.fundamentalDomain p K) = 1 := by
    rw [measureReal_def, hD, ENNReal.toReal_one]
  exact continuous_setIntegral_of_compact_superset hDmeas hDfin hDreal hC hDC
    ((hφ.comp (continuous_subtype_val.comp continuous_fst |>.mul (hcolumn.comp continuous_snd))).mul
      (hphase.comp continuous_fst))

/-- Rational translation in the removed column is a special case of
leading rational mirabolic invariance. -/
theorem columnWhittakerPeriod_left_rationalColumn (hrn : r < n)
    {φ : AdelicGL n K → ℂ} (hφ : IsLeftRationalGLInvariant φ) (b : Fin r → K)
    (g : AdelicGL n K) :
    columnWhittakerPeriod (r + 1) φ
      ((columnVector hrn ((algebraMap K (Adele K)) ∘ b)).val * g) =
    columnWhittakerPeriod (r + 1) φ g := by
  let h := Nat.succ_le_of_lt hrn
  let u := columnVector (Nat.lt_succ_self r) b
  let q : mirabolicSubgroup (r + 1) K :=
    ⟨u.val, N_le_mirabolicSubgroup (r + 1) K
      (singleColumn_le_full (r + 1) r K u.property)⟩
  have hq : rationalGL n K (leadingBlockGL h q.val) =
      (columnVector hrn ((algebraMap K (Adele K)) ∘ b)).val := by
    change Gn.map (algebraMap K (Adele K))
      (leadingBlockGL h (columnVector (Nat.lt_succ_self r) b).val) = _
    rw [leadingBlockGL_columnVector hrn b, columnVector_map]
  rw [← hq, columnWhittakerPeriod_left_leading_mirabolic r h q hφ]

/-- The actual column slice descends to the quotient by the rational
diagonal vector lattice. -/
theorem columnSlice_periodic (hrn : r < n) {φ : AdelicGL n K → ℂ}
    (hφ : IsLeftRationalGLInvariant φ) (g : AdelicGL n K)
    (q : principalVec (Fin r) K) (x : Fin r → Adele K) :
    columnSlice hrn φ g (q +ᵥ x) = columnSlice hrn φ g x := by
  let z (j : Fin r) : Adele.principal K := ⟨q.val j, mem_principalVec.mp q.property j⟩
  let b (j : Fin r) : K := (Adele.principalEquiv K).symm (z j)
  have hb : (algebraMap K (Adele K)) ∘ b = q.val := by
    funext j
    exact congrArg (fun a : Adele.principal K => a.val)
      ((Adele.principalEquiv K).apply_symm_apply (z j))
  change columnWhittakerPeriod (r + 1) φ ((columnVector hrn (q.val + x)).val * g) = _
  rw [columnVector_add]
  change columnWhittakerPeriod (r + 1) φ (((columnVector hrn q.val).val *
    (columnVector hrn x).val) * g) = columnWhittakerPeriod (r + 1) φ ((columnVector hrn x).val * g)
  rw [mul_assoc, ← hb, columnWhittakerPeriod_left_rationalColumn hrn hφ]

/-- The normalized Fourier coefficient at a rational row. -/
def columnFourier (hrn : r < n) (φ : AdelicGL n K → ℂ) (g : AdelicGL n K)
    (a : Fin r → K) : ℂ :=
  ∫ x in normalizedVectorDomain (Fin r) K,
    columnSlice hrn φ g x * vecChar (Fin r) K (-a) x ∂dxVec (Fin r) K

theorem columnFourier_zero (hrn : r < n) (hr : 1 ≤ r) {φ : AdelicGL n K → ℂ}
    (hφ : IsCuspidalAutomorphicFunction φ) (g : AdelicGL n K) :
    columnFourier hrn φ g 0 = 0 := by
  have hz (x : Fin r → Adele K) : vecChar (Fin r) K (-(0 : Fin r → K)) x = 1 := by
    simp [vecChar_zero]
  unfold columnFourier
  simp only [hz, mul_one]
  let f := fun y : (singleColumn n r).grp (Adele K) =>
    columnWhittakerPeriod (r + 1) φ (y.val * g)
  change (∫ x in normalizedVectorDomain (Fin r) K,
    f (columnVector hrn x) ∂dxVec (Fin r) K) = 0
  unfold normalizedVectorDomain dxVec
  rw [← setIntegral_columnVector hrn _ f]
  exact columnWhittakerPeriod_zero_column r hr hrn hφ g

end TruthMines.Core.NumberTheory.Automorphic.Global
