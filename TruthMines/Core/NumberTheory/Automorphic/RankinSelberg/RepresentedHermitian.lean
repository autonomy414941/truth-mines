/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Global.HilbertContragredient
public import TruthMines.Core.NumberTheory.Automorphic.RankinSelberg.Positivity

/-! # Hermitian unramified Rankin–Selberg coefficients from actual representations

The second factor is independently specified by the native Satake predicate
of the genuine global Hilbert contragredient, not by a list of supplied
complex-conjugate roots. This is a local/unramified coefficient theorem;
it does not assume or establish the global analytic continuation or pole. -/

@[expose] public noncomputable section
set_option autoImplicit false

namespace TruthMines.Core.NumberTheory.Automorphic.RankinSelberg

open Spherical TruthMines.Core.NumberTheory.Arith
open scoped TruthMines.Core.NumberTheory.Automorphic.Spherical ComplexOrder

variable {K : Type*} [Field K] [NumberField K]

/-- Tensoring the first parameter with the actual second contragredient
parameter gives precisely the Hermitian eigenvalue multiset. -/
theorem represented_tensor_eigenProducts {n m : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E]
    {ρ : AdelicGL (n+1) K →* (E →L[ℂ] E)} (hu : ∀ g, (ρ g).adjoint = ρ g⁻¹)
    {v : FinPlace K} (a : SatakeParameter m) {b d : SatakeParameter (n+1)}
    (hb : IsAdelicSatakeParameter ρ v b) (hd : IsAdelicSatakeParameter (hilbertContragredient ρ) v d) :
    (a.tensor d).complexEigenvalues = eigenProducts a.complexEigenvalues b.complexEigenvalues := by
  have h : d = b.conj := ((adelicSatake_iff_local _ _ _).mp hd).unique
    ((adelicSatake_iff_local _ _ _).mp (hb.hilbertContragredient hu))
  rw [h, SatakeParameter.complexEigenvalues_tensor_conj]

/-- All prime-power coefficient matrices are positive semidefinite for
a finite family of genuine unitary adelic representations of possibly
different ranks, paired with their independently labelled Hilbert duals. -/
theorem represented_contragredient_localMatrix_posSemidef
    {ι : Type*} [Fintype ι] {n : ι → ℕ} {E : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℂ (E i)] [∀ i, CompleteSpace (E i)]
    (ρ : ∀ i, AdelicGL (n i+1) K →* (E i →L[ℂ] E i))
    (hu : ∀ i g, (ρ i g).adjoint = ρ i g⁻¹) (v : FinPlace K)
    (a d : ∀ i, SatakeParameter (n i+1))
    (ha : ∀ i, IsAdelicSatakeParameter (ρ i) v (a i))
    (hd : ∀ i, IsAdelicSatakeParameter (hilbertContragredient (ρ i)) v (d i))
    (k : ℕ) :
    Matrix.PosSemidef (fun i j => PowerSeries.coeff k
      ((((a i).tensor (d j)).complexEigenvalues.map geometric).prod)) := by
  have h : (fun i j => PowerSeries.coeff k ((((a i).tensor (d j)).complexEigenvalues.map geometric).prod)) =
      localMatrix (fun i => (a i).complexEigenvalues) k := by
    funext i j
    unfold localMatrix eulerSeries
    rw [represented_tensor_eigenProducts (hu j) (a i) (ha j) (hd j)]
  rw [h]
  exact localMatrix_posSemidef _ _

end TruthMines.Core.NumberTheory.Automorphic.RankinSelberg
