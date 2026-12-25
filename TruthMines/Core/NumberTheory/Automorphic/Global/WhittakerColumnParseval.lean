/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Global.WhittakerNonzeroFrequency
public import TruthMines.Core.NumberTheory.Automorphic.Global.MirabolicCosets

/-! # Mixed Parseval across every column of the global Whittaker expansion

The zero frequency is removed by genuine cuspidality. Nonzero frequencies
are identified with rational mirabolic cosets, using a common rational
representative for both functions in the pairing.
-/
@[expose] public noncomputable section
set_option autoImplicit false

open Matrix MeasureTheory NumberField Set
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Automorphic.Whittaker
open TruthMines.Core.NumberTheory.Automorphic.GodementJacquet.AdelicPoisson
open TruthMines.Core.MeasureTheory.InverseCoset
open scoped Classical
namespace TruthMines.Core.NumberTheory.Automorphic.Global

variable {n r : ℕ} {K : Type*} [Field K] [NumberField K]

/-- Genuine compact-column Fourier pairing without any assumed coefficient
summability or differentiability. -/
theorem columnFourier_parseval (hrn : r<n) {φ ψ : AdelicGL n K→ℂ}
    (hφc : Continuous φ) (hψc : Continuous ψ)
    (hφ : IsLeftRationalGLInvariant φ) (hψ : IsLeftRationalGLInvariant ψ)
    (g : AdelicGL n K) :
    Summable (fun a : Fin r→K=>‖columnFourier hrn φ g a‖*‖columnFourier hrn ψ g a‖) ∧
    HasSum (fun a : Fin r→K=>columnFourier hrn φ g a*starRingEnd ℂ (columnFourier hrn ψ g a))
      (∫ x in Set.pi Set.univ (fun _ : Fin r=>(exists_compact_exact_adele_domain K).choose),
        columnSlice hrn φ g x*starRingEnd ℂ (columnSlice hrn ψ g x) ∂dxVec (Fin r) K) := by
  let s := (exists_compact_exact_adele_domain K).choose
  obtain ⟨hs,_,hu⟩ := (exists_compact_exact_adele_domain K).choose_spec
  have hs' : IsAddFundamentalDomain (Adele.principal K) s (Adele.dx K) :=
    .mk' hs.nullMeasurableSet hu
  exact vecFourier_parseval hs hu (adele_dx_domain_eq_one hs')
    (columnSlice hrn φ g) (columnSlice hrn ψ g)
    (continuous_columnSlice hrn hφc g) (continuous_columnSlice hrn hψc g)
    (columnSlice_periodic hrn hφ g) (columnSlice_periodic hrn hψ g)

/-- One full stage of the all-rank Whittaker Parseval expansion: the
integral on the compact rational column quotient is the absolutely
convergent sum over the actual rational mirabolic cosets. The first
function is cuspidal; the second need only be continuous and rationally
left invariant. The same representative occurs in both factors. -/
theorem columnWhittakerPeriod_mirabolic_parseval (hrn : r+1<n)
    {φ ψ : AdelicGL n K→ℂ}
    (hφ : IsCuspidalAutomorphicFunction φ) (hψc : Continuous ψ)
    (hψ : IsLeftRationalGLInvariant ψ) (g : AdelicGL n K) :
    let Q := Gn (r+1) K ⧸ mirabolicSubgroup (r+1) K
    let w (f : AdelicGL n K→ℂ) (c : Q) :=
      columnWhittakerPeriod (r+1) f (columnRationalMover hrn c.out⁻¹*g)
    Summable (fun c : Q=>‖w φ c‖*‖w ψ c‖) ∧
    (∫ x in Set.pi Set.univ (fun _ : Fin (r+1)=>(exists_compact_exact_adele_domain K).choose),
      columnSlice hrn φ g x*starRingEnd ℂ (columnSlice hrn ψ g x) ∂dxVec (Fin (r+1)) K) =
      ∑' c : Q,w φ c*starRingEnd ℂ (w ψ c) := by
  let Q := Gn (r+1) K ⧸ mirabolicSubgroup (r+1) K
  let e := mirabolicCosetEquivNonzeroRow r K
  let i : Q→Fin (r+1)→K := fun c=>(e c).val
  have hi : Function.Injective i := Subtype.val_injective.comp e.injective
  have hlast : columnLast (r+1) (by omega)=Fin.last r := by
    apply Fin.ext
    simp [columnLast]
  have hrow (c : Q) (j : Fin (r+1)) : c.out⁻¹ (columnLast (r+1) (by omega)) j = i c j := by
    rw [hlast]
    rfl
  have hmove {f : AdelicGL n K→ℂ} (hc : Continuous f) (hf : IsLeftRationalGLInvariant f)
      (c : Q) :
      columnFourier hrn f g (i c)=
        columnWhittakerPeriod (r+1) f (columnRationalMover hrn c.out⁻¹*g) :=
    columnFourier_eq_mover hrn (by omega) hc hf g (i c) c.out⁻¹ (hrow c)
  obtain ⟨hs,hp⟩ := columnFourier_parseval hrn hφ.continuous hψc hφ.left_invariant hψ g
  let t (a : Fin (r+1)→K) := columnFourier hrn φ g a*starRingEnd ℂ (columnFourier hrn ψ g a)
  have ht0 : t 0=0 := by
    dsimp [t]
    rw [columnFourier_zero hrn (by omega) hφ g,zero_mul]
  have hsupp : Function.support t ⊆ range i := by
    intro a ha
    have ha0 : a≠0 := fun he=>ha (he ▸ ht0)
    refine ⟨e.symm ⟨a,ha0⟩,?_⟩
    simp [i]
  constructor
  · have h := hs.comp_injective hi
    simpa only [Function.comp_def,hmove hφ.continuous hφ.left_invariant,hmove hψc hψ] using h
  · calc
      _ = ∑' a,t a := hp.tsum_eq.symm
      _ = ∑' c : Q,t (i c) := by
        rw [←tsum_subtype_eq_of_support_subset hsupp]
        exact ((Equiv.ofInjective i hi).tsum_eq (fun x=>t x.val)).symm
      _ = _ := tsum_congr fun c=>by
        dsimp [t]
        rw [hmove hφ.continuous hφ.left_invariant,hmove hψc hψ]

end TruthMines.Core.NumberTheory.Automorphic.Global
end
