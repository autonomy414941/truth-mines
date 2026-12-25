/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Global.Whittaker.NonzeroFrequency
public import TruthMines.Core.NumberTheory.Automorphic.Global.Whittaker.MirabolicCosets

/-! # Mixed Parseval across every column of the global Whittaker expansion

The zero frequency is removed by genuine cuspidality. Nonzero frequencies
are identified with rational mirabolic cosets, using a common rational
representative for both functions in the pairing.
-/
@[expose] public noncomputable section
set_option autoImplicit false

open Matrix _root_.MeasureTheory NumberField Set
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
      (∫ x in normalizedVectorDomain (Fin r) K,
        columnSlice hrn φ g x*starRingEnd ℂ (columnSlice hrn ψ g x) ∂dxVec (Fin r) K) := by
  exact vecFourier_parseval normalizedVectorDomain_fundamental normalizedVectorDomain_measure
    (columnSlice hrn φ g) (columnSlice hrn ψ g)
    (continuous_columnSlice hrn hφc g) (continuous_columnSlice hrn hψc g)
    (columnSlice_periodic hrn hφ g) (columnSlice_periodic hrn hψ g)

/-- The coefficient indexed by the actual nonzero row of a rational
mirabolic coset is the translated partial Whittaker period. -/
theorem columnFourier_eq_mirabolicCoset (hrn : r+1<n)
    {f : AdelicGL n K→ℂ} (hc : Continuous f) (hf : IsLeftRationalGLInvariant f)
    (g : AdelicGL n K) (c : Gn (r+1) K ⧸ mirabolicSubgroup (r+1) K) :
    columnFourier hrn f g (mirabolicCosetEquivNonzeroRow r K c).val =
      columnWhittakerPeriod (r+1) f (columnRationalMover hrn c.out⁻¹*g) := by
  have hl : columnLast (r+1) (by omega)=Fin.last r := by
    apply Fin.ext
    simp [columnLast]
  have hrow : (mirabolicCosetEquivNonzeroRow r K c).val=lastMatrixRow c.out⁻¹ := by
    simpa only [inverseCoset_out_inv] using mirabolicCosetEquivNonzeroRow_apply c.out⁻¹
  apply columnFourier_eq_mover hrn (by omega) hc hf
  intro j
  rw [hl,hrow]
  rfl

/-- Independence from the rational mirabolic coset representative. -/
theorem columnWhittakerPeriod_left_mirabolic_coset (hrn : r+1<n)
    {f : AdelicGL n K→ℂ} (hf : IsLeftRationalGLInvariant f)
    (g : AdelicGL n K) (p : mirabolicSubgroup (r+1) K) (γ : Gn (r+1) K) :
    columnWhittakerPeriod (r+1) f (columnRationalMover hrn (p.val*γ)*g) =
    columnWhittakerPeriod (r+1) f (columnRationalMover hrn γ*g) := by
  have hm : columnRationalMover hrn (p.val*γ)=
      columnRationalMover hrn p.val*columnRationalMover hrn γ := by
    simp only [columnRationalMover,map_mul,Subgroup.coe_mul]
  have hp : columnRationalMover hrn p.val =
      rationalGL n K (leadingBlockGL (Nat.le_of_lt hrn) p.val) := by
    simp only [columnRationalMover,mirabolicLevi_val_eq_leadingBlock,leadingBlockGL_trans]
  rw [hm,hp,mul_assoc]
  exact columnWhittakerPeriod_left_leading_mirabolic r (Nat.le_of_lt hrn) p hf _

/-- The value at a rational mirabolic coset equals the value computed
using any of its genuine rational representatives. -/
theorem columnWhittakerPeriod_mirabolicCoset_eval (hrn : r+1<n)
    {f : AdelicGL n K→ℂ} (hf : IsLeftRationalGLInvariant f)
    (g : AdelicGL n K) (γ : Gn (r+1) K) :
    columnWhittakerPeriod (r+1) f
      (columnRationalMover hrn (inverseCoset (mirabolicSubgroup (r+1) K) γ).out⁻¹*g) =
    columnWhittakerPeriod (r+1) f (columnRationalMover hrn γ*g) := by
  obtain ⟨p,hp⟩ := (inverseCoset_eq_iff (mirabolicSubgroup (r+1) K) γ
    (inverseCoset (mirabolicSubgroup (r+1) K) γ).out⁻¹).mp
      (inverseCoset_out_inv _ _).symm
  rw [hp,columnWhittakerPeriod_left_mirabolic_coset hrn hf]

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
    (∫ x in normalizedVectorDomain (Fin (r+1)) K,
      columnSlice hrn φ g x*starRingEnd ℂ (columnSlice hrn ψ g x) ∂dxVec (Fin (r+1)) K) =
      ∑' c : Q,w φ c*starRingEnd ℂ (w ψ c) := by
  let Q := Gn (r+1) K ⧸ mirabolicSubgroup (r+1) K
  let e := mirabolicCosetEquivNonzeroRow r K
  let i : Q→Fin (r+1)→K := fun c=>(e c).val
  have hi : Function.Injective i := Subtype.val_injective.comp e.injective
  have hmove {f : AdelicGL n K→ℂ} (hc : Continuous f) (hf : IsLeftRationalGLInvariant f)
      (c : Q) :
      columnFourier hrn f g (i c)=
        columnWhittakerPeriod (r+1) f (columnRationalMover hrn c.out⁻¹*g) :=
    columnFourier_eq_mirabolicCoset hrn hc hf g c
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

/-- The same full Parseval stage on the actual single-column unipotent
group with its canonical Haar integral, rather than on coordinates. -/
theorem columnWhittakerPeriod_mirabolic_parseval_group (hrn : r+1<n)
    {φ ψ : AdelicGL n K→ℂ}
    (hφ : IsCuspidalAutomorphicFunction φ) (hψc : Continuous ψ)
    (hψ : IsLeftRationalGLInvariant ψ) (g : AdelicGL n K) :
    let Q := Gn (r+1) K ⧸ mirabolicSubgroup (r+1) K
    let w (f : AdelicGL n K→ℂ) (c : Q) :=
      columnWhittakerPeriod (r+1) f (columnRationalMover hrn c.out⁻¹*g)
    Summable (fun c : Q=>‖w φ c‖*‖w ψ c‖) ∧
    (∫ u in PatternUnipotent.fundamentalDomain (singleColumn n (r+1)) K,
      columnWhittakerPeriod (r+2) φ (u.val*g)*
        starRingEnd ℂ (columnWhittakerPeriod (r+2) ψ (u.val*g))
        ∂PatternUnipotent.adelicHaar (singleColumn n (r+1)) K) =
      ∑' c : Q,w φ c*starRingEnd ℂ (w ψ c) := by
  obtain ⟨hs,he⟩ := columnWhittakerPeriod_mirabolic_parseval hrn hφ hψc hψ g
  refine ⟨hs,?_⟩
  let f : (singleColumn n (r+1)).grp (Adele K)→ℂ :=
    fun u=>columnWhittakerPeriod (r+2) φ (u.val*g)*
      starRingEnd ℂ (columnWhittakerPeriod (r+2) ψ (u.val*g))
  change (∫ u in PatternUnipotent.domainOfSet (singleColumn n (r+1))
      (exists_compact_exact_adele_domain K).choose,
      f u ∂PatternUnipotent.adelicHaar (singleColumn n (r+1)) K)=_
  rw [setIntegral_columnVector hrn _ f]
  exact he

end TruthMines.Core.NumberTheory.Automorphic.Global
end
