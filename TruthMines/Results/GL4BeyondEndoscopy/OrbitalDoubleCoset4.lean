-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.GL4BeyondEndoscopy.OrbitalNormalizedOrbits4
public import TruthMines.Core.MeasureTheory.WeilIntegration

/-! # Genuine stable double cosets are exactly normalized unit orbits -/

@[expose] public noncomputable section
set_option autoImplicit false

open Matrix Polynomial Module Set
open scoped Classical Matrix Polynomial BigOperators
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Arith.Local
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.Spherical
open TruthMines.Core.NumberTheory.Automorphic.IntegralLattice

namespace TruthMines.Results.GL4BeyondEndoscopy

section Local
variable (P : ℤ[X]) [Fact (Irreducible (P.map (algebraMap ℤ ℚ)))]
variable [NumberField (monogenicRationalAlgebra4 P)] (v : FinPlace ℚ)
variable (hP : P.Monic)
variable (γ : Matrix.GeneralLinearGroup (Fin 4) ℚ)
variable (hγ : γ.val.charpoly=P.map (algebraMap ℤ ℚ))
local notation "F" => Place.Completion (Place.fin v)
local notation "O" => integers F
local notation "B" => monogenicLocalProduct4 P v
local notation "Z" => monogenicLocalProductIntegers4 P v
local notation "W" => Place.Above (algebraMap ℚ (monogenicRationalAlgebra4 P)) (Place.fin v)
local notation "N" => NormalizedLocalOrderLattice4 P v hP
local notation "G" => FinitePlaceGL 4 v
local notation "K" => Hyperspecial 4 v
local notation "C" => localCentralizerGL4 v γ
local notation "E" => localOrbitalCentralizerEquiv4 P v γ hγ
local notation "Eval" => localOrbitalEval4 P v γ hγ
local notation "lat" => orbitalMatrixLattice4 P v γ hγ
local notation "nlat" => normalizedOrbitalLattice4 P v hP
local notation "a₀" => embedFinitePlaceGL4 v γ
local notation "D" => DoubleCoset.Quotient (C : Set G) K

@[reducible] local instance localDoubleCosetAboveAlgebra4 (w : W) :
    NormedAlgebra F w.val.Completion := Place.Above.algebra w

def normalizedOrbitalMatrix4 (M : N) : G :=
  (exists_matrix_normalizedOrbitalLattice4 P v hP γ hγ M).choose

theorem normalizedOrbitalMatrix4_lattice (M : N) :
    lat (normalizedOrbitalMatrix4 P v hP γ hγ M)=nlat M := by
  have hg := (exists_matrix_normalizedOrbitalLattice4 P v hP γ hγ M).choose_spec
  ext x
  rw [orbitalMatrixLattice4_mem,show matrixLattice (normalizedOrbitalMatrix4 P v hP γ hγ M)=_ from hg,
    Submodule.mem_map]
  constructor
  · rintro ⟨z,hz,he⟩
    change Eval z=Eval x at he
    exact (Eval).injective he ▸ hz
  · intro hx
    exact ⟨x,hx,rfl⟩

theorem normalizedOrbitalMatrix4_stable (M : N) :
    (normalizedOrbitalMatrix4 P v hP γ hγ M)⁻¹*a₀*
      normalizedOrbitalMatrix4 P v hP γ hγ M ∈ GodementJacquet.integralMatrixTest v := by
  rw [orbitalMatrixLattice4_stable_iff P v γ hγ,normalizedOrbitalMatrix4_lattice]
  exact normalizedOrbitalLattice4_root_stable P v hP M

theorem orbitalMatrixLattice4_right (g k : G) (hk : k∈K) : lat (g*k)=lat g := by
  symm
  apply (orbitalMatrixLattice4_eq_iff P v γ hγ g (g*k)).mpr
  simpa only [←mul_assoc,inv_mul_cancel,one_mul] using hk

/-- A genuine double-coset equivalence gives multiplication by a single
unit of the actual completed characteristic algebra. -/
theorem orbitalDoubleCoset4_transfer (g k : G)
    (h : DoubleCoset.mk C K g=DoubleCoset.mk C K k) :
    ∃ u : Bˣ, ∀ x : B, x∈lat g ↔ u.val*x∈lat k := by
  obtain ⟨c,hc,b,hb,hk⟩ := DoubleCoset.eq.mp h
  let u := (E).symm ⟨c,hc⟩
  have he : (E u).val=c := congrArg Subtype.val ((E).apply_symm_apply ⟨c,hc⟩)
  refine ⟨u,fun x => ?_⟩
  rw [hk,orbitalMatrixLattice4_right P v γ hγ _ b hb,←he,
    orbitalMatrixLattice4_centralizer]

/-- Conversely, exact equivalence under a characteristic-algebra unit
is genuine double-coset equality, not just a coordinate invariant. -/
theorem orbitalDoubleCoset4_of_transfer (g k : G) (u : Bˣ)
    (h : ∀ x : B, x∈lat g ↔ u.val*x∈lat k) :
    DoubleCoset.mk C K g=DoubleCoset.mk C K k := by
  let c := E u
  have he : lat (c.val*g)=lat k := by
    ext y
    have h' := orbitalMatrixLattice4_centralizer P v γ hγ g u (u.inv*y)
    rw [←mul_assoc,Units.val_inv,one_mul] at h'
    rw [h',h,←mul_assoc,Units.val_inv,one_mul]
  let b := (c.val*g)⁻¹*k
  have hb : b∈K := (orbitalMatrixLattice4_eq_iff P v γ hγ (c.val*g) k).mp he
  exact DoubleCoset.eq.mpr ⟨c.val,c.property,b,hb,by dsimp [b]; group⟩

include hγ in
theorem orbitalDoubleCoset4_integral_iff (g k : G)
    (h : DoubleCoset.mk C K g=DoubleCoset.mk C K k) :
    g⁻¹*a₀*g∈GodementJacquet.integralMatrixTest v ↔
      k⁻¹*a₀*k∈GodementJacquet.integralMatrixTest v := by
  have H (g k : G) (h : DoubleCoset.mk C K g=DoubleCoset.mk C K k) :
      g⁻¹*a₀*g∈GodementJacquet.integralMatrixTest v →
      k⁻¹*a₀*k∈GodementJacquet.integralMatrixTest v := by
    rw [orbitalMatrixLattice4_stable_iff P v γ hγ,orbitalMatrixLattice4_stable_iff P v γ hγ]
    obtain ⟨u,hu⟩ := orbitalDoubleCoset4_transfer P v γ hγ g k h
    intro hg x hx
    have hy : u.inv*x∈lat g := (hu _).mpr (by rwa [←mul_assoc,Units.val_inv,one_mul])
    have hz := (hu _).mp (hg _ hy)
    rwa [show u.val*(localOrbitalRoot4 P v*(u.inv*x))=localOrbitalRoot4 P v*x by
      rw [mul_left_comm,←mul_assoc u.val,Units.val_inv,one_mul]] at hz
  exact ⟨H g k h,H k g h.symm⟩

def normalizedOrbitalDoubleCoset4 (M : N) : D :=
  DoubleCoset.mk C K (normalizedOrbitalMatrix4 P v hP γ hγ M)

theorem normalizedOrbitalDoubleCoset4_eq_iff (M J : N) :
    normalizedOrbitalDoubleCoset4 P v hP γ hγ M=normalizedOrbitalDoubleCoset4 P v hP γ hγ J ↔
      ∃ a : Zˣ, a • M=J := by
  constructor
  · intro h
    obtain ⟨u,hu⟩ := orbitalDoubleCoset4_transfer P v γ hγ _ _ h
    simp only [normalizedOrbitalMatrix4_lattice] at hu
    exact normalizedOrbital_unitOrbit_iff4 P v hP M J u hu
  · rintro ⟨u,rfl⟩
    apply orbitalDoubleCoset4_of_transfer P v γ hγ _ _
      (Units.map (monogenicLocalProductIntegers4 P v).subtype.toMonoidHom u)
    intro x
    rw [normalizedOrbitalMatrix4_lattice,normalizedOrbitalMatrix4_lattice]
    exact (normalizedOrbitalLattice4_smul_mem P v hP u M x).symm

theorem normalizedOrbitalDoubleCoset4_range :
    Set.range (normalizedOrbitalDoubleCoset4 P v hP γ hγ) =
      {i : D | i.out⁻¹*a₀*i.out ∈ GodementJacquet.integralMatrixTest v} := by
  ext i
  constructor
  · rintro ⟨M,rfl⟩
    exact (orbitalDoubleCoset4_integral_iff P v γ hγ _ _ (DoubleCoset.out_eq' _).symm).mp
      (normalizedOrbitalMatrix4_stable P v hP γ hγ M)
  · intro hi
    let g := i.out
    have hs := (orbitalMatrixLattice4_stable_iff P v γ hγ g).mp hi
    obtain ⟨M,u,hu⟩ := exists_normalizedOrbitalLattice4 P v hP (lat g)
      (orbitalMatrixLattice4_fg P v γ hγ g) (orbitalMatrixLattice4_full P v γ hγ g) hs
    refine ⟨M,?_⟩
    have he := orbitalDoubleCoset4_of_transfer P v γ hγ (normalizedOrbitalMatrix4 P v hP γ hγ M) g u
      (by simpa only [normalizedOrbitalMatrix4_lattice] using hu)
    exact he.trans (DoubleCoset.out_eq' i)

end Local
end TruthMines.Results.GL4BeyondEndoscopy
