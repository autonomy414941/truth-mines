-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.GL4BeyondEndoscopy.MonogenicDiscriminantIndex4
public import TruthMines.Results.GL4BeyondEndoscopy.QuarticSignature4
public import Mathlib.NumberTheory.NumberField.Discriminant.Basic

/-! # The frozen quartic discriminant is the actual field-order discriminant -/

@[expose] public noncomputable section
set_option autoImplicit false

open Polynomial Set Module Matrix NumberField
open scoped Classical Polynomial BigOperators
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Arith.MonogenicIdealZeta

namespace TruthMines.Results.GL4BeyondEndoscopy

section Quartic
variable (a : Fin 3 → ℤ) (c : ℤ)
local notation "P" => steinbergCharPoly 4 a c
local notation "p" => (Polynomial.map (algebraMap ℤ ℚ) P)
local notation "E₀" => monogenicRationalAlgebra4 P
theorem quarticMonic4 : (P).Monic :=
  steinbergCharPoly_monic (n:=4) (by decide) a c
theorem quarticDegree4 : (P).natDegree=4 :=
  steinbergCharPoly_natDegree (n:=4) (by decide) a c

variable [Fact (Irreducible ((steinbergCharPoly 4 a c).map (algebraMap ℤ ℚ)))]
variable [NumberField (monogenicRationalAlgebra4 (steinbergCharPoly 4 a c))]

theorem quarticFieldDegree4 : Module.finrank ℚ E₀=4 := by
  change Module.finrank ℚ (AdjoinRoot p)=4
  rw [(AdjoinRoot.powerBasis ((quarticMonic4 a c).map (algebraMap ℤ ℚ)).ne_zero).finrank,
    AdjoinRoot.powerBasis_dim, (quarticMonic4 a c).natDegree_map, quarticDegree4 a c]

theorem quarticRootEmbeddings4 (z : ℂ) :
    Polynomial.aeval z p=0 ↔ ∃ φ : E₀ →ₐ[ℚ] ℂ, φ (AdjoinRoot.root p)=z := by
  constructor
  · intro hz
    exact ⟨AdjoinRoot.liftAlgHom p (Algebra.ofId ℚ ℂ) z hz,AdjoinRoot.liftAlgHom_root _ _ _ _⟩
  · rintro ⟨φ,rfl⟩
    exact AdjoinRoot.aeval_algHom_eq_zero p φ

private theorem quarticVieta4_ofEmbeddings (e : Fin 4 ≃ (E₀ →ₐ[ℚ] ℂ)) :
    let z : Fin 4 → ℂ := fun i => e i (AdjoinRoot.root p)
    (fun i => (a i:ℂ))=vietaQuarticB (z 0) (z 1) (z 2) (z 3) ∧
      (c:ℂ)=z 0*z 1*z 2*z 3 := by
  let E := Polynomial.map (algebraMap ℚ ℂ) p
  let z : Fin 4 → ℂ := fun i => e i (AdjoinRoot.root p)
  have hz : Function.Injective z := by
    intro i j h
    apply e.injective
    apply AdjoinRoot.algHom_ext
    exact h
  have hE : E.Monic := ((quarticMonic4 a c).map (algebraMap ℤ ℚ)).map _
  have hsep : E.Separable := (Fact.out : Irreducible p).separable.map
  have hroot : Finset.univ.image z = E.roots.toFinset := by
    ext w
    rw [Finset.mem_image,Multiset.mem_toFinset,Polynomial.mem_roots hE.ne_zero]
    change (∃ i, i∈(Finset.univ : Finset (Fin 4)) ∧ z i=w) ↔ E.IsRoot w
    have he : E.IsRoot w ↔ Polynomial.aeval w p=0 := by
      rw [Polynomial.IsRoot,Polynomial.eval_map,Polynomial.aeval_def]
    rw [he,quarticRootEmbeddings4 a c]
    constructor
    · rintro ⟨i,_,rfl⟩
      exact ⟨e i,rfl⟩
    · rintro ⟨φ,rfl⟩
      obtain ⟨i,rfl⟩ := e.surjective φ
      exact ⟨i,Finset.mem_univ _,rfl⟩
  have hfac : E = ∏ i : Fin 4, (Polynomial.X-Polynomial.C (z i)) := by
    rw [(IsAlgClosed.splits E).eq_prod_roots_of_monic hE,←Multiset.dedup_eq_self.mpr (Polynomial.nodup_roots hsep)]
    change (∏ w ∈ E.roots.toFinset,(Polynomial.X-Polynomial.C w))=_
    rw [←hroot,Finset.prod_image hz.injOn]
  have hE' : E=steinbergCharPoly 4 (fun i => (a i:ℂ)) (c:ℂ) := by
    dsimp [E]
    rw [map_steinbergCharPoly4,map_steinbergCharPoly4]
    push_cast
    rfl
  have hvieta : (fun i => (a i:ℂ))=vietaQuarticB (z 0) (z 1) (z 2) (z 3) ∧
      (c:ℂ)=z 0*z 1*z 2*z 3 := by
    apply steinbergCharPoly4_inj
    rw [←hE',hfac,Fin.prod_univ_four,steinbergCharPoly4_vieta]
  exact hvieta

private theorem quarticVandermonde4_sq (z : Fin 4 → ℂ) :
    (Matrix.vandermonde z).det^2 =
      ((z 0-z 1)*(z 0-z 2)*(z 0-z 3)*(z 1-z 2)*(z 1-z 3)*(z 2-z 3))^2 := by
  rw [Matrix.det_vandermonde,Fin.prod_univ_four,
    show Finset.Ioi (0:Fin 4)={1,2,3} by decide,
    show Finset.Ioi (1:Fin 4)={2,3} by decide,
    show Finset.Ioi (2:Fin 4)={3} by decide,
    show Finset.Ioi (3:Fin 4)=∅ by decide]
  have ha : (1:Fin 4)∉({2,3}:Finset (Fin 4)) := by decide
  have hb : (2:Fin 4)∉({3}:Finset (Fin 4)) := by decide
  rw [Finset.prod_insert ha,Finset.prod_insert hb,Finset.prod_insert hb]
  simp only [Finset.prod_singleton,Finset.prod_empty,mul_one]
  ring

/-- The exact sixteen-term discriminant polynomial in the frozen
statement is the discriminant of the actual rational power basis. -/
theorem quarticPowerBasis4_discr :
    Algebra.discr ℚ (monogenicMappedBasis4 (algebraMap ℤ ℚ) P (quarticMonic4 a c)) =
      ((quarticDiscPoly a c : ℤ):ℚ) := by
  let e : Fin 4 ≃ (E₀ →ₐ[ℚ] ℂ) := Fintype.equivOfCardEq (by rw [Fintype.card_fin,AlgHom.card,quarticFieldDegree4 a c])
  let z : Fin 4 → ℂ := fun i => e i (AdjoinRoot.root p)
  have hvieta := quarticVieta4_ofEmbeddings a c e
  change (fun i => (a i:ℂ))=vietaQuarticB (z 0) (z 1) (z 2) (z 3) ∧
      (c:ℂ)=z 0*z 1*z 2*z 3 at hvieta
  let b := monogenicMappedBasis4 (algebraMap ℤ ℚ) P (quarticMonic4 a c)
  let b' := b.reindex (finCongr (quarticDegree4 a c))
  have hdisc := Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two ℚ ℂ b' e
  have hmat : Algebra.embeddingsMatrixReindex ℚ ℂ b' e = (Matrix.vandermonde z)ᵀ := by
    ext i j
    change e j (b' i)=(z j)^i.val
    rw [Basis.reindex_apply,monogenicMappedBasis4_apply,map_pow]
    rfl
  rw [hmat,Matrix.det_transpose,quarticVandermonde4_sq] at hdisc
  have hD : ((quarticDiscPoly a c : ℤ):ℂ) =
      ((z 0-z 1)*(z 0-z 2)*(z 0-z 3)*(z 1-z 2)*(z 1-z 3)*(z 2-z 3))^2 := by
    change algebraMap ℤ ℂ (quarticDiscPoly a c) = _
    rw [map_quarticDiscPoly]
    change quarticDiscPoly (fun i => (a i:ℂ)) (c:ℂ) = _
    rw [hvieta.1,hvieta.2,quarticDiscPoly_vieta]
  have hB : Algebra.discr ℚ b'=Algebra.discr ℚ b := by
    change Algebra.discr ℚ (b.reindex (finCongr (quarticDegree4 a c))) = _
    rw [Basis.coe_reindex,Algebra.discr_reindex]
  rw [hB,←hD] at hdisc
  have h : ((Algebra.discr ℚ b : ℚ):ℂ) = ((quarticDiscPoly a c : ℤ):ℂ) := hdisc
  exact_mod_cast h

/-- Signed discriminant and the actual positive global order index. -/
theorem quarticFieldDiscriminant4 :
    ((quarticDiscPoly a c : ℤ):ℚ) =
      (globalYunIndex4 P (quarticMonic4 a c) : ℚ)^2 * (NumberField.discr E₀ : ℚ) := by
  rw [←quarticPowerBasis4_discr a c,monogenicMappedBasis4_discr P]

end Quartic
end TruthMines.Results.GL4BeyondEndoscopy
