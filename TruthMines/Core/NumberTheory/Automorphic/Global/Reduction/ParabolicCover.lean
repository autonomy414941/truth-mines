/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Global.Reduction.ParabolicMeasure
public import TruthMines.Core.NumberTheory.Automorphic.Global.Reduction.IdelicCover
public import TruthMines.Core.NumberTheory.Automorphic.Global.Reduction.BoundedCut

/-! # Finite-measure coverage of a bounded parabolic cut -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open NumberField Matrix Set MeasureTheory MeasureTheory.Measure Topology
open scoped Classical ENNReal
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.Global
open TruthMines.Core.NumberTheory.Automorphic.GodementJacquet.AdelicPoisson
open TruthMines.Core.NumberTheory.Automorphic.GodementJacquet

namespace TruthMines.Core.NumberTheory.Automorphic.Global.Reduction

variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

/-- Compatibility of the actual trailing line blocks with scalar extension. -/
private theorem lineParabolicElement_map {R S : Type*} [CommRing R] [CommRing S]
    (f : R→+*S) (A : GeneralLinearGroup (Fin n) R) (a : Rˣ) (u : Fin n→R) :
    GeneralLinearGroup.map f (lineParabolicElement A a u) =
      lineParabolicElement (GeneralLinearGroup.map f A) (Units.map f.toMonoidHom a) (fun i=>f (u i)) := by
  apply Units.ext
  ext i j
  induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
    simp [GeneralLinearGroup.map,Matrix.map_apply,lineParabolicElement_val,smul_eq_mul]

/-- The discrete rational subgroup inside the actual parabolic. -/
def rationalParabolic (n : ℕ) (K : Type*) [Field K] [NumberField K] : Subgroup (normOneParabolic n K) :=
  (rationalNormOneGL (n+1) K).range.comap (normOneParabolic n K).subtype

instance countable_rationalParabolic (n : ℕ) : Countable (rationalParabolic n K) := by
  apply Function.Injective.countable (f := fun p : rationalParabolic n K =>
    (⟨p.val.val,p.property⟩ : (rationalNormOneGL (n+1) K).range))
  intro a b h
  exact Subtype.ext (Subtype.ext (congrArg (fun x : (rationalNormOneGL (n+1) K).range=>x.val) h))

theorem normOneParabolicElement_rational_mem (hn : 0<n)
    (γ : GeneralLinearGroup (Fin n) K) (α : Kˣ) (β : Fin n→K) :
    normOneParabolicElement hn (rationalNormOneGL n K γ)
      (Idele.unitsEquiv (Idele.diag α)) (diagVec (Fin n) K β) ∈ rationalParabolic n K := by
  let r := lineParabolicElement γ α β
  refine ⟨r,?_⟩
  apply Subtype.ext
  change rationalGL (n+1) K r =
    lineParabolicElement (normalizedLevi (rationalNormOneGL n K γ) (Idele.unitsEquiv (Idele.diag α)))
      (Idele.unitsEquiv (Idele.diag α)) (diagVec (Fin n) K β)
  have hmod : unitModule K (Idele.unitsEquiv (Idele.diag α))=1 := by
    change Idele.moduleCharacter (Idele.unitsEquiv.symm (Idele.unitsEquiv (Idele.diag α)))=1
    rw [Idele.unitsEquiv.symm_apply_apply,Idele.moduleCharacter_diag]
  have hA : normalizedLevi (rationalNormOneGL n K γ) (Idele.unitsEquiv (Idele.diag α))=rationalGL n K γ := by
    rw [normalizedLevi,hmod,Real.log_one,neg_zero,splitCenter_zero,mul_one]
    rfl
  have ha : Idele.unitsEquiv (Idele.diag α)=Units.map (algebraMap K (Adele K)).toMonoidHom α := by
    apply Units.ext
    ext v
    rfl
  rw [hA,ha]
  exact lineParabolicElement_map (algebraMap K (Adele K)) γ α β

@[simp] theorem parabolicLineModule_idele_apply (hn : 0<n)
    (p : normOneGL n K×Idele K×(Fin n→Adele K)) :
    parabolicLineModule hn (normOneParabolicIdeleHomeomorph hn p)=Idele.moduleCharacter p.2.1 := by
  change unitModule K ((normOneParabolicHomeomorph hn).symm
    (normOneParabolicHomeomorph hn (p.1,Idele.unitsEquiv p.2.1,p.2.2))).2.1=_
  rw [(normOneParabolicHomeomorph hn).symm_apply_apply]
  change Idele.moduleCharacter (Idele.unitsEquiv.symm (Idele.unitsEquiv p.2.1))=_
  rw [Idele.unitsEquiv.symm_apply_apply]

variable (μH : Measure (normOneGL n K)) (μA : Measure (Idele K))
variable [μH.IsHaarMeasure] [μA.IsHaarMeasure] [SigmaFinite μH] [SigmaFinite μA]

/-- If the previous rank has a finite measure rational cover, then the
bounded scalar part of the actual norm-one parabolic has a finite
measure rational cover. Rational Levi, principal ideles and additive
unipotent representatives are used independently. -/
theorem exists_parabolicCover (hn : 0<n) (B : ℝ)
    (S : Set (normOneGL n K)) (hS : MeasurableSet S) (hSm : μH S<⊤)
    (hSc : ∀ h : normOneGL n K, ∃ γ : GeneralLinearGroup (Fin n) K, rationalNormOneGL n K γ*h∈S) :
    ∃ E : Set (normOneParabolic n K), MeasurableSet E ∧ lineParabolicHaar hn μH μA E<⊤ ∧
      ∀ p : normOneParabolic n K, parabolicLineModule hn p≤B →
        ∃ r : rationalParabolic n K, r.val*p∈E := by
  obtain ⟨T,hT,hTm,hTc⟩ := exists_weighted_ideleCover n B μA
  obtain ⟨U,hU,hUc⟩ := compact_reps_vec (Fin n) K
  let e := normOneParabolicIdeleHomeomorph (K:=K) hn
  let E := e '' (S×ˢ(T×ˢU))
  have hE : MeasurableSet E := e.toMeasurableEquiv.measurableSet_image.mpr (hS.prod (hT.prod hU.measurableSet))
  let : IsAddHaarMeasure (dxVec (Fin n) K) := by unfold dxVec; infer_instance
  have hEm : lineParabolicHaar hn μH μA E<⊤ := by
    rw [lineParabolicHaar_image_prod _ _ _ _ _ _ hS hT hU.measurableSet]
    exact ENNReal.mul_lt_top (ENNReal.mul_lt_top hSm hTm) hU.measure_lt_top
  refine ⟨E,hE,hEm,?_⟩
  intro p hp
  obtain ⟨⟨h,a,u⟩,rfl⟩ := e.surjective p
  have ha : Idele.moduleCharacter a≤B := by simpa only [e,parabolicLineModule_idele_apply] using hp
  obtain ⟨γ,hγ⟩ := hSc h
  obtain ⟨α,hα⟩ := hTc a ha
  let h₀ := rationalNormOneGL n K γ
  let a₀ := Idele.unitsEquiv (Idele.diag α)
  let v := (↑a₀⁻¹:Adele K) • ((normalizedLevi h₀ a₀).val*ᵥ u)
  obtain ⟨β₀,hβ₀⟩ := hUc v
  let β := (principalEquivVec (Fin n) K).symm β₀
  have hβ : diagVec (Fin n) K β = β₀.val :=
    congrArg Subtype.val ((principalEquivVec (Fin n) K).apply_symm_apply β₀)
  let r := normOneParabolicElement hn h₀ a₀ (diagVec (Fin n) K β)
  have hr : r∈rationalParabolic n K := normOneParabolicElement_rational_mem hn γ α β
  refine ⟨⟨r,hr⟩,?_⟩
  refine ⟨(h₀*h,Idele.diag α*a,diagVec (Fin n) K β+v),⟨hγ,hα,?_⟩,?_⟩
  · rw [hβ]
    exact hβ₀
  · change normOneParabolicElement hn (h₀*h) (Idele.unitsEquiv (Idele.diag α*a))
      (diagVec (Fin n) K β+v) = r*normOneParabolicElement hn h (Idele.unitsEquiv a) u
    rw [map_mul,normOneParabolicElement_mul]

end TruthMines.Core.NumberTheory.Automorphic.Global.Reduction
