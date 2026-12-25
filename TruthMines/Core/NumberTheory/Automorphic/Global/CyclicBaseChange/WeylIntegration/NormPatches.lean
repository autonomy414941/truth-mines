/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange.WeylIntegration.TorusNormSection
public import TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange.WeylIntegration.TwistedOrbit
public import Mathlib.Topology.Compactness.Lindelof

@[expose] public section
noncomputable section

open Matrix Set
open scoped Matrix.Norms.Operator Classical
open TruthMines.Core.NumberTheory.Automorphic.Shintani

namespace TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange.WeylIntegration

variable {F E : Type*} [NontriviallyNormedField F] [NontriviallyNormedField E]
variable [NormedAlgebra F E] [CompleteSpace F] [FiniteDimensional F E] [CharZero F]
variable {n : ℕ}
local notation "B" => GeneralLinearGroup (Fin n) F
local notation "G" => GeneralLinearGroup (Fin n) E
local notation "φ" => GeneralLinearGroup.map (algebraMap F E)

/-- The norm-image domain as a subset of the actual rational torus, for
restricting its Haar measure. -/
def torusNormSet (σ : Gal(E/F)) (u : B) : Set (rationalTorus u) :=
  {t | t.val.val.charpoly.Separable ∧ ∃ δ : G, cyclicNorm σ n δ=φ t.val}

abbrev NormTorus (σ : Gal(E/F)) (u : B) := ↥(torusNormSet σ u)

def normTorusEquiv (σ : Gal(E/F)) (u : B) : NormTorus σ u ≃ normImageTorus σ u where
  toFun t := ⟨t.val.val,t.val.prop,t.prop.1,t.prop.2⟩
  invFun t := ⟨⟨t.val,t.prop.1⟩,t.prop.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- An open exact norm section with multiplicative local degree-power
coordinates at every point of its domain. -/
structure NormPatch (σ : Gal(E/F)) (u : B) where
  dom : Set (rationalTorus u)
  isOpen_dom : IsOpen dom
  lift : dom→G
  continuous_lift : Continuous lift
  exactNorm : ∀ t : dom, cyclicNorm σ n (lift t)=φ t.val.val
  localPower : ∀ t : dom, ∃ S : Set (rationalTorus u), IsOpen S ∧ 1∈S ∧
    ∀ a∈S, ∃ h : t.val*a^(orderOf σ)∈dom,
      lift ⟨t.val*a^(orderOf σ),h⟩=lift t*φ a.val

theorem exists_normPatch (σ : Gal(E/F)) (u : B) (hu : u.val.charpoly.Separable)
    (t : NormTorus σ u) : ∃ p : NormPatch σ u, t.val∈p.dom := by
  obtain ⟨δ,hδ⟩ := t.prop.2
  obtain ⟨S,U,hS,hU,h1,ht,L,hL,hN,hpow,hroot⟩ :=
    exists_exact_torus_norm_chart σ u hu t.val t.prop.1 δ hδ
  refine ⟨⟨U,hU,L,hL,hN,?_⟩,ht⟩
  intro z
  obtain ⟨b,hb,he,hbL⟩ := hroot z
  let W := (b * ·) ⁻¹' S
  refine ⟨W,hS.preimage (continuous_const.mul continuous_id),by change b*1∈S; rwa [mul_one],?_⟩
  intro a ha
  obtain ⟨hba,hbaL⟩ := hpow (b*a) ha
  have hc : Commute b a := Subtype.ext (commute_rationalTorus hu b.prop a.prop).eq
  have he' : t.val*(b*a)^(orderOf σ) = z.val*a^(orderOf σ) := by
    rw [hc.mul_pow,← mul_assoc,he]
  have hz : z.val*a^(orderOf σ)∈U := he' ▸ hba
  refine ⟨hz,?_⟩
  rw [show (⟨z.val*a^(orderOf σ),hz⟩:U)=⟨t.val*(b*a)^(orderOf σ),hba⟩ from Subtype.ext he'.symm]
  rw [hbaL,hbL,Subgroup.coe_mul,map_mul,mul_assoc]

theorem isOpen_torusNormSet (σ : Gal(E/F)) (u : B) (hu : u.val.charpoly.Separable) :
    IsOpen (torusNormSet σ u) := by
  rw [isOpen_iff_mem_nhds]
  intro t ht
  obtain ⟨p,hp⟩ := exists_normPatch σ u hu ⟨t,ht⟩
  let S : Set (rationalTorus u) := Subtype.val ⁻¹' {x : B | x.val.charpoly.Separable}
  have hS : IsOpen S := (isOpen_GL_regular (F:=F) (n:=n)).preimage continuous_subtype_val
  refine Filter.mem_of_superset ((hS.inter p.isOpen_dom).mem_nhds ⟨ht.1,hp⟩) ?_
  intro z hz
  exact ⟨hz.1,⟨p.lift ⟨z,hz.2⟩,p.exactNorm ⟨z,hz.2⟩⟩⟩

/-- Countable exact norm charts in the native torus topology. -/
theorem exists_countable_normPatches (σ : Gal(E/F)) (u : B) (hu : u.val.charpoly.Separable)
    [SecondCountableTopology B] :
    ∃ p : ℕ→NormPatch σ u, ∀ t : NormTorus σ u, ∃ i, t.val∈(p i).dom := by
  by_cases h : Nonempty (NormTorus σ u)
  · let : Nonempty (NormTorus σ u) := h
    choose p hp using fun t : NormTorus σ u => exists_normPatch σ u hu t
    have hcover : (Set.univ : Set (NormTorus σ u)) ⊆ ⋃ t, Subtype.val ⁻¹' (p t).dom := by
      intro t _; exact Set.mem_iUnion.mpr ⟨t,hp t⟩
    obtain ⟨k,hk⟩ := isLindelof_univ.indexed_countable_subcover
      (fun t => Subtype.val ⁻¹' (p t).dom)
      (fun t => (p t).isOpen_dom.preimage continuous_subtype_val) hcover
    refine ⟨p ∘ k,?_⟩
    intro t
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (hk (mem_univ t))
    exact ⟨i,hi⟩
  · let p : NormPatch σ u := ⟨∅,isOpen_empty,fun t => False.elim t.prop,
      continuous_iff_continuousAt.mpr (fun t => False.elim t.prop),fun t=>False.elim t.prop,fun t=>False.elim t.prop⟩
    exact ⟨fun _=>p,fun t=>False.elim (h ⟨t⟩)⟩

end TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange.WeylIntegration
