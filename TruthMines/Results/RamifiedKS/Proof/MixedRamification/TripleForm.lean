module

public import TruthMines.Results.RamifiedKS.Proof.MixedRamification.ThetaSections

/-!
# Polarization induced on the graph of addition
-/

@[expose] public section

namespace TruthMines.MixedRamification

noncomputable section

namespace Theta

open TruthMines.Core.Geometry.Hodge
open Finset Filter Complex
open scoped Topology ComplexConjugate Real

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
variable {L : Submodule ℤ V}
variable (H : HermitianPolarization L)

def splitPeriods (L : Submodule ℤ V) : (L.prod L) ≃ L × L where
  toFun x := (⟨x.val.1,x.property.1⟩,⟨x.val.2,x.property.2⟩)
  invFun p := ⟨(p.1.val,p.2.val),p.1.property,p.2.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

omit [NormedSpace ℂ V] in
theorem discrete_pair (L : Submodule ℤ V) [DiscreteTopology L] :
    DiscreteTopology (L.prod L) := by
  have hc : Continuous (splitPeriods L) :=
    Continuous.prodMk (continuous_subtype_val.fst.subtype_mk _) (continuous_subtype_val.snd.subtype_mk _)
  apply discreteTopology_iff_isOpen_singleton.mpr
  intro x
  rw [show {x} = (splitPeriods L) ⁻¹' {splitPeriods L x} by ext y; simp]
  exact (isOpen_discrete ({splitPeriods L x} : Set (L × L))).preimage hc

omit [NormedSpace ℂ V] in
theorem Covered.pair (hL : Covered L) : Covered (L.prod L) := by
  obtain ⟨s,hs,ht⟩ := hL
  refine ⟨s ×ˢ s,hs.prod hs,fun x => ?_⟩
  obtain ⟨a,ha,ea⟩ := ht x.1
  obtain ⟨b,hb,eb⟩ := ht x.2
  exact ⟨(a,b),⟨ha,hb⟩,ea,eb⟩

def tripleForm : (V × V) →ₛₗ[starRingEnd ℂ] (V × V) →ₗ[ℂ] ℂ where
  toFun x :=
    { toFun := fun y => H.sesq x.1 y.1 + H.sesq x.2 y.2 +
        H.sesq (x.1+x.2) (y.1+y.2)
      map_add' := fun x y => by simp;ring
      map_smul' := fun c x => by
        simp only [Prod.smul_fst,Prod.smul_snd,← smul_add,map_smul,RingHom.id_apply] }
  map_add' := by
    intro x y
    apply LinearMap.ext;intro z
    simp
    ring
  map_smul' := by
    intro c x
    apply LinearMap.ext;intro z
    simp [← smul_add,mul_add]

theorem triple_apply (x y : V × V) :
    tripleForm H x y = H.sesq x.1 y.1 + H.sesq x.2 y.2 +
      H.sesq (x.1+x.2) (y.1+y.2) := rfl

def triple : HermitianPolarization (L.prod L) where
  sesq := tripleForm H
  hermitian := ⟨fun x y => by rw [triple_apply,triple_apply,map_add,map_add,
    H.hermitian.eq,H.hermitian.eq,H.hermitian.eq]⟩
  positive := by
    intro x hx
    have h (a : V) : 0 ≤ (H.sesq a a).re := by
      by_cases ha : a = 0
      · simp [ha]
      exact (H.positive a ha).le
    rw [triple_apply,add_re,add_re]
    refine add_pos_of_pos_of_nonneg ?_ (h _)
    by_cases ha : x.1 = 0
    · have hb : x.2 ≠ 0 := fun h => hx (Prod.ext ha h)
      exact add_pos_of_nonneg_of_pos (h _) (H.positive _ hb)
    exact add_pos_of_pos_of_nonneg (H.positive _ ha) (h _)
  integral := by
    intro x y
    obtain ⟨a,ha⟩ := H.integral ⟨x.val.1,x.property.1⟩ ⟨y.val.1,y.property.1⟩
    obtain ⟨b,hb⟩ := H.integral ⟨x.val.2,x.property.2⟩ ⟨y.val.2,y.property.2⟩
    obtain ⟨c,hc⟩ := H.integral ⟨x.val.1+x.val.2,L.add_mem x.property.1 x.property.2⟩
      ⟨y.val.1+y.val.2,L.add_mem y.property.1 y.property.2⟩
    exact ⟨a+b+c,by rw [triple_apply,add_im,add_im,Int.cast_add,Int.cast_add,ha,hb,hc]⟩

theorem triple_herm (x y : V × V) :
    herm (triple H) x y = herm H x.1 y.1 + herm H x.2 y.2 +
      herm H (x.1+x.2) (y.1+y.2) := by
  unfold herm
  rw [triple,triple_apply,mul_add,mul_add]

end Theta

end

end TruthMines.MixedRamification
