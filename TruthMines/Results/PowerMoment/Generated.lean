module

public import TruthMines.Results.PowerMoment.Charts

/-! # The finitely generated field of a configuration -/

@[expose] public section

open Finset Filter Real TruthMines.Core.NumberTheory.Vojta.Geometry
  TruthMines.Core.NumberTheory.Arith TruthMines.Core.NumberTheory.SurfaceSieve Module KaehlerDifferential
  TruthMines.Core.NumberTheory.Transcendence.Fields
open scoped Classical
noncomputable section
namespace PowerMoment

variable {E β : Type} [Field E] [CharZero E]
  {ℓ m d : ℕ} {b : β → E} {x : Fin m → J → E} {a : J → E}

namespace source

open IntermediateField

def base (b : β → E) (x : Fin m → J → E) (a : J → E) (j : β) : source b x a :=
  ⟨b j,subset_adjoin _ _ (.inl (.inl (Set.mem_range_self _)))⟩

def pts (b : β → E) (x : Fin m → J → E) (a : J → E) (i : Fin m) (k : J) : source b x a :=
  ⟨x i k,subset_adjoin _ _ (.inl (.inr ⟨(i,k),rfl⟩))⟩

def refPt (b : β → E) (x : Fin m → J → E) (a : J → E) (k : J) : source b x a :=
  ⟨a k,subset_adjoin _ _ (.inr (Set.mem_range_self _))⟩

lemma generate : source (base b x a) (pts b x a) (refPt b x a) = ⊤ := by
  let G := source b x a
  apply IntermediateField.map_injective G.val
  erw [source,IntermediateField.adjoin_map,entries,Set.image_union,Set.image_union,
    ← Set.range_comp,← Set.range_comp,← Set.range_comp]
  change G = IntermediateField.map G.val ⊤
  ext t
  rw [IntermediateField.mem_map]
  exact ⟨fun ht => ⟨⟨t,ht⟩,trivial,rfl⟩,fun ⟨y,_,e⟩ => e ▸ y.property⟩

lemma finite [Fintype β] : Algebra.EssFiniteType ℚ (source b x a) :=
  IntermediateField.essFiniteType_iff.mpr (fg_adjoin_of_finite
    (((Set.finite_range b).union (Set.finite_range (Function.uncurry x))).union (Set.finite_range a)))

lemma system (h : Frame d b x a) (e : shared ℓ x a) (n : ∀ i k, x i k ≠ 0) :
    System ℓ d (base b x a) (pts b x a) (refPt b x a) := by
  let G := source b x a
  exact ⟨Frame.descend G.val h,shared.descend G.val e,
    fun i k he => n i k (congrArg G.val he |>.trans (map_zero _)),generate⟩

end source

end PowerMoment
