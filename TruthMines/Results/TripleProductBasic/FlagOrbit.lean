/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.Frames
public import TruthMines.Results.TripleProductBasic.Statement.Quotient

/-!
# Spherical orbits in the left unipotent quotient

Their exponents can be read from any tuple of representatives.
-/

noncomputable section

namespace TruthMines.Results.TripleProductBasic

open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.RankinSelberg
open MeasureTheory

variable {K : Type} [Field K] [NumberField K] (v : FinPlace K)

open scoped Classical
open Finset

variable {v}

open TruthMines.Core.MeasureTheory.InverseCoset
open TruthMines.Core.MeasureTheory.CompactOpenWeil

public lemma choice_flags (v : FinPlace K) : ∃ L, representatives v L := by
  choose g hg using inverseCoset_surj (Gn.N 3 (LocalField v))
  exact ⟨fun b i => g (b i),fun b i => hg (b i)⟩

@[expose] public def flagBox (v : FinPlace K) (m : Exponents) : Set (Flags v) :=
  Set.univ.pi fun i => iwasawaQuotientOrbit v (m i)

public lemma flag_measurable (v : FinPlace K) (m : Exponents) :
    MeasurableSet (flagBox v m) :=
  (measurableSet_pi (Set.countable_univ)).mpr
    (.inl fun i _ => (isOpen_iwasawaQuotientOrbit v (m i)).measurableSet)

public lemma flag_mem {b : Flags v} {L : Flags v → Groups v} (hL : representatives v L)
    {u : Uppers v} {m : Exponents} {k : CompactFactors v} (he : L b = matrixTuple u m k)
    (m' : Exponents) :
    b ∈ flagBox v m' ↔ m = m' := by
  have hb (i : B) : b i ∈ iwasawaQuotientOrbit v (m i) := by
    refine (mem_iwasawaQuotientOrbit_iff _ _ _).mpr ⟨k i,?_⟩
    have h := hL b i
    rw [he,matrixTuple,mul_assoc,leftUnipotentProjection,inverseCoset_subgroup_mul] at h
    exact h
  rw [flagBox,Set.mem_univ_pi]
  refine ⟨fun h => funext fun i => ?_,fun e => e ▸ hb⟩
  by_contra hn
  exact Set.disjoint_left.mp ((iwasawaQuotientOrbit_partition v).1 hn) (hb i) (h i)

end TruthMines.Results.TripleProductBasic
