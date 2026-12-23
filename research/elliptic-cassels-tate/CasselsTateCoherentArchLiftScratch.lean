import CasselsGlobalBrauerReciprocityScratch
import TruthMines.Core.NumberTheory.Transcendence.Shared.QbarEmbedding

set_option autoImplicit false
noncomputable section

namespace CasselsTateCoherentArchLiftScratch

open TruthMines.Core.NumberTheory TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Transcendence
open CasselsGlobalBrauerReciprocityScratch
open NumberField InfinitePlace

variable {K L T : IntermediateField ℚ ℂ} [NumberField K] [NumberField L] [NumberField T]

/-- Fix an embedding of the single algebraic closure above each
base infinite place, once for every finite Galois stage. -/
def closureArchEmbedding (v : InfinitePlace K) : qbar →+* ℂ :=
  (exists_embedding_comp K (inclAlg K) v.embedding).choose

theorem closureArchEmbedding_comp (v : InfinitePlace K) :
    (closureArchEmbedding v).comp (inclAlg K) = v.embedding :=
  (exists_embedding_comp K (inclAlg K) v.embedding).choose_spec

def coherentArchLift (h : K ≤ L) : ArchLift h := fun v =>
  ⟨InfinitePlace.mk ((closureArchEmbedding v).comp (inclAlg L)),by
    rw [Place.comap_inf, InfinitePlace.comap_mk, RingHom.comp_assoc]
    have hi : (inclAlg L).comp (inc h) = inclAlg K := RingHom.ext fun _ => rfl
    rw [hi,closureArchEmbedding_comp,InfinitePlace.mk_embedding]⟩

/-- Taking the upper place commutes with every intermediate
number field restriction. -/
theorem coherentArchLift_comap (h : K ≤ L) (h' : L ≤ T) (v : InfinitePlace K) :
    (Place.inf (coherentArchLift (h.trans h') v).val).comap (inc h') =
      Place.inf (coherentArchLift h v).val := by
  change (Place.inf (InfinitePlace.mk ((closureArchEmbedding v).comp (inclAlg T)))).comap
    (inc h') = Place.inf (InfinitePlace.mk ((closureArchEmbedding v).comp (inclAlg L)))
  rw [Place.comap_inf, InfinitePlace.comap_mk, RingHom.comp_assoc]
  congr 3

#print axioms coherentArchLift_comap

end CasselsTateCoherentArchLiftScratch
