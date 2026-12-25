module

public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonPolymer.HaarActivity
public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonPolymer.ConnectedPartition

/-! Exact identification of the native complex Wilson partition with
the existing compatible polymer system, via independence of disjoint
actual link supports and the canonical occupied components. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
open Set Finset SimpleGraph
open scoped BigOperators
open TruthMines.Core.MeasureTheory.GaugeTheory
open TruthMines.Core.MeasureTheory.GaugeTheory.WilsonGradient
open TruthMines.Core.MeasureTheory.GaugeTheory.CenterFlux.Vortex
open TruthMines.Core.Probability.StatMech

namespace TruthMines.Core.MeasureTheory.GaugeTheory.WilsonPolymer

variable {L : Fin 4→ℕ} [∀ μ,NeZero (L μ)]

abbrev FacePolymer (L : Fin 4→ℕ) := ConnectedPolymer (faceGraph L)

theorem separated_faces_disjoint_links {A B : Finset (Plaquette4D L)}
    (h : separated (faceGraph L) A B) : Disjoint (occupiedLinks A) (occupiedLinks B) := by
  apply Finset.disjoint_left.mpr
  intro e he hf
  obtain ⟨p,hp,i,hi⟩ := (mem_occupiedLinks.mp he)
  obtain ⟨q,hq,j,hj⟩ := (mem_occupiedLinks.mp hf)
  have hne : p≠q := fun hEq=>Finset.disjoint_left.mp h.1 hp (hEq.symm ▸ hq)
  exact h.2 p hp q hq ⟨hne,i,j,hi.trans hj.symm⟩

/-- All occupied factors of any compatible family factor exactly under
the product Haar measure. -/
theorem occupiedActivity_unionPolymers (N : ℕ) (β : ℂ) (I : Finset (FacePolymer L))
    (hI : (incompatGraph (faceGraph L)).IsIndepSet (I : Set (FacePolymer L))) :
    occupiedActivity N β (unionPolymers (faceGraph L) I)=∏ P∈I,occupiedActivity N β P.val := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [unionPolymers]
  | @insert P I hPI ih =>
    have hI' : (incompatGraph (faceGraph L)).IsIndepSet (I : Set (FacePolymer L)) := by
      rw [SimpleGraph.isIndepSet_iff] at hI ⊢
      exact fun Q hQ R hR hne=>hI (Finset.mem_insert_of_mem hQ) (Finset.mem_insert_of_mem hR) hne
    have hSepQ (Q : FacePolymer L) (hQ : Q∈I) : separated (faceGraph L) P.val Q.val :=
      separated_of_indep _ hI (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem hQ)
        (fun he=>hPI (he.symm ▸ hQ))
    have hSep : separated (faceGraph L) P.val (unionPolymers (faceGraph L) I) := by
      refine ⟨Finset.disjoint_left.mpr ?_,?_⟩
      · intro p hp hp'
        obtain ⟨Q,hQ,hpQ⟩ := Finset.mem_biUnion.mp hp'
        exact Finset.disjoint_left.mp (hSepQ Q hQ).1 hp hpQ
      · intro p hp q hq
        obtain ⟨Q,hQ,hqQ⟩ := Finset.mem_biUnion.mp hq
        exact (hSepQ Q hQ).2 p hp q hqQ
    rw [show unionPolymers (faceGraph L) (insert P I)=P.val∪unionPolymers (faceGraph L) I from by
      simp [unionPolymers,Finset.biUnion_insert],occupiedActivity_union_of_disjoint β _ _ hSep.1
        (separated_faces_disjoint_links hSep),Finset.prod_insert hPI,ih hI']

/-- The actual Wilson complex partition is precisely the polymer
partition on all connected plaquette sets inside the given domain. -/
theorem complexWilsonPartition_eq_polymerPartition (N : ℕ) (β : ℂ) (A : Finset (Plaquette4D L)) :
    complexWilsonPartition N β A=
      polymerPartition (incompatGraph (faceGraph L)) (polymersIn (faceGraph L) A)
        (fun P=>occupiedActivity N β P.val) := by
  rw [complexWilsonPartition_eq_sum]
  apply sum_occupied_eq_polymerPartition
  intro B
  simpa only [union_connectedComponents] using occupiedActivity_unionPolymers N β
    (connectedComponents (faceGraph L) B) (connectedComponents_indep (faceGraph L) B)

end TruthMines.Core.MeasureTheory.GaugeTheory.WilsonPolymer
