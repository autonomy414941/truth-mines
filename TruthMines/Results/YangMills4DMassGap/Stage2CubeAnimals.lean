/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.YangMills4DMassGap.Stage2AnimalCount
public import TruthMines.Results.YangMills4DMassGap.CenterCoverChessboardBridge

/-! # Actual dual-cube connected support in the four-dimensional torus

A positive three-cell is indexed by its base vertex and missing
coordinate. Its two incident top cells give a literal finite neighbor
enumeration. This suffices to cover every large connected monopole
cluster by a fixed-size animal in the original joint measure.
-/

@[expose] public noncomputable section
namespace TruthMines.Results.YangMills4DMassGap.Stage2

open TruthMines.Core.MeasureTheory.GaugeTheory
open TruthMines.Results.YangMills4DMassGap.CenterCover
open MeasureTheory Finset
open scoped Classical BigOperators

abbrev Cube3 (L : Fin 4 → ℕ) := Site4D L × Fin 4

variable {L : Fin 4 → ℕ} [∀ i, NeZero (L i)]

/-- Backward shift in the missing coordinate. -/
def previousSite (x : Site4D L) (i : Fin 4) : Site4D L :=
  Function.update x i (x i-1)

omit [∀ i, NeZero (L i)] in
theorem shift_previousSite (x : Site4D L) (i : Fin 4) :
    shiftSite (previousSite x i) i=x := by
  funext j
  by_cases h : j=i
  · subst j; simp [shiftSite,previousSite]
  · simp [shiftSite,previousSite,Function.update_of_ne h]

omit [∀ i, NeZero (L i)] in
theorem previous_shiftSite (x : Site4D L) (i : Fin 4) :
    previousSite (shiftSite x i) i=x := by
  funext j
  by_cases h : j=i
  · subst j; simp [shiftSite,previousSite]
  · simp [shiftSite,previousSite,Function.update_of_ne h]

/-- The two top cells having the actual cube as a face. -/
def incidentTopCells (c : Cube3 L) : Finset (Site4D L) :=
  {c.1,previousSite c.1 c.2}

/-- Eight actual oriented positive three-faces of the top cube:
the low and high face in each missing direction. -/
def topFacets (x : Site4D L) : Finset (Cube3 L) :=
  (univ : Finset (Fin 4)).biUnion (fun i => {(x,i),(shiftSite x i,i)})

omit [∀ i, NeZero (L i)] in
theorem mem_topFacets_iff (x : Site4D L) (c : Cube3 L) :
    c∈topFacets x ↔ x∈incidentTopCells c := by
  rcases c with ⟨z,i⟩
  constructor
  · intro h
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp h
    simp only [mem_insert,mem_singleton,Prod.mk.injEq] at hj
    rcases hj with ⟨h,rfl⟩|⟨h,rfl⟩
    · simp [incidentTopCells,h]
    · subst z; simp [incidentTopCells,previous_shiftSite]
  · intro h
    refine mem_biUnion.mpr ⟨i,mem_univ _,?_⟩
    simp only [incidentTopCells,mem_insert,mem_singleton] at h
    rcases h with rfl|rfl
    · simp
    · simp [shift_previousSite]

/-- Share a literal common four-cell, excluding self adjacency. -/
def cubeGraph (L : Fin 4 → ℕ) [∀ i, NeZero (L i)] : SimpleGraph (Cube3 L) where
  Adj a b := a≠b ∧ ∃ x, x∈incidentTopCells a ∧ x∈incidentTopCells b
  symm := ⟨by rintro a b ⟨h,x,ha,hb⟩; exact ⟨h.symm,x,hb,ha⟩⟩
  loopless := ⟨by intro a h; exact h.1 rfl⟩

def cubeNeighborCover (c : Cube3 L) : Finset (Cube3 L) :=
  (incidentTopCells c).biUnion topFacets

theorem cubeNeighborCover_adj {a b : Cube3 L} (h : (cubeGraph L).Adj a b) :
    b∈cubeNeighborCover a := by
  obtain ⟨_,x,ha,hb⟩ := h
  exact mem_biUnion.mpr ⟨x,ha,(mem_topFacets_iff x b).2 hb⟩

omit [∀ i, NeZero (L i)] in
theorem cubeNeighborCover_card (c : Cube3 L) : (cubeNeighborCover c).card≤16 := by
  have htop (x : Site4D L) : (topFacets x).card ≤ 8 := by
    unfold topFacets
    exact (card_biUnion_le_card_mul _ _ 2 (fun i _=>card_le_two)).trans (by decide)
  unfold cubeNeighborCover
  exact (card_biUnion_le_card_mul _ _ 8 (fun x _=>htop x)).trans
    (Nat.mul_le_mul_right 8 card_le_two)

/-- Literal δ² charge on the actual three-cell, from the joint auxiliary
central plaquette cochain rather than the hard-sign classifier. -/
def chargedCube {A : Type*} [AddCommGroup A] (σ : Plaquette4D L → A)
    (c : Cube3 L) : Prop :=
  monopoleHom σ (univ.erase c.2) c.1 ≠ 0

/-- A bad configuration has a connected subset of more than n charged
cubes. This captures a connected component of that size in the actual
dual graph. -/
def largeMonopoleEvent {X A : Type*} [AddCommGroup A]
    (σ : X → Plaquette4D L → A) (n : ℕ) : Set X :=
  {x | ∃ C : Finset (Cube3 L), n < C.card ∧
    ((cubeGraph L).induce (C : Set (Cube3 L))).Connected ∧
    ∀ c∈C, chargedCube (σ x) c}

/-- If the actual central-cochain charge events are measurable, the
finite connected-cluster event is measurable as well. -/
theorem measurableSet_largeMonopoleEvent {X A : Type*} [MeasurableSpace X]
    [AddCommGroup A] (σ : X → Plaquette4D L → A) (n : ℕ)
    (hE : ∀ c : Cube3 L, MeasurableSet {x | chargedCube (σ x) c}) :
    MeasurableSet (largeMonopoleEvent σ n) := by
  have he : largeMonopoleEvent σ n =
      ⋃ C : Finset (Cube3 L), ⋃ _ : n<C.card ∧
        ((cubeGraph L).induce (C : Set (Cube3 L))).Connected,
          selectedEvents (fun c=>{x | chargedCube (σ x) c}) C := by
    ext x
    simp only [largeMonopoleEvent,Set.mem_ofPred_eq,Set.mem_iUnion,selectedEvents,Set.mem_iInter]
    constructor
    · rintro ⟨C,h1,h2,h3⟩
      exact ⟨C,⟨h1,h2⟩,h3⟩
    · rintro ⟨C,⟨h1,h2⟩,h3⟩
      exact ⟨C,h1,h2,h3⟩
  rw [he]
  refine MeasurableSet.iUnion fun C=>MeasurableSet.iUnion fun _=>?_
  exact MeasurableSet.biInter C.finite_toSet.countable (fun c _=>hE c)

/-- Actual connected-event cover by a fixed-size finite growth list. -/
theorem largeMonopoleEvent_subset {X A : Type*} [AddCommGroup A]
    (σ : X → Plaquette4D L → A) (n : ℕ) :
    largeMonopoleEvent σ n ⊆ ⋃ s ∈ grownAnimals cubeNeighborCover n,
      selectedEvents (fun c => {x | chargedCube (σ x) c}) s := by
  intro x hx
  obtain ⟨C,hcard,hconn,hcharg⟩ := hx
  obtain ⟨s,hs,hsub⟩ := connected_contains_grown (cubeGraph L) cubeNeighborCover
    (fun _ _ h=>cubeNeighborCover_adj h) C hconn n (by omega)
  refine Set.mem_iUnion.2 ⟨s,Set.mem_iUnion.2 ⟨hs,?_⟩⟩
  simp only [selectedEvents,Set.mem_iInter,Set.mem_ofPred_eq]
  exact fun c hc=>hcharg c (hsub hc)

/-- Growth count linear in actual lattice volume, with a fixed n-only
constant (a crude factorial bound is sufficient at fixed n). -/
theorem cubeAnimalCount (n : ℕ) :
    (grownAnimals (cubeNeighborCover (L:=L)) n).card ≤
      Fintype.card (Site4D L)*(4*(16^n*n.factorial)) := by
  have h := grownAnimals_count (cubeNeighborCover (L:=L)) 16 cubeNeighborCover_card n
  rw [Fintype.card_prod,Fintype.card_fin,mul_assoc] at h
  exact h

/-- Actual joint-law probability of a cluster with more than n cubes.
The Peierls event bound is retained on the actual central-cochain
events (and not asserted for hard-sign events instead). -/
theorem largeMonopole_probability_bound {X A : Type*} [MeasurableSpace X]
    [AddCommGroup A] (μ : Measure X) [IsProbabilityMeasure μ]
    (σ : X → Plaquette4D L → A) (n : ℕ) {P : ℝ} (hP : 0≤P)
    (hpeierls : ∀ s : Finset (Cube3 L), s.card=n+1 →
      μ.real (selectedEvents (fun c => {x | chargedCube (σ x) c}) s)≤P) :
    μ.real (largeMonopoleEvent σ n) ≤
      (Fintype.card (Site4D L) : ℝ)*(4*(16^n*n.factorial):ℕ)*P := by
  have hc : ((grownAnimals (cubeNeighborCover (L:=L)) n).card : ℝ) ≤
      (Fintype.card (Site4D L) : ℝ)*(4*(16^n*n.factorial):ℕ) := by
    exact_mod_cast cubeAnimalCount (L:=L) n
  have he := peierls_animals μ (fun c : Cube3 L => {x | chargedCube (σ x) c})
    (grownAnimals cubeNeighborCover n) (z:=P) (n:=1) _ hc
    (fun s hs=>by simpa using hpeierls s (grownAnimals_card _ _ s hs)) hP
  simpa using (measureReal_mono (μ:=μ) (largeMonopoleEvent_subset σ n) (measure_ne_top μ _)).trans he

end TruthMines.Results.YangMills4DMassGap.Stage2
