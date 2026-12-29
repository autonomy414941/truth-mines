module
public import WCCResearch.PolishWitness
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Data.Nat.Pairing

/-!
# Borel witness relations over a possibly nonseparable data space

Code any Borel predicate and its complement by projections of Gδ sets on a
single extra Baire space. The base need only be metrizable. This allows
countably many geometric observations whose dependence is Borel.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000

open Set Filter Topology TopologicalSpace
namespace TruthMines.Results.WeakCosmicCensorship.Weighted.Slices

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

abbrev Stream := ℕ → ℕ

def Coded (S : Set X) : Prop :=
  ∃ A : Set (X × Stream), IsGδ A ∧ ∀ x, x ∈ S ↔ ∃ u, (x,u) ∈ A

theorem coded_gdelta {S : Set X} (h : IsGδ S) : Coded S :=
  ⟨Prod.fst ⁻¹' S,h.preimage continuous_fst,
    fun _ => ⟨fun hx => ⟨fun _ => 0,hx⟩,fun ⟨_,hx⟩ => hx⟩⟩

theorem coded_iInter {S : ℕ → Set X} (h : ∀ n, Coded (S n)) :
    Coded (⋂ n, S n) := by
  choose A hA he using h
  let read (n : ℕ) (p : X × Stream) : X × Stream :=
    (p.1,fun k => p.2 (Nat.pair n k))
  have hc (n : ℕ) : Continuous (read n) :=
    continuous_fst.prodMk (continuous_pi fun k =>
      (continuous_apply (Nat.pair n k)).comp continuous_snd)
  refine ⟨⋂ n, read n ⁻¹' A n, IsGδ.iInter fun n => (hA n).preimage (hc n),?_⟩
  intro x
  simp only [mem_iInter,mem_preimage]
  constructor
  · intro hx
    choose u hu using fun n => (he n x).mp (hx n)
    refine ⟨fun k => u (Nat.unpair k).1 (Nat.unpair k).2, fun n => ?_⟩
    simpa only [read,Nat.unpair_pair] using hu n
  · rintro ⟨u,hu⟩ n
    exact (he n x).mpr ⟨_,hu n⟩

theorem coded_iUnion {S : ℕ → Set X} (h : ∀ n, Coded (S n)) :
    Coded (⋃ n, S n) := by
  choose A hA he using h
  let tail (p : X × Stream) : X × Stream := (p.1,fun k => p.2 (k+1))
  have ht : Continuous tail := continuous_fst.prodMk (continuous_pi fun k =>
    (continuous_apply (k+1)).comp continuous_snd)
  have hn (n : ℕ) : IsOpen {p : X × Stream | p.2 0 ≠ n} :=
    isOpen_ne_fun ((continuous_apply 0).comp continuous_snd) continuous_const
  refine ⟨⋂ n, {p : X × Stream | p.2 0 ≠ n} ∪ tail ⁻¹' A n,
    IsGδ.iInter fun n => (hn n).isGδ.union ((hA n).preimage ht),?_⟩
  intro x
  simp only [mem_iUnion,mem_iInter,mem_union,mem_ofPred_eq,mem_preimage]
  constructor
  · rintro ⟨n,hx⟩
    obtain ⟨u,hu⟩ := (he n x).mp hx
    refine ⟨fun k => Nat.casesOn (motive := fun _ => ℕ) k n u, fun m => ?_⟩
    by_cases hnm : n = m
    · subst m
      exact Or.inr hu
    · exact Or.inl hnm
  · rintro ⟨u,hu⟩
    exact ⟨u 0,(he (u 0) x).mpr ⟨_,(hu (u 0)).resolve_left (not_not.mpr rfl)⟩⟩

theorem borel_coded [MetrizableSpace X] {S : Set X} (h : @MeasurableSet X (borel X) S) :
    Coded S ∧ Coded Sᶜ := by
  change MeasurableSpace.GenerateMeasurable {s : Set X | IsOpen s} S at h
  induction h with
  | basic s hs =>
    change IsOpen s at hs
    exact ⟨coded_gdelta hs.isGδ,coded_gdelta hs.isClosed_compl.isGδ⟩
  | empty =>
    exact ⟨coded_gdelta isOpen_empty.isGδ,coded_gdelta isOpen_empty.isClosed_compl.isGδ⟩
  | compl _ _ ih => exact ⟨ih.2,by rw [compl_compl]; exact ih.1⟩
  | iUnion _ _ ih =>
    rw [compl_iUnion]
    exact ⟨coded_iUnion fun n => (ih n).1,coded_iInter fun n => (ih n).2⟩

theorem projection_borel [MetrizableSpace X] [IsCompletelyMetrizableSpace Y]
    [SecondCountableTopology Y] {S : Set (X × Y)}
    (h : @MeasurableSet (X × Y) (borel (X × Y)) S) :
    BaireMeasurableSet {x : X | ∃ y, (x,y) ∈ S} := by
  obtain ⟨A,hA,he⟩ := (borel_coded h).1
  let f (p : X × Y × Stream) := ((p.1,p.2.1),p.2.2)
  have hf : Continuous f := (continuous_fst.prodMk continuous_snd.fst).prodMk continuous_snd.snd
  have e : {x : X | ∃ y, (x,y) ∈ S} = {x : X | ∃ u : Y × Stream, (x,u) ∈ f ⁻¹' A} := by
    ext x
    simp only [mem_ofPred_eq,he,Prod.exists,mem_preimage,f]
  rw [e]
  exact projection_gdelta (hA.preimage hf)

end TruthMines.Results.WeakCosmicCensorship.Weighted.Slices
