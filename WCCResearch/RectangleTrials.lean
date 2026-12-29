module
public import WCCResearch.LetterTrials
public import Mathlib.Data.Nat.Pairing

/-!
# One rectangular test per label

Distinguish a countable list of data and witness rectangles at each
precision. Reply labels carry one chosen rectangle and one witness
neighborhood. Repetitions of either are harmless.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000

open Set Filter Topology TopologicalSpace
namespace TruthMines.Results.WeakCosmicCensorship.Weighted.Slices

variable {M Y : Type*} [TopologicalSpace M] [MetricSpace Y]

def rectangles (V : ℕ → ℕ → Set M) (W : ℕ → ℕ → Set Y) (n : ℕ) :=
  ⋃ r, V n r ×ˢ W n r

def labelPatch (b : ℕ → Set Y) (i : ℕ) := b (Nat.unpair i).2

def gate (V : ℕ → ℕ → Set M) (W : ℕ → ℕ → Set Y) (b : ℕ → Set Y) (n i : ℕ) :=
  {x | x ∈ V n (Nat.unpair i).1 ∧ closure (labelPatch b i) ⊆ W n (Nat.unpair i).1}

variable {V : ℕ → ℕ → Set M} {W : ℕ → ℕ → Set Y} {b : ℕ → Set Y}

theorem rectangles_open (hv : ∀ n r, IsOpen (V n r)) (hw : ∀ n r, IsOpen (W n r))
    (n : ℕ) : IsOpen (rectangles V W n) :=
  isOpen_iUnion fun r => (hv n r).prod (hw n r)

theorem gate_open (hv : ∀ n r, IsOpen (V n r)) (n i : ℕ) : IsOpen (gate V W b n i) := by
  apply isOpen_iff_forall_mem_open.mpr
  rintro x ⟨hx,hc⟩
  exact ⟨_,fun _ h => ⟨h,hc⟩,hv n (Nat.unpair i).1,hx⟩

theorem rectangle_labels (hv : ∀ n r, IsOpen (V n r)) (hw : ∀ n r, IsOpen (W n r))
    (hb : IsTopologicalBasis (range b)) :
    Labels (rectangles V W) (labelPatch b) (gate V W b) := by
  refine ⟨?_,gate_open hv,?_,?_⟩
  · intro y
    obtain ⟨_,⟨i,rfl⟩,hi,_⟩ := hb.exists_subset_of_mem_open (mem_univ y) isOpen_univ
    exact ⟨Nat.pair 0 i,by simpa only [labelPatch,Nat.unpair_pair] using hi⟩
  · rintro n j x ⟨hv',hc⟩ y hy
    exact mem_iUnion.mpr ⟨(Nat.unpair j).1,hv',hc hy⟩
  · intro n i x y hy h
    obtain ⟨r,hx,hy'⟩ := mem_iUnion.mp h
    have hopen := hb.isOpen (mem_range_self (f := b) (Nat.unpair i).2)
    let Z := (Prod.snd : ℝ × Y → Y) ⁻¹' W n r
    have hZ : IsOpen Z := (hw n r).preimage continuous_snd
    obtain ⟨k,hk,hyk,hfit⟩ := refine_at (x := (0:ℝ)) hb hZ hopen hy hy' n
    have hc : closure (b k) ⊆ W n r := fun _ hz => (interior_subset hfit) _ hz
    refine ⟨Nat.pair r k,?_⟩
    simp only [labelPatch,gate,Nat.unpair_pair,mem_ofPred_eq]
    exact ⟨hk,⟨hx,hc⟩,hyk⟩

omit [MetricSpace Y] [TopologicalSpace M] in
theorem meets_pullback {N : Type*} (f : N → M) (U : ℕ → Set (M × Y)) :
    meetsAll (fun n => (fun p : N × Y => (f p.1,p.2)) ⁻¹' U n) = f ⁻¹' meetsAll U := rfl

theorem Labels.pullback {N : Type*} [TopologicalSpace N] {f : N → M} (hf : Continuous f)
    {U : ℕ → Set (M × Y)} {T : ℕ → ℕ → Set M} (h : Labels U b T) :
    Labels (fun n => (fun p : N × Y => (f p.1,p.2)) ⁻¹' U n) b
      (fun n i => f ⁻¹' T n i) :=
  ⟨h.cover,fun n i => (h.opened n i).preimage hf,fun n i x => h.sound n i (f x),
    fun n i x => h.shrink n i (f x)⟩

end TruthMines.Results.WeakCosmicCensorship.Weighted.Slices
