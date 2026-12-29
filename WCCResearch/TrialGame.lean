module
public import WCCResearch.ReferencePatches

/-!
# A well-founded obstruction on countable data and parameter bases

The table has three natural-number indices. A reply must certify the
requested finite test through a smaller reference patch at one selected
point of a smaller data patch. The next challenge can be anywhere in
that smaller data patch.
Loss is defined inductively, allowing arbitrary well-founded depth.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000

open Set Filter Topology TopologicalSpace
namespace TruthMines.Results.WeakCosmicCensorship.Weighted.Slices

variable {M Y : Type*} [TopologicalSpace M] [MetricSpace Y]
    {d : ℕ → Set M} {b : ℕ → Set Y} {U : ℕ → Set (M × Y)}

def Inside (d : ℕ → Set M) (v k : ℕ) : Prop := (d v).Nonempty ∧ d v ⊆ d k

abbrev Table := ℕ → ℕ → ℕ → Prop

def certified (d : ℕ → Set M) (b : ℕ → Set Y) (U : ℕ → Set (M × Y)) : Table :=
  fun n w j => ∀ x ∈ d w, ∀ y ∈ closure (b j), (x,y) ∈ U n

def marked (d : ℕ → Set M) (m : ℕ → M) : Prop :=
  ∀ w, (d w).Nonempty → m w ∈ d w

def pointTable (m : ℕ → M) (b : ℕ → Set Y) (U : ℕ → Set (M × Y)) : Table :=
  fun n w j => m w ∈ fits (U n) (b j)

def Reply (d : ℕ → Set M) (b : ℕ → Set Y) (C : Table) (v i n w j : ℕ) : Prop :=
  Inside d w v ∧ Refine n (b i) (b j) ∧ C n w j

/-- An adversary can select a smaller nonempty data patch and a length
such that every permitted reply already loses. -/
inductive Loses (d : ℕ → Set M) (b : ℕ → Set Y) (C : Table) : ℕ → ℕ → Prop
  | step (k i v n : ℕ) (hv : Inside d v k)
      (all : ∀ w j, Reply d b C v i n w j → Loses d b C w j) : Loses d b C k i

def Blocked (d : ℕ → Set M) (b : ℕ → Set Y) (C : Table) : Prop :=
  ∃ v, (d v).Nonempty ∧ ∀ k i, Inside d k v → Loses d b C k i

omit [TopologicalSpace M] in
theorem can_reply {C : Table} {k i : ℕ} (h : ¬Loses d b C k i)
    (v n : ℕ) (hv : Inside d v k) :
    ∃ w j, Reply d b C v i n w j ∧ ¬Loses d b C w j := by
  by_contra! hf
  exact h (.step k i v n hv hf)

def surviving (d : ℕ → Set M) (b : ℕ → Set Y) (C : Table) (i : ℕ) :=
  ⋃ k ∈ {k | ¬Loses d b C k i}, d k

theorem basic_inside (hd : IsTopologicalBasis (range d)) {V : Set M}
    (hv : IsOpen V) (hne : V.Nonempty) :
    ∃ k, (d k).Nonempty ∧ d k ⊆ V := by
  obtain ⟨x,hx⟩ := hne
  obtain ⟨_,⟨k,rfl⟩,h1,h2⟩ := hd.exists_subset_of_mem_open hx hv
  exact ⟨k,⟨x,h1⟩,h2⟩

theorem survive_moves (hd : IsTopologicalBasis (range d))
    {C : Table} (hc : ∀ n w j, (d w).Nonempty → C n w j →
      (d w ∩ fits (U n) (b j)).Nonempty)
    (n i : ℕ) : surviving d b C i ⊆
    closure (univ ∩ moves (surviving d b C) (U n) b n i) := by
  have ho (k : ℕ) := hd.isOpen (mem_range_self k)
  · intro x hx
    obtain ⟨k,hk,hx'⟩ := mem_iUnion₂.mp hx
    apply mem_closure_iff.mpr
    intro V hv hvx
    obtain ⟨v,hn,hs⟩ := basic_inside hd (hv.inter (ho k)) ⟨x,hvx,hx'⟩
    obtain ⟨w,j,⟨⟨hw',hw⟩,hr,ht⟩,hj⟩ :=
      can_reply hk v n ⟨hn,hs.trans inter_subset_right⟩
    obtain ⟨z,hz,hzf⟩ := hc n w j hw' ht
    exact ⟨z,(hs (hw hz)).1,mem_univ _,mem_iUnion₂.mpr
      ⟨j,hr,hzf,mem_iUnion₂.mpr ⟨w,hj,hz⟩⟩⟩

theorem patches_of_not_blocked (hd : IsTopologicalBasis (range d))
    {C : Table} (hc : ∀ n w j, (d w).Nonempty → C n w j →
      (d w ∩ fits (U n) (b j)).Nonempty)
    (h : ¬Blocked d b C) :
    OpenPatches univ b U := by
  let O := surviving d b C
  have ho (k : ℕ) := hd.isOpen (mem_range_self k)
  refine ⟨O,fun _ => isOpen_iUnion fun k => isOpen_iUnion fun _ => ho k,?_,?_⟩
  · apply dense_iff_inter_open.mpr
    intro V hv hn
    obtain ⟨v,hv',hs⟩ := basic_inside hd hv hn
    have e : ¬∀ k i, Inside d k v → Loses d b C k i := fun e => h ⟨v,hv',e⟩
    push Not at e
    obtain ⟨k,i,⟨⟨x,hx⟩,hk⟩,hi⟩ := e
    exact ⟨x,hs (hk hx),mem_iUnion.mpr ⟨i,mem_iUnion₂.mpr ⟨k,hi,hx⟩⟩⟩
  · exact survive_moves hd hc

theorem survive_success [CompleteSpace Y] (hd : IsTopologicalBasis (range d))
    {C : Table} (hc : ∀ n w j, (d w).Nonempty → C n w j →
      (d w ∩ fits (U n) (b j)).Nonempty) :
    ∀ᶠ x in residual M, x ∈ ⋃ i, surviving d b C i → x ∈ meetsAll U := by
  apply meetsAll_where _ (survive_moves hd hc)
  exact fun _ => isOpen_iUnion fun k => isOpen_iUnion fun _ => hd.isOpen (mem_range_self k)

theorem loses_in_failure [BaireSpace M] [CompleteSpace Y]
    (hd : IsTopologicalBasis (range d))
    {C : Table} (hc : ∀ n w j, (d w).Nonempty → C n w j →
      (d w ∩ fits (U n) (b j)).Nonempty)
    {V : Set M} (hv : IsOpen V)
    (hf : ∀ᶠ x in residual M, x ∈ V → x ∉ meetsAll U)
    {k : ℕ} (hk : (d k ∩ V).Nonempty) (i : ℕ) : Loses d b C k i := by
  by_contra h
  obtain ⟨x,⟨hx,hx'⟩,hs,hn⟩ :=
    (dense_of_mem_residual (inter_mem (survive_success hd hc) hf)).inter_open_nonempty _
      ((hd.isOpen (mem_range_self k)).inter hv) hk
  exact hn hx' (hs (mem_iUnion.mpr ⟨i,mem_iUnion₂.mpr ⟨k,h,hx⟩⟩))

theorem loses_no_subset (hd : IsTopologicalBasis (range d))
    {C : Table} (hc : ∀ n w j, (d w).Nonempty → certified d b U n w j → C n w j)
    {O : ℕ → Set M} (ho : ∀ i, IsOpen (O i))
    (hr : ∀ n i, O i ⊆ closure (univ ∩ moves O (U n) b n i)) {k i : ℕ}
    (h : Loses d b C k i) :
    ¬d k ⊆ O i := by
  induction h with
  | step k i v n hv _ ih =>
    intro hs
    obtain ⟨x,hx⟩ := hv.1
    obtain ⟨z,hz,_,hz'⟩ := mem_closure_iff.mp (hr n i (hs (hv.2 hx))) _
      (hd.isOpen (mem_range_self v)) hx
    obtain ⟨j,hj,hf,hoj⟩ := mem_iUnion₂.mp hz'
    obtain ⟨w,hw,hw'⟩ := basic_inside hd
      ((hd.isOpen (mem_range_self v)).inter (isOpen_interior.inter (ho j))) ⟨z,hz,hf,hoj⟩
    exact ih w j ⟨⟨hw,hw'.trans inter_subset_left⟩,hj,
      hc n w j hw fun _ h' => interior_subset (hw' h').2.1⟩ (fun _ h' => (hw' h').2.2)

theorem not_blocked_of_patches (hd : IsTopologicalBasis (range d))
    {C : Table} (hc : ∀ n w j, (d w).Nonempty → certified d b U n w j → C n w j)
    (h : OpenPatches univ b U) : ¬Blocked d b C := by
  obtain ⟨O,ho,hD,hr⟩ := h
  rintro ⟨v,hv,hk⟩
  have hv' := hd.isOpen (mem_range_self v)
  obtain ⟨x,hx,hx'⟩ := hD.inter_open_nonempty _ hv' hv
  obtain ⟨i,hi⟩ := mem_iUnion.mp hx'
  obtain ⟨k,hn,hs⟩ := basic_inside hd (hv'.inter (ho i)) ⟨x,hx,hi⟩
  exact loses_no_subset hd hc ho hr (hk k i ⟨hn,hs.trans inter_subset_left⟩)
    (hs.trans inter_subset_right)

theorem not_blocked_iff [BaireSpace M] [MetrizableSpace M] [CompleteSpace Y]
    (hd : IsTopologicalBasis (range d)) (hb : IsTopologicalBasis (range b))
    (hu : ∀ n, IsOpen (U n)) :
    ¬Blocked d b (certified d b U) ↔ meetsAll U ∈ residual M := by
  rw [← patches_iff dense_univ hb hu]
  refine ⟨patches_of_not_blocked hd ?_,not_blocked_of_patches hd (fun _ _ _ _ => id)⟩
  rintro n w j ⟨x,hx⟩ ht
  exact ⟨x,hx,interior_maximal ht (hd.isOpen (mem_range_self w)) hx⟩

theorem pointTable_iff [BaireSpace M] [MetrizableSpace M] [CompleteSpace Y]
    (hd : IsTopologicalBasis (range d)) (hb : IsTopologicalBasis (range b))
    (hu : ∀ n, IsOpen (U n)) {m : ℕ → M} (hm : marked d m) :
    ¬Blocked d b (pointTable m b U) ↔ meetsAll U ∈ residual M := by
  rw [← patches_iff dense_univ hb hu]
  refine ⟨patches_of_not_blocked hd ?_,not_blocked_of_patches hd ?_⟩
  · exact fun _ w _ hw hc => ⟨m w,hm w hw,hc⟩
  · intro n w j hw hc
    exact interior_maximal hc (hd.isOpen (mem_range_self w)) (hm w hw)

end TruthMines.Results.WeakCosmicCensorship.Weighted.Slices
