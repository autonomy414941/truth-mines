import TruthMines.TwoCycleReset.Cycles

/-!
# The cycles of the distinguished letter

Every nonempty forward-invariant set contains a cycle, and distinct
cycles are disjoint. Thus an upper bound on the number of disjoint
nonempty forward-invariant sets counts cycles, including fixed points.
-/

open Finset TruthMines.CernyCubicResetBound TruthMines.TwoCycleReset

namespace TruthMines.BoundedCycleReset

variable {Q α ι : Type*} {A : Automaton Q α} {c : α} {R : ℕ}

def AtMostCycles (A : Automaton Q α) (c : α) (R : ℕ) : Prop :=
  ∀ (m : ℕ) (X : Fin m → Finset Q), (∀ i, Closed A c (X i)) →
    (∀ i j, i ≠ j → Disjoint (X i) (X j)) → m ≤ R

variable [Fintype Q] [DecidableEq Q]

structure Decomposition (A : Automaton Q α) (c : α) (X : ι → Finset Q) : Prop where
  cycle : ∀ i, Cycle A c (X i)
  sep : ∀ i j, i ≠ j → Disjoint (X i) (X j)
  cover : ∀ x, ∃ i, turn A c x (Fintype.card Q) ∈ X i

omit [Fintype Q] in
private lemma separate {S T : Finset Q} (h : Cycle A c S) (g : Cycle A c T)
    (e : S ≠ T) : Disjoint S T := by
  by_contra hn
  have hc : Closed A c (S ∩ T) := by
    refine ⟨not_disjoint_iff_nonempty_inter.mp hn,?_⟩
    intro x hx
    obtain ⟨hs,ht⟩ := mem_inter.mp hx
    exact mem_inter.mpr ⟨h.step _ hs,g.step _ ht⟩
  exact e ((h.minimal _ inter_subset_left hc).symm.trans (g.minimal _ inter_subset_right hc))

theorem AtMostCycles.decompose [Nonempty Q] (H : AtMostCycles A c R) :
    ∃ m : ℕ, 0 < m ∧ m ≤ R ∧ ∃ X : Fin m → Finset Q, Decomposition A c X := by
  classical
  let S := (univ : Finset Q).powerset.filter (Cycle A c)
  let U := S.biUnion id
  have hm (Y : Finset Q) : Y ∈ S ↔ Cycle A c Y := by simp [S]
  have sub (Y) (hY : Cycle A c Y) : Y ⊆ U :=
    fun x hx => mem_biUnion.mpr ⟨Y,(hm _).mpr hY,hx⟩
  obtain ⟨Y,_,hY⟩ := extract_cycle (A := A) (c := c) (X := univ)
    ⟨univ_nonempty,fun _ _ => mem_univ _⟩
  have hU : Closed A c U := by
    refine ⟨hY.nonempty.mono (sub Y hY),?_⟩
    intro x hx
    obtain ⟨Z,hz,hx⟩ := mem_biUnion.mp hx
    exact sub Z ((hm _).mp hz) (((hm _).mp hz).step x hx)
  have he (x) : turn A c x (Fintype.card Q) ∈ U := by
    apply enters hU _ x
    intro Z hZ hd
    obtain ⟨W,hw,hW⟩ := extract_cycle hZ
    obtain ⟨y,hy⟩ := hW.nonempty
    exact disjoint_left.mp hd (sub W hW hy) (hw hy)
  let e := (Fintype.equivFin S).symm
  let X := fun i => (e i).val
  have hX (i) : Cycle A c (X i) := (hm _).mp (e i).property
  have hd (i j) (h : i ≠ j) : Disjoint (X i) (X j) :=
    separate (hX i) (hX j) (fun d => h (e.injective (Subtype.ext d)))
  have hp : 0 < Fintype.card S := Fintype.card_pos_iff.mpr ⟨⟨Y,(hm _).mpr hY⟩⟩
  refine ⟨_,hp,H _ X (fun i => (hX i).toClosed) hd,X,hX,hd,?_⟩
  intro x
  obtain ⟨Z,hz,hx⟩ := mem_biUnion.mp (he x)
  obtain ⟨i,hi⟩ := e.surjective ⟨Z,hz⟩
  exact ⟨i,by unfold X; rw [hi]; exact hx⟩

lemma AtMostCycles.sink (H : AtMostCycles A c R) : AtMostCycles A.sinkAutomaton c R := by
  intro m X hc hd
  let f := fun x : A.SinkState => x.val
  apply H m (fun i => (X i).image f)
  · intro i
    refine ⟨(hc i).nonempty.image _,?_⟩
    intro x hx
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_image.mpr ⟨_,(hc i).step y hy,rfl⟩
  intro i j h
  refine disjoint_left.mpr ?_
  intro z hz hz'
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
  obtain ⟨y,hy,he⟩ := Finset.mem_image.mp hz'
  have : y = x := Subtype.ext he
  subst y
  exact disjoint_left.mp (hd i j h) hx hy

end TruthMines.BoundedCycleReset
