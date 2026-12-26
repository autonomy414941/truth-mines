module
public import TruthMines.Results.WilsonAdjointEdge.Window
public import TruthMines.Results.WilsonAdjointEdge.Level
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! A large deterministic packing with disjoint extended supports. -/

open TruthMines.Core TruthMines.Core.MeasureTheory.GaugeTheory Matrix
open MeasureTheory Metric Filter Set
open scoped ENNReal ContDiff Topology RealInnerProductSpace

namespace TruthMines.Results.WilsonAdjointEdge
@[expose] public section
noncomputable section

namespace Lattice


variable {L : ℕ+} {s : Finset Grid} {A : Finset (Vertex L)} {o x : Vertex L}

def Separate (s : Finset Grid) (A : Finset (Vertex L)) : Prop :=
  ∀ i ∈ A, ∀ j ∈ A, ∀ x ∈ window i s, x ∈ window j s → i = j

theorem Separate.mono {B : Finset (Vertex L)} (h : Separate s A) (hb : B ⊆ A) :
    Separate s B := fun i hi j hj => h i (hb hi) j (hb hj)

theorem pack (L : ℕ+) (s : Finset Grid) (hs : s.Nonempty) :
    ∃ A : Finset (Vertex L), Separate s A ∧ Fintype.card (Vertex L) ≤ A.card * s.card^2 := by
  classical
  let D := (Finset.univ : Finset (Finset (Vertex L))).filter (Separate s)
  have hD : D.Nonempty := ⟨∅,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simp [Separate]⟩⟩
  obtain ⟨A,hA,hm⟩ := Finset.exists_max_image D Finset.card hD
  have ha := (Finset.mem_filter.mp hA).2
  have cover (i : Vertex L) : ∃ j ∈ A, ∃ x ∈ window i s, x ∈ window j s := by
    by_cases hi : i ∈ A
    · obtain ⟨z,hz⟩ := hs
      exact ⟨i,hi,_,chart_mem i hz,chart_mem i hz⟩
    by_contra! hc
    have ht : Separate s (insert i A) := by
      intro k hk l hl x h1 h2
      rcases Finset.mem_insert.mp hk with rfl|hk' <;> rcases Finset.mem_insert.mp hl with rfl|hl'
      · rfl
      · exact False.elim (hc l hl' x h1 h2)
      · exact False.elim (hc k hk' x h2 h1)
      · exact ha k hk' l hl' x h1 h2
    have hd := hm _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,ht⟩)
    rw [Finset.card_insert_of_notMem hi] at hd
    omega
  let T := A ×ˢ (s ×ˢ s)
  let f : Vertex L × Grid × Grid → Vertex L :=
    fun t => chart t.1 t.2.1 - chart 0 t.2.2
  have hsub : Finset.univ ⊆ T.image f := by
    intro i _
    obtain ⟨j,hj,x,hx,hy⟩ := cover i
    obtain ⟨z,hz,rfl⟩ := window_mem.mp hx
    obtain ⟨w,hw,he⟩ := window_mem.mp hy
    exact Finset.mem_image.mpr ⟨(j,w,z),Finset.mem_product.mpr
      ⟨hj, Finset.mem_product.mpr ⟨hw,hz⟩⟩, by
        change chart j w - chart 0 z = i
        rw [he,chart_translate i,add_sub_cancel_right]⟩
  refine ⟨A,ha,?_⟩
  simpa [T,sq] using (Finset.card_le_card hsub).trans Finset.card_image_le

theorem sub_halo (s : Finset Grid) : s ⊆ halo s := by
  intro z hz
  exact Finset.mem_biUnion.mpr ⟨z,hz,Finset.mem_image.mpr
    ⟨0,mem_corners.mpr (fun _ => Or.inl rfl),sub_zero _⟩⟩

theorem edges_halo (s : Finset Grid) (i : Fin 4) : edges s i ⊆ halo s := by
  intro z hz
  rcases edges_mem.mp hz with hz|hz
  · exact sub_halo s hz
  have hh : step i ∈ corners 0 := by
    apply mem_corners.mpr
    intro j
    by_cases hj : j = i
    · right; simp [step,hj]
    · left; simp [step,hj]
  exact Finset.mem_biUnion.mpr ⟨_,hz,Finset.mem_image.mpr ⟨_,hh,add_sub_cancel_right _ _⟩⟩

theorem outside_halo (i : Fin 4) (hx : x ∉ window o (halo s)) :
    x ∉ window o s ∧ shiftSite x i ∉ window o s := by
  rw [← not_or,← window_edges]
  exact fun h => hx (Finset.image_mono (chart o) (edges_halo s i) h)

theorem pack_halo (L : ℕ+) (s : Finset Grid) (hs : s.Nonempty) :
    ∃ A : Finset (Vertex L), Separate (halo s) A ∧
      Fintype.card (Vertex L) ≤ A.card * (16*s.card)^2 := by
  obtain ⟨A,hA,hc⟩ := pack L _ (hs.mono (sub_halo s))
  exact ⟨A,hA,hc.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (halo_card s) _))⟩

end Lattice

end
end
end TruthMines.Results.WilsonAdjointEdge
