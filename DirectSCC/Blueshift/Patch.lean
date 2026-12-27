module

public import DirectSCC.Blueshift.Observer

/-! # Simultaneous open refinement for finitely many ends -/

@[expose] public noncomputable section
open Set Filter Function Bundle
open scoped Manifold ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian
namespace TruthMines.Results.StrongCosmicCensorship.Direct.Blueshift

open TruthMines.Results.StrongCosmicCensorship.Direct.Flow
variable {ι : Type} {U V W : Set Vec3}

/-- A relatively small patch, still open in the full label space. -/
structure Patch (V U : Set Vec3) : Prop where
  inside : V ⊆ U
  free : IsOpen V
  inhabited : V.Nonempty

lemma Patch.further (h : Patch W V) (h' : Patch V U) : Patch W U :=
  ⟨h.inside.trans h'.inside,h.free,h.inhabited⟩

lemma choose_patch (O : ι → ℕ → Set Vec3) (a : Finset ι)
    (hu : IsOpen U) (hne : U.Nonempty) :
    ∃ V, Patch V U ∧ ∀ i ∈ a, (∃ n, Disjoint V (O i n)) ∨
      ∀ n, V ⊆ closure (O i n) := by
  classical
  induction a using Finset.induction_on with
  | empty => exact ⟨U,⟨Subset.rfl,hu,hne⟩,by simp⟩
  | @insert i a _ ih =>
    obtain ⟨V,hv,h⟩ := ih
    by_cases hi : ∀ n, V ⊆ closure (O i n)
    · refine ⟨V,hv,?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl|hj
      · exact Or.inr hi
      exact h j hj
    obtain ⟨n,hn⟩ := not_forall.mp hi
    obtain ⟨x,hx,hx'⟩ := Set.not_subset.mp hn
    let W := V ∩ (closure (O i n))ᶜ
    have hw : Patch W V :=
      ⟨inter_subset_left,hv.free.inter isClosed_closure.isOpen_compl,x,hx,hx'⟩
    refine ⟨W,hw.further hv,?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl|hj
    · exact Or.inl ⟨n, Set.disjoint_left.mpr fun _ hu' ho => hu'.2 (subset_closure ho)⟩
    rcases h j hj with ⟨k,hk⟩|hk
    · exact Or.inl ⟨k,hk.mono_left hw.inside⟩
    exact Or.inr fun k => hw.inside.trans (hk k)

lemma residual_patch (O : ℕ → Set Vec3) (ho : ∀ n, IsOpen (O n))
    (hv : IsOpen V) (hd : ∀ n, V ⊆ closure (O n)) :
    ∃ A, IsGδ A ∧ A ⊆ V ∧ V ⊆ closure A ∧ ∀ x ∈ A, ∀ n, x ∈ O n := by
  let B (n : ℕ) := O n ∪ (closure V)ᶜ
  have hb (n : ℕ) : IsOpen (B n) := (ho n).union isClosed_closure.isOpen_compl
  have he (n : ℕ) : Dense (B n) := by
    intro x
    by_cases hx : x ∈ closure V
    · exact closure_mono subset_union_left ((closure_minimal (hd n) isClosed_closure) hx)
    exact subset_closure (Or.inr hx)
  have h := dense_iInter_of_isOpen hb he
  refine ⟨V ∩ ⋂ n, B n,hv.isGδ.inter (IsGδ.iInter fun n => (hb n).isGδ),
    inter_subset_left,fun x hx => hv.inter_closure ⟨hx,h x⟩,?_⟩
  intro x hx n
  exact (mem_iInter.mp hx.2 n).resolve_right fun hh => hh (subset_closure hx.1)

end TruthMines.Results.StrongCosmicCensorship.Direct.Blueshift
