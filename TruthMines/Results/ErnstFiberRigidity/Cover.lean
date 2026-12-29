module

public import TruthMines.Results.ErnstFiberRigidity.Statement
public import Mathlib.Topology.Compactness.Lindelof

@[expose] public section

noncomputable section
open Filter Set Real
open scoped ContDiff Topology
open TruthMines.Results.SmoothExtremalKerrUniqueness
open TruthMines.Results.StationaryPrehorizonClosure

namespace TruthMines.Results.ErnstFiberRigidity

/-! # Removing all locally curve-covered pieces -/

variable {S V : Set Vec4} {p : Vec4}

lemma CurveCovered.mono (h : CurveCovered S) (hV : V ⊆ S) : CurveCovered V := by
  obtain ⟨γ, D, hd, hg⟩ := h
  exact ⟨γ, D, hd, hV.trans hg⟩

lemma CurveCovered.single {γ : ℝ → Vec4} {D : Set ℝ} (ho : IsOpen D)
    (hd : ContDiffOn ℝ ∞ γ D) (hc : S ⊆ γ '' D) : CurveCovered S :=
  ⟨fun _ => γ, fun _ => D, fun _ => ⟨ho, hd⟩, hc.trans (subset_iUnion (fun _ : ℕ => γ '' D) 0)⟩

lemma CurveCovered.indexed {ι : Type} [Countable ι] [Nonempty ι]
    (V : ι → Set Vec4) (hV : ∀ i, CurveCovered (V i)) : CurveCovered (⋃ i, V i) := by
  unfold CurveCovered at hV
  choose γ D hD hγ using hV
  obtain ⟨k, hk⟩ := exists_surjective_nat (ι × ℕ)
  refine ⟨fun n => γ (k n).1 (k n).2, fun n => D (k n).1 (k n).2,
    fun n => hD _ _, ?_⟩
  intro p hp
  obtain ⟨i, hi⟩ := mem_iUnion.mp hp
  obtain ⟨j, hj⟩ := mem_iUnion.mp (hγ i hi)
  obtain ⟨n, hn⟩ := hk (i, j)
  exact mem_iUnion.mpr ⟨n, by simpa only [hn] using hj⟩

lemma CurveCovered.union (hS : CurveCovered S) (hV : CurveCovered V) :
    CurveCovered (S ∪ V) := by
  let A : Bool → Set Vec4 := fun i => if i then S else V
  have h : ∀ i, CurveCovered (A i) := by
    rintro (_|_)
    · exact hV
    · exact hS
  exact (CurveCovered.indexed A h).mono (union_subset (subset_iUnion A true)
    (subset_iUnion A false))

/-- Points with no neighborhood covered by countably many curves in S. -/
def residual (S : Set Vec4) : Set Vec4 :=
  {p ∈ S | ∀ V ∈ 𝓝 p, ¬ CurveCovered (S ∩ V)}

theorem covered_complement (S : Set Vec4) : CurveCovered (S \ residual S) := by
  let I := {V : Set Vec4 // IsOpen V ∧ CurveCovered (S ∩ V)}
  have : Nonempty I := by
    refine ⟨⟨∅, isOpen_empty, CurveCovered.single (γ := fun _ => 0)
      isOpen_empty contDiffOn_const ?_⟩⟩
    simp
  obtain ⟨k, hk⟩ := eq_open_union_nat (fun i : I => i.val) (fun i => i.property.1)
  refine (CurveCovered.indexed (fun n => S ∩ (k n).val)
    (fun n => (k n).property.2)).mono ?_
  rintro p ⟨hp, hn⟩
  have hx : p ∈ ⋃ n, (k n).val := by
    rw [hk]
    by_contra h
    refine hn ⟨hp, fun V hv hc => h (mem_iUnion.mpr ?_)⟩
    obtain ⟨W, hw, hw', hpw⟩ := mem_nhds_iff.mp hv
    exact ⟨⟨W, hw', hc.mono (inter_subset_inter_right _ hw)⟩, hpw⟩
  obtain ⟨n, hnp⟩ := mem_iUnion.mp hx
  exact mem_iUnion.mpr ⟨n, hp, hnp⟩

theorem covered_of_no_residual (h : ∀ p ∈ residual S, False) : CurveCovered S :=
  (covered_complement S).mono (fun p hp => ⟨hp, h p⟩)

theorem residual_obstruction (hp : p ∈ residual S) (hv : V ∈ 𝓝 p) :
    ¬ CurveCovered (residual S ∩ V) := by
  intro hc
  apply hp.2 V hv
  apply (hc.union (covered_complement S)).mono
  rintro q ⟨hq, hw⟩
  by_cases ha : q ∈ residual S
  · exact Or.inl ⟨ha, hw⟩
  · exact Or.inr ⟨hq, ha⟩

end TruthMines.Results.ErnstFiberRigidity
end
