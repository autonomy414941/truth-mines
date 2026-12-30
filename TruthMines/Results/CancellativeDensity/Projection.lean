module

public import TruthMines.Core.Combinatorics.CancellativeFamily
public import TruthMines.Results.CancellativeDensity.Matrix

/-!
# Weights on the two projections

When w=1 and x+y=1, put a product probability on each
projection outside the other set. Cancellativity says all
projected words for a fixed opposite set are distinct.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Cancellative.Density

open Finset Real
open TruthMines.Core.Combinatorics.CancellativeFamily
open scoped Classical

variable {I : Type*} [DecidableEq I] {F G : Finset (Finset I)} {s : Finset I} {w x y : I → ℝ}

/-- Weight w on membership, x on absence. -/
def term (s : Finset I) (w x : I → ℝ) (a : Finset I) :=
  ∏ i ∈ s, if i ∈ a then w i else x i

def total (s : Finset I) (F : Finset (Finset I)) (w x : I → ℝ) := ∑ a ∈ F, term s w x a

theorem term_nonneg (hw : ∀ i, 0 ≤ w i) (hx : ∀ i, 0 ≤ x i) (a : Finset I) :
    0 ≤ term s w x a :=
  prod_nonneg fun i _ ↦ by split <;> [exact hw i; exact hx i]

theorem total_nonneg (hw : ∀ i, 0 ≤ w i) (hx : ∀ i, 0 ≤ x i) (F : Finset (Finset I)) :
    0 ≤ total s F w x :=
  sum_nonneg fun a _ ↦ term_nonneg hw hx a

private theorem probability (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    (he : ∀ i ∈ s, x i + y i = 1) (hf : F ⊆ s.powerset) (hd : Decodes F G)
    (b : Finset I) (hb : b ∈ G) :
    ∑ a ∈ F, term (s \ b) y x a ≤ 1 := by
  let f (z : Finset I) := (∏ i ∈ z, y i) * ∏ i ∈ (s \ b) \ z, x i
  have hp : ∑ z ∈ (s \ b).powerset, f z = 1 := by
    unfold f
    rw [← prod_add]
    exact prod_eq_one fun i hi ↦ (add_comm ..).trans (he i (mem_sdiff.mp hi).1)
  rw [← hp]
  apply sum_le_sum_of_injOn (fun a ↦ a \ b)
  · exact fun a ha c hc hh ↦ hd a ha c hc b hb hh
  · intro z hz
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
    exact mem_powerset.mpr (sdiff_subset_sdiff (mem_powerset.mp (hf ha)) Subset.rfl)
  · intro a ha
    have hu := mem_powerset.mp (hf ha)
    have h₁ : ((s \ b).filter fun i ↦ i ∈ a) = a \ b := by
      ext i
      simp only [mem_sdiff,mem_filter]
      exact ⟨fun h ↦ ⟨h.2,h.1.2⟩,fun h ↦ ⟨⟨hu h.1,h.2⟩,h.1⟩⟩
    have h₂ : ((s \ b).filter fun i ↦ i ∉ a) = (s \ b) \ (a \ b) := by
      ext i
      simp only [mem_sdiff,mem_filter]
      tauto
    rw [term,prod_ite,h₁,h₂]
  · exact fun z _ _ ↦ mul_nonneg (prod_nonneg fun i _ ↦ hy i) (prod_nonneg fun i _ ↦ hx i)

private theorem full (s a b : Finset I) (x y : I → ℝ) :
    term (s \ b) y x a = ∏ i ∈ s, if i ∈ b then 1 else if i ∈ a then y i else x i := by
  apply Eq.trans _ (prod_subset (s₁ := s \ b) sdiff_subset ?_)
  · exact prod_congr rfl fun i hi ↦ (ite_eq_right (mem_sdiff.mp hi).2).symm
  exact fun i hi h ↦ ite_eq_left (by by_contra hn; exact h (mem_sdiff.mpr ⟨hi,hn⟩))

theorem boundary (hw : ∀ i ∈ s, w i = 1) (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    (hw' : ∀ i, 0 ≤ w i) (he : ∀ i ∈ s, x i + y i = 1)
    (hf : F ⊆ s.powerset) (hg : G ⊆ s.powerset) (hd : Decodes F G) (hd' : Decodes G F) :
    total s F w x * total s G w y ≤ 1 := by
  refine rectangle F G (term s w x) (term s w y)
    (fun a b ↦ term (s \ b) y x a) (fun b a ↦ term (s \ a) x y b)
    (term_nonneg hw' hx) (term_nonneg hw' hy) (fun a _ ↦ term_nonneg hy hx a)
    (fun b _ ↦ term_nonneg hx hy b) (probability hx hy he hf hd)
    (probability hy hx (fun i hi ↦ (add_comm ..).trans (he i hi)) hg hd') ?_
  intro a _ b _
  rw [full,full,term,term,← prod_mul_distrib,← prod_mul_distrib]
  apply prod_congr rfl
  intro i hi
  by_cases ha : i ∈ a <;> by_cases hb : i ∈ b <;> simp [ha,hb,hw i hi,mul_comm]


end TruthMines.Cancellative.Density
