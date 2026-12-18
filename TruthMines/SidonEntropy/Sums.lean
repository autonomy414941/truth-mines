module

public import TruthMines.SidonEntropy.Matrix

/-!
# Independent addition on a Sidon set

An indexing of the finite set is Sidon if every sum has a unique
representation up to permutation, including diagonal representations.
The ambient commutative additive group can be infinite.
-/

@[expose] public section

noncomputable section

namespace TruthMines.SidonEntropy

open Finset Function Real
open scoped Classical

variable {I G : Type} [AddCommGroup G] (v : I → G)

def Sidon : Prop :=
  ∀ i j k l, v i + v j = v k + v l → (i = k ∧ j = l) ∨ (i = l ∧ j = k)

def out (z : I × I) := v z.1 + v z.2

variable [Fintype I]

def outputs := univ.image (out v)

/-- Output probabilities for independent inputs of laws p and q. -/
def mass (p q : I → ℝ) (s : G) := ∑ z : I × I with out v z = s, p z.1 * q z.2

theorem mass_nonneg {p q : I → ℝ} (hp : p ∈ simplex I) (hq : q ∈ simplex I) (s : G) :
    0 ≤ mass v p q s := sum_nonneg fun _ _ ↦ mul_nonneg (hp.1 _) (hq.1 _)

private theorem maps (z : I × I) (hz : z ∈ univ) : out v z ∈ outputs v :=
  mem_image_of_mem _ hz

theorem mass_sum {p q : I → ℝ} (hp : p ∈ simplex I) (hq : q ∈ simplex I) :
    ∑ s ∈ outputs v, mass v p q s = 1 := by
  refine (sum_fiberwise_of_maps_to (maps v) (fun z ↦ p z.1 * q z.2)).trans ?_
  simp only [Fintype.sum_prod_type,← mul_sum,hq.2,mul_one,hp.2]

variable {v}

private theorem fiber (hv : Sidon v) (i j : I) :
    univ.filter (fun z : I × I ↦ out v z = v i + v j) = {(i,j),(j,i)} := by
  apply Finset.ext
  rintro ⟨k,l⟩
  rw [Finset.mem_filter]
  simp only [mem_univ,true_and,mem_insert,mem_singleton,Prod.mk.injEq,out]
  exact ⟨hv k l i j,by rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩); exact rfl; exact add_comm ..⟩

theorem sum_scores (hv : Sidon v) (f : ℝ → ℝ) (p q : I → ℝ) :
    ∑ s ∈ outputs v, f (mass v p q s) = total f p q := by
  have hh := sum_fiberwise_of_maps_to (maps v) (fun z ↦ cell f p q z.1 z.2)
  rw [Fintype.sum_prod_type] at hh
  refine Eq.trans ?_ hh
  apply sum_congr rfl
  intro s hs
  obtain ⟨⟨i,j⟩,_,rfl⟩ := mem_image.mp hs
  change f (mass v p q (v i + v j)) =
    ∑ z : I × I with out v z = v i + v j, cell f p q z.1 z.2
  rw [mass,fiber hv]
  by_cases h : i = j
  · simp [h,cell]
  · have hn : (i,j) ≠ (j,i) := by simp [h]
    simp only [sum_insert (notMem_singleton.mpr hn),sum_singleton,cell,
      ite_eq_right h,ite_eq_right (Ne.symm h),cross]
    rw [add_comm (p j * q i)]
    ring

def moment (a : ℝ) (v : I → G) (p q : I → ℝ) :=
  ∑ s ∈ outputs v, (mass v p q s)^a

theorem signed_moment {a : ℝ} (ha : Allowed a) (hv : Sidon v)
    {p q : I → ℝ} (hp : p ∈ simplex I) (hq : q ∈ simplex I) :
    (1-a) * moment a v p q ≤ (1-a) * moment a v (uniform I) (uniform I) := by
  have h := total_le ha hp hq
  rw [← sum_scores hv,← sum_scores hv] at h
  simpa only [score,← mul_sum,moment] using h

end TruthMines.SidonEntropy
