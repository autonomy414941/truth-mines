module

public import TruthMines.SidonEntropy.Balance

/-!
# Simultaneous averaging in two probability vectors
-/

@[expose] public section

noncomputable section

namespace TruthMines.SidonEntropy

open Finset Function Real
open scoped Classical

open Set

variable {I : Type}

def mix (p : I → ℝ) (i j k : I) := if k = i ∨ k = j then (p i+p j)/2 else p k

@[simp] theorem mix_left (p : I → ℝ) (i j : I) : mix p i j i = (p i+p j)/2 := by simp [mix]
@[simp] theorem mix_right (p : I → ℝ) (i j : I) : mix p i j j = (p i+p j)/2 := by simp [mix]

variable [Fintype I]

def simplex (I : Type) [Fintype I] : Set (I → ℝ) :=
  {p | (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1}

private theorem compact_simplex (I : Type) [Fintype I] : IsCompact (simplex I) := by
  apply IsCompact.of_isClosed_subset (isCompact_Icc (a := (0 : I → ℝ)) (b := 1))
  · have hc : IsClosed {p : I → ℝ | ∀ i, 0 ≤ p i} := by
      rw [ofPred_forall]
      exact isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_apply i)
    exact hc.inter (isClosed_eq (by fun_prop : Continuous (fun p : I → ℝ ↦ ∑ i, p i)) continuous_const)
  · intro p hp
    refine ⟨hp.1,fun i ↦ ?_⟩
    exact (single_le_sum (f := p) (fun j _ ↦ hp.1 j) (mem_univ i)).trans_eq hp.2

def rest (i j : I) := (Finset.univ.erase i).erase j

theorem mix_rest (p : I → ℝ) {i j k : I} (hk : k ∈ rest i j) : mix p i j k = p k := by
  simp [rest] at hk
  simp [mix,hk.1,hk.2]

theorem split_sum (f : I → ℝ) {i j : I} (h : i ≠ j) :
    ∑ k, f k = f i + f j + ∑ k ∈ rest i j, f k := by
  rw [add_assoc,rest,add_sum_erase _ _ (by simp [Ne.symm h]),add_sum_erase _ _ (mem_univ i)]

theorem mix_mem {p : I → ℝ} (hp : p ∈ simplex I) {i j : I} (h : i ≠ j) :
    mix p i j ∈ simplex I := by
  constructor
  · intro k
    unfold mix
    split
    · exact div_nonneg (add_nonneg (hp.1 _) (hp.1 _)) (by norm_num)
    · exact hp.1 _
  · rw [split_sum _ h,mix_left,mix_right,sum_congr rfl (fun k hk ↦ mix_rest p hk)]
    have ht := hp.2
    rw [split_sum _ h] at ht
    linarith

def energy (p : I → ℝ) := ∑ i, p i ^ 2

theorem mix_energy (p : I → ℝ) {i j : I} (h : i ≠ j) :
    energy (mix p i j) = energy p - (p i - p j)^2 / 2 := by
  unfold energy
  rw [split_sum _ h,split_sum (fun k ↦ p k ^ 2) h,mix_left,mix_right,
    sum_congr rfl (fun k hk ↦ congrArg (· ^ 2) (mix_rest p hk))]
  ring

def uniform (I : Type) [Fintype I] : I → ℝ := fun _ ↦ (Fintype.card I : ℝ)⁻¹

theorem uniform_mem [Nonempty I] : uniform I ∈ simplex I := by
  constructor
  · intro i
    unfold uniform
    positivity
  · simp [uniform,nsmul_eq_mul,Fintype.card_ne_zero]

private theorem uniform_of_flat {p : I → ℝ} (hp : p ∈ simplex I)
    (he : ∀ i j, i ≠ j → p i = p j) : p = uniform I := by
  funext i
  have hh : ∀ j, p j = p i := fun j ↦ by
    by_cases h : j = i
    · rw [h]
    · exact he j i h
  have h : (Fintype.card I : ℝ) * p i = 1 := by
    simpa [hh,nsmul_eq_mul] using hp.2
  exact eq_inv_of_mul_eq_one_right h

/-- Among maximizers choose one of minimum total squared norm.
Any pair of indices with unequal weights in either vector would
strictly lower that norm while preserving maximality. -/
theorem max_of_mix (F : (I → ℝ) → (I → ℝ) → ℝ)
    (hc : Continuous (fun z : (I → ℝ) × (I → ℝ) ↦ F z.1 z.2))
    (hm : ∀ p q, p ∈ simplex I → q ∈ simplex I →
      ∀ i j, i ≠ j → F p q ≤ F (mix p i j) (mix q i j))
    {p q : I → ℝ} (hp : p ∈ simplex I) (hq : q ∈ simplex I) :
    F p q ≤ F (uniform I) (uniform I) := by
  let K := (simplex I) ×ˢ (simplex I)
  let f (z : (I → ℝ) × (I → ℝ)) := F z.1 z.2
  have hk : IsCompact K := (compact_simplex I).prod (compact_simplex I)
  obtain ⟨z,hz,hmax⟩ := hk.exists_isMaxOn ⟨(p,q),hp,hq⟩ hc.continuousOn
  let L := K ∩ {y | f z ≤ f y}
  have hl : IsCompact L := hk.inter_right (isClosed_le continuous_const hc)
  let E (y : (I → ℝ) × (I → ℝ)) := energy y.1 + energy y.2
  have ec : Continuous E := by unfold E energy; fun_prop
  obtain ⟨⟨u,v⟩,⟨⟨hu,hv⟩,he⟩,hmin⟩ := hl.exists_isMinOn ⟨z,hz,show f z ≤ f z from le_rfl⟩ ec.continuousOn
  change F z.1 z.2 ≤ F u v at he
  have hh (i j : I) (h : i ≠ j) : u i = u j ∧ v i = v j := by
    have hh' : (mix u i j,mix v i j) ∈ L :=
      ⟨⟨mix_mem hu h,mix_mem hv h⟩,he.trans (hm _ _ hu hv i j h)⟩
    have h₁ : energy u + energy v ≤ energy (mix u i j) + energy (mix v i j) := hmin hh'
    rw [mix_energy u h,mix_energy v h] at h₁
    constructor
    · nlinarith [sq_nonneg (v i - v j)]
    · nlinarith [sq_nonneg (u i - u j)]
  have he₁ : u = uniform I := uniform_of_flat hu (fun i j h ↦ (hh i j h).1)
  have he₂ : v = uniform I := uniform_of_flat hv (fun i j h ↦ (hh i j h).2)
  rw [he₁,he₂] at he
  exact le_trans (hmax (show (p,q) ∈ K from ⟨hp,hq⟩)) he

end TruthMines.SidonEntropy
