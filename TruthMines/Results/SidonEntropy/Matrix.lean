module

public import TruthMines.Results.SidonEntropy.Averaging

/-!
# Scores of unordered pairs

Split off the two affected rows and columns. For each third index
the two incident outcomes are averaged. The corner of the matrix
is the binary problem.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.SidonEntropy

open Finset Function Real
open scoped Classical

variable {I : Type}

def cross (f : ℝ → ℝ) (p q : I → ℝ) (i j : I) := f (p i * q j + p j * q i)

def cell (f : ℝ → ℝ) (p q : I → ℝ) (i j : I) :=
  if i = j then f (p i * q i) else cross f p q i j / 2

def block (f : ℝ → ℝ) (p q : I → ℝ) (i j : I) :=
  f (p i*q i) + f (p j*q j) + cross f p q i j

private theorem cell_symm (f : ℝ → ℝ) (p q : I → ℝ) (i j : I) :
    cell f p q i j = cell f p q j i := by
  by_cases h : i = j
  · rw [h]
  · simp [cell,cross,h,Ne.symm h,add_comm]

variable [Fintype I]

def total (f : ℝ → ℝ) (p q : I → ℝ) := ∑ i, ∑ j, cell f p q i j

private theorem split_total (f : ℝ → ℝ) (p q : I → ℝ) {i j : I} (h : i ≠ j) :
    total f p q = block f p q i j +
      (∑ k ∈ rest i j, (cross f p q i k + cross f p q j k)) +
      ∑ k ∈ rest i j, ∑ l ∈ rest i j, cell f p q k l := by
  have hh (k : I) (hk : k ∈ rest i j) :
      cell f p q i k + cell f p q j k + (cell f p q k i + cell f p q k j) =
        cross f p q i k + cross f p q j k := by
    rw [cell_symm f p q k i,cell_symm f p q k j]
    simp [rest] at hk
    simp [cell,Ne.symm hk.1,Ne.symm hk.2]
    ring
  have h₁ := sum_congr rfl hh
  simp only [sum_add_distrib] at h₁
  have h₂ : cell f p q i i + cell f p q i j + (cell f p q j i + cell f p q j j) =
      block f p q i j := by
    rw [cell_symm f p q j i]
    simp [block,cell,h]
    ring
  rw [total, split_sum _ h]
  simp only [split_sum (fun l ↦ cell f p q _ l) h,sum_add_distrib]
  linarith only [h₁,h₂]

private theorem block_le {a : ℝ} (ha : Allowed a) {p q : I → ℝ}
    (hp : p ∈ simplex I) (hq : q ∈ simplex I) (i j : I) :
    block (score a) p q i j ≤ block (score a) (mix p i j) (mix q i j) i j := by
  have hi := hp.1 i
  have hj := hp.1 j
  have h₁ := hq.1 i
  have h₂ := hq.1 j
  simp only [block,cross,mix_left,mix_right,← two_mul]
  rw [two_mul (score a _)]
  apply binary_block ha (by positivity) (by positivity) (by positivity)
  · ring
  · nlinarith [sq_nonneg (p i*q j - p j*q i)]

theorem improve {a : ℝ} (ha : Allowed a) (p q : I → ℝ)
    (hp : p ∈ simplex I) (hq : q ∈ simplex I) (i j : I) (h : i ≠ j) :
    total (score a) p q ≤ total (score a) (mix p i j) (mix q i j) := by
  rw [split_total _ _ _ h,split_total _ (mix p i j) _ h]
  refine add_le_add (add_le_add (block_le ha hp hq i j) (sum_le_sum ?_)) (sum_le_sum ?_)
  · intro l hl
    have him := mul_nonneg (hp.1 i) (hq.1 l)
    have hjm := mul_nonneg (hp.1 j) (hq.1 l)
    have hmi := mul_nonneg (hp.1 l) (hq.1 i)
    have hmj := mul_nonneg (hp.1 l) (hq.1 j)
    simp only [cross,mix_rest p hl,mix_rest q hl,mix_left,mix_right]
    convert average (score_concave ha.1) (add_nonneg him hmi) (add_nonneg hjm hmj) using 1
    congr 2 <;> ring
  · intro k hk
    apply sum_le_sum
    intro l hl
    simp only [cell,cross,mix_rest p hk,mix_rest q hk,mix_rest p hl,mix_rest q hl,le_refl]

theorem total_le {a : ℝ} (ha : Allowed a) {p q : I → ℝ}
    (hp : p ∈ simplex I) (hq : q ∈ simplex I) :
    total (score a) p q ≤ total (score a) (uniform I) (uniform I) := by
  refine max_of_mix _ ?_ (improve ha) hp hq
  have hc := score_continuous ha.1
  unfold total
  refine continuous_finsetSum _ (fun i _ ↦ continuous_finsetSum _ ?_)
  intro j _
  unfold cell cross
  split <;> fun_prop

end TruthMines.Results.SidonEntropy
