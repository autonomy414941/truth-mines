module

public import TruthMines.Results.SquarefulTriples.HyperbolaSlice

/-!
# Dirichlet's hyperbola decomposition for squares times cubes
-/

open Filter Finset Real Topology

@[expose] public noncomputable section

namespace SquarefulTriples.Hyperbola

variable {t z : ℝ} {a : ℕ × ℕ}

def swapped (t z : ℝ) := (slice 3 2 t z).map (Equiv.prodComm _ _).toEmbedding

def grid (t : ℝ) := slice 2 3 t (t^((1:ℝ)/5)) ∪ swapped t (t^((1:ℝ)/5))

def count (t : ℝ) : ℝ := #(grid t)

lemma mem_swapped (ht : 0 ≤ t) :
    a ∈ swapped t z ↔
      (0 < a.1 ∧ 0 < a.2 ∧ (a.1:ℝ)^2 * (a.2:ℝ)^3 ≤ t) ∧ (a.2:ℝ) ≤ z := by
  rw [swapped,Finset.mem_map]
  simp only [Equiv.toEmbedding_apply,Equiv.prodComm_apply,mem_slice ht (by decide : 0 < 2)]
  constructor
  · rintro ⟨b,⟨⟨hx,hy,hu⟩,hz⟩,rfl⟩
    exact ⟨⟨hy,hx,by rw [mul_comm] at hu; exact hu⟩,hz⟩
  · rintro ⟨⟨hx,hy,hu⟩,hz⟩
    exact ⟨a.swap,⟨⟨hy,hx,by rw [mul_comm] at hu; exact hu⟩,hz⟩,rfl⟩

lemma fifth_pow (ht : 0 ≤ t) : (t^((1:ℝ)/5))^5 = t := by
  rw [← rpow_mul_natCast ht]
  norm_num

lemma mem_grid (ht : 0 ≤ t) :
    a ∈ grid t ↔ 0 < a.1 ∧ 0 < a.2 ∧ (a.1:ℝ)^2 * (a.2:ℝ)^3 ≤ t := by
  rw [grid,mem_union,mem_slice ht (by decide : 0 < 3),mem_swapped ht,← and_or_left]
  refine and_iff_left_of_imp ?_
  rintro ⟨hx,hy,hu⟩
  by_contra! h
  have he : (t^((1:ℝ)/5))^2 * (t^((1:ℝ)/5))^3 < (a.1:ℝ)^2 * (a.2:ℝ)^3 := by
    gcongr <;> first | exact h.1 | exact h.2
  rw [← pow_add,fifth_pow ht] at he
  exact he.not_ge hu

lemma overlap (hz : 0 ≤ z) (ht : z^5 = t) :
    slice 2 3 t z ∩ swapped t z = segment z ×ˢ segment z := by
  have ht' : 0 ≤ t := ht ▸ pow_nonneg hz _
  ext a
  rw [mem_inter,mem_product,mem_segment,mem_segment,mem_slice ht' (by decide : 0 < 3),
    mem_swapped ht']
  constructor
  · tauto
  rintro ⟨⟨hx,h₁⟩,hy,h₂⟩
  have he : (a.1:ℝ)^2 * (a.2:ℝ)^3 ≤ t := by
    rw [← ht,show z^5 = z^2*z^3 by ring]
    gcongr
  exact ⟨⟨⟨hx,hy,he⟩,h₁⟩,⟨hx,hy,he⟩,h₂⟩

lemma grid_formula (hz : 0 ≤ z) (ht : z^5 = t) :
    count t + (⌊z⌋₊:ℝ)^2 = #(slice 2 3 t z) + (#(slice 3 2 t z):ℝ) := by
  have he := card_union_add_card_inter (slice 2 3 t z) (swapped t z)
  have hc : t^((1:ℝ)/5) = z := by
    rw [← ht,← rpow_natCast_mul hz]
    norm_num
  rw [overlap hz ht,card_product,card_segment,swapped,card_map] at he
  rw [count,grid,hc,swapped,sq]
  exact_mod_cast he

lemma count_small (ht : 0 ≤ t) (hs : t < 1) : count t = 0 := by
  suffices h : grid t = ∅ by simp [count,h]
  apply eq_empty_of_forall_notMem
  intro a ha
  obtain ⟨hx,hy,hu⟩ := (mem_grid ht).mp ha
  have hx' : (1:ℝ) ≤ a.1 := by exact_mod_cast hx
  have hy' : (1:ℝ) ≤ a.2 := by exact_mod_cast hy
  exact hs.not_ge ((one_le_mul_of_one_le_of_one_le (one_le_pow₀ hx')
    (one_le_pow₀ hy')).trans hu)

end SquarefulTriples.Hyperbola
