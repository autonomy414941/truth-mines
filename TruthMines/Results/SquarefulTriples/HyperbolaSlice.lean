module

public import TruthMines.Results.SquarefulTriples.PowerRemainder

/-!
# Vertical slices of a power hyperbola
-/

open Filter Finset Real Topology

@[expose] public noncomputable section

namespace SquarefulTriples.Hyperbola

variable {m n : ℕ} {t z : ℝ} {a : ℕ × ℕ}

lemma card_segment (z : ℝ) : #(segment z) = ⌊z⌋₊ := by
  simp [segment,Nat.card_Icc]

def radius (m n : ℕ) (t : ℝ) (x : ℕ) := (t/(x:ℝ)^m)^(n:ℝ)⁻¹

def slice (m n : ℕ) (t z : ℝ) := (segment z).biUnion fun x =>
  {x} ×ˢ segment (radius m n t x)

lemma mem_slice (ht : 0 ≤ t) (hn : 0 < n) :
    a ∈ slice m n t z ↔
      (0 < a.1 ∧ 0 < a.2 ∧ (a.1:ℝ)^m * (a.2:ℝ)^n ≤ t) ∧ (a.1:ℝ) ≤ z := by
  simp only [slice,mem_biUnion,mem_product,mem_singleton,mem_segment]
  constructor
  · rintro ⟨x,⟨hx,hz⟩,rfl,hy,hu⟩
    rw [radius,le_rpow_inv_iff_of_pos (by positivity) (by positivity)
      (by positivity),rpow_natCast,le_div_iff₀ (by positivity),mul_comm] at hu
    exact ⟨⟨hx,hy,hu⟩,hz⟩
  · rintro ⟨⟨hx,hy,hu⟩,hz⟩
    refine ⟨a.1,⟨hx,hz⟩,rfl,hy,?_⟩
    rw [radius,le_rpow_inv_iff_of_pos (by positivity) (by positivity)
      (by positivity),rpow_natCast,le_div_iff₀ (by positivity),mul_comm]
    exact hu

lemma card_slice (m n : ℕ) (t z : ℝ) :
    (#(slice m n t z) : ℝ) = ∑ x ∈ segment z, (⌊radius m n t x⌋₊:ℝ) := by
  unfold slice
  rw [card_biUnion]
  · simp [Nat.cast_sum,card_segment]
  intro x _ y _ hxy
  rw [Function.onFun,disjoint_left]
  intro b hx hy
  exact hxy ((mem_singleton.mp (mem_product.mp hx).1).symm.trans
    (mem_singleton.mp (mem_product.mp hy).1))

lemma radius_eq (m n : ℕ) (ht : 0 ≤ t) (x : ℕ) :
    radius m n t x = t^(1/(n:ℝ)) * (x:ℝ)^(-(m/(n:ℝ))) := by
  rw [radius,div_rpow ht (by positivity),one_div,← rpow_natCast_mul (by positivity : 0 ≤ (x:ℝ)),
    div_eq_mul_inv (m:ℝ),rpow_neg (by positivity),div_eq_mul_inv]

lemma slice_floor (m n : ℕ) (ht : 0 ≤ t) (hz : 0 ≤ z) :
    |(#(slice m n t z):ℝ) - t^(1/(n:ℝ)) * ∑ x ∈ segment z, (x:ℝ)^(-(m/(n:ℝ)))| ≤ z := by
  rw [card_slice,mul_sum,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have h (x : ℕ) (_ : x ∈ segment z) :
      |(⌊radius m n t x⌋₊:ℝ) - t^(1/(n:ℝ)) * (x:ℝ)^(-(m/(n:ℝ)))| ≤ 1 := by
    rw [← radius_eq _ _ ht]
    have hx : 0 ≤ radius m n t x := by unfold radius; positivity
    rw [abs_le]
    constructor <;> linarith [Nat.floor_le hx,Nat.lt_floor_add_one (radius m n t x)]
  refine (sum_le_card_nsmul _ _ _ h).trans ?_
  rw [card_segment,nsmul_eq_mul,mul_one]
  exact Nat.floor_le hz

end SquarefulTriples.Hyperbola
