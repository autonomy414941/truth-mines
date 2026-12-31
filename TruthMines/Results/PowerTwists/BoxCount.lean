module

public import TruthMines.Results.PowerTwists.LocalCount
public import TruthMines.Results.PowerTwists.LargeFactors
public import TruthMines.Results.PowerTwists.DyadicBoxes

/-!
# A uniform estimate on every dyadic box

Above the cutoff the radical estimate already accounts for all
denominator choices. Below it we spend the volume of the parameters
to sum the fixed-denominator estimate.
-/

@[expose] public section

open Filter Polynomial Real Finset TruthMines.Core.NumberTheory.PowerFree TruthMines.Core.NumberTheory.PowerFree.BinaryForms TruthMines.Core.NumberTheory.PowerFree.FiniteCounting
open scoped Classical Topology

noncomputable section

namespace PowerTwists

open RationalTwists

variable {F : ℤ[X]} (f : Pullback F) {m : ℕ} {β : ℝ}

def inBox (T : ℕ) (u : Scale m) (p : Point) :=
  regular f p ∧ ∃ s ∈ choices u, ∃ y l d : ℕ, Split F p s y l d ∧
    InRange F m (boxHeight u) (allowance F.natDegree T u) p y

theorem box_count (hf : Simple F) (hr : 0 < F.natDegree) (hF : F.Monic)
    (hm : 2 ≤ m) (ha : 0 < β) (hg : 1 < (m:ℝ)*(1-β)) :
    ∃ B : ℝ, 0 < B ∧ ∀ (T : ℕ) (u : Scale m),
      Bound (inBox f T u) (B * scaleTerm (cost F.natDegree) gain β T u) := by
  obtain ⟨A,hA,h⟩ := local_count hf hr hF hm ha hg
  obtain ⟨C,hC,hc⟩ := large_count f (by omega : 0 < m) ha hg
  refine ⟨(A+C)*2^m,by positivity,?_⟩
  intro T u
  let H := boxHeight u
  let V := volume u
  let z := allowance F.natDegree T u
  have hH : 1 ≤ H := one_le_pow₀ (by norm_num)
  have hp := zero_lt_one.trans_le hH
  have hv : 0 < V := prod_pos fun _ _ => by positivity
  have hz : 0 < z := by unfold z allowance boxExtra boxHeight; positivity
  have hz' : z ≤ 1 := min_le_left ..
  have hl := Bound.uniform (fun s (_ : s ∈ choices u) => h (denom s) H z hp hz hz')
  rw [choices_card] at hl
  have hu := hl.or (hc H V z hH hv hz)
  rw [mul_assoc (A+C),← bound_as_scale _ _ _ ha]
  refine (hu.weaken (B := (A+C)*(V*H*z^β)) (le_of_eq ?_)).mono ?_
  · unfold V
    ring
  rintro p ⟨hr',s,hs,y,l,d,u',h₀⟩
  rcases le_total ((y:ℝ)^m) (H*z) with hy|hy
  · exact Or.inl ⟨s,hs,by rw [u'.den,Int.natCast_natAbs,abs_of_pos u'.primitive.1],y,h₀,hy⟩
  exact Or.inr ⟨hr',s,y,l,d,u',h₀,product_le_volume hs,hy⟩

theorem all_boxes (hf : Simple F) (hr : 0 < F.natDegree) (hF : F.Monic)
    (hm : 2 ≤ m) (hg : F.natDegree + m + m.gcd F.natDegree < m*F.natDegree) :
    ∃ B : ℝ, 0 < B ∧ ∀ T : ℕ,
      Bound (fun p => ∃ u : Scale m, inBox f T u p)
        (B * (2:ℝ)^(exponent m F.natDegree * T) * ((T:ℝ)+1)^logarithms m F.natDegree) := by
  have hm' : 0 < m := by omega
  let α := exponent m F.natDegree
  obtain ⟨δ,hd,_,hu⟩ := interpolation_room hm' (exponent_gap hm' hr hg)
  let β := α+δ
  have hβ : α < β := lt_add_of_pos_right _ hd
  have he : 1 < (m:ℝ)*(1-β) := by
    have hh : 0 < (m:ℝ)*δ := by positivity
    unfold β α
    linarith only [hu,hh]
  obtain ⟨A,hA,h⟩ := box_count f hf hr hF hm ((optimum hm' hr).positive.trans hβ) he
  obtain ⟨C,hC,hc⟩ := sum_scales (more_optimum hm' hr) hβ
  refine ⟨A*C,by positivity,?_⟩
  intro T s hs
  choose! g hg using hs
  have hb := hc T (s.image g)
  rw [more_maxima hm' hr] at hb
  have hk := Bound.union (fun u (_ : u ∈ s.image g) => h T u) s
    (fun p hp => ⟨g p,mem_image_of_mem _ hp,hg p hp⟩)
  rw [← mul_sum] at hk
  exact (hk.trans (mul_le_mul_of_nonneg_left hb hA.le)).trans_eq (by ring)

end PowerTwists
