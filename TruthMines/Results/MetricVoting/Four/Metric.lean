module

public import TruthMines.Results.MetricVoting.Four.Reduction
public import TruthMines.Results.MetricVoting.Four.Layers
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# From the two finite tests to arbitrary metrics

All estimates use the triangle inequality and weak comparisons. In particular
the voter and candidate labels may be at coincident locations.
-/

@[expose] public section

namespace TruthMines.MetricVoting.Four

open Finset

theorem sufficient {L : ℝ} (hL : 0 ≤ L) (star : StarBound L) (mixed : MixedBound L) :
    WeaklyAttainable (1+2*L) := by
  intro V _ _ P hP
  obtain ⟨p,_,hp⟩ := feasible hP hL star mixed univ univ_nonempty
  refine ⟨p,?_⟩
  intro m hm z
  let : PseudoMetricSpace (V ⊕ C) := m
  let name (i : C) : V ⊕ C := .inr i
  let person (v : V) : V ⊕ C := .inl v
  let x (i : C) := dist (name z) (name i)
  let y (v : V) (i : C) := dist (person v) (name i)
  change ∑ j, p.prob j * (∑ v, y v j) ≤ (1+2*L) * ∑ v, y v z
  change ∀ v i j, P v i < P v j → y v i ≤ y v j at hm
  obtain ⟨a,b,c,d,A,B,D,hs⟩ := levels_exist x (fun _ => dist_nonneg)
    ⟨z,dist_self _⟩
  let δ := min A (D-B)
  have he (v : V) (j : C) :
      y v j - (1+2*L) * y v z ≤
        (A-δ) * binary L (P v) univ {a} j +
        (B-A) * binary L (P v) univ {a,b} j +
        (D-B-δ) * binary L (P v) univ (univ.erase d) j +
        δ * entry L (P v) a d j := by
    have H (i k) (hik : P v i < P v k) : x i - x k ≤ 2 * y v z := by
      have h₁ : x i ≤ y v z + y v i := by
        simpa only [x,y,dist_comm (name z) (person v)] using
          dist_triangle (name z) (person v) (name i)
      have h₂ : y v k ≤ y v z + x k := dist_triangle _ _ _
      linarith [hm v i k hik]
    have hE (i) (hi : P v j ≤ P v i) : y v j - y v z ≤ x i := by
      have hj : y v j ≤ y v i := by
        rcases hi.eq_or_lt with hh | hh
        · rw [(hP v).1 hh]
        exact hm v _ _ hh
      have htri : y v i ≤ y v z + x i := dist_triangle _ _ _
      linarith
    have hn : 0 ≤ 2 * y v z := mul_nonneg zero_le_two dist_nonneg
    rw [show y v j - (1+2*L) * y v z = y v j - y v z - L * (2*y v z) by ring]
    exact hs.bound (hP v) hL hn H hE
  have he' (j : C) :
      (∑ v, y v j) - (1+2*L) * (∑ v, y v z) ≤
        (A-δ) * score L P univ (.inl {a}) j +
        (B-A) * score L P univ (.inl {a,b}) j +
        (D-B-δ) * score L P univ (.inl (univ.erase d)) j +
        δ * score L P univ (.inr (a,d)) j := by
    simpa only [score,test,sum_sub_distrib,sum_add_distrib,← mul_sum] using
      sum_le_sum (s := univ) (fun v _ => he v j)
  have h₁ := hp (.inl {a}) ⟨singleton_nonempty _,subset_univ _⟩
  have h₂ := hp (.inl {a,b}) ⟨insert_nonempty _ _,subset_univ _⟩
  have h₃ := hp (.inl (univ.erase d))
    ⟨⟨a,mem_erase.mpr ⟨hs.had,mem_univ _⟩⟩,subset_univ _⟩
  have h₄ := hp (.inr (a,d)) ⟨rfl,hs.had⟩
  rw [← sub_nonpos]
  calc
    _ = ∑ j, p.prob j * ((∑ v, y v j) - (1+2*L) * (∑ v, y v z)) := by
      rw [show ∑ j, p.prob j * ((∑ v, y v j) - (1+2*L) * (∑ v, y v z)) =
        ∑ j, (p.prob j * (∑ v, y v j) - p.prob j * ((1+2*L)*(∑ v, y v z))) by
          simp only [mul_sub], sum_sub_distrib, ← sum_mul, p.total, one_mul]
    _ ≤ _ := sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (he' j) (p.nonneg j)
    _ ≤ 0 := by
      simp only [mul_add,mul_left_comm (p.prob _),sum_add_distrib,← mul_sum]
      exact add_nonpos (add_nonpos (add_nonpos
        (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (min_le_left _ _)) h₁)
        (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hs.hB) h₂))
        (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (min_le_right _ _)) h₃))
        (mul_nonpos_of_nonneg_of_nonpos (le_min hs.hA (sub_nonneg.mpr hs.hD)) h₄)

end TruthMines.MetricVoting.Four
