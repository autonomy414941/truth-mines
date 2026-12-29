module

public import TruthMines.Results.FewDistances.Projection
public import TruthMines.Results.FewDistances.Coloring

/-!
# A separated image in a product of copies of the original space

Use one coordinate for each color of scales, summing all the normalized
displacements of that color. For each pair of distinct points, in the
coordinate given by a covering scale, its own contribution is at least
one and all the possible losses total at most one half.
-/

@[expose] public section

namespace TruthMines.FewDistances

open Finset
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {S : Finset E} {T A : Finset ℝ} {K t : ℝ} {x y : E} {C : ℝ → E → E}

def coord (C : ℝ → E → E) (A : Finset ℝ) (x : E) := ∑ s ∈ A, step s (C s) x

theorem coord_norm (a : Scales K (distances S) T) (hK : 2 ≤ K)
    (hk : (#(distances S) : ℝ) + 1 ≤ K) (hC : ∀ s ∈ T, Centers K S s (C s))
    (hA : A ⊆ T) (hx : x ∈ S) : ‖coord C A x‖ ≤ K ^ 8 := by
  have hp : 0 < K := by linarith
  have hn : (#A : ℝ) ≤ #(distances S) := by
    exact_mod_cast card_le_card (hA.trans a.subset)
  calc
    _ ≤ ∑ s ∈ A, ‖step s (C s) x‖ := norm_sum_le _ _
    _ ≤ ∑ _s ∈ A, K * base K :=
      sum_le_sum fun s hs => step_norm (a.pos s (hA hs)) (hC s (hA hs)) hx
    _ = (#A : ℝ) * (K * base K) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ K * (K * base K) := mul_le_mul_of_nonneg_right (by linarith)
      (mul_nonneg hp.le (base_pos hK).le)
    _ = K ^ 8 := by unfold base; ring

theorem coord_dist (a : Scales K (distances S) T) (hK : 2 ≤ K)
    (hk : (#(distances S) : ℝ) + 1 ≤ K) (hC : ∀ s ∈ T, Centers K S s (C s))
    (hA : A ⊆ T) (ht : t ∈ A)
    (ok : ∀ s ∈ A, s < t → s ∉ forbidden K (distances S) T t)
    (hx : x ∈ S) (hy : y ∈ S) (hlo : t ≤ dist x y) (hhi : dist x y ≤ base K * t) :
    1 / 2 ≤ dist (coord C A x) (coord C A y) := by
  obtain ⟨f, hf, he⟩ := exists_dual_vector'' ℝ (x-y)
  have he' : f (x-y) = dist x y := by simpa [dist_eq_norm] using he
  let value (s : ℝ) := f (step s (C s) x - step s (C s) y)
  have main : 1 ≤ value t := by
    rw [show value t = _ from project_shared (hC t (hA ht)) hx hy hhi f he']
    exact (one_le_div (a.pos t (hA ht))).mpr hlo
  have minor (s : ℝ) (hs : s ∈ A.erase t) : -loss K #(distances S) ≤ value s := by
    have hs' := (mem_erase.mp hs).2
    have hsT := hA hs'
    by_cases hst : s < t
    · exact project_small hK (a.pos s hsT) hsT hst (ok s hs' hst) (hC s hsT)
        hx hy hlo hhi f hf he'
    · have h := hhi.trans (mul_le_mul_of_nonneg_left (le_of_not_gt hst) (base_pos hK).le)
      rw [show value s = _ from project_shared (hC s hsT) hx hy h f he']
      exact (neg_nonpos.mpr (loss_nonneg _)).trans (div_nonneg dist_nonneg (a.pos s hsT).le)
  have rest : -(1 / 2 : ℝ) ≤ ∑ s ∈ A.erase t, value s := by
    have hn := card_le_card ((erase_subset t A).trans (hA.trans a.subset))
    apply le_trans _ (sum_le_sum minor)
    rw [sum_const, nsmul_eq_mul, mul_neg]
    exact neg_le_neg (loss_total hK hk hn)
  apply le_trans _ (project_le f hf _ _)
  rw [coord, coord, ← sum_sub_distrib, map_sum, ← add_sum_erase _ _ ht]
  change 1 / 2 ≤ value t + ∑ s ∈ A.erase t, value s
  linarith

/-- Dimension and separation of the product-space packing. -/
theorem separated_image {k : ℕ} (hD : #(distances S) ≤ k) (hK : K = k + (1 : ℝ))
    (hK' : 2 ≤ K) :
    ∃ (I : Finset ℕ) (F : E → I → E), #I ≤ (12*k).sqrt + 1 ∧
      (∀ x ∈ S, ‖F x‖ ≤ K ^ 8) ∧
      ∀ x ∈ S, ∀ y ∈ S, x ≠ y → 1/2 ≤ dist (F x) (F y) := by
  obtain ⟨T, a⟩ := scales_exist hK' (distances_pos (S := S))
  obtain ⟨c, hc, ok⟩ := a.colors hK' hD
  have hcent (s : ℝ) (hs : s ∈ T) := centers_exist hD hK s (a.pos s hs)
  choose! C hC using hcent
  have hk : (#(distances S) : ℝ) + 1 ≤ K := by rw [hK]; gcongr
  let I := T.image c
  let A (i : I) := T.filter fun s => c s = i.val
  let F (x : E) (i : I) := coord C (A i) x
  refine ⟨I, F, hc, ?_, ?_⟩
  · intro x hx
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    exact coord_norm a hK' hk hC (filter_subset _ _) hx
  · intro x hx y hy hn
    obtain ⟨t, ht, hlo, hhi⟩ := a.cover _ (distance_mem hx hy hn)
    let i : I := ⟨c t, mem_image_of_mem c ht⟩
    have hti : t ∈ A i := mem_filter.mpr ⟨ht, rfl⟩
    have e : 1 / 2 ≤ dist (F x i) (F y i) :=
      coord_dist a hK' hk hC (filter_subset _ _) hti
        (fun s hs hst => ok s (mem_filter.mp hs).1 t ht hst (mem_filter.mp hs).2)
        hx hy hlo hhi
    rw [dist_eq_norm] at e ⊢
    exact e.trans (norm_le_pi_norm (F x - F y) i)

end
end TruthMines.FewDistances
