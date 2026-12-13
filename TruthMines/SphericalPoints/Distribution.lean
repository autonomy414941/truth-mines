import TruthMines.SphericalPoints.Light
import TruthMines.DihedralPoints.Distribution

/-!
# Comparing counts at different heights

Apply the comparison estimate with weight zero. At T = 1 every stratum
is empty, so the very same estimate proves convergence of the main term.
-/

open Finset SquarefulTriples Real
open DihedralPoints (Comparison)

noncomputable section

namespace SphericalPoints

variable {s : Signature} {B : ℝ}

theorem finite_error (s : Signature) :
    ∃ K : ℝ, 0 < K ∧ ∀ T : ℝ, 1 ≤ T → ∀ S : Finset Form,
      ∑ f ∈ S, |normalized s T f - coefficient s f| ≤ K * T^(-(gain s / 2)) := by
  have hg := gain_pos s
  have hη : 0 < gain s / 2 := by positivity
  obtain ⟨C,hC,h⟩ := tail s hη
  have hc : Comparison (normalized s) (coefficient s) (3^degree s) C (gain s/2) (gain s) :=
    ⟨normalized_nonneg s,coefficient_nonneg s,by positivity,hC,hη,gain_le s,light s,h⟩
  have he := hc.finite (le_refl 0) (by linarith)
  simpa only [Real.rpow_zero,one_mul,show 0 + gain s/2 - gain s = -(gain s/2) by ring] using he

lemma empty_one (s : Signature) : s.points 1 = ∅ := by
  apply eq_empty_of_forall_notMem
  intro t ht
  obtain ⟨⟨⟨h₁,h₂,he,_⟩,_⟩,hh⟩ := mem_triples.mp ht
  have hc : t.2.2 ≤ 1 := by exact_mod_cast hh
  omega

lemma summable_coefficient (s : Signature) : Summable (coefficient s) := by
  obtain ⟨K,_,h⟩ := finite_error s
  apply summable_of_sum_le (coefficient_nonneg s) (c := K)
  intro S
  simpa [normalized,stratum,empty_one,abs_of_nonneg (coefficient_nonneg s _)] using h 1 le_rfl S

def constant (s : Signature) := ∑' f : Form, coefficient s f

theorem constant_pos (h : (s.points B).Nonempty) : 0 < constant s := by
  obtain ⟨t,ht⟩ := h
  exact lt_of_lt_of_le (coefficient_pos ht)
    ((summable_coefficient s).le_tsum (label s t) fun f _ => coefficient_nonneg s f)

end SphericalPoints
