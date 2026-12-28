module

public import TruthMines.Results.SquarefulTriples.MinimumSum

/-!
# Variation on an off-axis block

Use the minimum distribution up to D^(3/4), the point where it agrees
with the bound obtained by counting all labels of weight at most D.
-/

open Filter Finset Real

@[expose] public noncomputable section

namespace SquarefulTriples

variable {σ η : ℝ}

lemma off_axis_block (hσ : 0 ≤ σ) (hη : 0 < η) (he : η ≤ 1/2) :
    ∃ C : ℝ, 0 < C ∧ ∀ X D : ℝ, 1 ≤ X → 1 ≤ D → ∀ S : Finset Form,
      (∀ f ∈ S, f.Regular ∧ D/16 ≤ (f.weight : ℝ) ∧ (f.weight : ℝ) ≤ D) →
      ∑ f ∈ S, error σ (X^4) f ≤ C * D^(1/4+σ+4*η) * X^(1+η) := by
  obtain ⟨K,hK,h⟩ := Form.uniform_fiber hη he
  obtain ⟨L,hL,hc⟩ := label_count (show 0 < 3*η by positivity)
  obtain ⟨A,hA,hp⟩ := small_point_count hη
  refine ⟨4*(L+A)*K,by positivity,?_⟩
  intro X D hX hD S hh
  have hd := zero_lt_one.trans_le hD
  have hx := zero_lt_one.trans_le hX
  have hR := one_le_rpow hD (by norm_num : (0:ℝ) ≤ 3/4)
  have he' : (#S : ℝ) ≤ (L+A)*D^(3*η) / √D * (D^((3:ℝ)/4))^2 := by
    refine (hc D hD S (fun f hf => (hh f hf).2.2)).trans ?_
    rw [sqrt_eq_rpow,div_mul_eq_mul_div,← rpow_mul_natCast hd.le,mul_assoc (L+A),
      mul_div_assoc,← rpow_add hd,← rpow_sub hd]
    rw [show 3*η+3/4*(↑(2:ℕ):ℝ)-1/2 = 1+3*η by push_cast; ring]
    gcongr; linarith
  have hc' (r : ℝ) (hr : 1 ≤ r) (hr' : r ≤ D^((3:ℝ)/4))
      (T : Finset Form) (hs : T ⊆ S) (hm : ∀ f ∈ T, ¬ f.Minimum r) :
      (#T : ℝ) ≤ (L+A)*D^(3*η) / √D * r^2 := by
    have hu := hp D r hD hr hr' T (fun f hf =>
      ⟨(hh f (hs hf)).1,(hh f (hs hf)).2.1,hm f hf⟩)
    exact hu.trans (by gcongr; linarith)
  have hu (f : Form) (hf : f ∈ S) (r : ℝ) (hr : 0 < r) (hm : f.Minimum r) :
      error σ (X^4) f ≤ K * D^(σ+η) * X^(1+η) / r := by
    have ht := h f r X hr hX hm
    have hw := (hh f hf).2.2
    rw [error,show X^4 = (X^2)^2 by ring,sqrt_sq (sq_nonneg _),← pow_mul,rpow_add hd]
    calc
      _ ≤ D^σ * (K * D^η / r * X^(1+η)) := by
        exact mul_le_mul (rpow_le_rpow (by positivity) hw hσ)
          (ht.trans (by gcongr)) (abs_nonneg _) (by positivity)
      _ = _ := by ring
  refine (minimum_sum hR (by positivity) (by positivity) he' hc' hu).trans_eq ?_
  rw [sqrt_eq_rpow,mul_div_assoc (L+A),← rpow_sub hd]
  rw [show 1/4+σ+4*η = 3*η-1/2+(σ+η)+3/4 by ring,
    rpow_add hd (3*η-1/2+(σ+η)),rpow_add hd (3*η-1/2)]
  ring

end SquarefulTriples
