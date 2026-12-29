module

public import TruthMines.Results.PowerMoment.Content
public import Mathlib.Analysis.PSeries

/-! # The sixth moment for Weyl sums in every degree at least three -/

@[expose] public section

open Finset Filter Real
open scoped Classical
noncomputable section
namespace PowerMoment

private lemma half (t : ℕ) (u : ℝ) :
    ((t:ℝ)^(u/2))^2 = (t:ℝ)^u := by
  rw [← rpow_mul_natCast (by positivity),show u/2*(↑(2:ℕ):ℝ) = u by push_cast; ring]

theorem energy_bound {ℓ : ℕ} (hℓ : 3 ≤ ℓ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ B : ℕ, 0 < B → ∀ s : Finset Triple,
      (∀ x ∈ s, Box B x) → energy (sumPow ℓ) s ≤ C * (B:ℝ)^(3+ε) := by
  obtain ⟨A,hA,h⟩ := primitive_bound hℓ hε
  let q := (3+ε)/2
  have hq : 1 < q := by unfold q; linarith
  have hq' := zero_lt_one.trans hq
  let f (g : ℕ) := ((g:ℝ)^q)⁻¹
  have hf : Summable f := summable_nat_rpow_inv.mpr hq
  have hn (g) : 0 ≤ f g := by unfold f; positivity
  have ht : 0 < ∑' g, f g := lt_of_lt_of_le (by simp [f] : 0 < f 1)
    (hf.le_tsum 1 fun i _ => hn i)
  refine ⟨A*(∑' g, f g)^2,by positivity,?_⟩
  intro B hB s hs
  let t (g) := s.filter fun x => content x = g
  have hc : ∀ x ∈ s, ∃ i ∈ Icc 1 B, x ∈ t i := fun x hx =>
    ⟨content x,(hs x hx).bounds,mem_filter.mpr ⟨hx,rfl⟩⟩
  apply (energy_cover (sumPow ℓ) hc).trans
  have hu (g) (hg : g ∈ Icc 1 B) : √(energy (sumPow ℓ) (t g)) ≤ √A * (B:ℝ)^q * f g := by
    have hp : 0 < g := (mem_Icc.mp hg).1
    have he (x) (hx : x ∈ t g) : content x = g := (mem_filter.mp hx).2
    have hh := h (B/g) (Nat.div_pos (mem_Icc.mp hg).2 hp) ((t g).image (reduce g)) (by
      intro y hy
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
      exact reduced (hs _ (mem_filter.mp hx).1) (he _ hx))
    apply le_trans (sqrt_le_sqrt ((energy_reduced ℓ hp he).trans hh))
    rw [sqrt_mul hA.le,← half (B/g),sqrt_sq (by positivity),mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (sqrt_nonneg _)
    change ((↑(B/g):ℝ)^q) ≤ _
    unfold f
    rw [← div_eq_mul_inv,← Real.div_rpow (by positivity) (by positivity)]
    exact rpow_le_rpow (Nat.cast_nonneg _) Nat.cast_div_le hq'.le
  have hh := (sum_le_sum hu).trans (show (∑ g ∈ Icc 1 B, √A * (B:ℝ)^q * f g) ≤
      √A * (B:ℝ)^q * ∑' g, f g by
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (hf.sum_le_tsum _ (fun g _ => hn g)) (by positivity))
  apply (pow_le_pow_left₀ (by positivity) hh 2).trans
  rw [mul_pow,mul_pow,Real.sq_sqrt hA.le,show ((B:ℝ)^q)^2 = _ from half B (3+ε)]
  exact le_of_eq (mul_right_comm _ _ _)

/-- The number of ordered positive solutions of
`x₁^ℓ+x₂^ℓ+x₃^ℓ = y₁^ℓ+y₂^ℓ+y₃^ℓ` in the box of side `B` is `O_{ℓ,ε}(B^(3+ε))`. -/
theorem sixth_moment {ℓ : ℕ} (hℓ : 3 ≤ ℓ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ B : ℕ, 0 < B →
      (#{z ∈ triples B ×ˢ triples B | sumPow ℓ z.1 = sumPow ℓ z.2} : ℝ) ≤ C * (B:ℝ)^(3+ε) := by
  obtain ⟨C,hC,h⟩ := energy_bound hℓ hε
  exact ⟨C,hC,fun B hb => h B hb _ fun _ => mem_triples.mp⟩

end PowerMoment
