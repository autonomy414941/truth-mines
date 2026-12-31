module

public import TruthMines.Results.IntegralOrbits.Points

/-!
# Two integral orbits on infinitely many quadratic twists

For every genus g ≥ 2 the curve with roots 1, 2, ..., 2^(2g)
in geometric progression has at least c_g log D positive squarefree
twists up to D with two inequivalent nontrivial integral points.
This disproves Conjecture 2(i) of A. Granville's preprint
*Rational and integral points on quadratic twists of a given
hyperelliptic curve*.
-/

@[expose] public section

open Filter Polynomial Real Finset TruthMines.Core.NumberTheory.PowerFree TruthMines.Core.NumberTheory.PowerFree.BinaryForms TruthMines.Core.NumberTheory.PowerFree.FiniteCounting
open scoped Classical Topology

noncomputable section

namespace IntegralOrbits

theorem count {g : ℕ} (hg : 2 ≤ g) :
    ∃ C M : ℝ, 0 < M ∧ ∀ (n : ℕ) (D : ℝ), (base g : ℝ)^n ≤ D →
      (n:ℝ) ≤ C + #(labels (curve g) D)*M := by
  have hd : (curve g).natDegree = 2*g+1 := chain_degree _
  obtain ⟨M,hm,h⟩ := uniform (F := curve g) (chain_simple _) (n := 2*g+2)
    (by omega) (by omega) (by omega)
  let E := hits (curve g) 1 2 ∪ hits (curve g) 2 1
  have hE : E.Finite := (forward (n := 2*g) (by omega)).union (backward (by omega))
  let p : ℕ → Point := fun k => (arg g k,1)
  have hi : Function.Injective p := fun _ _ he => (arg_strict g).injective (congrArg Prod.fst he)
  have hb : Bound (fun q : Point => q ∈ (fun x : ℤ => (x,(1:ℤ))) '' E)
      #((hE.image _).toFinset) :=
    Bound.of_subset (fun _ hx => (Set.Finite.mem_toFinset _).mpr hx) le_rfl
  refine ⟨#((hE.image (fun x : ℤ => (x,(1:ℤ)))).toFinset),M,hm,?_⟩
  intro n D hD
  have hc := hb.or (Bound.uniform (t := labels (curve g) D) (fun d _ => h d))
  rw [← card_range n,← card_image_of_injective _ hi]
  apply hc
  intro q hq
  obtain ⟨k,hk,rfl⟩ := mem_image.mp hq
  by_cases he : arg g k ∈ E
  · exact Or.inl ⟨_,he,rfl⟩
  have h1 : (1:ℝ) ≤ base g := by exact_mod_cast (base_gt g).le
  exact Or.inr (contribute he ((pow_le_pow_right₀ h1 (mem_range.mp hk)).trans hD))

theorem lower_bound {g : ℕ} (hg : 2 ≤ g) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ D : ℝ in atTop,
      c * log D ≤ (#(labels (curve g) D) : ℝ) := by
  obtain ⟨C,M,hm,h⟩ := count hg
  let R : ℝ := base g
  have hR : 1 < R := by unfold R; exact_mod_cast (base_gt g)
  have hr := log_pos hR
  have hp := zero_lt_one.trans hR
  refine ⟨1/(2*M*log R),by positivity,?_⟩
  filter_upwards [tendsto_log_atTop.eventually (eventually_ge_atTop (2*(C+1)*log R)),
    eventually_ge_atTop (1:ℝ)] with D h₀ hD
  let n := ⌊log D/log R⌋₊
  have hn : R^n ≤ D := by
    rw [← log_le_log_iff (by positivity) (zero_lt_one.trans_le hD),log_pow]
    exact (le_div_iff₀ hr).mp (Nat.floor_le (div_nonneg (log_nonneg hD) hr.le))
  have hl : log D < ((n:ℝ)+1)*log R := (div_lt_iff₀ hr).mp (Nat.lt_floor_add_one _)
  have hu := mul_le_mul_of_nonneg_right (h n D hn) hr.le
  rw [one_div,inv_mul_le_iff₀ (by positivity)]
  linarith only [hu,hl,h₀]

/-- Every genus at least two occurs. The two orbits are separated
even with projective substitutions over the algebraic closure. -/
theorem integral_orbits (g : ℕ) (hg : 2 ≤ g) :
    ((curve g).map (algebraMap ℤ ℚ)).Separable ∧ (curve g).natDegree = 2*g+1 ∧
    {d : ℤ | 0 < d ∧ Squarefree d ∧ two (curve g) d}.Infinite ∧
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ D : ℝ in atTop,
      c * log D ≤ (#(labels (curve g) D) : ℝ) := by
  refine ⟨chain_simple _,chain_degree _,?_,lower_bound hg⟩
  intro hf
  obtain ⟨c,hc,h⟩ := lower_bound hg
  have ht := tendsto_log_atTop.const_mul_atTop hc
  obtain ⟨D,h₁,h₂⟩ := (h.and (ht.eventually (eventually_gt_atTop (#hf.toFinset:ℝ)))).exists
  have hle : labels (curve g) D ⊆ hf.toFinset :=
    fun d hd => hf.mem_toFinset.mpr (mem_filter.mp hd).2
  exact (not_lt_of_ge (Nat.cast_le (α := ℝ) |>.mpr (card_le_card hle))) (h₂.trans_le h₁)

end IntegralOrbits
