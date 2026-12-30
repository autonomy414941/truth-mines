module

public import TruthMines.Results.PadicDynamics.Branches
public import TruthMines.Core.NumberTheory.Arith.Place.RationalPadic

/-!
# Rational starting points

All iterates have a common denominator D. The proof uses p-integrality
at every step, without a positivity or integrality assumption on the
rational start. If the itinerary is aperiodic the numerators are distinct.
-/

@[expose] public section
noncomputable section

namespace TruthMines.PadicDynamics

open Core.NumberTheory Arith BetaExpansions Real

variable {p : ℕ} [hp : Fact p.Prime] {a b : ℤ → ℤ}
  {d : ℕ → ℤ} {z : ℕ → ℚ_[p]}

/-- The orbit after clearing a fixed denominator. -/
structure Lattice (p : ℕ) [Fact p.Prime] (r t : ℤ → ℚ)
    (d u : ℕ → ℤ) : Prop where
  orbit : Orbit (primePlace p) r t d (fun i => (u i : ℚ))
  norm : ∀ i, (primePlace p).abv (r (d i)) = (p : ℝ)⁻¹
  distinct : Function.Injective u

namespace AffineOrbit

private theorem clear_den (h : AffineOrbit p a b d z)
    (hr : z 0 ∈ Set.range (algebraMap ℚ ℚ_[p])) :
    ∃ (D : ℤ) (u : ℕ → ℤ), D ≠ 0 ∧ ∀ i, (u i : ℚ_[p]) = D * z i := by
  obtain ⟨q,hq⟩ := hr
  let D : ℤ := q.den
  have he (i : ℕ) : ∃ U : ℤ, (U : ℚ_[p]) = D * z i := by
    induction i with
    | zero =>
      refine ⟨q.num,?_⟩
      rw [← hq]
      simpa only [D,map_mul,map_natCast,map_intCast,Int.cast_natCast] using
        congrArg (algebraMap ℚ ℚ_[p]) (Rat.den_mul_eq_num q).symm
    | succ i ih =>
      obtain ⟨U,hU⟩ := ih
      let N := a (d i) * U + b (d i) * D
      have hN : (N : ℚ_[p]) = p * (D * z (i+1)) := by
        simp only [N,Int.cast_add,Int.cast_mul,hU]
        linear_combination -(D : ℚ_[p]) * (h.step i)
      have hd : (p : ℤ) ∣ N := by
        apply (Padic.norm_intCast_lt_one_iff (p := p)).mp
        rw [hN,norm_mul,norm_mul]
        exact (mul_le_of_le_one_right (norm_nonneg _)
          ((mul_le_of_le_one_right (norm_nonneg _) (h.unit _)).trans (Padic.norm_int_le_one _))).trans_lt
            Padic.norm_p_lt_one
      obtain ⟨V,hV⟩ := hd
      refine ⟨V,mul_left_cancel₀ (Nat.cast_ne_zero.mpr hp.out.ne_zero : (p : ℚ_[p]) ≠ 0) ?_⟩
      rw [← hN,hV,Int.cast_mul,Int.cast_natCast]
  choose u hu using he
  exact ⟨D,u,Int.ofNat_ne_zero.mpr q.den_ne_zero,hu⟩

theorem lattice (h : AffineOrbit p a b d z)
    (hr : z 0 ∈ Set.range (algebraMap ℚ ℚ_[p])) (hn : ¬ HasPeriodicTail d) :
    ∃ (r t : ℤ → ℚ) (u : ℕ → ℤ), Lattice p r t d u := by
  obtain ⟨D,u,hD,hu⟩ := h.clear_den hr
  have hs (i : ℕ) : (primePlace p).abv (slope p a (d i)) = (p : ℝ)⁻¹ := by
    rw [at_prime,h.slope_norm]
  refine ⟨slope p a,fun j => D * offset a b j,u,⟨h.finite,fun i => ?_,fun i => ?_,
    h.slope_ne,log p, log_pos (by exact_mod_cast hp.out.one_lt),fun i => ?_⟩,hs,?_⟩
  · apply (algebraMap ℚ ℚ_[p]).injective
    simp only [map_intCast,map_mul,map_add,hu]
    rw [h.inverse i]
    change (D : ℚ_[p]) * ((offset a b (d i) : ℚ_[p]) +
      (slope p a (d i) : ℚ_[p]) * z (i+1)) = D * (offset a b (d i) : ℚ_[p]) +
        (slope p a (d i) : ℚ_[p]) * (D * z (i+1))
    ring
  · rw [at_prime,Rat.cast_intCast]; exact Padic.norm_int_le_one _
  · rw [hs,exp_neg,exp_log (by exact_mod_cast hp.out.pos : 0 < (p : ℝ))]
  · intro i j he
    apply h.injective hn
    apply mul_left_cancel₀ (Int.cast_ne_zero.mpr hD : (D : ℚ_[p]) ≠ 0)
    rw [← hu,← hu,he]

end AffineOrbit

end TruthMines.PadicDynamics
