module

public import TruthMines.Results.SquarefreeBoxes.Passage

/-!
# Squarefree values in arbitrary rectangles, with a square-root saving

The squarefreeness hypothesis is over the rationals. The number of
variables is positive and arbitrary. The local count includes every
root modulo p², including singular ones. No hypothesis of good reduction
or absence of a local obstruction is imposed.
-/

@[expose] public section

open Filter MvPolynomial Finset
open scoped Classical Topology
noncomputable section
namespace SquarefreeBoxes

variable {α : Type} [Fintype α] [Nonempty α] {F : MvPolynomial α ℤ}

/-- The error in the count is bounded by the sum of absolute discrepancies.
The latter compares the count at each squarefree modulus, excluding zeros,
with the prediction from complete residue classes. -/
theorem results (hF : Squarefree (MvPolynomial.map (Int.castRingHom ℚ) F))
    {ε : ℝ} (he : 0 < ε) :
    Summable (fun p : Nat.Primes => frequency F p.val) ∧
    HasProd (fun p : Nat.Primes => 1 - frequency F p.val) (density F) ∧
    (0 < density F ↔ ∀ p : Nat.Primes, ∃ x : α → ℕ, ¬(p.val : ℤ)^2 ∣ output F x) ∧
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 0 < N → Summable (deviation F N) ∧
      |(count F N : ℝ) - (N : ℝ)^Fintype.card α * density F| ≤ ∑' m, deviation F N m ∧
      ∑' m, deviation F N m ≤ C * (N : ℝ)^((Fintype.card α : ℝ) - 1/2 + ε) := by
  have hp := prime_frequency hF
  have hl := product_limit hp
  obtain ⟨C,hC,h⟩ := distribution hF he
  refine ⟨hp,hl,density_pos_iff hp,C,hC,?_⟩
  intro N hN
  obtain ⟨hs,hd⟩ := h N hN
  refine ⟨hs,?_,hd⟩
  exact le_of_tendsto ((sifted_limit F N).sub (hl.const_mul ((N : ℝ)^Fintype.card α))).abs
    (Eventually.of_forall (fun s => finite_sieve F N s hs))

/-- For **every** rectangle with sides at least S the relative error
is bounded in terms of S alone. The implied constant depends on F
and ε. There is no upper bound on the other side lengths. -/
theorem rectangles (hF : Squarefree (MvPolynomial.map (Int.castRingHom ℚ) F))
    {ε : ℝ} (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ S : ℕ, 0 < S → ∀ A : α → ℕ, (∀ i, S ≤ A i) →
      |(rectCount F A : ℝ) / #(rect A) - density F| ≤ C * (S : ℝ)^(ε-1/2) := by
  let δ := min ε (1/4)
  have hd : 0 < δ := lt_min he (by norm_num)
  have hd' : δ < 1 / 2 := (min_le_right _ _).trans_lt (by norm_num)
  obtain ⟨B,hB,hb⟩ := pass_to_box hF hd hd'
  obtain ⟨_,_,_,C,hC,h⟩ := results hF hd
  refine ⟨B+C,by positivity,?_⟩
  intro S hs A ha
  have hc := avg_cube hs ((h S hs).2.1.trans (h S hs).2.2)
  rw [← avg_test]
  refine (abs_sub_le _ (avg (test F) (fun _ => S)) _).trans
    ((add_le_add (hb S hs A ha) hc).trans ?_)
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le
    (by exact_mod_cast hs) (sub_le_sub (min_le_left _ _) le_rfl)) (by positivity)

/-- Strong density, with all side lengths tending to infinity independently. -/
theorem strong_density (hF : Squarefree (MvPolynomial.map (Int.castRingHom ℚ) F)) :
    Tendsto (fun A : α → ℕ => (rectCount F A : ℝ) / #(rect A)) atTop (𝓝 (density F)) := by
  obtain ⟨C,_,h⟩ := rectangles hF (show (0 : ℝ) < 1/4 by norm_num)
  have ht : Tendsto (fun S : ℕ => C * (S : ℝ)^((1:ℝ)/4-1/2)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero, show (1:ℝ)/4-1/2 = -(1/4) by norm_num]
      using ((tendsto_rpow_neg_atTop (show (0 : ℝ) < 1/4 by norm_num)).comp
        tendsto_natCast_atTop_atTop).const_mul C
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨S,hs,hS⟩ := ((eventually_gt_atTop (0 : ℕ)).and (ht.eventually (gt_mem_nhds he))).exists
  filter_upwards [eventually_ge_atTop (fun _ : α => S)] with A ha
  rw [Real.dist_eq]
  exact (h S hs A ha).trans_lt hS

end SquarefreeBoxes
