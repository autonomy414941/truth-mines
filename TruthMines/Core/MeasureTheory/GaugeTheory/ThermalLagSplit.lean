module

public import TruthMines.Core.MeasureTheory.GaugeTheory.ThermalLagRow

/-!
# Separating the two directions around a periodic cylinder

On all pairs of unselected modes together, the error is bounded by
their zero-lag weight. This uses symmetry of the absolute entries
and retains the full period in the power of the error.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.ThermalTransfer

open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (T : ThermalTransfer H) {p n i j t d : ℕ}

variable {o : T.Index} {A : H →L[ℂ] H} {r : ℝ}

theorem lag_swap_sum {f : T.Index × T.Index → ℝ} {x : ℝ} (h : HasSum f x) :
    HasSum (fun k : T.Index × T.Index => f k.swap) x :=
  (Equiv.prodComm T.Index T.Index).hasSum_iff.mpr h

theorem opposed (hn : n ≤ p) (hA : T.ReversibleEntries A) (a b : T.Index) :
    T.weight p 0 n A (a,b) + T.weight p 0 n A (b,a) ≤
      T.weight p 0 0 A (a,b) + T.weight p 0 0 A (b,a) := by
  have h : T.value a^(p-n)*T.value b^n + T.value b^(p-n)*T.value a^n ≤
      T.value a^p + T.value b^p := by
    have hp (x : ℝ) : x^p = x^(p-n)*x^n := by rw [← pow_add,Nat.sub_add_cancel hn]
    rw [hp (T.value a),hp (T.value b)]
    rcases le_total (T.value a) (T.value b) with h | h
    · nlinarith only [mul_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ (T.nonneg a) h (p-n)))
        (sub_nonneg.mpr (pow_le_pow_left₀ (T.nonneg a) h n))]
    · nlinarith only [mul_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ (T.nonneg b) h (p-n)))
        (sub_nonneg.mpr (pow_le_pow_left₀ (T.nonneg b) h n))]
  have hz : 0 ≤ T.Z p := tsum_nonneg fun k => pow_nonneg (T.nonneg k) p
  have hu := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h hz)
    (sq_nonneg ‖⟪T.basis a, A (T.basis b)⟫_ℂ‖)
  simp only [weight,mul_zero,zero_add,Nat.sub_zero,pow_zero,hA a b]
  simp only [div_eq_mul_inv] at hu ⊢
  linarith only [hu]

theorem return_le (hA : T.ReversibleEntries A) (ho : 0 < T.value o)
    (hn : 2*n ≤ p) (hp : 0 < p) {i' : T.Index} (hk : T.value i' ≤ r * T.value o) :
    T.weight p 0 n A (i',o) ≤ r^(p-2*n) * T.weight p 0 n A (o,i') := by
  have he : p-n = n+(p-2*n) := by omega
  have heq : T.weight p 0 n A (i',o) = T.weight p 0 (p-n) A (o,i') := by
    simp only [weight,mul_zero,zero_add,Nat.sub_sub_self (by omega : n ≤ p),hA o i']
    ring
  rw [heq,he,T.skip A ho (by omega : n+(p-2*n) ≤ p)]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (div_nonneg (T.nonneg _) ho.le) ((div_le_iff₀ ho).mpr hk) _)
    (T.weight_nonneg (by omega) _ _ _ _)

private theorem select_sum [DecidableEq T.Index] {f : T.Index × T.Index → ℝ}
    (h : Summable f) (hf : 0 ≤ f) (o : T.Index) :
    HasSum (fun k : T.Index × T.Index => if k.1 = o then f k else 0)
      (∑' l, f (o,l)) := by
  let g (k : T.Index × T.Index) := if k.1 = o then f k else 0
  have hg : Summable g := Summable.of_nonneg_of_le (fun k => by
    unfold g
    split
    · exact hf _
    · exact le_rfl) (fun k => by
      unfold g
      split
      · exact le_rfl
      · exact hf k) h
  rw [← show ∑' k, g k = ∑' l, f (o,l) from by
    rw [hg.tsum_prod,tsum_eq_single o]
    · simp [g]
    · intro a ha
      simp [g,ha]]
  exact hg.hasSum

theorem lag_upper (hA : T.ReversibleEntries A) (ho : 0 < T.value o)
    (hn : 2*n ≤ p) (hp : 0 < p) (hr : 0 ≤ r)
    (hk : ∀ k, k ≠ o → T.value k ≤ r * T.value o) :
    T.lag p n A ≤ (1+r^(p-2*n)) * T.leg p n A o + (1 - T.mass p o) * ‖A‖^2 := by
  classical
  have hs := T.lag_sum (by omega : n < p) A
  have hn' := T.select_sum hs.summable (T.weight_nonneg hp _ _ _) o
  have hz := T.lag_sum hp A
  have hz' := T.select_sum hz.summable (T.weight_nonneg hp _ _ _) o
  have hu := (hn'.mul_left (1+r^(p-2*n))).add (hz.sub hz')
  refine le_trans ?_ (add_le_add le_rfl (T.zero_outside hp A o))
  apply (mul_le_mul_iff_right₀ (by norm_num : (0:ℝ) < 2)).mp
  rw [two_mul,two_mul]
  refine hasSum_le (fun k => ?_) (hs.add (T.lag_swap_sum hs)) (hu.add (T.lag_swap_sum hu))
  rcases k with ⟨a,b⟩
  simp only [Prod.swap_prod_mk]
  have hz0 (k) : 0 ≤ T.weight p 0 0 A k := T.weight_nonneg hp 0 0 A k
  by_cases ha : a = o
  · subst a
    by_cases hb : b = o
    · subst b
      simp only [↓reduceIte,sub_self,add_zero]
      exact add_le_add (le_mul_of_one_le_left (T.weight_nonneg hp _ _ _ _) (by simp; positivity))
        (le_mul_of_one_le_left (T.weight_nonneg hp _ _ _ _) (by simp; positivity))
    simp only [ite_eq_right hb,↓reduceIte,sub_self,zero_add,add_zero,mul_zero,sub_zero]
    linarith only [T.return_le hA ho hn hp (hk b hb), hz0 (b,o)]
  by_cases hb : b = o
  · subst b
    simp only [ite_eq_right ha,↓reduceIte,sub_self,zero_add,add_zero,mul_zero,sub_zero]
    linarith only [T.return_le hA ho hn hp (hk a ha), hz0 (a,o)]
  simp only [ite_eq_right ha,ite_eq_right hb,mul_zero,zero_add,sub_zero]
  exact T.opposed (by omega) hA a b

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.ThermalTransfer
