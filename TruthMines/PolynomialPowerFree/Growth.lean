import TruthMines.PolynomialPowerFree.Projection
import Mathlib.Analysis.Polynomial.Basic

/-!
# Multiplicities and growth of the projection

Removing a fixed finite set of small arguments pays for both the
possible zeros in the two marked fibres and the leading terms of the
two polynomials. Multiplicities are at most the degree of the cover.
-/

open Filter Polynomial Finset TruthMines.Core.NumberTheory.AbcCounting

noncomputable section

namespace PolynomialPowerFree

theorem count_roots {F : ℤ[X]} (hF : F ≠ 0) (s : Finset ℕ)
    (h : ∀ i ∈ s, F.eval (i : ℤ) = 0) : #s ≤ F.natDegree := by
  classical
  calc
    _ ≤ #F.roots.toFinset := by
      apply card_le_card_of_injOn (fun i : ℕ => (i : ℤ))
      · intro i hi
        exact Multiset.mem_toFinset.mpr ((mem_roots hF).mpr (h i hi))
      · exact fun _ _ _ _ h => Int.ofNat_inj.mp h
    _ ≤ _ := F.roots.toFinset_card_le.trans F.card_roots'

theorem Pullback.multiplicity {F : ℤ[X]} (f : Pullback F) (s : Finset ℕ)
    (h : ∀ i ∈ s, Solution (f.raw i)) :
    #s ≤ f.P.natDegree * #(s.image f.triple) := by
  apply card_le_mul_card_image
  intro u hu
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
  let G := f.P - C (f.P.eval (i : ℤ))
  have hg : G.natDegree = f.P.natDegree :=
    natDegree_sub_eq_left_of_natDegree_lt (by rw [natDegree_C]; exact f.positive)
  rw [← hg]
  apply count_roots (ne_zero_of_natDegree_gt (f.positive.trans_eq hg.symm))
  intro j hj
  obtain ⟨hj,he⟩ := mem_filter.mp hj
  rw [show G = _ from rfl, eval_sub, eval_C]
  exact sub_eq_zero.mpr (f.same_value (h j hj) (h i hi) he)

private lemma real_eval (P : ℤ[X]) (n : ℕ) :
    (value P n : ℝ) = |(P.map (algebraMap ℤ ℝ)).eval (n : ℝ)| := by
  have he := eval_map_apply (p := P) (algebraMap ℤ ℝ) (n : ℤ)
  simp only [eq_intCast, Int.cast_natCast] at he
  rw [he, value, ← Int.cast_abs]
  rw [← Int.natCast_natAbs, Int.cast_natCast]

private lemma comparable {P Q : ℤ[X]} (hp : 0 < P.natDegree) (he : P.natDegree = Q.natDegree) :
    ∃ c : ℝ, 1 ≤ c ∧ ∀ᶠ n : ℕ in atTop,
      0 < value P n ∧ (value P n : ℝ) ≤ c * value Q n := by
  let p := P.map (algebraMap ℤ ℝ)
  let q := Q.map (algebraMap ℤ ℝ)
  have hinj := FaithfulSMul.algebraMap_injective ℤ ℝ
  have hn : p.natDegree = P.natDegree := natDegree_map_eq_of_injective hinj _
  have hm : q.natDegree = Q.natDegree := natDegree_map_eq_of_injective hinj _
  have hv : 0 < p.natDegree := hp.trans_eq hn.symm
  have he' : p.natDegree = q.natDegree := hn.trans (he.trans hm.symm)
  have hd : 0 < p.degree := natDegree_pos_iff_degree_pos.mp hv
  have hd' : 0 < q.degree := natDegree_pos_iff_degree_pos.mp (hv.trans_eq he')
  have heq : p.degree = q.degree := by
    rw [degree_eq_natDegree (ne_zero_of_natDegree_gt hv),
      degree_eq_natDegree (ne_zero_of_natDegree_gt (hv.trans_eq he')), he']
  let r := |p.leadingCoeff / q.leadingCoeff|
  have hlim := (p.div_tendsto_atTop_leadingCoeff_div_of_degree_eq q heq).abs
  have ht := tendsto_natCast_atTop_atTop (R := ℝ)
  refine ⟨r+1, le_add_of_nonneg_left (abs_nonneg _), ?_⟩
  filter_upwards [ht.eventually ((p.abs_tendsto_atTop hd).eventually_gt_atTop 0),
    ht.eventually ((q.abs_tendsto_atTop hd').eventually_gt_atTop 0),
    ht.eventually (hlim.eventually (gt_mem_nhds (show r < r+1 by linarith)))] with n ha hb hu
  simp only [abs_div] at hu
  refine ⟨?_,?_⟩
  · have hh : (0 : ℝ) < value P n := (real_eval P n).symm ▸ ha
    exact_mod_cast hh
  · rw [real_eval, real_eval]
    exact (div_lt_iff₀ hb).mp hu |>.le

theorem Pullback.growth {F : ℤ[X]} (f : Pullback F) :
    ∃ A B : ℝ, 1 ≤ A ∧ 1 ≤ B ∧ ∀ᶠ n : ℕ in atTop,
      f.T.eval (n : ℤ) ≠ 0 ∧ (value f.P n : ℝ) ≤ A * (n : ℝ)^f.P.natDegree ∧
        (value f.T n : ℝ) ≤ B * (n * (value f.P n : ℝ)) := by
  obtain ⟨A,hA,hp⟩ := comparable (Q := X ^ f.P.natDegree) f.positive
    (natDegree_X_pow ..).symm
  have ht : 0 < f.T.natDegree := by rw [f.degree]; omega
  obtain ⟨B,hB,hq⟩ := comparable (Q := X * f.P) ht
    (f.degree.trans (natDegree_X_mul (ne_zero_of_natDegree_gt f.positive)).symm)
  refine ⟨A,B,hA,hB,?_⟩
  filter_upwards [hp,hq] with n hn hm
  refine ⟨Int.natAbs_pos.mp hm.1, ?_, ?_⟩
  · simpa only [value, eval_pow, eval_X, Int.natAbs_pow, Int.natAbs_natCast, Nat.cast_pow] using hn.2
  · simpa only [value, eval_mul, eval_X, Int.natAbs_mul, Int.natAbs_natCast, Nat.cast_mul] using hm.2

end PolynomialPowerFree
