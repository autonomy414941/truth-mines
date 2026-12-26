module

public import TruthMines.Results.WilsonSlabOverlap.Signs

@[expose] public section

noncomputable section

namespace TruthMines.Results.WilsonSlabOverlap

open MeasureTheory TruthMines.Core.MeasureTheory.GaugeTheory

variable {n : ℕ} [NeZero n] {b δ p : ℝ}

theorem product_tail (hp : 0 ≤ p) (hc : cost*p ≤ 1/2) (hn : 8 ≤ n)
    (h : ∀ o : Plane, Joint (replicaLaw n b) (separate o) (unreliable o δ) p)
    (x y : Site n) (he : x 0 = y 0) :
    (replicaLaw n b).real {u | spinPair x u * spinPair y u < 1-δ} ≤ 1538*p := by
  let A := unreliable plane12 δ x
  let B := unreliable plane12 δ y
  let C := {u | color x u ≠ color y u}
  have hU : {u | spinPair x u * spinPair y u < 1-δ} ⊆ (A ∪ B) ∪ C := by
    intro u hu
    by_contra hh
    simp only [A,B,C,unreliable,Set.mem_union,Set.mem_ofPred_eq,not_or,not_not,ne_eq] at hh
    exact not_lt_of_ge (reliable_product hh.1.1 hh.1.2 hh.2) hu
  have hc' : (replicaLaw n b).real C ≤ 1536*p := sign_order hp hc hn h x y he
  refine (measureReal_mono hU).trans ((measureReal_union_le _ _).trans ?_)
  exact (add_le_add ((measureReal_union_le A B).trans
    (add_le_add ((h plane12).one x) ((h plane12).one y))) hc').trans_eq (by ring)

theorem averaged (x y : Site n) (hδ : 0 ≤ δ)
    (h : (replicaLaw n b).real {u | spinPair x u * spinPair y u < 1-δ} ≤ 1538*p) :
    1-δ-3076*p ≤ overlapCorrelation b x y := by
  let μ := replicaLaw n b
  let F (u : Pair n) := spinPair x u * spinPair y u
  let A := {u | F u < 1-δ}
  have hf : Continuous F := (continuous_spinPair x).mul (continuous_spinPair y)
  have hm : MeasurableSet A := measurableSet_lt hf.measurable measurable_const
  have ha : Integrable (A.indicator (1 : Pair n → ℝ)) μ := (integrable_const 1).indicator hm
  have hu (u : Pair n) : 1-δ-2*A.indicator 1 u ≤ F u := by
    by_cases he : u ∈ A
    · rw [Set.indicator_of_mem he,Pi.one_apply]
      have hh : |F u| ≤ 1 := by
        unfold F
        rw [abs_mul]
        exact (mul_le_mul (abs_spinPair_le x u) (abs_spinPair_le y u)
          (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
      linarith [(abs_le.mp hh).1]
    · rw [Set.indicator_of_notMem he,mul_zero,sub_zero]
      exact le_of_not_gt he
  rw [← pair_integral]
  refine le_trans ?_ (integral_mono ((integrable_const _).sub (ha.const_mul 2))
    (compactInt hf) hu)
  change _ ≤ ∫ u, 1-δ-2*A.indicator 1 u ∂μ
  rw [integral_sub (integrable_const _) (ha.const_mul 2),integral_const_mul,
    integral_indicator_one hm,integral_const,probReal_univ,one_smul]
  change μ.real A ≤ _ at h
  linarith

theorem order : weakCouplingOrder := by
  intro ε hε
  let δ := min (ε/2) (1/2)
  have hδ : 0 < δ := by unfold δ; positivity
  have hδ' : δ ≤ 1/2 := min_le_right _ _
  have hδ'' : δ ≤ ε/2 := min_le_left _ _
  have hc : 0 ≤ cost := Nat.cast_nonneg _
  let p := min (δ/3076) (1/(2*(cost+1)))
  have hp : 0 < p := by unfold p; positivity
  have hp' : p ≤ δ/3076 := min_le_left _ _
  have hc' : cost*p ≤ 1/2 := by
    have h₁ : p ≤ 1/(2*(cost+1)) := min_le_right _ _
    linarith [(le_div_iff₀ (by positivity)).mp h₁]
  obtain ⟨B,n₀,h⟩ := local_order hδ hδ' hp (by linarith)
  refine ⟨B,max 8 n₀,fun b hb L _ heven hn x y hx hy => ?_⟩
  have hh := product_tail hp.le hc' (le_of_max_le_left hn)
    (h b hb L heven (le_of_max_le_right hn)) x y (hx.trans hy.symm)
  exact le_trans (by linarith) (averaged x y hδ.le hh)

end TruthMines.Results.WilsonSlabOverlap
