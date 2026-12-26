module

public import TruthMines.Results.TwistClusters.Edges
public import TruthMines.Results.TwistClusters.Goal

@[expose] public noncomputable section

namespace TruthMines.Results.TwistClusters

open HybridDensity Complex Finset MeasureTheory
open scoped Classical

/-! # A two-sided mean bound uniform through the critical line -/

open HybridDensity.LogFree Filter

variable {d : ℕ} {F : Family d} {τ κ : ℝ}

/-- Retain the specific inverse cutoff in the two-sided mean bound. -/
theorem control_product (hf : F.Admissible) {A : ℝ} (ha : 1 ≤ A) (hA : PrimeBound F A)
    (p : Lengths d τ κ) (hτ : 0 ≤ τ) (hκ : 0 < κ) :
    ∃ C D : ℝ, 0 < C ∧ κ ≤ D ∧ ∀ᶠ Q : ℝ in atTop,
      ∀ t : ℝ, |t| ≤ Q ^ τ → ∀ S : Finset Twist, Budget F S Q →
      (∀ x ∈ S, Multiple (F.Λ x) (G F p.P Q 0 x)) ∧
        Envelope (G F p.P Q 0) S t (Real.log Q) (C*Q) κ D := by
  obtain ⟨H,B,r,hH,hB,hr,hm⟩ := middle hf ha hA p hτ
  obtain ⟨C,hC,hg⟩ := crude hf p.P hτ
  obtain ⟨R,hR,hR'⟩ := right_line hκ p.inner
  let D := κ + 4 * expense d p.P τ
  have hD : κ ≤ D := le_add_of_nonneg_right (mul_nonneg (by norm_num) (expense_nonneg _ _ hτ))
  have hD' : expense d p.P τ ≤ 3*D/8 := by unfold D;linarith [expense_nonneg d p.P hτ]
  have hd : 0 < D := hκ.trans_le hD
  let K := max (C+1) (max (B * Real.exp (D*H/2)) (weightTwo F.a * (weightTwo F.b * 2)))
  have hk : C+1 ≤ K := le_max_left _ _
  have hK : 0 < K := by linarith
  have hK₁ : B * Real.exp (D*H/2) ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have hK₂ : weightTwo F.a * (weightTwo F.b * 2) ≤ K :=
    (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨K * 2^r * 4^r,D,by positivity,hD,?_⟩
  filter_upwards [hm,Scale.eventually hH] with Q hm h
  intro t ht S hb
  have hq : 1 < Q := by linarith [h.large]
  have hQ : 0 < Q := by linarith
  have hc : 0 < C := by linarith
  let g := G F p.P Q 0
  have hmul (i : Twist) (hi : i ∈ S) : Multiple (F.Λ i) (g i) := by
    obtain ⟨he,a,h₁,h₂⟩ := ordinary hf (hb i hi).1
    refine ⟨he,a * M F p.P Q 0 i,h₁.mul (differentiable_moll _ _ _),?_⟩
    rw [← mul_assoc,← h₂]
    rfl
  have hdif (i : Twist) (hi : i ∈ S) := (hmul i hi).diff
  have hleft := edge_left hg hC hτ h.large ht hb hr hD' hk
  have hright := edge_right (t := t) (r := r) hf p.P hq hb hR hR' hK₂
  have hmid := edge_middle h le_rfl hK₁ (hm t ht S hb)
  have hmid' := edge_middle h hD hK₁ (hm t ht S hb)
  have hx : 1/2 ≤ abscissa H Q := by unfold abscissa;linarith [h.step]
  have hx' : abscissa H Q < R := by unfold abscissa;linarith [h.small]
  have hcrude := deviation_growth hg hC hτ h.large ht hb hr
  have hl := interpolate hdif (by positivity) (by positivity) hd.le h.log.le
    le_rfl (by linarith : 1/8 < abscissa H Q) hcrude hleft hmid
  have hu := interpolate hdif (by positivity) (by positivity) hκ.le h.log.le
    (by linarith : 1/8 ≤ abscissa H Q) hx' hcrude hmid' hright
  have he : K * 2^r * 4^r * Q = K * Q * 2^r * 4^r := by ring
  rw [he]
  refine ⟨hmul,h.log,by positivity,hκ,hD,hdif,?_,?_⟩
  · intro z hz hz' ht'
    rcases le_total (abscissa H Q) z.re with h₁|h₁
    · exact hu z h₁ (hz'.trans hR) hz' ht'
    refine (hl z (by linarith) h₁ hz' ht').trans ?_
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (neg_le_neg hD) (sub_nonneg.mpr hz)) h.log.le
  exact fun z hz hz' ht' => hl z hz (hz'.trans hx) (by linarith) ht'

theorem control (hf : F.Admissible) {A : ℝ} (ha : 1 ≤ A) (hA : PrimeBound F A)
    (p : Lengths d τ κ) (hτ : 0 ≤ τ) (hκ : 0 < κ) : Control F τ κ := by
  obtain ⟨C,D,hC,hD,h⟩ := control_product hf ha hA p hτ hκ
  refine ⟨C,D,hC,hD,?_⟩
  filter_upwards [h] with Q hQ
  exact fun t ht S hb => ⟨G F p.P Q 0,hQ t ht S hb⟩

end TruthMines.Results.TwistClusters
