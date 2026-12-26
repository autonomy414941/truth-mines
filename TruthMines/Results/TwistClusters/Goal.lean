module

public import TruthMines.Results.TwistClusters.Budget
public import TruthMines.Results.TwistClusters.Count
public import TruthMines.Results.TwistClusters.Cap

@[expose] public noncomputable section

namespace TruthMines.Results.TwistClusters

open HybridDensity Complex Finset MeasureTheory
open scoped Classical

/-! # From mean square control to the joint exponential tail -/

open Filter

variable {d : ℕ} {F : Family d} {τ κ : ℝ}

def Control (F : Family d) (τ κ : ℝ) : Prop :=
  ∃ C D : ℝ, 0 < C ∧ κ ≤ D ∧ ∀ᶠ Q : ℝ in atTop,
    ∀ t : ℝ, |t| ≤ Q ^ τ → ∀ S : Finset Twist, Budget F S Q →
    ∃ g : Twist → ℂ → ℂ, (∀ x ∈ S, Multiple (F.Λ x) (g x)) ∧
      Envelope g S t (Real.log Q) (C*Q) κ D

theorem finish (hf : F.Admissible) (hτ : 0 ≤ τ) (hκ : 0 < κ) (h : Control F τ κ) :
    ∃ c C Q₀ : ℝ, 0 < c ∧ 0 < C ∧ 2 ≤ Q₀ ∧
      ∀ Q : ℝ, Q₀ ≤ Q → ∀ t σ : ℝ, |t| ≤ Q ^ τ → 1 / 2 ≤ σ → σ ≤ 1 →
        ∀ k : ℕ, 1 ≤ k → ∀ S : Finset Twist,
          (∀ x ∈ S, x ∈ F.twists ∧ (x.q : ℝ) ≤ Q ∧
            Cluster (F.Λ x) σ t (min 1 (c * k / Real.log Q)) k) →
          (S.card : ℝ) ≤ C * Q ^ 2 *
            Real.exp (-2 * κ * (σ - 1 / 2) * Real.log Q - c * k) := by
  obtain ⟨C,D,hC,hD,h⟩ := h
  obtain ⟨K,hK,hcap⟩ := cap hf hτ
  have hd := hκ.trans_le hD
  have hk0 : 0 < K := by linarith
  let a := min (1/(64*K)) (Real.log 2 / (29*D+κ))
  have ha : 0 < a := by
    have := Real.log_pos (by norm_num : (1:ℝ) < 2)
    unfold a; positivity
  have hc := fee_pos hκ ha
  let c := min a (2*κ*a)
  refine ⟨c,(fee κ a + 68)*C^2,?_⟩
  obtain ⟨Q₀,h₀⟩ := eventually_atTop.1 (h.and ((eventually_ge_atTop 2).and
    (Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1))))
  refine ⟨Q₀,by unfold c; positivity,by positivity,(h₀ _ le_rfl).2.1,?_⟩
  intro Q hQ t σ ht hs hs' k hk S hS
  obtain ⟨he,hq,hl⟩ := h₀ Q hQ
  have hL : 0 < Real.log Q := by linarith
  have hp : 0 < Q := by linarith
  rcases S.eq_empty_or_nonempty with hS₀|⟨i,hi⟩
  · rw [hS₀,card_empty,Nat.cast_zero]; positivity
  obtain ⟨g,hg,e⟩ := he t ht S fun x hx => ⟨(hS x hx).1,(hS x hx).2.1⟩
  have hb := hcap Q (by linarith) hl t σ _ ht hs (min_le_left _ _) i
    (hS i hi).1 (hS i hi).2.1 k (hS i hi).2.2
  let r := a * k / Real.log Q
  have hk' : 0 < (k:ℝ) := by exact_mod_cast hk
  have hr : 0 < r := by unfold r; positivity
  have hscale : r * Real.log Q = a*k := div_mul_cancel₀ _ hL.ne'
  have hr' : r ≤ 1/64 := by
    apply (div_le_iff₀ hL).mpr
    refine (mul_le_mul (min_le_left _ _) hb hk'.le (by positivity)).trans ?_
    field_simp
    exact le_rfl
  have hgap : (29*D+κ)*a ≤ Real.log 2 := by
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have hh : min 1 (c * k / Real.log Q) ≤ r :=
    (min_le_right _ _).trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (min_le_left _ _) hk'.le) hL.le)
  refine (e.count hg hs hs' hk ha hr hr' hscale hgap hh fun x hx => (hS x hx).2.2).trans ?_
  unfold cost
  rw [mul_pow,← mul_assoc,← mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.exp_le_exp.mpr
  have hm := mul_le_mul_of_nonneg_right (show c ≤ 2*κ*a from min_le_right _ _) hk'.le
  linarith [congrArg (fun y => 2*κ*y) hscale]

end TruthMines.Results.TwistClusters
