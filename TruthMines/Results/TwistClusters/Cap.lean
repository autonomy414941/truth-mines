module

public import TruthMines.Results.TwistClusters.Jensen
public import TruthMines.Results.HybridDensity.Reflection

@[expose] public noncomputable section

namespace TruthMines.Results.TwistClusters

open HybridDensity Complex Finset MeasureTheory
open scoped Classical

/-! # A uniform preliminary cap on the cluster size -/

open TruthMines.Core.NumberTheory.Analytic Metric

variable {d k : ℕ} {F : Family d} {τ Q t σ h : ℝ}

theorem ordinary (hf : F.Admissible) {x : Twist} (hx : x ∈ F.twists) :
    Multiple (F.Λ x) (F.L x) :=
  ⟨hf.entire x hx,ordinaryFactor F x,hf.differentiable_factor hx,familyL_eq F x⟩

private theorem log_cap (B : ℝ) (hB : 1 ≤ B) (m : ℕ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ Q : ℝ, 1 ≤ Q → 1 ≤ Real.log Q →
      Real.log (B * (Q * (4 * Q ^ τ)) ^ m * B) ≤
        K * Real.log Q * Real.log ((15/8)/(29/16)) := by
  let a := 2*Real.log B + m * Real.log 4
  let b := m * (1 + τ)
  let p := Real.log ((15/8)/(29/16))
  have hp : 0 < p := Real.log_pos (by norm_num)
  refine ⟨max 1 ((a+b)/p),le_max_left _ _,?_⟩
  intro X hX hx
  have h1 : 0 < B := by linarith
  have h2 : 0 < X := by linarith
  have ha : 0 ≤ a := by
    have := Real.log_nonneg hB
    have := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 4)
    unfold a; positivity
  have he : (a+b)/p * Real.log X * p ≤ max 1 ((a+b)/p) * Real.log X * p :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith)) hp.le
  refine le_trans ?_ he
  rw [mul_right_comm ((a+b)/p),div_mul_cancel₀ _ hp.ne',Real.log_mul (by positivity) h1.ne',
    Real.log_mul h1.ne' (by positivity),Real.log_pow,Real.log_mul h2.ne' (by positivity),
    Real.log_mul (by norm_num) (by positivity),Real.log_rpow h2]
  refine le_trans ?_ (show a + b*Real.log X ≤ (a+b)*Real.log X by nlinarith)
  unfold a b
  exact le_of_eq (by ring)

theorem cap (hf : F.Admissible) (hτ : 0 ≤ τ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ Q : ℝ, 1 ≤ Q → 1 ≤ Real.log Q →
      ∀ t σ h : ℝ, |t| ≤ Q ^ τ → 1/2 ≤ σ → h ≤ 1 →
      ∀ x ∈ F.twists, (x.q:ℝ) ≤ Q → ∀ k : ℕ, Cluster (F.Λ x) σ t h k →
        (k : ℝ) ≤ K * Real.log Q := by
  obtain ⟨B,hB,hg,hl⟩ := hf.strip_bound
  obtain ⟨K,hK,hk⟩ := log_cap (τ := τ) B hB (2*d)
  refine ⟨K,hK,?_⟩
  intro Q hQ hL t σ h ht hs hh x hx hq k hcl
  obtain ⟨Z,hz,hc⟩ := hcl
  have hp := Real.one_le_rpow hQ hτ
  have hm : 1 ≤ B * (Q * (4 * Q ^ τ)) ^ (2*d) :=
    one_le_mul_of_one_le_of_one_le hB (one_le_pow₀ (one_le_mul_of_one_le_of_one_le hQ (by linarith)))
  apply (mul_le_mul_iff_left₀ (Real.log_pos (by norm_num : (1:ℝ) < (15/8)/(29/16)))).mp
  refine le_trans ?_ (hk Q hQ hL)
  refine (ordinary hf hx).jensen hc (by norm_num) (by norm_num) ?_
    (hl x hx _ (dirichletZeroCenter_re t)) hm ?_
  · intro w hw
    obtain ⟨_,h₁,h₂,h₃⟩ := hz w hw
    exact mem_closedBall.mp (mem_dirichlet_jensen_disk (hs.trans h₁) h₂ (h₃.trans hh))
  intro w hw
  have hn := mem_closedBall_iff_norm.mp hw
  have hr := (Complex.abs_re_le_norm _).trans hn
  have hi := (Complex.abs_im_le_norm _).trans hn
  rw [sub_re,dirichletZeroCenter_re,abs_le] at hr
  rw [sub_im,dirichletZeroCenter_im] at hi
  have hu : 1 + |w.im| ≤ 4 * Q ^ τ := by linarith [abs_sub_abs_le_abs_sub w.im t]
  refine (hg x hx w (by linarith) (by linarith)).trans ?_
  gcongr

end TruthMines.Results.TwistClusters
