module

public import TruthMines.Results.YauMinimalHypersurfaceEigenvalue.MinimalHypersurfaceCalculus
public import Mathlib.Topology.UniformSpace.HeineCantor
public import Mathlib.Topology.MetricSpace.Cauchy
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import TruthMines.Results.YauMinimalHypersurfaceEigenvalue.Statement.CauchyRiemann

/-!
# Self-Contained 1D Cauchy-Riemann Integration and Parametric `SurfaceIntegralFunctional` Calculus

Provides a pure-kernel (zero-`MeasureTheory`) one-dimensional dyadic midpoint Cauchy-Riemann
integral `cInt a b f` on closed intervals `[a, b]`, parametric continuity and differentiation
under the integral sign (`SurfaceIntegralFunctional.continuous_param`,
`SurfaceIntegralFunctional.hasDerivAt_param`) for arbitrary `SurfaceIntegralFunctional Sigma` on
compact spaces `Sigma`, and chain-rule helpers for `HasContPartialsOn` used to construct the
general Riemannian surface measure on `EmbeddedMinimalSphereHypersurface m`.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.YauMinimalHypersurfaceEigenvalue

open scoped BigOperators

lemma cont_add {X : Type*} [TopologicalSpace X] {f g : X → ℝ}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun p => f p + g p) := hf.add hg

lemma cont_mul {X : Type*} [TopologicalSpace X] {f g : X → ℝ}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun p => f p * g p) := hf.mul hg

lemma cont_sq {X : Type*} [TopologicalSpace X] {g : X → ℝ}
    (hg : Continuous g) :
    Continuous (fun p => (g p) ^ 2) := hg.pow 2

lemma dyadicMidSum_sub (a b : ℝ) (f g : ℝ → ℝ) (N : ℕ) :
    dyadicMidSum a b (fun t => f t - g t) N = dyadicMidSum a b f N - dyadicMidSum a b g N := by
  unfold dyadicMidSum
  rw [Finset.sum_sub_distrib, mul_sub]

lemma dyadicMidSum_shift (a b s : ℝ) (f : ℝ → ℝ) (N : ℕ) :
    dyadicMidSum a b (fun t => f (t + s)) N = dyadicMidSum (a + s) (b + s) f N := by
  unfold dyadicMidSum dyadicMidNode
  have hdiff : (b + s) - (a + s) = b - a := by ring
  simp_rw [hdiff]
  congr 1
  refine Finset.sum_congr rfl (fun j _ => ?_)
  congr 1; ring

/-- Midpoint halving `[a, b] = [a, (a + b) / 2] ∪ [(a + b) / 2, b]` holds identically at every
finite dyadic level `N`. -/
lemma dyadicMidSum_midpoint_split (a b : ℝ) (f : ℝ → ℝ) (N : ℕ) :
    dyadicMidSum a b f (N + 1) =
      dyadicMidSum a ((a + b) / 2) f N + dyadicMidSum ((a + b) / 2) b f N := by
  unfold dyadicMidSum
  have hsplit_sum :
      (∑ j : Fin (2 ^ (N + 1)), f (dyadicMidNode a b (N + 1) j)) =
        (∑ j : Fin (2 ^ N), f (dyadicMidNode a ((a + b) / 2) N j)) +
        (∑ j : Fin (2 ^ N), f (dyadicMidNode ((a + b) / 2) b N j)) := by
    let e : Fin (2 ^ N) ⊕ Fin (2 ^ N) ≃ Fin (2 ^ (N + 1)) :=
      { toFun := fun s =>
          match s with
          | Sum.inl j => ⟨j.1, by
              let jv : ℕ := j.1
              have hj : jv < 2 ^ N := j.2
              have hp : 2 ^ (N + 1) = 2 ^ N * 2 := pow_succ 2 N
              omega⟩
          | Sum.inr j => ⟨2 ^ N + j.1, by
              let jv : ℕ := j.1
              have hj : jv < 2 ^ N := j.2
              have hp : 2 ^ (N + 1) = 2 ^ N * 2 := pow_succ 2 N
              omega⟩
        invFun := fun k =>
          if hk : k.1 < 2 ^ N then
            Sum.inl ⟨k.1, hk⟩
          else
            Sum.inr ⟨k.1 - 2 ^ N, by
              let kv : ℕ := k.1
              have hk2 : kv < 2 ^ (N + 1) := k.2
              have hp : 2 ^ (N + 1) = 2 ^ N * 2 := pow_succ 2 N
              omega⟩
        left_inv := by
          rintro (j | j)
          · simp [j.2]
          · have hnot : ¬ (2 ^ N + j.1 < 2 ^ N) := by omega
            simp [hnot]
        right_inv := fun k => by
          by_cases hk : k.1 < 2 ^ N
          · simp [hk]
          · simp [hk]; ext; dsimp; omega }
    rw [← Equiv.sum_comp e (fun k => f (dyadicMidNode a b (N + 1) k)), Fintype.sum_sum_type]
    congr 1
    · refine Finset.sum_congr rfl (fun j _ => ?_)
      apply congrArg f
      dsimp [e]
      unfold dyadicMidNode
      have hpow : ((2 : ℝ) ^ (N + 1 + 1)) = 2 * (2 : ℝ) ^ (N + 1) := by rw [pow_succ]; ring
      have h2ne : ((2 : ℝ) ^ (N + 1)) ≠ 0 := by positivity
      rw [hpow]
      field_simp [h2ne]; ring
    · refine Finset.sum_congr rfl (fun j _ => ?_)
      apply congrArg f
      dsimp [e]
      unfold dyadicMidNode
      push_cast
      have hpow1 : ((2 : ℝ) ^ (N + 1)) = 2 * (2 : ℝ) ^ N := by rw [pow_succ]; ring
      have hpow2 : ((2 : ℝ) ^ (N + 1 + 1)) = 4 * (2 : ℝ) ^ N := by
        rw [pow_succ, pow_succ]; ring
      have h2ne : ((2 : ℝ) ^ N) ≠ 0 := by positivity
      rw [hpow2, hpow1]
      field_simp [h2ne]; ring
  rw [hsplit_sum]
  have hpow : ((2 : ℝ) ^ (N + 1)) = 2 * (2 : ℝ) ^ N := by rw [pow_succ]; ring
  have h2ne : ((2 : ℝ) ^ N) ≠ 0 := by positivity
  rw [hpow]
  field_simp [h2ne]; ring

lemma cInt_sub {a b : ℝ} (hab : a ≤ b) {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc a b)) (hg : ContinuousOn g (Set.Icc a b)) :
    cInt a b (fun t => f t - g t) = cInt a b f - cInt a b g := by
  refine cInt_eq_of_tendsto ?_
  rw [funext (dyadicMidSum_sub a b f g)]
  exact (tendsto_dyadicMidSum hab hf).sub (tendsto_dyadicMidSum hab hg)

lemma cInt_shift (a b s : ℝ) (f : ℝ → ℝ) :
    cInt a b (fun t => f (t + s)) = cInt (a + s) (b + s) f := by
  have hsum : dyadicMidSum a b (fun t => f (t + s)) = dyadicMidSum (a + s) (b + s) f :=
    funext (dyadicMidSum_shift a b s f)
  unfold cInt
  rw [hsum]

lemma cInt_midpoint_split {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc a b)) :
    cInt a b f = cInt a ((a + b) / 2) f + cInt ((a + b) / 2) b f := by
  have hL : Set.Icc a ((a + b) / 2) ⊆ Set.Icc a b :=
    fun x hx => ⟨hx.1, by linarith [hx.2]⟩
  have hR : Set.Icc ((a + b) / 2) b ⊆ Set.Icc a b :=
    fun x hx => ⟨by linarith [hx.1], hx.2⟩
  have ht1 := (tendsto_dyadicMidSum hab hf).comp (Filter.tendsto_add_atTop_nat 1)
  have ht2 := (tendsto_dyadicMidSum (by linarith) (hf.mono hL)).add
    (tendsto_dyadicMidSum (by linarith) (hf.mono hR))
  have heq : (dyadicMidSum a b f ∘ fun N => N + 1) =
      (fun N => dyadicMidSum a ((a + b) / 2) f N + dyadicMidSum ((a + b) / 2) b f N) :=
    funext (dyadicMidSum_midpoint_split a b f)
  rw [heq] at ht1
  exact tendsto_nhds_unique ht1 ht2

/-- Rate bound between `cInt a b f` and `dyadicMidSum a b f N` under modulus `ε` at scale `2^N`. -/
lemma abs_cInt_sub_dyadicMidSum_le {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc a b)) {ε : ℝ} (hε : 0 ≤ ε) (N : ℕ)
    (hmod : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, |x - y| ≤ (b - a) / ((2 : ℝ) ^ N) →
      |f x - f y| ≤ ε) :
    |cInt a b f - dyadicMidSum a b f N| ≤ (b - a) * ε := by
  have ht :
      Filter.Tendsto
        (fun k => |dyadicMidSum a b f (N + k) - dyadicMidSum a b f N|)
        Filter.atTop
        (nhds |cInt a b f - dyadicMidSum a b f N|) := by
    have hshift : Filter.Tendsto (fun k => N + k) Filter.atTop Filter.atTop := by
      simpa [add_comm] using (Filter.tendsto_add_atTop_nat N)
    exact (((tendsto_dyadicMidSum hab hf).comp hshift).sub_const _).abs
  exact le_of_tendsto ht
    (Filter.Eventually.of_forall (fun k => dyadicMidSum_block_diff_le hab hε N k hmod))

/-- **Endpoint Continuity of `cInt` on Subintervals `[a_n, b_n] ⊆ [a, b]`**:
If `a ≤ b`, `ContinuousOn f (Set.Icc a b)`, `a ≤ a_n ≤ b_n ≤ b`, `a_n → a`, and `b_n → b`, then
`cInt (a_n n) (b_n n) f → cInt a b f`. -/
theorem cInt_tendsto_subinterval {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc a b))
    {an bn : ℕ → ℝ}
    (hsub : ∀ n : ℕ, a ≤ an n ∧ an n ≤ bn n ∧ bn n ≤ b)
    (ha : Filter.Tendsto an Filter.atTop (nhds a))
    (hb : Filter.Tendsto bn Filter.atTop (nhds b)) :
    Filter.Tendsto (fun n => cInt (an n) (bn n) f) Filter.atTop (nhds (cInt a b f)) := by
  -- Uniform bound `|f x| ≤ M` on compact `[a, b]`:
  obtain ⟨M, hM⟩ : ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ Set.Icc a b, |f x| ≤ M := by
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
    refine ⟨max C 0, le_max_right _ _, fun x hx => le_trans (by simpa [Real.norm_eq_abs] using hC x hx) (le_max_left _ _)⟩
  have huc : UniformContinuousOn f (Set.Icc a b) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hf
  rw [Metric.uniformContinuousOn_iff] at huc
  rw [Metric.tendsto_atTop]
  intro ε hε
  set η : ℝ := ε / (2 * (M + (b - a) + 1))
  have hden_pos : 0 < M + (b - a) + 1 := by linarith [hM.1, sub_nonneg.mpr hab]
  have hη_pos : 0 < η := div_pos hε (by positivity)
  obtain ⟨δ, hδ_pos, hδ⟩ := huc η hη_pos
  set ρ : ℝ := min (δ / 3) (η / 3)
  have hρ_pos : 0 < ρ := lt_min (by positivity) (by positivity)
  rw [Metric.tendsto_atTop] at ha hb
  obtain ⟨Na, hNa⟩ := ha ρ hρ_pos
  obtain ⟨Nb, hNb⟩ := hb ρ hρ_pos
  refine ⟨max Na Nb, fun n hn => ?_⟩
  have han : |an n - a| < ρ := by
    simpa [Real.dist_eq] using hNa n (le_trans (le_max_left _ _) hn)
  have hbn : |bn n - b| < ρ := by
    simpa [Real.dist_eq] using hNb n (le_trans (le_max_right _ _) hn)
  obtain ⟨h1, h2, h3⟩ := hsub n
  have hsub_n : Set.Icc (an n) (bn n) ⊆ Set.Icc a b :=
    fun x hx => ⟨le_trans h1 hx.1, le_trans hx.2 h3⟩
  -- Uniform-in-N bound between `dyadicMidSum (an n) (bn n) f N` and `dyadicMidSum a b f N`:
  have hsum_diff :
      ∀ N : ℕ,
        |dyadicMidSum (an n) (bn n) f N - dyadicMidSum a b f N| ≤
          2 * ρ * M + (b - a) * η := by
    intro N
    unfold dyadicMidSum
    have hsplit :
        ((bn n - an n) / (2 : ℝ) ^ N) * (∑ j : Fin (2 ^ N), f (dyadicMidNode (an n) (bn n) N j)) -
          ((b - a) / (2 : ℝ) ^ N) * (∑ j : Fin (2 ^ N), f (dyadicMidNode a b N j)) =
        (((bn n - an n) - (b - a)) / (2 : ℝ) ^ N) *
            (∑ j : Fin (2 ^ N), f (dyadicMidNode (an n) (bn n) N j)) +
          ((b - a) / (2 : ℝ) ^ N) *
            (∑ j : Fin (2 ^ N),
              (f (dyadicMidNode (an n) (bn n) N j) - f (dyadicMidNode a b N j))) := by
      rw [Finset.sum_sub_distrib]; ring
    rw [hsplit]
    refine le_trans (abs_add_le _ _) (add_le_add ?_ ?_)
    · rw [abs_mul, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ N)]
      have hlen_diff : |(bn n - an n) - (b - a)| ≤ 2 * ρ := by
        have : (bn n - an n) - (b - a) = (bn n - b) - (an n - a) := by ring
        rw [this]
        exact le_trans (abs_sub _ _) (by linarith)
      have hsum_M :
          |∑ j : Fin (2 ^ N), f (dyadicMidNode (an n) (bn n) N j)| ≤ ((2 : ℝ) ^ N) * M := by
        refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
        calc
          (∑ j : Fin (2 ^ N), |f (dyadicMidNode (an n) (bn n) N j)|)
              ≤ ∑ _j : Fin (2 ^ N), M :=
                Finset.sum_le_sum (fun j _ => hM.2 _ (hsub_n (dyadicMidNode_mem_Icc h2 N j)))
          _ = ((2 : ℝ) ^ N) * M := by simp [Finset.sum_const, nsmul_eq_mul]
      have h2ne : ((2 : ℝ) ^ N) ≠ 0 := by positivity
      calc
        |(bn n - an n) - (b - a)| / (2 : ℝ) ^ N *
            |∑ j : Fin (2 ^ N), f (dyadicMidNode (an n) (bn n) N j)|
            ≤ (2 * ρ / (2 : ℝ) ^ N) * (((2 : ℝ) ^ N) * M) :=
              mul_le_mul (div_le_div_of_nonneg_right hlen_diff (by positivity)) hsum_M
                (abs_nonneg _) (by positivity)
        _ = 2 * ρ * M := by field_simp [h2ne]
    · rw [abs_mul, abs_of_nonneg (div_nonneg (sub_nonneg.mpr hab) (by positivity))]
      have hsum_η :
          |∑ j : Fin (2 ^ N),
              (f (dyadicMidNode (an n) (bn n) N j) - f (dyadicMidNode a b N j))| ≤
            ((2 : ℝ) ^ N) * η := by
        refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
        have hj_le :
            ∀ j : Fin (2 ^ N),
              |f (dyadicMidNode (an n) (bn n) N j) - f (dyadicMidNode a b N j)| ≤ η := by
          intro j
          have hdist : dist (dyadicMidNode (an n) (bn n) N j) (dyadicMidNode a b N j) < δ := by
            rw [Real.dist_eq]
            unfold dyadicMidNode
            set θ : ℝ := (2 * (j.1 : ℝ) + 1) / (2 : ℝ) ^ (N + 1)
            have hθ0 : 0 ≤ θ := by dsimp [θ]; positivity
            have hθ1 : θ ≤ 1 := by
              dsimp [θ]
              rw [div_le_one (by positivity)]
              have hj1 : (j.1 : ℝ) + 1 ≤ (2 : ℝ) ^ N := by
                have : j.1 + 1 ≤ 2 ^ N := Nat.succ_le_of_lt j.2
                exact_mod_cast this
              have hp : (2 : ℝ) ^ (N + 1) = 2 * (2 : ℝ) ^ N := by rw [pow_succ]; ring
              linarith
            have hid : (an n + θ * (bn n - an n)) - (a + θ * (b - a)) =
                (1 - θ) * (an n - a) + θ * (bn n - b) := by ring
            rw [hid]
            have htri : |(1 - θ) * (an n - a) + θ * (bn n - b)| ≤
                (1 - θ) * |an n - a| + θ * |bn n - b| := by
              refine le_trans (abs_add_le _ _) ?_
              rw [abs_mul, abs_mul, abs_of_nonneg (by linarith), abs_of_nonneg hθ0]
            have hcomb : (1 - θ) * |an n - a| + θ * |bn n - b| < ρ := by
              rcases eq_or_lt_of_le hθ0 with hθ_eq | hθ_pos
              · rw [← hθ_eq]; linarith [han]
              · have hA : (1 - θ) * |an n - a| ≤ (1 - θ) * ρ :=
                  mul_le_mul_of_nonneg_left (le_of_lt han) (by linarith)
                have hB : θ * |bn n - b| < θ * ρ :=
                  mul_lt_mul_of_pos_left hbn hθ_pos
                linarith
            have hρ_lt : ρ < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
            exact lt_of_le_of_lt htri (lt_trans hcomb hρ_lt)
          have hfc := hδ _ (hsub_n (dyadicMidNode_mem_Icc h2 N j)) _ (dyadicMidNode_mem_Icc hab N j) hdist
          rw [Real.dist_eq] at hfc
          exact le_of_lt hfc
        calc
          (∑ j : Fin (2 ^ N),
              |f (dyadicMidNode (an n) (bn n) N j) - f (dyadicMidNode a b N j)|)
              ≤ ∑ _j : Fin (2 ^ N), η := Finset.sum_le_sum (fun j _ => hj_le j)
          _ = ((2 : ℝ) ^ N) * η := by simp [Finset.sum_const, nsmul_eq_mul]
      have h2ne : ((2 : ℝ) ^ N) ≠ 0 := by positivity
      calc
        (b - a) / (2 : ℝ) ^ N *
            |∑ j : Fin (2 ^ N),
                (f (dyadicMidNode (an n) (bn n) N j) - f (dyadicMidNode a b N j))|
            ≤ ((b - a) / (2 : ℝ) ^ N) * (((2 : ℝ) ^ N) * η) :=
              mul_le_mul_of_nonneg_left hsum_η (div_nonneg (sub_nonneg.mpr hab) (by positivity))
        _ = (b - a) * η := by field_simp [h2ne]
  have hlim_le :
      |cInt (an n) (bn n) f - cInt a b f| ≤ 2 * ρ * M + (b - a) * η := by
    have ht1 := tendsto_dyadicMidSum h2 (hf.mono hsub_n)
    have ht2 := tendsto_dyadicMidSum hab hf
    exact le_of_tendsto (ht1.sub ht2).abs (Filter.Eventually.of_forall hsum_diff)
  rw [Real.dist_eq]
  have hρ_le : ρ ≤ η / 3 := min_le_right _ _
  have hbound : 2 * ρ * M + (b - a) * η < (M + (b - a) + 1) * η := by
    nlinarith [hM.1, hη_pos, hρ_le]
  have heq_η : (M + (b - a) + 1) * η = ε / 2 := by
    dsimp [η]; field_simp [ne_of_gt hden_pos]
  linarith

/-- **Fubini's Theorem for `cInt` on Compact Rectangles `[a, b] × [c, d]`**:
If `a ≤ b`, `c ≤ d`, and `F : ℝ × ℝ → ℝ` is continuous on `Set.Icc a b ×ˢ Set.Icc c d`, then
`cInt a b (fun x => cInt c d (fun y => F (x, y))) = cInt c d (fun y => cInt a b (fun x => F (x, y)))`. -/
theorem cInt_comm {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    {F : ℝ × ℝ → ℝ} (hF : ContinuousOn F (Set.Icc a b ×ˢ Set.Icc c d)) :
    cInt a b (fun x => cInt c d (fun y => F (x, y))) =
      cInt c d (fun y => cInt a b (fun x => F (x, y))) := by
  have hcomp : IsCompact (Set.Icc a b ×ˢ Set.Icc c d) := isCompact_Icc.prod isCompact_Icc
  have huc : UniformContinuousOn F (Set.Icc a b ×ˢ Set.Icc c d) :=
    hcomp.uniformContinuousOn_of_continuous hF
  rw [Metric.uniformContinuousOn_iff] at huc
  -- Continuity of the inner integrals:
  have hcont_x : ContinuousOn (fun x => cInt c d (fun y => F (x, y))) (Set.Icc a b) := by
    rw [Metric.continuousOn_iff]
    intro x₀ hx₀ ε hε
    rcases eq_or_lt_of_le hcd with rfl | hlt_cd
    · refine ⟨1, zero_lt_one, fun x _ _ => ?_⟩
      have h0 : ∀ z : ℝ, cInt c c (fun y => F (z, y)) = 0 := by
        intro z
        have hs : dyadicMidSum c c (fun y => F (z, y)) = fun _ => 0 := by
          funext N; unfold dyadicMidSum; simp
        exact cInt_eq_of_tendsto (by rw [hs]; exact tendsto_const_nhds)
      simp [h0, hε]
    · set η : ℝ := ε / (2 * (d - c))
      have hη_pos : 0 < η := div_pos hε (by positivity [sub_pos.mpr hlt_cd])
      obtain ⟨δ, hδ_pos, hδ⟩ := huc η hη_pos
      refine ⟨δ, hδ_pos, fun x hx hdist => ?_⟩
      rw [Real.dist_eq]
      have hfy : ∀ z ∈ Set.Icc a b, ContinuousOn (fun y => F (z, y)) (Set.Icc c d) :=
        fun z hz => hF.comp (continuous_const.prodMk continuous_id).continuousOn
          (fun y hy => ⟨hz, hy⟩)
      rw [← cInt_sub hcd (hfy x hx) (hfy x₀ hx₀)]
      have hup : cInt c d (fun y => F (x, y) - F (x₀, y)) ≤ (d - c) * η := by
        have hc_const : (d - c) * η = cInt c d (fun _ => η) := by rw [cInt_const]; ring
        rw [hc_const]
        refine cInt_mono hcd ((hfy x hx).sub (hfy x₀ hx₀)) continuousOn_const (fun y hy => ?_)
        have hd_p : dist (x, y) (x₀, y) < δ := by simpa [Prod.dist_eq] using hdist
        have h1 := hδ (x, y) ⟨hx, hy⟩ (x₀, y) ⟨hx₀, hy⟩ hd_p
        rw [Real.dist_eq] at h1
        exact le_of_lt (lt_of_le_of_lt (le_abs_self _) h1)
      have hlo : -((d - c) * η) ≤ cInt c d (fun y => F (x, y) - F (x₀, y)) := by
        have hc_const : -((d - c) * η) = cInt c d (fun _ => -η) := by rw [cInt_const]; ring
        rw [hc_const]
        refine cInt_mono hcd continuousOn_const ((hfy x hx).sub (hfy x₀ hx₀)) (fun y hy => ?_)
        have hd_p : dist (x, y) (x₀, y) < δ := by simpa [Prod.dist_eq] using hdist
        have h1 := hδ (x, y) ⟨hx, hy⟩ (x₀, y) ⟨hx₀, hy⟩ hd_p
        rw [Real.dist_eq] at h1
        linarith [(abs_lt.mp h1).1]
      have hprod : (d - c) * η = ε / 2 := by
        dsimp [η]; field_simp [ne_of_gt (sub_pos.mpr hlt_cd)]
      rw [abs_lt]; refine ⟨by linarith, by linarith⟩
  have hcont_y : ContinuousOn (fun y => cInt a b (fun x => F (x, y))) (Set.Icc c d) := by
    rw [Metric.continuousOn_iff]
    intro y₀ hy₀ ε hε
    rcases eq_or_lt_of_le hab with rfl | hlt_ab
    · refine ⟨1, zero_lt_one, fun y _ _ => ?_⟩
      have h0 : ∀ z : ℝ, cInt a a (fun x => F (x, z)) = 0 := by
        intro z
        have hs : dyadicMidSum a a (fun x => F (x, z)) = fun _ => 0 := by
          funext N; unfold dyadicMidSum; simp
        exact cInt_eq_of_tendsto (by rw [hs]; exact tendsto_const_nhds)
      simp [h0, hε]
    · set η : ℝ := ε / (2 * (b - a))
      have hη_pos : 0 < η := div_pos hε (by positivity [sub_pos.mpr hlt_ab])
      obtain ⟨δ, hδ_pos, hδ⟩ := huc η hη_pos
      refine ⟨δ, hδ_pos, fun y hy hdist => ?_⟩
      rw [Real.dist_eq]
      have hfx : ∀ z ∈ Set.Icc c d, ContinuousOn (fun x => F (x, z)) (Set.Icc a b) :=
        fun z hz => hF.comp (continuous_id.prodMk continuous_const).continuousOn
          (fun x hx => ⟨hx, hz⟩)
      rw [← cInt_sub hab (hfx y hy) (hfx y₀ hy₀)]
      have hup : cInt a b (fun x => F (x, y) - F (x, y₀)) ≤ (b - a) * η := by
        have hc_const : (b - a) * η = cInt a b (fun _ => η) := by rw [cInt_const]; ring
        rw [hc_const]
        refine cInt_mono hab ((hfx y hy).sub (hfx y₀ hy₀)) continuousOn_const (fun x hx => ?_)
        have hd_p : dist (x, y) (x, y₀) < δ := by simpa [Prod.dist_eq] using hdist
        have h1 := hδ (x, y) ⟨hx, hy⟩ (x, y₀) ⟨hx, hy₀⟩ hd_p
        rw [Real.dist_eq] at h1
        exact le_of_lt (lt_of_le_of_lt (le_abs_self _) h1)
      have hlo : -((b - a) * η) ≤ cInt a b (fun x => F (x, y) - F (x, y₀)) := by
        have hc_const : -((b - a) * η) = cInt a b (fun _ => -η) := by rw [cInt_const]; ring
        rw [hc_const]
        refine cInt_mono hab continuousOn_const ((hfx y hy).sub (hfx y₀ hy₀)) (fun x hx => ?_)
        have hd_p : dist (x, y) (x, y₀) < δ := by simpa [Prod.dist_eq] using hdist
        have h1 := hδ (x, y) ⟨hx, hy⟩ (x, y₀) ⟨hx, hy₀⟩ hd_p
        rw [Real.dist_eq] at h1
        linarith [(abs_lt.mp h1).1]
      have hprod : (b - a) * η = ε / 2 := by
        dsimp [η]; field_simp [ne_of_gt (sub_pos.mpr hlt_ab)]
      rw [abs_lt]; refine ⟨by linarith, by linarith⟩
  -- Compare both iterated integrals against the symmetric double midpoint sum at level N:
  by_contra hne
  set gap : ℝ :=
    |cInt a b (fun x => cInt c d (fun y => F (x, y))) -
      cInt c d (fun y => cInt a b (fun x => F (x, y)))|
  have hgap_pos : 0 < gap := abs_pos.mpr (sub_ne_zero.mpr hne)
  set η : ℝ := gap / (4 * ((b - a) * (d - c) + 1))
  have hden_pos : 0 < (b - a) * (d - c) + 1 := by
    nlinarith [sub_nonneg.mpr hab, sub_nonneg.mpr hcd]
  have hη_pos : 0 < η := div_pos hgap_pos (by positivity)
  obtain ⟨δ, hδ_pos, hδ⟩ := huc η hη_pos
  -- Choose N₀ so max(b - a, d - c) / 2^{N₀} < δ and outer Riemann sums are within gap / 4:
  have ht_xy := tendsto_dyadicMidSum hab hcont_x
  have ht_yx := tendsto_dyadicMidSum hcd hcont_y
  rw [Metric.tendsto_atTop] at ht_xy ht_yx
  obtain ⟨N₁, hN₁⟩ := ht_xy (gap / 5) (by positivity)
  obtain ⟨N₂, hN₂⟩ := ht_yx (gap / 5) (by positivity)
  obtain ⟨N₃, hN₃⟩ : ∃ N₃ : ℕ, (b - a + (d - c) + 1) / ((2 : ℝ) ^ N₃) < δ := by
    obtain ⟨M, hM⟩ := exists_nat_gt ((b - a + (d - c) + 1) / δ)
    refine ⟨M, ?_⟩
    have hpow : (M : ℝ) < (2 : ℝ) ^ M := by exact_mod_cast Nat.lt_two_pow_self
    have h1 : (b - a + (d - c) + 1) / δ < (2 : ℝ) ^ M := lt_trans hM hpow
    rw [div_lt_iff₀ hδ_pos] at h1
    rw [div_lt_iff₀ (by positivity)]
    linarith
  let N : ℕ := max N₁ (max N₂ N₃)
  have hN_pow : ((2 : ℝ) ^ N₃) ≤ (2 : ℝ) ^ N := by
    have : N₃ ≤ N := le_trans (le_max_right _ _) (le_max_right _ _)
    exact_mod_cast Nat.pow_le_pow_right (by norm_num) this
  have hΔx_lt : (b - a) / ((2 : ℝ) ^ N) < δ := by
    have h1 : (b - a) / ((2 : ℝ) ^ N) ≤ (b - a + (d - c) + 1) / ((2 : ℝ) ^ N₃) := by
      refine le_trans (div_le_div_of_nonneg_left (sub_nonneg.mpr hab) (by positivity) hN_pow) ?_
      exact div_le_div_of_nonneg_right (by linarith [sub_nonneg.mpr hcd]) (by positivity)
    exact lt_of_le_of_lt h1 hN₃
  have hΔy_lt : (d - c) / ((2 : ℝ) ^ N) < δ := by
    have h1 : (d - c) / ((2 : ℝ) ^ N) ≤ (b - a + (d - c) + 1) / ((2 : ℝ) ^ N₃) := by
      refine le_trans (div_le_div_of_nonneg_left (sub_nonneg.mpr hcd) (by positivity) hN_pow) ?_
      exact div_le_div_of_nonneg_right (by linarith [sub_nonneg.mpr hab]) (by positivity)
    exact lt_of_le_of_lt h1 hN₃
  let D : ℝ :=
    ((b - a) / (2 : ℝ) ^ N) * ((d - c) / (2 : ℝ) ^ N) *
      ∑ i : Fin (2 ^ N), ∑ j : Fin (2 ^ N), F (dyadicMidNode a b N i, dyadicMidNode c d N j)
  have herr_xy :
      |dyadicMidSum a b (fun x => cInt c d (fun y => F (x, y))) N - D| ≤
        (b - a) * (d - c) * η := by
    have hD_eq :
        D = ((b - a) / (2 : ℝ) ^ N) *
          ∑ i : Fin (2 ^ N), dyadicMidSum c d (fun y => F (dyadicMidNode a b N i, y)) N := by
      dsimp [D]; unfold dyadicMidSum
      simp_rw [div_eq_mul_inv, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by ring))
    rw [hD_eq]
    unfold dyadicMidSum
    rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
      abs_of_nonneg (div_nonneg (sub_nonneg.mpr hab) (by positivity))]
    have hsum_i :
        |∑ i : Fin (2 ^ N),
            (cInt c d (fun y => F (dyadicMidNode a b N i, y)) -
              dyadicMidSum c d (fun y => F (dyadicMidNode a b N i, y)) N)| ≤
          ((2 : ℝ) ^ N) * ((d - c) * η) := by
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
      have hi :
          ∀ i : Fin (2 ^ N),
            |cInt c d (fun y => F (dyadicMidNode a b N i, y)) -
              dyadicMidSum c d (fun y => F (dyadicMidNode a b N i, y)) N| ≤ (d - c) * η := by
        intro i
        have hxi := dyadicMidNode_mem_Icc hab N i
        refine abs_cInt_sub_dyadicMidSum_le hcd
          (hF.comp (continuous_const.prodMk continuous_id).continuousOn (fun y hy => ⟨hxi, hy⟩))
          (le_of_lt hη_pos) N (fun y₁ hy₁ y₂ hy₂ hyy => ?_)
        have hd_p : dist (dyadicMidNode a b N i, y₁) (dyadicMidNode a b N i, y₂) < δ := by
          rw [Prod.dist_eq, dist_self, max_eq_right (dist_nonneg), Real.dist_eq]
          exact lt_of_le_of_lt hyy hΔy_lt
        have h1 := hδ _ ⟨hxi, hy₁⟩ _ ⟨hxi, hy₂⟩ hd_p
        rw [Real.dist_eq] at h1
        exact le_of_lt h1
      calc
        (∑ i : Fin (2 ^ N),
            |cInt c d (fun y => F (dyadicMidNode a b N i, y)) -
              dyadicMidSum c d (fun y => F (dyadicMidNode a b N i, y)) N|)
            ≤ ∑ _i : Fin (2 ^ N), (d - c) * η := Finset.sum_le_sum (fun i _ => hi i)
        _ = ((2 : ℝ) ^ N) * ((d - c) * η) := by simp [Finset.sum_const, nsmul_eq_mul]
    have h2ne : ((2 : ℝ) ^ N) ≠ 0 := by positivity
    calc
      (b - a) / (2 : ℝ) ^ N *
          |∑ i : Fin (2 ^ N),
              (cInt c d (fun y => F (dyadicMidNode a b N i, y)) -
                dyadicMidSum c d (fun y => F (dyadicMidNode a b N i, y)) N)|
          ≤ ((b - a) / (2 : ℝ) ^ N) * (((2 : ℝ) ^ N) * ((d - c) * η)) :=
            mul_le_mul_of_nonneg_left hsum_i (div_nonneg (sub_nonneg.mpr hab) (by positivity))
      _ = (b - a) * (d - c) * η := by field_simp [h2ne]
  have herr_yx :
      |dyadicMidSum c d (fun y => cInt a b (fun x => F (x, y))) N - D| ≤
        (b - a) * (d - c) * η := by
    have hD_eq :
        D = ((d - c) / (2 : ℝ) ^ N) *
          ∑ j : Fin (2 ^ N), dyadicMidSum a b (fun x => F (x, dyadicMidNode c d N j)) N := by
      dsimp [D]; unfold dyadicMidSum
      rw [Finset.sum_comm]
      simp_rw [div_eq_mul_inv, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun i _ => by ring))
    rw [hD_eq]
    unfold dyadicMidSum
    rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
      abs_of_nonneg (div_nonneg (sub_nonneg.mpr hcd) (by positivity))]
    have hsum_j :
        |∑ j : Fin (2 ^ N),
            (cInt a b (fun x => F (x, dyadicMidNode c d N j)) -
              dyadicMidSum a b (fun x => F (x, dyadicMidNode c d N j)) N)| ≤
          ((2 : ℝ) ^ N) * ((b - a) * η) := by
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
      have hj :
          ∀ j : Fin (2 ^ N),
            |cInt a b (fun x => F (x, dyadicMidNode c d N j)) -
              dyadicMidSum a b (fun x => F (x, dyadicMidNode c d N j)) N| ≤ (b - a) * η := by
        intro j
        have hyj := dyadicMidNode_mem_Icc hcd N j
        refine abs_cInt_sub_dyadicMidSum_le hab
          (hF.comp (continuous_id.prodMk continuous_const).continuousOn (fun x hx => ⟨hx, hyj⟩))
          (le_of_lt hη_pos) N (fun x₁ hx₁ x₂ hx₂ hxx => ?_)
        have hd_p : dist (x₁, dyadicMidNode c d N j) (x₂, dyadicMidNode c d N j) < δ := by
          rw [Prod.dist_eq, dist_self, max_eq_left (dist_nonneg), Real.dist_eq]
          exact lt_of_le_of_lt hxx hΔx_lt
        have h1 := hδ _ ⟨hx₁, hyj⟩ _ ⟨hx₂, hyj⟩ hd_p
        rw [Real.dist_eq] at h1
        exact le_of_lt h1
      calc
        (∑ j : Fin (2 ^ N),
            |cInt a b (fun x => F (x, dyadicMidNode c d N j)) -
              dyadicMidSum a b (fun x => F (x, dyadicMidNode c d N j)) N|)
            ≤ ∑ _j : Fin (2 ^ N), (b - a) * η := Finset.sum_le_sum (fun j _ => hj j)
        _ = ((2 : ℝ) ^ N) * ((b - a) * η) := by simp [Finset.sum_const, nsmul_eq_mul]
    have h2ne : ((2 : ℝ) ^ N) ≠ 0 := by positivity
    calc
      (d - c) / (2 : ℝ) ^ N *
          |∑ j : Fin (2 ^ N),
              (cInt a b (fun x => F (x, dyadicMidNode c d N j)) -
                dyadicMidSum a b (fun x => F (x, dyadicMidNode c d N j)) N)|
          ≤ ((d - c) / (2 : ℝ) ^ N) * (((2 : ℝ) ^ N) * ((b - a) * η)) :=
            mul_le_mul_of_nonneg_left hsum_j (div_nonneg (sub_nonneg.mpr hcd) (by positivity))
      _ = (b - a) * (d - c) * η := by field_simp [h2ne]
  have hd1 :
      |dyadicMidSum a b (fun x => cInt c d (fun y => F (x, y))) N -
        cInt a b (fun x => cInt c d (fun y => F (x, y)))| < gap / 5 := by
    simpa [Real.dist_eq] using hN₁ N (le_max_left _ _)
  have hd2 :
      |dyadicMidSum c d (fun y => cInt a b (fun x => F (x, y))) N -
        cInt c d (fun y => cInt a b (fun x => F (x, y)))| < gap / 5 := by
    simpa [Real.dist_eq] using hN₂ N (le_trans (le_max_left _ _) (le_max_right _ _))
  have hη_bound : (b - a) * (d - c) * η < gap / 4 := by
    have : ((b - a) * (d - c) + 1) * η = gap / 4 := by
      dsimp [η]; field_simp [ne_of_gt hden_pos]
    nlinarith [hη_pos]
  have htri4 :
      gap ≤
        |dyadicMidSum a b (fun x => cInt c d (fun y => F (x, y))) N -
          cInt a b (fun x => cInt c d (fun y => F (x, y)))| +
        |dyadicMidSum a b (fun x => cInt c d (fun y => F (x, y))) N - D| +
        |dyadicMidSum c d (fun y => cInt a b (fun x => F (x, y))) N - D| +
        |dyadicMidSum c d (fun y => cInt a b (fun x => F (x, y))) N -
          cInt c d (fun y => cInt a b (fun x => F (x, y)))| := by
    set A := cInt a b (fun x => cInt c d (fun y => F (x, y)))
    set B := cInt c d (fun y => cInt a b (fun x => F (x, y)))
    set SA := dyadicMidSum a b (fun x => cInt c d (fun y => F (x, y))) N
    set SB := dyadicMidSum c d (fun y => cInt a b (fun x => F (x, y))) N
    have hid : A - B = -(SA - A) + (SA - D) - (SB - D) + (SB - B) := by ring
    dsimp [gap]
    rw [hid]
    have t1 := abs_add_le (-(SA - A) + (SA - D) - (SB - D)) (SB - B)
    have t2 := abs_sub (-(SA - A) + (SA - D)) (SB - D)
    have t3 := abs_add_le (-(SA - A)) (SA - D)
    rw [abs_neg] at t3
    linarith
  linarith

/-- Pointwise `ContinuousOn` helpers avoiding Pi-algebra instance drift. -/
lemma contOn_pt_add {s : Set ℝ} {f g : ℝ → ℝ}
    (hf : ContinuousOn f s) (hg : ContinuousOn g s) :
    ContinuousOn (fun t => f t + g t) s := hf.add hg

lemma contOn_pt_sub {s : Set ℝ} {f g : ℝ → ℝ}
    (hf : ContinuousOn f s) (hg : ContinuousOn g s) :
    ContinuousOn (fun t => f t - g t) s := hf.sub hg

lemma contOn_pt_const_mul {s : Set ℝ} (c : ℝ) {f : ℝ → ℝ}
    (hf : ContinuousOn f s) :
    ContinuousOn (fun t => c * f t) s := continuousOn_const.mul hf

/-- Lower bound `x / 2 ≤ sin x` on `[0, π / 3]` via MVT (`cos u ≥ cos (π / 3) = 1 / 2`). -/
lemma half_mul_le_sin {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ Real.pi / 3) :
    x / 2 ≤ Real.sin x := by
  rcases eq_or_lt_of_le hx0 with rfl | hpos
  · simp
  · let g : ℝ → ℝ := fun u => Real.sin u - u / 2
    let g' : ℝ → ℝ := fun u => Real.cos u - 1 / 2
    have hg : ∀ u ∈ Set.Icc 0 x, HasDerivAt g (g' u) u := fun u _ =>
      ((Real.hasDerivAt_sin u).sub ((hasDerivAt_id' u).div_const 2)).congr_deriv (by ring)
    obtain ⟨c, hc, hslope⟩ :=
      exists_hasDerivAt_eq_slope g g' hpos
        (fun u hu => (hg u hu).continuousAt.continuousWithinAt)
        (fun u hu => hg u ⟨le_of_lt hu.1, le_of_lt hu.2⟩)
    have hcos_ge : (1 / 2 : ℝ) ≤ Real.cos c := by
      rw [← Real.cos_pi_div_three]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (le_of_lt hc.1)
        (by linarith [Real.pi_pos]) (le_trans (le_of_lt hc.2) hx1)
    have hg'_nn : 0 ≤ g' c := by dsimp [g']; linarith
    rw [sub_zero] at hslope
    have hdiff : g x - g 0 = g' c * x := ((eq_div_iff (ne_of_gt hpos)).mp hslope).symm
    have hg0 : g 0 = 0 := by simp [g]
    have hgx_nn : 0 ≤ g x := by nlinarith
    dsimp [g] at hgx_nn
    linarith

end TruthMines.Results.YauMinimalHypersurfaceEigenvalue

end
