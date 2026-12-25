module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import TruthMines.Core.Probability.StatMech.BernoulliEvents

/-!
# Exploration sets of a Bernoulli random set

An exploration reveals a random set `E ω` of coordinates, and `E ω` is determined by the values it
reveals: if `ω'` agrees with `ω` on `E ω`, then `E ω' = E ω`. An example is the set of all edges
which meet the open cluster of a vertex.

* `IsExploration E`, `IsRevealed E g`: the function `g` is determined by the revealed values;
* `localMean_eq_sum_explored`: a change of the parameter from `t` to `r` for a revealed function
  costs only the density of the revealed values;
* `exists_neg_deriv_localMean_le`: hence, for `0 < t < 1`, `δ > 0` and a revealed `g` with values in
  `[0, 1]`, the derivative of the mean of `g` is at least `-δ E[g |E|] - C`, where `C` depends
  on `t` and `δ` only.

The last statement replaces the large deviation estimate in the uniqueness proof of M. Aizenman,
H. Kesten and C. M. Newman, *Comm. Math. Phys.* 111 (1987) 505–531; see also R. Cerf, *Ann. Probab.*
43 (2015) 2458–2480. Here it follows from the change of the parameter from `t` to `t - η`, where `η`
is a small multiple of `δ`.
-/

@[expose] public section

namespace TruthMines.Core.Probability.StatMech

variable {ι : Type*} {F : Finset ι} {E : Set ι → Finset ι} {g : Set ι → ℝ}

/-- The set `E ω` of coordinates is determined by the trace of `ω` on `E ω`. -/
def IsExploration (E : Set ι → Finset ι) : Prop :=
  ∀ ω ω' : Set ι, (∀ e ∈ E ω, e ∈ ω ↔ e ∈ ω') → E ω' = E ω

/-- The value `g ω` is determined by the trace of `ω` on `E ω`. -/
def IsRevealed (E : Set ι → Finset ι) (g : Set ι → ℝ) : Prop :=
  ∀ ω ω' : Set ι, (∀ e ∈ E ω, e ∈ ω ↔ e ∈ ω') → g ω' = g ω

theorem traceWeight_congr {s s' : Finset ι} (h : ∀ e ∈ F, e ∈ s ↔ e ∈ s') (t : ℝ) :
    traceWeight F s t = traceWeight F s' t :=
  Finset.prod_congr rfl fun e he ↦ by
    by_cases hs : e ∈ s
    · simp [hs, (h e he).1 hs]
    · simp [hs, mt (h e he).2 hs]

theorem sum_traceWeight (F : Finset ι) (t : ℝ) : ∑ s ∈ F.powerset, traceWeight F s t = 1 := by
  classical
  have h := Finset.prod_add (fun _ ↦ t) (fun _ ↦ 1 - t) F
  rw [Finset.prod_eq_one fun _ _ ↦ add_sub_cancel t 1] at h
  rw [h]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  rw [traceWeight, ← Finset.prod_sdiff (Finset.mem_powerset.1 hs), mul_comm]
  congr 1
  · exact Finset.prod_congr rfl fun e he ↦ by simp [he]
  · exact Finset.prod_congr rfl fun e he ↦ by simp [(Finset.mem_sdiff.1 he).2]

theorem localMean_const (F : Finset ι) (c t : ℝ) : localMean F (fun _ ↦ c) t = c := by
  rw [localMean, ← Finset.sum_mul, sum_traceWeight, one_mul]

open Classical in
theorem traceWeight_mul_sdiff {A : Finset ι} (hA : A ⊆ F) (s : Finset ι) (t : ℝ) :
    traceWeight A s t * traceWeight (F \ A) s t = traceWeight F s t := by
  simp only [traceWeight]
  rw [mul_comm, Finset.prod_sdiff hA]

open Classical in
/-- **Change of the parameter for an exploration.** The mean at parameter `r` of a revealed function
is its mean at parameter `t`, weighted by the density of the revealed values. -/
theorem localMean_eq_sum_explored (hE : IsExploration E) (hEF : ∀ ω, E ω ⊆ F)
    (hg : IsRevealed E g) (r t : ℝ) : localMean F g r =
      ∑ s ∈ F.powerset, traceWeight (E s) s r * traceWeight (F \ E s) s t * g s := by
  -- Exchange the unexplored part of `s` with an independent configuration `q`.
  let I := F.powerset.sigma fun s : Finset ι ↦ (F \ E s).powerset
  let φ : (_ : Finset ι) × Finset ι → (_ : Finset ι) × Finset ι :=
    fun x ↦ ⟨x.1 ∩ E x.1 ∪ x.2, x.1 \ E x.1⟩
  have hI {x : (_ : Finset ι) × Finset ι} (hx : x ∈ I) : x.1 ⊆ F ∧ x.2 ⊆ F \ E x.1 := by
    simpa [I] using hx
  have hag {x : (_ : Finset ι) × Finset ι} (hx : x ∈ I) (e : ι) (he : e ∈ E x.1) :
      e ∈ x.1 ↔ e ∈ (φ x).1 := by
    have h2 : e ∉ x.2 := fun h ↦ (Finset.mem_sdiff.1 ((hI hx).2 h)).2 he
    simp [φ, he, h2]
  have hφE {x : (_ : Finset ι) × Finset ι} (hx : x ∈ I) : E (φ x).1 = E x.1 :=
    hE _ _ fun e he ↦ by simpa using hag hx e he
  have hφI {x : (_ : Finset ι) × Finset ι} (hx : x ∈ I) : φ x ∈ I := by
    obtain ⟨h₁, h₂⟩ := hI hx
    simp only [I, Finset.mem_sigma, Finset.mem_powerset, hφE hx]
    exact ⟨Finset.union_subset (Finset.inter_subset_left.trans h₁)
      (h₂.trans Finset.sdiff_subset), Finset.sdiff_subset_sdiff h₁ subset_rfl⟩
  have hφφ {x : (_ : Finset ι) × Finset ι} (hx : x ∈ I) : φ (φ x) = x := by
    have h₂ (e : ι) (he : e ∈ x.2) : e ∉ E x.1 := (Finset.mem_sdiff.1 ((hI hx).2 he)).2
    have hx1 : (φ x).1 ∩ E x.1 ∪ (φ x).2 = x.1 := by
      ext e
      have := h₂ e
      simp only [φ, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
      tauto
    have hx2 : (φ x).1 \ E x.1 = x.2 := by
      ext e
      have := h₂ e
      simp only [φ, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
      tauto
    refine Sigma.ext ?_ (heq_of_eq ?_)
    · change (φ x).1 ∩ E (φ x).1 ∪ (φ x).2 = x.1
      rw [hφE hx, hx1]
    · change (φ x).1 \ E (φ x).1 = x.2
      rw [hφE hx, hx2]
  have h₁ : localMean F g r = ∑ x ∈ I, traceWeight F x.1 r * g x.1 *
      traceWeight (F \ E x.1) x.2 t := by
    rw [Finset.sum_sigma, localMean]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    dsimp only
    rw [← Finset.mul_sum, sum_traceWeight, mul_one]
  have h₂ : ∑ s ∈ F.powerset, traceWeight (E s) s r * traceWeight (F \ E s) s t * g s =
      ∑ x ∈ I, traceWeight (E x.1) x.1 r * traceWeight (F \ E x.1) x.1 t * g x.1 *
        traceWeight (F \ E x.1) x.2 r := by
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    dsimp only
    rw [← Finset.mul_sum, sum_traceWeight, mul_one]
  rw [h₁, h₂]
  refine Finset.sum_nbij' φ φ (fun _ ↦ hφI) (fun _ ↦ hφI) (fun _ ↦ hφφ) (fun _ ↦ hφφ) fun x hx ↦ ?_
  have hgx : g (φ x).1 = g x.1 := hg _ _ fun e he ↦ by simpa using hag hx e he
  have e₁ : traceWeight (E x.1) (φ x).1 r = traceWeight (E x.1) x.1 r :=
    traceWeight_congr (fun e he ↦ (hag hx e he).symm) r
  have e₂ : traceWeight (F \ E x.1) (φ x).1 t = traceWeight (F \ E x.1) x.2 t :=
    traceWeight_congr (fun e he ↦ by simp [φ, (Finset.mem_sdiff.1 he).2]) t
  have e₃ : traceWeight (F \ E x.1) (φ x).2 r = traceWeight (F \ E x.1) x.1 r :=
    traceWeight_congr (fun e he ↦ by simp [φ, (Finset.mem_sdiff.1 he).2]) r
  rw [hφE hx, hgx, e₁, e₂, e₃, ← traceWeight_mul_sdiff (hEF x.1) x.1 r]
  ring

open Classical in
/-- The logarithmic derivative in `t` of the weight of the trace `s` on `A`. -/
noncomputable def traceScore (A s : Finset ι) (t : ℝ) : ℝ :=
  ∑ e ∈ A, if e ∈ s then 1 / t else -(1 / (1 - t))

theorem hasDerivAt_traceWeight (A s : Finset ι) {t : ℝ} (h0 : 0 < t) (h1 : t < 1) :
    HasDerivAt (traceWeight A s) (traceWeight A s t * traceScore A s t) t := by
  classical
  have h₀ := HasDerivAt.fun_finsetProd (u := A) (x := t)
    (f := fun i (t : ℝ) ↦ if i ∈ s then t else 1 - t) (f' := fun i ↦ if i ∈ s then 1 else -1)
    fun i _ ↦ by
      by_cases hi : i ∈ s
      · simp only [hi, ite_true]
        exact hasDerivAt_id' t
      · simp only [hi, ite_false]
        exact (hasDerivAt_id' t).const_sub 1
  have h₁ : traceWeight A s = fun t ↦ ∏ i ∈ A, if i ∈ s then t else 1 - t := by
    funext x
    exact Finset.prod_congr rfl fun i _ ↦ by congr
  rw [h₁]
  refine h₀.congr_deriv ?_
  rw [traceScore, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  have h1' : 1 - t ≠ 0 := by linarith
  beta_reduce
  rw [← Finset.prod_erase_mul _ _ he, smul_eq_mul, mul_assoc]
  congr 1
  by_cases hs : e ∈ s
  · simp [hs, h0.ne']
  · simp [hs, h1']

open Classical in
/-- The derivative of the mean of a revealed function involves only the revealed coordinates. -/
theorem hasDerivAt_localMean_explored (hE : IsExploration E) (hEF : ∀ ω, E ω ⊆ F)
    (hg : IsRevealed E g) {t : ℝ} (h0 : 0 < t) (h1 : t < 1) :
    HasDerivAt (localMean F g)
      (∑ s ∈ F.powerset, traceWeight F s t * (g s * traceScore (E s) s t)) t := by
  rw [funext fun r ↦ localMean_eq_sum_explored hE hEF hg r t]
  convert HasDerivAt.fun_sum fun s (_ : s ∈ F.powerset) ↦
    ((hasDerivAt_traceWeight (E s) s h0 h1).mul_const (traceWeight (F \ E s) s t)).mul_const (g s)
    using 1
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [← traceWeight_mul_sdiff (hEF s) s t]
  ring

private theorem exp_sub_le_one_add {x : ℝ} (hx : -(1 / 2) ≤ x) :
    Real.exp (x - 2 * x ^ 2) ≤ 1 + x := by
  have h1 : 0 < 1 + x := by linarith
  have h2 : 1 / (1 + x) ≤ Real.exp (-(x / (1 + x))) := by
    refine le_trans (le_of_eq ?_) (Real.add_one_le_exp _)
    field_simp
    ring
  have h3 : Real.exp (x / (1 + x)) ≤ 1 + x := by
    rw [Real.exp_neg, one_div] at h2
    exact (inv_le_inv₀ h1 (Real.exp_pos _)).1 h2
  refine (Real.exp_le_exp.2 ?_).trans h3
  rw [le_div_iff₀ h1]
  nlinarith [sq_nonneg x, mul_nonneg (sq_nonneg x) (by linarith : 0 ≤ 1 + 2 * x)]

/-- The weight at the parameter `t - η`, compared with the one at `t`. -/
private theorem exp_mul_traceWeight_le (A s : Finset ι) {t η K : ℝ} (h0 : 0 < t) (h1 : t < 1)
    (hη : 0 ≤ η) (hK₀ : 1 / t ≤ K) (hK₁ : 1 / (1 - t) ≤ K) (hηK : η * K ≤ 1 / 2) :
    Real.exp (-(η * traceScore A s t) - 2 * (η * K) ^ 2 * A.card) * traceWeight A s t ≤
      traceWeight A s (t - η) := by
  classical
  have h1' : 0 < 1 - t := by linarith
  have hexp : Real.exp (-(η * traceScore A s t) - 2 * (η * K) ^ 2 * A.card) =
      ∏ e ∈ A, Real.exp (-(η * if e ∈ s then 1 / t else -(1 / (1 - t))) - 2 * (η * K) ^ 2) := by
    rw [← Real.exp_sum, Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum,
      Finset.sum_const, nsmul_eq_mul, traceScore]
    congr 2
    ring
  rw [hexp, traceWeight, traceWeight, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun e _ ↦ mul_nonneg (Real.exp_pos _).le
    (by split_ifs <;> linarith)) fun e _ ↦ ?_
  by_cases he : e ∈ s
  · simp only [he, ite_true]
    have hx : η * (1 / t) ≤ η * K := mul_le_mul_of_nonneg_left hK₀ hη
    have hx0 : 0 ≤ η * (1 / t) := by positivity
    have h := exp_sub_le_one_add (x := -(η * (1 / t))) (by linarith)
    calc _ ≤ (1 + -(η * (1 / t))) * t := by
          refine mul_le_mul_of_nonneg_right ((Real.exp_le_exp.2 ?_).trans h) h0.le
          nlinarith
      _ = t - η := by field_simp; ring
  · simp only [he, ite_false]
    have hx : η * (1 / (1 - t)) ≤ η * K := mul_le_mul_of_nonneg_left hK₁ hη
    have hx0 : 0 ≤ η * (1 / (1 - t)) := by positivity
    have h := exp_sub_le_one_add (x := η * (1 / (1 - t))) (by linarith)
    calc _ ≤ (1 + η * (1 / (1 - t))) * (1 - t) := by
          refine mul_le_mul_of_nonneg_right ((Real.exp_le_exp.2 ?_).trans h) h1'.le
          nlinarith
      _ = 1 - (t - η) := by field_simp; ring

/-- **The derivative of the mean of a revealed function.** For a revealed function with values in
`[0, 1]` the derivative of the mean is bounded below by a small multiple of the mean number of
revealed coordinates, up to a constant which does not depend on the exploration. -/
theorem exists_neg_deriv_localMean_le {t δ : ℝ} (h0 : 0 < t) (h1 : t < 1) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (F : Finset ι) (E : Set ι → Finset ι) (g : Set ι → ℝ), IsExploration E →
      (∀ ω, E ω ⊆ F) → IsRevealed E g → (∀ ω, g ω ∈ Set.Icc (0 : ℝ) 1) →
      -(deriv (localMean F g) t) ≤ δ * localMean F (fun ω ↦ g ω * (E ω).card) t + C := by
  classical
  have h1' : 0 < 1 - t := by linarith
  -- Choose the parameter `t - η` with `η` of order `δ`.
  let K : ℝ := 1 / t + 1 / (1 - t)
  have hK₀ : 1 / t ≤ K := le_add_of_nonneg_right (by positivity)
  have hK₁ : 1 / (1 - t) ≤ K := le_add_of_nonneg_left (by positivity)
  have hK1 : 1 ≤ K := ((one_le_div h0).2 h1.le).trans hK₀
  have hK : 0 < K := by linarith
  let δ' := min δ 1
  have hδ' : 0 < δ' := lt_min hδ one_pos
  have hδ1 : δ' ≤ 1 := min_le_right _ _
  let η : ℝ := δ' / (4 * K ^ 2)
  have hη : 0 < η := by positivity
  have hηK : η * K = δ' / (4 * K) := by simp only [η]; field_simp
  have hηK' : η * K ≤ 1 / 4 := by
    rw [hηK, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hηt : η ≤ t := by
    have : η * (1 / t) ≤ 1 := (mul_le_mul_of_nonneg_left hK₀ hη.le).trans (by linarith)
    rwa [mul_one_div, div_le_one h0] at this
  let c : ℝ := δ' ^ 2 / (8 * K ^ 2)
  have hc : 0 < c := by positivity
  have hc' : η * δ' - 2 * (η * K) ^ 2 = c := by
    rw [hηK]; simp only [η, c]; field_simp; ring
  refine ⟨K / c, by positivity, fun F E g hE hEF hg hg01 ↦ ?_⟩
  rw [(hasDerivAt_localMean_explored hE hEF hg h0 h1).deriv, localMean, Finset.mul_sum,
    ← Finset.sum_neg_distrib]
  have hw (s : Finset ι) (A : Finset ι) : 0 ≤ traceWeight A s t :=
    traceWeight_nonneg A s ⟨h0.le, h1.le⟩
  -- The total mass at the parameter `t - η` controls the exceptional configurations.
  have hmass : ∑ s ∈ F.powerset, traceWeight (E s) s (t - η) * traceWeight (F \ E s) s t = 1 := by
    have := localMean_eq_sum_explored (g := fun _ ↦ 1) hE hEF (fun _ _ _ ↦ rfl) (t - η) t
    simpa [localMean_const] using this.symm
  have key (s : Finset ι) (hs : s ∈ F.powerset) :
      -(traceWeight F s t * (g s * traceScore (E s) s t)) ≤
        δ * (traceWeight F s t * (g s * (E s).card)) +
          K / c * (traceWeight (E s) s (t - η) * traceWeight (F \ E s) s t) := by
    obtain ⟨g0, g1⟩ := hg01 s
    have hr : 0 ≤ traceWeight (E s) s (t - η) :=
      traceWeight_nonneg _ _ ⟨by linarith, by linarith⟩
    by_cases hgood : -(traceScore (E s) s t) ≤ δ' * (E s).card
    · have h₁ : g s * -(traceScore (E s) s t) ≤ g s * (δ * (E s).card) :=
        mul_le_mul_of_nonneg_left (hgood.trans
          (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _))) g0
      have h₂ := mul_le_mul_of_nonneg_left h₁ (hw s F)
      have h₃ : 0 ≤ K / c * (traceWeight (E s) s (t - η) * traceWeight (F \ E s) s t) :=
        mul_nonneg (by positivity) (mul_nonneg hr (hw s _))
      linarith
    · push Not at hgood
      have hn : (0 : ℝ) ≤ (E s).card := Nat.cast_nonneg _
      -- The score is at most `K |E|`, and `|E| ≤ exp (c |E|) / c`.
      have hscore : -(traceScore (E s) s t) ≤ K * (E s).card := by
        rw [traceScore, ← Finset.sum_neg_distrib, mul_comm, ← nsmul_eq_mul]
        refine Finset.sum_le_card_nsmul _ _ _ fun e _ ↦ ?_
        have : 0 < 1 / t := by positivity
        split_ifs
        · linarith
        · simpa using hK₁
      have hexp := exp_mul_traceWeight_le (E s) s h0 h1 hη.le hK₀ hK₁ (by linarith)
      have h₁ : c * (E s).card * traceWeight (E s) s t ≤ traceWeight (E s) s (t - η) := by
        refine (mul_le_mul_of_nonneg_right ?_ (hw s _)).trans hexp
        refine le_trans ?_ ((Real.add_one_le_exp _).trans (Real.exp_le_exp.2
          (?_ : c * (E s).card ≤ _)))
        · linarith
        · rw [← hc']
          nlinarith [mul_lt_mul_of_pos_left hgood hη]
      have h₂ : g s * -(traceScore (E s) s t) ≤ K * (E s).card := by
        have h0' : 0 ≤ -(traceScore (E s) s t) := (mul_nonneg hδ'.le hn).trans hgood.le
        exact (mul_le_of_le_one_left h0' g1).trans hscore
      have h₃ : traceWeight F s t * (K * (E s).card) ≤
          K / c * (traceWeight (E s) s (t - η) * traceWeight (F \ E s) s t) := by
        rw [← traceWeight_mul_sdiff (hEF s) s t]
        have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h₁ (hw s (F \ E s)))
          (by positivity : 0 ≤ K / c)
        refine le_trans (le_of_eq ?_) this
        field_simp
      have h₄ := mul_le_mul_of_nonneg_left h₂ (hw s F)
      have h₅ : 0 ≤ δ * (traceWeight F s t * (g s * (E s).card)) :=
        mul_nonneg hδ.le (mul_nonneg (hw s F) (mul_nonneg g0 hn))
      linarith
  refine (Finset.sum_le_sum key).trans (le_of_eq ?_)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum (a := K / c), hmass, mul_one]

end TruthMines.Core.Probability.StatMech
