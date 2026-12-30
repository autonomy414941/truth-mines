module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import TruthMines.Results.FiniteDimensionalRotationStability.Statement
public import TruthMines.Results.FiniteDimensionalRotationStability.LpBanachMazur
public import TruthMines.Results.FiniteDimensionalRotationStability.WeightedTransport

/-!
# Finite Atomic Plotkin–Rudin Equimeasurability, Non-Even Extension, and Problem 5.1 Counterexample

This module proves:
1. `lpSpace_subspace_isometry_extension_nonEven_proof`: for `1 ≤ p < ∞` not an even integer
   `≥ 4`, every linear isometry `u : E ≃ₗᵢ[𝕂] F` between subspaces of `ℓ_p^n` over `𝕂 ∈ {ℝ, ℂ}`
   extends to an automorphism `T : ℓ_p^n ≃L[𝕂] ℓ_p^n` with
   `max ‖T‖ ‖T⁻¹‖ ≤ 18^|1 - 2/p|` (and `1` for `p = 2`).
2. `problem51_asymptotic_transitivity_counterexample_proof`: negative resolution of Problem 5.1
   of Cabello Sánchez–Ferenczi–Randrianantoanina (2022) under `δ`-asymptotic transitivity, even
   with a norm-1 hyperplane projection and `(1 + δ)`-extension of all subspace isometries.
-/

open scoped ENNReal BigOperators InnerProductSpace

namespace TruthMines.Results.FiniteDimensionalRotationStability

section SmoothnessAndPlotkinRudin

/-- Iterated derivative of `t ↦ |t| ^ p` on `(0, ∞)`. -/
private lemma iteratedDeriv_abs_rpow_pos (p : ℝ) :
    ∀ (m : ℕ) {t : ℝ}, 0 < t →
      iteratedDeriv m (fun x : ℝ => |x| ^ p) t =
        (∏ j ∈ Finset.range m, (p - (j : ℝ))) * t ^ (p - (m : ℝ))
  | 0, t, ht => by
      simp [iteratedDeriv_zero, abs_of_pos ht]
  | m + 1, t, ht => by
      rw [iteratedDeriv_succ]
      have heq : iteratedDeriv m (fun x : ℝ => |x| ^ p) =ᶠ[nhds t]
          fun x : ℝ => (∏ j ∈ Finset.range m, (p - (j : ℝ))) * x ^ (p - (m : ℝ)) := by
        filter_upwards [isOpen_Ioi.mem_nhds ht] with x hx
        exact iteratedDeriv_abs_rpow_pos p m hx
      rw [heq.deriv_eq]
      have hd : HasDerivAt
          (fun x : ℝ => (∏ j ∈ Finset.range m, (p - (j : ℝ))) * x ^ (p - (m : ℝ)))
          ((∏ j ∈ Finset.range m, (p - (j : ℝ))) * ((p - (m : ℝ)) * t ^ (p - (m : ℝ) - 1))) t := by
        have h1 : HasDerivAt (fun x : ℝ => x ^ (p - (m : ℝ)))
            ((p - (m : ℝ)) * t ^ (p - (m : ℝ) - 1)) t := by
          simpa using (hasDerivAt_id t).rpow_const (p := p - (m : ℝ)) (Or.inl ht.ne')
        exact h1.const_mul _
      rw [hd.deriv, Finset.prod_range_succ]
      have hexp : p - (m : ℝ) - 1 = p - ((m + 1 : ℕ) : ℝ) := by push_cast; ring
      rw [hexp]
      ring

/-- Iterated derivative of `t ↦ |t| ^ p` on `(-∞, 0)`. -/
private lemma iteratedDeriv_abs_rpow_neg (p : ℝ) :
    ∀ (m : ℕ) {t : ℝ}, t < 0 →
      iteratedDeriv m (fun x : ℝ => |x| ^ p) t =
        (-1 : ℝ) ^ m * (∏ j ∈ Finset.range m, (p - (j : ℝ))) * (-t) ^ (p - (m : ℝ))
  | 0, t, ht => by
      simp [iteratedDeriv_zero, abs_of_neg ht]
  | m + 1, t, ht => by
      rw [iteratedDeriv_succ]
      have heq : iteratedDeriv m (fun x : ℝ => |x| ^ p) =ᶠ[nhds t]
          fun x : ℝ => (-1 : ℝ) ^ m * (∏ j ∈ Finset.range m, (p - (j : ℝ))) *
            (-x) ^ (p - (m : ℝ)) := by
        filter_upwards [isOpen_Iio.mem_nhds ht] with x hx
        exact iteratedDeriv_abs_rpow_neg p m hx
      rw [heq.deriv_eq]
      have hneg_pos : 0 < -t := neg_pos.mpr ht
      have h1 : HasDerivAt (fun x : ℝ => (-x) ^ (p - (m : ℝ)))
          ((p - (m : ℝ)) * (-t) ^ (p - (m : ℝ) - 1) * (-1)) t := by
        have hbase : HasDerivAt (fun x : ℝ => -x) (-1) t := hasDerivAt_neg t
        convert hbase.rpow_const (p := p - (m : ℝ)) (Or.inl hneg_pos.ne') using 1; ring
      have hd := h1.const_mul ((-1 : ℝ) ^ m * (∏ j ∈ Finset.range m, (p - (j : ℝ))))
      rw [hd.deriv, Finset.prod_range_succ, pow_succ]
      have hexp : p - (m : ℝ) - 1 = p - ((m + 1 : ℕ) : ℝ) := by push_cast; ring
      rw [hexp]
      ring

/-- For `1 ≤ p` not a positive even integer, `t ↦ |t| ^ p` is not `C^∞` at `0`. -/
private lemma not_contDiffAt_abs_rpow_of_not_even {p : ℝ} (hp1 : 1 ≤ p)
    (hnot_even : ∀ k : ℕ, 1 ≤ k → p ≠ (2 * k : ℝ)) :
    ¬ ContDiffAt ℝ ⊤ (fun t : ℝ => |t| ^ p) 0 := by
  intro hf
  have hcont : ∀ m : ℕ, ContinuousAt (iteratedDeriv m (fun t : ℝ => |t| ^ p)) 0 := by
    intro m
    have hF := hf.continuousAt_iteratedFDeriv (k := m) le_top
    have heval : Continuous (fun L : ContinuousMultilinearMap ℝ (fun _ : Fin m => ℝ) ℝ =>
        L (fun _ => 1)) := continuous_eval_const (fun _ : Fin m => (1 : ℝ))
    exact heval.continuousAt.comp hF
  by_cases hnat : ∃ n : ℕ, p = (n : ℝ)
  · rcases hnat with ⟨n, rfl⟩
    have hn1 : 1 ≤ n := by exact_mod_cast hp1
    have hn_odd : n % 2 = 1 := by
      by_contra h
      have hev : n % 2 = 0 := by omega
      have hdiv : n = 2 * (n / 2) := by omega
      have hk1 : 1 ≤ n / 2 := by omega
      apply hnot_even (n / 2) hk1
      exact_mod_cast hdiv
    set C : ℝ := ∏ j ∈ Finset.range n, ((n : ℝ) - (j : ℝ))
    have hC_pos : 0 < C := by
      refine Finset.prod_pos fun j hj => ?_
      have hjlt : j < n := Finset.mem_range.mp hj
      have : (j : ℝ) < (n : ℝ) := by exact_mod_cast hjlt
      linarith
    have hneg1 : (-1 : ℝ) ^ n = -1 := by
      rw [Odd.neg_one_pow ⟨n / 2, by omega⟩]
    have hlim_pos : Filter.Tendsto (iteratedDeriv n (fun t : ℝ => |t| ^ (n : ℝ)))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds C) := by
      have hev : iteratedDeriv n (fun t : ℝ => |t| ^ (n : ℝ)) =ᶠ[nhdsWithin 0 (Set.Ioi 0)]
          fun _ => C := by
        filter_upwards [self_mem_nhdsWithin] with t ht
        rw [iteratedDeriv_abs_rpow_pos (n : ℝ) n ht, sub_self, Real.rpow_zero, mul_one]
      exact tendsto_const_nhds.congr' hev.symm
    have hlim_neg : Filter.Tendsto (iteratedDeriv n (fun t : ℝ => |t| ^ (n : ℝ)))
        (nhdsWithin 0 (Set.Iio 0)) (nhds (-C)) := by
      have hev : iteratedDeriv n (fun t : ℝ => |t| ^ (n : ℝ)) =ᶠ[nhdsWithin 0 (Set.Iio 0)]
          fun _ => -C := by
        filter_upwards [self_mem_nhdsWithin] with t ht
        rw [iteratedDeriv_abs_rpow_neg (n : ℝ) n ht, sub_self, Real.rpow_zero, mul_one, hneg1]
        ring
      exact tendsto_const_nhds.congr' hev.symm
    have h0_pos : iteratedDeriv n (fun t : ℝ => |t| ^ (n : ℝ)) 0 = C := by
      have h1 := (hcont n).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
      exact tendsto_nhds_unique h1 hlim_pos
    have h0_neg : iteratedDeriv n (fun t : ℝ => |t| ^ (n : ℝ)) 0 = -C := by
      have h1 := (hcont n).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio 0))
      exact tendsto_nhds_unique h1 hlim_neg
    linarith
  · set m : ℕ := Nat.floor p + 1
    set C : ℝ := ∏ j ∈ Finset.range m, (p - (j : ℝ))
    have hC_ne : C ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr fun j _ => ?_
      intro h0
      exact hnat ⟨j, sub_eq_zero.mp h0⟩
    have hC_pos : 0 < |C| := abs_pos.mpr hC_ne
    have hpm : p < (m : ℝ) := by
      dsimp only [m]; exact_mod_cast Nat.lt_floor_add_one p
    set q : ℝ := (m : ℝ) - p
    have hq_pos : 0 < q := by linarith
    -- Continuity at 0 bounds |iteratedDeriv m f t| near 0
    have hnhds : (iteratedDeriv m (fun t : ℝ => |t| ^ p)) ⁻¹' Metric.ball (iteratedDeriv m (fun t : ℝ => |t| ^ p) 0) 1 ∈ nhds 0 :=
      (hcont m).tendsto (Metric.ball_mem_nhds _ zero_lt_one)
    rw [Metric.mem_nhds_iff] at hnhds
    rcases hnhds with ⟨δ, hδ_pos, hδ⟩
    set B : ℝ := |iteratedDeriv m (fun t : ℝ => |t| ^ p) 0| + 1
    have hB_pos : 0 < B := by positivity
    set t₀ : ℝ := min (δ / 2) ((|C| / (2 * B)) ^ (1 / q))
    have ht₀_pos : 0 < t₀ := lt_min (by positivity) (Real.rpow_pos_of_pos (by positivity) _)
    have ht₀_lt : t₀ < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have hball : t₀ ∈ Metric.ball (0 : ℝ) δ := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht₀_pos]
      exact ht₀_lt
    have hbound : |iteratedDeriv m (fun t : ℝ => |t| ^ p) t₀| < B := by
      have hm : iteratedDeriv m (fun t : ℝ => |t| ^ p) t₀ ∈
          Metric.ball (iteratedDeriv m (fun t : ℝ => |t| ^ p) 0) 1 := hδ hball
      rw [Metric.mem_ball, Real.dist_eq] at hm
      have htri := abs_sub_abs_le_abs_sub (iteratedDeriv m (fun t : ℝ => |t| ^ p) t₀)
        (iteratedDeriv m (fun t : ℝ => |t| ^ p) 0)
      linarith
    have hval : |iteratedDeriv m (fun t : ℝ => |t| ^ p) t₀| = |C| * (t₀ ^ q)⁻¹ := by
      rw [iteratedDeriv_abs_rpow_pos p m ht₀_pos, abs_mul,
        abs_of_pos (Real.rpow_pos_of_pos ht₀_pos _)]
      have hexp : p - (m : ℝ) = -q := by dsimp only [q]; ring
      rw [hexp, Real.rpow_neg ht₀_pos.le]
    have ht₀_q : t₀ ^ q ≤ |C| / (2 * B) := by
      have hle : t₀ ≤ (|C| / (2 * B)) ^ (1 / q) := min_le_right _ _
      calc t₀ ^ q ≤ ((|C| / (2 * B)) ^ (1 / q)) ^ q :=
            Real.rpow_le_rpow ht₀_pos.le hle hq_pos.le
        _ = (|C| / (2 * B)) ^ ((1 / q) * q) := (Real.rpow_mul (by positivity) _ _).symm
        _ = |C| / (2 * B) := by rw [one_div_mul_cancel hq_pos.ne', Real.rpow_one]
    have hinv_ge : (2 * B) / |C| ≤ (t₀ ^ q)⁻¹ := by
      have h1 := (inv_le_inv₀ (by positivity : 0 < |C| / (2 * B))
        (Real.rpow_pos_of_pos ht₀_pos q)).mpr ht₀_q
      rwa [inv_div] at h1
    have hlarge : 2 * B ≤ |iteratedDeriv m (fun t : ℝ => |t| ^ p) t₀| := by
      rw [hval]
      have := mul_le_mul_of_nonneg_left hinv_ge hC_pos.le
      have hcancel : |C| * (2 * B / |C|) = 2 * B := by field_simp [hC_pos.ne']
      linarith
    linarith

/-- For `a ≠ 0` in `𝕂 ∈ {ℝ, ℂ}`, `t ↦ ‖a + (t : 𝕂) * b‖ ^ p` is `C^∞` at `0`. -/
private lemma contDiffAt_norm_rpow_of_ne_zero {𝕂 : Type*} [RCLike 𝕂]
    (p : ℝ) {a b : 𝕂} (ha : a ≠ 0) :
    ContDiffAt ℝ ⊤ (fun t : ℝ => ‖a + (t : 𝕂) * b‖ ^ p) 0 := by
  let g : ℝ → ℝ := fun t =>
    (RCLike.re a + t * RCLike.re b) ^ 2 + (RCLike.im a + t * RCLike.im b) ^ 2
  have hg_eq : ∀ t : ℝ, ‖a + (t : 𝕂) * b‖ ^ p = (g t) ^ (p / 2) := by
    intro t
    have hsq : ‖a + (t : 𝕂) * b‖ ^ 2 = g t := by
      rw [RCLike.norm_sq_eq_def]
      simp [g, map_add, RCLike.ofReal_re, RCLike.ofReal_im]; ring
    rw [← hsq, ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
    congr 1; ring
  have hg_cd : ContDiffAt ℝ ⊤ g 0 := by
    have h1 : ContDiffAt ℝ ⊤ (fun t : ℝ => RCLike.re a + t * RCLike.re b) 0 :=
      contDiffAt_const.add (contDiffAt_id.mul contDiffAt_const)
    have h2 : ContDiffAt ℝ ⊤ (fun t : ℝ => RCLike.im a + t * RCLike.im b) 0 :=
      contDiffAt_const.add (contDiffAt_id.mul contDiffAt_const)
    exact (h1.pow 2).add (h2.pow 2)
  have hg0 : g 0 ≠ 0 := by
    have hsq : ‖a‖ ^ 2 = g 0 := by
      rw [RCLike.norm_sq_eq_def]
      simp [g]; ring
    rw [← hsq]
    exact pow_ne_zero 2 (norm_ne_zero_iff.mpr ha)
  simpa only [hg_eq] using hg_cd.rpow_const_of_ne (p := p / 2) hg0

/-- Over `𝕂 ∈ {ℝ, ℂ}`, a finite family of proper submodules cannot cover the ambient module. -/
private lemma exists_not_mem_finset_proper_submodules {𝕂 W : Type*} [RCLike 𝕂]
    [AddCommGroup W] [Module 𝕂 W]
    (S : Finset (Submodule 𝕂 W)) (hS : ∀ V ∈ S, V ≠ ⊤) :
    ∃ z : W, ∀ V ∈ S, z ∉ V := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert V₀ S' hnot ih =>
      have hS' : ∀ V ∈ S', V ≠ ⊤ := fun V hV => hS V (Finset.mem_insert_of_mem hV)
      obtain ⟨y, hy⟩ := ih hS'
      by_cases hy0 : y ∉ V₀
      · refine ⟨y, fun V hV => ?_⟩
        rcases Finset.mem_insert.mp hV with rfl | hV'
        · exact hy0
        · exact hy V hV'
      · push Not at hy0
        have hV₀_ne : V₀ ≠ ⊤ := hS V₀ (Finset.mem_insert_self _ _)
        obtain ⟨x, hx0⟩ : ∃ x : W, x ∉ V₀ := by
          by_contra hall
          push Not at hall
          exact hV₀_ne (eq_top_iff.mpr fun w _ => hall w)
        -- For each V ∈ S', at most one c ≥ 1 has y + c • x ∈ V
        let N := S'.card + 1
        let bad : Finset ℕ := (Finset.Icc 1 N).filter (fun c => ∃ V ∈ S', y + (c : 𝕂) • x ∈ V)
        have hcard_bad : bad.card ≤ S'.card := by
          -- Map each c ∈ bad to some V ∈ S' containing y + c • x; this map is injective!
          have hpick : ∀ c ∈ bad, ∃ V ∈ S', y + (c : 𝕂) • x ∈ V :=
            fun c hc => (Finset.mem_filter.mp hc).2
          choose f hfS hfmem using hpick
          have hinj : ∀ c₁ (hc₁ : c₁ ∈ bad) c₂ (hc₂ : c₂ ∈ bad), f c₁ hc₁ = f c₂ hc₂ → c₁ = c₂ := by
            intro c₁ hc₁ c₂ hc₂ heq
            by_contra hne
            set V := f c₁ hc₁
            have h1 : y + (c₁ : 𝕂) • x ∈ V := hfmem c₁ hc₁
            have h2 : y + (c₂ : 𝕂) • x ∈ V := by rw [heq]; exact hfmem c₂ hc₂
            have hsub : ((c₁ : 𝕂) - (c₂ : 𝕂)) • x ∈ V := by
              have hdiff := V.sub_mem h1 h2
              have : (y + (c₁ : 𝕂) • x) - (y + (c₂ : 𝕂) • x) = ((c₁ : 𝕂) - (c₂ : 𝕂)) • x := by
                rw [sub_smul]; abel
              rwa [this] at hdiff
            have hcne : (c₁ : 𝕂) - (c₂ : 𝕂) ≠ 0 := by
              intro h0
              have : (c₁ : 𝕂) = (c₂ : 𝕂) := sub_eq_zero.mp h0
              exact hne (Nat.cast_injective this)
            have hxV : x ∈ V := by
              have := V.smul_mem ((c₁ : 𝕂) - (c₂ : 𝕂))⁻¹ hsub
              rwa [smul_smul, inv_mul_cancel₀ hcne, one_smul] at this
            have hyV : y ∈ V := by
              have := V.sub_mem h1 (V.smul_mem (c₁ : 𝕂) hxV)
              simpa using this
            exact hy V (hfS c₁ hc₁) hyV
          -- Count via Finset.card_le_card_of_injOn on subtype
          have hle : bad.attach.card ≤ S'.card := by
            refine Finset.card_le_card_of_injOn (fun c => f c.1 c.2)
              (fun c _ => hfS c.1 c.2) ?_
            intro c₁ _ c₂ _ heq
            exact Subtype.ext (hinj c₁.1 c₁.2 c₂.1 c₂.2 heq)
          simpa using hle
        have hcard_Icc : (Finset.Icc 1 N).card = S'.card + 1 := by simp [N]
        have hne_sub : ((Finset.Icc 1 N) \ bad).Nonempty := by
          rw [Finset.nonempty_iff_ne_empty]
          intro hemp
          have hsub : Finset.Icc 1 N ⊆ bad := Finset.sdiff_eq_empty_iff_subset.mp hemp
          have := Finset.card_le_card hsub
          omega
        obtain ⟨c, hc⟩ := hne_sub
        have hc_Icc : c ∈ Finset.Icc 1 N := (Finset.mem_sdiff.mp hc).1
        have hc_not_bad : c ∉ bad := (Finset.mem_sdiff.mp hc).2
        have hc_pos : 1 ≤ c := (Finset.mem_Icc.mp hc_Icc).1
        refine ⟨y + (c : 𝕂) • x, fun V hV => ?_⟩
        rcases Finset.mem_insert.mp hV with rfl | hV'
        · intro hmem
          have hcx : (c : 𝕂) • x ∈ V := by
            have := V.sub_mem hmem hy0
            simpa using this
          have hcne : (c : 𝕂) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have hxV : x ∈ V := by
            have := V.smul_mem (c : 𝕂)⁻¹ hcx
            rwa [smul_smul, inv_mul_cancel₀ hcne, one_smul] at this
          exact hx0 hxV
        · intro hmem
          exact hc_not_bad (Finset.mem_filter.mpr ⟨hc_Icc, V, hV', hmem⟩)

open Classical in
/-- **Finite atomic Plotkin–Rudin equimeasurability**: for `1 ≤ p` not a positive even integer,
if two finite lists of continuous linear functionals on `E` have the same sum of `p`-th powers of
norms everywhere on `E`, then for every nonzero functional `ψ` (normalized by `ψ y₀ = 1`), the
proportionality classes of `ψ` have equal `p`-th power masses on both sides. -/
private lemma finite_atomic_plotkin_rudin {𝕂 E : Type*} [RCLike 𝕂]
    [NormedAddCommGroup E] [NormedSpace 𝕂 E]
    {p : ℝ} (hp1 : 1 ≤ p) (hnot_even : ∀ k : ℕ, 1 ≤ k → p ≠ (2 * k : ℝ))
    {n : ℕ} (α β : Fin n → (E →L[𝕂] 𝕂))
    (heq : ∀ x : E, ∑ i : Fin n, ‖α i x‖ ^ p = ∑ j : Fin n, ‖β j x‖ ^ p)
    {ψ : E →L[𝕂] 𝕂} {y₀ : E} (hy₀ : ψ y₀ = 1) :
    ∑ i ∈ Finset.univ.filter (fun i => ∃ c : 𝕂, α i = c • ψ), ‖α i y₀‖ ^ p =
      ∑ j ∈ Finset.univ.filter (fun j => ∃ c : 𝕂, β j = c • ψ), ‖β j y₀‖ ^ p := by
  classical
  let isProp : (E →L[𝕂] 𝕂) → Prop := fun φ => ∃ c : 𝕂, φ = c • ψ
  let W : Submodule 𝕂 E := LinearMap.ker ψ.toLinearMap
  have hproper : ∀ φ : E →L[𝕂] 𝕂, ¬ isProp φ →
      (LinearMap.ker φ.toLinearMap).comap W.subtype ≠ ⊤ := by
    intro φ hnot htop
    apply hnot
    refine ⟨φ y₀, ?_⟩
    ext x
    have hxW : x - (ψ x) • y₀ ∈ W := by
      show ψ (x - (ψ x) • y₀) = 0
      rw [map_sub, map_smul, hy₀, smul_eq_mul, mul_one, sub_self]
    have hmem : (⟨x - (ψ x) • y₀, hxW⟩ : W) ∈ (LinearMap.ker φ.toLinearMap).comap W.subtype := by
      rw [htop]; trivial
    have h0 : φ (x - (ψ x) • y₀) = 0 := hmem
    rw [map_sub, map_smul, smul_eq_mul, sub_eq_zero] at h0
    simp [h0, mul_comm]
  let SA : Finset (Submodule 𝕂 W) :=
    (Finset.univ.filter (fun i : Fin n => ¬ isProp (α i))).image
      (fun i => (LinearMap.ker (α i).toLinearMap).comap W.subtype)
  let SB : Finset (Submodule 𝕂 W) :=
    (Finset.univ.filter (fun j : Fin n => ¬ isProp (β j))).image
      (fun j => (LinearMap.ker (β j).toLinearMap).comap W.subtype)
  have hSAB : ∀ V ∈ SA ∪ SB, V ≠ ⊤ := by
    intro V hV
    rcases Finset.mem_union.mp hV with hA | hB
    · rcases Finset.mem_image.mp hA with ⟨i, hi, rfl⟩
      exact hproper (α i) (Finset.mem_filter.mp hi).2
    · rcases Finset.mem_image.mp hB with ⟨j, hj, rfl⟩
      exact hproper (β j) (Finset.mem_filter.mp hj).2
  obtain ⟨z₀, hz₀⟩ := exists_not_mem_finset_proper_submodules (SA ∪ SB) hSAB
  let x₀ : E := z₀.1
  have hψx₀ : ψ x₀ = 0 := z₀.2
  have hα_ne : ∀ i : Fin n, ¬ isProp (α i) → α i x₀ ≠ 0 := by
    intro i hi h0
    have hmem : (LinearMap.ker (α i).toLinearMap).comap W.subtype ∈ SA ∪ SB :=
      Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, rfl⟩)
    exact hz₀ _ hmem h0
  have hβ_ne : ∀ j : Fin n, ¬ isProp (β j) → β j x₀ ≠ 0 := by
    intro j hj h0
    have hmem : (LinearMap.ker (β j).toLinearMap).comap W.subtype ∈ SA ∪ SB :=
      Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩, rfl⟩)
    exact hz₀ _ hmem h0
  let PA := Finset.univ.filter (fun i : Fin n => isProp (α i))
  let PB := Finset.univ.filter (fun j : Fin n => isProp (β j))
  let NA := Finset.univ.filter (fun i : Fin n => ¬ isProp (α i))
  let NB := Finset.univ.filter (fun j : Fin n => ¬ isProp (β j))
  set MA : ℝ := ∑ i ∈ PA, ‖α i y₀‖ ^ p
  set MB : ℝ := ∑ j ∈ PB, ‖β j y₀‖ ^ p
  -- Smoothness of the non-proportional sums
  have hgA : ContDiffAt ℝ ⊤ (fun t : ℝ => ∑ i ∈ NA, ‖α i (x₀ + (t : 𝕂) • y₀)‖ ^ p) 0 := by
    have hterm : ∀ i ∈ NA, ContDiffAt ℝ ⊤ (fun t : ℝ => ‖α i (x₀ + (t : 𝕂) • y₀)‖ ^ p) 0 := by
      intro i hi
      have hne := hα_ne i (Finset.mem_filter.mp hi).2
      have hrew : (fun t : ℝ => ‖α i (x₀ + (t : 𝕂) • y₀)‖ ^ p) =
          fun t : ℝ => ‖α i x₀ + (t : 𝕂) * α i y₀‖ ^ p := by
        ext t; simp [map_add, map_smul, smul_eq_mul]
      rw [hrew]
      exact contDiffAt_norm_rpow_of_ne_zero p hne
    exact ContDiffAt.sum hterm
  have hgB : ContDiffAt ℝ ⊤ (fun t : ℝ => ∑ j ∈ NB, ‖β j (x₀ + (t : 𝕂) • y₀)‖ ^ p) 0 := by
    have hterm : ∀ j ∈ NB, ContDiffAt ℝ ⊤ (fun t : ℝ => ‖β j (x₀ + (t : 𝕂) • y₀)‖ ^ p) 0 := by
      intro j hj
      have hne := hβ_ne j (Finset.mem_filter.mp hj).2
      have hrew : (fun t : ℝ => ‖β j (x₀ + (t : 𝕂) • y₀)‖ ^ p) =
          fun t : ℝ => ‖β j x₀ + (t : 𝕂) * β j y₀‖ ^ p := by
        ext t; simp [map_add, map_smul, smul_eq_mul]
      rw [hrew]
      exact contDiffAt_norm_rpow_of_ne_zero p hne
    exact ContDiffAt.sum hterm
  -- Compute the proportional sums along x₀ + t • y₀
  have hprop_eval : ∀ (φ : E →L[𝕂] 𝕂), isProp φ → ∀ t : ℝ,
      ‖φ (x₀ + (t : 𝕂) • y₀)‖ ^ p = ‖φ y₀‖ ^ p * |t| ^ p := by
    rintro φ ⟨c, rfl⟩ t
    simp only [smul_apply, map_add, map_smul, hψx₀, hy₀,
      smul_eq_mul, mul_one, mul_zero, zero_add, norm_mul, RCLike.norm_ofReal]
    rw [Real.mul_rpow (abs_nonneg t) (norm_nonneg c), mul_comm]
  have hdiff_eq : ∀ t : ℝ,
      (MA - MB) * |t| ^ p =
        (∑ j ∈ NB, ‖β j (x₀ + (t : 𝕂) • y₀)‖ ^ p) -
        (∑ i ∈ NA, ‖α i (x₀ + (t : 𝕂) • y₀)‖ ^ p) := by
    intro t
    have htot := heq (x₀ + (t : 𝕂) • y₀)
    have hA_split : ∑ i : Fin n, ‖α i (x₀ + (t : 𝕂) • y₀)‖ ^ p =
        (∑ i ∈ PA, ‖α i (x₀ + (t : 𝕂) • y₀)‖ ^ p) +
        (∑ i ∈ NA, ‖α i (x₀ + (t : 𝕂) • y₀)‖ ^ p) := by
      exact (Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => isProp (α i)) _).symm
    have hB_split : ∑ j : Fin n, ‖β j (x₀ + (t : 𝕂) • y₀)‖ ^ p =
        (∑ j ∈ PB, ‖β j (x₀ + (t : 𝕂) • y₀)‖ ^ p) +
        (∑ j ∈ NB, ‖β j (x₀ + (t : 𝕂) • y₀)‖ ^ p) := by
      exact (Finset.sum_filter_add_sum_filter_not Finset.univ (fun j => isProp (β j)) _).symm
    have hPA : ∑ i ∈ PA, ‖α i (x₀ + (t : 𝕂) • y₀)‖ ^ p = MA * |t| ^ p := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i hi => hprop_eval (α i) (Finset.mem_filter.mp hi).2 t
    have hPB : ∑ j ∈ PB, ‖β j (x₀ + (t : 𝕂) • y₀)‖ ^ p = MB * |t| ^ p := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j hj => hprop_eval (β j) (Finset.mem_filter.mp hj).2 t
    linarith
  by_contra hne
  have hsub_ne : MA - MB ≠ 0 := sub_ne_zero.mpr hne
  have hcd : ContDiffAt ℝ ⊤ (fun t : ℝ => |t| ^ p) 0 := by
    have hrew : (fun t : ℝ => |t| ^ p) =
        fun t : ℝ => (MA - MB)⁻¹ *
          ((∑ j ∈ NB, ‖β j (x₀ + (t : 𝕂) • y₀)‖ ^ p) -
           (∑ i ∈ NA, ‖α i (x₀ + (t : 𝕂) • y₀)‖ ^ p)) := by
      ext t
      rw [← hdiff_eq t, ← mul_assoc, inv_mul_cancel₀ hsub_ne, one_mul]
    rw [hrew]
    exact contDiffAt_const.mul (hgB.sub hgA)
  exact not_contDiffAt_abs_rpow_of_not_even hp1 hnot_even hcd

end SmoothnessAndPlotkinRudin

section SubspaceExtension

/-- Isometric extension of any linear isometry between subspaces of `ℓ_2^n` (bound `1`). -/
private lemma lpSpace_two_subspace_isometry_extension {𝕂 : Type*} [RCLike 𝕂] (n : ℕ)
    (E F : Submodule 𝕂 (LpSpace 𝕂 2 n)) (u : E ≃ₗᵢ[𝕂] F) :
    ∃ T : LpSpace 𝕂 2 n ≃L[𝕂] LpSpace 𝕂 2 n,
      (∀ x : E, T (x : LpSpace 𝕂 2 n) = (u x : LpSpace 𝕂 2 n)) ∧
      max ‖T.toContinuousLinearMap‖ ‖T.symm.toContinuousLinearMap‖ ≤ 1 := by
  let X := EuclideanSpace 𝕂 (Fin n)
  have : E.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace E
  have : F.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace F
  have : Eᗮ.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace Eᗮ
  have : Fᗮ.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace Fᗮ
  have hfinE := Submodule.finrank_add_eq_of_isCompl E.isCompl_orthogonal
  have hfinF := Submodule.finrank_add_eq_of_isCompl F.isCompl_orthogonal
  have hfinEF : Module.finrank 𝕂 E = Module.finrank 𝕂 F := u.toLinearEquiv.finrank_eq
  have hfinOrth : Module.finrank 𝕂 Eᗮ = Module.finrank 𝕂 Fᗮ := by omega
  let bE := stdOrthonormalBasis 𝕂 Eᗮ
  let bF := stdOrthonormalBasis 𝕂 Fᗮ
  let eFin : EuclideanSpace 𝕂 (Fin (Module.finrank 𝕂 Eᗮ)) ≃ₗᵢ[𝕂]
      EuclideanSpace 𝕂 (Fin (Module.finrank 𝕂 Fᗮ)) :=
    { toFun := fun x => WithLp.toLp 2 (fun i => x (finCongr hfinOrth.symm i))
      invFun := fun y => WithLp.toLp 2 (fun i => y (finCongr hfinOrth i))
      left_inv := fun x => by ext i; simp
      right_inv := fun y => by ext i; simp
      map_add' := fun x y => by ext i; simp
      map_smul' := fun c x => by ext i; simp
      norm_map' := fun x => by
        rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
        congr 1
        exact Fintype.sum_equiv (finCongr hfinOrth.symm) _ _ fun i => rfl }
  let v : Eᗮ ≃ₗᵢ[𝕂] Fᗮ := (bE.repr.trans eFin).trans bF.repr.symm
  let pE := E.orthogonalProjectionOnto
  let pEo := Eᗮ.orthogonalProjectionOnto
  let pF := F.orthogonalProjectionOnto
  let pFo := Fᗮ.orthogonalProjectionOnto
  have hsplitE : ∀ x : X, (pE x : X) + (pEo x : X) = x := fun x => by
    change (E.orthogonalProjectionOnto x : X) + (Eᗮ.orthogonalProjectionOnto x : X) = x
    rw [Submodule.coe_orthogonalProjectionOnto_apply, Submodule.coe_orthogonalProjectionOnto_apply,
      Submodule.starProjection_orthogonal_val]
    abel
  have hsplitF : ∀ y : X, (pF y : X) + (pFo y : X) = y := fun y => by
    change (F.orthogonalProjectionOnto y : X) + (Fᗮ.orthogonalProjectionOnto y : X) = y
    rw [Submodule.coe_orthogonalProjectionOnto_apply, Submodule.coe_orthogonalProjectionOnto_apply,
      Submodule.starProjection_orthogonal_val]
    abel
  have hinner_orth : ∀ {K : Submodule 𝕂 X} (a : K) (b : Kᗮ), ⟪(a : X), (b : X)⟫_𝕂 = 0 := by
    intro K a b
    exact b.2 (a : X) a.2
  have hpyth : ∀ {K : Submodule 𝕂 X} (a : K) (b : Kᗮ),
      ‖(a : X) + (b : X)‖ ^ 2 = ‖(a : X)‖ ^ 2 + ‖(b : X)‖ ^ 2 := by
    intro K a b
    rw [norm_add_sq (𝕜 := 𝕂), hinner_orth a b, map_zero, mul_zero, add_zero]
  let T_iso : X ≃ₗᵢ[𝕂] X :=
    { toFun := fun x => (u (pE x) : X) + (v (pEo x) : X)
      invFun := fun y => (u.symm (pF y) : X) + (v.symm (pFo y) : X)
      map_add' := fun x₁ x₂ => by
        simp only [map_add, Submodule.coe_add]
        abel
      map_smul' := fun c x => by
        simp only [map_smul, Submodule.coe_smul_of_tower, RingHom.id_apply, smul_add]
      left_inv := fun x => by
        have h1 : pF ((u (pE x) : X) + (v (pEo x) : X)) = u (pE x) := by
          rw [map_add, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self,
            (Submodule.orthogonalProjectionOnto_eq_zero_iff (K := F)).mpr (v (pEo x)).2,
            add_zero]
        have h2 : pFo ((u (pE x) : X) + (v (pEo x) : X)) = v (pEo x) := by
          have hmem : (u (pE x) : X) ∈ (Fᗮ)ᗮ := Submodule.le_orthogonal_orthogonal F (u (pE x)).2
          rw [map_add, (Submodule.orthogonalProjectionOnto_eq_zero_iff (K := Fᗮ)).mpr hmem,
            Submodule.orthogonalProjectionOnto_mem_subspace_eq_self, zero_add]
        simp only [h1, h2, LinearIsometryEquiv.symm_apply_apply]
        exact hsplitE x
      right_inv := fun y => by
        have h1 : pE ((u.symm (pF y) : X) + (v.symm (pFo y) : X)) = u.symm (pF y) := by
          rw [map_add, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self,
            (Submodule.orthogonalProjectionOnto_eq_zero_iff (K := E)).mpr (v.symm (pFo y)).2,
            add_zero]
        have h2 : pEo ((u.symm (pF y) : X) + (v.symm (pFo y) : X)) = v.symm (pFo y) := by
          have hmem : (u.symm (pF y) : X) ∈ (Eᗮ)ᗮ := Submodule.le_orthogonal_orthogonal E (u.symm (pF y)).2
          rw [map_add, (Submodule.orthogonalProjectionOnto_eq_zero_iff (K := Eᗮ)).mpr hmem,
            Submodule.orthogonalProjectionOnto_mem_subspace_eq_self, zero_add]
        simp only [h1, h2, LinearIsometryEquiv.apply_symm_apply]
        exact hsplitF y
      norm_map' := fun x => by
        refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
        change ‖(u (pE x) : X) + (v (pEo x) : X)‖ ^ 2 = ‖x‖ ^ 2
        rw [hpyth (u (pE x)) (v (pEo x))]
        have hu : ‖(u (pE x) : X)‖ = ‖(pE x : X)‖ := u.norm_map (pE x)
        have hv : ‖(v (pEo x) : X)‖ = ‖(pEo x : X)‖ := v.norm_map (pEo x)
        rw [hu, hv, ← hpyth (pE x) (pEo x), hsplitE x] }
  refine ⟨T_iso.toContinuousLinearEquiv, ?_, ?_⟩
  · intro x
    change (u (pE (x : X)) : X) + (v (pEo (x : X)) : X) = (u x : X)
    have h1 : pE (x : X) = x := Submodule.orthogonalProjectionOnto_mem_subspace_eq_self x
    have h2 : pEo (x : X) = 0 := by
      have hmem : (x : X) ∈ (Eᗮ)ᗮ := Submodule.le_orthogonal_orthogonal E x.2
      exact (Submodule.orthogonalProjectionOnto_eq_zero_iff (K := Eᗮ)).mpr hmem
    rw [h1, h2, map_zero, Submodule.coe_zero, add_zero]
  · refine max_le ?_ ?_
    · exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
        simp [T_iso.norm_map]
    · exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y => by
        simp [T_iso.symm.norm_map]

private lemma piLp_norm_rpow_eq_sum {𝕂 ι : Type*} [RCLike 𝕂] [Fintype ι] {p : ℝ≥0∞}
    (hpr_pos : 0 < p.toReal) (x : PiLp p (fun _ : ι => 𝕂)) :
    ‖x‖ ^ p.toReal = ∑ i : ι, ‖x i‖ ^ p.toReal := by
  rw [PiLp.norm_eq_sum hpr_pos, ← Real.rpow_mul (Finset.sum_nonneg fun _ _ => by positivity),
    one_div_mul_cancel hpr_pos.ne', Real.rpow_one]

private lemma lpExponentGap_nonneg' (p : ℝ≥0∞) : 0 ≤ lpExponentGap p := by
  unfold lpExponentGap; split_ifs <;> positivity

private lemma piLp_sum_apply {𝕂 ι α : Type*} [RCLike 𝕂] {p : ℝ≥0∞}
    (s : Finset α) (f : α → PiLp p (fun _ : ι => 𝕂)) (i : ι) :
    (∑ a ∈ s, f a) i = ∑ a ∈ s, f a i := by
  have h := map_sum (WithLp.linearEquiv p 𝕂 (ι → 𝕂)) f s
  exact (congrFun h i).trans (Finset.sum_apply i s (fun a => (f a).ofLp))

/-- Block-diagonal direct sum of coordinate-to-unit-vector transports on disjoint coordinate
blocks of `ℓ_p^n` (`1 ≤ p < ∞`). -/
private lemma exists_blockDirectSum_transport {𝕂 : Type*} [RCLike 𝕂] {p : ℝ≥0∞}
    [hp : Fact (1 ≤ p)] (hptop : p ≠ ∞) {n : ℕ}
    (R : Finset (Fin n)) (blk : Fin n → Finset (Fin n))
    (hdisj : ∀ r₁ ∈ R, ∀ r₂ ∈ R, r₁ ≠ r₂ → Disjoint (blk r₁) (blk r₂))
    (rep : Fin n → Fin n) (hrep : ∀ r ∈ R, rep r ∈ blk r)
    (unitVec : Fin n → LpSpace 𝕂 p n)
    (hsupp : ∀ r ∈ R, ∀ i : Fin n, i ∉ blk r → unitVec r i = 0)
    (hnorm : ∀ r ∈ R, ‖unitVec r‖ = 1) :
    ∃ G : LpSpace 𝕂 p n ≃L[𝕂] LpSpace 𝕂 p n,
      (∀ r ∈ R, G (WithLp.toLp p (Pi.single (rep r) (1 : 𝕂))) = unitVec r) ∧
      max ‖G.toContinuousLinearMap‖ ‖G.symm.toContinuousLinearMap‖ ≤
        (3 * Real.sqrt 2) ^ (lpExponentGap p) := by
  classical
  have hp0 : p ≠ 0 := by intro h0; have := hp.out; rw [h0] at this; norm_num at this
  have hpr_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hptop
  set C : ℝ := (3 * Real.sqrt 2) ^ (lpExponentGap p)
  have hC_ge1 : 1 ≤ C := by
    have hbase : 1 ≤ 3 * Real.sqrt 2 := by
      have : (1 : ℝ) ≤ Real.sqrt 2 := by
        rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
      linarith
    exact Real.one_le_rpow hbase (lpExponentGap_nonneg' p)
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one hC_ge1
  -- Build a local transport G_r on each block r ∈ R
  have hblk_trans : ∀ (r : Fin n) (hr : r ∈ R), ∃ G_r : LpSpace 𝕂 p (blk r).card ≃L[𝕂] LpSpace 𝕂 p (blk r).card,
      G_r (WithLp.toLp p (Pi.single ((blk r).equivFin ⟨rep r, hrep r hr⟩) (1 : 𝕂))) =
        WithLp.toLp p (fun t => unitVec r ((blk r).equivFin.symm t).1) ∧
      max ‖G_r.toContinuousLinearMap‖ ‖G_r.symm.toContinuousLinearMap‖ ≤ C := by
    intro r hr
    let e := (blk r).equivFin
    let v : LpSpace 𝕂 p (blk r).card := WithLp.toLp p (fun t => unitVec r (e.symm t).1)
    have hv : ‖v‖ = 1 := by
      rw [← hnorm r hr]
      refine Real.rpow_left_injOn hpr_pos.ne' (norm_nonneg _) (norm_nonneg _) ?_
      dsimp only
      rw [piLp_norm_rpow_eq_sum hpr_pos, piLp_norm_rpow_eq_sum hpr_pos]
      have hsum_blk : ∑ i : Fin n, ‖unitVec r i‖ ^ p.toReal =
          ∑ i ∈ blk r, ‖unitVec r i‖ ^ p.toReal := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
        rw [hsupp r hr i hi, norm_zero, Real.zero_rpow hpr_pos.ne']
      rw [hsum_blk, ← Finset.sum_attach (blk r)]
      exact (Fintype.sum_equiv e.symm _ _ fun t => rfl)
    exact exists_coord_to_unit_transport hptop (e ⟨rep r, hrep r hr⟩) v hv
  choose Gr hGr_map hGr_norm using hblk_trans
  have huniq : ∀ {r₁ r₂ i : Fin n}, r₁ ∈ R → r₂ ∈ R → i ∈ blk r₁ → i ∈ blk r₂ → r₁ = r₂ := by
    intro r₁ r₂ i hr₁ hr₂ hi₁ hi₂
    by_contra hne
    exact Finset.disjoint_left.mp (hdisj r₁ hr₁ r₂ hr₂ hne) hi₁ hi₂
  let restrictBlk (r : Fin n) (x : LpSpace 𝕂 p n) : LpSpace 𝕂 p (blk r).card :=
    WithLp.toLp p (fun t => x ((blk r).equivFin.symm t).1)
  let fwdFun (x : LpSpace 𝕂 p n) : LpSpace 𝕂 p n :=
    WithLp.toLp p fun i =>
      if h : ∃ r ∈ R, i ∈ blk r then
        (Gr h.choose h.choose_spec.1 (restrictBlk h.choose x))
          ((blk h.choose).equivFin ⟨i, h.choose_spec.2⟩)
      else x i
  let invFun (x : LpSpace 𝕂 p n) : LpSpace 𝕂 p n :=
    WithLp.toLp p fun i =>
      if h : ∃ r ∈ R, i ∈ blk r then
        ((Gr h.choose h.choose_spec.1).symm (restrictBlk h.choose x))
          ((blk h.choose).equivFin ⟨i, h.choose_spec.2⟩)
      else x i
  have hfwd_blk : ∀ (r : Fin n) (hr : r ∈ R) (x : LpSpace 𝕂 p n) (i : Fin n) (hi : i ∈ blk r),
      fwdFun x i = (Gr r hr (restrictBlk r x)) ((blk r).equivFin ⟨i, hi⟩) := by
    intro r hr x i hi
    have hex : ∃ r' ∈ R, i ∈ blk r' := ⟨r, hr, hi⟩
    dsimp only [fwdFun]
    simp only [hex, ↓reduceDIte]
    have hch : hex.choose = r := huniq hex.choose_spec.1 hr hex.choose_spec.2 hi
    subst hch; rfl
  have hinv_blk : ∀ (r : Fin n) (hr : r ∈ R) (x : LpSpace 𝕂 p n) (i : Fin n) (hi : i ∈ blk r),
      invFun x i = ((Gr r hr).symm (restrictBlk r x)) ((blk r).equivFin ⟨i, hi⟩) := by
    intro r hr x i hi
    have hex : ∃ r' ∈ R, i ∈ blk r' := ⟨r, hr, hi⟩
    dsimp only [invFun]
    simp only [hex, ↓reduceDIte]
    have hch : hex.choose = r := huniq hex.choose_spec.1 hr hex.choose_spec.2 hi
    subst hch; rfl
  have hfwd_out : ∀ (x : LpSpace 𝕂 p n) (i : Fin n), (¬ ∃ r ∈ R, i ∈ blk r) → fwdFun x i = x i := by
    intro x i hnot
    dsimp only [fwdFun]
    simp only [hnot, ↓reduceDIte]
  have hinv_out : ∀ (x : LpSpace 𝕂 p n) (i : Fin n), (¬ ∃ r ∈ R, i ∈ blk r) → invFun x i = x i := by
    intro x i hnot
    dsimp only [invFun]
    simp only [hnot, ↓reduceDIte]
  have hrestrict_fwd : ∀ (r : Fin n) (hr : r ∈ R) (x : LpSpace 𝕂 p n),
      restrictBlk r (fwdFun x) = Gr r hr (restrictBlk r x) := by
    intro r hr x
    ext t
    change fwdFun x ((blk r).equivFin.symm t).1 = _
    rw [hfwd_blk r hr x ((blk r).equivFin.symm t).1 ((blk r).equivFin.symm t).2]
    simp
  have hrestrict_inv : ∀ (r : Fin n) (hr : r ∈ R) (x : LpSpace 𝕂 p n),
      restrictBlk r (invFun x) = (Gr r hr).symm (restrictBlk r x) := by
    intro r hr x
    ext t
    change invFun x ((blk r).equivFin.symm t).1 = _
    rw [hinv_blk r hr x ((blk r).equivFin.symm t).1 ((blk r).equivFin.symm t).2]
    simp
  let G_lin : LpSpace 𝕂 p n ≃ₗ[𝕂] LpSpace 𝕂 p n :=
    { toFun := fwdFun
      invFun := invFun
      map_add' := fun x y => by
        ext i
        by_cases h : ∃ r ∈ R, i ∈ blk r
        · rcases h with ⟨r, hr, hi⟩
          rw [hfwd_blk r hr (x + y) i hi, PiLp.add_apply, hfwd_blk r hr x i hi, hfwd_blk r hr y i hi]
          have hadd : restrictBlk r (x + y) = restrictBlk r x + restrictBlk r y := by
            ext t; simp [restrictBlk]
          rw [hadd, map_add, PiLp.add_apply]
        · simp only [PiLp.add_apply, hfwd_out _ i h]
      map_smul' := fun c x => by
        ext i
        by_cases h : ∃ r ∈ R, i ∈ blk r
        · rcases h with ⟨r, hr, hi⟩
          rw [hfwd_blk r hr (c • x) i hi, RingHom.id_apply, PiLp.smul_apply, hfwd_blk r hr x i hi]
          have hsmul : restrictBlk r (c • x) = c • restrictBlk r x := by
            ext t; simp [restrictBlk]
          rw [hsmul, map_smul, PiLp.smul_apply]
        · simp only [RingHom.id_apply, PiLp.smul_apply, hfwd_out _ i h]
      left_inv := fun x => by
        ext i
        by_cases h : ∃ r ∈ R, i ∈ blk r
        · rcases h with ⟨r, hr, hi⟩
          rw [hinv_blk r hr (fwdFun x) i hi, hrestrict_fwd r hr x,
            ContinuousLinearEquiv.symm_apply_apply]
          simp [restrictBlk]
        · rw [hinv_out (fwdFun x) i h, hfwd_out x i h]
      right_inv := fun x => by
        ext i
        by_cases h : ∃ r ∈ R, i ∈ blk r
        · rcases h with ⟨r, hr, hi⟩
          rw [hfwd_blk r hr (invFun x) i hi, hrestrict_inv r hr x,
            ContinuousLinearEquiv.apply_symm_apply]
          simp [restrictBlk]
        · rw [hfwd_out (invFun x) i h, hinv_out x i h] }
  let G : LpSpace 𝕂 p n ≃L[𝕂] LpSpace 𝕂 p n := G_lin.toContinuousLinearEquiv
  -- Common norm-bound helper for both G and G.symm
  have hnorm_sum_blk : ∀ (r : Fin n) (y : LpSpace 𝕂 p n),
      ∑ i ∈ blk r, ‖y i‖ ^ p.toReal = ‖restrictBlk r y‖ ^ p.toReal := by
    intro r y
    rw [piLp_norm_rpow_eq_sum hpr_pos, ← Finset.sum_attach (blk r)]
    exact (Fintype.sum_equiv (blk r).equivFin _ _ fun a => by
      simp [restrictBlk])
  have hbound_aux : ∀ (f : LpSpace 𝕂 p n → LpSpace 𝕂 p n),
      (∀ r (hr : r ∈ R) (x : LpSpace 𝕂 p n),
        ∑ i ∈ blk r, ‖f x i‖ ^ p.toReal ≤ C ^ p.toReal * ∑ i ∈ blk r, ‖x i‖ ^ p.toReal) →
      (∀ (x : LpSpace 𝕂 p n) (i : Fin n), (¬ ∃ r ∈ R, i ∈ blk r) → f x i = x i) →
      ∀ x : LpSpace 𝕂 p n, ‖f x‖ ≤ C * ‖x‖ := by
    intro f hblk_le hout x
    refine (Real.rpow_le_rpow_iff (norm_nonneg _) (mul_nonneg hC_pos.le (norm_nonneg _)) hpr_pos).mp ?_
    rw [Real.mul_rpow hC_pos.le (norm_nonneg _), piLp_norm_rpow_eq_sum hpr_pos,
      piLp_norm_rpow_eq_sum hpr_pos]
    let U : Finset (Fin n) := R.biUnion blk
    have hsplit : ∀ g : Fin n → ℝ,
        ∑ i : Fin n, g i = (∑ i ∈ U, g i) + (∑ i ∈ Uᶜ, g i) := fun g => by
      exact (Finset.sum_add_sum_compl U g).symm
    rw [hsplit (fun i => ‖f x i‖ ^ p.toReal), hsplit (fun i => ‖x i‖ ^ p.toReal), mul_add]
    have hU_disj : (R : Set (Fin n)).PairwiseDisjoint blk := fun r₁ hr₁ r₂ hr₂ hne =>
      hdisj r₁ hr₁ r₂ hr₂ hne
    have h1 : ∑ i ∈ U, ‖f x i‖ ^ p.toReal ≤ C ^ p.toReal * ∑ i ∈ U, ‖x i‖ ^ p.toReal := by
      rw [Finset.sum_biUnion hU_disj, Finset.sum_biUnion hU_disj, Finset.mul_sum]
      exact Finset.sum_le_sum fun r hr => hblk_le r hr x
    have h2 : ∑ i ∈ Uᶜ, ‖f x i‖ ^ p.toReal ≤ C ^ p.toReal * ∑ i ∈ Uᶜ, ‖x i‖ ^ p.toReal := by
      have heq : ∑ i ∈ Uᶜ, ‖f x i‖ ^ p.toReal = ∑ i ∈ Uᶜ, ‖x i‖ ^ p.toReal := by
        refine Finset.sum_congr rfl fun i hi => ?_
        have hnot : ¬ ∃ r ∈ R, i ∈ blk r := by
          intro h
          exact (Finset.mem_compl.mp hi) (Finset.mem_biUnion.mpr h)
        rw [hout x i hnot]
      rw [heq]
      have hCp : 1 ≤ C ^ p.toReal := Real.one_le_rpow hC_ge1 hpr_pos.le
      have hnn : 0 ≤ ∑ i ∈ Uᶜ, ‖x i‖ ^ p.toReal := Finset.sum_nonneg fun _ _ => by positivity
      nlinarith
    linarith
  refine ⟨G, ?_, ?_⟩
  · intro r hr
    ext i
    change fwdFun (WithLp.toLp p (Pi.single (rep r) (1 : 𝕂))) i = unitVec r i
    by_cases hi : i ∈ blk r
    · rw [hfwd_blk r hr _ i hi]
      have hrest : restrictBlk r (WithLp.toLp p (Pi.single (rep r) (1 : 𝕂))) =
          WithLp.toLp p (Pi.single ((blk r).equivFin ⟨rep r, hrep r hr⟩) (1 : 𝕂)) := by
        ext t
        change Pi.single (M := fun _ : Fin n => 𝕂) (rep r) (1 : 𝕂) ((blk r).equivFin.symm t).1 =
          Pi.single (M := fun _ : Fin (blk r).card => 𝕂) ((blk r).equivFin ⟨rep r, hrep r hr⟩) (1 : 𝕂) t
        by_cases ht : t = (blk r).equivFin ⟨rep r, hrep r hr⟩
        · subst ht; simp
        · have hne : ((blk r).equivFin.symm t).1 ≠ rep r := by
            intro h
            apply ht
            have : (blk r).equivFin.symm t = ⟨rep r, hrep r hr⟩ := Subtype.ext h
            rw [← this, Equiv.apply_symm_apply]
          simp [Pi.single_eq_of_ne hne, Pi.single_eq_of_ne ht]
      rw [hrest, hGr_map r hr]
      simp
    · rw [hsupp r hr i hi]
      by_cases hother : ∃ r' ∈ R, i ∈ blk r'
      · rcases hother with ⟨r', hr', hi'⟩
        have hne : r' ≠ r := by rintro rfl; exact hi hi'
        rw [hfwd_blk r' hr' _ i hi']
        have hzero : restrictBlk r' (WithLp.toLp p (Pi.single (rep r) (1 : 𝕂))) = 0 := by
          ext t
          dsimp only [restrictBlk]
          rw [PiLp.toLp_apply, PiLp.toLp_apply, PiLp.zero_apply]
          have hne_i : ((blk r').equivFin.symm t).1 ≠ rep r := by
            intro heq
            have hmem' : rep r ∈ blk r' := heq ▸ ((blk r').equivFin.symm t).2
            exact Finset.disjoint_left.mp (hdisj r' hr' r hr hne) hmem' (hrep r hr)
          exact Pi.single_eq_of_ne hne_i _
        rw [hzero, map_zero, PiLp.zero_apply]
      · rw [hfwd_out _ i hother, PiLp.toLp_apply]
        have hne_i : i ≠ rep r := by rintro rfl; exact hi (hrep r hr)
        exact Pi.single_eq_of_ne hne_i _
  · refine max_le ?_ ?_
    · refine ContinuousLinearMap.opNorm_le_bound _ hC_pos.le fun x => ?_
      refine hbound_aux fwdFun ?_ hfwd_out x
      intro r hr x
      rw [hnorm_sum_blk r (fwdFun x), hnorm_sum_blk r x, hrestrict_fwd r hr x]
      have hle : ‖Gr r hr (restrictBlk r x)‖ ≤ C * ‖restrictBlk r x‖ :=
        ((Gr r hr).toContinuousLinearMap.le_opNorm _).trans
          (mul_le_mul_of_nonneg_right (le_trans (le_max_left _ _) (hGr_norm r hr)) (norm_nonneg _))
      calc ‖Gr r hr (restrictBlk r x)‖ ^ p.toReal
          ≤ (C * ‖restrictBlk r x‖) ^ p.toReal :=
            Real.rpow_le_rpow (norm_nonneg _) hle hpr_pos.le
        _ = C ^ p.toReal * ‖restrictBlk r x‖ ^ p.toReal :=
            Real.mul_rpow hC_pos.le (norm_nonneg _)
    · refine ContinuousLinearMap.opNorm_le_bound _ hC_pos.le fun x => ?_
      refine hbound_aux invFun ?_ hinv_out x
      intro r hr x
      rw [hnorm_sum_blk r (invFun x), hnorm_sum_blk r x, hrestrict_inv r hr x]
      have hle : ‖(Gr r hr).symm (restrictBlk r x)‖ ≤ C * ‖restrictBlk r x‖ :=
        ((Gr r hr).symm.toContinuousLinearMap.le_opNorm _).trans
          (mul_le_mul_of_nonneg_right (le_trans (le_max_right _ _) (hGr_norm r hr)) (norm_nonneg _))
      calc ‖(Gr r hr).symm (restrictBlk r x)‖ ^ p.toReal
          ≤ (C * ‖restrictBlk r x‖) ^ p.toReal :=
            Real.rpow_le_rpow (norm_nonneg _) hle hpr_pos.le
        _ = C ^ p.toReal * ‖restrictBlk r x‖ ^ p.toReal :=
            Real.mul_rpow hC_pos.le (norm_nonneg _)

/-- **Theorem 2 (subspace isometry extension off even integers `≥ 4`)**:
for `1 ≤ p < ∞` not an even integer `≥ 4`, every linear isometry between subspaces of `ℓ_p^n`
extends to an automorphism with both norms at most `18 ^ |1 - 2 / p|` (and `1` for `p = 2`). -/
public theorem lpSpace_subspace_isometry_extension_nonEven_proof :
    Claim.lpSpace_subspace_isometry_extension_nonEven := by
  classical
  intro 𝕂 _ p hp hptop hnot_even n E F u
  by_cases hp2 : p = 2
  · subst hp2
    obtain ⟨T, hT_ext, hT_norm⟩ := lpSpace_two_subspace_isometry_extension n E F u
    refine ⟨T, hT_ext, ?_⟩
    have hgap : lpExponentGap (2 : ℝ≥0∞) = 0 := by
      simp [lpExponentGap]
    rw [hgap, Real.rpow_zero]
    exact hT_norm
  · have hp0 : p ≠ 0 := by intro h0; have := hp.out; rw [h0] at this; norm_num at this
    have hpr_ge1 : 1 ≤ p.toReal := by
      have := ENNReal.toReal_mono hptop hp.out
      simpa using this
    have hpr_pos : 0 < p.toReal := lt_of_lt_of_le zero_lt_one hpr_ge1
    have hpr_not_even : ∀ k : ℕ, 1 ≤ k → p.toReal ≠ (2 * k : ℝ) := by
      intro k hk heq
      have hcast : p = ((2 * k : ℕ) : ℝ≥0∞) := by
        rw [← ENNReal.ofReal_toReal hptop, heq]
        simp
      rcases Nat.eq_or_lt_of_le hk with rfl | hk2
      · exact hp2 (by simpa using hcast)
      · exact hnot_even k hk2 hcast
    by_cases hE0 : E = ⊥
    · refine ⟨ContinuousLinearEquiv.refl 𝕂 _, ?_, ?_⟩
      · intro x
        have hx0 : x = 0 := Subtype.ext ((Submodule.mem_bot 𝕂).mp (hE0 ▸ x.2))
        subst hx0
        simp
      · have h1 : (1 : ℝ) ≤ (18 : ℝ) ^ (lpExponentGap p) :=
          Real.one_le_rpow (by norm_num) (lpExponentGap_nonneg' p)
        refine max_le ?_ ?_ <;> exact (ContinuousLinearMap.norm_id_le).trans h1
    · -- Coordinate functionals α_i and β_j on E
      let α : Fin n → (E →L[𝕂] 𝕂) := fun i =>
        { toLinearMap :=
            { toFun := fun x => (x : LpSpace 𝕂 p n) i
              map_add' := fun x y => by simp
              map_smul' := fun c x => by simp }
          cont := (PiLp.continuous_apply p (fun _ : Fin n => 𝕂) i).comp continuous_subtype_val }
      let β : Fin n → (E →L[𝕂] 𝕂) := fun j =>
        { toLinearMap :=
            { toFun := fun x => (u x : LpSpace 𝕂 p n) j
              map_add' := fun x y => by simp
              map_smul' := fun c x => by simp }
          cont := (PiLp.continuous_apply p (fun _ : Fin n => 𝕂) j).comp
            (continuous_subtype_val.comp u.continuous) }
      have heq_p : ∀ x : E, ∑ i : Fin n, ‖α i x‖ ^ p.toReal = ∑ j : Fin n, ‖β j x‖ ^ p.toReal := by
        intro x
        have h1 : ‖(x : LpSpace 𝕂 p n)‖ ^ p.toReal = ‖(u x : LpSpace 𝕂 p n)‖ ^ p.toReal := by
          rw [show ‖(u x : LpSpace 𝕂 p n)‖ = ‖u x‖ from rfl, u.norm_map]; rfl
        rwa [piLp_norm_rpow_eq_sum hpr_pos, piLp_norm_rpow_eq_sum hpr_pos] at h1
      -- Nonzero coordinate indices and proportionality blocks
      let NZ_A : Finset (Fin n) := Finset.univ.filter (fun i => α i ≠ 0)
      let NZ_B : Finset (Fin n) := Finset.univ.filter (fun j => β j ≠ 0)
      let A_blk : Fin n → Finset (Fin n) := fun i =>
        NZ_A.filter (fun i' => ∃ c : 𝕂, α i' = c • α i)
      let B_blk : Fin n → Finset (Fin n) := fun i =>
        NZ_B.filter (fun j => ∃ c : 𝕂, β j = c • α i)
      have hself_A : ∀ i ∈ NZ_A, i ∈ A_blk i := fun i hi =>
        Finset.mem_filter.mpr ⟨hi, 1, (one_smul 𝕂 _).symm⟩
      have hA_blk_eq : ∀ {i₁ i₂ : Fin n}, i₁ ∈ NZ_A → i₂ ∈ A_blk i₁ → A_blk i₂ = A_blk i₁ := by
        intro i₁ i₂ hi₁ hi₂
        rcases Finset.mem_filter.mp hi₂ with ⟨hi₂_nz, c, hc⟩
        have hc_ne : c ≠ 0 := by
          intro h0; subst h0; rw [show (0 : 𝕂) • α i₁ = 0 by ext z; simp] at hc
          exact (Finset.mem_filter.mp hi₂_nz).2 hc
        ext k
        simp only [A_blk, Finset.mem_filter]
        constructor
        · rintro ⟨hk, d, hd⟩
          exact ⟨hk, d * c, by rw [hd, hc, mul_smul]⟩
        · rintro ⟨hk, d, hd⟩
          exact ⟨hk, d * c⁻¹, by rw [hd, hc, smul_smul, mul_assoc, inv_mul_cancel₀ hc_ne, mul_one]⟩
      let Reps : Finset (Fin n) :=
        NZ_A.filter (fun r => ∀ i ∈ A_blk r, r ≤ i)
      have hReps_sub : Reps ⊆ NZ_A := Finset.filter_subset _ _
      have hReps_disj_A : ∀ r₁ ∈ Reps, ∀ r₂ ∈ Reps, r₁ ≠ r₂ → Disjoint (A_blk r₁) (A_blk r₂) := by
        intro r₁ hr₁ r₂ hr₂ hne
        rw [Finset.disjoint_left]
        intro i hi₁ hi₂
        have heq1 := hA_blk_eq (hReps_sub hr₁) hi₁
        have heq2 := hA_blk_eq (hReps_sub hr₂) hi₂
        have hblk : A_blk r₁ = A_blk r₂ := heq1.symm.trans heq2
        have hr₂_in : r₂ ∈ A_blk r₁ := hblk ▸ hself_A r₂ (hReps_sub hr₂)
        have hr₁_in : r₁ ∈ A_blk r₂ := hblk.symm ▸ hself_A r₁ (hReps_sub hr₁)
        have hle1 : r₁ ≤ r₂ := (Finset.mem_filter.mp hr₁).2 r₂ hr₂_in
        have hle2 : r₂ ≤ r₁ := (Finset.mem_filter.mp hr₂).2 r₁ hr₁_in
        exact hne (le_antisymm hle1 hle2)
      have hReps_disj_B : ∀ r₁ ∈ Reps, ∀ r₂ ∈ Reps, r₁ ≠ r₂ → Disjoint (B_blk r₁) (B_blk r₂) := by
        intro r₁ hr₁ r₂ hr₂ hne
        rw [Finset.disjoint_left]
        intro j hj₁ hj₂
        rcases Finset.mem_filter.mp hj₁ with ⟨hj_nz, c₁, hc₁⟩
        rcases Finset.mem_filter.mp hj₂ with ⟨_, c₂, hc₂⟩
        have hc₁_ne : c₁ ≠ 0 := by
          intro h0; subst h0; rw [show (0 : 𝕂) • α r₁ = 0 by ext z; simp] at hc₁
          exact (Finset.mem_filter.mp hj_nz).2 hc₁
        have hr₂_in : r₂ ∈ A_blk r₁ := by
          refine Finset.mem_filter.mpr ⟨hReps_sub hr₂, c₂⁻¹ * c₁, ?_⟩
          have hc₂_ne : c₂ ≠ 0 := by
            intro h0; subst h0; rw [show (0 : 𝕂) • α r₂ = 0 by ext z; simp] at hc₂
            exact (Finset.mem_filter.mp hj_nz).2 hc₂
          have h12 : c₂ • α r₂ = c₁ • α r₁ := hc₂.symm.trans hc₁
          calc α r₂ = c₂⁻¹ • (c₂ • α r₂) := by rw [smul_smul, inv_mul_cancel₀ hc₂_ne, one_smul]
            _ = c₂⁻¹ • (c₁ • α r₁) := by rw [h12]
            _ = (c₂⁻¹ * c₁) • α r₁ := by rw [smul_smul]
        exact Finset.disjoint_left.mp (hReps_disj_A r₁ hr₁ r₂ hr₂ hne) hr₂_in
          (hself_A r₂ (hReps_sub hr₂))
      have hNZ_A_cover : NZ_A = Reps.biUnion A_blk := by
        ext i
        simp only [Finset.mem_biUnion]
        constructor
        · intro hi
          have hne : (A_blk i).Nonempty := ⟨i, hself_A i hi⟩
          let r := (A_blk i).min' hne
          have hr_in : r ∈ A_blk i := Finset.min'_mem _ hne
          have hr_nz : r ∈ NZ_A := (Finset.mem_filter.mp hr_in).1
          have hblk : A_blk r = A_blk i := hA_blk_eq hi hr_in
          have hr_rep : r ∈ Reps := by
            refine Finset.mem_filter.mpr ⟨hr_nz, fun k hk => ?_⟩
            rw [hblk] at hk
            exact Finset.min'_le _ k hk
          exact ⟨r, hr_rep, hblk ▸ hself_A i hi⟩
        · rintro ⟨r, _, hi⟩
          exact (Finset.mem_filter.mp hi).1
      -- Pick a normalizing vector y_r ∈ E with α r y_r = 1 for every r ∈ NZ_A
      have hex_y : ∀ r ∈ NZ_A, ∃ y : E, α r y = 1 := by
        intro r hr
        have hne : α r ≠ 0 := (Finset.mem_filter.mp hr).2
        have ⟨z, hz⟩ : ∃ z : E, α r z ≠ 0 := by
          by_contra hall; push Not at hall; exact hne (ContinuousLinearMap.ext hall)
        exact ⟨(α r z)⁻¹ • z, by rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hz]⟩
      choose yOf hyOf using hex_y
      -- Apply Plotkin–Rudin to each r ∈ Reps: equal p-th power masses on A_blk r and B_blk r
      have hmass_eq : ∀ r (hr : r ∈ Reps),
          ∑ i ∈ A_blk r, ‖α i (yOf r (hReps_sub hr))‖ ^ p.toReal =
            ∑ j ∈ B_blk r, ‖β j (yOf r (hReps_sub hr))‖ ^ p.toReal := by
        intro r hr
        have hpr := finite_atomic_plotkin_rudin hpr_ge1 hpr_not_even α β heq_p
          (hyOf r (hReps_sub hr))
        have hL : ∑ i ∈ Finset.univ.filter (fun i => ∃ c : 𝕂, α i = c • α r),
              ‖α i (yOf r (hReps_sub hr))‖ ^ p.toReal =
            ∑ i ∈ A_blk r, ‖α i (yOf r (hReps_sub hr))‖ ^ p.toReal := by
          symm
          refine Finset.sum_subset ?_ ?_
          · intro i hi
            rcases Finset.mem_filter.mp hi with ⟨_, hc⟩
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩
          · intro i hi hnot
            have h0 : α i = 0 := by
              by_contra hnz
              exact hnot (Finset.mem_filter.mpr
                ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnz⟩, (Finset.mem_filter.mp hi).2⟩)
            simp [h0, Real.zero_rpow hpr_pos.ne']
        have hR : ∑ j ∈ Finset.univ.filter (fun j => ∃ c : 𝕂, β j = c • α r),
              ‖β j (yOf r (hReps_sub hr))‖ ^ p.toReal =
            ∑ j ∈ B_blk r, ‖β j (yOf r (hReps_sub hr))‖ ^ p.toReal := by
          symm
          refine Finset.sum_subset ?_ ?_
          · intro j hj
            rcases Finset.mem_filter.mp hj with ⟨_, hc⟩
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩
          · intro j hj hnot
            have h0 : β j = 0 := by
              by_contra hnz
              exact hnot (Finset.mem_filter.mpr
                ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnz⟩, (Finset.mem_filter.mp hj).2⟩)
            simp [h0, Real.zero_rpow hpr_pos.ne']
        rw [← hL, ← hR, hpr]
      have hmass_pos : ∀ r (hr : r ∈ Reps),
          0 < ∑ i ∈ A_blk r, ‖α i (yOf r (hReps_sub hr))‖ ^ p.toReal := by
        intro r hr
        have h1 : (1 : ℝ) ≤ ∑ i ∈ A_blk r, ‖α i (yOf r (hReps_sub hr))‖ ^ p.toReal := by
          have hmem : r ∈ A_blk r := hself_A r (hReps_sub hr)
          have hle := Finset.single_le_sum (f := fun i => ‖α i (yOf r (hReps_sub hr))‖ ^ p.toReal)
            (fun _ _ => by positivity) hmem
          rw [hyOf r (hReps_sub hr), norm_one, Real.one_rpow] at hle
          exact hle
        linarith
      have hB_ne : ∀ r (hr : r ∈ Reps), (B_blk r).Nonempty := by
        intro r hr
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        have h0 := hmass_eq r hr
        rw [hemp, Finset.sum_empty] at h0
        linarith [hmass_pos r hr]
      -- Also every j ∈ NZ_B lies in some B_blk r (r ∈ Reps)
      have hNZ_B_cover : NZ_B = Reps.biUnion B_blk := by
        ext j
        simp only [Finset.mem_biUnion]
        constructor
        · intro hj
          have hj_ne : β j ≠ 0 := (Finset.mem_filter.mp hj).2
          have ⟨z, hz⟩ : ∃ z : E, β j z ≠ 0 := by
            by_contra hall; push Not at hall; exact hj_ne (ContinuousLinearMap.ext hall)
          let yj : E := (β j z)⁻¹ • z
          have hyj : β j yj = 1 := by rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hz]
          have hpr := finite_atomic_plotkin_rudin hpr_ge1 hpr_not_even α β heq_p hyj
          have hR_pos : 0 < ∑ k ∈ Finset.univ.filter (fun k => ∃ c : 𝕂, β k = c • β j),
              ‖β k yj‖ ^ p.toReal := by
            have hj_in : j ∈ Finset.univ.filter (fun k => ∃ c : 𝕂, β k = c • β j) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, 1, (one_smul 𝕂 _).symm⟩
            have hle := Finset.single_le_sum (f := fun k => ‖β k yj‖ ^ p.toReal)
              (fun _ _ => by positivity) hj_in
            rw [hyj, norm_one, Real.one_rpow] at hle
            linarith
          rw [← hpr] at hR_pos
          have ⟨i, hi_mem, hi_pos⟩ : ∃ i ∈ Finset.univ.filter (fun i => ∃ c : 𝕂, α i = c • β j),
              0 < ‖α i yj‖ ^ p.toReal := by
            by_contra hall
            push Not at hall
            have hle : ∑ i ∈ Finset.univ.filter (fun i => ∃ c : 𝕂, α i = c • β j),
                ‖α i yj‖ ^ p.toReal ≤ 0 := Finset.sum_nonpos hall
            linarith
          rcases Finset.mem_filter.mp hi_mem with ⟨_, c, hc⟩
          have hi_nz : i ∈ NZ_A := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h0 => ?_⟩
            rw [h0, zero_apply, norm_zero, Real.zero_rpow hpr_pos.ne'] at hi_pos
            exact lt_irrefl 0 hi_pos
          have hc_ne : c ≠ 0 := by
            intro h0; subst h0; rw [show (0 : 𝕂) • β j = 0 by ext z; simp] at hc
            exact (Finset.mem_filter.mp hi_nz).2 hc
          have hi_cov := hNZ_A_cover ▸ hi_nz
          rcases Finset.mem_biUnion.mp hi_cov with ⟨r, hr, hi_blk⟩
          rcases Finset.mem_filter.mp hi_blk with ⟨_, d, hd⟩
          refine ⟨r, hr, Finset.mem_filter.mpr ⟨hj, c⁻¹ * d, ?_⟩⟩
          calc β j = c⁻¹ • (c • β j) := by rw [smul_smul, inv_mul_cancel₀ hc_ne, one_smul]
            _ = c⁻¹ • α i := by rw [← hc]
            _ = c⁻¹ • (d • α r) := by rw [hd]
            _ = (c⁻¹ * d) • α r := by rw [smul_smul]
        · rintro ⟨r, _, hj⟩
          exact (Finset.mem_filter.mp hj).1
      -- Define block masses M_r > 0 and unit vectors v_r (on A_blk r), w_r (on B_blk r)
      let M : Fin n → ℝ := fun r =>
        if hr : r ∈ Reps then (∑ i ∈ A_blk r, ‖α i (yOf r (hReps_sub hr))‖ ^ p.toReal) ^ (1 / p.toReal)
        else 1
      have hM_pos : ∀ r ∈ Reps, 0 < M r := by
        intro r hr; dsimp only [M]; simp only [hr, ↓reduceDIte]
        exact Real.rpow_pos_of_pos (hmass_pos r hr) _
      let vVec : Fin n → LpSpace 𝕂 p n := fun r =>
        if hr : r ∈ Reps then
          WithLp.toLp p fun i =>
            if i ∈ A_blk r then ((M r : ℝ) : 𝕂)⁻¹ * α i (yOf r (hReps_sub hr)) else 0
        else 0
      let wVec : Fin n → LpSpace 𝕂 p n := fun r =>
        if hr : r ∈ Reps then
          WithLp.toLp p fun j =>
            if j ∈ B_blk r then ((M r : ℝ) : 𝕂)⁻¹ * β j (yOf r (hReps_sub hr)) else 0
        else 0
      have hv_supp : ∀ r ∈ Reps, ∀ i : Fin n, i ∉ A_blk r → vVec r i = 0 := by
        intro r hr i hi
        dsimp only [vVec]; simp only [hr, ↓reduceDIte, PiLp.toLp_apply, hi, ↓reduceIte]
      have hw_supp : ∀ r ∈ Reps, ∀ j : Fin n, j ∉ B_blk r → wVec r j = 0 := by
        intro r hr j hj
        dsimp only [wVec]; simp only [hr, ↓reduceDIte, PiLp.toLp_apply, hj, ↓reduceIte]
      have hv_norm : ∀ r ∈ Reps, ‖vVec r‖ = 1 := by
        intro r hr
        refine Real.rpow_left_injOn hpr_pos.ne' (norm_nonneg _) zero_le_one ?_
        dsimp only
        rw [Real.one_rpow, piLp_norm_rpow_eq_sum hpr_pos]
        have hsum : ∑ i : Fin n, ‖vVec r i‖ ^ p.toReal =
            ∑ i ∈ A_blk r, (M r)⁻¹ ^ p.toReal * ‖α i (yOf r (hReps_sub hr))‖ ^ p.toReal := by
          rw [← Finset.sum_subset (Finset.subset_univ (A_blk r)) (fun i _ hi => by
            rw [hv_supp r hr i hi, norm_zero, Real.zero_rpow hpr_pos.ne'])]
          refine Finset.sum_congr rfl fun i hi => ?_
          dsimp only [vVec]
          simp only [hr, ↓reduceDIte, PiLp.toLp_apply, hi, ↓reduceIte]; rw [ norm_mul, norm_inv, RCLike.norm_ofReal,
            abs_of_pos (hM_pos r hr), Real.mul_rpow (inv_nonneg.mpr (hM_pos r hr).le) (norm_nonneg _)]
        rw [hsum, ← Finset.mul_sum]
        have hMp : (M r) ^ p.toReal = ∑ i ∈ A_blk r, ‖α i (yOf r (hReps_sub hr))‖ ^ p.toReal := by
          dsimp only [M]; simp only [hr, ↓reduceDIte]; rw [ ← Real.rpow_mul (hmass_pos r hr).le,
            one_div_mul_cancel hpr_pos.ne', Real.rpow_one]
        rw [Real.inv_rpow (hM_pos r hr).le, hMp, inv_mul_cancel₀ (hmass_pos r hr).ne']
      have hw_norm : ∀ r ∈ Reps, ‖wVec r‖ = 1 := by
        intro r hr
        refine Real.rpow_left_injOn hpr_pos.ne' (norm_nonneg _) zero_le_one ?_
        dsimp only
        rw [Real.one_rpow, piLp_norm_rpow_eq_sum hpr_pos]
        have hsum : ∑ j : Fin n, ‖wVec r j‖ ^ p.toReal =
            ∑ j ∈ B_blk r, (M r)⁻¹ ^ p.toReal * ‖β j (yOf r (hReps_sub hr))‖ ^ p.toReal := by
          rw [← Finset.sum_subset (Finset.subset_univ (B_blk r)) (fun j _ hj => by
            rw [hw_supp r hr j hj, norm_zero, Real.zero_rpow hpr_pos.ne'])]
          refine Finset.sum_congr rfl fun j hj => ?_
          dsimp only [wVec]
          simp only [hr, ↓reduceDIte, PiLp.toLp_apply, hj, ↓reduceIte]; rw [ norm_mul, norm_inv, RCLike.norm_ofReal,
            abs_of_pos (hM_pos r hr), Real.mul_rpow (inv_nonneg.mpr (hM_pos r hr).le) (norm_nonneg _)]
        rw [hsum, ← Finset.mul_sum, ← hmass_eq r hr]
        have hMp : (M r) ^ p.toReal = ∑ i ∈ A_blk r, ‖α i (yOf r (hReps_sub hr))‖ ^ p.toReal := by
          dsimp only [M]; simp only [hr, ↓reduceDIte]; rw [ ← Real.rpow_mul (hmass_pos r hr).le,
            one_div_mul_cancel hpr_pos.ne', Real.rpow_one]
        rw [Real.inv_rpow (hM_pos r hr).le, hMp, inv_mul_cancel₀ (hmass_pos r hr).ne']
      -- Choose representative b_r ∈ B_blk r for each r ∈ Reps
      let bRep : Fin n → Fin n := fun r =>
        if hr : r ∈ Reps then (B_blk r).min' (hB_ne r hr) else r
      have hbRep_mem : ∀ r ∈ Reps, bRep r ∈ B_blk r := fun r hr => by
        dsimp only [bRep]; simp only [hr, ↓reduceDIte]; exact Finset.min'_mem _ _
      have hbRep_inj : Set.InjOn bRep (Reps : Set (Fin n)) := by
        intro r₁ hr₁ r₂ hr₂ heq
        by_contra hne
        exact Finset.disjoint_left.mp (hReps_disj_B r₁ hr₁ r₂ hr₂ hne)
          (hbRep_mem r₁ hr₁) (heq ▸ hbRep_mem r₂ hr₂)
      -- Build block-diagonal automorphisms G_A and G_B
      obtain ⟨GA, hGA_map, hGA_norm⟩ := exists_blockDirectSum_transport hptop Reps A_blk
        hReps_disj_A id (fun r hr => hself_A r (hReps_sub hr)) vVec hv_supp hv_norm
      obtain ⟨GB, hGB_map, hGB_norm⟩ := exists_blockDirectSum_transport hptop Reps B_blk
        hReps_disj_B bRep hbRep_mem wVec hw_supp hw_norm
      -- Extend r ↦ bRep r on Reps to a permutation π of Fin n
      let imgB : Finset (Fin n) := Reps.image bRep
      have hcard_eq : Fintype.card { i : Fin n // i ∉ Reps } = Fintype.card { j : Fin n // j ∉ imgB } := by
        have hcard_img : imgB.card = Reps.card := Finset.card_image_of_injOn hbRep_inj
        simp only [Fintype.card_subtype_compl, Fintype.card_coe, hcard_img]
      let eCompl : { i : Fin n // i ∉ Reps } ≃ { j : Fin n // j ∉ imgB } :=
        Fintype.equivOfCardEq hcard_eq
      let eReps : { r : Fin n // r ∈ Reps } ≃ { j : Fin n // j ∈ imgB } :=
        Equiv.ofBijective
          (fun r => ⟨bRep r.1, Finset.mem_image_of_mem bRep r.2⟩)
          ⟨fun r₁ r₂ h => Subtype.ext (hbRep_inj r₁.2 r₂.2 (congrArg Subtype.val h)),
           fun ⟨j, hj⟩ => by
             rcases Finset.mem_image.mp hj with ⟨r, hr, rfl⟩
             exact ⟨⟨r, hr⟩, rfl⟩⟩
      let π : Equiv.Perm (Fin n) :=
        ((Equiv.sumCompl (· ∈ Reps)).symm.trans
          ((Equiv.sumCongr eReps eCompl).trans (Equiv.sumCompl (· ∈ imgB))))
      have hπ_rep : ∀ r ∈ Reps, π r = bRep r := by
        intro r hr
        dsimp only [π, Equiv.trans_apply]
        have h1 : (Equiv.sumCompl (· ∈ Reps)).symm r = Sum.inl ⟨r, hr⟩ := by
          apply (Equiv.sumCompl (· ∈ Reps)).injective
          simp
        rw [h1]
        rfl
      -- Isometric coordinate permutation P_π : e_i ↦ e_{π i}
      let Pπ : LpSpace 𝕂 p n ≃ₗᵢ[𝕂] LpSpace 𝕂 p n :=
        { toFun := fun x => WithLp.toLp p (fun j => x (π.symm j))
          invFun := fun y => WithLp.toLp p (fun i => y (π i))
          left_inv := fun x => by ext i; simp
          right_inv := fun y => by ext j; simp
          map_add' := fun x y => by ext j; rfl
          map_smul' := fun c x => by ext j; rfl
          norm_map' := fun x => by
            refine Real.rpow_left_injOn hpr_pos.ne' (norm_nonneg _) (norm_nonneg _) ?_
            change ‖WithLp.toLp p (fun j => x (π.symm j))‖ ^ p.toReal = ‖x‖ ^ p.toReal
            rw [piLp_norm_rpow_eq_sum hpr_pos, piLp_norm_rpow_eq_sum hpr_pos]
            exact Fintype.sum_equiv π.symm _ _ fun j => rfl }
      have hPπ_single : ∀ i : Fin n,
          Pπ (WithLp.toLp p (Pi.single i (1 : 𝕂))) = WithLp.toLp p (Pi.single (π i) (1 : 𝕂)) := by
        intro i
        ext j
        change (Pi.single (M := fun _ : Fin n => 𝕂) i (1 : 𝕂)) (π.symm j) = (Pi.single (M := fun _ : Fin n => 𝕂) (π i) (1 : 𝕂)) j
        by_cases hj : j = π i
        · subst hj; simp
        · have hne : π.symm j ≠ i := fun h => hj (by rw [← h, Equiv.apply_symm_apply])
          rw [Pi.single_eq_of_ne hne, Pi.single_eq_of_ne hj]
      -- Assemble T = GB ∘ Pπ ∘ GA⁻¹
      let T : LpSpace 𝕂 p n ≃L[𝕂] LpSpace 𝕂 p n :=
        (GA.symm.trans Pπ.toContinuousLinearEquiv).trans GB
      -- Express any x ∈ E as ∑_{r ∈ Reps} (M r * α r x) • vVec r, and u x with wVec r
      have hx_decomp : ∀ x : E,
          (x : LpSpace 𝕂 p n) = ∑ r ∈ Reps, (((M r : ℝ) : 𝕂) * α r x) • vVec r := by
        intro x
        ext i
        rw [piLp_sum_apply]
        by_cases hi : i ∈ NZ_A
        · have hi' := hNZ_A_cover ▸ hi
          rcases Finset.mem_biUnion.mp hi' with ⟨r, hr, hi_blk⟩
          rw [Finset.sum_eq_single r]
          · rcases Finset.mem_filter.mp hi_blk with ⟨_, c, hc⟩
            have hαi : α i x = α i (yOf r (hReps_sub hr)) * α r x := by
              rw [hc]
              simp [hyOf r (hReps_sub hr)]
            have hMne : ((M r : ℝ) : 𝕂) ≠ 0 :=
              RCLike.ofReal_ne_zero.mpr (hM_pos r hr).ne'
            rw [PiLp.smul_apply, smul_eq_mul]
            dsimp only [vVec]
            simp only [hr, ↓reduceDIte, PiLp.toLp_apply, hi_blk, ↓reduceIte]
            calc (x : LpSpace 𝕂 p n) i = α i x := rfl
              _ = α i (yOf r (hReps_sub hr)) * α r x := hαi
              _ = (((M r : ℝ) : 𝕂) * α r x) *
                    (((M r : ℝ) : 𝕂)⁻¹ * α i (yOf r (hReps_sub hr))) := by
                  field_simp [hMne]
          · intro r' hr' hne
            have hnot : i ∉ A_blk r' := fun h =>
              Finset.disjoint_left.mp (hReps_disj_A r hr r' hr' hne.symm) hi_blk h
            rw [PiLp.smul_apply, hv_supp r' hr' i hnot, smul_zero]
          · intro hnot; exact absurd hr hnot
        · have hα0 : α i = 0 := by
            by_contra hne
            exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
          have hzero : (x : LpSpace 𝕂 p n) i = 0 := by
            change α i x = 0; rw [hα0]; rfl
          rw [hzero]
          symm
          refine Finset.sum_eq_zero fun r hr => ?_
          have hnot : i ∉ A_blk r := fun h => hi ((Finset.mem_filter.mp h).1)
          rw [PiLp.smul_apply, hv_supp r hr i hnot, smul_zero]
      have hux_decomp : ∀ x : E,
          (u x : LpSpace 𝕂 p n) = ∑ r ∈ Reps, (((M r : ℝ) : 𝕂) * α r x) • wVec r := by
        intro x
        ext j
        rw [piLp_sum_apply]
        by_cases hj : j ∈ NZ_B
        · have hj' := hNZ_B_cover ▸ hj
          rcases Finset.mem_biUnion.mp hj' with ⟨r, hr, hj_blk⟩
          rw [Finset.sum_eq_single r]
          · rcases Finset.mem_filter.mp hj_blk with ⟨_, c, hc⟩
            have hβj : β j x = β j (yOf r (hReps_sub hr)) * α r x := by
              rw [hc]
              simp [hyOf r (hReps_sub hr)]
            have hMne : ((M r : ℝ) : 𝕂) ≠ 0 :=
              RCLike.ofReal_ne_zero.mpr (hM_pos r hr).ne'
            rw [PiLp.smul_apply, smul_eq_mul]
            dsimp only [wVec]
            simp only [hr, ↓reduceDIte, PiLp.toLp_apply, hj_blk, ↓reduceIte]
            calc (u x : LpSpace 𝕂 p n) j = β j x := rfl
              _ = β j (yOf r (hReps_sub hr)) * α r x := hβj
              _ = (((M r : ℝ) : 𝕂) * α r x) *
                    (((M r : ℝ) : 𝕂)⁻¹ * β j (yOf r (hReps_sub hr))) := by
                  field_simp [hMne]
          · intro r' hr' hne
            have hnot : j ∉ B_blk r' := fun h =>
              Finset.disjoint_left.mp (hReps_disj_B r hr r' hr' hne.symm) hj_blk h
            rw [PiLp.smul_apply, hw_supp r' hr' j hnot, smul_zero]
          · intro hnot; exact absurd hr hnot
        · have hβ0 : β j = 0 := by
            by_contra hne
            exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
          have hzero : (u x : LpSpace 𝕂 p n) j = 0 := by
            change β j x = 0; rw [hβ0]; rfl
          rw [hzero]
          symm
          refine Finset.sum_eq_zero fun r hr => ?_
          have hnot : j ∉ B_blk r := fun h => hj ((Finset.mem_filter.mp h).1)
          rw [PiLp.smul_apply, hw_supp r hr j hnot, smul_zero]
      refine ⟨T, ?_, ?_⟩
      · intro x
        rw [hx_decomp x, hux_decomp x, map_sum]
        refine Finset.sum_congr rfl fun r hr => ?_
        rw [map_smul]
        congr 1
        dsimp only [T, ContinuousLinearEquiv.trans_apply]
        have h1 : GA.symm (vVec r) = WithLp.toLp p (Pi.single r (1 : 𝕂)) := by
          rw [← hGA_map r hr, ContinuousLinearEquiv.symm_apply_apply]; rfl
        rw [h1]
        change GB (Pπ (WithLp.toLp p (Pi.single r (1 : 𝕂)))) = wVec r
        rw [hPπ_single r, hπ_rep r hr, hGB_map r hr]
      · have hsq18 : ((3 * Real.sqrt 2) ^ (lpExponentGap p)) *
            ((3 * Real.sqrt 2) ^ (lpExponentGap p)) = (18 : ℝ) ^ (lpExponentGap p) := by
          rw [← Real.mul_rpow (by positivity) (by positivity)]
          congr 1
          have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
          nlinarith
        have hP_le : ‖Pπ.toContinuousLinearEquiv.toContinuousLinearMap‖ ≤ 1 :=
          ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by simp [Pπ.norm_map]
        have hPsym_le : ‖Pπ.toContinuousLinearEquiv.symm.toContinuousLinearMap‖ ≤ 1 :=
          ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by simp [Pπ.symm.norm_map]
        refine max_le ?_ ?_
        · have hcomp : T.toContinuousLinearMap =
              GB.toContinuousLinearMap.comp
                (Pπ.toContinuousLinearEquiv.toContinuousLinearMap.comp
                  GA.symm.toContinuousLinearMap) := rfl
          rw [hcomp]
          calc ‖GB.toContinuousLinearMap.comp
                  (Pπ.toContinuousLinearEquiv.toContinuousLinearMap.comp
                    GA.symm.toContinuousLinearMap)‖
              ≤ ‖GB.toContinuousLinearMap‖ *
                  ‖Pπ.toContinuousLinearEquiv.toContinuousLinearMap.comp
                    GA.symm.toContinuousLinearMap‖ := ContinuousLinearMap.opNorm_comp_le _ _
            _ ≤ ‖GB.toContinuousLinearMap‖ *
                  (‖Pπ.toContinuousLinearEquiv.toContinuousLinearMap‖ *
                    ‖GA.symm.toContinuousLinearMap‖) :=
                mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
            _ ≤ ((3 * Real.sqrt 2) ^ (lpExponentGap p)) *
                  (1 * ((3 * Real.sqrt 2) ^ (lpExponentGap p))) := by
                refine mul_le_mul (le_trans (le_max_left _ _) hGB_norm)
                  (mul_le_mul hP_le (le_trans (le_max_right _ _) hGA_norm)
                    (norm_nonneg _) zero_le_one)
                  (by positivity) (by positivity)
            _ = (18 : ℝ) ^ (lpExponentGap p) := by rw [one_mul, hsq18]
        · have hcomp : T.symm.toContinuousLinearMap =
              GA.toContinuousLinearMap.comp
                (Pπ.toContinuousLinearEquiv.symm.toContinuousLinearMap.comp
                  GB.symm.toContinuousLinearMap) := rfl
          rw [hcomp]
          calc ‖GA.toContinuousLinearMap.comp
                  (Pπ.toContinuousLinearEquiv.symm.toContinuousLinearMap.comp
                    GB.symm.toContinuousLinearMap)‖
              ≤ ‖GA.toContinuousLinearMap‖ *
                  ‖Pπ.toContinuousLinearEquiv.symm.toContinuousLinearMap.comp
                    GB.symm.toContinuousLinearMap‖ := ContinuousLinearMap.opNorm_comp_le _ _
            _ ≤ ‖GA.toContinuousLinearMap‖ *
                  (‖Pπ.toContinuousLinearEquiv.symm.toContinuousLinearMap‖ *
                    ‖GB.symm.toContinuousLinearMap‖) :=
                mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
            _ ≤ ((3 * Real.sqrt 2) ^ (lpExponentGap p)) *
                  (1 * ((3 * Real.sqrt 2) ^ (lpExponentGap p))) := by
                refine mul_le_mul (le_trans (le_max_left _ _) hGA_norm)
                  (mul_le_mul hPsym_le (le_trans (le_max_right _ _) hGB_norm)
                    (norm_nonneg _) zero_le_one)
                  (by positivity) (by positivity)
            _ = (18 : ℝ) ^ (lpExponentGap p) := by rw [one_mul, hsq18]

end SubspaceExtension

section Problem51Counterexample

/-- Coordinate deletion gives a norm-1 projection onto a hyperplane in `ℓ_p^n` (`n ≥ 2`). -/
private lemma hasNormOneHyperplaneProjection_lpSpace {𝕂 : Type*} [RCLike 𝕂]
    {p : ℝ≥0∞} [hp : Fact (1 ≤ p)] (hptop : p ≠ ∞) {n : ℕ} (hn : 2 ≤ n) :
    HasNormOneHyperplaneProjection 𝕂 (LpSpace 𝕂 p n) := by
  classical
  have hp0 : p ≠ 0 := by intro h0; have := hp.out; rw [h0] at this; norm_num at this
  have hpr_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hptop
  let coord0 : LpSpace 𝕂 p n →ₗ[𝕂] 𝕂 :=
    { toFun := fun x => x ⟨0, by omega⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let H : Submodule 𝕂 (LpSpace 𝕂 p n) := LinearMap.ker coord0
  have hsurj : Function.Surjective coord0 := fun c =>
    ⟨WithLp.toLp p (Pi.single ⟨0, by omega⟩ c), by
      change (Pi.single (M := fun _ : Fin n => 𝕂) ⟨0, by omega⟩ c) ⟨0, by omega⟩ = c
      simp⟩
  have hfinH : Module.finrank 𝕂 (LpSpace 𝕂 p n ⧸ H) = 1 := by
    rw [LinearEquiv.finrank_eq (coord0.quotKerEquivOfSurjective hsurj), Module.finrank_self]
  let P_lin : LpSpace 𝕂 p n →ₗ[𝕂] LpSpace 𝕂 p n :=
    { toFun := fun x => WithLp.toLp p (fun i => if i.1 = 0 then 0 else x i)
      map_add' := fun x y => by ext i; by_cases h : i.1 = 0 <;> simp [h]
      map_smul' := fun c x => by ext i; by_cases h : i.1 = 0 <;> simp [h] }
  let P : LpSpace 𝕂 p n →L[𝕂] LpSpace 𝕂 p n := P_lin.toContinuousLinearMap
  refine ⟨H, P, hfinH, ?_, ?_, ?_⟩
  · ext x i
    change (if i.1 = 0 then (0 : 𝕂) else (if i.1 = 0 then (0 : 𝕂) else x i)) =
      (if i.1 = 0 then (0 : 𝕂) else x i)
    by_cases h : i.1 = 0 <;> simp [h]
  · ext y
    simp only [LinearMap.mem_range, ContinuousLinearMap.coe_coe]
    constructor
    · rintro ⟨x, rfl⟩
      change (if (0 : ℕ) = 0 then (0 : 𝕂) else x ⟨0, by omega⟩) = 0
      simp
    · intro hy
      refine ⟨y, ?_⟩
      ext i
      change (if i.1 = 0 then (0 : 𝕂) else y i) = y i
      by_cases h : i.1 = 0
      · simp only [h, ↓reduceIte]
        have hi : i = ⟨0, by omega⟩ := Fin.ext h
        rw [hi]
        exact (hy : y ⟨0, by omega⟩ = 0).symm
      · simp only [h, ↓reduceIte]
  · refine le_antisymm ?_ ?_
    · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
      rw [one_mul]
      refine (Real.rpow_le_rpow_iff (norm_nonneg _) (norm_nonneg _) hpr_pos).mp ?_
      rw [piLp_norm_rpow_eq_sum hpr_pos, piLp_norm_rpow_eq_sum hpr_pos]
      refine Finset.sum_le_sum fun i _ => ?_
      change ‖if i.1 = 0 then (0 : 𝕂) else x i‖ ^ p.toReal ≤ ‖x i‖ ^ p.toReal
      by_cases h : i.1 = 0
      · simp only [h, ↓reduceIte, norm_zero, Real.zero_rpow hpr_pos.ne']
        positivity
      · simp only [h, ↓reduceIte, le_rfl]
    · let e1 : LpSpace 𝕂 p n := WithLp.toLp p (Pi.single ⟨1, by omega⟩ (1 : 𝕂))
      have he1_norm : ‖e1‖ = 1 := by
        refine Real.rpow_left_injOn hpr_pos.ne' (norm_nonneg _) zero_le_one ?_
        dsimp only
        rw [Real.one_rpow, piLp_norm_rpow_eq_sum hpr_pos]
        rw [Finset.sum_eq_single ⟨1, by omega⟩]
        · simp [e1]
        · intro i _ hne
          change ‖Pi.single (M := fun _ : Fin n => 𝕂) ⟨1, by omega⟩ (1 : 𝕂) i‖ ^ p.toReal = 0
          rw [Pi.single_eq_of_ne hne, norm_zero, Real.zero_rpow hpr_pos.ne']
        · intro h; exact absurd (Finset.mem_univ _) h
      have hPe1 : P e1 = e1 := by
        ext i
        change (if i.1 = 0 then (0 : 𝕂) else e1 i) = e1 i
        by_cases h : i.1 = 0
        · simp only [h, ↓reduceIte]
          have hne : i ≠ ⟨1, by omega⟩ := fun heq => by rw [heq] at h; exact Nat.one_ne_zero h
          change (0 : 𝕂) = Pi.single (M := fun _ : Fin n => 𝕂) ⟨1, by omega⟩ (1 : 𝕂) i
          rw [Pi.single_eq_of_ne hne]
        · simp only [h, ↓reduceIte]
      have hle := P.le_opNorm e1
      rw [hPe1, he1_norm, mul_one] at hle
      exact hle

/-- Helper to transport `banachMazurDist` across equal finite dimensions. -/
private lemma banachMazurDist_congr_fin' {𝕂 : Type*} [RCLike 𝕂] {X : Type*}
    [NormedAddCommGroup X] [NormedSpace 𝕂 X] {n m : ℕ} (h : n = m) :
    banachMazurDist 𝕂 X (EuclideanSpace 𝕂 (Fin n)) =
      banachMazurDist 𝕂 X (EuclideanSpace 𝕂 (Fin m)) := by
  subst h; rfl

/-- **Corollary (negative answer to Problem 5.1 under `δ`-asymptotic transitivity)**:
for every `δ > 0` and `M : ℝ`, over `𝕂 ∈ {ℝ, ℂ}`, there is `X = ℓ_{p_k}^{n_k}` with
`p_k = 2k/(k-1)` and `n_k = 2^{2k^2}` that is `δ`-asymptotically transitive, has a norm-1
hyperplane projection, and has `(1 + δ)`-extension of all subspace isometries, yet
`d_BM(X, ℓ_2^{dim X}) = 2^k > M`. -/
public theorem problem51_asymptotic_transitivity_counterexample_proof :
    Claim.problem51_asymptotic_transitivity_counterexample := by
  intro 𝕂 _ δ M hδ
  -- Choose integer k ≥ 4 large enough that 18^(1/k) ≤ 1 + δ and M < 2^k
  let k : ℕ := max 4 (max (Nat.ceil (17 / δ)) (Nat.ceil (max M 0) + 1))
  have hk4 : 4 ≤ k := le_max_left _ _
  have hk_δ : (17 / δ : ℝ) ≤ (k : ℝ) := by
    have h1 : Nat.ceil (17 / δ) ≤ k := le_trans (le_max_left _ _) (le_max_right _ _)
    exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
  have hk_M : M < (k : ℝ) := by
    have h1 : Nat.ceil (max M 0) + 1 ≤ k := le_trans (le_max_right _ _) (le_max_right _ _)
    have h2 : max M 0 ≤ (Nat.ceil (max M 0) : ℝ) := Nat.le_ceil _
    have h3 : (Nat.ceil (max M 0) : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast h1
    linarith [le_max_left M 0]
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have h18_le : (18 : ℝ) ^ (1 / (k : ℝ)) ≤ 1 + δ := by
    have hbern : 1 + (k : ℝ) * δ ≤ (1 + δ) ^ k := by
      simpa [mul_comm] using one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ δ) k
    have hkδ : 17 ≤ (k : ℝ) * δ := (div_le_iff₀ hδ).mp hk_δ
    have h18_pow : (18 : ℝ) ≤ (1 + δ) ^ k := by linarith
    calc (18 : ℝ) ^ (1 / (k : ℝ))
        ≤ ((1 + δ) ^ k) ^ (1 / (k : ℝ)) :=
          Real.rpow_le_rpow (by norm_num) h18_pow (by positivity)
      _ = (1 + δ) ^ ((k : ℝ) * (1 / (k : ℝ))) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
      _ = 1 + δ := by rw [mul_one_div_cancel hk_pos.ne', Real.rpow_one]
  have h2k_gt : M < (2 : ℝ) ^ k := by
    have hlt : k < 2 ^ k := Nat.lt_two_pow_self
    have hltR : (k : ℝ) < (2 : ℝ) ^ k := by exact_mod_cast hlt
    linarith
  -- Set q = 2k / (k - 1) ∈ (2, 4) and p = ENNReal.ofReal q
  let q : ℝ := (2 * (k : ℝ)) / ((k : ℝ) - 1)
  have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk4
    linarith
  have hq_gt2 : 2 < q := by
    dsimp only [q]; rw [lt_div_iff₀ hk1_pos]; linarith
  have hq_lt4 : q < 4 := by
    dsimp only [q]; rw [div_lt_iff₀ hk1_pos]
    have : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk4
    linarith
  let p : ℝ≥0∞ := ENNReal.ofReal q
  have hptop : p ≠ ∞ := ENNReal.ofReal_ne_top
  have hp_toReal : p.toReal = q := ENNReal.toReal_ofReal (by linarith)
  have hp1 : Fact (1 ≤ p) := ⟨by
    change (1 : ℝ≥0∞) ≤ ENNReal.ofReal q
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by linarith)⟩
  have hnot_even : ∀ m : ℕ, 2 ≤ m → p ≠ ((2 * m : ℕ) : ℝ≥0∞) := by
    intro m hm heq
    have htr := congrArg ENNReal.toReal heq
    rw [hp_toReal] at htr
    rw [ENNReal.toReal_natCast] at htr
    push_cast at htr
    have hmR : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  have hgap : lpExponentGap p = 1 / (k : ℝ) := by
    simp only [lpExponentGap, hptop, ↓reduceIte, hp_toReal]
    have h1 : 1 - 2 / q = 1 / (k : ℝ) := by
      dsimp only [q]
      field_simp [hk_pos.ne', hk1_pos.ne']
      ring
    rw [h1, abs_of_pos (by positivity)]
  let n : ℕ := 2 ^ (2 * k ^ 2)
  have hn2 : 2 ≤ n := by
    have hexp : 1 ≤ 2 * k ^ 2 := by nlinarith
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (2 * k ^ 2) := Nat.pow_le_pow_right (by norm_num) hexp
  have hn1 : 1 ≤ n := by omega
  have : Nontrivial (LpSpace 𝕂 p n) := by
    refine ⟨⟨WithLp.toLp p (Pi.single ⟨0, by omega⟩ (1 : 𝕂)), 0, fun h => ?_⟩⟩
    have h0 := congrArg (fun f : LpSpace 𝕂 p n => f ⟨0, by omega⟩) h
    simp at h0
  refine ⟨LpSpace 𝕂 p n, inferInstance, inferInstance, inferInstance, inferInstance, ?_, ?_, ?_, ?_⟩
  · -- IsAsymptoticallyTransitive 𝕂 (LpSpace 𝕂 p n) δ
    intro x hx y hy
    obtain ⟨T, hTx, hTnorm⟩ := lpSpace_unitVector_transport_proof 𝕂 p hptop n x y hx hy
    rw [hgap] at hTnorm
    exact ⟨T, hTx, hTnorm.trans h18_le⟩
  · -- HasNormOneHyperplaneProjection 𝕂 (LpSpace 𝕂 p n)
    exact hasNormOneHyperplaneProjection_lpSpace hptop hn2
  · -- HasSubspaceIsometryExtensionBound 𝕂 (LpSpace 𝕂 p n) (1 + δ)
    intro E F u
    obtain ⟨T, hText, hTnorm⟩ :=
      lpSpace_subspace_isometry_extension_nonEven_proof 𝕂 p hptop hnot_even n E F u
    rw [hgap] at hTnorm
    exact ⟨T, hText, hTnorm.trans h18_le⟩
  · -- M < d_BM(LpSpace 𝕂 p n, EuclideanSpace 𝕂 (Fin (finrank)))
    have hfin : Module.finrank 𝕂 (LpSpace 𝕂 p n) = n := by
      rw [LinearEquiv.finrank_eq (WithLp.linearEquiv p 𝕂 (Fin n → 𝕂))]
      simp
    rw [banachMazurDist_congr_fin' hfin, banachMazurDist_lpSpace_eq (𝕂 := 𝕂) (p := p) hn1, hgap]
    have hpow : ((n : ℝ) : ℝ) ^ ((1 / (k : ℝ)) / 2) = (2 : ℝ) ^ k := by
      have hn_cast : (n : ℝ) = (2 : ℝ) ^ (2 * k ^ 2 : ℕ) := by
        dsimp only [n]; push_cast; rfl
      rw [hn_cast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      have hexp : ((2 * k ^ 2 : ℕ) : ℝ) * (1 / (k : ℝ) / 2) = (k : ℝ) := by
        push_cast; field_simp [hk_pos.ne']
      rw [hexp, Real.rpow_natCast]
    rw [hpow]
    exact h2k_gt

end Problem51Counterexample

end TruthMines.Results.FiniteDimensionalRotationStability
