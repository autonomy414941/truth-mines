module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import TruthMines.Core.NumberTheory.Campana.EllipseSieve

/-!
# Dyadic label summation, two-scale height comparison, and power-saving asymptotics

Shared analytic summation machinery across coefficient-triple strata (`Form`) in Campana
orbifold point counting:
* Cubic bound `labels_bound` on coefficient triples of weight `a * b * c ≤ T`, and greedy
  finite-set dyadic tail summation `dyadic`;
* Two-scale height comparison `Comparison` (`block`, `weight`, `weighted_block`,
  `weighted_small`, `Comparison.finite`) combining a small-label asymptotic and a large-label
  `abc` tail;
* Radius-exponent rescaling `power_scale`, fiberwise `HasSum` decomposition
  `fiberwise_hasSum`, and power-saving asymptotic limit `limit_of_saving`.
-/

open Filter Finset Real Topology

@[expose] public noncomputable section

namespace TruthMines.Core.NumberTheory.Campana

/-! ## Cubic label count and dyadic interval summation -/

lemma labels_bound {S : Finset Form} {T : ℝ} (hT : 1 ≤ T)
    (hS : ∀ f ∈ S, (f.weight : ℝ) ≤ T) :
    (#S : ℝ) ≤ T ^ 3 := by
  let t := Icc 1 ⌊T⌋₊
  have he : #S ≤ #(t ×ˢ t ×ˢ t) := by
    apply card_le_card_of_injOn (fun f => (f.a, f.b, f.c))
    · intro f hf
      have hw := Nat.le_floor (hS f hf)
      obtain ⟨ha, hb, hc⟩ := f.weight_dvd
      exact mem_product.mpr
        ⟨mem_Icc.mpr ⟨f.ha, (Nat.le_of_dvd f.weight_pos ha).trans hw⟩,
          mem_product.mpr
            ⟨mem_Icc.mpr ⟨f.hb, (Nat.le_of_dvd f.weight_pos hb).trans hw⟩,
              mem_Icc.mpr ⟨f.hc, (Nat.le_of_dvd f.weight_pos hc).trans hw⟩⟩⟩
    · intro f _ g _ he
      simp only [Prod.mk.injEq] at he
      exact Form.ext he.1 he.2.1 he.2.2
  simp only [card_product, t, Nat.card_Icc, Nat.add_sub_cancel] at he
  have he' : #S ≤ ⌊T⌋₊ ^ 3 := he.trans_eq (by ring)
  refine le_trans (Nat.cast_le.mpr he') ?_
  rw [Nat.cast_pow]
  gcongr
  exact Nat.floor_le (zero_le_one.trans hT)

theorem dyadic {T C e : ℝ} (hT : 1 ≤ T) (hC : 0 ≤ C) (he : e < 0)
    (m : Form → ℝ)
    (hh : ∀ D : ℝ, T ≤ D → ∀ S : Finset Form,
      (∀ f ∈ S, D ≤ f.weight ∧ (f.weight : ℝ) ≤ 2 * D) →
        ∑ f ∈ S, m f ≤ C * D ^ e)
    (S : Finset Form) (hS : ∀ f ∈ S, T ≤ f.weight) :
    ∑ f ∈ S, m f ≤ C / (1 - 2 ^ e) * T ^ e := by
  have hp := sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ) < 2) he)
  let A := C / (1 - 2 ^ e)
  have hA : 0 ≤ A := by unfold A; positivity
  have hA' : C + A * 2 ^ e = A := by
    unfold A
    field_simp
    ring
  suffices hh' : ∀ R : ℝ, T ≤ R → (∀ f ∈ S, R ≤ f.weight) → ∑ f ∈ S, m f ≤ A * R ^ e from
    hh' T le_rfl hS
  clear hS
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro R hR hS
    have hr := zero_lt_one.trans_le (hT.trans hR)
    rcases S.eq_empty_or_nonempty with rfl | hs
    · rw [sum_empty]
      positivity
    obtain ⟨f, hf, hmin⟩ := S.exists_min_image (fun f => (f.weight : ℝ)) hs
    let D : ℝ := f.weight
    have hD : R ≤ D := hS f hf
    have hd := hr.trans_le hD
    let P (g : Form) := (g.weight : ℝ) ≤ 2 * D
    have h₁ := hh D (hR.trans hD) (S.filter P)
      (fun g hg => ⟨hmin g (mem_filter.mp hg).1, (mem_filter.mp hg).2⟩)
    have hsub : S.filter (fun g => ¬ P g) ⊂ S := by
      refine ⟨filter_subset _ _, fun h => ?_⟩
      exact (mem_filter.mp (h hf)).2 (show D ≤ 2 * D by linarith)
    have h₂ := ih _ hsub (2 * D) (hR.trans (hD.trans (by linarith)))
      (fun g hg => le_of_not_ge (mem_filter.mp hg).2)
    rw [← sum_filter_add_sum_filter_not S P m]
    refine (add_le_add h₁ h₂).trans ?_
    rw [Real.mul_rpow (by norm_num) hd.le, ← mul_assoc, ← add_mul, hA']
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hr hD he.le) hA

/-! ## Two-scale height comparison and weighted total variation -/

/-- Two-scale error data comparing normalized stratum counts `m T f` against asymptotic
coefficients `a f` via a small-weight `O(1 / T)` bound and a large-weight `O(T^η / D^τ)` tail. -/
structure Comparison (m : ℝ → Form → ℝ) (a : Form → ℝ) (L C η τ : ℝ) : Prop where
  pos : ∀ T f, 0 ≤ m T f
  main : ∀ f, 0 ≤ a f
  hL : 0 < L
  hC : 0 < C
  hη : 0 < η
  hτ : τ ≤ 1
  small : ∀ {T : ℝ} {S : Finset Form}, 1 ≤ T → (∀ f ∈ S, (f.weight : ℝ) ≤ T) →
    ∑ f ∈ S, |m T f - a f| ≤ L / T
  large : ∀ T D : ℝ, 1 ≤ T → 1 ≤ D → ∀ S : Finset Form, (∀ f ∈ S, D ≤ f.weight) →
    ∑ f ∈ S, m T f ≤ C * T ^ η / D ^ τ

namespace Comparison

variable {m : ℝ → Form → ℝ} {a : Form → ℝ} {L C T D σ η τ : ℝ} {S : Finset Form}
  (h : Comparison m a L C η τ)

include h

lemma block (hT : 1 ≤ T) (hD : T ≤ D)
    (hS : ∀ f ∈ S, D ≤ f.weight ∧ (f.weight : ℝ) ≤ 2 * D) :
    ∑ f ∈ S, |m T f - a f| ≤ (2 * C + L) * (2 * D) ^ η / D ^ τ := by
  have hd := hT.trans hD
  have ht : 1 ≤ 2 * D := by linarith
  have hu : D ^ τ ≤ 2 * D :=
    (Real.rpow_le_rpow_of_exponent_le hd h.hτ).trans (by rw [Real.rpow_one]; linarith)
  have he := le_mul_of_one_le_right h.hL.le (Real.one_le_rpow ht h.hη.le)
  have hp := h.hC
  have hη := h.hη
  have hd' := zero_lt_one.trans_le hd
  have hl (f) (hf : f ∈ S) := (hS f hf).1
  have h₁ : ∑ f ∈ S, m T f ≤ C * (2 * D) ^ η / D ^ τ :=
    (h.large T D hT hd S hl).trans (by gcongr; linarith)
  have h₂ := h.large (2 * D) D ht hd S hl
  have h₃ : ∑ f ∈ S, |m (2 * D) f - a f| ≤ L * (2 * D) ^ η / D ^ τ := by
    refine (h.small ht (fun f hf => (hS f hf).2)).trans ?_
    have hL := h.hL
    gcongr
  have hh : ∑ f ∈ S, |m T f - a f| ≤
      ∑ f ∈ S, (m T f + m (2 * D) f + |m (2 * D) f - a f|) := by
    apply sum_le_sum
    intro f _
    have ha := h.pos T f
    have hb := h.pos (2 * D) f
    have hc := h.main f
    have h₄ := neg_le_abs (m (2 * D) f - a f)
    rw [abs_le]
    constructor <;> linarith
  rw [sum_add_distrib, sum_add_distrib] at hh
  exact hh.trans ((add_le_add (add_le_add h₁ h₂) h₃).trans_eq (by ring))

omit h in
lemma weight (hσ : 0 ≤ σ) (hS : ∀ f ∈ S, (f.weight : ℝ) ≤ D) :
    ∑ f ∈ S, (f.weight : ℝ) ^ σ * |m T f - a f| ≤ D ^ σ * ∑ f ∈ S, |m T f - a f| := by
  rw [mul_sum]
  exact sum_le_sum fun f hf =>
    mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (by positivity) (hS f hf) hσ) (abs_nonneg _)

lemma weighted_block (hσ : 0 ≤ σ) (hT : 1 ≤ T) (hD : T ≤ D)
    (hS : ∀ f ∈ S, D ≤ f.weight ∧ (f.weight : ℝ) ≤ 2 * D) :
    ∑ f ∈ S, (f.weight : ℝ) ^ σ * |m T f - a f| ≤
      (2 * C + L) * 2 ^ (σ + η) * D ^ (σ + η - τ) := by
  have hd := zero_lt_one.trans_le (hT.trans hD)
  refine (weight hσ (fun f hf => (hS f hf).2)).trans ?_
  refine (mul_le_mul_of_nonneg_left (h.block hT hD hS)
    (by positivity : 0 ≤ (2 * D) ^ σ)).trans_eq ?_
  rw [Real.rpow_sub hd, Real.rpow_add hd, Real.rpow_add (by norm_num : (0 : ℝ) < 2),
    Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hd.le,
    Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hd.le]
  ring

lemma weighted_small (hσ : 0 ≤ σ) (hT : 1 ≤ T) (hS : ∀ f ∈ S, (f.weight : ℝ) ≤ T) :
    ∑ f ∈ S, (f.weight : ℝ) ^ σ * |m T f - a f| ≤ L * T ^ (σ + η - τ) := by
  have ht := zero_lt_one.trans_le hT
  have hc := h.hL
  have hη := h.hη
  have hτ := h.hτ
  refine (weight hσ hS).trans ?_
  calc
    _ ≤ T ^ σ * (L / T) := mul_le_mul_of_nonneg_left (h.small hT hS) (by positivity)
    _ = L * T ^ (σ - 1) := by rw [Real.rpow_sub ht, Real.rpow_one]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hT (by linarith)) hc.le

theorem finite (hσ : 0 ≤ σ) (he : σ + η < τ) :
    ∃ K : ℝ, 0 < K ∧ ∀ T : ℝ, 1 ≤ T → ∀ S : Finset Form,
      ∑ f ∈ S, (f.weight : ℝ) ^ σ * |m T f - a f| ≤ K * T ^ (σ + η - τ) := by
  let A := (2 * C + L) * 2 ^ (σ + η)
  have he' := sub_neg.mpr he
  have hL := h.hL
  have hC := h.hC
  have ha : 0 < A := by unfold A; positivity
  have hp := sub_pos.mpr
    (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ) < 2) he')
  refine ⟨L + A / (1 - 2 ^ (σ + η - τ)), by positivity, ?_⟩
  intro T hT S
  let P (f : Form) := (f.weight : ℝ) ≤ T
  rw [← sum_filter_add_sum_filter_not S P, add_mul]
  apply add_le_add (h.weighted_small hσ hT (fun f hf => (mem_filter.mp hf).2))
  refine dyadic hT ha.le he' _ ?_ _ (fun f hf => le_of_not_ge (mem_filter.mp hf).2)
  exact fun _ hD _ hS => h.weighted_block hσ hT hD hS

end Comparison

/-! ## Radius-power rescaling, fiberwise `HasSum`, and power-saving asymptotic limit -/

lemma power_scale (d : ℕ) {T : ℝ} (hT : 1 ≤ T) :
    (T ^ (2 * (d + 4))) ^ (3 / 2 : ℝ) = (T ^ (d + 4)) ^ 3 := by
  have ht := zero_lt_one.trans_le hT
  rw [mul_comm 2, pow_mul, ← Real.rpow_natCast_mul (by positivity),
    show (↑(2 : ℕ) : ℝ) * (3 / 2) = ↑(3 : ℕ) by norm_num, Real.rpow_natCast]

lemma fiberwise_hasSum {α : Type*} [DecidableEq α] (U : Finset α) (key : α → Form) :
    HasSum (fun f : Form => (#(U.filter fun t => key t = f) : ℝ)) (#U : ℝ) := by
  let S := U.image key
  have he : #U = ∑ f ∈ S, #(U.filter fun t => key t = f) :=
    card_eq_sum_card_fiberwise (f := key) (fun _ ht => mem_image_of_mem _ ht)
  rw [he, Nat.cast_sum]
  apply hasSum_sum_of_ne_finset_zero
  intro f hf
  have h : (U.filter fun t => key t = f) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro t ht
    obtain ⟨ht, he'⟩ := mem_filter.mp ht
    exact hf (mem_image.mpr ⟨t, ht, he'⟩)
  simp [h]

lemma limit_of_saving {N : ℝ → ℝ} {c K e δ : ℝ} (hδ : 0 < δ)
    (h : ∀ B : ℝ, 1 ≤ B → |N B - c * B ^ e| ≤ K * B ^ (e - δ)) :
    Tendsto (fun B => N B / B ^ e) atTop (𝓝 c) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hl := (tendsto_rpow_neg_atTop hδ).const_mul K
  rw [mul_zero] at hl
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hl
  · exact Eventually.of_forall fun _ => norm_nonneg _
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with B hB
  have hb := zero_lt_one.trans_le hB
  have hs : 0 < B ^ e := by positivity
  rw [Real.norm_eq_abs, div_sub' hs.ne', mul_comm (B ^ e) c, abs_div,
    abs_of_pos hs, div_le_iff₀ hs]
  refine (h B hB).trans_eq ?_
  rw [mul_assoc, ← Real.rpow_add hb, sub_eq_add_neg, add_comm e]

end TruthMines.Core.NumberTheory.Campana
