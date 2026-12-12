module

public import TruthMines.RamseyMultiplicity.QuadraticOptimum
public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.Analysis.SpecialFunctions.Choose

/-!
# Sharp obstruction for balanced blow-ups of quadratic Cayley graphs

Replace every label by m vertices. The normalized monochromatic density
on ordered tuples of distinct vertices differs from the independent-label
calculation only through collisions of vertices. The collision estimate
depends on the total order, so the sharp lower bound persists even when
the group, sign and replication number all vary along the sequence.
-/

@[expose] public section

namespace TruthMines.RamseyMultiplicity

open Finset Filter Topology
variable {V : Type} [AddCommGroup V] [Fintype V] {t : ℕ}

noncomputable def tupleScore (Q : Quadratic V) (f : Fin t → V) : ℝ :=
  (2:ℝ)^(t.choose 2) * monoCount (colour Q f) t / 2

omit [Fintype V] in
theorem tupleScore_bounds (Q : Quadratic V) (f : Fin t → V) :
    0 ≤ tupleScore Q f ∧ tupleScore Q f ≤ 2^(t.choose 2) / 2 := by
  classical
  have hc : monoCount (colour Q f) t ≤ 1 := (card_filter_le _ _).trans (by simp)
  unfold tupleScore
  constructor
  · positivity
  · exact div_le_div_of_nonneg_right (mul_le_of_le_one_right (by positivity)
      (by exact_mod_cast hc)) (by norm_num)

/-- A finite balanced blow-up. Each ordered tuple consists of distinct
vertices, which can still have equal first coordinates. -/
noncomputable def blowupRatio (Q : Quadratic V) (t m : ℕ) : ℝ := by
  classical
  exact (∑ z : Fin t → V × Fin m with Function.Injective z, tupleScore Q (Prod.fst ∘ z)) /
    (Fintype.card V * m).descFactorial t

theorem all_tuples (Q : Quadratic V) (t m : ℕ) :
    (∑ z : Fin t → V × Fin m, tupleScore Q (Prod.fst ∘ z)) =
      ((Fintype.card V * m : ℕ) : ℝ)^t * quadraticRatio Q t := by
  have hs : (∑ f : Fin t → V, tupleScore Q f) =
      (Fintype.card (Fin t → V) : ℝ) * quadraticRatio Q t := by
    have hc : (Fintype.card (Fin t → V) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    unfold tupleScore quadraticRatio
    push_cast
    simp only [div_eq_mul_inv, ← sum_mul]
    field_simp
  rw [← (Equiv.arrowProdEquivProdArrow (Fin t) (fun _ => V) (fun _ => Fin m)).symm.sum_comp,
    Fintype.sum_prod_type]
  change (∑ f : Fin t → V, ∑ _ : Fin t → Fin m, tupleScore Q f) = _
  simp only [sum_const, nsmul_eq_mul, ← mul_sum, hs, card_univ, Fintype.card_fun,
    Fintype.card_fin, Nat.cast_pow, Nat.cast_mul, mul_pow]
  ring

theorem card_distinct (W : Type) [Fintype W] (t : ℕ)
    [DecidablePred (fun z : Fin t → W => Function.Injective z)] :
    (univ.filter (fun z : Fin t → W => Function.Injective z)).card =
      (Fintype.card W).descFactorial t := by
  classical
  let e : {z : Fin t → W // Function.Injective z} ≃ (Fin t ↪ W) :=
    ⟨fun z => ⟨z.val, z.property⟩, fun z => ⟨z, z.injective⟩, fun _ => rfl, fun _ => rfl⟩
  rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_embedding_eq,
    Fintype.card_fin]

/-- Probability of no repeated vertex among t independent samples. -/
noncomputable def distinctProb (t N : ℕ) : ℝ := N.descFactorial t / (N:ℝ)^t

theorem distinctProb_tendsto (t : ℕ) : Tendsto (distinctProb t) atTop (𝓝 1) := by
  have hz : ∀ᶠ n : ℕ in atTop, (n:ℝ)^t ≠ 0 := by
    refine eventually_atTop.mpr ⟨1, fun n hn => ?_⟩
    exact pow_ne_zero t (by exact_mod_cast (show n ≠ 0 by omega))
  exact (Asymptotics.isEquivalent_iff_tendsto_one hz).mp (isEquivalent_descFactorial t)

theorem collision_bound (Q : Quadratic V) (t m : ℕ) (ht : 2 ≤ t)
    (hN : t ≤ Fintype.card V * m) :
    let p := distinctProb t (Fintype.card V * m)
    (quadraticRatio Q t : ℝ) - 2^(t.choose 2) / 2 * (1-p) ≤ p * blowupRatio Q t m ∧
      p * blowupRatio Q t m ≤ quadraticRatio Q t := by
  classical
  let N := Fintype.card V * m
  let S := univ.filter (fun z : Fin t → V × Fin m => Function.Injective z)
  let T := univ.filter (fun z : Fin t → V × Fin m => ¬Function.Injective z)
  let F (z : Fin t → V × Fin m) := tupleScore Q (Prod.fst ∘ z)
  let K := (2:ℝ)^(t.choose 2) / 2
  have hc : S.card = N.descFactorial t := by
    unfold S N
    rw [card_distinct, Fintype.card_prod, Fintype.card_fin]
  have hc' : (S.card:ℝ) + T.card = (N:ℝ)^t := by
    exact_mod_cast (show S.card + T.card = N^t by
      unfold S T N
      rw [card_filter_add_card_filter_not]
      simp)
  have he : (∑ z ∈ S, F z) + ∑ z ∈ T, F z = (N:ℝ)^t * quadraticRatio Q t := by
    unfold S T
    rw [sum_filter_add_sum_filter_not]
    exact all_tuples Q t m
  have hl : 0 ≤ ∑ z ∈ T, F z := sum_nonneg fun z _ => (tupleScore_bounds Q _).1
  have hu : ∑ z ∈ T, F z ≤ K * ((N:ℝ)^t - N.descFactorial t) := by
    refine le_trans (sum_le_sum (g := fun _ => K) (fun z _ => (tupleScore_bounds Q _).2)) ?_
    rw [sum_const, nsmul_eq_mul, ← hc', hc, add_sub_cancel_left, mul_comm]
  have hn : (0:ℝ) < (N:ℝ)^t := pow_pos (by exact_mod_cast (show 0 < N by omega)) _
  have hd : (N.descFactorial t : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.descFactorial_pos.mpr hN).ne'
  let p := distinctProb t N
  have hp : (N:ℝ)^t * p = N.descFactorial t := mul_div_cancel₀ _ hn.ne'
  have hf : (N:ℝ)^t * (p * blowupRatio Q t m) = ∑ z ∈ S, F z := by
    rw [← mul_assoc, hp]
    exact mul_div_cancel₀ _ hd
  change (quadraticRatio Q t : ℝ) - K * (1-p) ≤ p * blowupRatio Q t m ∧
      p * blowupRatio Q t m ≤ quadraticRatio Q t
  constructor <;> apply le_of_mul_le_mul_left _ hn <;> rw [hf]
  · linarith only [he, hu, congrArg (K * ·) hp]
  · linarith only [he, hl]

theorem blowup_tendsto (Q : Quadratic V) (t : ℕ) (ht : 2 ≤ t) :
    Tendsto (blowupRatio Q t) atTop (𝓝 (quadraticRatio Q t : ℝ)) := by
  let N (m : ℕ) := Fintype.card V * m
  have hn : Tendsto N atTop atTop := by
    refine tendsto_atTop.mpr fun k => eventually_atTop.mpr ⟨k, fun m hm => ?_⟩
    exact hm.trans (Nat.le_mul_of_pos_left m Fintype.card_pos)
  have he := hn.eventually (eventually_ge_atTop t)
  have hp : Tendsto (fun m => distinctProb t (N m)) atTop (𝓝 1) :=
    (distinctProb_tendsto t).comp hn
  have hq : Tendsto (fun _ : ℕ => (quadraticRatio Q t : ℝ)) atTop
      (𝓝 (quadraticRatio Q t : ℝ)) := tendsto_const_nhds
  have ha : Tendsto (fun m => distinctProb t (N m) * blowupRatio Q t m) atTop
      (𝓝 (quadraticRatio Q t : ℝ)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ?_ hq
      (he.mono fun m hm => (collision_bound Q t m ht hm).1)
      (he.mono fun m hm => (collision_bound Q t m ht hm).2)
    simpa using hq.sub (((tendsto_const_nhds (x := (1:ℝ))).sub hp).const_mul
      ((2:ℝ)^(t.choose 2) / 2))
  have hd := ha.div hp one_ne_zero
  rw [div_one] at hd
  apply hd.congr'
  exact (hp.eventually (lt_mem_nhds (show (0:ℝ) < 1 by norm_num))).mono
    fun _ hm => mul_div_cancel_left₀ _ (ne_of_gt hm)

/-- Limits at a fixed clique size, allowing different quadratic spaces
at every stage. Only the total number of vertices must go to infinity. -/
def blowupLimits (t : ℕ) : Set ℝ :=
  {r | ∃ (W : ℕ → Type) (_ : ∀ i, AddCommGroup (W i)) (_ : ∀ i, Fintype (W i))
    (Q : ∀ i, Quadratic (W i)) (m : ℕ → ℕ),
      Tendsto (fun i => Fintype.card (W i) * m i) atTop atTop ∧
      Tendsto (fun i => blowupRatio (Q i) t (m i)) atTop (𝓝 r)}

theorem blowup_minimum (n : ℕ) (hn : 3 ≤ n) :
    IsLeast (blowupLimits (n+1)) (optimum n : ℝ) := by
  constructor
  · obtain ⟨W, A, F, Q, h⟩ := (quadratic_minimum n hn).1
    refine ⟨fun _ => W, fun _ => A, fun _ => F, fun _ => Q, id, ?_, ?_⟩
    · refine tendsto_atTop.mpr fun k => eventually_atTop.mpr ⟨k, fun m hm => ?_⟩
      exact hm.trans (Nat.le_mul_of_pos_left m Fintype.card_pos)
    · rw [← h]
      exact blowup_tendsto Q _ (by omega)
  · rintro r ⟨W, A, F, Q, m, hN, hr⟩
    have hp := (distinctProb_tendsto (n+1)).comp hN
    have he := (hp.mul hr).add (((tendsto_const_nhds (x := (1:ℝ))).sub hp).const_mul
      ((2:ℝ)^((n+1).choose 2) / 2))
    rw [one_mul, sub_self, mul_zero, add_zero] at he
    apply ge_of_tendsto he
    refine (hN.eventually (eventually_ge_atTop (n+1))).mono fun i hi => ?_
    have h : (optimum n : ℝ) ≤ quadraticRatio (Q i) (n+1) := by
      exact_mod_cast quadratic_bound (Q i) n hn
    exact h.trans (sub_le_iff_le_add.mp (collision_bound (Q i) _ (m i) (by omega) hi).1)

end TruthMines.RamseyMultiplicity
