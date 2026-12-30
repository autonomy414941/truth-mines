module

public import TruthMines.Results.LinearUniformity.Coloring
import TruthMines.Core.Probability.ProbabilisticPolynomials

/-!
# Simultaneous rounding for subspace Fourier tests

An integer weight in [0,m] is rounded to m times a bit, with the original
weight as expectation. The ambient dimension can be taken arbitrarily large
by adding coordinates that are ignored by the weights.
-/

@[expose] public section

open Filter Module Finset TruthMines.Core.Probability.ProbabilisticPolynomials
open scoped Classical
noncomputable section
namespace TruthMines.Results.LinearUniformity

private lemma hit_count {m t : ℕ} (ht : t ≤ m) :
    (∑ i : Fin m, if i.val < t then (1 : ℝ) else 0) = t := by
  rw [Fin.sum_univ_eq_sum_range (fun i => if i < t then (1 : ℝ) else 0), sum_boole]
  have he : ((range m).filter fun i => i < t) = range t := by
    ext x
    simp only [mem_filter, mem_range, and_iff_right_iff_imp]
    omega
  rw [he, card_range]

private lemma tail {X : Type} [Fintype X] [Nonempty X] {m : ℕ} [NeZero m]
    (w : X → ℕ) (hw : ∀ x, w x ≤ m) (u : X → ℝ) (hu : ∀ x, |u x| ≤ 1)
    (τ : ℝ) (ht : 0 ≤ τ) :
    ((univ.filter (fun c : X → Fin m =>
      τ ≤ ∑ x, ((if (c x).val < w x then (m : ℝ) else 0) - w x) * u x)).card : ℝ)
      ≤ Fintype.card (X → Fin m) *
        Real.exp (-2 * τ ^ 2 / (Fintype.card X * (2 * (m : ℝ)) ^ 2)) := by
  let g (x : X) (i : Fin m) :=
    (m : ℝ) + ((if i.val < w x then (m : ℝ) else 0) - w x) * u x
  have hg (x : X) (i : Fin m) : 0 ≤ g x i ∧ g x i ≤ 2 * m := by
    have hh : (w x : ℝ) ≤ m := by exact_mod_cast hw x
    have hz : (0 : ℝ) ≤ w x := by positivity
    obtain ⟨hl, hr⟩ := abs_le.mp (hu x)
    unfold g
    split <;> constructor <;> nlinarith
  have hm : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  have hav (x : X) : (∑ i, g x i) / Fintype.card (Fin m) = m := by
    have hb : (∑ i : Fin m, if i.val < w x then (m : ℝ) else 0) = (w x : ℝ) * m := by
      simpa only [sum_mul, ite_mul, one_mul, zero_mul] using
        congrArg (fun z : ℝ => z * m) (hit_count (hw x))
    simp only [g, sum_add_distrib, ← sum_mul, sum_sub_distrib, hb, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    field_simp
    ring
  have h := hoeffding_count g (fun _ => 2 * m) hg τ
    (Fintype.card X * (2 * (m : ℝ)) ^ 2) ht (by positivity) (by simp)
  simp_rw [hav] at h
  refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) h
  intro c hc
  refine mem_filter.mpr ⟨mem_univ _, ?_⟩
  simp only [g, sum_add_distrib, add_le_add_iff_left]
  exact (mem_filter.mp hc).2

private lemma simultaneous {X J : Type} [Fintype X] [Nonempty X] [Fintype J]
    {m : ℕ} [NeZero m] (w : X → ℕ) (hw : ∀ x, w x ≤ m)
    (u : J → X → ℝ) (hu : ∀ j x, |u j x| ≤ 1) (τ : ℝ) (ht : 0 ≤ τ)
    (hs : (Fintype.card J : ℝ) *
      Real.exp (-2 * τ ^ 2 / (Fintype.card X * (2 * (m : ℝ)) ^ 2)) < 1) :
    ∃ S : Set X, ∀ j, (∑ x, ((if x ∈ S then (m : ℝ) else 0) - w x) * u j x) < τ := by
  let bad (j : J) := univ.filter (fun c : X → Fin m =>
    τ ≤ ∑ x, ((if (c x).val < w x then (m : ℝ) else 0) - w x) * u j x)
  have hc : ((univ.biUnion bad).card : ℝ) < Fintype.card (X → Fin m) := by
    refine (Nat.cast_le.mpr card_biUnion_le).trans_lt ?_
    rw [Nat.cast_sum]
    refine (sum_le_sum (fun j _ => tail w hw (u j) (hu j) τ ht)).trans_lt ?_
    rw [sum_const, nsmul_eq_mul, card_univ]
    convert mul_lt_mul_of_pos_left hs (show (0 : ℝ) < Fintype.card (X → Fin m) by positivity)
      using 1 <;> ring
  obtain ⟨c, _, hc⟩ := exists_mem_notMem_of_card_lt_card
    (show (univ.biUnion bad).card < (univ : Finset (X → Fin m)).card from by
      rw [card_univ]; exact_mod_cast hc)
  refine ⟨{x | (c x).val < w x}, fun j => lt_of_not_ge (fun h => hc ?_)⟩
  refine mem_biUnion.mpr ⟨j, mem_univ _, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
  refine h.trans (le_of_eq (sum_congr rfl ?_))
  intro x _
  by_cases hx : (c x).val < w x <;> simp [hx]

private abbrev Tests (n : ℕ) :=
  (Cube n →ₗ[F] Cube n) × (Cube n →ₗ[F] F) × F

private lemma tests_card (n : ℕ) : Fintype.card (Tests n) = 2 ^ (n*n+n+1) := by
  unfold Tests
  rw [Fintype.card_prod, Fintype.card_prod, card_dual, card_cube,
    Module.card_eq_pow_finrank (K := F), finrank_linearMap F F, rank_cube,
    show Fintype.card F = 2 from ZMod.card 2, pow_succ, pow_add, mul_assoc]

private lemma small_tail (D m : ℕ) (hm : 0 < m) : ∀ᶠ n : ℕ in atTop,
    (Fintype.card (Tests n) : ℝ) *
      Real.exp (-2 * ((2:ℝ)^n / 2^D) ^ 2 /
        (Fintype.card (Cube n) * (2 * (m : ℝ)) ^ 2)) < 1 := by
  have hp : (0 : ℝ) < 1 / (6 * (2^D)^2 * (m:ℝ)^2) := by positivity
  filter_upwards [eventually_ge_atTop 1,
    (tendsto_pow_const_div_const_pow_of_one_lt 2 (show (1:ℝ) < 2 by norm_num)).eventually
      (gt_mem_nhds hp)] with n hn hlim
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  rw [tests_card, card_cube]
  push_cast
  let t := (n : ℝ)*n+n+1
  have hbound : (2:ℝ)^(n*n+n+1) ≤ Real.exp t := by
    have h := pow_le_pow_left₀ (show (0:ℝ) ≤ 2 by norm_num)
      (show (2:ℝ) ≤ Real.exp 1 by linarith [Real.add_one_le_exp 1]) (n*n+n+1)
    rw [← Real.exp_nat_mul] at h
    simpa [t] using h
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right hbound (Real.exp_pos _).le) ?_
  rw [← Real.exp_add, Real.exp_lt_one_iff]
  have ht : t ≤ 3 * (n : ℝ)^2 := by unfold t; nlinarith
  rw [div_lt_div_iff₀ (by positivity) (by positivity)] at hlim
  refine lt_of_le_of_lt (add_le_add_left ht _) ?_
  field_simp
  nlinarith


private def test {n : ℕ} (j : Tests n) (x : Cube n) : ℝ :=
  if j.1 x = 0 then sgn (j.2.1 x) * sgn j.2.2 else 0

/-- All characters on all subspaces of codimension at most D may be
approximated simultaneously, with error at most one in weight units. -/
theorem round_weights (D m : ℕ) (hm : 0 < m) : ∀ᶠ n : ℕ in atTop,
    ∀ w : Cube n → ℕ, (∀ x, w x ≤ m) →
    ∃ S : Set (Cube n), ∀ V : Submodule F (Cube n), n ≤ finrank F V + D →
      ∀ φ : V →ₗ[F] F,
        |∑ x : V, ((if (x : Cube n) ∈ S then (m : ℝ) else 0) - w x) * sgn (φ x)| ≤
          Fintype.card V := by
  let _ : NeZero m := ⟨hm.ne'⟩
  filter_upwards [small_tail D m hm] with n hn
  intro w hw
  obtain ⟨S, hS⟩ := simultaneous w hw (@test n)
    (fun j x => by unfold test; split <;> simp [abs_mul])
    ((2:ℝ)^n / 2^D) (by positivity) hn
  refine ⟨S, ?_⟩
  intro V hV φ
  have ht : (2:ℝ)^n / 2^D ≤ Fintype.card V := by
    rw [Module.card_eq_pow_finrank (K := F), show Fintype.card F = 2 from ZMod.card 2]
    push_cast
    rw [div_le_iff₀ (by positivity), ← pow_add]
    exact pow_le_pow_right₀ (by norm_num) hV
  have hv := V.finrank_quotient_add_finrank
  obtain ⟨L, hL⟩ := finrank_le_iff_exists_linearMap.mp
    (show finrank F (Cube n ⧸ V) ≤ finrank F (Cube n) by omega)
  let P := L.comp V.mkQ
  have hk (x : Cube n) : P x = 0 ↔ x ∈ V := by
    change L (V.mkQ x) = 0 ↔ _
    rw [← map_zero L, hL.eq_iff, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  obtain ⟨ψ, hψ⟩ := φ.exists_extend
  let e (x : Cube n) : ℝ := (if x ∈ S then (m : ℝ) else 0) - w x
  have he (s : F) :
      (∑ x : V, e x * sgn (φ x)) * sgn s ≤ Fintype.card V := by
    refine le_trans (le_of_eq ?_) ((hS (P, ψ, s)).le.trans ht)
    simp only [test, hk, mul_ite, mul_zero]
    rw [← sum_filter]
    rw [Finset.sum_subtype _ (fun x => by simp : ∀ x, x ∈ univ.filter (fun y => y ∈ V) ↔ x ∈ V)]
    rw [sum_mul]
    refine sum_congr rfl ?_
    intro x _
    have hx : ψ x = φ x := LinearMap.congr_fun hψ x
    simp only [e, hx, mul_assoc]
  have hu := he 0
  have hl := he 1
  rw [sgn_zero, mul_one] at hu
  rw [show sgn 1 = -1 from ite_eq_right one_ne_zero, mul_neg_one, neg_le] at hl
  exact abs_le.mpr ⟨hl, hu⟩

end TruthMines.Results.LinearUniformity
