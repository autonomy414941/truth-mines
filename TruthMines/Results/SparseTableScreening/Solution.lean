module

public import TruthMines.Results.SparseTableScreening.Statement
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section

namespace TruthMines.Results.SparseTableScreening

open TruthMines.Core.InformationTheory
open Finset Real
open scoped Classical

section Screen

variable {F I J : Type} [Field F] [Fintype F] [Fintype I] [Fintype J]

/-- Translation of a single column gives equal size fibers, including
when the test itself uses zero rows. -/
private theorem equal_fibers (x : I → F) (hx : x ≠ 0) (z : J → F) :
    (∑ L : I → J → F, if mix L x = z then 1 else 0) =
    (∑ L : I → J → F, if mix L x = 0 then 1 else 0) := by
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra! h
    exact hx (funext h)
  let C : I → J → F := fun j => if i = j then (x i)⁻¹ • z else 0
  have hc : mix C x = z := by
    unfold mix
    simp only [C, smul_ite, smul_zero, sum_ite_eq, mem_univ, ↓reduceIte,
      smul_smul, mul_inv_cancel₀ hi, one_smul]
  have hm (L : I → J → F) : mix (L + C) x = mix L x + z := by
    conv => rhs; rw [← hc]
    simp only [mix, Pi.add_apply, smul_add, sum_add_distrib]
  symm
  apply Fintype.sum_equiv (Equiv.addRight C)
  intro L
  change (if mix L x = 0 then 1 else 0) = if mix (L + C) x = z then 1 else 0
  simp [hm]

private theorem count_zero (x : I → F) (hx : x ≠ 0) :
    (∑ L : I → J → F, if mix L x = 0 then 1 else 0) * Fintype.card (J → F) =
      Fintype.card (I → J → F) := by
  calc
    _ = ∑ _ : J → F, ∑ L : I → J → F, if mix L x = 0 then 1 else 0 := by
      rw [sum_const, card_univ, smul_eq_mul, mul_comm]
    _ = ∑ z : J → F, ∑ L : I → J → F, if mix L x = z then 1 else 0 :=
      sum_congr rfl fun z _ => (equal_fibers x hx z).symm
    _ = _ := by rw [sum_comm]; simp

public theorem screen : Claim.screen := by
  intro F I J E _ _ _ _ _ σ hσ
  let cost (L : I → J → F) := (univ.filter (fun e => mix L (σ e) = 0)).card *
    Fintype.card (J → F)
  have avg : ∑ L, cost L ≤ ∑ _L : I → J → F, Fintype.card E := by
    have he (L : I → J → F) :
        cost L = (∑ e, if mix L (σ e) = 0 then 1 else 0) * Fintype.card (J → F) := by
      unfold cost
      rw [sum_boole, Nat.cast_id]
    simp_rw [he]
    rw [← sum_mul, sum_comm, sum_mul]
    simp_rw [count_zero _ (hσ _)]
    simp [mul_comm]
  obtain ⟨L, _, hL⟩ := exists_le_of_sum_le univ_nonempty avg
  exact ⟨L, by simp [mix], fun x y => by
    simp only [mix, Pi.add_apply, add_smul, sum_add_distrib], hL⟩

end Screen

/-- Compare the two weighted counts without division. -/
public theorem pinning : Claim.pinning := by
  intro I _ _ g b
  let G := ∑ j, g j
  let B := ∑ j, b j
  let N := Fintype.card I
  have hn : 0 < N := Fintype.card_pos
  by_cases hb : B = 0
  · have hz := Finset.sum_eq_zero_iff.mp hb
    have h : ∑ _i : I, G ≤ ∑ i, 2 * N * g i := by
      rw [sum_const, card_univ, smul_eq_mul, ← mul_sum, mul_assoc]
      exact Nat.le_mul_of_pos_left _ (by decide)
    obtain ⟨i, _, hi⟩ := exists_le_of_sum_le univ_nonempty h
    exact ⟨i, hi, by rw [hz i (mem_univ _)]; simp⟩
  have hp : 0 < B := Nat.pos_of_ne_zero hb
  have h : (∑ i, (B * G + N * (G * b i))) ≤ ∑ i, N * (2 * B * g i) := by
    rw [sum_add_distrib, sum_const, card_univ, smul_eq_mul, ← mul_sum, ← mul_sum,
      ← mul_sum, ← mul_sum]
    change N * (B * G) + N * (G * B) ≤ N * (2 * B * G)
    exact le_of_eq (by ring)
  obtain ⟨i, _, hi⟩ := exists_le_of_sum_le univ_nonempty h
  refine ⟨i, ?_, ?_⟩
  · apply Nat.le_of_mul_le_mul_left _ hp
    calc
      B * G ≤ _ := (Nat.le_add_right _ _).trans hi
      _ = B * (2 * N * g i) := by ring
  · exact Nat.le_of_mul_le_mul_left ((Nat.le_add_left _ _).trans hi) hn

section Entropy

variable {Ω A : Type}

/-- A prefix determines the good letter up to u choices. Reserve half
of the conditional code for arbitrary errors, ignoring the prefix for
those letters. -/
private def predWeight (f : Ω → A) (B : Finset Ω) (u v : ℕ) (y : A) (x : Ω) : ℝ :=
  (if x ∈ B then (2 * (v : ℝ))⁻¹ else 0) +
  (if x ∉ B ∧ f x = y then (2 * (u : ℝ))⁻¹ else 0)

private theorem pred_nn (f : Ω → A) (B : Finset Ω) (u v : ℕ) (y : A) (x : Ω) :
    0 ≤ predWeight f B u v y x := by
  unfold predWeight
  split_ifs <;> positivity

private theorem pred_pos {u v : ℕ} (f : Ω → A) (B : Finset Ω)
    (hu : 0 < u) (hv : 0 < v) (x : Ω) : 0 < predWeight f B u v (f x) x := by
  by_cases h : x ∈ B <;> simp [predWeight, h] <;> positivity

private theorem halves {u k : ℕ} (hu : 0 < u) (hk : k ≤ u) :
    (k : ℝ) * (2 * (u : ℝ))⁻¹ ≤ 1 / 2 := by
  rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
  have h : (k : ℝ) ≤ u := by exact_mod_cast hk
  linarith

private theorem pred_sum [Fintype Ω] {u v : ℕ} {f : Ω → A} {B : Finset Ω}
    (hu : 0 < u) (hv : 0 < v) (hb : B.card ≤ v)
    (hf : ∀ y, (univ.filter (fun x => x ∉ B ∧ f x = y)).card ≤ u)
    (y : A) : ∑ x, predWeight f B u v y x ≤ 1 := by
  unfold predWeight
  rw [sum_add_distrib, ← sum_filter, ← sum_filter, filter_mem_eq_inter, univ_inter,
    sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
  exact (add_le_add (halves hv hb) (halves hu (hf y))).trans (by norm_num)

private def err (B : Finset Ω) (x : Ω) : ℝ := if x ∈ B then 1 else 0

private theorem pred_log {u v : ℕ} (f : Ω → A) (B : Finset Ω)
    (hu : 0 < u) (hv : 0 < v) (x : Ω) :
    -log (predWeight f B u v (f x) x) =
    log (2 * (u : ℝ)) + err B x * log ((v : ℝ) / u) := by
  by_cases h : x ∈ B
  · simp only [predWeight, err, h, ↓reduceIte, not_true_eq_false, false_and, add_zero,
      log_inv, neg_neg, one_mul]
    rw [log_div (by positivity) (by positivity), log_mul (by norm_num) (by positivity),
      log_mul (by norm_num) (by positivity)]
    ring
  · simp only [predWeight, err, h, ↓reduceIte, not_false_eq_true, true_and, zero_add,
      log_inv, neg_neg, zero_mul, add_zero]

variable {n : ℕ} [Fintype Ω] [Nonempty Ω]

private theorem entropy_lower (p : Law (Fin n → Ω))
    (hp : ∀ x, p.w x ≤ 2 * ((Law.uniform Ω).iid n).w x) :
    (n : ℝ) * log (Fintype.card Ω) - log 2 ≤ p.entropy := by
  apply p.le_mean
  intro x hx
  refine le_trans ?_ (neg_le_neg (log_le_log hx (hp x)))
  have hc : (Fintype.card Ω : ℝ) ≠ 0 := by positivity
  simp only [Law.iid, Law.uniform, prod_const, card_univ, Fintype.card_fin]
  rw [log_mul (by norm_num) (by positivity), log_pow, log_inv]
  exact le_of_eq (by ring)

private theorem expected_errors (B : Finset Ω) (p : Law (Fin n → Ω))
    (hp : ∀ x, p.w x ≤ 2 * ((Law.uniform Ω).iid n).w x) :
    p.mean (fun x => ∑ i, err B (x i)) ≤
      2 * (n : ℝ) * (B.card : ℝ) / Fintype.card Ω := by
  let uni := Law.uniform Ω
  have hs : uni.mean (err B) = (B.card : ℝ) / Fintype.card Ω := by
    unfold Law.mean err
    simp only [uni, Law.uniform, mul_ite, mul_one, mul_zero]
    rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul, div_eq_mul_inv]
  calc
    _ ≤ 2 * (uni.iid n).mean (fun x => ∑ i, err B (x i)) := by
      rw [Law.mean, Law.mean, mul_sum]
      apply sum_le_sum
      intro x _
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hp x)
        (sum_nonneg fun _ _ => by unfold err; split <;> norm_num)
    _ = _ := by
      rw [Law.iid_sum uni (fun _ : Fin n => err B), sum_const, card_univ, Fintype.card_fin,
        nsmul_eq_mul, hs]
      ring

public theorem retention : Claim.retention := by
  intro Ω A _ _ _ n u v f B p hu huv hb hf hp
  have hv : 0 < v := hu.trans_le huv
  let q := predWeight f B u v
  let Q (y : Fin n → A) (x : Fin n → Ω) := ∏ i, q (y i) (x i)
  have hq (y : Fin n → A) (x : Fin n → Ω) : 0 ≤ Q y x :=
    prod_nonneg fun _ _ => pred_nn _ _ _ _ _ _
  have hs (y : Fin n → A) : ∑ x, Q y x ≤ 1 := by
    unfold Q
    rw [← Fintype.prod_sum (fun i => q (y i))]
    exact prod_le_one₀ (fun i _ => sum_nonneg fun _ _ => pred_nn _ _ _ _ _ _)
      (fun i _ => pred_sum hu hv hb hf (y i))
  have hr (x : Fin n → Ω) : 0 < Q (project f x) x :=
    prod_pos fun i _ => pred_pos f B hu hv (x i)
  have hc := p.code_cond (project f) id Q hq hs (fun x _ => hr x)
  have hi : Function.Injective (Law.join (project f) (id : (Fin n → Ω) → _)) :=
    fun _ _ h => congrArg Prod.snd h
  rw [p.info_injective _ hi] at hc
  have hcost (x : Fin n → Ω) : -log (Q (project f x) (id x)) =
      n * log (2 * (u : ℝ)) + (∑ i, err B (x i)) * log ((v : ℝ) / u) := by
    simp only [Q, q, project, id_eq]
    rw [log_prod (fun i _ => (pred_pos f B hu hv (x i)).ne'), ← sum_neg_distrib]
    simp only [pred_log f B hu hv, sum_add_distrib, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← sum_mul]
  simp_rw [hcost] at hc
  rw [p.add, p.const, p.rmul] at hc
  have hlog : 0 ≤ log ((v : ℝ) / u) :=
    log_nonneg ((one_le_div (by positivity : (0 : ℝ) < u)).mpr (by exact_mod_cast huv))
  have he := mul_le_mul_of_nonneg_right (expected_errors B p hp) hlog
  linarith only [entropy_lower p hp, hc, he]

end Entropy

section Leading

open Polynomial
variable {p : ℕ} [Fact p.Prime]

private theorem linear_coeff (x : ZMod p) (n k : ℕ) :
    ((C x * X + 1) ^ n).coeff k = x ^ k * (n.choose k : ZMod p) := by
  rw [add_pow, ← lcoeff_apply, map_sum]
  simp only [lcoeff_apply, one_pow, mul_one, mul_pow, ← C_pow, ← C_eq_natCast, coeff_mul_C,
    coeff_C_mul_X_pow]
  rw [sum_eq_single k]
  · simp
  · intro j _ hj
    simp [Ne.symm hj]
  · intro hk
    rw [Nat.choose_eq_zero_of_lt (by simp at hk; exact hk)]
    simp

private theorem mask_coeff (a b c j : ℕ) :
    (mask p a b c).coeff j =
    -((∑ x : ZMod p, x ^ j) * ((p - 1 + (a + b + c)).choose j : ZMod p)) := by
  unfold mask
  rw [coeff_neg, ← lcoeff_apply, map_sum, sum_mul]
  simp only [lcoeff_apply, ← pow_add, add_assoc, linear_coeff]

private theorem sum_top :
    (∑ x : ZMod p, x ^ (p - 1)) = -1 := by
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  have he (x : ZMod p) : x ^ (p - 1) = 1 - if x = 0 then 1 else 0 := by
    by_cases h : x = 0
    · simp [h, zero_pow (show p - 1 ≠ 0 by omega)]
    · simp [h, ZMod.pow_card_sub_one_eq_one h]
  simp_rw [he]
  simp [sum_sub_distrib, ZMod.card]

private theorem shifted (k : ℕ) :
    ((p - 1 + k).choose (p - 1) : ZMod p) = if p ∣ k then 1 else 0 := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have ht : p - 1 < p := by omega
  have hm : (p - 1 + k) % p = p - 1 ↔ p ∣ k := by
    have he := ZMod.natCast_eq_natCast_iff' (p - 1 + k) (p - 1) p
    rw [Nat.mod_eq_of_lt ht, Nat.cast_add, add_eq_left, ZMod.natCast_eq_zero_iff] at he
    exact he.symm
  have hc := (ZMod.natCast_eq_natCast_iff _ _ p).mpr
    (Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := p - 1 + k) (k := p - 1))
  rw [Nat.mod_eq_of_lt ht, Nat.div_eq_of_lt ht, Nat.choose_zero_right, mul_one] at hc
  rw [hc]
  by_cases hd : p ∣ k
  · simp [hm.mpr hd, hd]
  · have he := mt hm.mp hd
    have hlt := Nat.mod_lt (p - 1 + k) hp
    simp [hd, Nat.choose_eq_zero_of_lt (by omega : (p - 1 + k) % p < p - 1)]

public theorem leading : Claim.leading := by
  intro p _ a b c
  constructor
  · intro j hj
    have he := FiniteField.sum_pow_lt_card_sub_one (ZMod p) j (by rwa [ZMod.card])
    rw [mask_coeff, he, zero_mul, neg_zero]
  · rw [mask_coeff, sum_top, neg_one_mul, neg_neg, shifted]

end Leading

end TruthMines.Results.SparseTableScreening
