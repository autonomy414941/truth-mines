module

public import TruthMines.ThermalPressure.ThermalLink

/-!
# Uniform bounds for smoothing a set of links
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.ThermalPressure

open TruthMines.Core TruthMines.Core.MeasureTheory.GaugeTheory
open MeasureTheory WilsonTransfer SU2WilsonBessel WilsonWeakCoupling CompactHarmonic WilsonThermal
open scoped ENNReal InnerProductSpace ComplexConjugate

variable {L : ℕ} [NeZero L]

open TruthMines.Core.OperatorTheory.OsterwalderSchrader

variable {δ β b : ℝ} {n p : ℕ} {q : LinkFn}

theorem layer_star (s : Finset (Edge L)) (hq : Central q) :
    star (layer s hq) = layer s hq.flip := by
  induction s using Finset.induction_on with
  | empty => rw [layer_empty, layer_empty]; exact star_one (Op L)
  | @insert e s he ih =>
    rw [layer_insert he, star_mul (linkOp e hq) (layer s hq), ih, linkOp_star, layer_insert he]
    exact (commute_layer s _ _ (fun _ _ => linkOp_commute ..)).symm.eq

theorem layer_tame {s : Finset (Edge L)} (hs : s.card ≤ n) (hq : Central q)
    (ha : Near δ q) : Tame (layer s hq) (6^n) := by
  apply (Tame.kinetic s hq).enlarge
  have h1 := size_nonneg q
  exact (pow_le_pow_left₀ (by positivity : 0 ≤ 2*(1+size q))
    (by linarith [ha.bound] : 2*(1+size q) ≤ 6) s.card).trans
    (pow_le_pow_right₀ (by norm_num) hs)

private theorem self_sub_norm {E : Type*} [NormedRing E] (x : E) : ‖x-x‖ = 0 := by
  rw [sub_self, norm_zero]

theorem layer_error {s : Finset (Edge L)} (hs : s.card ≤ n) (hq : Central q) (ha : Near δ q)
    {X : Op L} (hx : Tame X b) :
    ‖X * layer s hq - layer s hq * X‖ ≤ 6^n * (b*δ) := by
  have hd := (moment_nonneg _).trans ha.localize
  have hb := hx.nonneg
  have hm : ‖X * layer s hq - layer s hq * X‖ ≤ 6^s.card * (b*δ) := by
    clear hs
    induction s using Finset.induction_on with
    | empty =>
      rw [layer_empty, mul_one, one_mul]
      rw [self_sub_norm X]
      positivity
    | @insert e s he ih =>
      have hx' : ‖X * linkOp e hq - linkOp e hq * X‖ ≤ 3 * (b*δ) := by
        rw [norm_sub_rev (X * linkOp e hq) (linkOp e hq * X)]
        exact (hx.error e hq).trans ((mul_le_mul_of_nonneg_left ha.localize hb).trans
          (by linarith [mul_nonneg hb hd]))
      have hq' := (linkOp_bound e hq).trans (ha.bound.trans (by norm_num : (2:ℝ) ≤ 3))
      rw [layer_insert he, Finset.card_insert_of_notMem he, pow_succ']
      exact (Tame.commutator_mul (linkOp e hq) (layer s hq) X hq'
        (layer_tame le_rfl hq ha).norm_le hx' ih).trans_eq (by ring)
  exact hm.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hs)
    (mul_nonneg hb hd))

private theorem product_sub_one {E : Type*} [Ring E] (a b : E) :
    a*b-1 = a*(b-1) + (a-1) := by rw [mul_sub, mul_one, sub_add_sub_cancel]

theorem thermal_zero {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : ThermalTransfer H) (hp : 0 < p) : thermalSq T p 0 = 0 := by
  exact le_antisymm ((thermalSq_le T hp 0).trans (by simp)) (thermalSq_nonneg T hp 0)

/-- The error stays small on a whole bounded neighborhood, including
the time-reversed insertion. -/
theorem thermal_layer (hβ : 0 ≤ β) (hp : 3 ≤ p) {s : Finset (Edge L)} (hs : s.card ≤ n)
    (hq : Central q) (ha : Near δ q) :
    thermalSq (transfer 2 (cube L) hβ) p (layer s hq - 1) ≤
      10^n * ((1+modulus β)*δ)^2 := by
  let T := transfer 2 (cube L) hβ
  have hp' : 0 < p := by omega
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 10) hs) (sq_nonneg _))
  clear hs
  induction s using Finset.induction_on with
  | empty =>
    rw [layer_empty, sub_self (1 : Op L), thermal_zero _ hp']
    positivity
  | @insert e s he ih =>
    have h1 : layer (insert e s) hq - 1 =
        linkOp e hq * (layer s hq - 1) + (linkOp e hq - 1) := by
      rw [layer_insert he]
      exact product_sub_one (linkOp e hq) (layer s hq)
    rw [h1, Finset.card_insert_of_notMem he, pow_succ']
    apply (thermalSq_double T hp' _ _).trans
    have h2 := (thermalSq_product T hp' (linkOp e hq) (layer s hq - 1)).trans
      (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) ((linkOp_bound e hq).trans ha.bound) 2)
        ih (thermalSq_nonneg T hp' _) (by norm_num))
    have h3 := thermal_link hβ hp e hq ha
    have h4 := mul_le_mul_of_nonneg_right (one_le_pow₀ (n := s.card)
      (by norm_num : (1:ℝ) ≤ 10)) (sq_nonneg ((1+modulus β)*δ))
    linarith

end TruthMines.ThermalPressure
