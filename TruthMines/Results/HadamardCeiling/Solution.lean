module

public import TruthMines.Results.HadamardCeiling.Statement
public import TruthMines.Results.HadamardCeiling.Expansion
public import TruthMines.Results.HadamardCeiling.Growth
public import TruthMines.Results.HadamardCeiling.Branches
import Mathlib.Data.Nat.Log
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section

namespace TruthMines.Results.HadamardCeiling

open Finset
open scoped BigOperators Classical

variable {I X : Type} [Fintype I] [PseudoMetricSpace X]

private abbrev Site (I : Type) (s : ℕ) := Fin (s+1) × I

private def horizontal (p : Layers I) (s : ℕ) : Equiv.Perm (Site I s) :=
  Equiv.prodCongrRight fun i => p i.val

private def vertical (I : Type) (s : ℕ) : Equiv.Perm (Site I s) :=
  Equiv.prodCongr (finRotate (s+1)) (Equiv.refl _)

private def overlay (H V : Equiv.Perm I) (Q : Fin 24 → Equiv.Perm I) :
    Fin 26 → Equiv.Perm I := Fin.cons H (Fin.cons V Q)

private theorem add_overlay (H V : Equiv.Perm I) :
    ∃ Q : Fin 24 → Equiv.Perm I, Expands (overlay H V Q) := by
  obtain ⟨Q,hQ⟩ := expander_layer I
  refine ⟨Q, fun S hS => (hQ S hS).trans (Nat.mul_le_mul_left _ (card_le_card ?_))⟩
  intro x hx
  obtain ⟨i, _, hi⟩ := mem_biUnion.mp hx
  exact mem_biUnion.mpr ⟨i.succ.succ, mem_univ _, by simpa only [overlay, Fin.cons_succ] using hi⟩

private theorem step_lower (H V : Equiv.Perm I) (Q : Fin 24 → Equiv.Perm I)
    (f : I → X) : drift f (f ∘ H) + drift f (f ∘ V) ≤
      26 * step (overlay H V Q) f := by
  have h : 26 * step (overlay H V Q) f =
      ∑ i, drift f (f ∘ overlay H V Q i) := by
    simpa only [Fintype.card_fin, Nat.cast_ofNat, step, drift, Function.comp_apply] using
      Fintype.card_mul_expect (fun i => drift f (f ∘ overlay H V Q i))
  rw [h, Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp only [overlay, Fin.cons_zero, Fin.cons_succ]
  exact add_le_add le_rfl
    (le_add_of_nonneg_right (sum_nonneg fun _ _ => drift_nonneg _ _))

variable {s : ℕ}

private def liftTime (F : Site I s → X) (t : ℕ) (x : I) : X :=
  F (⟨min t s, Nat.lt_succ_of_le (min_le_right _ _)⟩, x)

omit [Fintype I] [PseudoMetricSpace X] in
private theorem lift_time_eq (F : Site I s → X) {t : ℕ} (ht : t ≤ s) (x : I) :
    liftTime F t x = F (⟨t, by omega⟩,x) := by
  unfold liftTime
  simp [min_eq_left ht]

private theorem cost_to_cycle (p : Layers I) (F : Site I s → X) :
    energy p s (liftTime F) ≤ (s+1 : ℝ) *
      (drift F (F ∘ horizontal p s) + drift F (F ∘ vertical I s)) := by
  let h (i : Fin (s+1)) :=
    drift (fun x => F (i,x)) (fun x => F (i,p i.val x)) +
    drift (fun x => F (i,x)) (fun x => F (finRotate (s+1) i,x))
  have h0 : (𝔼 i, h i) =
      drift F (F ∘ horizontal p s) + drift F (F ∘ vertical I s) := by
    unfold h drift
    rw [expect_add_distrib]
    conv_rhs =>
      lhs
      rw [mean_prod]
    conv_rhs =>
      rhs
      rw [mean_prod]
    rfl
  have he : ∑ i, h i = (s+1 : ℝ) * (𝔼 i, h i) := by
    simpa using (Fintype.card_mul_expect h).symm
  rw [← h0, ← he, sum_fin_eq_sum_range, sum_range_succ]
  refine le_add_of_le_of_nonneg ?_ ?_
  · unfold energy
    refine le_of_eq (sum_congr rfl ?_)
    intro i hi
    have ht := mem_range.mp hi
    rw [dite_eq_left (by omega : i < s+1)]
    unfold row h drift
    simp only [Function.comp_apply, lift_time_eq F ht.le,
      lift_time_eq F (Nat.succ_le_of_lt ht), finRotate_of_lt ht]
  · rw [dite_eq_left (Nat.lt_succ_self s)]
    exact add_nonneg (drift_nonneg _ _) (drift_nonneg _ _)

private theorem all_vertices [Nonempty I] {p : Layers I} {C : ℝ} (hc : Controls p s C)
    (hX : Quadrilateral X) (F : Site I s → X) :
    pair F ≤ (2*C+8*s) * energy p s (liftTime F) := by
  let G : Site I s → X := fun z => liftTime F 0 z.2
  have hp : pair G = pair (liftTime F 0) := by
    unfold G pair
    simp only [mean_prod, Fintype.expect_const]
  have hd : drift F G ≤ (s:ℝ)*energy p s (liftTime F) := by
    unfold drift
    rw [mean_prod]
    refine expect_le univ_nonempty ?_
    intro t _
    refine le_trans ?_ (path_bound (Nat.le_of_lt_succ t.isLt) p (liftTime F))
    apply mean_le
    intro x
    unfold G
    rw [lift_time_eq F (Nat.le_of_lt_succ t.isLt), dist_comm]
  have h := pair_move F G (q := 1) (by norm_num)
  rw [hp] at h
  linarith only [h, hd, hc X hX (liftTime F)]


private theorem bits_linear (i : ℕ) : i ≤ bits i := by
  induction i with
  | zero => omega
  | succ i ih =>
    cases i with
    | zero => exact bits_one 1
    | succ j =>
      rw [bits]
      nlinarith [bits_one j]

private theorem order_bound (k s : ℕ) :
    2^k ≤ Fintype.card (Site (Word k) s) := by
  rw [Fintype.card_prod, Fintype.card_fin, word_card]
  exact Nat.le_mul_of_pos_left _ (by omega)

private theorem coefficient_bound {k s : ℕ} (hs : 1 ≤ s) (hs2 : s^2 ≤ k)
    {M C : ℝ} (hM : 1 ≤ M) (hC : 0 ≤ C) (hcs : C*s ≤ M*k) :
    (2*C+8*s)*(s+1)*26 ≤
      ((4*M+16)*26 / Real.log 2) * Real.log (Fintype.card (Site (Word k) s)) := by
  have hM' : 0 < M := by linarith
  have hlog := Real.log_le_log (by positivity : (0:ℝ) < 2^k)
    (show (2:ℝ)^k ≤ Fintype.card (Site (Word k) s) by exact_mod_cast order_bound k s)
  rw [Real.log_pow] at hlog
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h1 : (1:ℝ) ≤ s := by exact_mod_cast hs
  have h2 : (s:ℝ)^2 ≤ k := by exact_mod_cast hs2
  calc
    _ ≤ (2*C+8*s)*(2*s)*26 := by gcongr; linarith
    _ ≤ (4*M+16)*26*k := by linarith only [h2,hcs]
    _ = ((4*M+16)*26 / Real.log 2) * ((k:ℝ)*Real.log 2) := by field_simp
    _ ≤ _ := by gcongr


private theorem graph_bound {k s : ℕ} (hs : 1 ≤ s) (hs2 : s^2 ≤ k)
    {M C : ℝ} (hM : 1 ≤ M) (hC : 0 ≤ C) (hcs : C*s ≤ M*k)
    {p : Layers (Word k)} (hc : Controls p s C)
    (Q : Fin 24 → Equiv.Perm (Site (Word k) s))
    (hX : Quadrilateral X) (F : Site (Word k) s → X) :
    pair F ≤ ((4*M+16)*26 / Real.log 2) * Real.log (Fintype.card (Site (Word k) s)) *
      step (overlay (horizontal p s) (vertical (Word k) s) Q) F := by
  let P := overlay (horizontal p s) (vertical (Word k) s) Q
  have h0 : 0 ≤ step P F := expect_nonneg fun _ _ => drift_nonneg _ _
  have h1 := (cost_to_cycle p F).trans (mul_le_mul_of_nonneg_left
    (step_lower _ _ Q F) (by positivity))
  calc
    _ ≤ _ := all_vertices hc hX F
    _ ≤ (2*C+8*s)*((s+1)*(26*step P F)) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = ((2*C+8*s)*(s+1)*26)*step P F := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (coefficient_bound hs hs2 hM hC hcs) h0

public theorem optimal : Claim.optimal := by
  obtain ⟨M,hM,hstep⟩ := bounded_charges 33 le_rfl
  have hM' : 0 < M := by linarith
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨(4*M+16)*26 / Real.log 2, by positivity, ?_⟩
  intro N
  let i := N+33
  obtain ⟨p,hp⟩ := have_diagram i
  obtain ⟨Q,hQ⟩ := add_overlay (horizontal p (slots i)) (vertical (Word (bits i)) (slots i))
  refine ⟨Site (Word (bits i)) (slots i), inferInstance, _, ?_, hQ, ?_⟩
  · refine le_trans ?_ (order_bound _ _)
    exact (show N+2 ≤ i by unfold i; omega).trans
      ((bits_linear i).trans (Nat.lt_two_pow_self (n := bits i)).le)
  · intro X _ hX F
    have hi : 33 ≤ i := by unfold i; omega
    exact graph_bound (slots_one i) (slots_sq i (by omega)) hM (charge_nonneg i)
      (hstep i hi) hp Q hX F


private theorem label_length {N : ℕ} (hN : 2 ≤ N) :
    1 ≤ Nat.clog 2 N ∧ N ≤ 2^Nat.clog 2 N ∧ 2^Nat.clog 2 N ≤ 2*N ∧
    Real.sqrt (Nat.clog 2 N) ≤ Real.sqrt (2 / Real.log 2) * Real.sqrt (Real.log N) := by
  let k := Nat.clog 2 N
  have hk : 0 < k := Nat.clog_pos (by decide) hN
  have h0 : N ≤ 2^k := Nat.le_pow_clog (by decide) N
  have h1 : 2^k ≤ 2*N := by
    have he : 2^k = 2*2^k.pred := by rw [← pow_succ', show k.pred + 1 = k from Nat.succ_pred_eq_of_pos hk]
    rw [he]
    exact Nat.mul_le_mul_left _ (Nat.pow_pred_clog_lt_self (by decide) hN).le
  refine ⟨hk,h0,h1,?_⟩
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hn : (2:ℝ) ≤ N := by exact_mod_cast hN
  have hn' : (0:ℝ) < N := by linarith
  have h := Real.log_le_log (by positivity : (0:ℝ) < 2^k)
    (show (2:ℝ)^k ≤ 2*N by exact_mod_cast h1)
  rw [Real.log_pow, Real.log_mul (by norm_num) hn'.ne'] at h
  rw [← Real.sqrt_mul (by positivity)]
  apply Real.sqrt_le_sqrt
  rw [div_mul_eq_mul_div, le_div_iff₀ hl]
  change (k:ℝ)*Real.log 2 ≤ _
  linarith [Real.log_le_log (by norm_num : (0:ℝ) < 2) hn]

public theorem wire : Claim.wire := by
  obtain ⟨M,hM,h⟩ := Length.diagrams
  have hM' : 0 < M := by linarith
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨3*M * Real.sqrt (2 / Real.log 2), by positivity, ?_⟩
  intro N hN
  let k := Nat.clog 2 N
  obtain ⟨hk, h1, h2, h3⟩ := label_length hN
  obtain ⟨s,C,_,hC,⟨p,hp⟩,hs⟩ := h k hk
  let R := ⌈2*C⌉₊
  have hR : 2*C ≤ R := Nat.le_ceil _
  refine ⟨Word k, inferInstance, R*s, tile s p, by rw [word_card]; exact h1,
    by rw [word_card]; exact h2, ?_, ?_⟩
  · have hr : (R:ℝ) ≤ 3*C := by
      have hh : (R:ℝ) < 2*C + 1 := Nat.ceil_lt_add_one (by linarith)
      linarith
    rw [Nat.cast_mul, mul_assoc (3*M)]
    calc
      _ ≤ 3*C*s := by gcongr
      _ ≤ 3*M * Real.sqrt k := by linarith only [hs]
      _ ≤ _ := mul_le_mul_of_nonneg_left h3 (by positivity)
  · intro S X _ _ hX f r g
    exact Length.trivalent hp hC hR S hX f r g

end TruthMines.Results.HadamardCeiling
