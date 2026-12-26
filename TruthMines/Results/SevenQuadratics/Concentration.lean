module

public import TruthMines.Results.SevenQuadratics.Ambiguity
public import TruthMines.Results.SevenQuadratics.Selection

/-! A uniform power bound for the parameter sets on which all five
time-frequency correlations are large. -/

@[expose] public section

open Finset
open scoped Classical
noncomputable section

namespace TruthMines.Results.SevenQuadratics

variable {q K : ℕ} [NeZero q] {Q : Form} {E : Finset (Param (ZMod q))}

lemma amb_dense {α : Type} {f : ZMod q → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1) (hk : 2 ≤ K)
    (F : α → Plane (ZMod q)) (s : Finset α) (h : ∀ x ∈ s, 1 ≤ (K:ℝ) * amb f (F x)) :
    #s ^ 2 ≤ K^3 * ∑ x ∈ s, #{y ∈ s | F y - F x ∈ spectrum f (K^3)} := by
  let T (x) := s.filter fun y ↦ F y - F x ∈ spectrum f (K^3)
  have hk' : (2:ℝ) * K^2 ≤ (K:ℝ)^3 := by
    rw [pow_succ' (K:ℝ) 2]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hk) (by positivity)
  have ha (z) :
      2 * (K:ℝ)^2 * amb f z ≤ 1 + (K:ℝ)^3 * (if z ∈ spectrum f (K^3) then 1 else 0 : ℝ) := by
    by_cases hz : z ∈ spectrum f (K^3)
    · rw [ite_eq_left hz, mul_one]
      have h' := mul_le_of_le_one_right (show 0 ≤ 2*(K:ℝ)^2 by positivity) (amb_le hf z)
      linarith
    rw [ite_eq_right hz, mul_zero, add_zero]
    have hn := lt_of_not_ge (mt (mem_spectrum z).mpr hz)
    push_cast at hn
    exact (mul_le_mul_of_nonneg_right hk' (amb_nonneg _ _)).trans hn.le
  have hh (x : α) : 2*(K:ℝ)^2 * ∑ y ∈ s, amb f (F y - F x) ≤
      (#s:ℝ) + (K:ℝ)^3 * #(T x) := by
    rw [mul_sum]
    refine (sum_le_sum (fun y _ ↦ ha (F y - F x))).trans_eq ?_
    rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, mul_one]
    simp only [T, card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  have h0 : (#s:ℝ) ≤ (K:ℝ) * ∑ x ∈ s, amb f (F x) := by
    rw [mul_sum]
    simpa using sum_le_sum h
  have hb : 2 * (#s:ℝ)^2 ≤ (#s:ℝ)^2 + (K:ℝ)^3 * ∑ x ∈ s, (#(T x) : ℝ) := by
    calc
      _ ≤ 2 * ((K:ℝ) * ∑ x ∈ s, amb f (F x))^2 := by gcongr
      _ = 2 * (K:ℝ)^2 * (∑ x ∈ s, amb f (F x))^2 := by ring
      _ ≤ 2 * (K:ℝ)^2 * ∑ x ∈ s, ∑ y ∈ s, amb f (F x - F y) :=
        mul_le_mul_of_nonneg_left (amb_gram s F hf) (by positivity)
      _ ≤ ∑ x ∈ s, ((#s:ℝ) + (K:ℝ)^3 * #(T x)) := by
        rw [sum_comm, mul_sum]
        exact sum_le_sum fun x _ ↦ hh x
      _ = _ := by rw [sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum,sq]
  have hc : (#s:ℝ)^2 ≤ (K:ℝ)^3 * ∑ x ∈ s, (#(T x) : ℝ) := by linarith
  change #s ^ 2 ≤ K^3 * ∑ x ∈ s, #(T x)
  exact_mod_cast hc

/-- All five correlations are large on `E`, with a common threshold. -/
def Resonant (Q : Form) (f : I → ZMod q → ℂ) (K : ℕ) (p : Param (ZMod q)) : Prop :=
  ∀ i, 1 ≤ (K : ℝ) * amb (f i) (Q.obs i p)

lemma concentrated_of_large (hK : Q.height ≤ K) (ht : #q.divisors ≤ K)
    (hg : ∀ p ∈ E, Q.good p) {f : I → ZMod q → ℂ} (hf : ∀ i x, ‖f i x‖ ≤ 1)
    (hr : ∀ p ∈ E, Resonant Q f K p) : Concentrated Q E K := by
  refine ⟨hK,ht,hg,?_,?_⟩
  · intro i
    refine (thin_spectrum (hf i) K).mono ?_ le_rfl
    intro z hz
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hz
    exact (mem_spectrum _).mpr (hr p hp i)
  intro i T hT
  refine ⟨spectrum (f i) (K^3), ?_, amb_dense (hf i) ((height_two Q).trans hK) (Q.obs i)
    T (fun x hx ↦ hr x (hT hx) i)⟩
  exact (thin_spectrum (hf i) (K^3)).card_le.trans_eq (by ring)

lemma few_resonances (hQ : Q.Generic) (hK : Q.height ≤ K) (ht : #q.divisors ≤ K)
    (hg : ∀ p ∈ E, Q.good p) {f : I → ZMod q → ℂ} (hf : ∀ i x, ‖f i x‖ ≤ 1)
    (hr : ∀ p ∈ E, Resonant Q f K p) (hc : Capped E (K*q))
    (hq : K ^ concentrationExp Q < q) :
    K * #E < q ^ 2 := by
  by_contra! h
  exact hq.not_ge (concentration_bound hQ (concentrated_of_large hK ht hg hf hr) hc h)

end TruthMines.Results.SevenQuadratics
