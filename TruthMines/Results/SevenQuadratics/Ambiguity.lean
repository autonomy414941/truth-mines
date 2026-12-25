module

public import TruthMines.Results.SevenQuadratics.Gram
public import TruthMines.Results.SevenQuadratics.Pair

/-! The absolute ambiguity function, its vertical square bound, and dense
differences of large values. -/

@[expose] public section

open Finset ZMod
open scoped Classical ComplexConjugate
noncomputable section

namespace TruthMines.Results.SevenQuadratics

variable {q K : ℕ} [NeZero q] {f : ZMod q → ℂ}

lemma qpos (q : ℕ) [NeZero q] : 0 < (q : ℝ) := by exact_mod_cast NeZero.pos q

lemma ortho (a : ZMod q) :
    ∑ r : ZMod q, stdAddChar (r*a) = if a = 0 then (q : ℂ) else 0 := by
  rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar q), ZMod.card]
  split <;> simp

lemma char_sub (x y : ZMod q) :
    stdAddChar (x-y) = stdAddChar x * conj (stdAddChar y) := by
  rw [sub_eq_add_neg, AddChar.map_add_eq_mul, AddChar.map_neg_eq_conj]

lemma parseval (f : ZMod q → ℂ) :
    ∑ r : ZMod q, ‖∑ x : ZMod q, f x * stdAddChar (r*x)‖^2 =
    (q : ℝ) * ∑ x, ‖f x‖^2 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, expand_sq, Complex.ofReal_mul, Complex.ofReal_natCast]
  rw [sum_comm, mul_sum]
  apply sum_congr rfl
  intro x _
  rw [sum_comm]
  have he (y : ZMod q) : ∑ r : ZMod q,
       f x * stdAddChar (r*x) * conj (f y * stdAddChar (r*y)) =
      f x * conj (f y) * (if x=y then (q : ℂ) else 0) := by
    rw [show (if x=y then (q : ℂ) else 0) = ∑ r : ZMod q, stdAddChar (r*(x-y)) by
      simp only [ortho,sub_eq_zero], mul_sum]
    refine sum_congr rfl fun r _ ↦ ?_
    rw [map_mul (starRingEnd ℂ), mul_sub, char_sub]
    ring
  simp_rw [he]
  rw [ofReal_norm_sq]
  simp [mul_comm]

def timeFreq (f : ZMod q → ℂ) (z : Plane (ZMod q)) (x : ZMod q) : ℂ :=
  f (x+z.1) * stdAddChar (z.2*x)

def ambSum (f : ZMod q → ℂ) (z : Plane (ZMod q)) : ℂ :=
  ∑ x : ZMod q, timeFreq f z x * conj (f x)

def amb (f : ZMod q → ℂ) (z : Plane (ZMod q)) : ℝ := ‖ambSum f z‖ / q

lemma amb_nonneg (f : ZMod q → ℂ) (z) : 0 ≤ amb f z :=
  div_nonneg (norm_nonneg _) (Nat.cast_nonneg _)

lemma amb_scale (f : ZMod q → ℂ) (z) : ‖ambSum f z‖ = (q : ℝ) * amb f z := by
  rw [amb,mul_div_cancel₀ _ (qpos q).ne']

lemma amb_transform (f : ZMod q → ℂ) (u v : ZMod q) :
    ambSum f (u,v) = ∑ x : ZMod q, (f (x+u) * conj (f x)) * stdAddChar (v*x) := by
  unfold ambSum
  refine sum_congr rfl fun x _ ↦ ?_
  simp only [timeFreq]
  ring

lemma amb_sq (hf : ∀ x, ‖f x‖ ≤ 1) (u : ZMod q) :
    ∑ v : ZMod q, (amb f (u,v)) ^ 2 ≤ 1 := by
  simp only [amb, div_pow, ← sum_div, amb_transform]
  rw [parseval, div_le_iff₀ (pow_pos (qpos q) _), one_mul, sq (q : ℝ)]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  calc
    _ ≤ ∑ _x : ZMod q, (1:ℝ)^2 := by
      apply sum_le_sum
      intro x _
      rw [norm_mul,Complex.norm_conj]
      exact pow_le_pow_left₀ (by positivity)
        ((mul_le_of_le_one_left (norm_nonneg _) (hf _)).trans (hf _)) _
    _ = _ := by simp [ZMod.card]

lemma amb_le (hf : ∀ x, ‖f x‖ ≤ 1) (z : Plane (ZMod q)) : amb f z ≤ 1 := by
  apply (sq_le_sq₀ (amb_nonneg _ _) zero_le_one).mp
  rw [one_pow]
  exact (single_le_sum (f := fun v ↦ amb f (z.1,v)^2) (fun _ _ ↦ sq_nonneg _)
    (mem_univ z.2)).trans (amb_sq hf z.1)

lemma amb_inner (f : ZMod q → ℂ) (a b : Plane (ZMod q)) :
    ‖∑ x : ZMod q, timeFreq f a x * conj (timeFreq f b x)‖ = (q : ℝ) * amb f (a-b) := by
  have he : ∑ x : ZMod q, timeFreq f a x * conj (timeFreq f b x) =
      stdAddChar (-((a.2-b.2)*b.1)) * ambSum f (a-b) := by
    rw [ambSum,mul_sum]
    apply Fintype.sum_equiv (Equiv.addRight b.1)
    intro x
    rw [show (Equiv.addRight b.1) x = x+b.1 by rfl]
    simp only [timeFreq, Prod.fst_sub, Prod.snd_sub, map_mul]
    rw [show x+b.1+(a.1-b.1) = x+a.1 by ring]
    have hc : stdAddChar (-((a.2-b.2)*b.1)) * stdAddChar ((a.2-b.2)*(x+b.1)) =
        stdAddChar (a.2*x) * conj (stdAddChar (b.2*x)) := by
      rw [← AddChar.map_add_eq_mul, ← char_sub]
      congr 1
      ring
    calc
      _ = (stdAddChar (a.2*x) * conj (stdAddChar (b.2*x))) *
          (f (x+a.1) * conj (f (x+b.1))) := by ring
      _ = _ := by rw [← hc]; ring
  rw [he,norm_mul,AddChar.norm_apply,one_mul,amb_scale]

lemma amb_gram {α : Type} (s : Finset α) (F : α → Plane (ZMod q))
    (hf : ∀ x, ‖f x‖ ≤ 1) :
    (∑ a ∈ s, amb f (F a))^2 ≤ ∑ a ∈ s, ∑ b ∈ s, amb f (F a - F b) := by
  have h := gram_bound s univ (fun a ↦ timeFreq f (F a)) f (fun x _ ↦ hf x)
  change (∑ a ∈ s, ‖ambSum f (F a)‖)^2 ≤ _ at h
  simp_rw [amb_scale, amb_inner] at h
  rw [card_univ,ZMod.card,← mul_sum,mul_pow] at h
  apply le_of_mul_le_mul_left _ (pow_pos (qpos q) 2)
  refine h.trans_eq ?_
  simp only [sq (q : ℝ),mul_assoc,mul_sum]

def spectrum (f : ZMod q → ℂ) (K : ℕ) : Finset (Plane (ZMod q)) :=
  univ.filter fun z ↦ 1 ≤ (K:ℝ) * amb f z

lemma mem_spectrum (z : Plane (ZMod q)) :
    z ∈ spectrum f K ↔ 1 ≤ (K : ℝ) * amb f z := by simp [spectrum]

lemma thin_spectrum (hf : ∀ x, ‖f x‖ ≤ 1) (K : ℕ) : Thin (spectrum f K) (K^2) := by
  intro u
  let T := {z ∈ spectrum f K | z.1 = u}
  have hh : ∑ z ∈ T, (amb f z)^2 ≤ 1 := by
    have he : ∑ z ∈ T, (amb f z)^2 = ∑ v ∈ T.image Prod.snd, (amb f (u,v))^2 := by
      refine sum_bij' (fun z _ ↦ z.2) (fun v _ ↦ (u,v)) ?_ ?_ ?_ ?_ ?_
      · exact fun _ h ↦ mem_image_of_mem _ h
      · intro v hv
        obtain ⟨z,hz,rfl⟩ := mem_image.mp hv
        rw [← (mem_filter.mp hz).2]
        exact hz
      · intro z hz
        rw [← (mem_filter.mp hz).2]
      · exact fun _ _ ↦ rfl
      · intro z hz
        rw [← (mem_filter.mp hz).2]
    rw [he]
    exact (sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun _ _ _ ↦ sq_nonneg _)).trans (amb_sq hf u)
  have hc : (#T : ℝ) ≤ (K:ℝ)^2 := by
    calc
      _ = ∑ _ ∈ T, (1:ℝ)^2 := by simp
      _ ≤ ∑ z ∈ T, ((K : ℝ) * amb f z)^2 :=
        sum_le_sum fun z hz ↦ pow_le_pow_left₀ zero_le_one
          ((mem_spectrum _).mp (mem_filter.mp hz).1) _
      _ = (K:ℝ)^2 * ∑ z ∈ T, amb f z ^ 2 := by simp only [mul_pow,mul_sum]
      _ ≤ _ := mul_le_of_le_one_right (sq_nonneg _) hh
  exact_mod_cast hc

end TruthMines.Results.SevenQuadratics
