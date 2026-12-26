module

public import TruthMines.Results.OpenErnstMap.Polynomial
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section
open Filter Set Real
open scoped ContDiff Topology
open TruthMines.Results.SmoothExtremalKerrUniqueness
open TruthMines.Results.StationaryPrehorizonClosure
open TruthMines.Results.ErnstFiberRigidity

namespace TruthMines.Results.OpenErnstMap

/-! # Two angular frequencies and opposite signs -/

open scoped ComplexConjugate

def profile (b e : ℂ) (k : ℕ) (d : ℝ) (z : ℂ) : ℂ :=
  d * (‖z‖ : ℂ)^2 * (b*z^k - conj (b*z^k) / (k+1:ℂ)) + e*z^(k+2)

lemma profile_identity (a b e : ℂ) (k : ℕ) (d : ℝ) (w : Plane) :
    correction a b k d w + e * lin a w^(k+2) = profile b e k d (lin a w) := by
  unfold profile correction cross mon
  rw [← Complex.mul_conj']
  simp only [zero_add,one_mul,map_mul,map_pow,pow_succ]
  ring

lemma profile_scale (b e : ℂ) (k : ℕ) (d : ℝ) (z : ℂ) {r : ℝ} (hr : 0 ≤ r) :
    profile b e k d (r • z) = (r^(k+2)) • profile b e k d z := by
  unfold profile
  rw [norm_smul,Real.norm_of_nonneg hr]
  simp only [Complex.real_smul, Complex.ofReal_mul,Complex.ofReal_pow,mul_pow,map_mul,
    map_pow,Complex.conj_ofReal,pow_add]
  ring

def coeff (d : ℝ) (k : ℕ) := d * (1 + 1 / (k+1:ℝ))

lemma profile_im (b e : ℂ) (k : ℕ) (d : ℝ) (z : ℂ) :
    (profile b e k d z).im = coeff d k * ‖z‖^2 * (b*z^k).im + (e*z^(k+2)).im := by
  have hh : (k+1:ℂ) = ((k+1:ℝ):ℂ) := by simp
  rw [profile,hh,← Complex.ofReal_pow,← Complex.ofReal_mul,Complex.add_im,Complex.mul_im,
    Complex.ofReal_im,Complex.ofReal_re,zero_mul,add_zero,Complex.sub_im]
  rw [div_eq_mul_inv,← Complex.ofReal_inv]
  simp only [Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re,Complex.conj_im]
  unfold coeff
  ring

lemma angle_flip (k : ℕ) (hk : 0 < k) :
    ∃ α : ℂ, ‖α‖ = 1 ∧ α ^ (k+2) = -1 ∧ 1 + α^k ≠ 0 := by
  let t : ℝ := π / (k+2:ℝ)
  let α := Complex.exp (t * Complex.I)
  have hn : (k+2:ℝ) * t = π := mul_div_cancel₀ _ (by positivity)
  have he : α^(k+2) = -1 := by
    unfold α
    rw [← Complex.exp_nat_mul, ← mul_assoc, ← Complex.ofReal_natCast,
      ← Complex.ofReal_mul,show (↑(k+2:ℕ) : ℝ) = k+2 by simp,hn]
    exact Complex.exp_pi_mul_I
  have hp : 0 < α.im := by
    have ht : 0 < t := by unfold t; positivity
    have hb : t < π := by
      have hv : (0:ℝ) < k := by exact_mod_cast hk
      nlinarith only [hn,ht,mul_pos hv ht]
    simpa [α, Complex.exp_im] using Real.sin_pos_of_pos_of_lt_pi ht hb
  refine ⟨α, Complex.norm_exp_ofReal_mul_I _, he, ?_⟩
  intro hz
  have ha : α^k = -1 := by linear_combination hz
  rw [pow_add,ha,neg_mul,one_mul,neg_inj] at he
  rcases sq_eq_one_iff.mp he with h|h <;> rw [h] at hp <;> simp at hp

lemma choose_phase {k : ℕ} (hk : 0 < k) {a : ℂ} (ha : a ≠ 0) {s : ℝ} (hs : s ≠ 0) :
    ∃ z : ℂ, z ≠ 0 ∧ (a * z^k).im = s := by
  let q := (s:ℂ) * Complex.I / a
  have hq : q ≠ 0 := div_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr hs)
    Complex.I_ne_zero) ha
  have ht : (k:ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  refine ⟨Complex.exp (Complex.log q / k),Complex.exp_ne_zero _,?_⟩
  rw [← Complex.exp_nat_mul,mul_div_cancel₀ _ ht,Complex.exp_log hq,
    show a*q = (s:ℂ)*Complex.I from mul_div_cancel₀ _ ha]
  simp

lemma profile_sign {k : ℕ} (hk : 0 < k) {b : ℂ} (hb : b ≠ 0) {d : ℝ} (hd : d ≠ 0)
    (e : ℂ) {s : ℝ} (hs : s ≠ 0) :
    ∃ z : ℂ, 0 < s * (profile b e k d z).im := by
  obtain ⟨α,hα,he,hf⟩ := angle_flip k hk
  have hc : coeff d k ≠ 0 := mul_ne_zero hd (ne_of_gt (by positivity))
  obtain ⟨z,hz,hq⟩ := choose_phase hk (mul_ne_zero hb hf) (mul_ne_zero hs hc)
  have hi : (b*z^k).im + (b*(α*z)^k).im = s * coeff d k := by
    rw [← Complex.add_im, mul_pow, ← hq]
    congr 1
    ring
  have hj : e*(α*z)^(k+2) = -(e*z^(k+2)) := by rw [mul_pow,he]; ring
  have hu : 0 < s * (profile b e k d z).im + s * (profile b e k d (α*z)).im := by
    rw [profile_im,profile_im,hj,Complex.neg_im,norm_mul,hα,one_mul]
    have hn := mul_pos (sq_pos_of_ne_zero (mul_ne_zero hs hc)) (sq_pos_of_ne_zero
      (norm_ne_zero_iff.mpr hz))
    rw [← hi] at hn
    rw [← mul_add]
    calc
      _ = (s * coeff d k) * ((b*z^k).im + (b*(α*z)^k).im) * ‖z‖^2 := by ring
      _ > 0 := by rw [← hi,← sq]; exact hn
  by_cases h : 0 < s * (profile b e k d z).im
  · exact ⟨z,h⟩
  exact ⟨α*z,by linarith⟩

end TruthMines.Results.OpenErnstMap
end
