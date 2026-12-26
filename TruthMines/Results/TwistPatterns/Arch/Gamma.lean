module

public import TruthMines.Results.TwistPatterns.Arch.Single
public import TruthMines.Results.TwistPatterns.Arch.Sign

/-! # Archimedean parameters of a block -/

@[expose] public section
noncomputable section

namespace TruthMines.Results.TwistPatterns.Arch

open TruthMines.Results.HybridDensity Reflection
open Complex Filter Set Topology
open scoped ComplexConjugate

open Finset

def shift (L j : ℕ) : ℝ := L + (j : ℝ) + 1 / 2

lemma shift_nonneg (L j : ℕ) : 0 ≤ shift L j := by unfold shift; positivity

def conductor (n : ℕ) (i : Twist) (s : ℂ) := (i.q : ℂ) ^ ((n : ℂ) * s)

def factors (n L : ℕ) (s : ℂ) :=
  ∏ j ∈ range n, Gammaℂ (s + (shift L j : ℂ))

def G (n L : ℕ) (i : Twist) : ℂ → ℂ := conductor n i * factors n L

lemma G_product (L : ℕ) (i : Twist) (s : ℂ) :
    G 8 L i s * G 12 (L + 8) i s = arch L i s := by
  have hq : (i.q : ℂ) ≠ 0 := by exact_mod_cast i.pos.ne'
  have h : factors 8 L s * factors 12 (L + 8) s = factors 20 L s := by
    unfold factors
    rw [show 20 = 8 + 12 by rfl, Finset.prod_range_add]
    congr 1
    apply Finset.prod_congr rfl
    intro j _
    simp only [shift, Nat.cast_add]
    congr 3
    ring
  rw [G, G, Pi.mul_apply, Pi.mul_apply, mul_mul_mul_comm, h, conductor, conductor,
    ← cpow_add _ _ hq, arch, factors]
  congr 1
  · push_cast
    ring_nf
  · apply Finset.prod_congr rfl
    intro j _
    simp only [shift, ofReal_add, ofReal_natCast, ofReal_div, ofReal_one, ofReal_ofNat]
    congr 1
    ring

lemma conductor_ne (n : ℕ) (i : Twist) (s : ℂ) : conductor n i s ≠ 0 :=
  cpow_ne_zero_iff.mpr (.inl (by exact_mod_cast i.pos.ne'))

lemma conductor_deriv (n : ℕ) (i : Twist) (s : ℂ) :
    HasDerivAt (conductor n i) (conductor n i s * log i.q * n) s := by
  have h : HasDerivAt (fun s : ℂ => (n : ℂ) * s) n s := by
    simpa using (hasDerivAt_id s).const_mul (n : ℂ)
  exact h.const_cpow (.inl (by exact_mod_cast i.pos.ne'))

lemma factors_ne (n L : ℕ) {s : ℂ} (hs : 0 < s.re) : factors n L s ≠ 0 :=
  prod_ne_zero_iff.mpr fun j _ => (gC_diff (shift_nonneg L j) hs).2

lemma factors_diff (n L : ℕ) {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ (factors n L) s :=
  .fun_finsetProd fun j _ => (gC_diff (shift_nonneg L j) hs).1

lemma G_regular (n L : ℕ) (i : Twist) {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ (G n L i) s ∧ G n L i s ≠ 0 :=
  ⟨(conductor_deriv n i s).differentiableAt.mul (factors_diff _ _ hs),
    mul_ne_zero (conductor_ne _ _ _) (factors_ne _ _ hs)⟩

lemma G_conj (n L : ℕ) (i : Twist) (s : ℂ) : G n L (dual i) s = conj (G n L i (conj s)) := by
  have ha : (i.q : ℂ).arg ≠ Real.pi := by rw [natCast_arg]; exact Real.pi_ne_zero.symm
  have e : (n : ℂ) * conj s = conj ((n : ℂ) * s) := by simp
  simp only [G, Pi.mul_apply, conductor, factors, dual, map_mul, map_prod]
  rw [e, cpow_conj _ _ ha, conj_natCast, conj_conj]
  congr 1
  exact Finset.prod_congr rfl fun j _ => by rw [← Gammaℂ_conj]; simp

def loss : ℝ := Real.log 2 + 1 + Real.eulerMascheroniConstant + Real.log (2 * Real.pi)

lemma shift_low {L : ℕ} (hL : 1 ≤ (L : ℝ)) (j : ℕ) {s : ℂ} (hs : 0 < s.re) :
    Real.log (L + |s.im|) - loss ≤
      (logDeriv (fun s => Gammaℂ (s + (shift L j : ℂ))) s).re := by
  let z := s + (shift L j : ℂ)
  have hz : (L : ℝ) ≤ z.re := by
    simp only [z, add_re, ofReal_re, shift]
    linarith [Nat.cast_nonneg (α := ℝ) j]
  have hz0 : 0 < ‖z‖ := by linarith [re_le_norm z]
  have hzi : z.im = s.im := by simp [z]
  have h : Real.log (L + |s.im|) ≤ Real.log 2 + Real.log ‖z‖ := by
    rw [← Real.log_mul (by norm_num) hz0.ne']
    apply Real.log_le_log (by positivity)
    linarith [re_le_norm z, abs_im_le_norm z, congrArg abs hzi]
  rw [gC_logDeriv (shift_nonneg L _) hs, add_re, neg_re, ofReal_re]
  unfold loss
  linarith [digamma_lower (hL.trans hz)]

lemma G_low (n : ℕ) {L : ℕ} (hL : 1 ≤ (L : ℝ)) (i : Twist) {s : ℂ} (hs : 0 < s.re) :
    n * (Real.log (i.q * (L + |s.im|)) - loss) ≤ (logDeriv (G n L i) s).re := by
  have he : logDeriv (conductor n i) s = (Real.log i.q : ℂ) * n := by
    rw [logDeriv_apply, (conductor_deriv _ _ _).deriv, ofReal_log (by positivity), ofReal_natCast]
    field_simp [conductor_ne n i s]
  rw [G, logDeriv_mul _ (conductor_ne _ _ _) (factors_ne _ _ hs)
    (conductor_deriv _ _ _).differentiableAt (factors_diff _ _ hs), he]
  unfold factors
  rw [logDeriv_fun_prod (fun j _ => (gC_diff (shift_nonneg L j) hs).2)
    (fun j _ => (gC_diff (shift_nonneg L j) hs).1), add_re, re_sum,
    mul_re, natCast_re, natCast_im, ofReal_re, ofReal_im, zero_mul, sub_zero,
    Real.log_mul (q_pos i).ne' (by positivity)]
  have h := Finset.sum_le_sum (s := range n) fun j _ => shift_low hL j hs
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h
  linarith

end TruthMines.Results.TwistPatterns.Arch
