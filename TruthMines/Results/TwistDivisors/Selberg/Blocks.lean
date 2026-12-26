module

public import TruthMines.Results.TwistDivisors.Selberg.Criterion
public import TruthMines.Results.TwistDivisors.Polar.Family

/-! # Exact membership sets of both factors and of their product -/

@[expose] public section
noncomputable section

namespace TruthMines.Results.TwistDivisors.Selberg

open TruthMines.Results.HybridDensity
open Complex Filter Set Topology
open scoped ComplexConjugate

open Arch Polar ArithmeticFunction

variable {n L : ℕ} {c : ℝ} {A : Step c} {f g : Coeff}

lemma finite {u : ℂ → ℂ} (h : ∃ K : ℝ, 0 < K ∧ ∀ M : ℝ, 0 ≤ M →
    ∀ s : ℂ, |s.re| ≤ M → ‖u s‖ ≤ Real.exp (K * Growth.scale M)) :
    FiniteOrder u := by
  obtain ⟨K,hK,h⟩ := h
  refine ⟨K,2,hK,fun s => (h _ (norm_nonneg _) s (abs_re_le_norm s)).trans (Real.exp_le_exp.mpr ?_)⟩
  rw [Growth.scale,sq]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (by linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 2 + ‖s‖)]) (by positivity)) hK.le

lemma block_equation (R : Realized n L A) (i : Twist) (hi : A.a i = 0) (s : ℂ) :
    R.moved i s = sign n i * conj (R.moved i (1-conj s)) := by
  rw [Realized.moved,ite_eq_left hi,R.Lam_fe i s,← R.Lam_conj]
  simp

lemma active (R : Realized n L A) (he : Even n) (hf : Represents R f)
    (hc : Tiny c) (i : Twist) (hi : A.a i ≠ 0) : ¬ Member (twist f i) := by
  intro h
  let z : ℂ := 1/2 + A.a i
  have hl : z.re = 1/2 + A.a i := by simp [z]
  have hr : (1 - conj z).re = 1/2 - A.a i := by rw [sub_re,one_re,conj_re,hl]; ring
  have ha := abs_le.mp (A.narrow hc.narrow i)
  have h₀ := (R.zeros he i (show z.re ≠ 1/2 by rw [hl];simpa using hi)).mpr rfl
  have h₁ := must_reflect h (Normalization.many i L n) (R.entire i) (hf.agrees i)
    (by linarith : 0 < z.re) (by linarith) h₀
  have heq := (R.zeros he i (show (1-conj z).re ≠ 1/2 by rw [hr];simpa using hi)).mp h₁
  have hz : (1-conj z).re = z.re := congrArg Complex.re heq
  exact hi (by linarith)

theorem block_member (R : Realized n L A) (he : Even n) (hf : Represents R f)
    (hc : Tiny c) (i : Twist) : Member (twist f i) ↔ A.a i = 0 :=
  ⟨fun h => Classical.byContradiction (fun hi => active R he hf hc i hi h),
   fun hi => membership (Normalization.many i L n) (hf.data i) (R.entire i)
    (finite (Growth.bound R he i)) (hf.agrees i) (sign_norm n i) (block_equation R i hi)⟩

variable {R : Realized 8 L A} {T : Realized 12 (L+8) A.neg}

theorem agree (hf : Represents R f) (hg : Represents T g) (i : Twist)
    (s : ℂ) (hs : 1 < s.re) :
    pair R T i s = arch L i s * LSeries (twist (f*g) i) s := by
  rw [pair,Pi.mul_apply,hf.agrees i s hs,hg.agrees i s hs,mul_mul_mul_comm,G_product,
    twist_mul,LSeries_mul' ((hf.data i).converges s hs) ((hg.data i).converges s hs)]

theorem all (hf : Represents R f) (hg : Represents T g) (i : Twist) :
    Member (twist (f*g) i) := by
  have hr : Series (twist (f*g) i) := by
    rw [twist_mul]
    exact (hf.data i).mul (hg.data i)
  refine membership (Normalization.combined i L) hr (pair_entire R T i)
    (finite (Growth.both R T i)) (agree hf hg i) (ε := gauss i^40) (by
      rw [norm_pow,gauss_unit,one_pow]) (fun s => ?_)
  rw [pair_equation R T i s,← pair_conjugate]
  simp

end TruthMines.Results.TwistDivisors.Selberg
