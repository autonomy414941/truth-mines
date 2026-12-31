module

public import TruthMines.Results.AverageTrace.Blend

/-!
# Error control when multiplying Fourier approximations
-/

@[expose] public section

namespace TruthMines.Results.AverageTrace

noncomputable section

open TruthMines.Core.InformationTheory.FiniteExperiment TruthMines.Core.InformationTheory.DeletionChannel.Trace Finset Real
open scoped ComplexConjugate

variable {σ : Type} [Inhabited σ] [Marks σ]
variable {x y w : List σ} {p : Parameter} {i j k l m n N R r s d : ℕ}
variable {a b c t u δ E B L : ℝ} {z v q : ℂ}
variable {f g h : List σ → ℂ} {α β γ : ℂ}
variable {P Q : MarkOn σ}
variable {W : ℕ → ℝ}
variable {S U : List (Tone σ)} {T : Tone σ}
variable {G : List (Gate σ)} {g₀ : Gate σ}
variable {A C D : Curve σ} {ν : ℂ}
variable {M : ℝ}

def Close (M : ℝ) (k : ℕ) (z v : ℂ) :=
  ‖z‖ ≤ exp (k*M) ∧ ‖v‖ ≤ exp (k*M) ∧ ‖z-v‖ ≤ k*exp (((k:ℝ)-6)*M)

lemma Close.mul (h : Close M k z v) (h' : Close M l α β) : Close M (k+l) (z*α) (v*β) := by
  unfold Close
  rw [Nat.cast_add,add_mul,exp_add,norm_mul,norm_mul]
  refine ⟨mul_le_mul h.1 h'.1 (norm_nonneg _) (exp_pos _).le,
    mul_le_mul h.2.1 h'.2.1 (norm_nonneg _) (exp_pos _).le,?_⟩
  rw [show z*α-v*β = (z-v)*α+v*(α-β) by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul]
  refine (add_le_add (mul_le_mul h.2.2 h'.1 (norm_nonneg _) (by positivity))
    (mul_le_mul h.2.1 h'.2.2 (norm_nonneg _) (exp_pos _).le)).trans_eq ?_
  rw [mul_assoc,← exp_add,mul_left_comm (exp (k*M)),← exp_add]
  ring_nf

def Cover (N : ℕ) (b δ : ℝ) (r k : ℕ) (M : ℝ) (A : Curve σ) :=
  ∃ C, Blend N b δ r k M C ∧
    ∀ x : List σ, x.length = N → ∀ j < N, Close M k (A x j) (C x j)

lemma Cover.mul (h : Cover N b δ r k M A) (h' : Cover N b δ s l M C) (hb : 0 ≤ b) (hδ : 0 ≤ δ) :
    Cover N b δ (r+s) (k+l) M (fun x j => A x j*C x j) := by
  obtain ⟨D,hD,he⟩ := h
  obtain ⟨F,hF,hg⟩ := h'
  exact ⟨_,hD.mul hF hb hδ,fun x hx j hj => (he x hx j hj).mul (hg x hx j hj)⟩

lemma Cover.one (N : ℕ) (b δ M : ℝ) :
    Cover (σ := σ) N b δ 0 0 M (fun _ _ => 1) :=
  ⟨_,Blend.one N b δ M,by simp [Close]⟩

omit [Inhabited σ] [Marks σ] in
lemma survey_stable (h : Pairing x y N d) (hb : 0 ≤ b) (hv : ‖ν‖ = 1)
    (hu : ∀ x : List σ, x.length = N → ∀ j < N, Close M k (A x j) (C x j)) :
    ‖survey N d b ν x y A-survey N d b ν x y C‖ ≤ 2*N*(k*exp (((k:ℝ)-6)*M)) := by
  rw [survey,survey,← sum_sub_distrib]
  let L := k*exp (((k:ℝ)-6)*M)
  have hl : 0 ≤ L := by unfold L; positivity
  refine le_trans (b := ((N-d:ℕ):ℝ)*(L+L)) ?_ ?_
  · apply sum_norm_range
    intro i hi
    have hh : d+i < N := by omega
    rw [← mul_sub,sub_sub_sub_comm,norm_mul,norm_mul,norm_pow,norm_pow,hv,one_pow,mul_one,
      Complex.norm_real,Real.norm_eq_abs,abs_of_pos (exp_pos _)]
    refine (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (exp_pos _).le
      (exp_le_one_iff.mpr (by linarith)))).trans ?_
    exact (norm_sub_le _ _).trans (add_le_add (hu x h.left _ hh).2.2 (hu y h.right _ hh).2.2)
  refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le N d))
    (add_nonneg hl hl)).trans_eq ?_
  unfold L
  ring

lemma Mode.pivot (h : Mode N b δ r k A) (hh : Pairing x y N d)
    (hb : 0 ≤ b) (hδ : 0 ≤ δ) (hk : k ≤ 4) (hr : r ≤ R)
    (hv : ‖ν‖ = 1) (hf : ‖1-ν‖ ≤ b)
    (hg : exp (-E) ≤ ‖survey N d b ν x y A‖) : Pivot x y N d b δ R E := by
  obtain ⟨z,P,hz,hf',hP,hA⟩ := h
  have he : survey N d b ν x y A = survey N d b ν x y (fun u j => z^j*readAt P u j) := by
    apply sum_congr rfl
    intro i hi
    have hu : d+i < N := by have := mem_range.mp hi; omega
    rw [hA x hh.left _ hu,hA y hh.right _ hu]
  have hn : ‖ν*z‖ = 1 := by rw [norm_mul,hv,hz,one_mul]
  rw [he,survey_pure,norm_mul,norm_pow,hn,one_pow,one_mul] at hg
  refine ⟨P,ν*z,hP.weaken hb le_rfl hδ hr,hn,(freq_mul hv).trans ?_,hg⟩
  have hk' : (k:ℝ) ≤ 4 := by exact_mod_cast hk
  linarith [mul_le_mul_of_nonneg_right hk' hb]

lemma Cover.pivot (h : Cover N b δ r k M A) (hh : Pairing x y N d)
    (hb : 0 ≤ b) (hδ : 0 ≤ δ) (hk : k ≤ 4) (hr : r ≤ R)
    (hv : ‖ν‖ = 1) (hf : ‖1-ν‖ ≤ b)
    (hM : 10 ≤ M) (hN : 2*N ≤ exp (M/2))
    (hg : exp (-M) < ‖survey N d b ν x y A‖) : Pivot x y N d b δ R (6*M) := by
  by_contra hn
  obtain ⟨C,hC,he⟩ := h
  have hu := hC.survey_bound hh (ν := ν) (t := exp (-(6*M)))
    (fun _ hw => le_of_not_ge (fun hg => hn (hw.pivot hh hb hδ hk hr hv hf hg))) (exp_pos _).le
  have ht := survey_stable hh hb hv he
  have hk' : (k:ℝ) ≤ 4 := by exact_mod_cast hk
  have hc : ‖survey N d b ν x y C‖ ≤ exp (-(2*M)) := by
    rw [← exp_add] at hu
    exact hu.trans (exp_le_exp.mpr (by nlinarith))
  have hd : ‖survey N d b ν x y A-survey N d b ν x y C‖ ≤ exp (-(3*M/2)+4) := by
    have h₁ := ht.trans (mul_le_mul hN
      (mul_le_mul_of_nonneg_right hk' (exp_pos _).le) (by positivity) (exp_pos _).le)
    rw [mul_left_comm,← exp_add] at h₁
    exact h₁.trans (times_exp (by nlinarith))
  have he' := norm_le_norm_sub_add (survey N d b ν x y A) (survey N d b ν x y C)
  have hc' := hc.trans (exp_le_exp.mpr (show -(2*M) ≤ -(3*M/2)+4 by linarith))
  exact hg.not_ge (he'.trans ((add_le_add hd hc').trans (exp_twice (by linarith))))

end

end TruthMines.Results.AverageTrace
