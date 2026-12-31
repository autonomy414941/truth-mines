module

public import TruthMines.Results.AverageTrace.Translate
public import TruthMines.Results.AverageTrace.Spectrum

/-!
# Choosing the width and convolution order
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
variable {o h₀ D₀ J : ℕ}

lemma make_packets (hb : 0 < b) (hb' : b ≤ a) (ha : a ≤ 1/100)
    (hE : 10^40 ≤ E) (hf : exp (-(E/2)) ≤ b) :
    ∃ m l : ℕ, BoxWidth b l ∧ 10^26*E ≤ m ∧ (m:ℝ) ≤ 10^27*E ∧
      4*E ≤ a*(m*l:ℕ) ∧ ((2*(m*l)+1:ℕ):ℝ) ≤ exp E := by
  let m := ⌈10^26*E⌉₊
  let l := ⌈1/(100*b)⌉₊
  have hm : 10^26*E ≤ m := Nat.le_ceil _
  have hm' : (m:ℝ) ≤ 10^27*E := by
    have hh : (m:ℝ) < 10^26*E+1 := Nat.ceil_lt_add_one (by linarith)
    linarith
  have hl : 1/(100*b) ≤ l := Nat.le_ceil _
  have hl' : (l:ℝ) < 1/(100*b)+1 := Nat.ceil_lt_add_one (by positivity)
  have hlo : 1/100 ≤ b*l := by
    rw [div_le_iff₀ (by positivity)] at hl
    linarith
  have hhi : b*l ≤ 1/50 := by
    have hh := mul_le_mul_of_nonneg_left hl'.le hb.le
    rw [mul_add,show b*(1/(100*b)) = 1/100 by field_simp] at hh
    linarith
  have hwidth : 0 < l := by
    exact_mod_cast (show (0:ℝ) < l from (by positivity : 0 < 1/(100*b)).trans_le hl)
  refine ⟨m,l,⟨hb,hwidth,hlo,hhi⟩,hm,hm',?_,?_⟩
  · have hh := mul_le_mul_of_nonneg_right hb' (Nat.cast_nonneg (α := ℝ) l)
    rw [Nat.cast_mul]
    linarith [mul_le_mul_of_nonneg_left (hlo.trans hh) (Nat.cast_nonneg (α := ℝ) m)]
  have he : 10^28*E+1 ≤ exp (E/2) := by
    have hh := pow_le_pow_left₀ (show 0 ≤ E/4+1 by linarith) (add_one_le_exp (E/4)) 2
    rw [sq (exp _),← exp_add,show E/4+E/4 = E/2 by ring] at hh
    nlinarith
  have hu : (l:ℝ) ≤ exp (E/2) := by
    rw [exp_neg] at hf
    have ht := (mul_le_mul_of_nonneg_right hf (Nat.cast_nonneg l)).trans hhi
    rw [← div_eq_inv_mul,div_le_iff₀ (exp_pos _)] at ht
    linarith [exp_pos (E/2)]
  have hv := mul_le_mul hm' hu (Nat.cast_nonneg l) (by linarith)
  have hw := mul_le_mul_of_nonneg_right he (exp_pos (E/2)).le
  rw [← exp_add,show E/2+E/2 = E by ring] at hw
  push_cast
  linarith [add_one_le_exp (E/2),mul_nonneg (by linarith : 0 ≤ E) (exp_pos (E/2)).le]

lemma Pivot.weaker (h : Pivot x y N d a δ r E) (hL : E ≤ L) :
    Pivot x y N d a δ r L := by
  obtain ⟨P,v,hP,hv,hf,hg⟩ := h
  exact ⟨P,v,hP,hv,hf,(exp_le_exp.mpr (neg_le_neg hL)).trans hg⟩

/-- One step. The new radial scale b may be almost quadratic in
the old one. Only the rank and the logarithmic loss grow geometrically. -/
lemma Pivot.step (hp : Pivot x y N d a δ r E) (h : Pairing x y N d)
    (H : Room p a δ R N B) (hr : r ≤ R)
    (hb : 0 < b) (hb' : b ≤ a) (ha : a ≤ 1/100)
    (hd : 2*(b+10^7*a)^2 ≤ δ*b)
    (hE : 10^40 ≤ E) (hf : exp (-(E/2)) ≤ b) (hs : 2*(↑N+1)*B^r ≤ exp E) :
    Pivot x y N d b δ (4*(r+1)) (10^28*E) := by
  obtain ⟨m,l,hl,hm,hm',ht,hc⟩ := make_packets hb hb' ha hE hf
  have hB := H.base
  have he : 2*N*B^r ≤ exp E := by
    refine le_trans ?_ hs
    gcongr; linarith
  have hu : (↑N+1)*B^r ≤ exp (m/4) := by
    refine le_trans ?_ (exp_le_exp.mpr (show E ≤ m/4 by linarith))
    linarith [exp_pos E]
  have hH : Bridge p a b δ r R N B m :=
    ⟨H,hr,hb,hb',hd,by linarith,hu⟩
  obtain ⟨P,v,hP,hv,hf',hg⟩ := hp
  obtain ⟨J,hJ,hp'⟩ := choose_packet hl.width (by positivity)
    (h.diff_le H hP hr) H.pos (norm_damped v hv a) (by linarith : 1 ≤ E)
    (by linarith : N*(2*B^r) ≤ exp E) ht hc hg
  have hh := localized h H hP hr (packet_unit hl.width m d J) (by linarith)
    (by linarith : 1 ≤ 4*E) (he.trans (exp_le_exp.mpr (by linarith)))
    ((exp_le_exp.mpr (by linarith : -(4*E) ≤ -(E/2))).trans hf) hv hf' hp'
  exact (hH.advance h hh (by linarith) (by linarith)
    (fun _ hu => hl.band hu hJ N d)).weaker (by linarith)

end

end TruthMines.Results.AverageTrace
