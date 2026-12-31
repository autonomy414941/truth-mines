module

public import TruthMines.Results.AverageTrace.Coherence

/-!
# A quantitative criterion for local distinguishability
-/

@[expose] public section

namespace TruthMines.Results.AverageTrace

noncomputable section

open TruthMines.Core.InformationTheory.FiniteExperiment TruthMines.Core.InformationTheory.DeletionChannel.Trace Finset Real
open scoped ComplexConjugate

variable {x y w : Bits} {p : Parameter} {i j k l m n N R r s d : ℕ}
variable {a b c t u δ E B L : ℝ} {z v q : ℂ}
variable {f g h : Bits → ℂ} {α β γ : ℂ}
variable {P Q : Mark}

variable {W : ℕ}

lemma times_exp (h : L ≤ b-a+1) : L*exp a ≤ exp b := by
  rw [← le_div_iff₀ (exp_pos _),← exp_sub]
  exact h.trans (add_one_le_exp _)

lemma times_exp_lt (h : L < b-a+1) : L*exp a < exp b := by
  rw [← lt_div_iff₀ (exp_pos _),← exp_sub]
  exact h.trans_le (add_one_le_exp _)

lemma radius_le (ha : 0 < a) (ha' : a ≤ 1) (hv : ‖v‖ = 1) (hf : ‖1-v‖ ≤ 10^7*a) :
    ‖1-(exp (-a):ℂ)*v‖ ≤ 10^8*a := by
  have ht := norm_sub_le_norm_sub_add_norm_sub (1:ℂ) v ((exp (-a):ℂ)*v)
  rw [show v-(exp (-a):ℂ)*v = ((↑(1-exp (-a):ℝ)):ℂ)*v by push_cast; ring,
    norm_mul,hv,mul_one,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (by linarith [(radial_gap ha.le ha').1])] at ht
  linarith [(radial_gap ha.le ha').2]

/-- A signal at the scale a, with log loss E and rank allowance r. -/
def Pivot {ι : Type} [Inhabited ι] [Marks ι] (x y : List ι) (N d : ℕ) (a δ : ℝ) (r : ℕ) (E : ℝ) :=
  ∃ (P : MarkOn ι) (v : ℂ), Live a δ r P ∧ ‖v‖ = 1 ∧ ‖1-v‖ ≤ 10^7*a ∧
    exp (-E) ≤ ‖series N d (diff P x y) ((exp (-a):ℂ)*v)‖

/-- Quantitative slack for the last scale. The test starts l positions
before the mismatch and discards k outputs. -/
structure Finish (p : Parameter) (N d i l W k m R : ℕ) (a δ B E : ℝ) : Prop
    extends Room p a δ R N B where
  large : 10 ≤ E
  size : 2*N*B^(R+1) ≤ exp E
  freq : 2*(a+10^7*a)^2 ≤ δ*a
  fit : W ≤ N
  start : l ≤ d
  buffer : i ≤ l
  nearby : i*(10^8*a) ≤ 1/16
  forget : 8*E ≤ a*l
  value : a*l ≤ 10*E
  skip : (k:ℝ) ≤ rate p/2*i
  short : 20*E ≤ (rate p/2)^2*i/8
  long : 20*E ≤ a/8*W
  fine : precision m ≤ exp (-(20*E))

lemma Finish.size' (H : Finish p N d i l W k m R a δ B E) (hn : 1 ≤ N) (hr : r ≤ R) :
    B^(r+1) ≤ exp E ∧ 2*N*B^(r+1) ≤ exp E := by
  have hb := H.toRoom.one
  have ht : 2*N*B^(r+1) ≤ exp E := by
    refine le_trans ?_ H.size
    gcongr
  refine ⟨le_trans ?_ ht,ht⟩
  have := show (1:ℝ) ≤ N by exact_mod_cast hn
  exact le_mul_of_one_le_left (by positivity) (by linarith)

lemma Finish.small_error (H : Finish p N d i l W k m R a δ B E) :
    (6 * precision m + 4*exp (-(rate p/2)^2*i/8))*exp E +
      2*(exp E*exp (-(20*E))) < 3*exp (-(11*E))/4 := by
  have he : exp (-(rate p/2)^2*i/8) ≤ exp (-(20*E)) := exp_le_exp.mpr (by linarith [H.short])
  have hb : 16*exp (-(20*E))*exp E < exp (-(11*E)) := by
    rw [mul_assoc,← exp_add]
    apply times_exp_lt
    linarith [H.large]
  linarith only [hb,mul_le_mul_of_nonneg_right he (exp_pos E).le,
    mul_le_mul_of_nonneg_right H.fine (exp_pos E).le]

lemma Finish.initial (H : Finish p N d i l W k m R a δ B E) :
    exp E*exp (-a*((l-i:ℕ):ℝ)) ≤ exp (-E)/16 := by
  rw [Nat.cast_sub H.buffer,← exp_add,le_div_iff₀ (by norm_num : (0:ℝ) < 16),mul_comm]
  apply times_exp
  linarith [H.nearby,H.forget,H.large]

lemma Finish.separate (H : Finish p N d i l W k m R a δ B E) (h : Pairing x y N d)
    (hr : r ≤ R) (hp : Pivot x y N d a δ r E) :
    ¬ hard p m W k (x.drop (d-l)) (y.drop (d-l)) := by
  rintro hh
  obtain ⟨P,v,hP,hv,hf,hg⟩ := hp
  let z := (exp (-a):ℂ)*v
  let q := z^l*series N d (diff P x y) z
  have hz : Disk a δ 1 z := Disk.of_phase H.pos H.small hv hf H.freq
  have hu := hz.unit H.pos.le
  have hd := h.proper
  have hl := H.start
  have hi := H.buffer
  have hb := H.base
  have hs := H.size' (by omega) hr
  have hx := h.left
  have hy := h.right
  have he : exp (-(11*E)) ≤ ‖q‖ := by
    unfold q
    rw [norm_mul,norm_pow,show ‖z‖ = exp (-a) from norm_damped v hv a,← exp_nat_mul]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hg (exp_pos _).le)
    rw [← exp_add,exp_le_exp]
    linarith [H.value]
  have hq : ‖q‖ ≤ 2*exp E := by
    unfold q
    rw [norm_mul,norm_pow]
    refine (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hu)).trans ?_
    have ht := series_le (by positivity : 0 ≤ 2*B^r)
      (fun j (_ : d ≤ j) (_ : j < N) => h.diff_le H.toRoom hP hr j) hu
    refine ht.trans ?_
    have hs' : B^r ≤ B^(r+1) := pow_le_pow_right₀ H.toRoom.one (by omega)
    linarith [hs.2,mul_le_mul_of_nonneg_left hs' (Nat.cast_nonneg (α := ℝ) N),exp_pos E]
  have ht (j : ℕ) (hj : j ≤ i) := coherent h H.toRoom hP hr hu hl hi
    (le_trans (mul_le_mul_of_nonneg_left (radius_le H.pos H.small hv hf)
      (Nat.cast_nonneg i)) H.nearby)
    ((mul_le_mul_of_nonneg_right hs.2 (exp_pos _).le).trans (H.initial.trans
      (div_le_div_of_nonneg_right hg (by norm_num)))) hj
  have hw := hh.window (exp_pos E) (N := N) (f := totalMark z P)
    (by rw [List.length_drop,hx]; omega) (by rw [List.length_drop,hy]; omega) H.fit
    (fun u hu => (hP.testBound H.toRoom hr hz hu).trans hs.1)
    (t := exp E * exp (-(20*E))) (fun u hu => (hP.tail H.toRoom hr hz hu W).trans
      (mul_le_mul hs.1 (exp_le_exp.mpr (by linarith [H.long])) (exp_pos _).le (exp_pos _).le))
    hq (by rw [List.length_drop,hx]; omega) (by rw [List.length_drop,hy]; omega) ht H.skip
  linarith only [hw,H.small_error,he]

end

end TruthMines.Results.AverageTrace
