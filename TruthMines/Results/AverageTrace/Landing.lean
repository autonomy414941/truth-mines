module

public import TruthMines.Results.AverageTrace.Damping

/-!
# An exact identity at the new radial scale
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

def survey (N d : ℕ) (b : ℝ) (ν : ℂ) (x y : List σ) (C : Curve σ) :=
  ∑ i ∈ range (N-d), (exp (-b):ℂ)^i * ν^(d+i) * (C x (d+i)-C y (d+i))

omit [Marks σ] in
lemma survey_pure (N d : ℕ) (b : ℝ) (ν z : ℂ) (x y : List σ) (P : MarkOn σ) :
    survey N d b ν x y (fun u j => z^j*readAt P u j) =
      (ν*z)^d * series N d (diff P x y) ((exp (-b):ℂ)*(ν*z)) := by
  rw [survey,series,mul_sum]
  apply sum_congr rfl
  intro i _
  simp only [diff,pow_add,mul_pow]
  ring

lemma phaseProd_unit (hg : ∀ g ∈ G, Tone.Valid a δ r g.tone) :
    ‖phaseProd (G.map Gate.tone)‖ = 1 := by
  induction G with
  | nil => simp [phaseProd]
  | cons g G ih =>
    rw [List.map_cons,show phaseProd (g.tone::G.map Gate.tone) =
      g.tone.phase * phaseProd (G.map Gate.tone) from rfl,norm_mul,
      (hg g (by simp)).2.1,one_mul]
    exact ih fun u hu => hg _ (List.mem_cons_of_mem _ hu)

lemma land_term (h : ValidGroup a b δ r T G) (d j : ℕ) (W : ℕ → ℝ) (x : List σ) :
    frame (-b) d j * (groupPhase T G)^j * landed W b d T G x j =
      T.term W x j * gates W x j G := by
  rw [landed,top,tilt,damp_histories W b d j x h.earlier,groupPhase,mul_pow,Tone.term]
  let q := phaseProd (G.map Gate.tone)
  have he : q^j*(conj q)^j = 1 := by
    rw [← mul_pow,mul_conj_unit (phaseProd_unit h.earlier),one_pow]
  generalize hq : phaseProd (G.map Gate.tone) = w
  rw [show w = q from hq.symm]
  generalize hf : frame (-b) d j = u
  generalize hg : frame ((G.length+1:ℝ)*b) d j = v
  have hh : u*v*u^G.length = 1 := by rw [← hf,← hg,frame_cancel]
  calc
    _ = (u*v*u^G.length)*(q^j*(conj q)^j)*
        (T.phase^j*(W j*readAt T.mark x j)*gates W x j G) := by ring
    _ = _ := by rw [hh,he,one_mul,one_mul]

lemma land (h : ValidGroup a b δ r T G) (hh : Pairing x y N d) (W : ℕ → ℝ) :
    survey N d b (groupPhase T G) x y (landed W b d T G) =
      latest W x N T G - latest W y N T G := by
  rw [latest,latest,← sum_sub_distrib,sum_split hh.proper.le (fun i hi => by
    rw [gates_common hh hi,Tone.term,Tone.term,readAt_common hh.split _ hi,sub_self]),survey]
  apply sum_congr rfl
  intro i _
  rw [← frame_offset (-b) d i,mul_sub,land_term h,land_term h]

end

end TruthMines.Results.AverageTrace
