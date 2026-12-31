module

public import TruthMines.Results.RoundAverage.Parameters

/-!
# Alignment is insensitive to an extra prefix on a successful lock
-/

@[expose] public section

namespace TruthMines.Results.RoundAverage

noncomputable section

open TruthMines.Core.InformationTheory.FiniteExperiment TruthMines.Core.InformationTheory.DeletionChannel.Trace Finset Real AverageTrace CircularTrace
open TruthMines.Core.InformationTheory.FiniteExperiment.Tests
open scoped ComplexConjugate

variable {x y w u U V : Bits} {p : Parameter} {i j k l m n N R M r s d : ℕ}
variable {a b c t δ ε E H B L K A S X Y : ℝ} {z v q α β γ : ℂ}
variable {P Q : Experiment Bits} {f g : Test} {σ τ : Sym}

variable (b : Marker p)

lemma drop_shift (x y : Bits) (i : ℕ) :
    (x++y).drop (x.length+i) = y.drop i := by
  rw [← List.drop_drop,List.drop_append_length]

lemma offset_same (h : b.locked k w (x++y)) (hy : 2*(k*b.C) ≤ y.length) :
    b.offset k w (x++y) = b.offset k w y := by
  obtain ⟨i,_,_,hp⟩ := h.1
  obtain ⟨_,h₁,h₂⟩ := b.stable h []
  rw [List.length_append] at h₁ h₂
  let j := b.first k w (x++y) - x.length
  have he : x.length+j = b.first k w (x++y) := by unfold j; omega
  have hj := (b.first_pass hp).2
  rw [← he,drop_shift] at hj
  obtain ⟨hu,hv⟩ := b.first_pass hj
  have hv' : b.passes k w ((x++y).drop (x.length + b.first k w y)) := by
    rwa [drop_shift]
  have hw := (b.first_pass hv').1
  rw [Marker.offset,Marker.offset,List.length_append]
  omega

lemma law_close (hu : k*b.C ≤ U.length) (a : Bits)
    {G : ℕ → ℝ} (hg : bounded G) :
    |(b.shiftLaw k (a++U)).E G - (b.shiftLaw k U).E G| ≤
      2*(b.miss k (a++U) + prob (trace p U) (fun y => y.length < 2*(k*b.C))) := by
  let P := joint (trace p a) (trace p U)
  let w := b.tailBlock k U
  let A (v : Bits × Bits) := ¬ b.locked k w (v.1++v.2)
  let B (v : Bits × Bits) := v.2.length < 2*(k*b.C)
  have he : prob P A = b.miss k (a++U) := by
    rw [Marker.miss,prob,prob,trace_append,tail_same b hu]
    rfl
  have ht : prob P B = prob (trace p U) (fun y => y.length < 2*(k*b.C)) := by
    simp only [prob,P,eval_joint,B,Experiment.const]
  rw [← he,← ht]
  have h := bad_mean (P := P) (A := fun v => A v ∨ B v)
    (f := fun v => G (b.offset k w (v.1++v.2))) (g := fun v => G (b.offset k w v.2))
    (fun _ => hg _) (fun _ => hg _) (by
      intro v _ hv
      have hh := not_or.mp hv
      rw [offset_same b (of_not_not hh.1) (le_of_not_gt hh.2)])
  rw [Marker.shiftLaw,Marker.shiftLaw,eval_push,eval_push,trace_append,tail_same b hu]
  simp only [P,eval_joint,Experiment.const] at h
  exact h.trans (mul_le_mul_of_nonneg_left (prob_or P A B) (by norm_num))

namespace Setup

variable {q₀ : Scale p} (h : Setup q₀ n E δ)
include h

lemma short (hu : q₀.D ≤ U.length) :
    prob (trace p U) (fun y => y.length < 2*(q₀.k*q₀.b.C)) ≤ q₀.eta := by
  have he : (↑(2*(q₀.k*q₀.b.C)):ℝ) ≤ rate p / 2 * U.length :=
    h.head.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hu) (half_pos (rate_pos _)).le)
  refine (short_tail p U he).trans (le_trans ?_ h.tail)
  rw [exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.mpr hu)
    (sq_nonneg (rate p / 2))]

lemma extended (a z : Bits) (hu : q₀.D ≤ U.length)
    (hg : q₀.b.miss q₀.k (a++U) ≤ δ) (hv : q₀.B ≤ V.length)
    (hf : bounded f) (hi : i ≤ q₀.m*q₀.L+q₀.m*(2*(q₀.k*q₀.b.C))) :
    |(trace p ((a++U)++(V++z))).E (q₀.b.scanTest q₀.k U i (AverageTrace.cut q₀.W f)) -
      advance (q₀.b.shiftLaw q₀.k U) (probe p V (AverageTrace.cut q₀.W f)) i| ≤ 8*q₀.eta := by
  have hU := q₀.enough.trans hu
  have hc := q₀.compare_scan (hg.trans h.fine) hv hf hi z
  have he : q₀.b.scanTest q₀.k (a++U) i (AverageTrace.cut q₀.W f) =
      q₀.b.scanTest q₀.k U i (AverageTrace.cut q₀.W f) := by
    unfold Marker.scanTest
    rw [tail_same _ hU]
  rw [he] at hc
  have hh := law_close q₀.b hU a (G := fun j => probe p V (AverageTrace.cut q₀.W f) (i+j))
    (fun _ => abs_mean _ fun _ _ => hf _)
  exact (abs_sub_le _ _ _).trans ((add_le_add hc hh).trans (by linarith [h.short hu,h.fine]))

end Setup

end

end TruthMines.Results.RoundAverage
