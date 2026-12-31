module

public import TruthMines.Results.RoundAverage.Translation

/-!
# A comparison test shared by all extensions of a local pair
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

variable {q₀ : Scale p}

def distinguishes (q₀ : Scale p) (n : ℕ) (δ : ℝ) (U V w : Bits) (f : Test) :=
  bounded f ∧ ∀ x y : Bits, x.length = n → y.length = n → reliable q₀.b q₀.k δ x →
    reliable q₀.b q₀.k δ y → U++V <+: x → U++w <+: y →
    δ < |(randomRead p x).E f - (randomRead p y).E f|

namespace Setup

variable (h : Setup q₀ n E δ)
include h

lemma aligned (hx : x.length = n) (hg : reliable q₀.b q₀.k δ x)
    (hu : q₀.D ≤ U.length) (hv : q₀.B ≤ V.length)
    (hs : U.length + V.length ≤ span q₀) (hpre : U++V <+: x)
    (hf : bounded f) (hi : i ≤ q₀.m*q₀.L+q₀.m*(2*(q₀.k*q₀.b.C))) :
    |(randomRead p x).E (q₀.b.scanTest q₀.k U i (AverageTrace.cut q₀.W f)) -
      advance (q₀.b.shiftLaw q₀.k U) (probe p V (AverageTrace.cut q₀.W f)) i| ≤ 9*q₀.eta := by
  obtain ⟨z,hz⟩ := hpre
  have hc := h.cut_small (i := (U++V).length) (by rwa [List.length_append])
  refine le_trans (mean_away h.pos hx hz.symm (fun _ => hf _)
    (abs_mean _ fun _ _ => abs_mean _ fun _ _ => hf _)
    (show 0 ≤ 8*q₀.eta by have := q₀.eta_pos; positivity) ?_) (by linarith [h.fine])
  intro a b he
  rw [List.append_assoc U,← List.append_assoc a] at he ⊢
  exact h.extended a b hu (reliable.prefix _ hg he
    (by rw [List.length_append]; have := q₀.enough; omega)) hv hf hi

lemma aligned_drop (hx : x.length = n) (hg : reliable q₀.b q₀.k δ x)
    (hu : U.length = q₀.D) (hv : V.length = q₀.D+q₀.B)
    (hpre : U++V <+: x) (hj : j ≤ q₀.D)
    (hf : bounded f) (hi : i ≤ q₀.m*q₀.L+q₀.m*(2*(q₀.k*q₀.b.C))) :
    |(randomRead p x).E (q₀.b.scanTest q₀.k (U++V.take j) i (AverageTrace.cut q₀.W f)) -
      advance (q₀.b.shiftLaw q₀.k (U++V.take j))
        (probe p (V.drop j) (AverageTrace.cut q₀.W f)) i| ≤ 9*q₀.eta := by
  refine h.aligned hx hg (by simp [hu]) (by rw [List.length_drop]; omega) ?_ ?_ hf hi
  · simp only [List.length_append,List.length_take,List.length_drop,span]
    omega
  rwa [List.append_assoc,List.take_append_drop]

lemma comparison (hu : U.length = q₀.D) (hv : V.length = q₀.D+q₀.B)
    (hw : w.length = q₀.D+q₀.B) (hd : splitAt V w q₀.D) :
    ∃ f, distinguishes q₀ n δ U V w f := by
  obtain ⟨j,hj,f,hf,hg⟩ := q₀.separated h.separate hv hw hd
  have hr : 0 < 2*(q₀.k*q₀.b.C) := Nat.mul_pos (by decide) (Nat.mul_pos q₀.hk q₀.b.C_pos)
  have hl : q₀.m*q₀.L ≤ q₀.B := by have := q₀.room; have := q₀.buffer; omega
  let a := U++V.take j
  obtain ⟨i,_,hi,ht⟩ := remove_shift p (q₀.b.shiftLaw q₀.k a) hr q₀.smooth
    (q₀.b.shift_spread _ _) (cut_bounded hf _)
    (hl.trans (by rw [List.length_drop]; omega)) (hl.trans (by rw [List.length_drop]; omega)) le_rfl hg
  refine ⟨q₀.b.scanTest q₀.k a i (AverageTrace.cut q₀.W f),fun _ => hf _,?_⟩
  intro x y hx hy hx' hy' h₁ h₂
  have h₃ := h.aligned_drop hx hx' hu hv h₁ hj hf hi
  have h₄ := h.aligned_drop hy hy' hu hw h₂ hj hf hi
  rw [← hd.common hj] at h₄
  have he : gap q₀.m = 32*q₀.eta := by unfold Scale.eta; ring
  unfold a at *
  by_contra! hh
  rw [abs_le] at hh h₃ h₄
  rcases lt_abs.mp ht with ht|ht <;> linarith [h.fine,q₀.eta_pos]

end Setup

end

end TruthMines.Results.RoundAverage
