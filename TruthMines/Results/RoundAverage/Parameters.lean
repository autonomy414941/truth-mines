module

public import TruthMines.Results.RoundAverage.Assembly

/-!
# Conditions for comparison with a uniformly shifted input
-/

@[expose] public section

namespace TruthMines.Results.RoundAverage

noncomputable section

open TruthMines.Core.InformationTheory.FiniteExperiment TruthMines.Core.InformationTheory.DeletionChannel.Trace TruthMines.Core.InformationTheory.DeletionChannel.Words Finset Real AverageTrace CircularTrace
open TruthMines.Core.InformationTheory.FiniteExperiment.Tests
open scoped ComplexConjugate

variable {x y w u U V : Bits} {p : Parameter} {i j k l m n N R M r s d : ℕ}
variable {a b c t δ ε E H B L K A S X Y : ℝ} {z v q α β γ : ℂ}
variable {P Q : Experiment Bits} {f g : Test} {σ τ : Sym}

open scoped Classical

variable (q₀ : Scale p)

def span := 2*q₀.D + q₀.B

structure Setup (n : ℕ) (E δ : ℝ) : Prop where
  length : span q₀ ≤ n
  context : q₀.m + 1 ≤ q₀.D
  head : (↑(2*(q₀.k*q₀.b.C)):ℝ) ≤ rate p / 2 * q₀.D
  tail : exp (-(rate p / 2)^2*q₀.D/8) ≤ q₀.eta
  search : (↑(2*q₀.D+2*(q₀.k*q₀.b.C)):ℝ) ≤ rate p / 2 * q₀.B
  nonzero : 0 < δ
  fine : δ ≤ q₀.eta
  cut : 2*↑(span q₀)/n ≤ δ
  inverse : Accuracy p (q₀.m+1) E (4*δ)
  errors : (↑(2*q₀.D+1):ℝ)*(q₀.eta+δ+((q₀.B:ℝ)+1)*exp (-E)) < rate p
  separate : ¬ q₀.exceptional

def early (U : Bits) (r : ℕ) (w : Bits) (i : ℕ) :=
  MarkerStop.test q₀.b q₀.k (q₀.b.tailBlock q₀.k U) r (tally w i)

def earlyTests (n : ℕ) : Finset Test :=
  (words 2 q₀.D ×ˢ range (2*q₀.D+1) ×ˢ words 2 (q₀.m+1) ×ˢ range (n+1)).image
    (fun v => early q₀ v.1 v.2.1 v.2.2.1 v.2.2.2)

lemma early_bounded (h : f ∈ earlyTests q₀ n) : bounded f := by
  obtain ⟨a,_,rfl⟩ := mem_image.mp h
  exact MarkerStop.test_bound _ (tally_bounded _ _) _ _ _

lemma early_card (n : ℕ) : (earlyTests q₀ n).card ≤
    2^q₀.D * ((2*q₀.D+1)*(2^(q₀.m+1)*(n+1))) := by
  refine card_image_le.trans ?_
  simp only [card_product,card_words,card_range,le_refl]

def agree (p : Parameter) (δ : ℝ) (T : Finset Test) (x y : Bits) :=
  ∀ f ∈ T, |(randomRead p x).E f - (randomRead p y).E f| ≤ δ

namespace Setup

variable {q₀ : Scale p} (h : Setup q₀ n E δ)
include h

lemma pos : 0 < n := by
  have := h.length
  have := h.context
  unfold span at *
  omega

lemma cut_small (hi : i ≤ span q₀) : 2*(i:ℝ)/n ≤ δ := by
  refine le_trans ?_ h.cut
  gcongr

lemma cut_head : 2*(q₀.D:ℝ)/n ≤ δ := h.cut_small (by unfold span; omega)

end Setup

end

end TruthMines.Results.RoundAverage
