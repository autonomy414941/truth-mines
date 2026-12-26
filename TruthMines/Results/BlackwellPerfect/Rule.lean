module

public import TruthMines.Results.BlackwellPerfect.Polygon

/-!
# Predictions for a single use

A terminal chooses its two receiving amplitudes knowing only its
own active fraction. It pays no factor when inactive. The squared
amplitudes must fit a unit budget and, for every two fractions, the
weighted sum over the four input combinations must be large enough.
-/

@[expose] public section

noncomputable section

namespace TruthMines.BMC.Perfect

open Finset Filter Real
open scoped Classical

open Point

abbrev Fraction := Set.Icc (0 : ℝ) 1

def prob (x : Fraction) (d : Bool) : ℝ := if d then x.val else 1 - x.val

theorem prob_nonneg (x : Fraction) (d : Bool) : 0 ≤ prob x d := by
  cases d
  · exact sub_nonneg.mpr x.property.2
  · exact x.property.1

def listen (a : Bool → ℝ) (d e : Bool) : ℝ := if d then a e else 1

def stepFactor (x y : Fraction) (a b : Bool → ℝ) : ℝ :=
  ∑ d : Bool, ∑ e : Bool,
    mass (prob x d) * mass (prob y e) * (listen a d e * listen b e d)

def base : ℝ := 769/1250

theorem base_pos : 0 < base := by norm_num [base]

structure Rule where
  predict : Fraction → Bool → ℝ
  nonneg : ∀ x d, 0 ≤ predict x d
  budget : ∀ x, (predict x false)^2 + (predict x true)^2 ≤ 1
  bound : ∀ x y, base ≤ stepFactor x y (predict x) (predict y)

def amps (p : Point) (x : Fraction) (d : Bool) : ℝ :=
  (if d then p.v else p.u) / (scale * mass x.val)

namespace Vertex.Fits

variable {l : List Vertex} {x y : Fraction} {p q : Point}

theorem nonneg (h : Fits l x.val p) (d : Bool) : 0 ≤ amps p x d :=
  div_nonneg (by split <;> first | exact h.1.2.2.1 | exact h.1.2.2.2.1)
    (mul_nonneg scale_pos.le (mass_nonneg x.property.1))

theorem norm_le (h : Fits l x.val p) :
    p.u^2 + p.v^2 ≤ (scale * mass x.val)^2 :=
  le_trans h.1.2.2.2.2 (pow_le_pow_left₀ h.1.2.1 h.2.2.1 _)

theorem budget (h : Fits l x.val p) :
    (amps p x false)^2 + (amps p x true)^2 ≤ 1 := by
  simp only [amps, Bool.false_eq_true, ite_false, ite_true, div_pow, ← add_div]
  rcases (sq_nonneg ((scale : ℝ) * mass x.val)).eq_or_lt with he | he
  · simp [← he]
  · exact (div_le_iff₀ he).mpr (by simpa using h.norm_le)

theorem recover (h : Fits l x.val p) :
    scale * mass x.val * amps p x false = p.u ∧
    scale * mass x.val * amps p x true = p.v := by
  simp only [amps, Bool.false_eq_true, ite_false, ite_true]
  by_cases he : (scale : ℝ) * mass x.val = 0
  · have hm := h.norm_le
    rw [he] at hm
    rw [he, zero_mul, zero_mul]
    constructor <;> nlinarith [sq_nonneg p.u, sq_nonneg p.v]
  · exact ⟨mul_div_cancel₀ _ he,mul_div_cancel₀ _ he⟩

theorem bound (hp : Fits l x.val p) (hq : Fits l y.val q) (h : threshold ≤ pair p q) :
    base ≤ stepFactor x y (amps p x) (amps q y) := by
  have hc := hp.2.1
  have hd := hq.2.1
  obtain ⟨h₁,_,h₃,_⟩ := hp.1
  obtain ⟨h₄,_,h₆,_⟩ := hq.1
  have hscale : base * (scale : ℝ)^2 = threshold := by norm_num [base,scale,threshold]
  apply le_of_mul_le_mul_right _ (pow_pos scale_pos 2)
  rw [hscale]
  refine h.trans ?_
  calc
    pair p q ≤ (scale * mass (1-x.val)) * (scale * mass (1-y.val)) +
        p.u * (scale * mass (1-y.val)) + (scale * mass (1-x.val)) * q.u + p.v*q.v := by
      unfold pair
      exact add_le_add (add_le_add (add_le_add (mul_le_mul hc hd h₄ (h₁.trans hc))
        (mul_le_mul_of_nonneg_left hd h₃)) (mul_le_mul_of_nonneg_right hc h₆)) le_rfl
    _ = _ := by
      rw [← hp.recover.1,← hp.recover.2,← hq.recover.1,← hq.recover.2]
      simp only [stepFactor, Fintype.sum_bool, prob, listen, Bool.false_eq_true, ite_false, ite_true]
      ring

end Vertex.Fits

theorem rule_of_verify {p : Vertex} {l : List Vertex} (h : Vertex.verify p l = true) :
    Nonempty Rule := by
  choose z hz using fun x : Fraction ↦ Vertex.covers h x.property.1 x.property.2
  exact ⟨⟨fun x ↦ amps (z x) x, fun x ↦ (hz x).nonneg, fun x ↦ (hz x).budget,
    fun x y ↦ (hz x).bound (hz y) (Vertex.fits_pair h (hz x) (hz y))⟩⟩


end TruthMines.BMC.Perfect
