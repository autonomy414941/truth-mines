module

public import TruthMines.Core.NumberTheory.Analytic.DirichletAFE.VerticalContourBounds
public import TruthMines.Results.TwistDensity.Block

/-! # Reindexing a translated sample by its variable characters -/

@[expose] public noncomputable section

namespace TruthMines.Results.TwistDensity

open TruthMines.Core.NumberTheory.Analytic.DirichletAFE.Contour (line)

open HybridDensity Finset Complex
open TruthMines.Core.NumberTheory.Analytic
open scoped Classical

def index (x : Twist) : Index := ⟨x.q,x.χ⟩

theorem index_injective : Function.Injective index := by
  rintro ⟨q,hq,χ,hχ⟩ ⟨r,hr,ψ,hψ⟩ h
  simp only [index, Sigma.mk.injEq] at h
  obtain ⟨rfl,h⟩ := h
  cases eq_of_heq h
  rfl

def idRow (B : Box) (i : Mark) := index (B.variablePart i.1)

structure Population (B : Box) (S : Finset Mark) (W : ℝ) : Prop where
  member : ∀ i ∈ S, B.Contains i.1
  height : ∀ i ∈ S, |ordinate i - B.center| ≤ B.H
  separate : ∀ i ∈ S, ∀ j ∈ S, B.variablePart i.1 = B.variablePart j.1 → i.1 = j.1
  localMass : ∀ x v, windowMass S Prod.fst ordinate x v ≤ W
  nonneg : 0 ≤ W

variable {S : Finset Mark} {B : Box} {W σ : ℝ}

theorem Population.grid (h : Population B S W) {b : Mark → ℝ}
    (hb : ∀ i ∈ S, σ ≤ b i ∧ b i ≤ 1) :
    Grid B S (idRow B) b (fun i => ordinate i - B.center) σ W := by
  refine ⟨?_,hb,h.height,?_⟩
  · intro i hi
    exact mem_sigma.mpr ⟨(h.member i hi).1,mem_filter.mpr ⟨mem_univ _,(B.variablePart i.1).primitive⟩⟩
  intro y u
  rcases (S.filter fun i => idRow B i = y).eq_empty_or_nonempty with he|⟨k,hk⟩
  · simp [he,h.nonneg]
  obtain ⟨hk,he⟩ := mem_filter.mp hk
  refine le_trans ?_ (h.localMass k.1 (B.center + u))
  apply Nat.cast_le.mpr
  apply card_le_card
  intro i hi
  obtain ⟨hi,ht⟩ := mem_filter.mp hi
  obtain ⟨hi,hr⟩ := mem_filter.mp hi
  refine mem_filter.mpr ⟨hi, h.separate i hi k hk (index_injective (hr.trans he.symm)), ?_⟩
  simpa only [sub_add_eq_sub_sub] using ht

def translate (B : Box) (a : ℕ → ℂ) (v : ℝ) (n : ℕ) : ℂ :=
  a n * B.factor n * (n : ℂ) ^ (-((B.center + v : ℝ) : ℂ) * I)

theorem translate_le (B : Box) (a : ℕ → ℂ) (v : ℝ) (n : ℕ) (hn : 1 ≤ n) :
    ‖translate B a v n‖ ≤ ‖a n‖ := by
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast hn
  rw [translate, norm_mul, norm_mul, ← ofReal_natCast, norm_cpow_eq_rpow_re_of_pos hn0]
  simpa using mul_le_of_le_one_right (norm_nonneg (a n)) (B.bounded n)

theorem eval_translate {i : Mark} (hi : B.Contains i.1) (a : ArithmeticFunction ℂ) (Y v b : ℝ) :
    moll a i.1 Y (line b (ordinate i + v)) =
      eval ⌊Y⌋₊ (translate B a v) (idRow B i) (line b (ordinate i - B.center)) := by
  unfold moll eval inghamPolynomial
  refine sum_congr rfl fun n hn => ?_
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by have := (mem_Icc.mp hn).1; omega)
  have he : -line b (ordinate i + v) =
      -((B.center + v : ℝ) : ℂ) * I + -line b (ordinate i - B.center) := by
    simp only [line,ofReal_add,ofReal_sub]
    ring
  rw [twist,hi.2,he,cpow_add _ _ hn']
  simp only [idRow,index,translate]
  ac_rfl

end TruthMines.Results.TwistDensity
