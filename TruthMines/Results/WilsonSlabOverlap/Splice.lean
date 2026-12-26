module

public import TruthMines.Results.WilsonSlabOverlap.Twist
public import TruthMines.Results.WilsonSlabOverlap.Marginals

@[expose] public section

noncomputable section

namespace TruthMines.Results.WilsonSlabOverlap

open MeasureTheory TruthMines.Core.MeasureTheory.GaugeTheory

open Set Filter
variable {n : ℕ} [NeZero n]

def Off (S : Finset (Edge n)) (U V : Field n) : Prop :=
  ∀ e, e ∉ S → U e = V e

def Blind (S : Finset (Edge n)) (A : Set (Field n)) : Prop :=
  ∀ U V, Off S U V → (U ∈ A ↔ V ∈ A)

/-- Left multiply just the selected links by the corresponding Haar coordinates. -/
def splice (S : Finset (Edge n)) (U V : Field n) : Field n :=
  fun e => if e ∈ S then V e * U e else U e

omit [NeZero n] in
theorem splice_off (S : Finset (Edge n)) (U V : Field n) :
    Off S (splice S U V) U := fun e he => by simp [splice,he]

omit [NeZero n] in
theorem splice_mul {S : Finset (Edge n)} {g : Field n} (hg : Supported g S)
    (U V : Field n) : splice S U (g * V) = g * splice S U V := by
  funext e
  by_cases he : e ∈ S
  · simp [splice,he,mul_assoc]
  · simp [splice,he,hg e he]

omit [NeZero n] in
theorem continuous_splice (S : Finset (Edge n)) :
    Continuous (fun p : Pair n => splice S p.1 p.2) := by
  refine continuous_pi fun e => ?_
  have h : Continuous (fun p : Pair n => p.1 e) := (continuous_apply e).comp continuous_fst
  simp only [splice]
  split
  · exact ((continuous_apply e).comp continuous_snd).mul h
  · exact h

omit [NeZero n] in
theorem continuous_splice_right (S : Finset (Edge n)) (U : Field n) :
    Continuous (splice S U) :=
  (continuous_splice S).comp (f:=fun V => (U,V)) (continuous_const.prodMk continuous_id)

theorem splice_integral (S : Finset (Edge n)) (f : Field n → ℝ) (V : Field n) :
    ∫ U, f (splice S U V) ∂dg n = ∫ U, f U ∂dg n := by
  let W : Field n := fun e => if e ∈ S then V e else 1
  have he (U : Field n) : splice S U V = W * U := by
    funext e
    simp only [W,splice,Pi.mul_apply]
    split_ifs <;> simp
  simp_rw [he]
  exact integral_mul_left_eq_self _ W

def markedWeight (b : ℝ) (A : Set (Field n)) :=
  A.indicator (boltzmannWeight b)

theorem marked_int (b : ℝ) {A : Set (Field n)} (ha : MeasurableSet A)
    (S : Finset (Edge n)) (U : Field n) :
    Integrable (fun V => markedWeight b A (splice S U V)) (dg n) := by
  have h := continuous_splice_right S U
  exact (compactInt (μ:=dg n) ((continuous_boltzmannWeight b).comp h)).indicator
    (s:=(splice S U) ⁻¹' A) (h.measurable ha)

/-- Average the marked weight over a fresh Haar field on a chosen set of links. -/
theorem marked_integral (b : ℝ) {A : Set (Field n)} (ha : MeasurableSet A)
    (S : Finset (Edge n)) :
    (wilsonMeasure 2 (box n) b).real A =
      (∫ U, ∫ V, markedWeight b A (splice S U V) ∂dg n ∂dg n) /
        partitionFunction 2 (box n) b := by
  let F : Pair n → Field n := fun p => splice S p.1 p.2
  have h : Continuous F := continuous_splice S
  have hi : Integrable (fun p => markedWeight b A (F p)) ((dg n).prod (dg n)) :=
    (compactInt ((continuous_boltzmannWeight b).comp h)).indicator (h.measurable ha)
  have hx := (integral_prod _ hi).symm.trans (integral_prod_symm _ hi)
  change (∫ U, ∫ V, markedWeight b A (splice S U V) ∂dg n ∂dg n) =
    ∫ V, ∫ U, markedWeight b A (splice S U V) ∂dg n ∂dg n at hx
  rw [hx, ← integral_indicator_one ha, integral_wilsonMeasure, wilsonExpectation]
  simp_rw [splice_integral, integral_const, probReal_univ, one_smul]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun U => ?_)
  by_cases hU : U ∈ A <;> simp [markedWeight,hU]

end TruthMines.Results.WilsonSlabOverlap
