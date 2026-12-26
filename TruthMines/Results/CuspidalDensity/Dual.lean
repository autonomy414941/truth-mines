module

public import TruthMines.Results.CuspidalDensity.Rows
public import TruthMines.Results.CuspidalDensity.Gram
public import TruthMines.Results.CuspidalDensity.PairBound

/-! # Weighted first moment and reduction to row sums -/

@[expose] public noncomputable section

namespace TruthMines.Results.CuspidalDensity

open Finset Complex
open scoped ComplexConjugate

open TruthMines.Results.HybridDensity
open TruthMines.Core.NumberTheory.Analytic
open TruthMines.Core.NumberTheory.Analytic.DirichletAFE
open MeasureTheory

variable {ι : Type} {B : Family ι} {T p e X Y δ H σ A : ℝ} {M k : ℕ}
  {S : Finset (ι × ℂ)}

theorem weighted_moment (B : Family ι) (S : Finset (ι × ℂ)) (δ : ℝ) (k : ℕ)
    (hX : 1 ≤ X) (hXY : X ≤ Y) :
    (∑ z ∈ S, B.order z * ‖B.detect X Y k z.1 z.2‖) ^ 2 ≤
    (∑ b ∈ B.q.box Y, ‖sieveAtom B X b‖ ^ 2 * bandMass B.q X Y δ k b) *
      ∑ z ∈ S, B.order z * ∑ w ∈ S, B.order w * ‖crossSum B X Y δ k z w‖ := by
  let v := fun (z : ι × ℂ) b => (B.order z : ℂ) * gramRow B δ z b
  have hw (b : Mode) (_ : b ∈ B.q.box Y) : 0 ≤ bandMass B.q X Y δ k b :=
    bandMass_nonneg B.q δ k b hX hXY
  have hg := gram_firstMoment (B.q.box Y) S (sieveAtom B X) v hw
  have h1 (z : ι × ℂ) :
      ‖∑ b ∈ B.q.box Y, sieveAtom B X b * v z b * bandMass B.q X Y δ k b‖ =
      B.order z * ‖B.detect X Y k z.1 z.2‖ := by
    have h' : (∑ b ∈ B.q.box Y, sieveAtom B X b * v z b * bandMass B.q X Y δ k b) =
        B.order z * B.detect X Y k z.1 z.2 := by
      rw [← gram_detect B X Y δ k z, Finset.mul_sum]
      exact sum_congr rfl fun b _ => by unfold v; ring
    rw [h', norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (B.order_nonneg z)]
  have h2 (z w : ι × ℂ) :
      ‖∑ b ∈ B.q.box Y, v z b * conj (v w b) * bandMass B.q X Y δ k b‖ =
      B.order z * (B.order w * ‖crossSum B X Y δ k z w‖) := by
    have h' : (∑ b ∈ B.q.box Y, v z b * conj (v w b) * bandMass B.q X Y δ k b) =
        B.order z * (B.order w * crossSum B X Y δ k z w) := by
      rw [← gram_cross, Finset.mul_sum, Finset.mul_sum]
      exact sum_congr rfl fun b _ => by unfold v; rw [map_mul, conj_ofReal]; ring
    rw [h', norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_nonneg (B.order_nonneg z), abs_of_nonneg (B.order_nonneg w)]
  simp_rw [h1, h2, ← Finset.mul_sum] at hg
  exact hg

def err (X T p δ σ : ℝ) (k : ℕ) : ℝ :=
  pairError δ k * X ^ (δ - (2 * σ - 1 - δ)) * T ^ (p + δ)

def mainTerm (Y T A δ σ : ℝ) (M k : ℕ) : ℝ :=
  pairPole δ k * Y ^ (1 - (2 * σ - 1 - δ)) * (T ^ δ * (crowdFactor A δ M * T ^ δ))

theorem cross_le (h : B.Valid T p e δ H M)
    (hT : 1 ≤ T) (hδ : 0 < δ) (hδ' : δ ≤ 1 / 4)
    (hk : M + 3 ≤ k) (hX : 1 ≤ X) (hXY : X ≤ Y)
    (hσ : 2 * δ ≤ 2 * σ - 1 - δ)
    (hs : Box S H σ) {z w : ι × ℂ} (hz : z ∈ S) (hw : w ∈ S) :
    ‖crossSum B X Y δ k z w‖ ≤ err X T p δ σ k +
      pairPole δ k * Y ^ (1 - (2 * σ - 1 - δ)) * ‖B.g z.1 w.1 1‖ /
        (1 + |z.2.im - w.2.im|) ^ 2 := by
  let s := samplePair z w δ
  obtain ⟨hzH,hzl,hzr⟩ := hs z hz
  obtain ⟨hwH,hwl,hwr⟩ := hs w hw
  have hr : s.re = z.2.re + w.2.re - (1+δ) := by simp [s,samplePair]
  have hi : s.im = z.2.im - w.2.im := by simp [s,samplePair, sub_eq_add_neg]
  have hh : |s.im| ≤ 2 * H := by rw [hi]; linarith [abs_sub z.2.im w.2.im]
  have hb : PairStrip (B.g z.1 w.1) s δ (T ^ (p+δ)) M := by
    intro u hu hu'
    have hb' := h.cross z.1 w.1 (s+u) s.im (by rw [add_re]; linarith)
      (by rw [add_re]; linarith) hh
    rwa [add_im, add_sub_cancel_left] at hb'
  have hg (u : ℂ) (hu : 1 < u.re) :
      HasSum (fun b => coeff (B.u z.1) (B.u w.1) (fun _ => 1) b *
        (B.q.size b : ℂ) ^ (-u)) (B.g z.1 w.1 u / (u-1)) := by
    simp only [coeff_term, ofReal_one, one_mul]
    exact h.pairs z.1 w.1 u hu
  rw [← hi]
  exact pair_bound (h.regular z.1 w.1) hg hb (by positivity) hk hX hXY hδ
    (by linarith) hσ (by linarith) (by linarith)

end TruthMines.Results.CuspidalDensity
