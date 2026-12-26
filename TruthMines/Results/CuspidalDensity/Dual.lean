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
    (hX : 1 ≤ X) (hXY : X ≤ Y) (φ : ι × ℂ → ι × ℂ) (a : Mode → ℂ)
    {f : ι × ℂ → ℂ} (ha : ∀ z, ∑ b ∈ B.q.box Y, a b *
      gramRow B δ (φ z) b * bandMass B.q X Y δ k b = f z) :
    (∑ z ∈ S, B.order z * ‖f z‖) ^ 2 ≤
    (∑ b ∈ B.q.box Y, ‖a b‖ ^ 2 * bandMass B.q X Y δ k b) *
      ∑ z ∈ S, B.order z * ∑ w ∈ S, B.order w * ‖crossSum B X Y δ k (φ z) (φ w)‖ := by
  let v := fun (z : ι × ℂ) b => (B.order z : ℂ) * gramRow B δ (φ z) b
  have hw (b : Mode) (_ : b ∈ B.q.box Y) : 0 ≤ bandMass B.q X Y δ k b :=
    bandMass_nonneg B.q δ k b hX hXY
  have hg := gram_firstMoment (B.q.box Y) S a v hw
  have h1 (z : ι × ℂ) :
      ‖∑ b ∈ B.q.box Y, a b * v z b * bandMass B.q X Y δ k b‖ =
      B.order z * ‖f z‖ := by
    have h' : (∑ b ∈ B.q.box Y, a b * v z b * bandMass B.q X Y δ k b) =
        B.order z * f z := by
      rw [← ha z, Finset.mul_sum]
      exact sum_congr rfl fun b _ => by unfold v; ring
    rw [h', norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (B.order_nonneg z)]
  have h2 (z w : ι × ℂ) :
      ‖∑ b ∈ B.q.box Y, v z b * conj (v w b) * bandMass B.q X Y δ k b‖ =
      B.order z * (B.order w * ‖crossSum B X Y δ k (φ z) (φ w)‖) := by
    have h' : (∑ b ∈ B.q.box Y, v z b * conj (v w b) * bandMass B.q X Y δ k b) =
        B.order z * (B.order w * crossSum B X Y δ k (φ z) (φ w)) := by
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
    {z w : ι × ℂ}
    (hz : |z.2.im| ≤ H ∧ σ ≤ z.2.re ∧ z.2.re ≤ 1)
    (hw : |w.2.im| ≤ H ∧ σ ≤ w.2.re ∧ w.2.re ≤ 1) :
    ‖crossSum B X Y δ k z w‖ ≤ err X T p δ σ k +
      pairPole δ k * Y ^ (1 - (2 * σ - 1 - δ)) * ‖B.g z.1 w.1 1‖ /
        (1 + |z.2.im - w.2.im|) ^ 2 := by
  let s := samplePair z w δ
  obtain ⟨hzH,hzl,hzr⟩ := hz
  obtain ⟨hwH,hwl,hwr⟩ := hw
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

theorem gram_row_sum (h : B.Valid T p e δ H M) (hT : 1 ≤ T) (he : 0 ≤ e) (hA : e ≤ A)
    (hδ : 0 < δ) (hδ' : δ ≤ 1 / 4) (hk : M + 3 ≤ k) (hX : 1 ≤ X) (hXY : X ≤ Y)
    (hσ : 2 * δ ≤ 2 * σ - 1 - δ) {β : ℝ} (hβ : 1/2 ≤ β) (hs : Box S H β)
    (φ : ι × ℂ → ι × ℂ) (hf : ∀ z ∈ S, (φ z).1 = z.1 ∧ (φ z).2.im = z.2.im ∧
      σ ≤ (φ z).2.re ∧ (φ z).2.re ≤ 1) {z : ι × ℂ} (hz : z ∈ S) :
    ∑ w ∈ S, B.order w * ‖crossSum B X Y δ k (φ z) (φ w)‖ ≤
      (∑ w ∈ S, B.order w) * err X T p δ σ k + mainTerm Y T A δ σ M k := by
  have hY : 0 < Y := by linarith
  have hp := pairPole_nonneg hδ k
  have hr := sum_residues h hT he hA hδ (by linarith) hβ hs z.1 z.2.im
  let C := pairPole δ k * Y ^ (1 - (2 * σ - 1 - δ))
  have hc : 0 ≤ C := by unfold C; positivity
  apply le_trans _ (add_le_add le_rfl (mul_le_mul_of_nonneg_left hr hc))
  rw [sum_mul, Finset.mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun w hw => ?_
  have hp' (a : ι × ℂ) (ha : a ∈ S) :
      |(φ a).2.im| ≤ H ∧ σ ≤ (φ a).2.re ∧ (φ a).2.re ≤ 1 :=
    ⟨by rw [(hf a ha).2.1]; exact (hs a ha).1, (hf a ha).2.2⟩
  have hg := cross_le h hT hδ hδ' hk hX hXY hσ (hp' _ hz) (hp' _ hw)
  rw [(hf z hz).1, (hf w hw).1, (hf z hz).2.1, (hf w hw).2.1] at hg
  apply (mul_le_mul_of_nonneg_left hg (B.order_nonneg w)).trans
  exact le_of_eq (by unfold C; ring)

theorem mean_bound (h : B.Valid T p e δ H M) (hT : 1 ≤ T) (he : 0 ≤ e) (hA : e ≤ A)
    (hδ : 0 < δ) (hδ' : δ ≤ 1 / 4) (hk : M + 3 ≤ k) (hX : 1 ≤ X) (hXY : X ≤ Y)
    (hσ : 2 * δ ≤ 2 * σ - 1 - δ) {β : ℝ} (hβ : 1/2 ≤ β) (hs : Box S H β)
    (φ : ι × ℂ → ι × ℂ) (hf : ∀ z ∈ S, (φ z).1 = z.1 ∧ (φ z).2.im = z.2.im ∧
      σ ≤ (φ z).2.re ∧ (φ z).2.re ≤ 1)
    (a : Mode → ℂ) {f : ι × ℂ → ℂ} (ha : ∀ z, ∑ b ∈ B.q.box Y, a b *
      gramRow B δ (φ z) b * bandMass B.q X Y δ k b = f z)
    {C : ℝ} (hC : 0 ≤ C) (hc : ∑ b ∈ B.q.box Y, ‖a b‖ ^ 2 * bandMass B.q X Y δ k b ≤ C) :
    (∑ z ∈ S, B.order z * ‖f z‖)^2 ≤
      C * ((∑ z ∈ S, B.order z) * ((∑ z ∈ S, B.order z) * err X T p δ σ k +
        mainTerm Y T A δ σ M k)) := by
  apply (weighted_moment B S δ k hX hXY φ a ha).trans
  refine mul_le_mul hc ?_ ?_ hC
  · rw [sum_mul]
    exact sum_le_sum fun z hz => mul_le_mul_of_nonneg_left
      (gram_row_sum h hT he hA hδ hδ' hk hX hXY hσ hβ hs φ hf hz) (B.order_nonneg z)
  · exact sum_nonneg fun z _ => mul_nonneg (B.order_nonneg z)
      (sum_nonneg fun w _ => mul_nonneg (B.order_nonneg w) (norm_nonneg _))

end TruthMines.Results.CuspidalDensity
