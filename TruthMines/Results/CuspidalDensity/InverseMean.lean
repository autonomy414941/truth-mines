module

public import TruthMines.Core.NumberTheory.Analytic.DirichletAFE.VerticalContourBounds
public import TruthMines.Results.CuspidalDensity.Dual
public import TruthMines.Results.CuspidalDensity.InverseColumn

/-! # First moments of the inverse and both parts of the functional equation -/

@[expose] public noncomputable section

namespace TruthMines.Results.CuspidalDensity

open TruthMines.Core.NumberTheory.Analytic.DirichletAFE.Contour (line)

open Finset Complex
open scoped ComplexConjugate

open TruthMines.Core.NumberTheory.Analytic
open TruthMines.Core.NumberTheory.Analytic.DirichletAFE
open MeasureTheory

variable {ι : Type} {B : Family ι} {T p e X Y δ H σ A : ℝ} {M k : ℕ}
  {S : Finset (ι × ℂ)}

def invEnergy (X T δ : ℝ) (k : ℕ) : ℝ := (2 ^ k : ℝ) ^ 2 * X ^ (3*δ) * T ^ δ
def invError (T p δ : ℝ) (k : ℕ) : ℝ := pairError δ k * T ^ (p+δ)
def invMain (X T A δ : ℝ) (M k : ℕ) : ℝ :=
  pairPole δ k * (2 * X) * (T ^ δ * (crowdFactor A δ M * T ^ δ))

def massSum (B : Family ι) (S : Finset (ι × ℂ)) : ℝ := ∑ z ∈ S, B.order z

theorem massSum_nonneg (B : Family ι) (S : Finset (ι × ℂ)) : 0 ≤ massSum B S :=
  sum_nonneg fun z _ => B.order_nonneg z

def invSize (R X T p A δ : ℝ) (M k : ℕ) : ℝ :=
  invEnergy X T δ k * (R * (R * invError T p δ k + invMain X T A δ M k))

theorem box_mean (h : B.Valid T p e δ H M) (hT : 1 ≤ T) (he : 0 ≤ e) (hA : e ≤ A)
    (hδ : 0 < δ) (hδ' : δ ≤ 1 / 4) (hk : M + 3 ≤ k) (hX : 1 ≤ X)
    (hσ : 1/2 ≤ σ) (hs : Box S H σ) {c : Mode → ℂ} (hc : ∀ a, ‖c a‖ ≤ 2 ^ degree a) (t : ℝ) :
    (∑ z ∈ S, B.order z * ‖boxValue B c X t z‖)^2 ≤ invSize (massSum B S) X T p A δ M k := by
  have hX' : 1 ≤ 2 * X := by linarith
  have ha : 2*δ ≤ 2 * auxReal δ - 1 - δ := by unfold auxReal; linarith
  have hf (z : ι × ℂ) (_ : z ∈ S) :
      (translateRow δ z).1 = z.1 ∧ (translateRow δ z).2.im = z.2.im ∧
      auxReal δ ≤ (translateRow δ z).2.re ∧ (translateRow δ z).2.re ≤ 1 := by
    simp [translateRow, auxReal]
    linarith
  have h1 : 1 ≤ k := by omega
  have hg := mean_bound h hT he hA hδ hδ' hk le_rfl hX' ha hσ hs _ hf
    (boxAtom B c X δ k t) (gram_box B c hX δ h1 t) (by positivity) (box_column h hX hδ h1 hc t)
  have heq : err 1 T p δ (auxReal δ) k = invError T p δ k := by simp [err,invError]
  rw [heq] at hg
  have hb : mainTerm (2*X) T A δ (auxReal δ) M k ≤ invMain X T A δ M k := by
    have hp := pairPole_nonneg hδ k
    have hc := crowdFactor_nonneg (he.trans hA) hδ M
    have hu := Real.rpow_le_rpow_of_exponent_le hX'
      (show 1 - (2 * auxReal δ - 1 - δ) ≤ 1 by linarith)
    rw [Real.rpow_one] at hu
    unfold mainTerm invMain
    gcongr
  have hn := massSum_nonneg B S
  exact hg.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl hb) hn) (by positivity))

def detectMean (B : Family ι) (S : Finset (ι × ℂ)) (X Y : ℝ) (k : ℕ) : ℝ :=
  ∑ z ∈ S, B.order z * ‖B.detect X Y k z.1 z.2‖

theorem detector_mean (h : B.Valid T p e δ H M) (hT : 1 ≤ T) (he : 0 ≤ e) (hA : e ≤ A)
    (hδ : 0 < δ) (hδ' : δ ≤ 1 / 4) (hk : M + 3 ≤ k) (hX : 1 ≤ X) (hXY : X ≤ Y)
    (hσ : 2 * δ ≤ 2 * σ - 1 - δ) (hs : Box S H σ) :
    detectMean B S X Y k ^ 2 ≤ T ^ δ * (massSum B S * (massSum B S * err X T p δ σ k +
      mainTerm Y T A δ σ M k)) :=
  mean_bound h hT he hA hδ hδ' hk hX hXY hσ (by linarith) hs id
    (fun z hz => ⟨rfl,rfl,(hs z hz).2⟩) (sieveAtom B X)
    (fun z => gram_detect B X Y δ k z) (by positivity) (column_bound h hX hXY k)

def center (z : ι × ℂ) (t : ℝ) : ℂ := line (1/2) (z.2.im + t)

def criticalShort (B : Family ι) (X t : ℝ) (z : ι × ℂ) : ℂ :=
  short B.q (B.u z.1) B.v X (center z t)

theorem critical_inverse (h : B.Valid T p e δ H M) (hT : 1 ≤ T) (he : 0 ≤ e)
    (hA : e ≤ A) (hδ : 0 < δ) (hδ' : δ ≤ 1/4) (hk : M + 3 ≤ k)
    (hX : 1 ≤ X) (hY : X ≤ Y) (hσ : 1/2 ≤ σ) (hs : Box S H σ) (t : ℝ) :
    (∑ z ∈ S, B.order z * ‖criticalShort B X t z‖) ^ 2 ≤
      invSize (massSum B S) Y T p A δ M k := by
  have hc (a : Mode) : ‖(cut B.q X a : ℂ)‖ ≤ (2:ℝ) ^ degree a := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact (abs_cut _ _ _).trans (one_le_pow₀ (by norm_num))
  have hh := box_mean h hT he hA hδ hδ' hk (hX.trans hY) hσ hs hc t
  have hsub : B.q.box X ⊆ B.q.box Y := by
    intro b hb
    rw [B.q.mem_box] at hb ⊢
    exact hb.trans hY
  have hq (z : ι × ℂ) :
      boxValue B (fun a => (cut B.q X a : ℂ)) Y t z = criticalShort B X t z := by
    rw [boxValue, ← sum_subset hsub (fun a _ ha => by simp [cut,ha])]
    exact sum_congr rfl fun a ha => by simp [cut,ha,center]
  simp_rw [hq] at hh
  exact hh

theorem critical_product (h : B.Valid T p e δ H M) (hT : 1 ≤ T) (he : 0 ≤ e)
    (hA : e ≤ A) (hδ : 0 < δ) (hδ' : δ ≤ 1/4) (hk : M + 3 ≤ k)
    (hX : 1 ≤ X) (hY : 1 ≤ Y) (hσ : 1/2 ≤ σ) (hs : Box S H σ)
    (t : ℝ) {w : ℂ} (hw : 0 ≤ w.re) :
    (∑ z ∈ S, B.order z * ‖criticalShort B X t z *
      initial B.q (B.u z.1) B.v Y (center z t + w)‖) ^ 2 ≤
      invSize (massSum B S) (X*Y) T p A δ M k := by
  have hh := box_mean h hT he hA hδ hδ' hk (one_le_mul_of_one_le_of_one_le hX hY)
    hσ hs (joint_bound B.q X Y hw) t
  simp_rw [boxValue, joint_product] at hh
  exact hh

end TruthMines.Results.CuspidalDensity
