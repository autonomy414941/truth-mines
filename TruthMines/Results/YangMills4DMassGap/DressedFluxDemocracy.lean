/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.YangMills4DMassGap.DressedFluxDiagonalVariance
public import TruthMines.Results.YangMills4DMassGap.DressedFluxSpectralCluster

/-! # Finite six-plane democratization in three directions

The bounds on the charged Fourier sum of a physical dressed law must
be proved from the actual page gluing. Here the three conditional
averaging bounds are inputs. Their composition is exactly the full
uniform six-plane average, with no remaining constraint on the flux.
-/

@[expose] public noncomputable section
namespace TruthMines.Results.YangMills4DMassGap.DressedFlux

open TruthMines.Core.InformationTheory.UniformAverage
open scoped Classical BigOperators

variable {A : Type} [Fintype A] [Nonempty A]

/-- Insert new electric coordinates in direction zero. -/
def electricReplace0 (x : SixFlux A) (u : Triple A) : SixFlux A := (x.1,u)

/-- Insert new electric coordinates (12,13,01) in direction one. -/
def electricReplace1 (x : SixFlux A) (u : Triple A) : SixFlux A :=
  ((u.1,u.2.1,x.1.2.2),(u.2.2,x.2.2.1,x.2.2.2))

/-- Insert new electric coordinates (12,23,02) in direction two. -/
def electricReplace2 (x : SixFlux A) (u : Triple A) : SixFlux A :=
  ((u.1,x.1.2.1,u.2.1),(x.2.1,u.2.2,x.2.2.2))

/-- The net six coordinates and three unused independent coordinates. -/
def replacementEquiv : (Triple A × Triple A × Triple A) ≃ (SixFlux A × Triple A) where
  toFun v := (((v.2.2.1,v.2.1.2.1,v.2.2.2.1),
    (v.2.1.2.2,v.2.2.2.2,v.1.2.2)),(v.1.1,v.1.2.1,v.2.1.1))
  invFun v := ((v.2.1,v.2.2.1,v.1.2.2.2),
    (v.2.2.2,v.1.1.2.1,v.1.2.1),(v.1.1.1,v.1.1.2.2,v.1.2.2.1))
  left_inv := by rintro ⟨⟨a,b,c⟩,⟨d,e,f⟩,⟨g,h,i⟩⟩; rfl
  right_inv := by rintro ⟨⟨⟨a,b,c⟩,⟨d,e,f⟩⟩,⟨g,h,i⟩⟩; rfl

theorem electricReplacement_avg (y : SixFlux A → ℝ) (x : SixFlux A) :
    avg (fun u : Triple A => avg (fun v : Triple A => avg (fun w : Triple A =>
      y (electricReplace2 (electricReplace1 (electricReplace0 x u) v) w)))) = avg y := by
  have he := avg_equiv (replacementEquiv (A:=A))
    (fun v => y (electricReplace2 (electricReplace1 (electricReplace0 x v.1) v.2.1) v.2.2))
    (fun v => y v.1) (fun _ => rfl)
  simp_rw [avg_prod] at he ⊢
  simpa only [avg_const] using he

/-- All values are at most the full average plus three one-direction
charged-sum bounds, since these three updates cover all six planes. -/
theorem flux_mean_defect (y : SixFlux A → ℝ) {w : ℝ}
    (h0 : ∀ x, |y x-avg (fun u => y (electricReplace0 x u))| ≤ w)
    (h1 : ∀ x, |y x-avg (fun u => y (electricReplace1 x u))| ≤ w)
    (h2 : ∀ x, |y x-avg (fun u => y (electricReplace2 x u))| ≤ w)
    (x : SixFlux A) : |y x-avg y| ≤ 3*w := by
  have combine (sgn : ℝ) (hs : sgn=1 ∨ sgn= -1) :
      sgn*y x ≤ sgn*avg y+3*w := by
    have hb (t m : ℝ) (hh : |t-m| ≤ w) : sgn*t ≤ sgn*m+w := by
      rcases hs with rfl|rfl <;> obtain ⟨hlo,hhi⟩ := abs_le.mp hh <;> linarith
    have hA := hb _ _ (h0 x)
    have hB := avg_mono (fun u : Triple A => hb _ _ (h1 (electricReplace0 x u)))
    have hC := avg_mono (fun u : Triple A => avg_mono (fun v : Triple A =>
      hb _ _ (h2 (electricReplace1 (electricReplace0 x u) v))))
    simp_rw [avg_add,avg_const_mul,avg_const] at hB hC
    rw [electricReplacement_avg] at hC
    linarith
  exact abs_le.mpr ⟨by linarith [combine (-1) (Or.inr rfl)],
    by linarith [combine 1 (Or.inl rfl)]⟩

/-- The small branch of the quadratic inequality in Lemma 4. -/
theorem quadratic_democracy_root {b c : ℝ} (hb : b ≤ 1/8) (hc : c ≤ 1/8)
    (hquad : 2*b-8*b^2 ≤ c) :
    b ≤ (1-Real.sqrt (1-8*c))/8 := by
  have hs : 0 ≤ 1-8*c := by linarith
  have he := Real.sq_sqrt hs
  have hr := Real.sqrt_nonneg (1-8*c)
  by_contra! h
  have hp := mul_pos (show 0 < Real.sqrt (1-8*c)-(1-8*b) by linarith)
    (show 0 < Real.sqrt (1-8*c)+(1-8*b) by linarith)
  nlinarith only [hp,he,hquad]

/-- Exact log maximum defect given the charged-sum bound and the actual
positive average's good-event normalization. -/
theorem log_flux_mean_defect (y : SixFlux A → ℝ) {z w e : ℝ}
    (hz : 0 < z) (he : 0 ≤ e)
    (havg : avg y = (1-e)*z)
    (h0 : ∀ x, |y x-avg (fun u => y (electricReplace0 x u))| ≤ w)
    (h1 : ∀ x, |y x-avg (fun u => y (electricReplace1 x u))| ≤ w)
    (h2 : ∀ x, |y x-avg (fun u => y (electricReplace2 x u))| ≤ w)
    (x : SixFlux A) (hy : 0 < y x) :
    Real.log (y x)-Real.log z ≤ 3*w/z := by
  have hd := (abs_le.mp (flux_mean_defect y h0 h1 h2 x)).2
  rw [havg] at hd
  have hp : y x/z ≤ 1+3*w/z := by
    apply (div_le_iff₀ hz).2
    rw [add_mul,one_mul,div_mul_cancel₀ _ hz.ne']
    nlinarith [mul_nonneg he hz.le]
  rw [← Real.log_div hy.ne' hz.ne']
  linarith [Real.log_le_sub_one_of_pos (div_pos hy hz)]

end TruthMines.Results.YangMills4DMassGap.DressedFlux
