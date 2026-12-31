module

public import TruthMines.Core.NumberTheory.Analytic.DirichletZeros.Ingham.RieszBand
public import TruthMines.Results.CuspidalDensity.Series

/-! # Pair correlations with just the diagonal pole -/

@[expose] public noncomputable section

namespace TruthMines.Results.CuspidalDensity

open TruthMines.Core.NumberTheory.Analytic.RieszPolynomial

open Finset Complex
open scoped ComplexConjugate

open TruthMines.Core.NumberTheory.Analytic
open TruthMines.Core.NumberTheory.Analytic.DirichletAFE
open MeasureTheory

variable {G : ℂ → ℂ} {q : Scale} {a : Mode → ℂ} {k M : ℕ} {X Y δ L : ℝ} {s : ℂ}

theorem pair_right
    (hg : ∀ w : ℂ, 1 < w.re → HasSum (fun b => a b * (q.size b : ℂ) ^ (-w)) (G w / (w - 1)))
    (hk : 2 ≤ k) (hX : 0 < X) (hXY : X ≤ Y) (hs : 0 ≤ s.re) :
    verticalIntegral (bandPoleIntegrand G k X Y s) 2 = mpoly q a Y (band k X Y) s := by
  let F := fun w => G w / (w - 1)
  obtain ⟨iX, eX⟩ := mpoly_right (F := F) hg hk hX hXY hs
  obtain ⟨iY, eY⟩ := mpoly_right (F := F) hg hk (hX.trans_le hXY) le_rfl hs
  rw [mpoly_band, ← eX, ← eY]
  exact vertical_band_sub (F := F) (fun t => bandPoleIntegrand_eq G k X Y s _) iX iY

def PairStrip (G : ℂ → ℂ) (s : ℂ) (δ L : ℝ) (M : ℕ) : Prop :=
  ∀ z : ℂ, δ - s.re ≤ z.re → z.re ≤ 2 →
    ‖G (s+z)‖ ≤ (1 + ‖s+z-1‖) * L * (1 + |z.im|) ^ M

theorem pair_shift (hg : Differentiable ℂ G) (hb : PairStrip G s δ L M) (hL : 0 ≤ L)
    (hk : M + 3 ≤ k) (hX : 1 ≤ X) (hXY : X ≤ Y) (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2)
    (hs : 0 ≤ s.re) (hs' : s.re ≤ 1) :
    verticalIntegral (bandPoleIntegrand G k X Y s) 2 =
      verticalIntegral (bandPoleIntegrand G k X Y s) (δ - s.re) + bandNumerator G k X Y s (1-s) := by
  have hX0 : 0 < X := by linarith
  have hd : DifferentiableOn ℂ (bandNumerator G k X Y s)
      {z : ℂ | δ - s.re ≤ z.re ∧ z.re ≤ 2} := by
    exact bandNumerator_differentiableOn hX0 (hX0.trans_le hXY)
      (hg.comp ((differentiable_const s).add differentiable_id)).differentiableOn
      (fun z hz => by linarith [hz.1])
  have hK : (2 : ℝ) ≤ 2 / δ := (le_div_iff₀ hδ).mpr (by linarith)
  have he : (2 : ℝ) / (2 / δ) = δ := by field_simp [hδ.ne']
  refine band_shift hX hXY (m := M + 1) hK
    (a := δ - s.re) (by rw [he]; linarith) (by omega : M + 1 + 2 ≤ k)
    (A := (‖s‖ + 4) * L) (by positivity) (by simp; linarith) (by simp; linarith)
    (by simp; linarith) hd ?_
  intro z hz hz' _
  have hs1 : ‖s - 1‖ ≤ ‖s‖ + 1 := by simpa using norm_sub_le s (1 : ℂ)
  have hr : 1 + ‖s + z - 1‖ ≤ (‖s‖ + 4) * (1 + |z.im|) := calc
    _ = ‖(s - 1) + z‖ + 1 := by rw [show s + z - 1 = (s - 1) + z by ring, add_comm 1]
    _ ≤ (‖s - 1‖ + 3) * (1 + |z.im|) :=
      norm_band_argument _ _ (abs_le.mpr ⟨by linarith, hz'⟩)
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  refine (hb z hz hz').trans ?_
  calc
    _ ≤ ((‖s‖ + 4) * (1 + |z.im|)) * L * (1 + |z.im|) ^ M := by gcongr
    _ = _ := by rw [pow_succ]; ring

end TruthMines.Results.CuspidalDensity
