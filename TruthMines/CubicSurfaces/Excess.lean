import TruthMines.CubicSurfaces.Balance

/-! # Ruling out excess points on one affine chart -/

open Real Finset MvPolynomial TruthMines.Core.NumberTheory.Arith
  TruthMines.Core.NumberTheory.Arith.Gauge NumberField
  TruthMines.Core.NumberTheory.Vojta.Geometry.ArithmeticJacobian
open scoped Classical
noncomputable section
namespace CubicSurfaces

variable {F : Form} {m K l n : ℕ} [NeZero m] {w : Batch F m K l n}

open Filter

theorem chart_few (h : F.IsHomogeneous 3) (hs : Smooth F)
    (hl : budget n ≤ l) (hk : budget n + (K+3) ≤ stock l n)
    (hm : 2 ≤ m)
    (gain : (m:ℝ)*K + 2*K + 3 ≤ (m-2:ℝ)*n*l) : Few F K l n := by
  obtain ⟨E⟩ := hs.loss
  have ht : Tendsto (fun X : ℕ => log X) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨X₀,h₀⟩ := eventually_atTop.1
    (ht.eventually (eventually_gt_atTop ((m : ℝ)*mean E.e)))
  refine few_of_estimate (m := m) h hl hk ⟨X₀,?_⟩
  intro w hX s he
  have hh := s.balance_bound h E he
  rw [Batch.parameter,Nat.cast_pow,log_pow] at hh
  push_cast at hh
  have hx : (m : ℝ)*mean E.e < log w.size := h₀ _ hX
  have hy : 0 ≤ log w.size := log_nonneg (by exact_mod_cast
    (show 1 ≤ w.size from le_trans (by decide) w.pos))
  have hz : (2 : ℝ) ≤ m := by exact_mod_cast hm
  linarith only [hh,hx,mul_le_mul_of_nonneg_right gain hy,
    mul_le_mul_of_nonneg_left w.log_modulus (sub_nonneg.mpr hz)]

def width (r : ℕ) := budget (r+1) + r + 8

theorem scales (h : F.IsHomogeneous 3) (hs : Smooth F) (r : ℕ) :
    Few F (r*width r) (width r) (r+1) := by
  have hl : budget (r+1) ≤ width r := by unfold width; omega
  have hw : 1 ≤ width r := by unfold width; omega
  have hm : 2 ≤ 6*(r+1) := by omega
  let _ : NeZero (6*(r+1)) := ⟨by omega⟩
  refine chart_few h hs hl ?_ hm ?_
  · unfold stock
    nlinarith
  · push_cast
    have hh : (1 : ℝ) ≤ width r := by exact_mod_cast hw
    nlinarith [show 0 ≤ (r:ℝ)*width r by positivity]

end CubicSurfaces
