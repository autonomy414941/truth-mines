module

public import TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.GeodesicFlow
import Mathlib.Tactic

/-! # The length factors as smooth functions of the hyperbolic cosine

For endpoint separation with cosine `c`, both the squared length and the
normalized inverse hyperbolic sine are physical functions smooth at c=1.
Their endpoint identities are proved from the logarithmic power series. -/
@[expose] public section
noncomputable section
open Filter Set Real
open scoped Topology ContDiff
namespace TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.Routhian.Radial

def disk (c : ℝ) := (c-1)/(c+1)
def squaredLength (c : ℝ) := 4 * disk c * (logKernel (disk c))^2
def lengthFactor (c : ℝ) := 2 * logKernel (disk c) / (c+1)

theorem disk_bounds {c : ℝ} (hc : 1 ≤ c) : 0 ≤ disk c ∧ disk c < 1 := by
  unfold disk
  exact ⟨div_nonneg (by linarith) (by linarith), (div_lt_one (by linarith)).2 (by linarith)⟩

theorem squaredLength_nonneg {c : ℝ} (hc : 1 ≤ c) : 0 ≤ squaredLength c :=
  mul_nonneg (mul_nonneg (by norm_num) (disk_bounds hc).1) (sq_nonneg _)

theorem lengthFactor_sq {c : ℝ} (hc : 1 ≤ c) :
    lengthFactor c ^ 2 * (c^2-1) = squaredLength c := by
  unfold lengthFactor squaredLength disk
  field_simp [show c+1≠0 by linarith]
  ring

theorem length_smooth {c : ℝ} (hc : 1 ≤ c) :
    ContDiffAt ℝ ⊤ squaredLength c ∧ ContDiffAt ℝ ⊤ lengthFactor c := by
  have hn : c + 1 ≠ 0 := by linarith
  have hd : ContDiffAt ℝ ⊤ disk c :=
    (contDiffAt_id.sub contDiffAt_const).div (contDiffAt_id.add contDiffAt_const) hn
  have hk := (logKernel_analytic (x:=disk c) (by rw [abs_of_nonneg (disk_bounds hc).1]; exact (disk_bounds hc).2)).contDiffAt
    (n:=⊤) |>.comp c hd
  exact ⟨(contDiffAt_const.mul hd).mul (hk.pow 2),
    (contDiffAt_const.mul hk).div (contDiffAt_id.add contDiffAt_const) hn⟩

/-- The matrix exponential of the canonical logarithm reaches the second
endpoint, including on the diagonal where the logarithm itself vanishes. -/
theorem endpoint_factors {c : ℝ} (hc : 1 ≤ c) :
    evenFlow (squaredLength c) 1 = c ∧ lengthFactor c * oddFlow (squaredLength c) 1 = 1 := by
  rcases eq_or_lt_of_le hc with h|h
  · subst c
    norm_num [lengthFactor,squaredLength,disk,evenFlow,oddFlow,ec]
  · let v := √(disk c)
    have hv : 0 < v := sqrt_pos.2 (div_pos (by linarith) (by linarith))
    have vsq : v^2 = disk c := sq_sqrt (disk_bounds hc).1
    have hv1 : v < 1 := by nlinarith [(disk_bounds hc).2]
    have hvI : v∈Ioo (-1:ℝ) 1 := ⟨by linarith,hv1⟩
    have hk := logKernel_square (v:=v) (by rwa [abs_of_pos hv])
    rw [vsq] at hk
    let z := 2*artanh v
    have zsq : z^2 = squaredLength c := by
      rw [squaredLength,← vsq]; dsimp [z]; rw [← vsq] at hk
      rw [← hk]; ring
    have hd : 0 < 1 - v^2 := by nlinarith
    let w := √(1-v^2)
    have wp : 0 < w := sqrt_pos.2 hd
    have wq : w^2 = 1-v^2 := sq_sqrt hd.le
    have hc1 : c+1 ≠ 0 := by linarith
    have C : cosh z = c := by
      rw [show z = 2*artanh v by rfl,cosh_two_mul,cosh_artanh hvI,sinh_artanh hvI]
      change (1/w)^2+(v/w)^2=c
      field_simp [wp.ne']
      rw [wq,vsq]
      unfold disk
      field_simp
      ring
    have S : lengthFactor c * sinh z = z := by
      rw [show z = 2*artanh v by rfl,sinh_two_mul,cosh_artanh hvI,sinh_artanh hvI,← hk]
      change lengthFactor c*(2*(v/w)*(1/w))=2*(v*logKernel (disk c))
      unfold lengthFactor
      field_simp [wp.ne',hc1]
      rw [wq,vsq]
      unfold disk
      field_simp
      ring
    have zp : z ≠ 0 := by
      intro e
      rw [e,cosh_zero] at C
      linarith
    have he := evenFlow_square z 1
    have ho := oddFlow_square z 1
    rw [zsq,one_mul,C] at he
    rw [zsq,one_mul] at ho
    exact ⟨he, mul_left_cancel₀ zp (by
      calc z*(lengthFactor c*oddFlow (squaredLength c) 1)
          = lengthFactor c*(z*oddFlow (squaredLength c) 1) := by ring
        _ = z*1 := by rw [ho,S,mul_one])⟩

end TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.Routhian.Radial
