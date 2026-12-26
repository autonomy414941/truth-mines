module

public import TruthMines.Results.KillingScreenRigidity.Geometry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity

@[expose] public section

noncomputable section
open Filter Set Real
open scoped ContDiff Topology
open TruthMines.Results.SmoothExtremalKerrUniqueness

namespace TruthMines.Results.KillingScreenRigidity

open TruthMines.Results.StationaryPrehorizonClosure (along ex ey along_smooth along_comm along_eq along_zero)

/-! # Coefficients of the polar frame with a fixed transverse vector -/

section Definitions
variable (g : Sym2Field4) (T : VecField4) (d : Surface) (Z : Vec4)

def crossT (q : Plane) := bilinForm4 (g (curve d q)) (T (curve d q)) Z
def crossW (q : Plane) := bilinForm4 (g (curve d q)) (W d q) Z
def crossV (q : Plane) := bilinForm4 (g (curve d q)) (V d q) Z
def crossZ (q : Plane) := bilinForm4 (g (curve d q)) Z Z
def polarFrame (q : Plane) := frame (T (curve d q)) (V d q) (W d q) Z
def signed (q : Plane) := (polarFrame T d Z q).det * density g (curve d q)

def leading (q : Plane) :=
  scale g d q ^ 2 * crossT g T d Z q - L g T d q * crossW g d Z q

def minor (q : Plane) :=
  scale g d q ^ 2 * (crossZ g d Z q - crossV g d Z q ^ 2) - crossW g d Z q ^ 2

def transverseCurl (q : Plane) :=
  wedge (jacobian (flat g T) (curve d q)) (V d q) Z

def coeff (q : Plane) :=
  correction (scale g d q) (signed g T d Z q) (leading g T d Z q)
    (minor g d Z q) (transverseCurl g T d Z q) (crossW g d Z q)
    (B g T d q) (along ex (X g T d) q) (L g T d q)

def coeffA (q : Plane) := coeff g T d Z q + along ex (scale g d) q / scale g d q
def coeffB (q : Plane) := coeff g T d Z q / 2 - along ex (scale g d) q / scale g d q

end Definitions

theorem smooth_det {q : Plane} {M : Plane → Mat}
    (hm : ∀ i, ContDiffAt ℝ ∞ (fun x => M x i) q) :
    ContDiffAt ℝ ∞ (fun x => (M x).det) q := by
  have he : (fun x => (M x).det) = fun x => ∑ σ : Equiv.Perm (Fin 4),
        ((Equiv.Perm.sign σ : ℤ) : ℝ) *
          (M x (σ 0) 0 * M x (σ 1) 1 * M x (σ 2) 2 * M x (σ 3) 3) := by
    ext x
    simp [Matrix.det_apply, Fin.prod_univ_four, Units.smul_def, zsmul_eq_mul, mul_assoc]
  rw [he]
  exact ContDiffAt.sum fun σ _ => contDiffAt_const.mul
    ((((coord (hm (σ 0)) 0).mul (coord (hm (σ 1)) 1)).mul
      (coord (hm (σ 2)) 2)).mul (coord (hm (σ 3)) 3))

variable {g : Sym2Field4} {T : VecField4} {d : Surface} {U : Set Vec4} {q : Plane} {Z : Vec4}

namespace DiskPoint

variable (h : DiskPoint g T U d q)
include h

theorem adapted (Z : Vec4) :
    Adapted (g (curve d q)) (T (curve d q)) (V d q) (W d q) Z (X g T d q) (L g T d q)
      (scale g d q ^ 2) (crossT g T d Z q) (crossW g d Z q) (crossV g d Z q)
      (crossZ g d Z q) :=
  ⟨h.sym h.mem, rfl, h.tv, rfl, rfl, h.vv, h.vw, rfl, h.scale_sq.symm, rfl, rfl⟩

theorem det (Z : Vec4) :
    signed g T d Z q ^ 2 * scale g d q ^ 2 =
      leading g T d Z q ^ 2 + (L g T d q ^ 2 - scale g d q ^ 2 * X g T d q) *
        minor g d Z q := by
  rw [signed, mul_pow, density, Real.sq_sqrt (neg_nonneg.mpr
    (h.vacuum.lorentzian _ h.mem).det_neg.le)]
  exact (h.adapted Z).det

theorem twist_frame (Z : Vec4) :
    signed g T d Z q * compW d (twist g T) q =
      leading g T d Z q * along ex (X g T d) q +
      (L g T d q ^ 2 - scale g d q ^ 2 * X g T d q) * transverseCurl g T d Z q -
      (L g T d q * crossT g T d Z q - crossW g d Z q * X g T d q) * B g T d q := by
  rw [signed, compW, mul_assoc, h.twist_eq h.mem, mul_neg, ← neg_mul, h.X_deriv]
  exact (h.adapted Z).twist _

theorem signed_cont (Z : Vec4) : ContinuousAt (signed g T d Z) q := by
  have hs : ∀ i, ContDiffAt ℝ ∞ (fun x => polarFrame T d Z x i) q := by
    intro i
    fin_cases i
    · exact h.smooth_T
    · exact smooth_V h.smooth
    · exact smooth_W h.smooth
    · exact contDiffAt_const
  exact ((smooth_det hs).mul ((h.smooth_density h.mem).comp q
    (smooth_curve h.smooth))).continuousAt

theorem smooth_crossW (Z : Vec4) : ContDiffAt ℝ ∞ (crossW g d Z) q :=
  smooth_pair (M := g ∘ curve d) h.smooth_g (smooth_W h.smooth) contDiffAt_const

theorem smooth_leading (Z : Vec4) : ContDiffAt ℝ ∞ (leading g T d Z) q :=
  ((h.smooth_scale.pow 2).mul (smooth_pair (M := g ∘ curve d) h.smooth_g
    h.smooth_T contDiffAt_const)).sub (h.smooth_L.mul (h.smooth_crossW Z))

theorem smooth_minor (Z : Vec4) : ContDiffAt ℝ ∞ (minor g d Z) q := by
  have hw : ContDiffAt ℝ ∞ (crossZ g d Z) q :=
    smooth_pair (M := g ∘ curve d) h.smooth_g contDiffAt_const contDiffAt_const
  have hv : ContDiffAt ℝ ∞ (crossV g d Z) q :=
    smooth_pair (M := g ∘ curve d) h.smooth_g (smooth_V h.smooth) contDiffAt_const
  exact ((h.smooth_scale.pow 2).mul (hw.sub (hv.pow 2))).sub ((h.smooth_crossW Z).pow 2)

theorem coeff_cont (ha : 0 < leading g T d Z q) (hn : signed g T d Z q ≠ 0) :
    ContinuousAt (coeff g T d Z) q := by
  have hh := h.smooth_scale.continuousAt
  have hs := (h.signed_cont Z).abs
  have hr := h.positive_scale
  have he : 0 < |signed g T d Z q| * scale g d q + leading g T d Z q := by positivity
  have hq : ContinuousAt (transverseCurl g T d Z) q :=
    (h.smooth_wedge (smooth_V h.smooth) (contDiffAt_const (c := Z))).continuousAt
  have hc := (h.smooth_crossW Z).continuousAt
  have hb := h.smooth_B.continuousAt
  have hx := (along_smooth h.smooth_X ex).continuousAt
  exact (hh.div hs (abs_ne_zero.mpr hn)).mul
    ((hq.sub ((hc.mul hb).div (hh.pow 2) (pow_ne_zero 2 hr.ne'))).sub
      (((h.smooth_minor Z).continuousAt.mul (hx.sub
        ((h.smooth_L.continuousAt.mul hb).div (hh.pow 2) (pow_ne_zero 2 hr.ne')))).div
        ((hs.mul hh).add (h.smooth_leading Z).continuousAt) he.ne'))

theorem coeffs_cont (ha : 0 < leading g T d Z q) (hn : signed g T d Z q ≠ 0) :
    ContinuousAt (coeffA g T d Z) q ∧ ContinuousAt (coeffB g T d Z) q := by
  have hc := h.coeff_cont ha hn
  have hh := (along_smooth h.smooth_scale ex).continuousAt.div
    h.smooth_scale.continuousAt h.positive_scale.ne'
  exact ⟨hc.add hh, (hc.div_const 2).sub hh⟩

omit h in
theorem balance (hr : ∀ᶠ y in 𝓝 q, DiskPoint g T U d y) (hp : 0 < q.1)
    (ha : 0 < leading g T d Z q) (hn : signed g T d Z q ≠ 0)
    {σ : ℝ} (hσ : σ * |signed g T d Z q| = signed g T d Z q) :
    along ex (flux (L g T d) (scale g d) (X g T d)) q =
      -σ * compW d (twist g T) q +
      coeffA g T d Z q * flux (L g T d) (scale g d) (X g T d) q +
      (coeffB g T d Z q - 1 / q.1) * transport (L g T d) (scale g d) q := by
  have h := hr.self_of_nhds
  exact flux_identity h.smooth_L h.smooth_scale h.smooth_X h.positive_scale
    (B_eq hr hp) (corrected_twist h.positive_scale ha hn hσ rfl (h.det Z) (h.twist_frame Z))

end DiskPoint

end TruthMines.Results.KillingScreenRigidity
end
