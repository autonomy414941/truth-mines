module

public import TruthMines.Results.StationaryPrehorizonClosure.Statement
public import TruthMines.DegenerateErgoregionKillingExtension.TwistPotentialAndCircularity4
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section
open Filter Set
open scoped ContDiff Topology
open TruthMines.Results.SmoothExtremalKerrUniqueness

namespace TruthMines.Results.StationaryPrehorizonClosure

/-! # Vacuum identities in the stationary chart

The two legacy inputs are twist closure and positivity of the screen
modulo the null line. No property of an exterior is used.
-/

abbrev Ix := Fin 4

def α (g : Sym2Field4) (j : Ix) (p : Vec4) : ℝ := g p j 0

abbrev X (g : Sym2Field4) : Vec4 → ℝ := α g 0
abbrev c (g : Sym2Field4) : Vec4 → ℝ := α g 3

def curl (g : Sym2Field4) (i j : Ix) (p : Vec4) : ℝ :=
  pderiv4 i (α g j) p - pderiv4 j (α g i) p

def tw (g : Sym2Field4) (j : Ix) (p : Vec4) :=
  TruthMines.DegenerateErgoregionKillingExtension.twistOneForm4 g timeField p j

def dual (g : Sym2Field4) (p : Vec4) (i : Ix) :=
  TruthMines.DegenerateErgoregionKillingExtension.twistDualVec4 g timeField p i

def A (g : Sym2Field4) (j : Ix) (p : Vec4) : ℝ := -α g j p / c g p

def H (g : Sym2Field4) (j : Ix) (p : Vec4) : Vec4 :=
  basisVec4 j + A g j p • basisVec4 3

def G (g : Sym2Field4) (i j : Ix) (p : Vec4) : ℝ :=
  g p i j + A g i p * g p 3 j + A g j p * g p i 3 +
    A g i p * A g j p * g p 3 3

def mixed (g : Sym2Field4) (i : Ix) (p : Vec4) : ℝ :=
  g p i 3 + A g i p * g p 3 3

def density (g : Sym2Field4) (p : Vec4) : ℝ := Real.sqrt (-(g p).det)

def discr (g : Sym2Field4) (p : Vec4) : ℝ :=
  G g 1 1 p * G g 2 2 p - G g 1 2 p ^ 2

def area (g : Sym2Field4) (p : Vec4) : ℝ := Real.sqrt (discr g p)

def horiz (g : Sym2Field4) (i : Ix) (f : Ix → Vec4 → ℝ) (p : Vec4) : ℝ :=
  f i p + A g i p * f 3 p

def Xd (g : Sym2Field4) (i : Ix) := pderiv4 i (X g)

def u (g : Sym2Field4) (i : Ix) := horiz g i (Xd g)

def Q (g : Sym2Field4) (i : Ix) := curl g i 3

/-- dα(H₁,H₂) -/
def twistScreen (g : Sym2Field4) (p : Vec4) : ℝ :=
  curl g 1 2 p + A g 2 p * Q g 1 p - A g 1 p * Q g 2 p

variable {g : Sym2Field4} {U : Set Vec4} {p : Vec4}

structure Stationary (g : Sym2Field4) (U : Set Vec4) : Prop where
  vacuum : SatisfiesEinsteinVacuum4 g U
  killing : IsKillingField4 timeField g U

namespace Stationary

variable (h : Stationary g U)

include h

theorem vac : TruthMines.DegenerateErgoregionKillingExtension.SatisfiesEinsteinVacuum4 g U :=
  ⟨⟨h.vacuum.open_domain, h.vacuum.smooth, fun x hx =>
    ⟨(h.vacuum.lorentzian x hx).symm, (h.vacuum.lorentzian x hx).det_neg,
      (h.vacuum.lorentzian x hx).timelike_split⟩⟩, h.vacuum.ricci_zero⟩

theorem kill : TruthMines.DegenerateErgoregionKillingExtension.IsKillingField4 timeField g U :=
  ⟨h.killing.smooth, h.killing.killing⟩

theorem sym (hp : p ∈ U) (i j : Ix) : g p i j = g p j i :=
  (h.vacuum.lorentzian p hp).symm.apply j i

theorem closed (hp : p ∈ U) (i j : Ix) :
    pderiv4 i (tw g j) p = pderiv4 j (tw g i) p :=
  TruthMines.DegenerateErgoregionKillingExtension.pderiv4_twistOneForm4_comm_of_vacuum h.vac h.kill hp i j

theorem smoothα (hp : p ∈ U) (i : Ix) : ContDiffAt ℝ ∞ (α g i) p :=
  (h.vacuum.smooth i 0).contDiffAt (h.vacuum.open_domain.mem_nhds hp)

theorem smoothTw (hp : p ∈ U) (i : Ix) : ContDiffAt ℝ ∞ (tw g i) p :=
  (TruthMines.DegenerateErgoregionKillingExtension.contDiffOn_twistOneForm4 h.vac.toIsSmoothLorentzianMetric4 h.kill i).contDiffAt
    (h.vacuum.open_domain.mem_nhds hp)

theorem tconst (hp : p ∈ U) (i : Ix) : pderiv4 0 (α g i) p = 0 := by
  have h0 := h.killing.killing p hp i 0
  simp [lieDerivMetric4, timeField, basisVec4, pderiv4] at h0
  exact h0

omit h in
theorem lower (g : Sym2Field4) (i : Ix) (p : Vec4) :
    TruthMines.DegenerateErgoregionKillingExtension.covectorLower4 g timeField p i = α g i p := by
  simp [TruthMines.DegenerateErgoregionKillingExtension.covectorLower4, timeField, α, basisVec4]

theorem curl_eq (hp : p ∈ U) (i j : Ix) :
    TruthMines.DegenerateErgoregionKillingExtension.covDerivCovec4 g timeField p i j -
    TruthMines.DegenerateErgoregionKillingExtension.covDerivCovec4 g timeField p j i = curl g i j p := by
  have he := fun k => TruthMines.DegenerateErgoregionKillingExtension.christoffel4_symm_on (g := g) h.vacuum.open_domain
    (fun x hx => (h.vacuum.lorentzian x hx).symm) hp k i j
  unfold TruthMines.DegenerateErgoregionKillingExtension.covDerivCovec4
  simp_rw [lower, he]
  unfold curl
  change (_ - _) - (_ - _) = _ - _
  rw [sub_sub_sub_cancel_right]
  rfl

end Stationary

/-- Open conditions needed for the horizontal frame. The screen inequalities
are proved at each null point below. -/
structure Regular (g : Sym2Field4) (U : Set Vec4) (p : Vec4) : Prop where
  mem : p ∈ U
  trans : 0 < c g p
  pos : 0 < G g 2 2 p
  det : 0 < discr g p
  coeff : 0 < c g p ^ 2 - X g p * g p 3 3

namespace Stationary
variable (h : Stationary g U)

omit h in
theorem A_mul (hc : 0 < c g p) (i : Ix) : A g i p * c g p = -α g i p :=
  div_mul_cancel₀ _ hc.ne'

include h

theorem G_sym (hp : p ∈ U) (i j : Ix) : G g i j p = G g j i p := by
  unfold G
  rw [h.sym hp i j, h.sym hp 3 j, h.sym hp i 3]
  ring

theorem screen22 (hp : p ∈ U) (hx : X g p = 0) (hc : 0 < c g p) :
    0 < G g 2 2 p := by
  let a := A g 2 p
  let w : Vec4 := mkVec4 0 0 1 a
  have ht : basisVec4 0 ≠ 0 := by
    intro hh
    simpa [basisVec4] using congrFun hh 0
  have hnull : TruthMines.DegenerateErgoregionKillingExtension.quadForm4 (g p) (basisVec4 0) = 0 := by
    simpa [TruthMines.DegenerateErgoregionKillingExtension.quadForm4, TruthMines.DegenerateErgoregionKillingExtension.bilinForm4, basisVec4, X, α] using hx
  have hw : TruthMines.DegenerateErgoregionKillingExtension.bilinForm4 (g p) (basisVec4 0) w = 0 := by
    have he : a * g p 3 0 = -g p 2 0 := A_mul hc 2
    simp [TruthMines.DegenerateErgoregionKillingExtension.bilinForm4, basisVec4, w, mkVec4, Fin.sum_univ_four]
    rw [h.sym hp 0 2, h.sym hp 0 3]
    linarith
  have hs := TruthMines.DegenerateErgoregionKillingExtension.lorentzian_null_orth_nonneg_iff_collinear
    (h.vac.lorentzian p hp) ht hnull hw
  have hne : TruthMines.DegenerateErgoregionKillingExtension.quadForm4 (g p) w ≠ 0 := by
    intro hz
    obtain ⟨t, ht'⟩ := hs.2.mp hz
    simpa [w, mkVec4, basisVec4] using congrFun ht' 2
  have he : TruthMines.DegenerateErgoregionKillingExtension.quadForm4 (g p) w = G g 2 2 p := by
    simp [TruthMines.DegenerateErgoregionKillingExtension.quadForm4, TruthMines.DegenerateErgoregionKillingExtension.bilinForm4, w, mkVec4, G, a, Fin.sum_univ_four]
    ring
  rw [← he]
  exact lt_of_le_of_ne hs.1 (Ne.symm hne)

end Stationary

/-- Determinant of the three spatial metric components. -/
def spatialDet (g : Sym2Field4) (p : Vec4) : ℝ :=
  g p 1 1 * (g p 2 2 * g p 3 3 - g p 2 3 * g p 3 2) -
  g p 1 2 * (g p 2 1 * g p 3 3 - g p 2 3 * g p 3 1) +
  g p 1 3 * (g p 2 1 * g p 3 2 - g p 2 2 * g p 3 1)

namespace Stationary
variable (h : Stationary g U)
include h

set_option maxHeartbeats 800000 in
theorem det_eq (hp : p ∈ U) (hc : 0 < c g p) :
    (g p).det = X g p * spatialDet g p - c g p ^ 2 * discr g p := by
  rw [Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_four, Matrix.det_fin_three, Matrix.submatrix_apply]
  norm_num [Fin.succAbove, Fin.castSucc, Fin.succ]
  unfold spatialDet discr G A X c α
  have hc' : 0 < g p 3 0 := hc
  rw [h.sym hp 0 1, h.sym hp 0 2, h.sym hp 0 3, h.sym hp 1 2,
    h.sym hp 1 3, h.sym hp 2 3]
  field_simp
  ring

theorem regular_of_null (hp : p ∈ U) (hx : X g p = 0) (hc : 0 < c g p) :
    Regular g U p := by
  refine ⟨hp, hc, h.screen22 hp hx hc, ?_, ?_⟩
  · have hdet := (h.vacuum.lorentzian p hp).det_neg
    rw [h.det_eq hp hc, hx, zero_mul, zero_sub] at hdet
    exact pos_of_mul_pos_right (neg_neg_iff_pos.mp hdet) (sq_nonneg _)
  · rw [hx, zero_mul, sub_zero]
    positivity

theorem metric (hp : p ∈ U) (i j : Ix) :
    ContDiffAt ℝ ∞ (fun x => g x i j) p :=
  (h.vacuum.smooth i j).contDiffAt (h.vacuum.open_domain.mem_nhds hp)

theorem smoothA (hr : Regular g U p) (i : Ix) :
    ContDiffAt ℝ ∞ (A g i) p :=
  (h.smoothα hr.mem i).neg.div (h.smoothα hr.mem 3) hr.trans.ne'

theorem smoothG (hr : Regular g U p) (i j : Ix) :
    ContDiffAt ℝ ∞ (G g i j) p := by
  unfold G
  have hg := h.metric hr.mem
  have ha := h.smoothA hr
  fun_prop

theorem smoothMixed (hr : Regular g U p) (i : Ix) :
    ContDiffAt ℝ ∞ (mixed g i) p :=
  (h.metric hr.mem i 3).add ((h.smoothA hr i).mul (h.metric hr.mem 3 3))

theorem smoothDiscr (hr : Regular g U p) :
    ContDiffAt ℝ ∞ (discr g) p :=
  ((h.smoothG hr 1 1).mul (h.smoothG hr 2 2)).sub ((h.smoothG hr 1 2).pow 2)

theorem regular_nhds (hr : Regular g U p) : ∀ᶠ x in 𝓝 p, Regular g U x := by
  have hg := h.metric hr.mem
  have hd := h.smoothDiscr hr
  have hc : ContDiffAt ℝ ∞ (c g) p := h.smoothα hr.mem 3
  have hx : ContDiffAt ℝ ∞ (X g) p := h.smoothα hr.mem 0
  have hk := ((hc.pow 2).sub (hx.mul (hg 3 3))).continuousAt
  filter_upwards [h.vacuum.open_domain.eventually_mem hr.mem,
    hc.continuousAt.eventually (lt_mem_nhds hr.trans),
    (h.smoothG hr 2 2).continuousAt.eventually (lt_mem_nhds hr.pos),
    hd.continuousAt.eventually (lt_mem_nhds hr.det),
    hk.eventually (lt_mem_nhds hr.coeff)] with x h0 h1 h2 h3 h4
  exact ⟨h0,h1,h2,h3,h4⟩

theorem smoothPart (hp : p ∈ U) (i j : Ix) :
    ContDiffAt ℝ ∞ (pderiv4 i (α g j)) p :=
  (TruthMines.DegenerateErgoregionKillingExtension.contDiffOn_pderiv4_top i h.vacuum.open_domain
    (h.vacuum.smooth j 0)).contDiffAt (h.vacuum.open_domain.mem_nhds hp)

theorem smoothCurl (hp : p ∈ U) (i j : Ix) :
    ContDiffAt ℝ ∞ (curl g i j) p :=
  (h.smoothPart hp i j).sub (h.smoothPart hp j i)

theorem smoothU (hr : Regular g U p) (i : Ix) :
    ContDiffAt ℝ ∞ (u g i) p :=
  (h.smoothPart hr.mem i 0).add ((h.smoothA hr i).mul (h.smoothPart hr.mem 3 0))

theorem smoothScreen (hr : Regular g U p) : ContDiffAt ℝ ∞ (twistScreen g) p :=
  ((h.smoothCurl hr.mem 1 2).add ((h.smoothA hr 2).mul (h.smoothCurl hr.mem 1 3))).sub
    ((h.smoothA hr 1).mul (h.smoothCurl hr.mem 2 3))

theorem density_pos (hp : p ∈ U) : 0 < density g p :=
  Real.sqrt_pos.mpr (neg_pos.mpr (h.vacuum.lorentzian p hp).det_neg)

theorem smoothDensity (hp : p ∈ U) : ContDiffAt ℝ ∞ (density g) p := by
  have hd : ContDiffAt ℝ ∞ (fun x => (g x).det) p := by
    exact TruthMines.DegenerateErgoregionKillingExtension.contDiffAt_matrix_det4 (h.metric hp)
  exact hd.neg.sqrt (neg_ne_zero.mpr (h.vacuum.lorentzian p hp).det_neg.ne)

theorem smoothSpatial (hp : p ∈ U) : ContDiffAt ℝ ∞ (spatialDet g) p := by
  have hg := h.metric hp
  unfold spatialDet
  fun_prop

end Stationary

end TruthMines.Results.StationaryPrehorizonClosure

