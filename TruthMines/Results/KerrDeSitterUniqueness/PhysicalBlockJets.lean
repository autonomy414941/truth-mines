module

public import TruthMines.Results.KerrDeSitterUniqueness.RawCircularRicci
public import TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.Statement.HorizonModel
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic

/-! # The exact conformal circular metric and its first two block jets

Here the base and Gram entries are the entries of the frozen metric.
The derivative identities are taken from the real Fréchet derivative
of these entries, not from stipulated scalar jets. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Matrix
open scoped ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
namespace TruthMines.Results.KerrDeSitterUniqueness.RawCircular

abbrev Exterior := Ioo (0:ℝ) Real.pi ×ˢ Ioo (0:ℝ) Real.pi
abbrev Space := TwoHorizonStationaryAxisymmetricDeSitterSpacetime4

def Q (S : Space) (p : OrbitPlane) : OrbitMatrix :=
  Ernst.CircularNative.sym2 (Real.exp (2*S.a p)*S.μ^2) 0 (Real.exp (2*S.a p))

def G (S : Space) (p : OrbitPlane) : OrbitMatrix :=
  Ernst.CircularNative.sym2 (S.V p^2) (-(S.V p^2*S.drag p)) (S.V p^2*S.drag p^2-S.U p^2)

theorem U_smooth (S : Space) : ContDiff ℝ ∞ S.U :=
  (Real.contDiff_sin.comp contDiff_fst).mul S.u₀_smooth

theorem V_smooth (S : Space) : ContDiff ℝ ∞ S.V :=
  (Real.contDiff_sin.comp contDiff_snd).mul S.v₀_smooth

theorem U_pos (S : Space) {p : OrbitPlane} (hp : p ∈ Exterior) : 0 < S.U p :=
  mul_pos (Real.sin_pos_of_pos_of_lt_pi hp.1.1 hp.1.2)
    (S.quotient_pos p ⟨Ioo_subset_Icc_self hp.1,Ioo_subset_Icc_self hp.2⟩).1

theorem V_pos (S : Space) {p : OrbitPlane} (hp : p ∈ Exterior) : 0 < S.V p :=
  mul_pos (Real.sin_pos_of_pos_of_lt_pi hp.2.1 hp.2.2)
    (S.quotient_pos p ⟨Ioo_subset_Icc_self hp.1,Ioo_subset_Icc_self hp.2⟩).2

theorem metric_eq (S : Space) : S.metric4 = blockLift (Q S) (G S) := by
  funext q
  ext i j
  fin_cases i <;> fin_cases j <;> try rfl
  change -(S.U (q 2,q 3))^2 + (S.V (q 2,q 3))^2*S.drag (q 2,q 3)^2 =
    (S.V (q 2,q 3))^2*S.drag (q 2,q 3)^2-(S.U (q 2,q 3))^2
  ring

theorem Q_det (S : Space) (p : OrbitPlane) :
    (Q S p).det = Real.exp (2*S.a p)^2*S.μ^2 := by
  simp [Q,Ernst.CircularNative.sym2,Matrix.det_fin_two]
  ring

theorem G_det (S : Space) (p : OrbitPlane) : (G S p).det = -(S.U p^2*S.V p^2) := by
  simp [G,Ernst.CircularNative.sym2,Matrix.det_fin_two]
  ring

theorem Q_inv (S : Space) (p : OrbitPlane) :
    (Q S p)⁻¹ = Ernst.CircularNative.sym2 ((Real.exp (2*S.a p))⁻¹*S.μ⁻¹^2) 0 (Real.exp (2*S.a p))⁻¹ := by
  apply Matrix.inv_eq_left_inv
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Q,Ernst.CircularNative.sym2,Matrix.mul_apply,Fin.sum_univ_two ] <;>
    field_simp [S.μ_pos.ne',(Real.exp_pos _).ne']

theorem G_inv (S : Space) {p : OrbitPlane} (hp : p∈Exterior) :
    (G S p)⁻¹ = Ernst.CircularNative.sym2 ((S.V p)⁻¹^2-S.drag p^2*(S.U p)⁻¹^2)
      (-(S.drag p*(S.U p)⁻¹^2)) (-((S.U p)⁻¹^2)) := by
  apply Matrix.inv_eq_left_inv
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [G,Ernst.CircularNative.sym2,Matrix.mul_apply,Fin.sum_univ_two ] <;>
    field_simp [(U_pos S hp).ne',(V_pos S hp).ne'] <;> ring

theorem Q_smooth (S : Space) (i j : OrbitSlot) : ContDiff ℝ ∞ (fun p => Q S p i j) := by
  fin_cases i <;> fin_cases j
  · exact ((contDiff_const.mul S.a_smooth).exp).mul contDiff_const
  · exact contDiff_const
  · exact contDiff_const
  · exact (contDiff_const.mul S.a_smooth).exp

theorem G_smooth (S : Space) (i j : OrbitSlot) : ContDiff ℝ ∞ (fun p => G S p i j) := by
  fin_cases i <;> fin_cases j
  · exact (V_smooth S).pow 2
  · exact (((V_smooth S).pow 2).mul S.drag_smooth).neg
  · exact (((V_smooth S).pow 2).mul S.drag_smooth).neg
  · exact ((((V_smooth S).pow 2).mul (S.drag_smooth.pow 2))).sub ((U_smooth S).pow 2)

theorem regularBlocks (S : Space) : RegularBlocks (Q S) (G S) Exterior where
  isOpen := isOpen_Ioo.prod isOpen_Ioo
  q_inv := fun p _ => isUnit_iff_ne_zero.mpr (by rw [Q_det]; exact mul_ne_zero (pow_ne_zero _ (Real.exp_pos _).ne') (pow_ne_zero _ S.μ_pos.ne'))
  g_inv := fun p hp => isUnit_iff_ne_zero.mpr (by rw [G_det]; exact neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ (U_pos S hp).ne') (pow_ne_zero _ (V_pos S hp).ne')))
  q_diff := fun p _ i j => (Q_smooth S i j).differentiable (by simp) p
  g_diff := fun p _ i j => (G_smooth S i j).differentiable (by simp) p

theorem first_smooth {F : OrbitPlane → OrbitMatrix}
    (hF : ∀ i j, ContDiff ℝ ∞ (fun p => F p i j)) (a i j : OrbitSlot) :
    ContDiff ℝ ∞ (fun p => firstBlock F p a i j) :=
  ((hF i j).fderiv_right (m:=∞) (by simp)).clm_apply contDiff_const

theorem orbD_smooth {F : OrbitPlane → ℝ} (hF : ContDiff ℝ ∞ F) (i : OrbitSlot) :
    ContDiff ℝ ∞ (orbD i F) :=
  (hF.fderiv_right (m:=∞) (by simp)).clm_apply contDiff_const

theorem orbD_mul {F H : OrbitPlane → ℝ} (hF : ContDiff ℝ ∞ F) (hH : ContDiff ℝ ∞ H)
    (p : OrbitPlane) (a : OrbitSlot) :
    orbD a (fun z => F z*H z) p = orbD a F p*H p + F p*orbD a H p := by
  have D := ((hF.differentiable (by simp) p).hasFDerivAt).mul
      ((hH.differentiable (by simp) p).hasFDerivAt)
  change fderiv ℝ (F * H) p (planarBasis a) = _
  rw [D.fderiv]
  simp
  ring

theorem orbD_add {F H : OrbitPlane → ℝ} (hF : ContDiff ℝ ∞ F) (hH : ContDiff ℝ ∞ H)
    (p : OrbitPlane) (a : OrbitSlot) :
    orbD a (fun z => F z+H z) p = orbD a F p + orbD a H p := by
  have D := ((hF.differentiable (by simp) p).hasFDerivAt).add
      ((hH.differentiable (by simp) p).hasFDerivAt)
  change fderiv ℝ (F + H) p (planarBasis a) = _
  rw [D.fderiv]
  rfl

theorem orbD_sub {F H : OrbitPlane → ℝ} (hF : ContDiff ℝ ∞ F) (hH : ContDiff ℝ ∞ H)
    (p : OrbitPlane) (a : OrbitSlot) :
    orbD a (fun z => F z-H z) p = orbD a F p - orbD a H p := by
  have D := ((hF.differentiable (by simp) p).hasFDerivAt).sub
      ((hH.differentiable (by simp) p).hasFDerivAt)
  change fderiv ℝ (F - H) p (planarBasis a) = _
  rw [D.fderiv]
  rfl

theorem orbD_neg {F : OrbitPlane → ℝ} (hF : ContDiff ℝ ∞ F)
    (p : OrbitPlane) (a : OrbitSlot) :
    orbD a (fun z => -F z) p = -orbD a F p := by
  change fderiv ℝ (-F) p (planarBasis a) = _
  rw [((hF.differentiable (by simp) p).hasFDerivAt.neg).fderiv]
  rfl

theorem orbD_pow {F : OrbitPlane → ℝ} (hF : ContDiff ℝ ∞ F) (n : ℕ)
    (p : OrbitPlane) (a : OrbitSlot) :
    orbD a (fun z => F z^n) p = n*F p^(n-1)*orbD a F p := by
  unfold orbD
  rw [((hF.differentiable (by simp) p).hasFDerivAt.pow n).fderiv]
  simp

theorem orbD_exp {F : OrbitPlane → ℝ} (hF : ContDiff ℝ ∞ F)
    (p : OrbitPlane) (a : OrbitSlot) :
    orbD a (fun z => Real.exp (F z)) p = Real.exp (F p)*orbD a F p := by
  change fderiv ℝ (Real.exp ∘ F) p (planarBasis a) = _
  have D := (Real.hasDerivAt_exp (F p)).comp_hasFDerivAt p
    (hF.differentiable (by simp) p).hasFDerivAt
  rw [D.fderiv]
  simp

theorem firstQ (S : Space) (p : OrbitPlane) (a : OrbitSlot) :
    firstBlock (Q S) p a =
      Ernst.CircularNative.sym2 (2*Real.exp (2*S.a p)*S.μ^2*orbD a S.a p) 0
        (2*Real.exp (2*S.a p)*orbD a S.a p) := by
  have hE : ContDiff ℝ ∞ (fun z => Real.exp (2*S.a z)) :=
    (contDiff_const.mul S.a_smooth).exp
  have dE : orbD a (fun z => Real.exp (2*S.a z)) p =
      2*Real.exp (2*S.a p)*orbD a S.a p := by
    rw [orbD_exp (contDiff_const.mul S.a_smooth),
      orbD_mul contDiff_const S.a_smooth]
    change Real.exp _ * (orbD a (fun _=>2) p * S.a p + 2*orbD a S.a p) = _
    simp [orbD]
    ring
  ext i j
  change orbD a (fun z => Q S z i j) p = _
  fin_cases i <;> fin_cases j
  · change orbD a (fun z=>Real.exp (2*S.a z)*S.μ^2) p = 2*Real.exp (2*S.a p)*S.μ^2*orbD a S.a p
    rw [orbD_mul hE contDiff_const,dE]
    change (2*Real.exp (2*S.a p)*orbD a S.a p)*S.μ^2+Real.exp (2*S.a p)*orbD a (fun _=>S.μ^2) p = _
    simp [orbD]
    ring
  · change orbD a (fun _=>0) p = 0
    simp [orbD]
  · change orbD a (fun _=>0) p = 0
    simp [orbD]
  · exact dE

theorem firstG (S : Space) (p : OrbitPlane) (a : OrbitSlot) :
    firstBlock (G S) p a =
      Ernst.CircularNative.sym2 (2*S.V p*orbD a S.V p)
        (-(2*S.V p*orbD a S.V p*S.drag p+S.V p^2*orbD a S.drag p))
        (2*S.V p*orbD a S.V p*S.drag p^2+
          S.V p^2*(2*S.drag p*orbD a S.drag p)-2*S.U p*orbD a S.U p) := by
  ext i j
  change orbD a (fun z => G S z i j) p = _
  fin_cases i <;> fin_cases j
  · change orbD a (fun z=>S.V z^2) p=2*S.V p*orbD a S.V p
    rw [orbD_pow (V_smooth S) 2]; norm_num
  · change orbD a (fun z=>-(S.V z^2*S.drag z)) p =
      -(2*S.V p*orbD a S.V p*S.drag p+S.V p^2*orbD a S.drag p)
    rw [orbD_neg (((V_smooth S).pow 2).mul S.drag_smooth),
      orbD_mul ((V_smooth S).pow 2) S.drag_smooth,orbD_pow (V_smooth S) 2]
    norm_num
  · change orbD a (fun z=>-(S.V z^2*S.drag z)) p =
      -(2*S.V p*orbD a S.V p*S.drag p+S.V p^2*orbD a S.drag p)
    rw [orbD_neg (((V_smooth S).pow 2).mul S.drag_smooth),
      orbD_mul ((V_smooth S).pow 2) S.drag_smooth,orbD_pow (V_smooth S) 2]
    norm_num
  · change orbD a (fun z=>S.V z^2*S.drag z^2-S.U z^2) p =
      2*S.V p*orbD a S.V p*S.drag p^2+
        S.V p^2*(2*S.drag p*orbD a S.drag p)-2*S.U p*orbD a S.U p
    rw [orbD_sub (((V_smooth S).pow 2).mul (S.drag_smooth.pow 2)) ((U_smooth S).pow 2),
      orbD_mul ((V_smooth S).pow 2) (S.drag_smooth.pow 2),
      orbD_pow (V_smooth S) 2,orbD_pow S.drag_smooth 2,orbD_pow (U_smooth S) 2]
    norm_num

end TruthMines.Results.KerrDeSitterUniqueness.RawCircular
