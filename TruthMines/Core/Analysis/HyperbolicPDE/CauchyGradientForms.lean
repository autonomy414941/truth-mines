module

public import TruthMines.Core.Analysis.HyperbolicPDE.CauchyWellPosedness
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Wave coefficient estimates on the genuine value/gradient graph norm -/

@[expose] public section
open MeasureTheory Set
open scoped Topology
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace TruthMines.Core.Analysis.HyperbolicPDE.Variational
variable {V H F : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [NormedAddCommGroup F] [InnerProductSpace ℝ F]

local instance weakDualNorm (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    NormedAddCommGroup (E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
local instance weakDualSpace (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    NormedSpace ℝ (E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
local instance waveFormNorm (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    NormedAddCommGroup (Form E) := ContinuousLinearMap.toNormedAddCommGroup
local instance waveFormSpace (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    NormedSpace ℝ (Form E) := ContinuousLinearMap.toNormedSpace

/-- Continuous dependence of a bilinear coefficient under two different gradient
readouts. The diagonal recovers the usual pullback and two coordinate projections
give an off-diagonal entry of an anisotropic coefficient. -/
def gradientPullTwo (D K : V →L[ℝ] F) : Form F →L[ℝ] Form V := by
  let first : Form F →L[ℝ] (V →L[ℝ] (F →L[ℝ] ℝ)) :=
    (ContinuousLinearMap.compL ℝ V F (F →L[ℝ] ℝ)).flip D
  let pre : (F →L[ℝ] ℝ) →L[ℝ] (V →L[ℝ] ℝ) :=
    (ContinuousLinearMap.compL ℝ V F ℝ).flip K
  let second : (V →L[ℝ] (F →L[ℝ] ℝ)) →L[ℝ] Form V :=
    (ContinuousLinearMap.compL ℝ V (F →L[ℝ] ℝ) (V →L[ℝ] ℝ)) pre
  exact second.comp first

/-- Pull a form on the genuine gradient space back by the spatial weak gradient. This
is continuous linear in the coefficient, so time derivatives commute with the pullback. -/
def gradientPull (D : V →L[ℝ] F) : Form F →L[ℝ] Form V :=
  gradientPullTwo D D

theorem gradientPull_pair (D : V →L[ℝ] F) (A : Form F) (u v : V) :
    gradientPull D A u v = A (D u) (D v) := rfl

private theorem diag_relative_of_uniform_elliptic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s t c : ℝ} {A : ℝ → Form E} (hA : ContDiff ℝ 1 A) (hc : 0 < c)
    (low : ∀ r ∈ Icc s t, ∀ q, c*‖q‖^2 ≤ A r q q) :
    ∃ k : ℝ, 0 ≤ k ∧ ∀ r ∈ Icc s t, ∀ q, |deriv A r q q| ≤ k*A r q q := by
  have cf : Continuous (fun r => ‖deriv A r‖) := (contDiff_one_iff_deriv.mp hA).2.norm
  obtain ⟨C,hC₀⟩ := (isCompact_Icc : IsCompact (Icc s t)).exists_bound_of_continuousOn cf.continuousOn
  have hC (r) (hr : r ∈ Icc s t) : ‖deriv A r‖ ≤ C := by
    simpa only [Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)] using hC₀ r hr
  let M := max C 0
  have hm : 0 ≤ M := le_max_right _ _
  refine ⟨M/c,div_nonneg hm hc.le,?_⟩
  intro r hr q
  calc
    |deriv A r q q| ≤ ‖deriv A r‖ * ‖q‖^2 := by
      simpa only [Real.norm_eq_abs,pow_two,mul_assoc] using (deriv A r).le_opNorm₂ q q
    _ ≤ M*‖q‖^2 := mul_le_mul_of_nonneg_right ((hC r hr).trans (le_max_left _ _)) (sq_nonneg _)
    _ = (M/c)*(c*‖q‖^2) := by field_simp
    _ ≤ M/c*A r q q := mul_le_mul_of_nonneg_left (low r hr q) (div_nonneg hm hc.le)

/-- Given the actual graph norm, two norm-C¹ symmetric coefficient families uniformly
positive on their natural fibers produce every hypothesis of the nonautonomous variational
wave. In particular the spatial stiffness can have a kernel in V, and *no* relative
time-derivative estimate for the pulled back form is assumed. The coefficients need not
commute either at fixed or distinct times. -/
def gradientPrincipalForms (J : V →L[ℝ] H) (D : V →L[ℝ] F) (s t : ℝ)
    (hg : ∀ v, ‖v‖^2 = ‖J v‖^2 + ‖D v‖^2) (m : ℝ → Form H) (a : ℝ → Form F)
    (cm : ContDiff ℝ 1 m) (ca : ContDiff ℝ 1 a)
    (sm : ∀ r ∈ Icc s t, ∀ p q, m r p q = m r q p)
    (sa : ∀ r ∈ Icc s t, ∀ p q, a r p q = a r q p)
    (hm : ∃ c : ℝ, 0 < c ∧ ∀ r ∈ Icc s t, ∀ w, c*‖w‖^2 ≤ m r w w)
    (ha : ∃ c : ℝ, 0 < c ∧ ∀ r ∈ Icc s t, ∀ p, c*‖p‖^2 ≤ a r p p) :
    PrincipalForms J s t where
  mass := m
  stiffness := fun r => gradientPull D (a r)
  mass_c1 := cm
  stiffness_c1 := (gradientPull D).contDiff.comp ca
  mass_symmetric := sm
  stiffness_symmetric := fun r hr p q => sa r hr (D p) (D q)
  mass_coercive := hm
  stiffness_nonneg := by
    obtain ⟨c,hc,low⟩ := ha
    exact fun r hr v => (mul_nonneg hc.le (sq_nonneg _)).trans (low r hr (D v))
  elliptic := by
    obtain ⟨c,hc,low⟩ := ha
    refine ⟨min 1 c,lt_min zero_lt_one hc,?_⟩
    intro r hr v
    rw [hg, mul_add,gradientPull_pair]
    have lj := mul_le_mul_of_nonneg_right (min_le_left 1 c) (sq_nonneg ‖J v‖)
    have ld := mul_le_mul_of_nonneg_right (min_le_right 1 c) (sq_nonneg ‖D v‖)
    linarith [low r hr (D v)]
  growth := by
    obtain ⟨c,hc,lowM⟩ := hm
    obtain ⟨d,hd,lowA⟩ := ha
    obtain ⟨k,hk,fk⟩ := diag_relative_of_uniform_elliptic cm hc lowM
    obtain ⟨l,hl,fl⟩ := diag_relative_of_uniform_elliptic ca hd lowA
    refine ⟨max k l,hk.trans (le_max_left _ _),?_⟩
    intro r hr
    have cm' (w : H) : 0 ≤ m r w w := (mul_nonneg hc.le (sq_nonneg _)).trans (lowM r hr w)
    have ca' (p : F) : 0 ≤ a r p p := (mul_nonneg hd.le (sq_nonneg _)).trans (lowA r hr p)
    have dd : deriv (fun z => gradientPull D (a z)) r = gradientPull D (deriv a r) :=
      ((gradientPull D).hasFDerivAt.comp_hasDerivAt r (((contDiff_one_iff_deriv.mp ca).1 r).hasDerivAt)).deriv
    exact ⟨fun w => (fk r hr w).trans (mul_le_mul_of_nonneg_right (le_max_left k l) (cm' w)),
      fun v => by
        rw [dd,gradientPull_pair,gradientPull_pair]
        exact (fl r hr (D v)).trans (mul_le_mul_of_nonneg_right (le_max_right k l) (ca' (D v)))⟩

/-- The bounded real scalar multiplier on a Hilbert space. -/
def scalarForm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (b : ℝ → ℝ) (r : ℝ) : Form E := b r • innerSL ℝ

theorem scalarForm_pair {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (b : ℝ → ℝ) (r : ℝ) (x y : E) : scalarForm b r x y = b r * inner ℝ x y := rfl

theorem scalarForm_c1 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {b : ℝ → ℝ} (hb : ContDiff ℝ 1 b) : ContDiff ℝ 1 (scalarForm (E := E) b) :=
  hb.smul contDiff_const

theorem scalarForm_uniform {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {b : ℝ → ℝ} (hb : Continuous b) {s t : ℝ} (hst : s ≤ t)
    (hp : ∀ r ∈ Icc s t, 0 < b r) :
    ∃ c : ℝ, 0 < c ∧ ∀ r ∈ Icc s t, ∀ x : E, c*‖x‖^2 ≤ scalarForm b r x x := by
  obtain ⟨r,hr,hmin⟩ := (isCompact_Icc : IsCompact (Icc s t)).exists_isMinOn
    (nonempty_Icc.mpr hst) hb.continuousOn
  refine ⟨b r,hp r hr,?_⟩
  intro z hz x
  rw [scalarForm_pair,real_inner_self_eq_norm_sq]
  exact mul_le_mul_of_nonneg_right ((isMinOn_iff.mp hmin) z hz) (sq_nonneg _)

/-- Positive time-dependent scalar mass and stiffness on a graph energy space. Both
uniform coercivity and relative coefficient variation follow on the compact slab, even
if the value and gradient maps separately have kernels. -/
def scalarGradientForms (J : V →L[ℝ] H) (D : V →L[ℝ] F) {s t : ℝ} (hst : s ≤ t)
    (hg : ∀ v, ‖v‖^2 = ‖J v‖^2 + ‖D v‖^2) (ρ κ : ℝ → ℝ)
    (cm : ContDiff ℝ 1 ρ) (ca : ContDiff ℝ 1 κ)
    (pm : ∀ r ∈ Icc s t, 0 < ρ r) (pa : ∀ r ∈ Icc s t, 0 < κ r) :
    PrincipalForms J s t :=
  gradientPrincipalForms J D s t hg (scalarForm ρ) (scalarForm κ)
    (scalarForm_c1 cm) (scalarForm_c1 ca)
    (fun r _ x y => by rw [scalarForm_pair,scalarForm_pair,real_inner_comm y x])
    (fun r _ x y => by rw [scalarForm_pair,scalarForm_pair,real_inner_comm y x])
    (scalarForm_uniform cm.continuous hst pm) (scalarForm_uniform ca.continuous hst pa)

theorem hasWaveSolutionOperator_of_principalForms [CompleteSpace V] [CompleteSpace H]
    (J : V →L[ℝ] H) (hi : Function.Injective J) (hd : DenseRange J) {s t : ℝ}
    (hst : s < t) (G : PrincipalForms J s t) : HasWaveSolutionOperator G :=
  variationalWaveCauchyWellPosed_holds (V := V) (H := H) J hi hd s t hst G

end TruthMines.Core.Analysis.HyperbolicPDE.Variational
