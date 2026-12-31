/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicFrameVacuumWave
public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.HorizonPartialCalculus
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Finite algebra of the differentiated true frame wave

The Penrose contraction and all five connection action terms of
the verified actual tensor wave are evaluated on the finite jet
of the regular change of frame and its connection. The principal
second derivatives are isolated. Since the remaining expression
is a smooth finite polynomial in these actual coefficients, its
generator derivative is bounded by the first generator derivative
of the finite jet on compact regular strips.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open Set Filter Finset Matrix
open scoped ContDiff Topology

namespace TruthMines.Results.SubsonicExtremalHorizonCollarRigidity

open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.FiveDimDegenerateHawkingRigidity

/-- Actual finite arguments of the scalar-component wave after
expressing the transported frame in the scaled coordinate frame. -/
inductive SubsonicWaveJetIndex where
  | gramInv (i j:I)
  | basis (i j:I)
  | inverseBasis (i j:I)
  | conn (a i j:I)
  | basisD (a i j:I)
  | connD (a b i j:I)
  | curvature (i:I) (j:Fin 3→I)
  | curvatureD (a i:I) (j:Fin 3→I)
  deriving DecidableEq, Fintype

abbrev SubsonicWaveJet:=SubsonicWaveJetIndex→ℝ

namespace SubsonicWaveJet

def N (v:SubsonicWaveJet) : Matrix I I ℝ := fun i j=>v (.gramInv i j)
def P (v:SubsonicWaveJet) : Matrix I I ℝ := fun i j=>v (.basis i j)
def L (v:SubsonicWaveJet) : Matrix I I ℝ := fun i j=>v (.inverseBasis i j)
def A (v:SubsonicWaveJet) (a:I) : Matrix I I ℝ := fun i j=>v (.conn a i j)
def EP (v:SubsonicWaveJet) (a:I) : Matrix I I ℝ := fun i j=>v (.basisD a i j)
def EA (v:SubsonicWaveJet) (a b:I) : Matrix I I ℝ := fun i j=>v (.connD a b i j)
def T (v:SubsonicWaveJet) : IKTensor5 3 := fun i j=>v (.curvature i j)
def ET (v:SubsonicWaveJet) (a:I) : IKTensor5 3 := fun i j=>v (.curvatureD a i j)

/-- True inverse scaled metric when the actual frame Gram inverse
is N and P is the change of frame. -/
def Q (v:SubsonicWaveJet) : Matrix I I ℝ :=
  v.P*v.N*(v.P)ᵀ

/-- Connection on the boosted frame, along the boosted basis. -/
def C (v:SubsonicWaveJet) (a:I) : Matrix I I ℝ :=
  fun i j=>∑ p:I,v.P p a*v.A p i j

/-- Its directional derivative along the boosted frame, computed
by the literal product rule in the scaled coordinate frame. -/
def dC (v:SubsonicWaveJet) (a b:I) : Matrix I I ℝ :=
  fun i j=>∑ p:I,v.P p a*∑ q:I,(v.EP p q b*v.A q i j+v.P q b*v.EA p q i j)

/-- The ordinary directional derivative of the curvature in the
boosted frame. -/
def dT (v:SubsonicWaveJet) (a:I) : IKTensor5 3 :=
  fun i j=>∑ p:I,v.P p a*v.ET p i j

/-- Levi-Civita connection on the scaled coordinate frame:
A_i is the connection on the boosted frame along E_i. The
moving-frame change is P, inverse L. -/
def scaledConn (v:SubsonicWaveJet) (a:I) : Matrix I I ℝ :=
  (v.P*v.A a-v.EP a)*v.L

/-- Exact five-term derivative-loss-free connection action in the
already proved mixed tensor wave. -/
def error (v:SubsonicWaveJet) (a b i:I) (j:Fin 3→I) : ℝ :=
  frameSlotAction5 (v.dC a b) v.T i j+
  frameSlotAction5 (v.C b) (v.dT a) i j+
  frameSlotAction5 (v.C a) (v.dT b) i j+
  frameSlotAction5 (v.C a) (frameSlotAction5 (v.C b) v.T) i j-
    ∑ s:I,v.C a s b*frameSlotAction5 (v.C s) v.T i j

/-- Right side for the uncontracted scaled second directional
derivatives. The principal left side is Q_ij E_i E_j T. -/
def waveRhs (v:SubsonicWaveJet) (i:I) (j:Fin 3→I) : ℝ :=
  frameVacuumPenrose v.N v.T i j-
    (∑ a:I,∑ b:I,v.N a b*v.error a b i j)+
    ∑ a:I,∑ b:I,v.Q a b*(∑ s:I,v.scaledConn a s b*v.ET s i j)

lemma Q_smooth (i j:I) : ContDiff ℝ ∞ (fun v:SubsonicWaveJet=>v.Q i j) := by
  change ContDiff ℝ ∞ (fun v:SubsonicWaveJet=>∑ a:I,(∑ b:I,v.P i b*v.N b a)*v.P j a)
  exact ContDiff.sum fun a _=> (ContDiff.sum fun b _=>
    ((ContinuousLinearMap.proj (.basis i b):SubsonicWaveJet→L[ℝ]ℝ).contDiff.mul
      (ContinuousLinearMap.proj (.gramInv b a):SubsonicWaveJet→L[ℝ]ℝ).contDiff)).mul
    (ContinuousLinearMap.proj (.basis j a):SubsonicWaveJet→L[ℝ]ℝ).contDiff

lemma polynomial_slotAction_smooth {n:ℕ}
    {C:SubsonicWaveJet→Matrix I I ℝ} {T:SubsonicWaveJet→Fin 5→(Fin n→Fin 5)→ℝ}
    (hC:∀ i j,ContDiff ℝ ∞ (fun v=>C v i j))
    (hT:∀ i j,ContDiff ℝ ∞ (fun v=>T v i j)) (i:I) (j:Fin n→I) :
    ContDiff ℝ ∞ (fun v=>frameSlotAction5 (C v) (T v) i j) := by
  unfold frameSlotAction5
  exact (ContDiff.sum fun s _=>(hC i s).mul (hT s j)).sub
    (ContDiff.sum fun l _=>ContDiff.sum fun s _=>(hC s (j l)).mul (hT i _))

lemma N_smooth (i j:I) : ContDiff ℝ ∞ (fun v:SubsonicWaveJet=>v.N i j) :=
  (ContinuousLinearMap.proj (.gramInv i j):SubsonicWaveJet→L[ℝ]ℝ).contDiff
lemma P_smooth (i j:I) : ContDiff ℝ ∞ (fun v:SubsonicWaveJet=>v.P i j) :=
  (ContinuousLinearMap.proj (.basis i j):SubsonicWaveJet→L[ℝ]ℝ).contDiff
lemma L_smooth (i j:I) : ContDiff ℝ ∞ (fun v:SubsonicWaveJet=>v.L i j) :=
  (ContinuousLinearMap.proj (.inverseBasis i j):SubsonicWaveJet→L[ℝ]ℝ).contDiff
lemma A_smooth (a i j:I) : ContDiff ℝ ∞ (fun v:SubsonicWaveJet=>v.A a i j) :=
  (ContinuousLinearMap.proj (.conn a i j):SubsonicWaveJet→L[ℝ]ℝ).contDiff
lemma EP_smooth (a i j:I) : ContDiff ℝ ∞ (fun v:SubsonicWaveJet=>v.EP a i j) :=
  (ContinuousLinearMap.proj (.basisD a i j):SubsonicWaveJet→L[ℝ]ℝ).contDiff
lemma EA_smooth (a b i j:I) : ContDiff ℝ ∞ (fun v:SubsonicWaveJet=>v.EA a b i j) :=
  (ContinuousLinearMap.proj (.connD a b i j):SubsonicWaveJet→L[ℝ]ℝ).contDiff
lemma T_smooth (i:I) (j:Fin 3→I) : ContDiff ℝ ∞ (fun v:SubsonicWaveJet=>v.T i j) :=
  (ContinuousLinearMap.proj (.curvature i j):SubsonicWaveJet→L[ℝ]ℝ).contDiff
lemma ET_smooth (a i:I) (j:Fin 3→I) : ContDiff ℝ ∞ (fun v:SubsonicWaveJet=>v.ET a i j) :=
  (ContinuousLinearMap.proj (.curvatureD a i j):SubsonicWaveJet→L[ℝ]ℝ).contDiff
lemma C_smooth (a i j:I) : ContDiff ℝ ∞ (fun v:SubsonicWaveJet=>v.C a i j) :=
  ContDiff.sum fun p _=>(P_smooth p a).mul (A_smooth p i j)
lemma dC_smooth (a b i j:I) : ContDiff ℝ ∞ (fun v:SubsonicWaveJet=>v.dC a b i j) :=
  ContDiff.sum fun p _=>(P_smooth p a).mul (ContDiff.sum fun q _=>
    ((EP_smooth p q b).mul (A_smooth q i j)).add ((P_smooth q b).mul (EA_smooth p q i j)))
lemma dT_smooth (a i:I) (j:Fin 3→I) : ContDiff ℝ ∞ (fun v:SubsonicWaveJet=>v.dT a i j) :=
  ContDiff.sum fun p _=>(P_smooth p a).mul (ET_smooth p i j)

lemma scaledConn_smooth (a i j:I) : ContDiff ℝ ∞ (fun v:SubsonicWaveJet=>v.scaledConn a i j) := by
  unfold scaledConn
  simp only [Matrix.mul_apply,Matrix.sub_apply]
  exact ContDiff.sum fun k _=> ((ContDiff.sum fun l _=>(P_smooth i l).mul (A_smooth a l k)).sub
    (EP_smooth a i k)).mul (L_smooth k j)

lemma error_smooth (a b i:I) (j:Fin 3→I) :
    ContDiff ℝ ∞ (fun v:SubsonicWaveJet=>v.error a b i j) := by
  unfold error
  have h1:=polynomial_slotAction_smooth (dC_smooth a b) T_smooth i j
  have h2:=polynomial_slotAction_smooth (C_smooth b) (dT_smooth a) i j
  have h3:=polynomial_slotAction_smooth (C_smooth a) (dT_smooth b) i j
  have h4:=polynomial_slotAction_smooth (C_smooth a)
    (fun k l=>polynomial_slotAction_smooth (C_smooth b) T_smooth k l) i j
  have h5:=ContDiff.sum (s:=univ) (fun s _=>
    (C_smooth a s b).mul (polynomial_slotAction_smooth (C_smooth s) T_smooth i j))
  exact (((h1.add h2).add h3).add h4).sub h5

lemma penrose_smooth (i:I) (j:Fin 3→I) :
    ContDiff ℝ ∞ (fun v:SubsonicWaveJet=>frameVacuumPenrose v.N v.T i j) := by
  unfold frameVacuumPenrose ikFrameTrace5
  simp only [ikFramePenrose5_apply]
  have hprod (a b:I) (k l:Fin 3→I) : ContDiff ℝ ∞ (fun v:SubsonicWaveJet=>v.T a k*v.T b l) :=
    (T_smooth a k).mul (T_smooth b l)
  apply ContDiff.neg
  apply ContDiff.sum
  intro a _
  apply ContDiff.sum
  intro b _
  apply (N_smooth b a).mul
  apply ContDiff.add
  · apply ContDiff.sub
    · apply ContDiff.sub
      · apply ContDiff.sub
        · exact ContDiff.sum (s:=(univ:Finset I)) (fun l _=>hprod _ _ _ _)
        · exact ContDiff.sum (s:=(univ:Finset I)) (fun l _=>hprod _ _ _ _)
      · exact ContDiff.sum (s:=(univ:Finset I)) (fun l _=>hprod _ _ _ _)
    · exact ContDiff.sum (s:=(univ:Finset I)) (fun l _=>hprod _ _ _ _)
  · apply ContDiff.sub
    · apply ContDiff.sub
      · apply ContDiff.sub
        · exact ContDiff.sum (s:=(univ:Finset I)) (fun l _=>hprod _ _ _ _)
        · exact ContDiff.sum (s:=(univ:Finset I)) (fun l _=>hprod _ _ _ _)
      · exact ContDiff.sum (s:=(univ:Finset I)) (fun l _=>hprod _ _ _ _)
    · exact ContDiff.sum (s:=(univ:Finset I)) (fun l _=>hprod _ _ _ _)

theorem waveRhs_smooth (i:I) (j:Fin 3→I) :
    ContDiff ℝ ∞ (fun v:SubsonicWaveJet=>v.waveRhs i j) := by
  unfold waveRhs
  exact ((penrose_smooth i j).sub (ContDiff.sum fun a _=>ContDiff.sum fun b _=>
    (N_smooth a b).mul (error_smooth a b i j))).add (ContDiff.sum fun a _=>
      ContDiff.sum fun b _=>(Q_smooth a b).mul
        (ContDiff.sum fun s _=>(scaledConn_smooth a s b).mul (ET_smooth s i j)))

end SubsonicWaveJet

/-- A compact bound on the derivative of any smooth finite
coefficient polynomial, measured against the true generator
derivative of its argument. -/
theorem finiteWaveJet_derivative_bound {U:Set E} (hU:IsOpen U)
    {K:Set E} (hK:IsCompact K) (hKU:K⊆U)
    {F:E→SubsonicWaveJet} (hF:ContDiffOn ℝ ∞ F U)
    {φ:SubsonicWaveJet→ℝ} (hφ:ContDiff ℝ ∞ φ) :
    ∃ C≥0,∀ z∈K,|D 0 (φ∘F) z|≤C*‖fderiv ℝ F z (e 0)‖ := by
  have hder:Continuous (fderiv ℝ φ) := hφ.continuous_fderiv (by simp)
  obtain ⟨C,hC⟩:= (hK.image_of_continuousOn (hF.continuousOn.mono hKU)).exists_bound_of_continuousOn
    hder.continuousOn
  refine ⟨max 0 C,le_max_left _ _,?_⟩
  intro z hz
  unfold D Coordinate.partialAlong
  rw [fderiv_comp z (hφ.differentiable (by simp)).differentiableAt
    (((hF.contDiffAt (hU.mem_nhds (hKU hz))).differentiableAt (by simp))),
    ContinuousLinearMap.comp_apply,←Real.norm_eq_abs]
  exact ((fderiv ℝ φ (F z)).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right ((hC _ ⟨z,hz,rfl⟩).trans (le_max_right _ _)) (norm_nonneg _))

end TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
