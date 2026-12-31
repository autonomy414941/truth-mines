/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicPreparedWaveJet
public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicGeneratorDerivativeCommutation

/-!
# Linearized regular wave jet

The independent differentiated fields are the ordinary generator
derivatives of the inverse basis L, the connection A, and curvature
T, together with their five scaled derivatives. Differentiating
P=L⁻¹ gives the exact matrix product below, including its scaled
first derivative. Hence the derivative of the full finite wave jet
is linear in precisely these fields. Its coefficient norm has a
uniform bound on every compact regular cylinder.
-/
@[expose] public noncomputable section
set_option autoImplicit false

open Set Filter Finset Matrix
open scoped ContDiff Topology

namespace TruthMines.Results.SubsonicExtremalHorizonCollarRigidity

inductive SubsonicVariationIndex
  | invBasis (i j:I)
  | conn (a i j:I)
  | curv (i:I) (j:Fin 3→I)
  | invBasisD (a i j:I)
  | connD (a b i j:I)
  | curvD (a i:I) (j:Fin 3→I)
  deriving DecidableEq, Fintype

abbrev SubsonicVariation:=SubsonicVariationIndex→ℝ

namespace SubsonicVariation

def DL (w:SubsonicVariation) : Matrix I I ℝ :=
  fun i j=>w (.invBasis i j)
def EDL (w:SubsonicVariation) (a:I) : Matrix I I ℝ :=
  fun i j=>w (.invBasisD a i j)

/-- The derivative of the complete finite jet, as a genuine
linear map in the independent differentiated fields. -/
def linearizedJet (v:SubsonicWaveJet) : SubsonicVariation→ₗ[ℝ] SubsonicWaveJet :=
  LinearMap.pi fun s=>match s with
  | .gramInv _ _=>0
  | .basis i j=> -∑ a:I,∑ b:I,(v.P i a*v.P b j) • LinearMap.proj (.invBasis a b)
  | .inverseBasis i j=>LinearMap.proj (.invBasis i j)
  | .conn a i j=>LinearMap.proj (.conn a i j)
  | .basisD a i j=>
      -∑ p:I,∑ q:I,((v.EP a i p*v.P q j+v.P i p*v.EP a q j) • LinearMap.proj (.invBasis p q)+
        (v.P i p*v.P q j) • LinearMap.proj (.invBasisD a p q))
  | .connD a b i j=>LinearMap.proj (.connD a b i j)
  | .curvature i j=>LinearMap.proj (.curv i j)
  | .curvatureD a i j=>LinearMap.proj (.curvD a i j)

lemma linearizedJet_basis (v:SubsonicWaveJet) (w:SubsonicVariation) (i j:I) :
    linearizedJet v w (.basis i j)= -(v.P*w.DL*v.P) i j := by
  change -(∑ a:I,∑ b:I,(v.P i a*v.P b j)*w (.invBasis a b))=_
  simp only [Matrix.neg_apply,Matrix.mul_apply,DL,Finset.sum_mul]
  congr 1
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _=>Finset.sum_congr rfl fun a _=>by ring

lemma linearizedJet_basisD (v:SubsonicWaveJet) (w:SubsonicVariation) (a i j:I) :
    linearizedJet v w (.basisD a i j)=
      -(v.EP a*w.DL*v.P+v.P*w.EDL a*v.P+v.P*w.DL*v.EP a) i j := by
  change -(∑ p:I,∑ q:I,
      ((v.EP a i p*v.P q j+v.P i p*v.EP a q j)*w (.invBasis p q)+
        v.P i p*v.P q j*w (.invBasisD a p q)))=_
  simp only [Matrix.neg_apply,Matrix.add_apply,Matrix.mul_apply,DL,EDL,Finset.sum_mul,
    add_mul,Finset.sum_add_distrib]
  congr 1
  have h1:(∑ q:I,∑ p:I,v.EP a i p*w (.invBasis p q)*v.P q j)=
      ∑ p:I,∑ q:I,v.EP a i p*v.P q j*w (.invBasis p q) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun p _=>Finset.sum_congr rfl fun q _=>by ring
  have h2:(∑ q:I,∑ p:I,v.P i p*w (.invBasisD a p q)*v.P q j)=
      ∑ p:I,∑ q:I,v.P i p*v.P q j*w (.invBasisD a p q) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun p _=>Finset.sum_congr rfl fun q _=>by ring
  have h3:(∑ q:I,∑ p:I,v.P i p*w (.invBasis p q)*v.EP a q j)=
      ∑ p:I,∑ q:I,v.P i p*v.EP a q j*w (.invBasis p q) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun p _=>Finset.sum_congr rfl fun q _=>by ring
  rw [h1,h2,h3]
  ring

lemma linearizedJet_component_continuous (w:SubsonicVariation) (s:SubsonicWaveJetIndex) :
    Continuous fun v:SubsonicWaveJet=>linearizedJet v w s := by
  cases s with
  | gramInv i j=>exact continuous_const
  | basis i j=>
    change Continuous (fun v:SubsonicWaveJet=> -(∑ a:I,∑ b:I,
      (v.P i a*v.P b j)*w (.invBasis a b)))
    exact Continuous.neg (continuous_finset_sum univ fun a _=>
      continuous_finset_sum univ fun b _=>
        (((SubsonicWaveJet.P_smooth i a).continuous.mul
          (SubsonicWaveJet.P_smooth b j).continuous).mul continuous_const))
  | inverseBasis i j=>exact continuous_const
  | conn a i j=>exact continuous_const
  | basisD a i j=>
    change Continuous (fun v:SubsonicWaveJet=> -(∑ p:I,∑ q:I,
      ((v.EP a i p*v.P q j+v.P i p*v.EP a q j)*w (.invBasis p q)+
        v.P i p*v.P q j*w (.invBasisD a p q))))
    exact Continuous.neg (continuous_finset_sum univ fun p _=>
      continuous_finset_sum univ fun q _=>
        ((((SubsonicWaveJet.EP_smooth a i p).continuous.mul
          (SubsonicWaveJet.P_smooth q j).continuous).add
          ((SubsonicWaveJet.P_smooth i p).continuous.mul
            (SubsonicWaveJet.EP_smooth a q j).continuous)).mul continuous_const).add
        (((SubsonicWaveJet.P_smooth i p).continuous.mul
          (SubsonicWaveJet.P_smooth q j).continuous).mul continuous_const))
  | connD a b i j=>exact continuous_const
  | curvature i j=>exact continuous_const
  | curvatureD a i j=>exact continuous_const

lemma linearizedJet_continuous (w:SubsonicVariation) :
    Continuous fun v:SubsonicWaveJet=>linearizedJet v w :=
  continuous_pi fun s=>linearizedJet_component_continuous w s

def l1 (w:SubsonicVariation) : ℝ := ∑ s:SubsonicVariationIndex,|w s|

lemma linearizedJet_compact_bound {K:Set SubsonicWaveJet} (hK:IsCompact K) :
    ∃ C≥0,∀ v∈K,∀ w:SubsonicVariation,‖linearizedJet v w‖≤C*l1 w := by
  have h(s:SubsonicVariationIndex):∃ C:ℝ,∀ v∈K,‖linearizedJet v (Pi.single s 1)‖≤C :=
    hK.exists_bound_of_continuousOn ((linearizedJet_continuous (Pi.single s 1)).continuousOn)
  choose C hC using h
  let M:=∑ s:SubsonicVariationIndex,max 0 (C s)
  have hM:0≤M:=Finset.sum_nonneg fun _ _=>le_max_left _ _
  refine ⟨M,hM,?_⟩
  intro v hv w
  have hw:(∑ s:SubsonicVariationIndex,w s • Pi.single s (1:ℝ))=w := by
    funext s
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.single_apply,mul_ite,mul_one,mul_zero,
      Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  have hsum:linearizedJet v w=∑ s:SubsonicVariationIndex,linearizedJet v (w s • Pi.single s 1):=by
    rw [←map_sum,hw]
  rw [hsum]
  refine (norm_sum_le _ _).trans ?_
  have hterm(s:SubsonicVariationIndex):
      ‖linearizedJet v (w s • Pi.single s 1)‖≤M*|w s| := by
    rw [map_smul,norm_smul,Real.norm_eq_abs,mul_comm M]
    exact mul_le_mul_of_nonneg_left ((hC s v hv).trans
      ((le_max_right _ _).trans (Finset.single_le_sum (fun _ _=>le_max_left _ _) (Finset.mem_univ s))))
      (abs_nonneg _)
  change (∑ s:SubsonicVariationIndex,‖linearizedJet v (w s • Pi.single s 1)‖)≤M*l1 w
  exact (Finset.sum_le_sum fun s _=>hterm s).trans_eq (by unfold l1;rw [Finset.mul_sum])

end SubsonicVariation

namespace PreparedRadialFrame
variable {S:HorizonShell4} {c:NormalChart4 S} {g:MetricField} (P:PreparedRadialFrame c g)

def variation (Γ:E4→ℝ) (z:E) : SubsonicVariation
  | .invBasis i j=>D 0 (fun y=>P.invBasis Γ y i j) z
  | .conn a i j=>D 0 (fun y=>P.conn Γ a y i j) z
  | .curv i j=>D 0 (fun y=>P.curv Γ y i j) z
  | .invBasisD a i j=>c.regularScaledDerivative Γ a (D 0 (fun y=>P.invBasis Γ y i j)) z
  | .connD a b i j=>c.regularScaledDerivative Γ a (D 0 (fun y=>P.conn Γ b y i j)) z
  | .curvD a i j=>c.regularScaledDerivative Γ a (D 0 (fun y=>P.curv Γ y i j)) z

end PreparedRadialFrame
end TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
