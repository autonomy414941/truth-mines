module

public import TruthMines.Core.Analysis.HyperbolicPDE.Quasilinear.Cauchy
public import TruthMines.Core.Analysis.HyperbolicPDE.Quasilinear.SpatialFrame

/-!
# The genuine spatial coframe of a quasilinear spacetime principal matrix

Normalizing by the time coefficient produces the positive spatial form, even when
the time-space coefficients are nonzero. The associated first-order spatial matrices
are symmetric in the ordinary Euclidean energy with no data-dependent time multiplier.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Set Matrix Filter
open scoped Matrix Matrix.Norms.Operator ContDiff Topology
namespace TruthMines.Core.Analysis.HyperbolicPDE.Quasilinear

/-- Positive spatial principal coefficient in the equation solved for the second time derivative. -/
def spatialBlock (M : Matrix (Fin 4) (Fin 4) ℝ) : SpatialFrame.Mat 3 :=
  Matrix.of fun i j => M i.succ j.succ / (-M 0 0)

/-- Time-velocity transport after solving for the second time derivative. -/
def shiftSpeed (M : Matrix (Fin 4) (Fin 4) ℝ) (j : Fin 3) : ℝ :=
  2 * M 0 j.succ / (-M 0 0)

private theorem block_symmetric {M : Matrix (Fin 4) (Fin 4) ℝ} (s:M.IsSymm) :
    (spatialBlock M).IsSymm := by
  ext i j
  change M j.succ i.succ/(-M 0 0)=M i.succ j.succ/(-M 0 0)
  rw [s.apply i.succ j.succ]

private theorem block_positive {M : Matrix (Fin 4) (Fin 4) ℝ} (s:M.IsSymm) (t:M 0 0<0)
    (p:∀ v:Fin 3→ℝ,v≠0 → 0<∑ i, ∑ j, M i.succ j.succ * v i * v j) :
    (spatialBlock M).PosDef := by
  apply Matrix.PosDef.of_dotProduct_mulVec_pos (Matrix.isHermitian_iff_isSymm.mpr (block_symmetric s))
  intro v hv
  have eq : star v ⬝ᵥ (spatialBlock M *ᵥ v)=
      (∑ i, ∑ j, M i.succ j.succ*v i*v j)/(-M 0 0) := by
    simp only [dotProduct,Matrix.mulVec,Pi.star_apply,star_trivial,spatialBlock,Matrix.of_apply,
      div_eq_mul_inv,Finset.mul_sum,Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [eq]
  exact div_pos (p v hv) (neg_pos.mpr t)

/-- The Cauchy data hypotheses alone yield smooth mutually inverse spatial frames for the
actual normalized coefficient field on one open spacetime-and-state neighborhood. -/
theorem coefficient_frames {m:ℕ} (A:Principal m) {W z₀} (oW:IsOpen W) (zW:z₀∈W)
    (reg : ∀ i j, ContDiffOn ℝ ∞ (fun z=>A z i j) W)
    (sym : ∀ z∈W,(A z).IsSymm) (t : A z₀ 0 0<0)
    (p : ∀ v:Fin 3→ℝ,v≠0 → 0<∑ i, ∑ j, A z₀ i.succ j.succ*v i*v j) :
    ∃ (O:Set (EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin m)))
      (K D : (EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin m)) → SpatialFrame.Mat 3),
      IsOpen O ∧ z₀∈O ∧ O⊆W ∧ ContDiffOn ℝ ∞ K O ∧ ContDiffOn ℝ ∞ D O ∧
      ∀ z∈O,A z 0 0<0 ∧ K z*D z=1 ∧ D z*K z=1 ∧ (K z)ᵀ*K z=spatialBlock (A z) := by
  let B := fun z=>spatialBlock (A z)
  obtain ⟨V,L,J,oV,bV,lV,jV,factor⟩ :=
    SpatialFrame.smooth_local_spatial_frame (B z₀) (block_positive (sym z₀ zW) t p)
  have ng : ∀ᶠ z in 𝓝 z₀,A z 0 0<0 :=
    ((reg 0 0).continuousOn.continuousAt (oW.mem_nhds zW)).tendsto.eventually (Iio_mem_nhds t)
  obtain ⟨R,sub,oR,zR⟩ := mem_nhds_iff.mp (inter_mem (oW.mem_nhds zW) ng)
  have rW : R⊆W := fun _ hr=>(sub hr).1
  have regB : ContDiffOn ℝ ∞ B R := by
    let pack : (Fin 3→Fin 3→ℝ) →L[ℝ] SpatialFrame.Mat 3 :=
      (Matrix.ofLinearEquiv ℝ).toLinearMap.toContinuousLinearMap
    have arr : ContDiffOn ℝ ∞ (fun z=> fun i j : Fin 3=> A z i.succ j.succ / (-A z 0 0)) R :=
      contDiffOn_pi.2 (fun i=>contDiffOn_pi.2 (fun j=>
        ((reg i.succ j.succ).mono rW).div (((reg 0 0).mono rW).neg)
          (fun z hz=>ne_of_gt (neg_pos.mpr (sub hz).2))))
    exact pack.contDiff.comp_contDiffOn arr
  have nearV : ∀ᶠ z in 𝓝 z₀,B z∈V :=
    (regB.continuousOn.continuousAt (oR.mem_nhds zR)).tendsto.eventually (oV.mem_nhds bV)
  obtain ⟨O,osub,oO,zO⟩ := mem_nhds_iff.mp (inter_mem (oR.mem_nhds zR) nearV)
  have oR' : O⊆R := fun _ h=>(osub h).1
  have mapV : MapsTo B O V := fun _ h=>(osub h).2
  refine ⟨O,fun z=>L (B z),fun z=>J (B z),oO,zO,oR'.trans rW,
    lV.comp (regB.mono oR') mapV,jV.comp (regB.mono oR') mapV,?_⟩
  intro z hz
  obtain ⟨lj,jl,fac⟩:=factor (B z) (mapV hz)
  exact ⟨(sub (oR' hz)).2,lj,jl,fac (block_symmetric (sym z (rW (oR' hz))))⟩

/-- Symmetric first-order flux in the direction j acting on velocity and framed gradients. -/
def principalFlux {n:ℕ} (b:Fin n→ℝ) (L:SpatialFrame.Mat n) (j:Fin n) :
    Matrix (Option (Fin n)) (Option (Fin n)) ℝ
  | none,none => b j
  | none,some i => L i j
  | some i,none => L i j
  | some _,some _ => 0

theorem principalFlux_symmetric {n:ℕ} (b:Fin n→ℝ) (L:SpatialFrame.Mat n) (j:Fin n) :
    (principalFlux b L j).IsSymm := by
  ext a c
  cases a <;> cases c <;> rfl

theorem principalFlux_velocity {n:ℕ} (b:Fin n→ℝ) (L:SpatialFrame.Mat n) (j:Fin n)
    (v:Option (Fin n)→ℝ) : (principalFlux b L j *ᵥ v) none=b j*v none+∑ i,L i j*v (some i) := by
  simp [Matrix.mulVec,dotProduct,Fintype.sum_option,principalFlux]

theorem principalFlux_gradient {n:ℕ} (b:Fin n→ℝ) (L:SpatialFrame.Mat n) (j i:Fin n)
    (v:Option (Fin n)→ℝ) : (principalFlux b L j *ᵥ v) (some i)=L i j*v none := by
  simp [Matrix.mulVec,dotProduct,Fintype.sum_option,principalFlux]

end TruthMines.Core.Analysis.HyperbolicPDE.Quasilinear
