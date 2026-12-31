module

import all TruthMines.Results.WeakSemiregularityObstruction.PPAVMatrixProducts
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVNativeExtComparison
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVTwoTermComplex

import all TruthMines.Results.WeakSemiregularityObstruction.PPAVNativeMatrixBridge
import TruthMines.Core.AlgebraicGeometry.Hodge.ComplexTori.DeRhamAveraging

import all TruthMines.Results.WeakSemiregularityObstruction.ThetaKernelSimplicity
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVWeakSemiregularity
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVSecondOrderObstruction

namespace TruthMines.Results.WeakSemiregularityObstruction

open Bundle Set Filter Complex TruthMines.Core.AlgebraicGeometry.Hodge
open TruthMines.Core.AlgebraicGeometry.Hodge.TorusHodge
open TruthMines.Core.AlgebraicGeometry.Hodge.TorusHodge.Spectral
open TruthMines.Core.AlgebraicGeometry.Hodge.TorusHodgeRiemann
open scoped BigOperators ContDiff Manifold Matrix Topology DirectSum TensorProduct ExteriorAlgebra
noncomputable section

set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency false


section ActualAmbientConnections

variable {g : ℕ} (hg : 3 ≤ g)
local notation "PV" => AbelianCover g
local notation "L₀" => PolarizedPeriodData.L₀ (ppavPeriodData g)

private def ttThetaLog (l : L₀) : PV →L[ℂ] ℂ :=
  -((Real.pi:ℂ)*Complex.I) •
    ∑ j : Fin 3, (ppavLatticeS (ppavProjL0 hg l) j:ℂ) • ppavCoordZ hg j

private def ttBlockLog (l : L₀) (n : Fin 6) : PV →L[ℂ] ℂ :=
  (2*(Real.pi:ℂ)*Complex.I*d5BlockScale n*
    (ppavLatticeS (ppavProjL0 hg l) (d5ProbeDir n):ℂ)) • ppavCoordZ hg (d5ProbeDir n)

private def ttThetaPotential (x y : PV) : ℂ :=
  (Real.pi:ℂ)*Complex.I*∑ j : Fin 3, ((ppavCoordZ hg j y).im:ℂ)*ppavCoordZ hg j x

private def ttBlockPotential (n : Fin 6) (x y : PV) : ℂ :=
  -2*(Real.pi:ℂ)*Complex.I*d5BlockScale n*
    ((ppavCoordZ hg (d5ProbeDir n) y).im:ℂ)*ppavCoordZ hg (d5ProbeDir n) x

private def ttConnA (x y : PV) : Matrix (Fin 10) (Fin 10) ℂ :=
  Matrix.diagonal (fun i=>ttThetaPotential hg x y+ttBlockPotential hg (d5BlockLabel i) x y)

private def ttConnB (x y : PV) : Matrix (Fin 6) (Fin 6) ℂ :=
  Matrix.diagonal (fun _=>ttThetaPotential hg x y)

private def ttDerivMat {m n : ℕ} (M : PV→Matrix (Fin m) (Fin n) ℂ)
    (x y : PV) : Matrix (Fin m) (Fin n) ℂ :=
  fun a b=>fderiv ℝ (fun z=>M z a b) y x

private theorem ttDerivMat_mul {m n p : ℕ} {M : PV→Matrix (Fin m) (Fin n) ℂ}
    {N : PV→Matrix (Fin n) (Fin p) ℂ} {y : PV}
    (hM : ∀ a b, DifferentiableAt ℝ (fun z=>M z a b) y)
    (hN : ∀ a b, DifferentiableAt ℝ (fun z=>N z a b) y) (x : PV) :
    ttDerivMat (fun z=>M z*N z) x y =
      ttDerivMat M x y*N y+M y*ttDerivMat N x y := by
  ext a b
  unfold ttDerivMat
  simp only [Matrix.mul_apply,Matrix.add_apply]
  have he : fderiv ℝ (fun z=>∑ i : Fin n,M z a i*N z i b) y =
      ∑ i : Fin n,fderiv ℝ (fun z=>M z a i*N z i b) y :=
    fderiv_fun_sum (fun i _=>(hM a i).mul (hN i b))
  rw [he]
  simp only [sum_apply]
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [fderiv_fun_mul (hM a i) (hN i b)]
  simp
  ring

private theorem ttDerivMat_translate {m n : ℕ}
    (M : PV→Matrix (Fin m) (Fin n) ℂ) (x y l : PV) :
    ttDerivMat (fun z=>M (z+l)) x y=ttDerivMat M x (y+l) := by
  ext a b
  let f : PV→ℂ := fun z=>M z a b
  change fderiv ℝ (fun z=>f (z+l)) y x=fderiv ℝ f (y+l) x
  rw [fderiv_comp_add_right]

private theorem ttDerivMat_congr {m n : ℕ}
    {M N : PV→Matrix (Fin m) (Fin n) ℂ} {y : PV} (h : M=ᶠ[𝓝 y] N) (x : PV) :
    ttDerivMat M x y=ttDerivMat N x y := by
  ext a b
  have he : (fun z=>M z a b)=ᶠ[𝓝 y] (fun z=>N z a b) :=
    h.mono fun z hz=>congrArg (fun X=>X a b) hz
  unfold ttDerivMat
  rw [he.fderiv_eq]

private theorem ttExpLinearD (L : PV→L[ℂ]ℂ) (c : ℂ) (x y : PV) :
    fderiv ℝ (fun z=>Complex.exp (L z)*c) y x= L x*(Complex.exp (L y)*c) := by
  have h := ((L.hasFDerivAt (x:=y)).cexp.mul_const c).restrictScalars ℝ
  rw [h.fderiv]
  simp [mul_assoc,mul_comm,mul_left_comm]

private theorem ttTheta_factor (l : L₀) (y : PV) :
    ppavJTheta (ppavProjL0 hg l) (ppavZCoord (ppavCoverProj g hg y)) =
      Complex.exp (ttThetaLog hg l y) * ppavJTheta (ppavProjL0 hg l) 0 := by
  unfold ppavJTheta ttThetaLog
  simp only [smul_apply,sum_apply,
    ppavCoordZ_apply,smul_eq_mul,Pi.zero_apply,mul_zero,Finset.sum_const_zero,sub_zero,←Complex.exp_add]
  congr 1
  ring

private theorem ttBlock1_factor (eb a w : ℂ) (s : ℤ) (i j : Fin 1) :
    ppavBlock1 eb a w s i j =
      Complex.exp (2*(Real.pi:ℂ)*Complex.I*(s:ℂ)*w)*ppavBlock1 eb a 0 s i j := by
  unfold ppavBlock1
  rw [←Complex.exp_add]
  congr 1
  ring

private theorem ttBlock2_factor (eb w : ℂ) (m s : ℤ) (i j : Fin 2) :
    ppavBlock2 eb w m s i j =
      Complex.exp ((Real.pi:ℂ)*Complex.I*(s:ℂ)*w)*ppavBlock2 eb 0 m s i j := by
  unfold ppavBlock2
  simp only [Matrix.smul_apply,smul_eq_mul]
  rw [←mul_assoc,←Complex.exp_add]
  congr 1
  congr 1
  ring

private theorem ttBlock_factor (l : L₀) (y : PV) (i j : Fin 10) :
    ppavJE10 (ppavProjL0 hg l) (ppavZCoord (ppavCoverProj g hg y)) i j =
      Complex.exp (ttBlockLog hg l (d5BlockLabel i) y)*ppavJE10 (ppavProjL0 hg l) 0 i j := by
  unfold ppavJE10 d5BlockLabel ttBlockLog
  simp only [Matrix.reindex_apply,Matrix.submatrix_apply]
  rcases hi : ppavBlock10Equiv.symm i with (((i0|i1)|(i2|i3))|(i4|i5)) <;>
    rcases hj : ppavBlock10Equiv.symm j with (((j0|j1)|(j2|j3))|(j4|j5)) <;>
    dsimp only [d5RawLabel,Sum.elim_inl,Sum.elim_inr,ppavJE10Raw,
      Matrix.fromBlocks_apply₁₁,Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁,Matrix.fromBlocks_apply₂₂,Matrix.zero_apply]
  all_goals
    first
    | rw [mul_zero]
    | (rw [ttBlock1_factor]; congr 1; congr 1; simp [d5BlockScale,d5ProbeDir,ppavCoordZ_apply,smul_eq_mul])
    | (rw [ttBlock2_factor]; congr 1; congr 1; simp [d5BlockScale,d5ProbeDir,ppavCoordZ_apply,smul_eq_mul]; ring; simp)

private theorem ttConnA_factor (l : L₀) (y : PV) (i j : Fin 10) :
    (ppavCocycle10 hg).J l y i j =
      Complex.exp ((ttThetaLog hg l+ttBlockLog hg l (d5BlockLabel i)) y)*
        (ppavCocycle10 hg).J l 0 i j := by
  simp only [ppavCocycle10,ppavJTilde10,Matrix.smul_apply,smul_eq_mul,map_zero,
    ttTheta_factor hg l y,ttBlock_factor hg l y,add_apply,Complex.exp_add]
  ring

private theorem ttConnB_factor (l : L₀) (y : PV) (i j : Fin 6) :
    (ppavCocycle6 hg).J l y i j =
      Complex.exp (ttThetaLog hg l y)*(ppavCocycle6 hg).J l 0 i j := by
  simp only [ppavCocycle6,ppavJTilde6,Matrix.smul_apply,smul_eq_mul,map_zero,ttTheta_factor hg l y]
  ring

private theorem ttConnA_derivative (l : L₀) (x y : PV) :
    ttDerivMat ((ppavCocycle10 hg).J l) x y =
      Matrix.diagonal (fun i=>(ttThetaLog hg l+ttBlockLog hg l (d5BlockLabel i)) x)*
        (ppavCocycle10 hg).J l y := by
  ext i j
  unfold ttDerivMat
  have h := funext (fun z=>ttConnA_factor hg l z i j)
  rw [h,ttExpLinearD,←ttConnA_factor,Matrix.diagonal_mul]

private theorem ttConnB_derivative (l : L₀) (x y : PV) :
    ttDerivMat ((ppavCocycle6 hg).J l) x y =
      Matrix.diagonal (fun _:Fin 6=>ttThetaLog hg l x)*(ppavCocycle6 hg).J l y := by
  ext i j
  unfold ttDerivMat
  rw [funext (fun z=>ttConnB_factor hg l z i j),ttExpLinearD,←ttConnB_factor,Matrix.diagonal_mul]

private theorem ttThetaPotential_shift (l : L₀) (x y : PV) :
    ttThetaPotential hg x (y+l.val)=ttThetaPotential hg x y-ttThetaLog hg l x := by
  unfold ttThetaPotential ttThetaLog
  simp only [map_add,Complex.add_im,Complex.ofReal_add,ppavCoordZ_L0,
    Complex.add_im,Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re,
    Complex.I_im,Complex.I_re,Complex.intCast_im,Complex.intCast_re,
    mul_zero,zero_mul,zero_add,mul_one,add_zero,
    smul_apply,sum_apply,smul_eq_mul,
    add_mul,Finset.sum_add_distrib]
  push_cast
  ring

private theorem ttBlockPotential_shift (l : L₀) (n : Fin 6) (x y : PV) :
    ttBlockPotential hg n x (y+l.val)=ttBlockPotential hg n x y-ttBlockLog hg l n x := by
  unfold ttBlockPotential ttBlockLog
  simp only [map_add,Complex.add_im,Complex.ofReal_add,ppavCoordZ_L0,
    Complex.add_im,Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re,
    Complex.I_im,Complex.I_re,Complex.intCast_im,Complex.intCast_re,
    mul_zero,zero_mul,zero_add,mul_one,add_zero,
    smul_apply,smul_eq_mul]
  push_cast
  ring

private theorem ttConnA_support (l : L₀) (y : PV) (i j : Fin 10)
    (h : d5BlockLabel i≠d5BlockLabel j) : (ppavCocycle10 hg).J l y i j=0 := by
  unfold ppavCocycle10 ppavJTilde10 ppavJE10 d5BlockLabel at *
  simp only [Matrix.smul_apply,Matrix.reindex_apply,Matrix.submatrix_apply]
  rcases hi : ppavBlock10Equiv.symm i with (((i0|i1)|(i2|i3))|(i4|i5)) <;>
    rcases hj : ppavBlock10Equiv.symm j with (((j0|j1)|(j2|j3))|(j4|j5)) <;>
    rw [hi,hj] at h <;>
    first
    | (exfalso; exact h rfl)
    | simp [ppavJE10Raw]

/-- The actual degree-one connection matrices satisfy the affine
factor-of-automorphy gauge law; no connection axiom is added. -/
private theorem ttConnA_gauge (l : L₀) (x y : PV) :
    ttConnA hg x (y+l.val)*(ppavCocycle10 hg).J l y+
      ttDerivMat ((ppavCocycle10 hg).J l) x y =
      (ppavCocycle10 hg).J l y*ttConnA hg x y := by
  rw [ttConnA_derivative]
  ext i j
  simp only [ttConnA,Matrix.add_apply,Matrix.diagonal_mul,Matrix.mul_diagonal,
    ttThetaPotential_shift,ttBlockPotential_shift,add_apply]
  by_cases hij : d5BlockLabel i=d5BlockLabel j
  · rw [hij]
    ring
  · rw [ttConnA_support hg l y i j hij]
    ring

private theorem ttConnB_gauge (l : L₀) (x y : PV) :
    ttConnB hg x (y+l.val)*(ppavCocycle6 hg).J l y+
      ttDerivMat ((ppavCocycle6 hg).J l) x y =
      (ppavCocycle6 hg).J l y*ttConnB hg x y := by
  rw [ttConnB_derivative]
  ext i j
  simp only [ttConnB,Matrix.add_apply,Matrix.diagonal_mul,Matrix.mul_diagonal,
    ttThetaPotential_shift]
  ring

private theorem ttBlockLabel_table (i : Fin 10) :
    d5BlockLabel i=(![0,1,1,2,2,3,4,4,5,5] : Fin 10→Fin 6) i := by
  fin_cases i <;> decide

private def ttGAxis (r : Fin 6) (i : Fin 10) (w : ℂ) : ℂ :=
  ppavG0 (Pi.single (d5ProbeDir (d5BlockLabel i)) w) r i

private theorem ttG_axis (r : Fin 6) (i : Fin 10) (y : PV) :
    ttG hg y r i = ttGAxis r i (ppavCoordZ hg (d5ProbeDir (d5BlockLabel i)) y) := by
  rw [ttG,ttGAxis,ttBlockLabel_table]
  fin_cases r <;> fin_cases i <;>
    simp [ppavG0,d5ProbeDir,ppavCoordZ_apply]

private theorem ttGAxis_holo (r : Fin 6) (i : Fin 10) :
    ContDiff ℂ ∞ (ttGAxis r i) := by
  change ContDiff ℂ ∞ (fun w=>ppavG0 (Pi.single (d5ProbeDir (d5BlockLabel i)) w) r i)
  exact (contDiff_ppavG0_entry r i).comp
    (ContinuousLinearMap.single ℂ (fun _ : Fin 3=>ℂ) (d5ProbeDir (d5BlockLabel i))).contDiff

private theorem ttG_deriv_axis (r : Fin 6) (i : Fin 10) (x y : PV) :
    ttDerivMat (ttG hg) x y r i =
      (fderiv ℂ (ttGAxis r i) (ppavCoordZ hg (d5ProbeDir (d5BlockLabel i)) y) 1)*
        ppavCoordZ hg (d5ProbeDir (d5BlockLabel i)) x := by
  let Z := ppavCoordZ hg (d5ProbeDir (d5BlockLabel i))
  have h := (ttGAxis_holo r i).differentiable (by simp) (Z y)
  unfold ttDerivMat
  rw [funext (fun z=>ttG_axis hg r i z)]
  have hd := (h.hasFDerivAt.comp y Z.hasFDerivAt).restrictScalars ℝ
  change fderiv ℝ (ttGAxis r i ∘ Z) y x=_
  rw [hd.fderiv]
  simp only [ContinuousLinearMap.coe_restrictScalars',ContinuousLinearMap.comp_apply]
  change (fderiv ℂ (ttGAxis r i) (Z y)) (Z x)=_
  conv_lhs => rw [←mul_one (Z x)]
  change (fderiv ℂ (ttGAxis r i) (Z y)) ((Z x) • (1:ℂ))=_
  rw [map_smul,smul_eq_mul,mul_comm]

private def ttCovariantG (x y : PV) : Matrix (Fin 6) (Fin 10) ℂ :=
  ttDerivMat (ttG hg) x y+ttConnB hg x y*ttG hg y-ttG hg y*ttConnA hg x y

private theorem ttCovariantG_axis (r : Fin 6) (i : Fin 10) (x y : PV) :
    ttCovariantG hg x y r i =
      (fderiv ℂ (ttGAxis r i) (ppavCoordZ hg (d5ProbeDir (d5BlockLabel i)) y) 1+
        ttG hg y r i*(2*(Real.pi:ℂ)*Complex.I*d5BlockScale (d5BlockLabel i)*
          ((ppavCoordZ hg (d5ProbeDir (d5BlockLabel i)) y).im:ℂ)))*
        ppavCoordZ hg (d5ProbeDir (d5BlockLabel i)) x := by
  unfold ttCovariantG
  simp only [Matrix.add_apply,Matrix.sub_apply,ttConnA,ttConnB,Matrix.diagonal_mul,
    Matrix.mul_diagonal,ttG_deriv_axis,ttBlockPotential]
  ring

private theorem ttCovariantG_deck (x y : PV) (l : L₀) :
    ttCovariantG hg x (y+l.val)*(ppavCocycle10 hg).J l y =
      (ppavCocycle6 hg).J l y*ttCovariantG hg x y := by
  let J := (ppavCocycle10 hg).J l
  let H := (ppavCocycle6 hg).J l
  let G := ttG hg
  have he : (fun z=>G (z+l.val)*J z)=(fun z=>H z*G z) := by
    funext z
    exact (ttG_map hg).2 z l
  have hg' (a : Fin 6) (b : Fin 10) : DifferentiableAt ℝ (fun z=>G z a b) y :=
    ((ttG_holo hg a b).differentiable (by simp) y).restrictScalars ℝ
  have hgshift (a : Fin 6) (b : Fin 10) : DifferentiableAt ℝ (fun z=>G (z+l.val) a b) y :=
    (((ttG_holo hg a b).differentiable (by simp) (y+l.val)).restrictScalars ℝ).comp y
      (differentiableAt_id.add_const l.val)
  have hJ (a b : Fin 10) : DifferentiableAt ℝ (fun z=>J z a b) y :=
    (((ppavCocycle10 hg).holomorphic l a b).differentiable (by simp) y).restrictScalars ℝ
  have hH (a b : Fin 6) : DifferentiableAt ℝ (fun z=>H z a b) y :=
    (((ppavCocycle6 hg).holomorphic l a b).differentiable (by simp) y).restrictScalars ℝ
  have hD := congrArg (fun f : PV→Matrix (Fin 6) (Fin 10) ℂ=>ttDerivMat f x y) he
  rw [ttDerivMat_mul hgshift hJ,ttDerivMat_mul hH hg',ttDerivMat_translate] at hD
  have hG := (ttG_map hg).2 y l
  have hA := ttConnA_gauge hg l x y
  have hB := ttConnB_gauge hg l x y
  change ttConnA hg x (y+l.val)*J y+ttDerivMat J x y=J y*ttConnA hg x y at hA
  change ttConnB hg x (y+l.val)*H y+ttDerivMat H x y=H y*ttConnB hg x y at hB
  change G (y+l.val)*J y=H y*G y at hG
  change (ttDerivMat G x (y+l.val)+ttConnB hg x (y+l.val)*G (y+l.val) -
    G (y+l.val)*ttConnA hg x (y+l.val))*J y=H y*
      (ttDerivMat G x y+ttConnB hg x y*G y-G y*ttConnA hg x y)
  calc
    _ = (ttDerivMat G x (y+l.val)*J y+G (y+l.val)*ttDerivMat J x y)+
        ttConnB hg x (y+l.val)*(G (y+l.val)*J y)-
        G (y+l.val)*(ttConnA hg x (y+l.val)*J y+ttDerivMat J x y) := by
      simp only [Matrix.add_mul,Matrix.sub_mul,Matrix.mul_add,Matrix.mul_sub,Matrix.mul_assoc]
      abel
    _ = _ := by
      rw [hD,hG,hA]
      calc
        _ = (ttDerivMat H x y+ttConnB hg x (y+l.val)*H y)*G y+
            H y*ttDerivMat G x y-(G (y+l.val)*J y)*ttConnA hg x y := by
          simp only [Matrix.add_mul,Matrix.sub_mul,Matrix.mul_add,Matrix.mul_sub,Matrix.mul_assoc]
          abel
        _ = _ := by
          rw [add_comm (ttDerivMat H x y),hB,hG]
          simp only [Matrix.add_mul,Matrix.sub_mul,Matrix.mul_add,Matrix.mul_sub,Matrix.mul_assoc]
          abel

end ActualAmbientConnections

section ActualAtiyahTotalCohains

variable {g : ℕ} (hg : 3 ≤ g)
local notation "PV" => AbelianCover g
local notation "L₀" => PolarizedPeriodData.L₀ (ppavPeriodData g)
local notation "A" => ppavCocycle10 hg
local notation "B" => ppavCocycle6 hg
local notation "δ" => ttDifferential

private def ttAntiCoord (j : Fin 3) : Alt 1 PV :=
  WeightedBundleCharts.oneCovector
    (Complex.conjCLE.toContinuousLinearMap.comp ((ppavCoordZ hg j).restrictScalars ℝ))

private theorem ttAntiCoord_eval (j : Fin 3) (u : PV) :
    ttAntiCoord hg j ![u] = (starRingEnd ℂ) (ppavCoordZ hg j u) := rfl

private theorem ttAntiCoord_pure (j : Fin 3) :
    K (ttAntiCoord hg j)=weight 1 0 • ttAntiCoord hg j := by
  apply (hodgeWeight_iff_rotationCharacter _ 0).2
  intro v t
  change (starRingEnd ℂ) (ppavCoordZ hg j (Complex.exp (t • Complex.I) • v 0)) =
    Complex.exp (t • weight 1 0)*(starRingEnd ℂ) (ppavCoordZ hg j (v 0))
  rw [map_smul,smul_eq_mul,map_mul]
  congr 1
  change (starRingEnd ℂ) (Complex.exp (t • Complex.I))=_
  rw [←Complex.exp_conj]
  congr 1
  simp [weight,Complex.real_smul,Complex.conj_I]

private def ttThetaContraction (x : PV) : Alt 1 PV :=
  ∑ j : Fin 3, (-(Complex.I)/4*ppavCoordZ hg j x) • ttAntiCoord hg j

private def ttUntwistedContraction (n : Fin 6) (x : PV) : Alt 1 PV :=
  (Complex.I/2*d5BlockScale n*ppavCoordZ hg (d5ProbeDir n) x) •
    ttAntiCoord hg (d5ProbeDir n)

private def ttAtA (x : PV) : ttForm g 10 10 1 :=
  fun _=>Matrix.diagonal (fun i=>ttThetaContraction hg x+ttUntwistedContraction hg (d5BlockLabel i) x)

private def ttAtB (x : PV) : ttForm g 6 6 1 :=
  fun _=>Matrix.diagonal (fun _=>ttThetaContraction hg x)

private def ttν : ℂ := (2*(Real.pi:ℂ)*Complex.I)⁻¹

private def ttImCLM (Z : PV→L[ℂ]ℂ) : PV→L[ℝ]ℂ :=
  Complex.ofRealCLM.comp (Complex.imCLM.comp (Z.restrictScalars ℝ))

private theorem ttImCLM_apply (Z : PV→L[ℂ]ℂ) (u : PV) :
    ttImCLM Z u=((Z u).im:ℂ) := rfl

private theorem ttPotential_im_minus (Z : PV→L[ℂ]ℂ) (u : PV) :
    DerivativeTypes.minusPart (ttImCLM Z) u =
      (Complex.I/2)*(starRingEnd ℂ) (Z u) := by
  unfold DerivativeTypes.minusPart
  simp only [smul_apply,add_apply,
    ContinuousLinearMap.comp_apply,Slots.J_apply,ttImCLM_apply,map_smul,smul_eq_mul]
  apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im,Complex.div_re,Complex.div_im] <;> ring

private theorem ttMinus_smul (a : ℂ) (D : PV→L[ℝ]ℂ) (u : PV) :
    DerivativeTypes.minusPart (a • D) u=a*DerivativeTypes.minusPart D u := by
  simp [DerivativeTypes.minusPart,smul_eq_mul]
  ring

private theorem ttMinus_add (D E : PV→L[ℝ]ℂ) (u : PV) :
    DerivativeTypes.minusPart (D+E) u=
    DerivativeTypes.minusPart D u+DerivativeTypes.minusPart E u := by
  simp [DerivativeTypes.minusPart,smul_eq_mul]
  ring

private theorem ttMinus_sum {ι : Type*} [Fintype ι] (D : ι→PV→L[ℝ]ℂ) (u : PV) :
    DerivativeTypes.minusPart (∑ j, D j) u=∑ j, DerivativeTypes.minusPart (D j) u := by
  simp [DerivativeTypes.minusPart,smul_eq_mul,Finset.mul_sum,←Finset.sum_add_distrib]

private def ttThetaConnectionCLM (x : PV) : PV→L[ℝ]ℂ :=
  ∑ j : Fin 3, ((Real.pi:ℂ)*Complex.I*ppavCoordZ hg j x) • ttImCLM (ppavCoordZ hg j)

private theorem ttThetaConnectionCLM_eq (x : PV) :
    ttThetaPotential hg x=ttThetaConnectionCLM hg x := by
  funext y
  simp only [ttThetaPotential,ttThetaConnectionCLM,sum_apply,
    smul_apply,ttImCLM_apply,smul_eq_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

private def ttBlockConnectionCLM (n : Fin 6) (x : PV) : PV→L[ℝ]ℂ :=
  (-2*(Real.pi:ℂ)*Complex.I*d5BlockScale n*ppavCoordZ hg (d5ProbeDir n) x) •
    ttImCLM (ppavCoordZ hg (d5ProbeDir n))

private theorem ttBlockConnectionCLM_eq (n : Fin 6) (x : PV) :
    ttBlockPotential hg n x=ttBlockConnectionCLM hg n x := by
  funext y
  simp only [ttBlockPotential,ttBlockConnectionCLM,smul_apply,
    ttImCLM_apply,smul_eq_mul]
  ring

private theorem ttThetaPotential_gradient (x y u : PV) :
    -ttν * DerivativeTypes.minusPart
      (fderiv ℝ (fun z=>ttThetaPotential hg x z) y) u =
        ttThetaContraction hg x ![u] := by
  change -ttν * DerivativeTypes.minusPart (fderiv ℝ (ttThetaPotential hg x) y) u = _
  rw [ttThetaConnectionCLM_eq,(ttThetaConnectionCLM hg x).fderiv]
  simp only [ttThetaConnectionCLM,ttMinus_sum,ttMinus_smul,ttPotential_im_minus,
    ttThetaContraction,ContinuousAlternatingMap.sum_apply,ContinuousAlternatingMap.smul_apply,
    ttAntiCoord_eval,smul_eq_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  unfold ttν
  have hp : (Real.pi:ℂ)≠0 := by exact_mod_cast Real.pi_ne_zero
  field_simp [hp,Complex.I_ne_zero]
  ring

private theorem ttBlockPotential_gradient (n : Fin 6) (x y u : PV) :
    -ttν * DerivativeTypes.minusPart
      (fderiv ℝ (fun z=>ttBlockPotential hg n x z) y) u =
        ttUntwistedContraction hg n x ![u] := by
  change -ttν * DerivativeTypes.minusPart (fderiv ℝ (ttBlockPotential hg n x) y) u = _
  rw [ttBlockConnectionCLM_eq,(ttBlockConnectionCLM hg n x).fderiv]
  simp only [ttBlockConnectionCLM,ttMinus_smul,ttPotential_im_minus,
    ttUntwistedContraction,ContinuousAlternatingMap.smul_apply,ttAntiCoord_eval,smul_eq_mul]
  unfold ttν
  have hp : (Real.pi:ℂ)≠0 := by exact_mod_cast Real.pi_ne_zero
  field_simp [hp,Complex.I_ne_zero]

private theorem ttConnA_smooth (x : PV) (a b : Fin 10) :
    ContDiff ℝ ∞ (fun y=>ttConnA hg x y a b) := by
  by_cases h:a=b
  · subst b
    have he : (fun y=>ttConnA hg x y a a) =
        fun y=>ttThetaConnectionCLM hg x y+ttBlockConnectionCLM hg (d5BlockLabel a) x y := by
      funext y
      rw [ttConnA,Matrix.diagonal_apply_eq,ttThetaConnectionCLM_eq,ttBlockConnectionCLM_eq]
    rw [he]
    exact (ttThetaConnectionCLM hg x).contDiff.add (ttBlockConnectionCLM hg (d5BlockLabel a) x).contDiff
  · have he : (fun y=>ttConnA hg x y a b)=(fun _=>0) := by
      funext y
      exact Matrix.diagonal_apply_ne _ h
    rw [he]
    exact contDiff_const

private theorem ttConnB_smooth (x : PV) (a b : Fin 6) :
    ContDiff ℝ ∞ (fun y=>ttConnB hg x y a b) := by
  by_cases h:a=b
  · subst b
    have he : (fun y=>ttConnB hg x y a a) = ttThetaConnectionCLM hg x := by
      funext y
      rw [ttConnB,Matrix.diagonal_apply_eq,ttThetaConnectionCLM_eq]
    rw [he]
    exact (ttThetaConnectionCLM hg x).contDiff
  · have he : (fun y=>ttConnB hg x y a b)=(fun _=>0) := by
      funext y
      exact Matrix.diagonal_apply_ne _ h
    rw [he]
    exact contDiff_const

private theorem ttDerivG_holo (x : PV) (a : Fin 6) (b : Fin 10) :
    ContDiff ℂ ∞ (fun y=>ttDerivMat (ttG hg) x y a b) := by
  have he : (fun y=>ttDerivMat (ttG hg) x y a b) =
      fun y=>fderiv ℂ (fun z=>ttG hg z a b) y x := by
    funext y
    exact DFunLike.congr_fun (((ttG_holo hg a b).differentiable (by simp) y).hasFDerivAt.restrictScalars ℝ).fderiv x
  rw [he]
  exact (ContinuousLinearMap.apply ℂ ℂ x).contDiff.comp
    ((ttG_holo hg a b).fderiv_right (by simp))

private theorem ttCovariantG_smooth (x : PV) (a : Fin 6) (b : Fin 10) :
    ContDiff ℝ ∞ (fun y=>ttCovariantG hg x y a b) := by
  simp only [ttCovariantG,Matrix.add_apply,Matrix.sub_apply,Matrix.mul_apply]
  exact (((ttDerivG_holo hg x a b).restrict_scalars ℝ).add
    (ContDiff.sum fun j _=>(ttConnB_smooth hg x a j).mul ((ttG_holo hg j b).restrict_scalars ℝ))).sub
      (ContDiff.sum fun j _=>((ttG_holo hg a j).restrict_scalars ℝ).mul (ttConnA_smooth hg x j b))

private theorem ttAtA_eq_gradient (x : PV) : ttAtA hg x=(-ttν) • ttGrad (ttConnA hg x) := by
  apply ttForm_ext
  intro y v
  have hv:v=![v 0] := by funext j; fin_cases j; rfl
  rw [hv,ttEval_smul]
  ext a b
  by_cases hab:a=b
  · subst b
    simp only [ttAtA,ttEval,Matrix.diagonal_apply_eq,ContinuousAlternatingMap.add_apply,
      Matrix.smul_apply,smul_eq_mul]
    change ttThetaContraction hg x ![v 0]+ttUntwistedContraction hg (d5BlockLabel a) x ![v 0]=
      -ttν*DerivativeTypes.minusPart (fderiv ℝ (fun z=>ttConnA hg x z a a) y) (v 0)
    have he : (fun z=>ttConnA hg x z a a)=
        fun z=>ttThetaPotential hg x z+ttBlockPotential hg (d5BlockLabel a) x z := by
      funext z; simp [ttConnA]
    rw [he,fderiv_fun_add]
    · rw [ttMinus_add,mul_add,ttThetaPotential_gradient,ttBlockPotential_gradient]
    · rw [ttThetaConnectionCLM_eq]; exact (ttThetaConnectionCLM hg x).differentiableAt
    · rw [ttBlockConnectionCLM_eq]; exact (ttBlockConnectionCLM hg (d5BlockLabel a) x).differentiableAt
  · have he : (fun z=>ttConnA hg x z a b)=(fun _=>0) := by
      funext z; simp [ttConnA,hab]
    change (Matrix.diagonal (fun i=>ttThetaContraction hg x+ttUntwistedContraction hg (d5BlockLabel i) x) a b) ![v 0]=
      -ttν*DerivativeTypes.minusPart (fderiv ℝ (fun z=>ttConnA hg x z a b) y) (v 0)
    rw [Matrix.diagonal_apply_ne _ hab,he]
    simp [DerivativeTypes.minusPart]

private theorem ttAtB_eq_gradient (x : PV) : ttAtB hg x=(-ttν) • ttGrad (ttConnB hg x) := by
  apply ttForm_ext
  intro y v
  have hv:v=![v 0] := by funext j; fin_cases j; rfl
  rw [hv,ttEval_smul]
  ext a b
  by_cases hab:a=b
  · subst b
    change (Matrix.diagonal (fun _:Fin 6=>ttThetaContraction hg x) a a) ![v 0] =
      -ttν*DerivativeTypes.minusPart (fderiv ℝ (fun z=>ttConnB hg x z a a) y) (v 0)
    have he : (fun z=>ttConnB hg x z a a)=ttThetaPotential hg x := by
      funext z; simp [ttConnB]
    rw [Matrix.diagonal_apply_eq,he,ttThetaPotential_gradient]
  · have he : (fun z=>ttConnB hg x z a b)=(fun _=>0) := by
      funext z; simp [ttConnB,hab]
    change (Matrix.diagonal (fun _:Fin 6=>ttThetaContraction hg x) a b) ![v 0]=
      -ttν*DerivativeTypes.minusPart (fderiv ℝ (fun z=>ttConnB hg x z a b) y) (v 0)
    rw [Matrix.diagonal_apply_ne _ hab,he]
    simp [DerivativeTypes.minusPart]

private theorem ttAtA_good (x : PV) : ttGood A A (ttAtA hg x) := by
  refine ⟨fun a b=>contDiff_const,?_,?_⟩
  · intro y a b
    by_cases hab:a=b
    · subst b
      unfold ttAtA ttThetaContraction ttUntwistedContraction
      simp only [Matrix.diagonal_apply_eq,map_sum,map_add,map_smul,ttAntiCoord_pure,
        smul_add,Finset.smul_sum]
      simp only [smul_comm (weight 1 0)]
    · rw [show ttAtA hg x y a b=0 by simp [ttAtA,hab],map_zero]
      change (0 : Alt 1 PV)=weight 1 0 • (0 : Alt 1 PV)
      apply ContinuousAlternatingMap.ext
      intro v
      rw [ContinuousAlternatingMap.smul_apply]
      change (0:ℂ)=weight 1 0*0
      rw [mul_zero]
  · intro y l v
    ext i j
    have hf (z : PV) : ttEval (ttAtA hg x) z v =
        Matrix.diagonal (fun i=>(ttThetaContraction hg x+ttUntwistedContraction hg (d5BlockLabel i) x) v) := by
      ext a b
      by_cases h:a=b <;> simp [ttEval,ttAtA,h]
    change (ttEval (ttAtA hg x) (y+l.val) v * (ppavCocycle10 hg).J l y) i j=
      ((ppavCocycle10 hg).J l y*ttEval (ttAtA hg x) y v) i j
    rw [hf,hf,Matrix.diagonal_mul,Matrix.mul_diagonal]
    by_cases h:d5BlockLabel i=d5BlockLabel j
    · rw [h,mul_comm]
    · rw [ttConnA_support hg l y i j h,mul_zero,zero_mul]

private theorem ttAtB_good (x : PV) : ttGood B B (ttAtB hg x) := by
  refine ⟨fun a b=>contDiff_const,?_,?_⟩
  · intro y a b
    by_cases hab:a=b
    · subst b
      unfold ttAtB ttThetaContraction
      simp only [Matrix.diagonal_apply_eq,map_sum,map_smul,ttAntiCoord_pure,Finset.smul_sum]
      simp only [smul_comm (weight 1 0)]
    · rw [show ttAtB hg x y a b=0 by simp [ttAtB,hab],map_zero]
      change (0 : Alt 1 PV)=weight 1 0 • (0 : Alt 1 PV)
      apply ContinuousAlternatingMap.ext
      intro v
      rw [ContinuousAlternatingMap.smul_apply]
      change (0:ℂ)=weight 1 0*0
      rw [mul_zero]
  · intro y l v
    have hf (z : PV) : ttEval (ttAtB hg x) z v=Matrix.diagonal (fun _:Fin 6=>ttThetaContraction hg x v) := by
      ext a b
      by_cases h:a=b <;> simp [ttEval,ttAtB,h]
    rw [hf,hf]
    ext i j
    rw [Matrix.diagonal_mul,Matrix.mul_diagonal,mul_comm]

private def ttAtSectionA (x : PV) : ttSections A A 1 := ⟨ttAtA hg x,ttAtA_good hg x⟩
private def ttAtSectionB (x : PV) : ttSections B B 1 := ⟨ttAtB hg x,ttAtB_good hg x⟩

private def ttAtSectionV (x : PV) : ttSections B A 0 :=
  ttZeroSection B A (fun y=>ttν • ttCovariantG hg x y)
    ⟨fun a b=>(ttCovariantG_smooth hg x a b).const_smul ttν,
      fun y l=>by rw [Matrix.smul_mul,Matrix.mul_smul,ttCovariantG_deck]⟩

private def ttAtTotal (x : PV) : ttTotal hg 0 :=
  (0,ttAtSectionA hg x,ttAtSectionB hg x,ttAtSectionV hg x)

end ActualAtiyahTotalCohains

section ActualAtiyahClosed

variable {g : ℕ} (hg : 3 ≤ g)
local notation "PV" => AbelianCover g
local notation "L₀" => PolarizedPeriodData.L₀ (ppavPeriodData g)
local notation "A" => ppavCocycle10 hg
local notation "B" => ppavCocycle6 hg
local notation "δ" => ttDifferential

private theorem ttGrad_smul {m n : ℕ} (c : ℂ)
    (M : PV→Matrix (Fin m) (Fin n) ℂ)
    (h : ∀ a b,Differentiable ℝ (fun y=>M y a b)) :
    ttGrad (fun y=>c • M y)=c • ttGrad M := by
  apply ttForm_ext
  intro y v
  have hv : v=![v 0] := by funext j; fin_cases j; rfl
  rw [hv,ttEval_smul]
  ext a b
  change DerivativeTypes.minusPart (fderiv ℝ (fun z=>c*M z a b) y) (v 0)=
    c*DerivativeTypes.minusPart (fderiv ℝ (fun z=>M z a b) y) (v 0)
  have he : fderiv ℝ (fun z=>c*M z a b) y=c • fderiv ℝ (fun z=>M z a b) y :=
    ((h a b y).hasFDerivAt.const_smul c).fderiv
  rw [he,ttMinus_smul]

private theorem ttGrad_sub {m n : ℕ} (M N : PV→Matrix (Fin m) (Fin n) ℂ)
    (hM : ∀ a b,Differentiable ℝ (fun y=>M y a b))
    (hN : ∀ a b,Differentiable ℝ (fun y=>N y a b)) :
    ttGrad (M-N)=ttGrad M-ttGrad N := by
  apply ttForm_ext
  intro y v
  have hv : v=![v 0] := by funext j; fin_cases j; rfl
  rw [hv,ttEval_sub]
  ext a b
  change DerivativeTypes.minusPart (fderiv ℝ (fun z=>M z a b-N z a b) y) (v 0)=
    DerivativeTypes.minusPart (fderiv ℝ (fun z=>M z a b) y) (v 0)-
      DerivativeTypes.minusPart (fderiv ℝ (fun z=>N z a b) y) (v 0)
  rw [fderiv_fun_sub (hM a b y) (hN a b y)]
  simp [DerivativeTypes.minusPart,sub_eq_add_neg,smul_eq_mul]
  ring

private theorem ttGrad_covariantG (x : PV) :
    ttGrad (ttCovariantG hg x)=
      ttRight (ttGrad (ttConnB hg x)) (ttG hg)-
        ttLeft (ttG hg) (ttGrad (ttConnA hg x)) := by
  have hG (a : Fin 6) (b : Fin 10) : Differentiable ℝ (fun y=>ttG hg y a b) :=
    ((ttG_holo hg a b).restrict_scalars ℝ).differentiable (by simp)
  have hA (a b : Fin 10) : Differentiable ℝ (fun y=>ttConnA hg x y a b) :=
    (ttConnA_smooth hg x a b).differentiable (by simp)
  have hB (a b : Fin 6) : Differentiable ℝ (fun y=>ttConnB hg x y a b) :=
    (ttConnB_smooth hg x a b).differentiable (by simp)
  have hD (a : Fin 6) (b : Fin 10) : Differentiable ℝ (fun y=>ttDerivMat (ttG hg) x y a b) :=
    ((ttDerivG_holo hg x a b).restrict_scalars ℝ).differentiable (by simp)
  have hBG (a : Fin 6) (b : Fin 10) : Differentiable ℝ (fun y=>(ttConnB hg x y*ttG hg y) a b) :=
    by
      change Differentiable ℝ (fun y=>∑ j : Fin 6,ttConnB hg x y a j*ttG hg y j b)
      exact Differentiable.fun_sum (u:=Finset.univ) (fun j _=>(hB a j).mul (hG j b))
  have hGA (a : Fin 6) (b : Fin 10) : Differentiable ℝ (fun y=>(ttG hg y*ttConnA hg x y) a b) :=
    by
      change Differentiable ℝ (fun y=>∑ j : Fin 10,ttG hg y a j*ttConnA hg x y j b)
      exact Differentiable.fun_sum (u:=Finset.univ) (fun j _=>(hG a j).mul (hA j b))
  have he : ttCovariantG hg x=
      (ttDerivMat (ttG hg) x+(fun y=>ttConnB hg x y*ttG hg y))-
        fun y=>ttG hg y*ttConnA hg x y := rfl
  let M := ttDerivMat (ttG hg) x
  let N := fun y=>ttConnB hg x y*ttG hg y
  let Q := fun y=>ttG hg y*ttConnA hg x y
  have hd : ∀ a b,Differentiable ℝ (fun y=>(M+N) y a b) :=
    fun a b=>(hD a b).add (hBG a b)
  change ttGrad (M+N-Q)=_
  rw [ttGrad_sub (M+N) Q hd hGA,ttGrad_add M N hD hBG]
  dsimp only [M,N,Q]
  rw [ttGrad_mul _ _ hB hG,ttGrad_mul _ _ hG hA,
    ttGrad_holo _ (fun a b=>(ttDerivG_holo hg x a b).differentiable (by simp)),
    ttGrad_holo _ (fun a b=>(ttG_holo hg a b).differentiable (by simp))]
  apply ttForm_ext
  intro y v
  simp only [ttEval_add,ttEval_sub,ttEval_left,ttEval_right,ttEval_zero,
    Matrix.mul_zero,Matrix.zero_mul,add_zero,zero_add]

private theorem ttAtA_closed (x : PV) : δ A A 1 (ttAtSectionA hg x)=0 := by
  apply Subtype.ext
  change ttD (ttAtA hg x)=0
  funext y a b
  change chartDbar (fun _ : PV=>ttAtA hg x y a b) y=0
  ext v
  simp [chartDbar,DerivativeTypes.minusPart,ContinuousAlternatingMap.alternatizeUncurryFin_apply]

private theorem ttAtB_closed (x : PV) : δ B B 1 (ttAtSectionB hg x)=0 := by
  apply Subtype.ext
  change ttD (ttAtB hg x)=0
  funext y a b
  change chartDbar (fun _ : PV=>ttAtB hg x y a b) y=0
  ext v
  simp [chartDbar,DerivativeTypes.minusPart,ContinuousAlternatingMap.alternatizeUncurryFin_apply]

private theorem ttAtV_differential (x : PV) :
    δ B A 0 (ttAtSectionV hg x)=
      ttGA hg A 1 (ttAtSectionA hg x)-ttAG hg B 1 (ttAtSectionB hg x) := by
  apply Subtype.ext
  change ttD (ttAsZero (fun y=>ttν • ttCovariantG hg x y))=
    ttLeft (ttG hg) (ttAtA hg x)-ttRight (ttAtB hg x) (ttG hg)
  have hd : ∀ a b,Differentiable ℝ (fun y=>(ttν • ttCovariantG hg x y) a b) :=
    fun a b=>((ttCovariantG_smooth hg x a b).differentiable (by simp)).const_smul ttν
  rw [ttD_AsZero (fun y=>ttν • ttCovariantG hg x y) hd,
    ttGrad_smul ttν _ (fun a b=>(ttCovariantG_smooth hg x a b).differentiable (by simp)),
    ttGrad_covariantG,ttAtA_eq_gradient,ttAtB_eq_gradient]
  apply ttForm_ext
  intro y v
  simp only [ttEval_smul,ttEval_sub,ttEval_left,ttEval_right,Matrix.mul_smul,Matrix.smul_mul]
  module

/-- The actual holomorphic two-term presentation carries the first
Atiyah contraction as a genuine closed total degree-one cochain. -/
private theorem ttAtTotal_closed (x : PV) : ttTotalD hg 0 (ttAtTotal hg x)=0 := by
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
  · exact map_zero _
  · change δ A A 1 (ttAtSectionA hg x)+ttSign 2 • ttAG hg A 2 0=0
    rw [ttAtA_closed,map_zero,smul_zero,add_zero]
  · change δ B B 1 (ttAtSectionB hg x)+ttSign 2 • ttGA hg B 2 0=0
    rw [ttAtB_closed,map_zero,smul_zero,add_zero]
  · change δ B A 0 (ttAtSectionV hg x)+ttSign 1 •
      (ttGA hg A 1 (ttAtSectionA hg x)-ttAG hg B 1 (ttAtSectionB hg x))=0
    rw [ttAtV_differential]
    rw [show ttSign 1 = -1 by norm_num [ttSign],ttSec_neg_smul,one_smul,ttSec_add_neg_cancel]

end ActualAtiyahClosed

end
end TruthMines.Results.WeakSemiregularityObstruction
